import SafeWindows

namespace FiniteSieve
open Finset SafeWindows

/-- All offset sets here are sets of distinct values. Repeated occurrences of
an offset are immaterial even when Nat.nth has a zero tail. -/
def Good (M : ℕ) (T : Finset ℕ) (t : ℕ) : Prop :=
  ∀ (n : ℕ) (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → P.card ≤ t →
    ∃ x ∈ T, (n+x).Coprime (M * ∏ p ∈ P, p)

def modulus (M : ℕ) (P : Finset ℕ) := M * ∏ p ∈ P, p

def live (M : ℕ) (T P : Finset ℕ) (a : ℕ) :=
  T.filter (fun x => (a+x).Coprime (modulus M P))

/-- Only a prime that can hit two distinct offsets needs to be considered
explicitly. Primes already dividing the wheel are irrelevant. -/
def collisions (M : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (T.sup id).primesLE.filter fun p =>
    ¬p ∣ M ∧ ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x%p = y%p

/-- Both quantifiers range over explicitly computable finite sets. -/
def passes (M : ℕ) (T : Finset ℕ) (t : ℕ) : Bool :=
  decide (∀ P ∈ (collisions M T).powerset, ∀ a ∈ range (modulus M P),
    t < P.card + (live M T P a).card)

private theorem modpos {M : ℕ} (hm : 0 < M) {P : Finset ℕ}
    (pr : ∀ p ∈ P, Nat.Prime p) : 0 < modulus M P :=
  Nat.mul_pos hm (Finset.prod_pos fun p hp => (pr p hp).pos)

private theorem survive {M t : ℕ} {T : Finset ℕ} (hm : 0 < M) (h : Good M T t)
    (e a : ℕ) (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p) (size : P.card + e ≤ t) :
    e < (live M T P a).card := by
  induction e generalizing a P with
  | zero =>
    obtain ⟨x,hx,c⟩ := h a P pr (by omega)
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,c⟩⟩
  | succ e ih =>
    obtain ⟨x,hx,c⟩ := h a P pr (by omega)
    let W := modulus M P
    have pos : 0 < W := modpos hm pr
    obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (W+1)
    have cop : W.Coprime q :=
      (pq.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd pos f).not_gt (by omega))).symm
    have fresh : q ∉ P := by
      intro mem
      have div : q ∣ W := dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun i => i) mem) M
      exact pq.coprime_iff_not_dvd.mp cop.symm div
    obtain ⟨b,ba,bq⟩ := Nat.chineseRemainder cop a (q-x%q)
    have elim : q ∣ b+x := by
      have e := bq.add (show x ≡ x%q [MOD q] by simp [Nat.ModEq])
      rw [Nat.sub_add_cancel (Nat.mod_lt _ pq.pos).le] at e
      exact Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
    have more : (insert q P).card + e ≤ t := by rw [card_insert_of_notMem fresh]; omega
    have primes : ∀ p ∈ insert q P, Nat.Prime p := by
      intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact pq
      exact pr p hp
    have big := ih b (insert q P) primes more
    have wform : modulus M (insert q P) = W*q := by
      unfold W modulus
      rw [prod_insert fresh]
      ring
    have strict : live M T (insert q P) b ⊂ live M T P a := by
      constructor
      · intro y hy
        obtain ⟨mem,hw⟩ := mem_filter.mp hy
        rw [wform,Nat.coprime_mul_iff_right] at hw
        exact mem_filter.mpr ⟨mem,(ba.symm.add_right y).gcd_eq.trans hw.1⟩
      · intro sub
        have cp := (mem_filter.mp (sub (show x ∈ live M T P a from mem_filter.mpr ⟨hx,c⟩))).2
        rw [wform,Nat.coprime_mul_iff_right] at cp
        exact pq.coprime_iff_not_dvd.mp cp.2.symm elim
    exact lt_of_le_of_lt big (card_lt_card strict)

private theorem singleton_loss {M p : ℕ} {T Q : Finset ℕ} (a : ℕ)
    (prime : Nat.Prime p) (out : p ∉ collisions M T) :
    ((live M T Q a).filter (fun x => p ∣ a+x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨lx,dx⟩ := mem_filter.mp hx
  obtain ⟨ly,dy⟩ := mem_filter.mp hy
  obtain ⟨tx,cx⟩ := mem_filter.mp lx
  obtain ⟨ty,_⟩ := mem_filter.mp ly
  have eq := ((Nat.modEq_zero_iff_dvd.mpr dx).trans
    (Nat.modEq_zero_iff_dvd.mpr dy).symm).add_left_cancel' a
  by_contra ne
  have bound : p ≤ T.sup id := by
    by_contra! h
    have xx : x ≤ T.sup id := le_sup (f:=id) tx
    have yy : y ≤ T.sup id := le_sup (f:=id) ty
    exact ne (eq.eq_of_lt_of_lt (by omega) (by omega))
  have miss : ¬ p ∣ M := fun d =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,dx,dvd_mul_of_dvd_left d _⟩) cx
  exact out (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨bound,prime⟩,miss,x,tx,y,ty,ne,eq⟩)

theorem criterion (M : ℕ) (T : Finset ℕ) (t : ℕ) (hm : 0 < M) :
    Good M T t ↔ passes M T t = true := by
  unfold passes
  rw [decide_eq_true_eq]
  constructor
  · intro h P hp a _
    have pr : ∀ p ∈ P, Nat.Prime p := fun p mem =>
      Nat.prime_of_mem_primesLE (mem_filter.mp (mem_powerset.mp hp mem)).1
    by_cases small : P.card ≤ t
    · have := survive hm h (t-P.card) a P pr (by omega)
      omega
    omega
  · intro check n P pr size
    let Q := P ∩ collisions M T
    have sub : Q ⊆ P := inter_subset_left
    have pos : 0 < modulus M Q := modpos hm (fun p h => pr p (sub h))
    let a := n % modulus M Q
    have count := check Q (mem_powerset.mpr inter_subset_right) a
      (mem_range.mpr (Nat.mod_lt _ pos))
    have same : live M T Q a = live M T Q n := by
      have e : a ≡ n [MOD modulus M Q] := by simp [a,Nat.ModEq]
      ext x
      simp only [live,mem_filter,Nat.Coprime,(e.add_right x).gcd_eq]
    rw [same] at count
    let lost := fun p => (live M T Q n).filter (fun x => p ∣ n+x)
    have small : ((P \ Q).biUnion lost).card ≤ (P \ Q).card := by
      calc
        _ ≤ ∑ p ∈ P \ Q, (lost p).card := card_biUnion_le
        _ ≤ ∑ _p ∈ P \ Q, 1 := by
          apply sum_le_sum
          intro p hp
          obtain ⟨mem,out⟩ := mem_sdiff.mp hp
          exact singleton_loss n (pr p mem) (fun d => out (mem_inter.mpr ⟨mem,d⟩))
        _ = _ := by simp
    have diff : ¬live M T Q n ⊆ (P \ Q).biUnion lost := by
      intro incl
      have le := (card_le_card incl).trans small
      have eq := card_sdiff_add_card_eq_card sub
      omega
    obtain ⟨x,lx,ok⟩ := Finset.not_subset.mp diff
    obtain ⟨mem,c⟩ := mem_filter.mp lx
    obtain ⟨wheel,cq⟩ := Nat.coprime_mul_iff_right.mp c
    refine ⟨x,mem,Nat.coprime_mul_iff_right.mpr ⟨wheel,Nat.coprime_prod_right_iff.mpr ?_⟩⟩
    intro p hp
    by_cases inc : p ∈ Q
    · exact Nat.coprime_prod_right_iff.mp cq p inc
    exact ((pr p hp).coprime_iff_not_dvd.mpr
      (fun d => ok (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,inc⟩,mem_filter.mpr ⟨lx,d⟩⟩))).symm

theorem window_criterion (t K : ℕ) :
    Window t K ↔ passes 210 ((Icc 1 K).image S) t = true := by
  rw [← criterion _ _ _ (by decide)]
  constructor
  · intro h a P pr size
    obtain ⟨i,li,ui,cp⟩ := h a P pr size
    exact ⟨S i,mem_image.mpr ⟨i,mem_Icc.mpr ⟨li,ui⟩,rfl⟩,cp⟩
  · intro h a P pr size
    obtain ⟨x,hx,cp⟩ := h a P pr size
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨i,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,cp⟩

end FiniteSieve
#print axioms FiniteSieve.criterion
#print axioms FiniteSieve.window_criterion
