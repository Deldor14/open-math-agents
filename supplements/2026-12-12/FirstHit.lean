import SafeWindows

namespace SafeWindows
open Finset OMA.S_oeis_a066868

private theorem eq_coprime {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) :
    a.Coprime m := h.gcd_eq.trans hb

/-- Extend a reduced residue class by CRT. For each of the finitely many
positive differences we assign a fresh prime dividing the shifted value. -/
private theorem install (d : ℕ → ℕ) (j : ℕ) (pos : ∀ i < j, 0 < d i)
    (a m : ℕ) (hm : 0 < m) (ha : a.Coprime m) :
    ∃ b M : ℕ, 0 < M ∧ b.Coprime M ∧ ∀ q : ℕ, q ≡ b [MOD M] →
      q ≡ a [MOD m] ∧ ∀ i < j, ∃ p : ℕ, p.Prime ∧ p ≤ M ∧ d i ≡ q [MOD p] := by
  induction j with
  | zero =>
    exact ⟨a,m,hm,ha,fun q h => ⟨h,by intro i hi; omega⟩⟩
  | succ j ih =>
    obtain ⟨b,M,hM,hb,old⟩ := ih (fun i hi => pos i (by omega))
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (M+d j+1)
    have cop : M.Coprime p :=
      (prime.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd hM f).not_gt (by omega))).symm
    have cp : (d j).Coprime p := (prime.coprime_iff_not_dvd.mpr
      (fun f => (Nat.le_of_dvd (pos j (by omega)) f).not_gt (by omega))).symm
    obtain ⟨c,cb,cd⟩ := Nat.chineseRemainder cop b (d j)
    refine ⟨c,M*p,Nat.mul_pos hM prime.pos,
      Nat.coprime_mul_iff_right.mpr ⟨eq_coprime cb hb,eq_coprime cd cp⟩,?_⟩
    intro q hq
    have hqm := (hq.of_dvd (dvd_mul_right M p)).trans cb
    obtain ⟨ho,earlier⟩ := old q hqm
    refine ⟨ho,?_⟩
    intro i hi
    by_cases h : i=j
    · subst i
      exact ⟨p,prime,Nat.le_mul_of_pos_left p hM,
        ((hq.of_dvd (dvd_mul_left p M)).trans cd).symm⟩
    obtain ⟨r,hr,hrm,e⟩ := earlier i (by omega)
    exact ⟨r,hr,hrm.trans (Nat.le_mul_of_pos_right M prime.pos),e⟩

/-- A fixed first hit in a prescribed progression for a monotone sequence. -/
theorem prescribe (s : ℕ → ℕ) (k a m : ℕ) (hm : 0 < m)
    (step : ∀ i < k, s i < s k) (cop : (a+s k).Coprime m) (T : ℕ) :
    ∃ n > T, n ≡ a [MOD m] ∧ (n+s k).Prime ∧ ∀ i < k, ¬ (n+s i).Prime := by
  let d := fun i => s k-s i
  have pos : ∀ i < k, 0 < d i := fun i hi => Nat.sub_pos_of_lt (step i hi)
  obtain ⟨b,M,hM,hb,avoid⟩ := install d k pos _ _ hm cop
  obtain ⟨q,hq,pq,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (T+M+s k) hM.ne' hb
  obtain ⟨base,old⟩ := avoid q eq
  let n := q-s k
  have e : n+s k=q := by dsimp [n]; omega
  refine ⟨n,by omega,?_,e.symm ▸ pq,?_⟩
  · rw [← e] at base
    exact base.add_right_cancel' _
  intro i hi prime
  obtain ⟨p,hp,hpm,hd⟩ := old i hi
  have f : q-d i = n+s i := by
    have := step i hi
    dsimp only [d]
    omega
  have div : p ∣ n+s i := f ▸ hd.dvd'
  rcases (Nat.dvd_prime prime).mp div with h|h
  · exact hp.ne_one h
  · omega

/-- The first success occurs at the one-indexed position k. -/
def First (n k : ℕ) : Prop :=
  1 ≤ k ∧ (n+S k).Prime ∧ ∀ i, 1 ≤ i → i < k → ¬ (n+S i).Prime

theorem monoS : Monotone S := by
  intro i j ij
  exact sum_le_sum_of_subset_of_nonneg (range_mono ij) (fun _ _ _ => Nat.zero_le _)

theorem succS (j : ℕ) : S (j+1) = S j + Nat.nth IsSafePrime j := by
  exact Finset.sum_range_succ _ _

/-- Even if there are finitely many safe primes, the zero tail of Nat.nth
is handled exactly by the second condition. -/
theorem first_iff (a m j : ℕ) (hm : 0 < m) :
    (∀ T : ℕ, ∃ n > T, n ≡ a [MOD m] ∧ First n (j+1)) ↔
      (a+S (j+1)).Coprime m ∧ 0 < Nat.nth IsSafePrime j := by
  constructor
  · intro often
    obtain ⟨n,hn,na,_,prime,none⟩ := often m
    have cp : (n+S (j+1)).Coprime m :=
      prime.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd hm f).not_gt (by omega))
    refine ⟨eq_coprime (na.symm.add_right _) cp,?_⟩
    by_cases hj : j=0
    · subst j
      have h := first97 1 (by decide)
      rw [show 1=0+1 by rfl,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at h
      rw [h]
      decide
    by_contra! hz
    rw [succS,show Nat.nth IsSafePrime j=0 by omega,add_zero] at prime
    exact none j (by omega) (by omega) prime
  · rintro ⟨cp,hj⟩ T
    have step (i : ℕ) (hi : i < j+1) : S i < S (j+1) := by
      have h := monoS (show i ≤ j by omega)
      rw [succS]
      omega
    obtain ⟨n,hn,e,prime,none⟩ := prescribe S (j+1) a m hm step cp T
    exact ⟨n,hn,e,by omega,prime,fun i _ hi => none i hi⟩

/-- The possible first-hit positions are unbounded precisely when there
are infinitely many safe primes. -/
theorem all_first_iff_infinite :
    (∀ j T : ℕ, ∃ n > T, First n (j+1)) ↔ (Set.ofPred IsSafePrime).Infinite := by
  constructor
  · intro all fin
    let j := fin.toFinset.card
    have h : ∀ T : ℕ, ∃ n > T, n ≡ 0 [MOD 1] ∧ First n (j+1) := by
      intro T
      obtain ⟨n,hn,h⟩ := all j T
      exact ⟨n,hn,Nat.modEq_one,h⟩
    have pos := ((first_iff 0 1 j (by decide)).mp h).2
    exact (Nat.lt_card_toFinset_of_nth_ne_zero pos.ne' fin).false
  · intro inf j T
    have pos := (Nat.nth_mem_of_infinite inf j).1.pos
    obtain ⟨n,hn,_,f⟩ := (first_iff 0 1 j (by decide)).mpr ⟨by simp, pos⟩ T
    exact ⟨n,hn,f⟩

end SafeWindows
#print axioms SafeWindows.prescribe
#print axioms SafeWindows.first_iff
#print axioms SafeWindows.all_first_iff_infinite
