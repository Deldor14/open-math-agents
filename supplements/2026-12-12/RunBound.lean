import EffectiveRuns

namespace SafeRunBound
open SafeRuns SafeWindows OMA.S_oeis_a066868 Finset

private theorem three_roots {F : Type} [Field F] (u v w x y z : F)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : u+x*v+x^2*w=0) (hy : u+y*v+y^2*w=0) (hz : u+z*v+z^2*w=0) :
    w=0 ∧ v=0 := by
  have e1 : (x-y)*(v+(x+y)*w)=0 := by linear_combination hx - hy
  have e2 : (x-z)*(v+(x+z)*w)=0 := by linear_combination hx - hz
  have a := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr xy)
  have b := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr xz)
  have e : (y-z)*w=0 := by linear_combination a - b
  have c := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr yz)
  exact ⟨c,by simpa only [c,mul_zero,add_zero] using a⟩

private theorem polynomial {c A D N : ℕ}
    (run : ∀ i < N, Nat.nth IsSafePrime (c+i) = A+i*D) (n i : ℕ) (hi : i ≤ N) :
    2*(n+S (c+i)) + i*D = 2*(n+S c) + 2*i*A + i^2*D := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show c+i.succ=c+i+1 by omega,succS,run i (by omega)]
    have prev := ih (by omega)
    nlinarith only [prev]

private theorem atMost {c A D N p t n : ℕ} (a : Fin (2*t+1) → ℕ)
    (run : ∀ i < N, Nat.nth IsSafePrime (c+i) = A+i*D)
    (cop : A.Coprime D) (hp : p.Prime) (big : 2 < p)
    (bound : ∀ i, a i ≤ N)
    (sep : ∀ i j, i ≠ j → ¬ a i ≡ a j [MOD p]) :
    (univ.filter fun i => p ∣ n+S (c+a i)).card ≤ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let u : ZMod p := 2*((n:ZMod p)+S c)
  let v : ZMod p := 2*(A:ZMod p)-D
  have roots (i : Fin (2*t+1)) (h : p ∣ n+S (c+a i)) :
      u + (a i:ZMod p)*v + (a i:ZMod p)^2*D=0 := by
    have e := congrArg (fun z : ℕ => (z:ZMod p)) (polynomial run n (a i) (bound i))
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at e z
    dsimp only [u,v]
    linear_combination 2*z - e
  have diff (i j) (ne : i ≠ j) : (a i:ZMod p) ≠ a j :=
    fun e => sep i j ne ((ZMod.natCast_eq_natCast_iff _ _ _).mp e)
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨dzero,vzero⟩ := three_roots u v _ _ _ _ (diff _ _ ij) (diff _ _ ik) (diff _ _ jk)
    (roots i (mem_filter.mp hi).2) (roots j (mem_filter.mp hj).2) (roots k (mem_filter.mp hk).2)
  have pd := (ZMod.natCast_eq_zero_iff D p).mp dzero
  have pa2 : p ∣ 2*A := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_ofNat]
    exact (sub_eq_zero.mp vzero).trans dzero
  have pa := (hp.dvd_mul.mp pa2).resolve_left (fun f => big.not_ge (Nat.le_of_dvd (by decide) f))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pa,pd⟩) cop

def wheel (b : ℕ) := ∏ p ∈ b.primesLE, p

private theorem wheel_coprime {b p : ℕ} (hp : p.Prime) (h : b < p) :
    p.Coprime (wheel b) := by
  unfold wheel
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact hp.coprime_iff_not_dvd.mpr (fun f =>
    h.not_ge ((Nat.le_of_dvd (Nat.prime_of_mem_primesLE hq).pos f).trans (Nat.le_of_mem_primesLE hq)))

private theorem wheel_dvd {b p : ℕ} (hp : p.Prime) (h : p ≤ b) :
    p ∣ wheel b :=
  Finset.dvd_prod_of_mem (fun i => i) (Nat.mem_primesLE.mpr ⟨h,hp⟩)

private theorem small_prime {c A D N b n r : ℕ}
    (run : ∀ i < N, Nat.nth IsSafePrime (c+i) = A+i*D)
    (pr : ∀ i < b, Nat.Prime (A+i*D)) (large : b < A)
    (hit : n+S c+r*A ≡ 1 [MOD wheel b]) (j : ℕ) (hi : r+j*wheel b ≤ N) :
    ∀ p : ℕ, p.Prime → p ≤ b → ¬p ∣ n+S (c+(r+j*wheel b)) := by
  intro p hp le div
  have pd := forced_step pr large hp le
  have pw := wheel_dvd hp le
  have vals (i : ℕ) (ub : i ≤ N) : S (c+i) ≡ S c+i*A [MOD p] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      have ei : A+i*D ≡ A [MOD p] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right pd i)).add_left A
      rw [show c+i.succ=c+i+1 by omega,succS,run i (by omega),Nat.succ_mul,← add_assoc (S c) (i*A) A]
      exact (ih (by omega)).add ei
  have jr : r+j*wheel b ≡ r [MOD p] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right pw j)).add_left r
  have e := ((vals _ hi).trans ((jr.mul_right A).add_left (S c))).add_left n
  rw [← add_assoc n (S c) (r*A)] at e
  exact hp.ne_one (Nat.eq_one_of_dvd_one (((e.trans (hit.of_dvd pw)).dvd_iff (dvd_refl _)).mp div))

private theorem run_window (t n c A D N b : ℕ)
    (_start : 0 < c) (slope : 0 < D) (large : b < A) (base : 7 ≤ b)
    (len : 2*t ≤ b) (room : b+(2*t+1)*wheel b ≤ N)
    (run : ∀ i < N, Nat.nth IsSafePrime (c+i) = A+i*D)
    (P : Finset ℕ) (primes : ∀ p ∈ P, Nat.Prime p) (size : P.card ≤ t) :
    ∃ k : ℕ, c ≤ k ∧ k ≤ c+N ∧ (n+S k).Coprime (210*∏ p ∈ P,p) := by
  have pr (i : ℕ) (hi : i < b) : (A+i*D).Prime := by
    have e := run i (by omega)
    have ne : Nat.nth IsSafePrime (c+i) ≠ 0 := by omega
    rw [← e]
    exact (Nat.nth_mem_of_ne_zero ne).1
  have pA : A.Prime := by simpa using pr 0 (by omega)
  have pAD : (A+D).Prime := by simpa using pr 1 (by omega)
  have cop : A.Coprime D := by
    apply pA.coprime_iff_not_dvd.mpr
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq pA pAD).mp (dvd_add (dvd_refl A) d)
    omega
  have pos : 0 < wheel b := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primesLE hp).pos)
  obtain ⟨r,hr,hit⟩ := reach (wheel b) (n+S c) A 1 pos (wheel_coprime pA large)
  let a := fun i : Fin (2*t+1) => r+i.val*wheel b
  have bound (i : Fin (2*t+1)) : a i ≤ N := by
    have h := Nat.mul_le_mul_right (wheel b) (show i.val ≤ 2*t by omega)
    rw [Nat.add_mul,one_mul] at room
    unfold a
    omega
  have sp (i : Fin (2*t+1)) := small_prime run pr large hit i.val (bound i)
  let bad := fun p : ℕ => univ.filter fun i => p ∣ n+S (c+a i)
  have count (p : ℕ) (hp : p.Prime) : (bad p).card ≤ 2 := by
    by_cases small : p ≤ b
    · have nil : bad p = ∅ := by
        apply filter_eq_empty_iff.mpr
        exact fun i _ => sp i p hp small
      simp [nil]
    apply atMost a run cop hp (by omega) bound
    intro i j ne e
    have eq := Nat.ModEq.cancel_right_of_coprime (wheel_coprime hp (by omega))
      (show i.val*wheel b ≡ j.val*wheel b [MOD p] from e.add_left_cancel' r)
    exact ne (Fin.ext (eq.eq_of_lt_of_lt (by omega) (by omega)))
  have many : (P.biUnion bad).card ≤ 2*t := by
    calc
      _ ≤ ∑ p ∈ P, (bad p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ P, 2 := sum_le_sum (fun p hp => count p (primes p hp))
      _ ≤ _ := by simp; omega
  have existsGood : ¬ (univ : Finset (Fin (2*t+1))) ⊆ P.biUnion bad := by
    intro h
    have := (card_le_card h).trans many
    simp at this
  obtain ⟨i,_,ok⟩ := Finset.not_subset.mp existsGood
  have wheelOk : (n+S (c+a i)).Coprime 210 := by
    by_contra fail
    obtain ⟨p,hp,pd,pw⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
    have pl : p ≤ 7 := hp.dvd_factorial.mp (pw.trans (by decide : 210 ∣ Nat.factorial 7))
    exact sp i p hp (pl.trans base) pd
  refine ⟨c+a i,by omega,Nat.add_le_add_left (bound i) _,Nat.coprime_mul_iff_right.mpr
    ⟨wheelOk,Nat.coprime_prod_right_iff.mpr ?_⟩⟩
  intro p hp
  exact ((primes p hp).coprime_iff_not_dvd.mpr
    (fun d => ok (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,d⟩⟩))).symm

def lengthNeeded (t : ℕ) :=
  let b := max 7 (2*t)
  2*b+1 + (2*t+1)*wheel b

/-- A finite certificate needing just one progression of consecutive safe
primes, independently of its common difference and initial value. -/
theorem one_block (t c a d : ℕ) (pos : 0 < d)
    (raw : ∀ i < lengthNeeded t, Nat.nth IsSafePrime (c+i) = a+i*d) :
    Window t (c+lengthNeeded t) := by
  let b := max 7 (2*t)
  let j := b+1
  let A := a+j*d
  let C := c+j
  let N := b+(2*t+1)*wheel b
  have hN : j+N = lengthNeeded t := by unfold lengthNeeded; dsimp only [N,j,b]; omega
  have large : b < A := by
    have := Nat.le_mul_of_pos_right j pos
    unfold A
    unfold j at *
    omega
  have run (i : ℕ) (hi : i < N) : Nat.nth IsSafePrime (C+i)=A+i*d := by
    dsimp only [A,C]
    rw [add_assoc,raw (j+i) (by omega),Nat.add_mul,add_assoc]
  intro n P pr size
  have start : 0 < C := by unfold C j; omega
  obtain ⟨k,lo,hi,ok⟩ := run_window t n C A d N b start pos large
    (le_max_left _ _) (le_max_right _ _) le_rfl run P pr size
  exact ⟨k,by omega,by unfold C at hi; omega,ok⟩

end SafeRunBound
#print axioms SafeRunBound.one_block
