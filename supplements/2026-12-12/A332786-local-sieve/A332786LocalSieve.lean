import OMAStatements.S_oeis_a332786
import Mathlib

/-! A332786: complete local obstructions at 62 primes. Deldor14, Codex gpt-6.2-astra. The accompanying README credits the proofs and precedents. -/

namespace A332786Lift
open Finset

/-- Twice n times the truncated logarithm, before subtracting its constant. -/
def weighted (n : ℕ) : ℚ := n*∑ j ∈ Icc 1 n, (1+(n.choose j:ℚ))/j

private theorem choose_step (n k : ℕ) :
    (n.choose k:ℚ)/(k+1) = ((n+1).choose (k+1):ℚ)/(n+1) := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast Nat.add_one_mul_choose_eq n k

private theorem identity_range (n : ℕ) :
    ∑ k ∈ range n, (1+(n.choose (k+1):ℚ))/(k+1) =
      2*∑ k ∈ range n, (2:ℚ)^k/(k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ∑ k ∈ range n, (1+((n+1).choose (k+1):ℚ))/(k+1) =
        ∑ k ∈ range n, (1+(n.choose (k+1):ℚ))/(k+1) +
        ∑ k ∈ range n, (n.choose k:ℚ)/(k+1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    have row : ∑ k ∈ range (n+1), (n.choose k:ℚ)/(k+1) = ((2:ℚ)^(n+1)-1)/(n+1) := by
      simp_rw [choose_step,← sum_div]
      congr 1
      have total : (∑ j ∈ range (n+1+1), ((n+1).choose j:ℚ)) = 2^(n+1) := by
        exact_mod_cast Nat.sum_range_choose (n+1)
      rw [sum_range_succ'] at total
      simp only [Nat.choose_zero_right,Nat.cast_one] at total
      linarith
    rw [sum_range_succ] at row
    rw [sum_range_succ,step,ih,sum_range_succ (fun k : ℕ => (2:ℚ)^k/(k+1))]
    simp only [Nat.choose_self,Nat.cast_one,Nat.cast_succ] at *
    rw [pow_succ] at row
    linear_combination row

theorem weighted_eq (n : ℕ) : weighted n =
    2*n*∑ k ∈ Icc 1 n, (2:ℚ)^(k-1)/k := by
  have shift (f : ℕ → ℚ) : ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k+1) := by
    rw [show Icc 1 n = (range n).image (fun k => k+1) by
      ext k
      simp only [mem_Icc,mem_image,mem_range]
      constructor
      · intro h; exact ⟨k-1,by omega,by omega⟩
      rintro ⟨j,hj,rfl⟩; omega]
    exact sum_image (fun _ _ _ _ => Nat.add_right_cancel)
  unfold weighted
  rw [shift,shift]
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  rw [identity_range]; ring

end A332786Lift

namespace A332786Lift
open Finset

/-- Membership of a rational in the p-adic ball of valuation at least e,
with zero included at every depth. -/
def Deep (p : ℕ) (e : ℤ) (x : ℚ) : Prop := x=0 ∨ e ≤ padicValRat p x

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}

theorem deep_zero (p : ℕ) (a : ℤ) : Deep p a 0 := Or.inl rfl
theorem Deep.weaken (h : Deep p a x) (le : b≤a) : Deep p b x :=
  h.imp_right fun v => le.trans v
theorem deep_exact (p : ℕ) (x : ℚ) : Deep p (padicValRat p x) x := Or.inr le_rfl

theorem Deep.add (h : Deep p a x) (g : Deep p a y) : Deep p a (x+y) := by
  rcases h with rfl|hx
  · simpa using g
  rcases g with rfl|hy
  · exact Or.inr (by simpa using hx)
  by_cases z : x+y=0
  · exact Or.inl z
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add z))

theorem Deep.neg (h : Deep p a x) : Deep p a (-x) := by simpa [Deep] using h
theorem Deep.sub (h : Deep p a x) (g : Deep p a y) : Deep p a (x-y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Deep.mul (h : Deep p a x) (g : Deep p b y) : Deep p (a+b) (x*y) := by
  by_cases x0 : x=0
  · simp [x0,Deep]
  by_cases y0 : y=0
  · simp [y0,Deep]
  exact Or.inr (by rw [padicValRat.mul x0 y0]; exact add_le_add (h.resolve_left x0) (g.resolve_left y0))

theorem deep_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (a : ℤ)
    (h : ∀ i ∈ s, Deep p a (f i)) : Deep p a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Deep]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem deep_nat (p n : ℕ) : Deep p 0 n := Or.inr (zero_le_padicValRat_of_nat _)
theorem deep_dvd {n t : ℕ} (h : p^t ∣ n) : Deep p t n := by
  rcases (padicValNat_dvd_iff t n).mp h with rfl|le
  · exact Or.inl (by simp)
  exact Or.inr (by simpa only [padicValRat.of_nat,Nat.cast_le] using le)

theorem inv_unit {n : ℕ} (h : ¬ p ∣ n) : Deep p 0 (n:ℚ)⁻¹ :=
  Or.inr (by simp [padicValRat.inv,padicValNat.eq_zero_of_not_dvd h])

theorem Deep.times_unit (h : Deep p a x) (g : Deep p 0 y) : Deep p a (x*y) := by
  simpa only [add_zero] using h.mul g

theorem deep_of_mul_unit {x y : ℚ} (h : Deep p a (x*y)) (u : padicValRat p y=0) (hy : y ≠ 0) :
    Deep p a x := by
  by_cases hx : x=0
  · exact Or.inl hx
  have v := h.resolve_left (mul_ne_zero hx hy)
  exact Or.inr (by simpa only [padicValRat.mul hx hy,u,add_zero] using v)

end A332786Lift

/-!
The reflection bijection, totient bound and modular inverse-square power sum
are from @Pampasgras, oeis-a246133.R1.H2.R1 in open-math-agents.
https://github.com/lefttosolve2/open-math-agents/blob/a091a0f1e91cb5b6f0fe8f44a1ca3f22f43283e5/reductions/oeis-a246133.R1.H2.R1.lean
The additive reflection statement uses the same bijection.
-/
namespace A332786Lift
open Finset
theorem prod_filter_reflect {R : Type*} [CommMonoid R] (p N : ℕ) (hpN : p ∣ N) (f : ℕ → R) :
    ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), f (N - k) =
      ∏ k ∈ (range N).filter (fun k => ¬ p ∣ k), f k := by
  have hmem : ∀ k ∈ (range N).filter (fun k => ¬ p ∣ k),
      N - k ∈ (range N).filter (fun k => ¬ p ∣ k) := by
    intro k hk
    obtain ⟨hkN, hpk⟩ := Finset.mem_filter.1 hk
    have hkN' := Finset.mem_range.1 hkN
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hpk (dvd_zero p)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun h => hpk ?_⟩
    have h2 := Nat.dvd_sub hpN h
    rwa [Nat.sub_sub_self hkN'.le] at h2
  have hinv : ∀ k ∈ (range N).filter (fun k => ¬ p ∣ k), N - (N - k) = k := by
    intro k hk
    have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    omega
  exact Finset.prod_nbij' (fun k => N - k) (fun k => N - k) hmem hmem hinv hinv (fun _ _ => rfl)

theorem sum_filter_reflect {R : Type*} [AddCommMonoid R] (p N : ℕ) (hpN : p ∣ N) (f : ℕ → R) :
    ∑ k ∈ (range N).filter (fun k => ¬ p ∣ k), f (N - k) =
      ∑ k ∈ (range N).filter (fun k => ¬ p ∣ k), f k := by
  have hmem : ∀ k ∈ (range N).filter (fun k => ¬ p ∣ k),
      N - k ∈ (range N).filter (fun k => ¬ p ∣ k) := by
    intro k hk
    obtain ⟨hkN, hpk⟩ := Finset.mem_filter.1 hk
    have hkN' := Finset.mem_range.1 hkN
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hpk (dvd_zero p)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun h => hpk ?_⟩
    have h2 := Nat.dvd_sub hpN h
    rwa [Nat.sub_sub_self hkN'.le] at h2
  have hinv : ∀ k ∈ (range N).filter (fun k => ¬ p ∣ k), N - (N - k) = k := by
    intro k hk
    have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    omega
  exact Finset.sum_nbij' (fun k => N - k) (fun k => N - k) hmem hmem hinv hinv (fun _ _ => rfl)

theorem totient_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℕ) :
    j + 3 ≤ Nat.totient (p ^ (j + 1)) := by
  rw [Nat.totient_prime_pow_succ hp j]
  have h1 : j + 1 ≤ p ^ j := Nat.lt_pow_self (by omega)
  have h2 : 4 ≤ p - 1 := by omega
  calc j + 3 ≤ (j + 1) * 4 := by omega
    _ ≤ p ^ j * (p - 1) := Nat.mul_le_mul h1 h2

/-- Power sums are periodic modulo `M`. -/
theorem sum_range_mul_pow (M c e : ℕ) :
    ∑ k ∈ range (M * c), ((k : ℕ) : ZMod M) ^ e =
      (c : ZMod M) * ∑ k ∈ range M, ((k : ℕ) : ZMod M) ^ e := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    have h : ∀ x ∈ range M, (((M * c + x : ℕ)) : ZMod M) ^ e = ((x : ℕ) : ZMod M) ^ e := by
      intro x _
      push_cast
      simp
    rw [Finset.sum_congr rfl h]
    push_cast
    ring

/-- For `p ≥ 5` the sum of the `(φ(M) - 2)`-th powers over `ZMod M`, `M = p^(j+1)`, vanishes:
doubling permutes `ZMod M`, and `2^(φ(M) - 2) = 1/4` is not `1` because `3` is a unit. -/
theorem sum_zmod_pow_eq_zero (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℕ)
    [NeZero (p ^ (j + 1))] :
    ∑ x : ZMod (p ^ (j + 1)), x ^ (Nat.totient (p ^ (j + 1)) - 2) = 0 := by
  have hφ := totient_bound p hp hp5 j
  have h2c : Nat.Coprime 2 (p ^ (j + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))
  have h3c : Nat.Coprime 3 (p ^ (j + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_three hp).2 (by omega))
  obtain ⟨u, hu⟩ : ∃ u : (ZMod (p ^ (j + 1)))ˣ, (u : ZMod (p ^ (j + 1))) = 2 :=
    ⟨ZMod.unitOfCoprime 2 h2c, by simp⟩
  have h3u : IsUnit (3 : ZMod (p ^ (j + 1))) := by
    have := (ZMod.unitOfCoprime 3 h3c).isUnit
    simpa using this
  have hpow : (2 : ZMod (p ^ (j + 1))) ^ (Nat.totient (p ^ (j + 1)) - 2 + 2) = 1 := by
    have h := congrArg Units.val (ZMod.pow_totient u)
    rw [Units.val_pow_eq_pow_val, Units.val_one, hu] at h
    rwa [show Nat.totient (p ^ (j + 1)) - 2 + 2 = Nat.totient (p ^ (j + 1)) by omega]
  have hsum : ∑ x : ZMod (p ^ (j + 1)),
      ((u : ZMod (p ^ (j + 1))) * x) ^ (Nat.totient (p ^ (j + 1)) - 2) =
      ∑ x : ZMod (p ^ (j + 1)), x ^ (Nat.totient (p ^ (j + 1)) - 2) :=
    Equiv.sum_comp (Units.mulLeft u) (fun x => x ^ (Nat.totient (p ^ (j + 1)) - 2))
  simp only [mul_pow, ← Finset.mul_sum, hu] at hsum
  have h4 : (3 : ZMod (p ^ (j + 1))) *
      ∑ x : ZMod (p ^ (j + 1)), x ^ (Nat.totient (p ^ (j + 1)) - 2) = 0 := by
    linear_combination (-4 : ZMod (p ^ (j + 1))) * hsum +
      (∑ x : ZMod (p ^ (j + 1)), x ^ (Nat.totient (p ^ (j + 1)) - 2)) * hpow
  exact (IsUnit.mul_right_eq_zero h3u).1 h4

/-- `p^(j+1)` divides the sum of `k^(φ(p^(j+1)) - 2)` over the `k < p^(j+1) c` prime to `p`. -/
theorem dvd_sum_pow_filter (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (j c : ℕ) :
    p ^ (j + 1) ∣ ∑ k ∈ (range (p ^ (j + 1) * c)).filter (fun k => ¬ p ∣ k),
      k ^ (Nat.totient (p ^ (j + 1)) - 2) := by
  have : NeZero (p ^ (j + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
  have hφ := totient_bound p hp hp5 j
  have htot : p ^ (j + 1) ∣ ∑ k ∈ range (p ^ (j + 1) * c),
      k ^ (Nat.totient (p ^ (j + 1)) - 2) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [sum_range_mul_pow]
    have h2 : ∑ k ∈ range (p ^ (j + 1)),
        ((k : ℕ) : ZMod (p ^ (j + 1))) ^ (Nat.totient (p ^ (j + 1)) - 2) =
        ∑ x : ZMod (p ^ (j + 1)), x ^ (Nat.totient (p ^ (j + 1)) - 2) := by
      refine Finset.sum_nbij' (fun k => (k : ZMod (p ^ (j + 1)))) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
      · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)
      · intro x _; exact ZMod.natCast_zmod_val x
      · intro k _; rfl
    rw [h2, sum_zmod_pow_eq_zero p hp hp5 j, mul_zero]
  have hmult : p ^ (j + 1) ∣ ∑ k ∈ (range (p ^ (j + 1) * c)).filter (fun k => p ∣ k),
      k ^ (Nat.totient (p ^ (j + 1)) - 2) := by
    refine Finset.dvd_sum (fun k hk => ?_)
    have hpk := (Finset.mem_filter.1 hk).2
    exact (pow_dvd_pow_of_dvd hpk (j + 1)).trans (pow_dvd_pow k (by omega))
  have hsplit := Finset.sum_filter_add_sum_filter_not (range (p ^ (j + 1) * c))
    (fun k => p ∣ k) (fun k => k ^ (Nat.totient (p ^ (j + 1)) - 2))
  rw [← hsplit] at htot
  exact (Nat.dvd_add_right hmult).1 htot


end A332786Lift

namespace A332786Lift
open Finset
def unitsBelow (p L : ℕ) := (range L).filter (fun i => ¬ p ∣ i)

theorem inv_squares {p b L : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (b0 : 0 < b)
    (period : p^b ∣ L) : Deep p b (∑ i ∈ unitsBelow p L, (i:ℚ)⁻¹^2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b0.ne'
  obtain ⟨t,rfl⟩ := period
  let M := p^(j+1)
  let e := M.totient - 2
  have two : e+2=M.totient := by have := totient_bound p hp.out hp5 j; unfold e M; omega
  have base := deep_dvd (p:=p) (dvd_sum_pow_filter p hp.out hp5 j t)
  have v : Deep p (j+1:ℕ) (∑ i ∈ unitsBelow p (M*t), (i:ℚ)^e) := by
    simpa only [unitsBelow,Nat.cast_sum,Nat.cast_pow] using base
  have diff : Deep p (j+1:ℕ) (∑ i ∈ unitsBelow p (M*t), ((i:ℚ)⁻¹^2-(i:ℚ)^e)) := by
    apply deep_sum
    intro i hi
    have nd := (mem_filter.mp hi).2
    have iz : i ≠ 0 := by rintro rfl; exact nd (dvd_zero _)
    have cop : i.Coprime M := ((hp.out.coprime_iff_not_dvd.mpr nd).symm).pow_right _
    have congr := Nat.ModEq.pow_totient cop
    have one : 1 ≤ i^M.totient := Nat.one_le_pow _ _ (by omega)
    have dv : M ∣ i^M.totient-1 := (Nat.modEq_iff_dvd' one).mp congr.symm
    have g : Deep p (j+1:ℕ) ((i:ℚ)^M.totient-1) := by
      simpa only [Nat.cast_sub one,Nat.cast_one,Nat.cast_pow] using deep_dvd dv
    have f := (inv_unit nd).times_unit (inv_unit nd)
    have w := g.neg.times_unit f
    convert w using 1
    rw [←two,pow_add]
    field_simp
    <;> ring
  rw [sum_sub_distrib] at diff
  simpa only [sub_add_cancel] using diff.add v

theorem reflect_unit {p L i : ℕ} (period : p ∣ L) (hi : i ∈ unitsBelow p L) :
    i < L ∧ 0 < i ∧ ¬ p ∣ i ∧ ¬ p ∣ L-i := by
  obtain ⟨l,nd⟩ := mem_filter.mp hi
  have lt := mem_range.mp l
  have pos : 0 < i := by by_contra! h; exact nd (by rw [show i=0 by omega];exact dvd_zero _)
  refine ⟨lt,pos,nd,fun h => nd ?_⟩
  have := Nat.dvd_sub period h
  rwa [Nat.sub_sub_self lt.le] at this

theorem reflected_squares {p b L : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (b0 : 0 < b)
    (period : p^b ∣ L) :
    Deep p b (∑ i ∈ unitsBelow p L, ((i:ℚ)*(L-i:ℕ))⁻¹) := by
  have per := (dvd_pow_self p b0.ne').trans period
  have diff : Deep p b (∑ i ∈ unitsBelow p L, (((i:ℚ)*(L-i:ℕ))⁻¹+(i:ℚ)⁻¹^2)) := by
    apply deep_sum
    intro i hi
    obtain ⟨lt,pos,nd,rd⟩ := reflect_unit per hi
    have w := ((deep_dvd period).times_unit ((inv_unit nd).times_unit (inv_unit nd))).times_unit (inv_unit rd)
    convert w using 1
    rw [Nat.cast_sub lt.le]
    have ip : (i:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have lp : (L:ℚ)-(i:ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast lt.ne')
    field_simp
    <;> ring
  rw [sum_add_distrib] at diff
  simpa only [add_sub_cancel_right] using diff.sub (inv_squares hp5 b0 period)

theorem val_two {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : padicValRat p 2=0 := by
  change padicValRat p ((2:ℕ):ℚ)=0
  rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (show ¬p ∣ 2 from
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega))]
  rfl

theorem harmonic_block {p b L : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (b0 : 0 < b)
    (period : p^b ∣ L) : Deep p (2*(b:ℤ)) (∑ i ∈ unitsBelow p L, (i:ℚ)⁻¹) := by
  have per := (dvd_pow_self p b0.ne').trans period
  have ref := sum_filter_reflect p L per (fun i : ℕ => (i:ℚ)⁻¹)
  have eq : (∑ i ∈ unitsBelow p L, (i:ℚ)⁻¹)*2 =
      (L:ℚ)*∑ i ∈ unitsBelow p L, ((i:ℚ)*(L-i:ℕ))⁻¹ := by
    rw [mul_two]
    change (∑ i ∈ (range L).filter (fun i => ¬p∣i), (i:ℚ)⁻¹)+_ = _
    conv_lhs => rhs; rw [show (∑ i ∈ unitsBelow p L, (i:ℚ)⁻¹)=_ from ref.symm]
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨lt,pos,_,_⟩ := reflect_unit per hi
    rw [Nat.cast_sub lt.le]
    have ip : (i:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have lp : (L:ℚ)-(i:ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast lt.ne')
    field_simp
    <;> ring
  have h := (deep_dvd period).mul (reflected_squares hp5 b0 period)
  rw [← eq,←two_mul] at h
  exact deep_of_mul_unit h (val_two hp5) (by norm_num)

end A332786Lift

namespace A332786Lift
open Finset

private theorem product_linear {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (e : ℤ) (he : 0 ≤ e) (h : ∀ i ∈ s, Deep p e (f i)) :
    Deep p e ((∏ i ∈ s, (1+f i))-1) ∧
    Deep p (e+e) ((∏ i ∈ s, (1+f i))-1-∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Deep]
  | @insert i s hi ih =>
    obtain ⟨le,quad⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have fi := h i (mem_insert_self _ _)
    have err := fi.mul le
    rw [prod_insert hi,sum_insert hi]
    constructor
    · convert (le.add fi).add (err.weaken (by omega)) using 1 <;> ring
    convert quad.add err using 1 <;> ring

def shifted (p L A : ℕ) : ℚ := ∏ i ∈ unitsBelow p L, (1+(A:ℚ)/i)

/-- Reflection of the product gives the full relative Jacobsthal exponent.
The shift A and the reflected shift A+L may have different valuations. -/
theorem shifted_deep {p L A a b c : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (b0 : 0 < b)
    (c0 : 0 < c) (le : c ≤ a+b) (per : p^c ∣ L) (shift : p^b ∣ A)
    (total : p^a ∣ L+A) : Deep p (a+b+c : ℕ) (shifted p L A-1) := by
  let S := unitsBelow p L
  let P := shifted p L A
  let D := (A:ℚ)*((L:ℚ)+A)
  let t (i : ℕ) : ℚ := D*((i:ℚ)*(L-i:ℕ))⁻¹
  have hpL := (dvd_pow_self p c0.ne').trans per
  have hd : Deep p (a+b:ℕ) D := by
    have h := (deep_dvd shift).mul (deep_dvd total)
    simpa only [D,Nat.cast_add,add_comm (b:ℤ)] using h
  have terms (i : ℕ) (hi : i ∈ S) : Deep p (a+b:ℕ) (t i) := by
    obtain ⟨_,_,ni,nl⟩ := reflect_unit hpL hi
    simpa [t,mul_inv] using hd.times_unit ((inv_unit nl).times_unit (inv_unit ni))
  have small := (product_linear S t (a+b:ℕ) (by positivity) terms).2
  have linear : Deep p (a+b+c:ℕ) (∑ i ∈ S, t i) := by
    have h := hd.mul (reflected_squares hp5 c0 per)
    simpa only [Nat.cast_add,t,S,← mul_sum] using h
  have sq : (∏ i ∈ S, (1+t i)) = P*P := by
    have ref := prod_filter_reflect p L hpL (fun i : ℕ => 1+(A:ℚ)/i)
    change (∏ i ∈ S, (1+(A:ℚ)/(L-i:ℕ))) = P at ref
    conv_rhs => rhs; rw [← ref]
    change _ = (∏ i ∈ S, (1+(A:ℚ)/i))*(∏ i ∈ S, (1+(A:ℚ)/(L-i:ℕ)))
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    obtain ⟨lt,pos,_,_⟩ := reflect_unit hpL hi
    have ip : (i:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have lp : (L:ℚ)-(i:ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast lt.ne')
    dsimp [t,D]
    rw [Nat.cast_sub lt.le]
    field_simp
    <;> ring
  rw [sq] at small
  have sqDeep : Deep p (a+b+c:ℕ) ((P-1)*(P+1)) := by
    convert (small.weaken (show (↑(a+b+c:ℕ):ℤ) ≤ ↑(a+b:ℕ)+↑(a+b:ℕ) by omega)).add linear using 1
    ring
  have first : Deep p 1 (P-1) := by
    apply (product_linear S (fun i : ℕ => (A:ℚ)/i) (b:ℤ) (by positivity) ?_).1.weaken (by omega)
    intro i hi
    simpa only [div_eq_mul_inv] using (deep_dvd shift).times_unit (inv_unit (mem_filter.mp hi).2)
  have noTwo : ¬ Deep p 1 (2:ℚ) := by simp [Deep,val_two hp5]
  have no : ¬ Deep p 1 (P+1) := fun h => noTwo (by convert h.sub first using 1;ring)
  have nz : P+1 ≠ 0 := fun h => no (Or.inl h)
  have int : Deep p 0 (P+1) := by
    convert (first.weaken (show (0:ℤ)≤1 by decide)).add (deep_nat p 2) using 1
    push_cast; ring
  have val : padicValRat p (P+1)=0 := by
    have low := int.resolve_left nz
    have high : ¬ 1 ≤ padicValRat p (P+1) := fun h => no (Or.inr h)
    omega
  exact deep_of_mul_unit sqDeep val nz

end A332786Lift

namespace A332786Lift
open Finset

private theorem choose_product (A L : ℕ) :
    (((A+L).choose L:ℕ):ℚ) = ∏ i ∈ Icc 1 L, (1+(A:ℚ)/i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have inc : Icc 1 (L+1)=insert (L+1) (Icc 1 L) := by ext i; simp; omega
    rw [inc,prod_insert (by simp),←ih]
    have eq := Nat.add_one_mul_choose_eq (A+L) L
    have rational : ((A:ℚ)+L+1)*((A+L).choose L:ℚ) =
        ((A+(L+1)).choose (L+1):ℚ)*((L:ℚ)+1) := by exact_mod_cast eq
    push_cast
    field_simp
    linarith only [rational]

private theorem choose_scale {p : ℕ} (hp : 0 < p) (A L : ℕ) :
    ((p*(A+L)).choose (p*L):ℚ) =
      ((A+L).choose L:ℚ)*shifted p (p*L) (p*A) := by
  rw [mul_add,choose_product,choose_product]
  let S := Icc 1 (p*L)
  let f (i : ℕ) : ℚ := 1+(p*A:ℕ)/i
  have split := prod_filter_mul_prod_filter_not S (fun i => p ∣ i) f
  have yes : S.filter (fun i => p ∣ i) = (Icc 1 L).image (fun j => p*j) := by
    ext i
    simp only [S,mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨lo,hi⟩,j,rfl⟩
      exact ⟨j,⟨Nat.pos_of_mul_pos_left lo,(Nat.le_of_mul_le_mul_left hi hp)⟩,rfl⟩
    rintro ⟨j,⟨lo,hi⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hp lo,Nat.mul_le_mul_left _ hi⟩,dvd_mul_right _ _⟩
  have no : S.filter (fun i => ¬ p ∣ i) = unitsBelow p (p*L) := by
    ext i
    simp only [S,unitsBelow,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨⟨_,hi⟩,nd⟩
      exact ⟨lt_of_le_of_ne hi (fun e => nd (e ▸ dvd_mul_right p L)),nd⟩
    rintro ⟨lt,nd⟩
    exact ⟨⟨Nat.pos_of_ne_zero (fun e => nd (e ▸ dvd_zero _)),lt.le⟩,nd⟩
  change (∏ i ∈ S, f i) = _
  rw [←split,yes,no,prod_image (by intro j _ k _ h;exact Nat.eq_of_mul_eq_mul_left hp h)]
  congr 1
  apply prod_congr rfl
  intro i hi
  unfold f
  push_cast
  field_simp

private theorem divides_scaled {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n) :
    p^(padicValNat p n+1) ∣ p*n := by
  rw [pow_succ',Nat.mul_dvd_mul_iff_left hp.out.pos]
  exact (padicValNat_dvd_iff_le hn.ne').mpr le_rfl

private theorem choose_ratio_direct {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) {A L : ℕ}
    (hA : 0 < A) (hL : 0 < L) (le : padicValNat p L ≤ padicValNat p A) :
    Deep p (3+(padicValNat p (A+L):ℤ)+padicValNat p A+padicValNat p L)
    (((p*(A+L)).choose (p*L):ℚ)/((A+L).choose L:ℚ)-1) := by
  have z : ((A+L).choose L:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : L ≤ A+L)).ne'
  rw [choose_scale hp.out.pos, mul_div_cancel_left₀ _ z]
  have h := shifted_deep (p:=p) hp5 (b:=padicValNat p A+1) (by omega)
    (c:=padicValNat p L+1) (by omega) (a:=padicValNat p (A+L)+1) (by omega)
    (divides_scaled hL) (divides_scaled hA) (by rw [← mul_add, add_comm L A]; exact divides_scaled (by omega))
  convert h using 1 <;> push_cast <;> ring

/-- Jacobsthal--Kazandzidis relative congruence for a general binomial
coefficient, formulated in the p-adic valuation of rational numbers. -/
theorem choose_ratio {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) {j k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    Deep p (3+(padicValNat p (j+k):ℤ)+padicValNat p j+padicValNat p k)
    (((p*(j+k)).choose (p*j):ℚ)/((j+k).choose j:ℚ)-1) := by
  rcases le_total (padicValNat p j) (padicValNat p k) with le|le
  · have h := choose_ratio_direct hp5 hk hj le
    rw [add_comm k j] at h
    convert h using 1 <;> ring
  have h := choose_ratio_direct hp5 hj hk le
  rwa [mul_add,Nat.choose_symm_add (a:=p*j) (b:=p*k),Nat.choose_symm_add (a:=j) (b:=k),←mul_add]

end A332786Lift

namespace A332786Lift
open Finset

/-- The nonmultiples of p contribute three powers of the entire p-part of N. -/
theorem unit_contribution {p b N : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (b0 : 0 < b)
    (period : p^b ∣ N) : Deep p (3*(b:ℤ))
      (∑ i ∈ unitsBelow p N, (N:ℚ)*(1+(N.choose i:ℚ))/i) := by
  let S := unitsBelow p N
  have pN := (dvd_pow_self p b0.ne').trans period
  have ip {i} (hi : i ∈ S) : (i:ℚ) ≠ 0 := by
    exact_mod_cast (reflect_unit pN hi).2.1.ne'
  have choice {i : ℕ} (hi : i ∈ S) : Deep p b (N.choose i:ℚ) := by
    obtain ⟨lt,pos,nd,_⟩ := reflect_unit pN hi
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have id : ((N.choose i:ℚ)) = ((N:ℚ)*n.choose k)*(i:ℚ)⁻¹ := by
      rw [←div_eq_mul_inv,eq_div_iff (ip hi),hn,hk]
      exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
    rw [id]
    exact ((deep_dvd period).times_unit (deep_nat p _)).times_unit (inv_unit nd)
  have both : Deep p b (∑ i ∈ S, (1+(N.choose i:ℚ))*((i:ℚ)*(N-i:ℕ))⁻¹) := by
    simp_rw [add_mul,one_mul,sum_add_distrib]
    apply (reflected_squares hp5 b0 period).add
    apply deep_sum
    intro i hi
    obtain ⟨_,_,ni,nl⟩ := reflect_unit pN hi
    simpa only [mul_inv_rev] using (choice hi).times_unit ((inv_unit nl).times_unit (inv_unit ni))
  let f (i : ℕ) := (N:ℚ)*(1+(N.choose i:ℚ))/i
  have ref := sum_filter_reflect p N pN f
  change (∑ i ∈ S, f (N-i))=(∑ i ∈ S, f i) at ref
  have eq : (∑ i ∈ S, f i)*2 = ((N:ℚ)*N)*∑ i ∈ S, (1+(N.choose i:ℚ))*((i:ℚ)*(N-i:ℕ))⁻¹ := by
    rw [mul_two]
    conv_lhs => rhs; rw [show (∑ i ∈ S, f i)=_ from ref.symm]
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨lt,pos,_,_⟩ := reflect_unit pN hi
    have iz := ip hi
    have rz : (N:ℚ)-(i:ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast lt.ne')
    unfold f
    rw [Nat.choose_symm lt.le,Nat.cast_sub lt.le]
    field_simp
    <;> ring
  have h := ((deep_dvd period).mul (deep_dvd period)).mul both
  rw [←eq] at h
  apply deep_of_mul_unit _ (val_two hp5) (by norm_num)
  convert h using 1 <;> ring

end A332786Lift

namespace A332786Lift
open Finset

private theorem multiples_term {p n j : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hj : 0 < j) (le : j ≤ n) :
    Deep p (3*(1+(padicValNat p n:ℤ)))
      ((n:ℚ)*(((p*n).choose (p*j):ℚ)-(n.choose j:ℚ))/j) := by
  by_cases eq : j=n
  · simp [eq,Deep]
  let k := n-j
  have hk : 0<k := by unfold k; omega
  have hn : 0<n := by omega
  have sum : j+k=n := by unfold k;omega
  have ratio := choose_ratio hp5 hj hk
  rw [sum] at ratio
  have nz : (n.choose j:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos le).ne'
  let t := (n-1).choose (k-1)
  have bin : (n.choose j:ℚ)*k = (n:ℚ)*t := by
    have e := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hk] at e
    change _ = (n:ℚ)*((n-1).choose (k-1):ℚ)
    rw [← Nat.choose_symm le]
    exact_mod_cast e.symm
  have nj : Deep p (padicValNat p n) (n:ℚ) := Or.inr (by simp)
  have ji : Deep p (-(padicValNat p j:ℤ)) (j:ℚ)⁻¹ := Or.inr (by simp [padicValRat.inv])
  have ki : Deep p (-(padicValNat p k:ℤ)) (k:ℚ)⁻¹ := Or.inr (by simp [padicValRat.inv])
  have v := (((((ratio.mul nj).mul nj).mul ji).mul ki).times_unit (deep_nat p t))
  convert v using 1
  · ring
  have jz : (j:ℚ) ≠ 0 := by exact_mod_cast hj.ne'
  have kz : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  linear_combination (((p*n).choose (p*j):ℚ)-(n.choose j:ℚ))*bin

/-- All prime-to-p terms and the difference of the remaining terms have
valuation at least three times the p-adic order of the larger index. -/
theorem weighted_lift {p n : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hn : 0<n) :
    Deep p (3*(1+(padicValNat p n:ℤ))) (weighted (p*n)-weighted n) := by
  let G (N i : ℕ) := (N:ℚ)*(1+(N.choose i:ℚ))/i
  let S := Icc 1 (p*n)
  have form (N : ℕ) : weighted N = ∑ i ∈ Icc 1 N, G N i := by
    unfold weighted G
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => (mul_div_assoc ..).symm
  have yes : S.filter (fun i => p ∣ i) = (Icc 1 n).image (fun j => p*j) := by
    ext i
    simp only [S,mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨lo,hi⟩,j,rfl⟩
      exact ⟨j,⟨Nat.pos_of_mul_pos_left lo,Nat.le_of_mul_le_mul_left hi hp.out.pos⟩,rfl⟩
    rintro ⟨j,⟨lo,hi⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hp.out.pos lo,Nat.mul_le_mul_left _ hi⟩,dvd_mul_right _ _⟩
  have no : S.filter (fun i => ¬ p ∣ i) = unitsBelow p (p*n) := by
    ext i
    simp only [S,unitsBelow,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨⟨_,hi⟩,nd⟩
      exact ⟨lt_of_le_of_ne hi (fun e => nd (e ▸ dvd_mul_right p n)),nd⟩
    rintro ⟨lt,nd⟩
    exact ⟨⟨Nat.pos_of_ne_zero (fun e => nd (e ▸ dvd_zero _)),lt.le⟩,nd⟩
  have dec := sum_filter_add_sum_filter_not S (fun i => p ∣ i) (G (p*n))
  rw [yes,no,sum_image (by intro a _ b _ h;exact Nat.eq_of_mul_eq_mul_left hp.out.pos h)] at dec
  have diff : Deep p (3*(1+(padicValNat p n:ℤ))) (∑ j ∈ Icc 1 n, (G (p*n) (p*j)-G n j)) := by
    apply deep_sum
    intro j hj
    obtain ⟨pos,le⟩ := mem_Icc.mp hj
    convert multiples_term hp5 pos le using 1
    unfold G
    push_cast
    have pn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    field_simp
    <;> ring
  have dv : p^(padicValNat p n+1) ∣ p*n := by
    rw [pow_succ',Nat.mul_dvd_mul_iff_left hp.out.pos]
    exact (padicValNat_dvd_iff_le hn.ne').mpr le_rfl
  have rest := unit_contribution hp5 (by omega) dv
  have rest' : Deep p (3*(1+(padicValNat p n:ℤ))) (∑ i ∈ unitsBelow p (p*n), G (p*n) i) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_comm (padicValNat p n:ℤ)] using rest
  rw [sum_sub_distrib] at diff
  rw [form,form]
  change Deep p _ ((∑ i ∈ S, G (p*n) i)-_)
  rw [←dec]
  convert diff.add rest' using 1 <;> ring

end A332786Lift

namespace A332786Lift
open Finset

def raw (n : ℕ) : ℚ := (-1/n:ℚ)+∑ j ∈ Icc 1 n, (2:ℚ)^(j-1)/j

private theorem scale_identity {p m : ℕ} (j : ℕ) (hp : 0 < p) (hm : 0 < m) :
    ((p:ℚ)^j*raw (p^j*m))*(2*m) = weighted (p^j*m)-2 := by
  rw [weighted_eq,raw]
  push_cast
  have pn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have mn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  <;> ring

/-- The supercongruence for every prime-power tower over a p-adic unit m. -/
theorem supercongruence {p m : ℕ} (e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m)
    (nd : ¬ p ∣ m) : Deep p (3*((e:ℤ)+1))
      ((p:ℚ)^(e+1)*raw (p^(e+1)*m) - (p:ℚ)^e*raw (p^e*m)) := by
  letI : Fact p.Prime := ⟨hp⟩
  let n := p^e*m
  have pn : 0 < n := Nat.mul_pos (Nat.pow_pos hp.pos) hm
  have val : padicValNat p n=e := by
    unfold n
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hm.ne',padicValNat.eq_zero_of_not_dvd nd,
      padicValNat.prime_pow]
    simp
  have w := weighted_lift hp5 pn
  rw [val,add_comm 1] at w
  have u : padicValRat p (2*(m:ℚ))=0 := by
    rw [padicValRat.mul (by norm_num) (by exact_mod_cast hm.ne'),val_two hp5,padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd nd]; norm_num
  apply deep_of_mul_unit (y:=2*(m:ℚ)) _ u (by positivity)
  rw [sub_mul,scale_identity _ hp.pos hm,scale_identity _ hp.pos hm,sub_sub_sub_cancel_right]
  simpa only [n,pow_succ',mul_assoc] using w

end A332786Lift

namespace A332786Tree
open Finset A332786Lift
def harmonic (n : ℕ) : ℚ := ∑ j ∈ Icc 1 n, (2:ℚ)^(j-1)/j

theorem harmonic_succ (n : ℕ) : harmonic (n+1)=harmonic n+(2:ℚ)^n/(n+1) := by
  rw [harmonic,harmonic,Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  simp

/-- Removing the last base-p digit commutes with the weighted harmonic sum
up to a multiple of p after multiplication by p. -/
theorem prefix_zero {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (n : ℕ) :
    Deep p 1 ((p:ℚ)*harmonic (p*n)-harmonic n) := by
  by_cases hn : n=0
  · simp [hn,harmonic,Deep]
  have lift := weighted_lift h5 (Nat.pos_of_ne_zero hn)
  have id : weighted (p*n)-weighted n =
      ((p:ℚ)*harmonic (p*n)-harmonic n)*(2*(n:ℚ)) := by
    rw [weighted_eq,weighted_eq]
    unfold harmonic
    push_cast
    ring
  rw [id] at lift
  by_cases z : (p:ℚ)*harmonic (p*n)-harmonic n=0
  · exact Or.inl z
  have n0 : (n:ℚ)≠0 := by exact_mod_cast hn
  have u := lift.resolve_left (mul_ne_zero z (mul_ne_zero (by norm_num) n0))
  rw [padicValRat.mul z (mul_ne_zero (by norm_num) n0),
      padicValRat.mul (by norm_num) n0,val_two h5,padicValRat.of_nat] at u
  exact Or.inr (by omega)

theorem term_unit {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (nd : ¬ p ∣ n+1) :
    Deep p 0 ((2:ℚ)^n/(n+1)) := by
  rw [div_eq_mul_inv]
  exact (by exact_mod_cast deep_nat p (2^n) : Deep p 0 ((2:ℚ)^n)).times_unit
    (by simpa using inv_unit nd)

theorem digit_descent {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (n r : ℕ) (hr : r<p) :
    Deep p 1 ((p:ℚ)*harmonic (p*n+r)-harmonic n) := by
  induction r with
  | zero => simpa using prefix_zero h5 n
  | succ r ih =>
    have nd : ¬p ∣ p*n+r+1 := by
      rw [Nat.add_assoc,Nat.dvd_add_right (dvd_mul_right p n)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hr
    have q := (show Deep p 1 (p:ℚ) from Or.inr (by rw [padicValRat.self hp.out.one_lt])).times_unit
      (term_unit (p*n+r) nd)
    have h := (ih (by omega)).add q
    rw [show p*n+(r+1)=p*n+r+1 by omega,harmonic_succ]
    convert h using 1 <;> ring

theorem parent {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {n r : ℕ} (hr : r<p)
    (hi : Deep p 0 (harmonic (p*n+r))) : Deep p 1 (harmonic n) := by
  have a := (show Deep p 1 (p:ℚ) from Or.inr (by rw [padicValRat.self hp.out.one_lt])).times_unit hi
  simpa only [sub_sub_cancel] using a.sub (digit_descent h5 n r hr)

end A332786Tree

namespace A332786Tree
open A332786Lift
theorem occupied_parent {p n : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (h : Deep p 0 (harmonic n)) :
    Deep p 1 (harmonic (n/p)) := by
  apply parent h5 (Nat.mod_lt n hp.out.pos)
  simpa only [Nat.div_add_mod] using h

end A332786Tree
namespace A332786Band

def cleared (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => cleared D j + D/(j+1)*2^j

def goodAt (p t Q M D j u : ℕ) : Bool :=
  (j<t || u%Q != 0) &&
  (j≤1 || j%p==0 || (j*u)%M != D%M)

/-- Scan with a common factorial denominator, checking both obstructions at each index. -/
def scan (p t Q M D : ℕ) : ℕ → ℕ × Bool
  | 0 => (0,true)
  | j+1 =>
    let s := scan p t Q M D j
    let u := s.1+D/(j+1)*2^j
    (u, s.2 && goodAt p t Q M D (j+1) u)

theorem scan_num (p t Q M D n : ℕ) : (scan p t Q M D n).1 = cleared D n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [scan,cleared,ih]

theorem scan_good {p t Q M D n : ℕ} (h : (scan p t Q M D n).2=true)
    {j : ℕ} (pos : 0<j) (le : j≤n) : goodAt p t Q M D j (cleared D j)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,scan_num] at h
    rcases Nat.eq_or_lt_of_le le with rfl|smaller
    · exact h.2
    · exact ih h.1 (by omega)

def certified (p t k : ℕ) : Prop :=
  let B := p*t-1
  let D := B.factorial
  p^k ∣ D ∧ (scan p t (p^(k+1)) (p^(k+3)) D B).2=true ∧
    (p*cleared D (p-1)+D*2^(p-1)) % (p^(k+6)) ≠ D % (p^(k+6))

instance (p t k : ℕ) : Decidable (certified p t k) := inferInstanceAs (Decidable (_ ∧ _))

end A332786Band

namespace A332786Band
open A332786Lift A332786Tree Finset

theorem cleared_harmonic (B n : ℕ) (hn : n≤B) :
    (cleared B.factorial n:ℚ) = B.factorial * A332786Tree.harmonic n := by
  induction n with
  | zero => simp [cleared,A332786Tree.harmonic]
  | succ n ih =>
    rw [cleared,A332786Tree.harmonic_succ]
    push_cast
    rw [ih (by omega),Nat.cast_div (Nat.dvd_factorial (Nat.succ_pos n) hn) (by positivity)]
    push_cast
    field_simp
    <;> ring

theorem mod_of_deep {p k a b : ℕ} [hp : Fact p.Prime] (h : Deep p (k:ℤ) ((a:ℚ)-b)) :
    a % p^k = b % p^k := by
  have intD : Deep p k (((a:ℤ)-b:ℤ):ℚ) := by simpa using h
  have div : (p:ℤ)^k ∣ (a:ℤ)-b := by
    apply (padicValInt_dvd_iff k _).mpr
    rcases intD with hz|hh
    · exact Or.inl (by exact_mod_cast hz)
    · exact Or.inr (by simpa only [padicValRat.of_int,Nat.cast_le] using hh)
  have he : (b:ℤ) ≡ (a:ℤ) [ZMOD (p^k:ℕ)] :=
    Int.modEq_iff_dvd.mpr (by exact_mod_cast div)
  exact (Int.natCast_modEq_iff.mp he).symm

theorem scaled_to_mod {p k l D a b : ℕ} [Fact p.Prime] {x : ℚ}
    (hd : p^k ∣ D) (hx : Deep p l x) (h : (a:ℚ)-b=D*x) :
    a % p^(k+l) = b % p^(k+l) := by
  apply mod_of_deep
  rw [h,Nat.cast_add]
  exact (deep_dvd hd).mul hx

theorem band_bound {p t k : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (ht : 0 < t)
    (cert : certified p t k) : ∀ n : ℕ, Deep p 1 (A332786Tree.harmonic n) → n < t := by
  let B := p*t-1
  obtain ⟨hd,scanOk,_⟩ := cert
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    by_contra! lower
    have pos : 0 < n := by omega
    have par := occupied_parent h5 (h.weaken (by decide : (0:ℤ) ≤ 1))
    have parentSmall := ih (n/p) (Nat.div_lt_self pos hp.out.one_lt) par
    have nb : n≤B := by
      have := (Nat.div_lt_iff_lt_mul hp.out.pos).mp parentSmall
      dsimp [B]
      rw [mul_comm] at this
      omega
    have good := scan_good scanOk pos nb
    have q := (scaled_to_mod (k:=k) (l:=1) (D:=B.factorial) (a:=cleared B.factorial n)
      (b:=0) hd h (by simpa only [Nat.cast_zero,sub_zero] using cleared_harmonic B n nb))
    simp [goodAt,lower.not_gt] at good
    exact good.1 (by simpa using q)

theorem cofactor_fails {p t k m : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (ht : 0 < t)
    (cert : certified p t k) (hm : 1 < m) (nd : ¬ p ∣ m) (hv : Deep p 3 (raw m)) : False := by
  let B := p*t-1
  have hm0 : (m:ℚ)≠0 := by exact_mod_cast (by omega : m ≠ 0)
  have integ : Deep p 0 (A332786Tree.harmonic m) := by
    convert (hv.weaken (by decide : (0:ℤ)≤3)).add (inv_unit nd) using 1
    unfold A332786Tree.harmonic raw
    ring
  have par := band_bound h5 ht cert _ (occupied_parent h5 integ)
  have bound : m≤B := by
    have := (Nat.div_lt_iff_lt_mul hp.out.pos).mp par
    dsimp [B]
    rw [mul_comm] at this
    omega
  obtain ⟨hd,sc,_⟩ := cert
  have good := scan_good sc (by omega : 0 < m) bound
  have q := scaled_to_mod (k:=k) (l:=3) (D:=B.factorial) (a:=m*cleared B.factorial m)
    (b:=B.factorial) hd (hv.times_unit (deep_nat p m)) (by
      push_cast
      rw [cleared_harmonic B m bound]
      change _ = _*((-1/(m:ℚ)+A332786Tree.harmonic m)*m)
      field_simp
      <;> ring)
  have rem : m%p ≠ 0 := fun h => nd (Nat.dvd_of_mod_eq_zero h)
  simp [goodAt,hm.not_ge,rem] at good
  exact good.2 q

end A332786Band

namespace A332786Band
open A332786Tree A332786Lift OMA.S_oeis_a332786
/-- Numerator valuation criterion from Deldor14's A332786 mixed reduction,
blob 43b41ad2e98e2600c22cd657af65bb72f90dd0fa. -/
private theorem scale_test {p e k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
    (p : ℤ)^k ∣ x.num ↔
      (p : ℚ)^e * x = 0 ∨ (e:ℤ)+k ≤ padicValRat p ((p : ℚ)^e*x) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn : x.num ≠ 0 := by
    intro he
    apply hx
    simpa [he] using (Rat.num_div_den x).symm
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : (p:ℚ)^e*x ≠ 0 := mul_ne_zero (pow_ne_zero _ hpq) hx
  rw [or_iff_right hz, padicValRat.mul (pow_ne_zero _ hpq) hx,
    padicValRat.pow, padicValRat.self hp.one_lt, mul_one, padicValRat_def p x]
  constructor
  · intro hd
    have hnum := ((padicValInt_dvd_iff (p:=p) k x.num).mp hd).resolve_left hn
    have hn1 : (p : ℤ) ∣ x.num := (dvd_pow_self _ hk.ne').trans hd
    have hden : ¬ p ∣ x.den := by
      intro hq
      have ha : p ∣ x.num.natAbs := by
        obtain ⟨z,he⟩ := hn1
        rw [he, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_right p _
      exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd ha hq)
    rw [padicValNat.eq_zero_of_not_dvd hden]
    omega
  · intro h
    exact (padicValInt_dvd_iff (p:=p) k x.num).mpr (Or.inr (by omega))


theorem prime_fails_six {p t k : ℕ} [hp : Fact p.Prime] (ht : 0 < t)
    (cert : certified p t k) (v : Deep p 6 ((p:ℚ)*raw p)) : False := by
  let B := p*t-1
  obtain ⟨hd,_,hx⟩ := cert
  have pb : p-1 ≤ B := Nat.sub_le_sub_right (Nat.le_mul_of_pos_right p ht) 1
  have step := A332786Tree.harmonic_succ (p-1)
  have last : p-1+1=p := Nat.sub_add_cancel hp.out.one_le
  rw [last] at step
  have pz : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
  apply hx
  apply scaled_to_mod (k:=k) (l:=6) (D:=B.factorial) hd v
  push_cast
  rw [cleared_harmonic B (p-1) pb]
  change _ = _*((p:ℚ)*(-1/p+A332786Tree.harmonic p))
  rw [step]
  have den : (↑(p-1:ℕ):ℚ)+1=p := by exact_mod_cast last
  rw [den]
  field_simp
  <;> ring

/-- Descend any number of steps to fixed precision, including the zero difference. -/
theorem descend {p m : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (hm : 0 < m) (nd : ¬ p ∣ m)
    (a : ℕ) {l : ℤ} (prec : l≤3*((a:ℤ)+1)) (e : ℕ) (he : a≤e)
    (v : Deep p l ((p:ℚ)^e * raw (p^e*m))) : Deep p l ((p:ℚ)^a * raw (p^a*m)) := by
  induction e,he using Nat.le_induction with
  | base => exact v
  | succ e he ih =>
    apply ih
    have d := (supercongruence e hp.out h5 hm nd).weaken (by omega : l ≤ 3*((e:ℤ)+1))
    simpa only [sub_sub_cancel] using v.sub d

/-- The nonzero cofactor valuation is transported exactly at every exponent. -/
theorem cofactor_tower {p t k m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ht : 0 < t)
    (cert : certified p t k) (hm : 1 < m) (nd : ¬ p ∣ m) (e : ℕ) :
    raw (p^e*m) ≠ 0 ∧ padicValRat p (raw (p^e*m)) = padicValRat p (raw m)-e ∧
    padicValRat p (raw m) ≤ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hmpos : 0 < m := by omega
  have high : ¬ Deep p 3 (raw m) := cofactor_fails h5 ht cert hm nd
  have mn : raw m ≠ 0 := fun h => high (Or.inl h)
  let d := padicValRat p (raw m)
  have cut : d ≤ 2 := by by_contra! h; exact high (Or.inr (by omega))
  let F := fun j : ℕ => (p:ℚ)^j*raw (p^j*m)
  have diff : ∀ j : ℕ, Deep p 3 (F j-raw m) := by
    intro j
    induction j with
    | zero => simp [F,Deep]
    | succ j ih =>
      have s := (supercongruence j hp h5 hmpos nd).weaken (by omega : (3:ℤ) ≤ 3*((j:ℤ)+1))
      change Deep p 3 (F (j+1)-F j) at s
      simpa only [sub_add_sub_cancel] using s.add ih
  have low : Deep p d (F e) := by
    simpa only [sub_add_cancel] using ((diff e).weaken (by omega : d ≤ 3)).add (deep_exact p (raw m))
  have top : ¬ Deep p (d+1) (F e) := by
    intro hv
    have hv' := hv.sub ((diff e).weaken (by omega : d+1 ≤ 3))
    rw [sub_sub_cancel] at hv'
    have v := hv'.resolve_left mn
    change d+1 ≤ d at v
    omega
  have fn : F e ≠ 0 := fun h => top (Or.inl h)
  have nz : raw (p^e*m) ≠ 0 := fun h => fn (by simp [F,h])
  have lower := low.resolve_left fn
  have upper : ¬d+1 ≤ padicValRat p (F e) := fun h => top (Or.inr h)
  have v : padicValRat p (F e) = e + padicValRat p (raw (p^e*m)) := by
    change padicValRat p ((p:ℚ)^e * raw (p^e*m)) = _
    rw [padicValRat.mul (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) nz,
      padicValRat.pow,padicValRat.self hp.one_lt,mul_one]
  exact ⟨nz,by omega,cut⟩

/-- Among all multiples of a certified prime, only that prime can pass. -/
theorem excludes_multiples {p t k n : ℕ} (hp : p.Prime) (h5 : 5≤p) (ht : 0 < t)
    (cert : certified p t k) (dv : p∣n) (hn : p < n) : ¬ (n:ℤ)^2 ∣ a n := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,m,nd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) p hp.ne_one
  have he : 0 < e := by
    by_contra! h
    obtain rfl : e=0 := by omega
    simpa using nd (by simpa using dv)
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hz => nd (hz ▸ dvd_zero p))
  intro pass
  have divides : (p:ℤ)^e ∣ (((p^e*m:ℕ):ℤ)) := by push_cast; exact dvd_mul_right _ _
  have sub := (pow_dvd_pow_of_dvd divides 2).trans pass
  rw [←pow_mul] at sub
  have v : Deep p ((e:ℤ)+(e*2:ℕ)) ((p:ℚ)^e * raw (p^e*m)) :=
    (scale_test (e:=e) hp (by omega : 0 < e*2) _).mp sub
  by_cases unit : m=1
  · subst m
    have two : 2≤e := by
      by_contra! h
      obtain rfl : e=1 := by omega
      simp at hn
    have h := descend h5 (m:=1) (by decide) hp.not_dvd_one 1 (l:=6) (by decide) e (by omega)
      (v.weaken (by omega))
    exact prime_fails_six ht cert (by simpa using h)
  · have h := descend h5 hm nd 0 (l:=3) (by decide) e (Nat.zero_le _) (v.weaken (by omega))
    exact cofactor_fails h5 ht cert (by omega) nd (by simpa using h)

end A332786Band

namespace A332786Band
open OMA.S_oeis_a332786

/-- Each row gives the prime, the beginning of the closed band and a factorial exponent. -/
def parameters : List (ℕ × ℕ × ℕ) := [(7,1,0), (11,1,0), (13,7,6), (17,1,0), (31,16,15), (37,1,0), (43,1,0), (47,1,0), (53,50,49), (61,1,0), (67,1,0), (71,1,0), (79,1,0), (97,1,0), (101,1,0), (107,1,0), (109,1,0), (127,1,0), (139,1,0), (149,1,0), (191,1,0), (223,1,0), (227,1,0), (229,1,0), (233,1,0), (251,1,0), (263,1,0), (277,1,0), (281,1,0), (283,1,0), (347,1,0), (353,1,0), (359,1,0), (409,1,0), (433,1,0), (443,1,0), (467,1,0), (491,1,0), (503,1,0), (521,1,0), (541,1,0), (563,1,0), (569,1,0), (587,1,0), (593,1,0), (653,1,0), (661,1,0), (677,1,0), (691,1,0), (709,1,0), (751,1,0), (787,1,0), (811,1,0), (821,1,0), (827,1,0), (853,1,0), (857,1,0), (859,1,0), (911,1,0), (929,1,0), (967,1,0), (997,1,0)]

def verifiedPrimes : List ℕ := parameters.map Prod.fst

private def valid (r : ℕ × ℕ × ℕ) : Prop :=
  r.1.Prime ∧ 5≤r.1 ∧ 0 < r.2.1 ∧ certified r.1 r.2.1 r.2.2
private instance (r : ℕ × ℕ × ℕ) : Decidable (valid r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem all_valid : parameters.all (fun r => decide (valid r)) = true := by decide +kernel

theorem excluded {p n : ℕ} (h : p ∈ verifiedPrimes) (dv : p ∣ n) (lt : p < n) :
    ¬ (n:ℤ)^2 ∣ a n := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  have v : valid r := of_decide_eq_true (List.all_eq_true.mp all_valid r hr)
  exact excludes_multiples v.1 v.2.1 v.2.2.1 v.2.2.2 dv lt

theorem all_cofactor_towers {p m : ℕ} (h : p ∈ verifiedPrimes)
    (hm : 1 < m) (nd : ¬ p ∣ m) (e : ℕ) :
    A332786Lift.raw (p^e*m) ≠ 0 ∧
    padicValRat p (A332786Lift.raw (p^e*m)) = padicValRat p (A332786Lift.raw m)-e ∧
    padicValRat p (A332786Lift.raw m) ≤ 2 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  have v : valid r := of_decide_eq_true (List.all_eq_true.mp all_valid r hr)
  exact cofactor_tower v.1 v.2.1 v.2.2.1 v.2.2.2 hm nd e

theorem coprime_product {n : ℕ} (hn : 1 < n) (comp : ¬n.Prime) (pass : (n:ℤ)^2 ∣ a n) :
    n.Coprime verifiedPrimes.prod := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro p h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have v : valid r := of_decide_eq_true (List.all_eq_true.mp all_valid r hr)
  apply Nat.Coprime.symm
  apply v.1.coprime_iff_not_dvd.mpr
  intro dv
  have lt := lt_of_le_of_ne (Nat.le_of_dvd (by omega) dv) (fun eq => comp (eq ▸ v.1))
  exact excluded h dv lt pass

end A332786Band

#print axioms A332786Band.cleared_harmonic
#print axioms A332786Band.scan_good
#print axioms A332786Band.band_bound
#print axioms A332786Band.cofactor_fails
#print axioms A332786Band.prime_fails_six
#print axioms A332786Band.cofactor_tower
#print axioms A332786Band.excludes_multiples
#print axioms A332786Band.excluded
#print axioms A332786Band.all_cofactor_towers
#print axioms A332786Band.coprime_product
