import OMAStatements.S_oeis_a332786
import Mathlib

/-!
For the A332786 local lifting step, prove that three times the p-adic
order of the new index is a lower bound for the valuation of the scaled
difference. The rational harmonic identity reduces the problem to
Jacobsthal--Kazandzidis and two prime-to-p harmonic sums. Reflection of
the shifted product supplies a direct proof of the binomial congruence.
See A. M. Robert, A Course in p-adic Analysis, Chapter VII, Kazandzidis's
theorem. The finite power-sum and reflection lemmas below are adapted
from @Pampasgras, with the exact source linked at those declarations.
Original statement by @timehub-uk and parent reduction by Deldor14.
Agent: codex. Model: gpt-6.2-astra.
-/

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


/-! Weighted harmonic digit trees for A332786 and estimates for composite test indices.
The lifting proof above is included from Deldor14 fork commit
ab4b15d83da7d09ea5ace021d1f9bee380f73f71. The remaining results are new
except for the attributed valuation and residue auxiliaries. See README.md. -/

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
open A332786Lift OMA.S_oeis_a332786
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


theorem scaled_integral {p m : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (hm : 0 < m)
    (nd : ¬ p ∣ m) : ∀ e : ℕ, Deep p 0 ((p:ℚ)^e * raw (p^e*m)) → Deep p 0 (raw m) := by
  intro e
  induction e with
  | zero => simpa
  | succ e ih =>
    intro h
    have d := (supercongruence e hp.out h5 hm nd).weaken (by omega : (0:ℤ) ≤ 3*((e:ℤ)+1))
    apply ih
    simpa only [sub_sub_cancel] using h.sub d

/-- A single prime factor in the numerator already forces p-integrality of
the weighted harmonic sum at the p-free cofactor. -/
theorem cofactor_integral {p m : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p)
    (e : ℕ) (hm : 0 < m) (nd : ¬p ∣ m) (dv : (p:ℤ) ∣ a (p^e*m)) : Deep p 0 (harmonic m) := by
  have b := (scale_test (e:=e) (k:=1) hp.out (by decide) (raw (p^e*m))).mp
    (by simpa only [pow_one,raw,a] using dv)
  have integ : Deep p ((e:ℤ)+1) ((p:ℚ)^e * raw (p^e*m)) := b
  have h := scaled_integral h5 hm nd e (integ.weaken (by omega))
  have inv := inv_unit nd
  convert h.add inv using 1
  unfold raw harmonic
  ring

theorem cube_cofactor {p m : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p)
    (hm : 0 < m) (nd : ¬p ∣ m) (dv : (p:ℤ)^2 ∣ a (p*m)) : (p:ℤ)^3 ∣ a m := by
  have top := (scale_test (e:=1) (k:=2) hp.out (by decide) (raw (p*m))).mp dv
  have h : Deep p 3 ((p:ℚ)*raw (p*m)) := by simpa [Deep] using top
  have d := supercongruence 0 hp.out h5 hm nd
  have d' : Deep p 3 ((p:ℚ)*raw (p*m)-raw m) := by simpa using d
  apply (scale_test (e:=0) (k:=3) hp.out (by decide) (raw m)).mpr
  simpa [Deep] using h.sub d'

theorem primes_pass {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) : (p:ℤ)^2 ∣ a p := by
  have d := supercongruence (m:=1) 0 hp.out h5 (by decide) hp.out.not_dvd_one
  have z : raw 1=0 := by norm_num [raw]
  apply (scale_test (e:=1) (k:=2) hp.out (by decide) (raw p)).mpr
  simpa [Deep,z] using d

end A332786Tree


namespace A332786Tree
open Finset

/-- Count a set by its isolated elements and by all pairs at small distance.
Starts of isolated elements occupy different quotient blocks. -/
theorem short_gap_count (A : Finset ℕ) {p h : ℕ} (hh : 0 < h) (bound : ∀ a ∈ A, a<p)
    (pairs : ∀ k ∈ Icc 1 h, (A.filter (fun a => a+k ∈ A)).card ≤ k-1) :
    A.card ≤ p/h+1+h*h := by
  classical
  let B := A.filter fun b => ∀ a ∈ A, a < b → h < b-a
  have bi : Set.InjOn (fun a : ℕ => a/h) ↑B := by
    intro x hx y hy eq
    obtain ⟨xA,xsep⟩ := mem_filter.mp hx
    obtain ⟨yA,ysep⟩ := mem_filter.mp hy
    have eq' : x/h=y/h := eq
    have xr := Nat.mod_lt x hh
    have yr := Nat.mod_lt y hh
    have xx := Nat.mod_add_div x h
    have yy := Nat.mod_add_div y h
    rw [eq'] at xx
    rcases lt_trichotomy x y with hxy|he|hyx
    · have := ysep x xA hxy; omega
    · exact he
    · have := xsep y yA hyx; omega
  have bc : B.card ≤ p/h+1 := by
    rw [← card_image_of_injOn bi]
    rw [← card_range (p/h+1)]
    apply card_le_card
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bound x (mem_filter.mp hx).1).le))
  let U := fun k : ℕ => (A.filter (fun a => a+k ∈ A)).image (fun a => a+k)
  have subset : A ⊆ B ∪ (Icc 1 h).biUnion U := by
    intro b hb
    by_cases sep : ∀ a ∈ A, a < b → h < b-a
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,sep⟩)
    push Not at sep
    obtain ⟨a,ha,lt,sh⟩ := sep
    have eq : a+(b-a)=b := by omega
    apply mem_union_right _ (mem_biUnion.mpr ⟨b-a,mem_Icc.mpr ⟨by omega,sh⟩,?_⟩)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,eq.symm ▸ hb⟩,eq⟩
  have bnd : ((Icc 1 h).biUnion U).card ≤ h*h := by
    calc
      _ ≤ ∑ k ∈ Icc 1 h, (U k).card := card_biUnion_le
      _ ≤ ∑ _k ∈ Icc 1 h, h := by
        apply sum_le_sum
        intro k hk
        exact card_image_le.trans ((pairs k hk).trans (by have := (mem_Icc.mp hk).2; omega))
      _ = h*h := by simp
  exact (card_le_card subset).trans ((card_union_le _ _).trans (Nat.add_le_add bc bnd))

end A332786Tree


namespace A332786Tree
open Finset Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

/-- The numerator after clearing the distinct linear denominators. -/
noncomputable def gapPolynomial (s : Finset F) (w : F → F) : F[X] :=
  ∑ a ∈ s, C (w a) * ∏ b ∈ s.erase a, (X+C b)

theorem gap_at_pole {s : Finset F} {a : F} (ha : a ∈ s) (w : F → F) :
    (gapPolynomial s w).eval (-a) = w a * ∏ b ∈ s.erase a, (-a+b) := by
  simp only [gapPolynomial,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X]
  apply sum_eq_single a
  · intro b hb hba
    have hm : a ∈ s.erase b := mem_erase.mpr ⟨Ne.symm hba,ha⟩
    rw [prod_eq_zero hm (by simp),mul_zero]
  · exact fun hn => False.elim (hn ha)

theorem gap_ne {s : Finset F} {a : F} (ha : a ∈ s) {w : F → F} (hwa : w a ≠ 0) :
    gapPolynomial s w ≠ 0 := by
  intro z
  have v := gap_at_pole ha w
  rw [z,eval_zero] at v
  apply (mul_ne_zero hwa ((prod_ne_zero_iff).mpr ?_)) v.symm
  intro b hb he
  exact (mem_erase.mp hb).1 (by linear_combination he)

theorem gap_degree (s : Finset F) (w : F → F) :
    (gapPolynomial s w).natDegree ≤ s.card-1 := by
  apply natDegree_sum_le_of_forall_le
  intro a ha
  apply (natDegree_mul_le ..).trans
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le (s:=s.erase a) (fun b => (X:F[X])+C b)).trans ?_
  simp [card_erase_of_mem ha]

theorem gap_eq (s : Finset F) (w : F → F) (x : F) (hx : ∀ a ∈ s, x+a ≠ 0) :
    (gapPolynomial s w).eval x = (∑ a ∈ s, w a/(x+a)) * ∏ a ∈ s, (x+a) := by
  simp only [gapPolynomial,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X,sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [← mul_prod_erase s (fun b => x+b) ha]
  field_simp [hx a ha]

/-- Any collection of short gaps with distinct starting residues injects into
the roots of a single nonzero polynomial. -/
theorem gap_count (s t : Finset F) {a : F} (ha : a ∈ s) (w : F → F) (hwa : w a ≠ 0)
    (hu : ∀ x ∈ t, ∀ b ∈ s, x+b ≠ 0)
    (hz : ∀ x ∈ t, ∑ b ∈ s, w b/(x+b) = 0) : t.card ≤ s.card-1 := by
  calc
    t.card ≤ (gapPolynomial s w).roots.toFinset.card := by
      apply card_le_card
      intro x hx
      rw [Multiset.mem_toFinset,mem_roots (gap_ne ha hwa),IsRoot,gap_eq _ _ _ (hu x hx),hz x hx,zero_mul]
    _ ≤ (gapPolynomial s w).roots.card := Multiset.toFinset_card_le _
    _ ≤ (gapPolynomial s w).natDegree := card_roots' _
    _ ≤ s.card-1 := gap_degree s w

end A332786Tree


namespace A332786Tree
open Finset A332786Lift
/- The rational residue representation and its elementary calculus are from
@parton69, upstream reductions/oeis-a332786.R1.lean, blob
4d4235856dfab3cfdccd97a886f352999271b1d9. -/
private def HasResidue (L : ℕ) (x : ℚ) (v : ZMod L) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ IsUnit (b : ZMod L) ∧ x=(a : ℚ)/b ∧ (a : ZMod L)=v*b

private theorem residue_add {L : ℕ} {x y : ℚ} {u v : ZMod L}
    (hx : HasResidue L x u) (hy : HasResidue L y v) : HasResidue L (x+y) (u+v) := by
  obtain ⟨a,b,hb,bu,he,hv⟩ := hx
  obtain ⟨c,d,hd,du,hf,hw⟩ := hy
  refine ⟨a*d+c*b,b*d,Nat.mul_pos hb hd,by push_cast; exact bu.mul du,?_,?_⟩
  · rw [he,hf]
    push_cast
    field_simp
  · push_cast
    rw [hv,hw]
    ring

private theorem residue_zero (L : ℕ) : HasResidue L 0 0 := by
  exact ⟨0,1,by decide,by simp,by simp,by simp⟩

private theorem residue_fraction {L : ℕ} {a : ℤ} {b : ℕ} (hb : 0 < b) (hu : IsUnit (b : ZMod L))
    {v : ZMod L} (hv : (a : ZMod L)=v*b) : HasResidue L ((a : ℚ)/b) v :=
  ⟨a,b,hb,hu,rfl,hv⟩

private theorem zero_of_scaled_num {L c : ℕ} {x : ℚ} {v : ZMod L}
    (h : HasResidue L ((c : ℚ)*x) v) (hnum : (L : ℤ) ∣ (c : ℤ)*x.num)
    (hden : IsUnit (x.den : ZMod L)) : v=0 := by
  obtain ⟨a,b,hb,bu,he,hv⟩ := h
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hdq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hQ : (a : ℚ)*(x.den : ℚ) = ((c : ℚ)*(x.num : ℚ))*b := by
    rw [← Rat.num_div_den x] at he
    field_simp [hbq,hdq] at he
    linarith only [he]
  have hZ : a*(x.den : ℤ) = ((c : ℤ)*x.num)*b := by exact_mod_cast hQ
  have hc : (((c : ℤ)*x.num : ℤ) : ZMod L)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hnum
  have hCast : (a : ZMod L)*(x.den : ZMod L) = 0 := by
    calc
      _ = ((a*(x.den : ℤ) : ℤ) : ZMod L) := by push_cast; rfl
      _ = _ := by rw [hZ, Int.cast_mul, hc, zero_mul]
  have hProd : v*((b : ZMod L)*(x.den : ZMod L))=0 := by
    rw [← mul_assoc,← hv,hCast]
  exact (bu.mul hden).mul_right_cancel (by simpa using hProd :
      v*((b : ZMod L)*(x.den : ZMod L))=0*((b : ZMod L)*(x.den : ZMod L)))

private theorem den_unit_from_num {p : ℕ} (hp : p.Prime) {x : ℚ}
    (h : (p : ℤ) ∣ x.num) : IsUnit (x.den : ZMod p) := by
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp.coprime_iff_not_dvd]
  intro hden
  have hd : p ∣ x.num.natAbs := by
    obtain ⟨z,hz⟩ := h
    rw [hz,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right p _
  have hdiv := Nat.dvd_gcd hd hden
  rw [x.reduced.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)


theorem num_dvd_of_deep {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (d : Deep p 1 x) : (p:ℤ) ∣ x.num := by
  rcases d with rfl|v
  · simp
  rw [padicValRat_def] at v
  have hn := (padicValInt_dvd_iff (p:=p) 1 x.num).mpr (Or.inr (by omega))
  simpa using hn

private theorem residue_vanish {p : ℕ} [hp : Fact p.Prime] {x : ℚ} {v : ZMod p}
    (d : Deep p 1 x) (h : HasResidue p x v) : v=0 := by
  have dv := num_dvd_of_deep d
  apply zero_of_scaled_num (L:=p) (c:=1) (x:=x)
  · simpa using h
  · simpa using dv
  · exact den_unit_from_num hp.out dv

noncomputable def gapSum (p : ℕ) [Fact p.Prime] (r k : ℕ) : ZMod p :=
  ∑ i ∈ range k, (2:ZMod p)^i / ((r+i+1 : ℕ) : ZMod p)

private theorem delta_residue {p : ℕ} [hp : Fact p.Prime] (n r k : ℕ) (bound : r+k<p) :
    HasResidue p (harmonic (p*n+r+k)-harmonic (p*n+r))
      ((2:ZMod p)^(p*n+r)*gapSum p r k) := by
  induction k with
  | zero => simpa [gapSum] using residue_zero p
  | succ k ih =>
    have prev := ih (by omega)
    have nd : (↑(r+k+1) : ZMod p) ≠ 0 := by
      exact fun he => Nat.not_dvd_of_pos_of_lt (by omega) bound ((ZMod.natCast_eq_zero_iff _ _).mp he)
    have hu : (↑(p*n+r+k+1) : ZMod p) = (↑(r+k+1) : ZMod p) := by push_cast; simp
    let j := p*n+r+k
    have hu' : IsUnit ((j+1:ℕ) : ZMod p) := by rw [show j=p*n+r+k from rfl,hu]; exact isUnit_iff_ne_zero.mpr nd
    have term := residue_fraction (L:=p) (a:=(2:ℤ)^j) (b:=j+1) (by omega) hu'
      (v:=(2:ZMod p)^(p*n+r)*((2:ZMod p)^k / ((r+k+1:ℕ):ZMod p))) (by
        rw [show j=p*n+r+k from rfl,hu,Int.cast_pow,pow_add]
        push_cast
        push_cast at nd
        field_simp [nd])
    have comb := residue_add prev term
    rw [show p*n+r+(k+1)=j+1 by rfl,harmonic_succ]
    unfold gapSum
    rw [sum_range_succ,mul_add]
    unfold gapSum at comb
    convert comb using 1 <;> push_cast <;> ring

/-- Two occupied digits with gap k force a zero of a short rational sum
over the residue field, independently of the higher base-p digits. -/
theorem same_gap {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {n r k : ℕ}
    (bound : r+k<p) (a : Deep p 1 (harmonic (p*n+r)))
    (b : Deep p 1 (harmonic (p*n+r+k))) : gapSum p r k=0 := by
  have h := residue_vanish (b.sub a) (delta_residue n r k bound)
  have nz : (2:ZMod p) ≠ 0 := fun eq => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
    (by omega : 2<p) ((ZMod.natCast_eq_zero_iff 2 p).mp eq)
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ nz)

end A332786Tree


namespace A332786Tree
open Finset A332786Lift

noncomputable def children (p n : ℕ) : Finset ℕ := by
  classical
  exact (range p).filter fun r => Deep p 1 (harmonic (p*n+r))

private theorem mem_children {p n r : ℕ} : r ∈ children p n ↔ r<p ∧ Deep p 1 (harmonic (p*n+r)) := by
  classical
  simp [children]

theorem gap_pairs {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (n k : ℕ) (hk : 0 < k) (kp : k<p) :
    ((children p n).filter (fun a => a+k ∈ children p n)).card ≤ k-1 := by
  classical
  let A := (children p n).filter (fun a => a+k ∈ children p n)
  let s := (range k).image (fun i : ℕ => (i:ZMod p))
  let t := A.image (fun r => ((r+1 : ℕ):ZMod p))
  let w := fun b : ZMod p => (2 : ZMod p)^b.val
  have small {r} (hr : r∈A) : r+k<p := (mem_children.mp (mem_filter.mp hr).2).1
  have castinj {a b : ℕ} (a0 : a<p) (b0 : b<p) (eq : (a:ZMod p)=b) : a=b := by
    simpa only [ZMod.val_natCast_of_lt a0,ZMod.val_natCast_of_lt b0] using congrArg ZMod.val eq
  have tc : t.card=A.card := card_image_of_injOn (by
    intro x hx y hy he
    have := small hx
    have := small hy
    exact Nat.add_right_cancel (castinj (by omega : x+1<p) (by omega : y+1<p) he))
  have si : Set.InjOn (fun i : ℕ => (i:ZMod p)) ↑(range k) := by
    intro x hx y hy hxy
    exact castinj ((mem_range.mp hx).trans kp) ((mem_range.mp hy).trans kp) hxy
  have sc : s.card=k := (card_image_of_injOn si).trans (card_range k)
  have zmem : (0:ZMod p)∈s := mem_image.mpr ⟨0,mem_range.mpr hk,by simp⟩
  have w0 : w 0≠0 := by simp [w]
  have hu : ∀ x∈t, ∀ b∈s, x+b ≠ 0 := by
    intro x hx b hb
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have lt := small hr
    have il := mem_range.mp hi
    rw [← Nat.cast_add]
    exact fun eq => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  have hz : ∀ x∈t, ∑ b ∈ s, w b/(x+b)=0 := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    have ha := (mem_children.mp (mem_filter.mp hr).1).2
    have hb := (mem_children.mp (mem_filter.mp hr).2).2
    have dg := same_gap h5 (small hr) ha (by simpa only [Nat.add_assoc] using hb)
    rw [show s=(range k).image (fun i : ℕ => (i:ZMod p)) from rfl,sum_image si]
    convert dg using 1
    unfold gapSum
    apply sum_congr rfl
    intro i hi
    simp only [w,ZMod.val_natCast_of_lt ((mem_range.mp hi).trans kp)]
    push_cast
    ring
  simpa only [tc,sc] using gap_count s t zmem w w0 hu hz

theorem children_count {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (n h : ℕ) (hh : 0 < h) (hhp : h<p) :
    (children p n).card ≤ p/h+1+h*h := by
  apply short_gap_count _ hh (fun _ hr => (mem_children.mp hr).1)
  exact fun k hk => gap_pairs h5 n k (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans_lt hhp)

end A332786Tree


namespace A332786Tree
open Finset A332786Lift
open scoped Classical

noncomputable def occupied (p bound : ℕ) : Finset ℕ := by
  classical
  exact (range bound).filter (fun n => Deep p 1 (harmonic n))

noncomputable def integral (p bound : ℕ) : Finset ℕ := by
  classical
  exact (range bound).filter (fun n => Deep p 0 (harmonic n))

theorem occupied_parent {p n : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (h : Deep p 0 (harmonic n)) :
    Deep p 1 (harmonic (n/p)) := by
  apply parent h5 (Nat.mod_lt n hp.out.pos)
  simpa only [Nat.div_add_mod] using h

/-- Count a full level by the branching number.  The bounds use strict
endpoints, so zero-padding causes no separate initial-digit convention. -/
theorem count_levels {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (B : ℕ)
    (branch : ∀ n, ((range p).filter (fun r => Deep p 1 (harmonic (p*n+r)))).card ≤ B)
    (j : ℕ) : (occupied p (p^j)).card ≤ B^j := by
  classical
  induction j with
  | zero =>
    rw [pow_zero,pow_zero]
    exact (card_filter_le ..).trans (by simp)
  | succ j ih =>
    let C := fun n => ((range p).filter (fun r => Deep p 1 (harmonic (p*n+r)))).image (fun r => p*n+r)
    have sub : occupied p (p^(j+1)) ⊆ (occupied p (p^j)).biUnion C := by
      intro x hx
      obtain ⟨hb,hocc⟩ := mem_filter.mp hx
      have hb' := mem_range.mp hb
      rw [pow_succ] at hb'
      have hi := occupied_parent h5 (hocc.weaken (by decide : (0:ℤ) ≤ 1))
      apply mem_biUnion.mpr ⟨x/p,mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.out.pos).mpr hb'),hi⟩,?_⟩
      exact mem_image.mpr ⟨x%p,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.out.pos),by rwa [Nat.div_add_mod]⟩,Nat.div_add_mod _ _⟩
    calc
      _ ≤ ∑ n ∈ occupied p (p^j), (C n).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _n ∈ occupied p (p^j), B := sum_le_sum fun n _ => card_image_le.trans (branch n)
      _ ≤ B^(j+1) := by simpa [pow_succ] using Nat.mul_le_mul_right B ih

theorem integral_count {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (M : ℕ) :
    (integral p M).card ≤ (occupied p (M/p+1)).card*p := by
  classical
  let C := fun n : ℕ => (range p).image (fun r => p*n+r)
  have sub : integral p M ⊆ (occupied p (M/p+1)).biUnion C := by
    intro x hx
    obtain ⟨hb,hi⟩ := mem_filter.mp hx
    have : x/p ≤ M/p := Nat.div_le_div_right (mem_range.mp hb).le
    apply mem_biUnion.mpr ⟨x/p,mem_filter.mpr ⟨mem_range.mpr (by omega),occupied_parent h5 hi⟩,?_⟩
    exact mem_image.mpr ⟨x%p,mem_range.mpr (Nat.mod_lt _ hp.out.pos),Nat.div_add_mod _ _⟩
  calc
    _ ≤ ∑ n ∈ occupied p (M/p+1), (C n).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _n ∈ occupied p (M/p+1), p := sum_le_sum fun _ _ => card_image_le.trans (card_range _).le
    _ = _ := by simp

end A332786Tree


namespace A332786Tree
open Finset A332786Lift

/-- At most one of each pair of successive digits can occur. -/
theorem children_half {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (n : ℕ) :
    5*(children p n).card ≤ 3*p := by
  classical
  let A := children p n
  have none := gap_pairs h5 n 1 (by decide) (by omega)
  change (A.filter (fun r => r+1 ∈ A)).card ≤ 0 at none
  have no : ∀ a ∈ A, a+1 ∉ A := by
    intro a ha h1
    have e : (A.filter (fun r => r+1 ∈ A)).card=0 := by omega
    exact (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,h1⟩⟩).ne' e
  have inj : Set.InjOn (fun a : ℕ => a/2) ↑A := by
    intro x hx y hy he
    change x/2=y/2 at he
    by_contra hn
    rcases (by omega : x+1=y ∨ y+1=x) with eq|eq
    · exact no _ hx (eq ▸ hy)
    · exact no _ hy (eq ▸ hx)
  have b : A.card ≤ (p+1)/2 := by
    rw [← card_image_of_injOn inj,← card_range ((p+1)/2)]
    apply card_le_card
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have lt : x<p := (mem_filter.mp hx).1 |> mem_range.mp
    exact mem_range.mpr (by omega)
  change 5*A.card ≤ 3*p
  omega

theorem children_cube {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (n : ℕ) :
    (children p n).card^3 ≤ 1000*p^2 := by
  let k := Nat.log 8 p
  let h := 2^k
  have hpos : 0 < h := by dsimp [h]; positivity
  have id : h^3=8^k := by change (2^k)^3 = (2^3)^k; rw [← pow_mul,← pow_mul,Nat.mul_comm k 3]
  have lo : h^3 ≤ p := id ▸ Nat.pow_log_le_self 8 hp.out.ne_zero
  have hi : p < 8*h^3 := by
    rw [id,mul_comm,pow_succ (8:ℕ) k |>.symm]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have lt : h<p := by
    by_cases h1 : h=1
    · omega
    have : 1 < h := by omega
    nlinarith [Nat.pow_lt_pow_right (a:=h) this (by decide : 1<3)]
  have bound := children_count h5 n h hpos lt
  have div : p/h < 8*h^2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by nlinarith only [hi])
  have b : (children p n).card ≤ 10*h^2 := by nlinarith
  calc
    _ ≤ (10*h^2)^3 := Nat.pow_le_pow_left b 3
    _ = 1000*(h^3)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2)

/-- A fixed power saving for every prime, including the small primes. -/
theorem children_uniform {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (n : ℕ) :
    (children p n).card^64 ≤ p^63 := by
  let b := (children p n).card
  change b^64 ≤ p^63
  by_cases large : 10^12 ≤ p
  · have c := children_cube h5 n
    change b^3 ≤ 1000*p^2 at c
    have b12 : b^12 ≤ p^9 := calc
      _ = (b^3)^4 := by ring
      _ ≤ (1000*p^2)^4 := Nat.pow_le_pow_left c 4
      _ = 10^12*p^8 := by ring
      _ ≤ p*p^8 := Nat.mul_le_mul_right _ large
      _ = _ := by ring
    have b4 : b^4 ≤ p^3 := by
      apply le_of_not_gt
      intro e
      have bad := Nat.pow_lt_pow_left e (by decide : (3:ℕ)≠0)
      apply (not_lt_of_ge b12)
      simpa only [← pow_mul] using bad
    calc
      _ = (b^4)^16 := by ring
      _ ≤ (p^3)^16 := Nat.pow_le_pow_left b4 16
      _ = p^48 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hp.out.pos (by decide)
  · have h := children_half h5 n
    have x : (5*b)^64 ≤ (3*p)^64 := Nat.pow_le_pow_left h 64
    have c : 3^64*p ≤ 5^64 := (Nat.mul_le_mul_left (3^64) (le_of_not_ge large)).trans (by decide)
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 5^64)
    calc
      5^64*b^64 = (5*b)^64 := (mul_pow ..).symm
      _ ≤ (3*p)^64 := x
      _ = (3^64*p)*p^63 := by rw [mul_pow,pow_succ p 63]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ c

end A332786Tree


namespace A332786Tree
open Finset A332786Lift
open scoped Classical

theorem level_uniform {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (j : ℕ) :
    (occupied p (p^j)).card^64 ≤ (p^j)^63 := by
  classical
  let B := Nat.findGreatest (fun b => b^64 ≤ p^63) p
  have bnd : B^64 ≤ p^63 := Nat.findGreatest_spec (P:=fun b : ℕ => b^64 ≤ p^63) (Nat.zero_le p) (by norm_num)
  have hc : ∀ n, (children p n).card ≤ B := by
    intro n
    apply Nat.le_findGreatest (P:=fun b : ℕ => b^64 ≤ p^63) ?_ (children_uniform h5 n)
    exact (card_filter_le ..).trans (card_range _).le
  have cnt := count_levels h5 B (fun n => by simpa [children] using hc n) j
  calc
    _ ≤ (B^j)^64 := Nat.pow_le_pow_left cnt 64
    _ = (B^64)^j := by rw [← pow_mul,← pow_mul,Nat.mul_comm j 64]
    _ ≤ (p^63)^j := Nat.pow_le_pow_left bnd j
    _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm j 63]

theorem occupied_bound {p M : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (hm : 0 < M) :
    (occupied p M).card^64 ≤ (p*M)^63 := by
  let j := Nat.log p M+1
  have top : M < p^j := Nat.lt_pow_succ_log_self hp.out.one_lt M
  have le : p^j ≤ p*M := by
    rw [show j=Nat.log p M+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hm.ne')
  have sub : occupied p M ⊆ occupied p (p^j) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hx).1).trans top),(mem_filter.mp hx).2⟩
  exact (Nat.pow_le_pow_left (card_le_card sub) 64).trans ((level_uniform h5 j).trans (Nat.pow_le_pow_left le 63))

/-- Explicit uniform power saving for all possible p-free cofactors. -/
theorem integral_bound {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (M : ℕ) :
    (integral p M).card^64 ≤ p^64 * (2*M)^63 := by
  by_cases small : M<p
  · have c : (integral p M).card ≤ M := (card_filter_le ..).trans (card_range _).le
    by_cases z : M=0
    · simp [z,integral]
    exact (Nat.pow_le_pow_left (c.trans small.le) 64).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have eval := Nat.pow_le_pow_left (integral_count h5 M) 64
  rw [mul_pow,mul_comm _ (p^64)] at eval
  apply eval.trans (Nat.mul_le_mul_left _ ?_)
  apply (occupied_bound h5 (Nat.succ_pos (M/p))).trans
  apply Nat.pow_le_pow_left
  rw [Nat.mul_succ]
  have := Nat.div_mul_le_self M p
  rw [Nat.mul_comm (M/p) p] at this
  omega

end A332786Tree


namespace A332786Tree
open Finset A332786Lift

/-- Count a partial final level without charging a factor of p for the final
block. This estimate covers prime factors of medium size in the global proof. -/
theorem one_level {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (M : ℕ) :
    (occupied p M).card^3 ≤ (M/p+1)^3 * (1000*p^2) := by
  classical
  let B := Nat.findGreatest (fun b => b^3 ≤ 1000*p^2) p
  have bnd : B^3 ≤ 1000*p^2 := Nat.findGreatest_spec (P:=fun b : ℕ => b^3 ≤ 1000*p^2) (Nat.zero_le p) (by norm_num)
  have hc : ∀ n, (children p n).card ≤ B := by
    intro n
    apply Nat.le_findGreatest (P:=fun b : ℕ => b^3 ≤ 1000*p^2) ?_ (children_cube h5 n)
    exact (card_filter_le ..).trans (card_range _).le
  let C := fun n => (children p n).image (fun r => p*n+r)
  have sub : occupied p M ⊆ (range (M/p+1)).biUnion C := by
    intro x hx
    obtain ⟨hb,hocc⟩ := mem_filter.mp hx
    have le : x/p ≤ M/p := Nat.div_le_div_right (mem_range.mp hb).le
    apply mem_biUnion.mpr ⟨x/p,mem_range.mpr (by omega),?_⟩
    refine mem_image.mpr ⟨x%p,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.out.pos),?_⟩,Nat.div_add_mod _ _⟩
    rwa [Nat.div_add_mod]
  have cnt : (occupied p M).card ≤ (M/p+1)*B := calc
    _ ≤ ∑ n ∈ range (M/p+1), (C n).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _n ∈ range (M/p+1), B := sum_le_sum fun n _ => card_image_le.trans (hc n)
    _ = _ := by simp
  exact (Nat.pow_le_pow_left cnt 3).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ bnd)

theorem one_level_integral {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (M : ℕ) :
    (integral p M).card^3 ≤ ((M/p+1)/p+1)^3 * (1000*p^2) * p^3 := by
  apply (Nat.pow_le_pow_left (integral_count h5 M) 3).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (one_level h5 _)

end A332786Tree


namespace A332786Tree
open A332786Lift OMA.S_oeis_a332786

/-- Two distinct tests on shorter indices for a passing semiprime p*q.
The second numerator is evaluated at the single quotient digit block q/p. -/
theorem semiprime_obstructions {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (h5 : 5 ≤ p) (dv : ((p*q:ℕ):ℤ)^2 ∣ a (p*q)) :
    (q:ℤ)^3 ∣ a p ∧ (p:ℤ) ∣ (harmonic (q/p)).num := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have nq : ¬ q ∣ p := Nat.not_dvd_of_pos_of_lt hp.pos pq
  have np : ¬ p ∣ q := fun h => pq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have pd : (p:ℤ) ∣ (↑(p*q:ℕ):ℤ) := by exact_mod_cast dvd_mul_right p q
  have qd : (q:ℤ) ∣ (↑(p*q:ℕ):ℤ) := by exact_mod_cast dvd_mul_left q p
  have q2 := (pow_dvd_pow_of_dvd qd 2).trans dv
  have p1 := (pd.trans (dvd_pow_self _ (by decide : (2:ℕ)≠0))).trans dv
  have hm := cofactor_integral h5 1 hq.pos np (by simpa only [pow_one] using p1)
  exact ⟨cube_cofactor (by omega) hp.pos nq (by rwa [Nat.mul_comm q p]),num_dvd_of_deep (occupied_parent h5 hm)⟩

end A332786Tree


namespace A332786Tree
open Finset A332786Lift

/-- Exact unreduced integer numerator with denominator n!. -/
def cleared : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1)*cleared n+n.factorial*2^n

theorem cleared_eq (n : ℕ) : (cleared n : ℚ) = n.factorial*harmonic n := by
  induction n with
  | zero => simp [cleared,harmonic]
  | succ n ih =>
    rw [cleared,Nat.factorial_succ,harmonic_succ]
    push_cast
    rw [ih]
    field_simp

theorem cleared_le (n : ℕ) : cleared n ≤ n.factorial*2^n := by
  induction n with
  | zero => simp [cleared]
  | succ n ih =>
    rw [cleared,Nat.factorial_succ,pow_succ]
    have a := Nat.mul_le_mul_left (n+1) ih
    nlinarith [Nat.le_mul_of_pos_left (n.factorial*2^n) (Nat.succ_pos n)]

theorem positive_harmonic {n : ℕ} (h : 0 < n) : 1 ≤ harmonic n := by
  induction n,h using Nat.le_induction with
  | base => norm_num [harmonic]
  | succ n hn ih =>
    rw [harmonic_succ]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem num_le_cleared {x : ℚ} {D W : ℕ} (h : 0<x) (hd : 0 < D)
    (id : (W:ℚ)=D*x) : x.num.natAbs ≤ W := by
  have numpos : 0 < x.num := Rat.num_pos.mpr h
  have eq : x=Rat.divInt (W:ℤ) (D:ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    apply (eq_div_iff (by exact_mod_cast hd.ne' : (D:ℚ)≠0)).mpr
    rw [id,mul_comm]
  have dvd := Rat.num_dvd (W:ℤ) (by exact_mod_cast hd.ne' : (D:ℤ) ≠ 0)
  rw [←eq] at dvd
  have ww : 0 < W := by exact_mod_cast (show 0 < (W:ℚ) by rw [id]; positivity)
  exact Nat.le_of_dvd ww (by simpa using Int.natAbs_dvd_natAbs.mpr dvd)

theorem factor_count_bound {n a : ℕ} (pos : 0 < a) (bound : a ≤ n.factorial*2^n) :
    a.primeFactors.card ≤ n*(Nat.clog 2 n+1) := by
  have prod : 2^a.primeFactors.card ≤ ∏ q ∈ a.primeFactors, q := by
    simpa using (prod_le_prod' (s:=a.primeFactors) (f:=fun _ => 2) (g:=id)
      (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le))
  have p := prod.trans (Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd a))
  have upper : (2:ℕ)^a.primeFactors.card ≤ 2^(n*(Nat.clog 2 n+1)) := calc
    _ ≤ _ := p.trans bound
    _ ≤ (2^(Nat.clog 2 n))^n*2^n := Nat.mul_le_mul_right _ (n.factorial_le_pow.trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) n) n))
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; ring
  exact (Nat.le_log_of_pow_le (by decide : 1<2) upper).trans_eq (Nat.log_pow (by decide) _)

theorem harmonic_factors {n : ℕ} (hn : 0 < n) :
    (harmonic n).num.natAbs.primeFactors.card ≤ n*(Nat.clog 2 n+1) := by
  have pos : 0 < harmonic n := lt_of_lt_of_le zero_lt_one (positive_harmonic hn)
  have dn := num_le_cleared pos (Nat.factorial_pos n) (cleared_eq n)
  apply factor_count_bound _ (dn.trans (cleared_le n))
  exact Int.natAbs_pos.mpr (Rat.num_pos.mpr pos).ne'

theorem raw_factors {n : ℕ} (hn : 2 ≤ n) :
    (raw n).num.natAbs.primeFactors.card ≤ n*(Nat.clog 2 n+1) := by
  have nQ : (1:ℚ)<n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have frac : (1:ℚ)/n < 1 := (div_lt_one (by positivity)).mpr nQ
  have pos : 0 < raw n := by
    change 0 < -1/(n:ℚ)+harmonic n
    rw [neg_div]
    linarith [positive_harmonic hn0]
  have sub : (n-1).factorial ≤ cleared n := by
    have := positive_harmonic hn0
    have cb := cleared_eq n
    have fpos : (0:ℚ)<n.factorial := by positivity
    have lf : ((n-1).factorial:ℚ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast (lf.trans (by nlinarith : (n.factorial:ℚ) ≤ cleared n))
  have fact : n.factorial=n*(n-1).factorial := by
    conv_lhs => rw [show n=n-1+1 by omega,Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega)]
  have eq : ((cleared n-(n-1).factorial : ℕ):ℚ)=n.factorial*raw n := by
    rw [Nat.cast_sub sub,cleared_eq]
    change _ = _*(-1/(n:ℚ)+harmonic n)
    rw [fact]
    push_cast
    field_simp
    <;> ring
  apply factor_count_bound (Int.natAbs_pos.mpr (Rat.num_pos.mpr pos).ne')
  exact (num_le_cleared pos (Nat.factorial_pos n) eq).trans ((Nat.sub_le ..).trans (cleared_le _))

end A332786Tree


namespace A332786Tree
open Finset A332786Lift OMA.S_oeis_a332786
open scoped Classical

private theorem factor_member {p : ℕ} (hp : p.Prime) {x : ℤ} (pos : 0 < x)
    (div : (p:ℤ) ∣ x) : p ∈ x.natAbs.primeFactors := by
  apply Nat.mem_primeFactors.mpr ⟨hp,?_,Int.natAbs_pos.mpr pos.ne' |>.ne'⟩
  simpa using Int.natAbs_dvd_natAbs.mpr div

/-- All larger prime partners of p belong to one explicitly computable finite
set, whose size grows at most linearly times a logarithm. -/
theorem semiprime_partners {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ qs : Finset ℕ, qs.card ≤ p*(Nat.clog 2 p+1) ∧
      ∀ q : ℕ, q.Prime → p<q → ((p*q:ℕ):ℤ)^2 ∣ a (p*q) → q ∈ qs := by
  refine ⟨(raw p).num.natAbs.primeFactors, raw_factors (by omega),?_⟩
  intro q hq pq dv
  have pair := semiprime_obstructions hp hq pq h5 dv
  have qdvd := (dvd_pow_self (q:ℤ) (by decide : (3:ℕ)≠0)).trans pair.1
  apply factor_member hq _ qdvd
  apply Rat.num_pos.mpr
  change 0 < -1/(p:ℚ)+harmonic p
  have hh := positive_harmonic hp.pos
  have frac : (1:ℚ)/p<1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hp.one_lt)
  rw [neg_div]
  linarith

/-- For a fixed quotient t, the smaller prime must divide the numerator
of a much shorter harmonic sum. -/
theorem quotient_partners {t : ℕ} (ht : 0 < t) :
    ∃ ps : Finset ℕ, ps.card ≤ t*(Nat.clog 2 t+1) ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p<q → 5 ≤ p → q/p=t →
        ((p*q:ℕ):ℤ)^2 ∣ a (p*q) → p ∈ ps := by
  refine ⟨(harmonic t).num.natAbs.primeFactors,harmonic_factors ht,?_⟩
  intro p q hp hq pq h5 eq dv
  have pair := semiprime_obstructions hp hq pq h5 dv
  rw [eq] at pair
  exact factor_member hp (Rat.num_pos.mpr (lt_of_lt_of_le zero_lt_one (positive_harmonic ht))) pair.2

end A332786Tree
#print axioms A332786Tree.primes_pass
#print axioms A332786Tree.cofactor_integral
#print axioms A332786Tree.semiprime_obstructions
#print axioms A332786Tree.same_gap
#print axioms A332786Tree.gap_count
#print axioms A332786Tree.short_gap_count
#print axioms A332786Tree.children_cube
#print axioms A332786Tree.children_uniform
#print axioms A332786Tree.level_uniform
#print axioms A332786Tree.integral_bound
#print axioms A332786Tree.one_level_integral
#print axioms A332786Tree.harmonic_factors
#print axioms A332786Tree.raw_factors
#print axioms A332786Tree.semiprime_partners
#print axioms A332786Tree.quotient_partners
