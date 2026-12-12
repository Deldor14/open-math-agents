import Mathlib
import OMAStatements.S_oeis_a332786

/-! A332786 on prime-power towers. Deldor14, Codex gpt-6.2-astra. Sources and mathematical scope in README.md. -/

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

namespace A332786Tower

structure State where
  den : ℕ
  num : ℕ
  pow : ℕ
deriving DecidableEq, Repr

def advance (m j : ℕ) (s : State) : State :=
  ⟨(s.den*j)%m, (j*s.num+s.den*s.pow)%m, (2*s.pow)%m⟩

def block (m start : ℕ) (s : State) : ℕ → State
  | 0 => s
  | k+1 => advance m (start+k) (block m start s k)

def initial : State := ⟨1,0,1⟩

theorem block_append (m start a b : ℕ) (s : State) :
    block m start s (a+b) = block m (start+a) (block m start s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change advance m (start+(a+b)) (block m start s (a+b)) = advance m ((start+a)+b) _
    rw [ih,Nat.add_assoc]

theorem extendBlock {m n : ℕ} (size : ℕ) {s t : State}
    (prev : block m 1 initial n = s) (next : block m (1+n) s size = t) :
    block m 1 initial (n+size) = t := by rw [block_append,prev,next]

end A332786Tower

namespace A332786Tower
open A332786Lift Finset

/-- Factorial times the weighted harmonic sum, before reduction. -/
def cleared : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1)*cleared n+n.factorial*2^n

theorem cleared_eq (n : ℕ) :
    (cleared n : ℚ) = n.factorial * (∑ j ∈ Icc 1 n, (2:ℚ)^(j-1)/j) := by
  induction n with
  | zero => simp [cleared]
  | succ n ih =>
    rw [cleared,Nat.factorial_succ,sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    push_cast
    rw [ih]
    field_simp
    <;> ring

theorem block_correct (m n : ℕ) :
    let s := block m 1 initial n
    s.den ≡ n.factorial [MOD m] ∧ s.num ≡ cleared n [MOD m] ∧ s.pow ≡ 2^n [MOD m] := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hd,hu,he⟩ := ih
    simp only [block,advance,cleared,Nat.factorial_succ,pow_succ]
    rw [Nat.add_comm 1 n]
    exact ⟨(Nat.mod_modEq _ _).trans (by simpa only [mul_comm] using hd.mul_right (n+1)),
      (Nat.mod_modEq _ _).trans ((hu.mul_left _).add (hd.mul he)),
      (Nat.mod_modEq _ _).trans (by simpa only [mul_comm] using he.mul_left 2)⟩

/-- Lift the computational equality to a rational congruence, cancelling the factorial unit. -/
theorem digit_sound {p c : ℕ} (hp : p.Prime)
    (test : let s := block (p^5) 1 initial (p-1)
            (p*s.num+s.den*s.pow) % (p^5) = (s.den*(1+c*p^4)) % (p^5)) :
    Deep p 5 ((p:ℚ)*raw p - c*(p:ℚ)^4) := by
  letI : Fact p.Prime := ⟨hp⟩
  let n := p-1
  have pn : n+1=p := Nat.sub_add_cancel hp.one_le
  obtain ⟨hd,hu,he⟩ := block_correct (p^5) n
  have modEq : n.factorial*(1+c*p^4) ≡ p*cleared n+n.factorial*2^n [MOD p^5] :=
    (hd.mul_right _).symm.trans ((show _ ≡ _ [MOD p^5] from test.symm).trans
      ((hu.mul_left p).add (hd.mul he)))
  have div := (Int.natCast_modEq_iff.mpr modEq).dvd
  obtain ⟨k,hk⟩ := div
  have id : ((p:ℚ)*raw p - c*(p:ℚ)^4) * n.factorial = (p:ℚ)^5 * k := by
    have factors : ((p*cleared n+n.factorial*2^n:ℕ):ℚ) -
        ((n.factorial*(1+c*p^4):ℕ):ℚ) = (p:ℚ)^5*k := by exact_mod_cast hk
    rw [← factors]
    push_cast
    rw [cleared_eq]
    unfold raw
    conv_lhs => arg 1; arg 1; arg 2; arg 2; rw [← pn,sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    simp only [pn]
    have nz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [← pn] at nz ⊢
    push_cast at *
    field_simp
    <;> ring
  have nd : ¬ p ∣ n.factorial := fun h => (by omega : ¬ p ≤ n) (hp.dvd_factorial.mp h)
  have f_unit : padicValRat p (n.factorial:ℚ) = 0 := by
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd]
    rfl
  apply deep_of_mul_unit (y:=(n.factorial:ℚ)) _ f_unit (by positivity)
  rw [id]
  have dp : Deep p (5:ℤ) ((p:ℚ)^5) := by
    exact Or.inr (by rw [padicValRat.pow,padicValRat.self hp.one_lt]; norm_num)
  apply dp.times_unit
  right
  rw [padicValRat.of_int]
  positivity

end A332786Tower

namespace A332786Tower
open A332786Lift OMA.S_oeis_a332786

/-- Numerator valuation criterion from Deldor14's A332786 mixed reduction,
blob 43b41ad2e98e2600c22cd657af65bb72f90dd0fa. -/
theorem scale_test {p e k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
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


def scaled (p e : ℕ) := (p:ℚ)^e * raw (p^e)

theorem tower_mod_six {p e : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (he : 1 ≤ e) :
    Deep p 6 (scaled p e - (p:ℚ)*raw p) := by
  induction e, he using Nat.le_induction with
  | base => simp [scaled,Deep]
  | succ e he ih =>
    have step := supercongruence (m:=1) e hp.out h5 (by decide) hp.out.not_dvd_one
    have d : Deep p 6 (scaled p (e+1)-scaled p e) := by
      simpa only [scaled,Nat.mul_one] using step.weaken (by omega : (6:ℤ) ≤ 3*((e:ℤ)+1))
    simpa only [sub_add_sub_cancel] using d.add ih

theorem depth_iff {p e : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (he : 1 ≤ e) {k : ℤ} (hk : k≤6) :
    Deep p k (scaled p e) ↔ Deep p k ((p:ℚ)*raw p) := by
  have d := (tower_mod_six h5 he).weaken hk
  exact ⟨fun h => by simpa only [sub_sub_cancel] using h.sub d,
    fun h => by simpa only [sub_add_cancel] using d.add h⟩

/-- A composite prime-power exception exists for p precisely when the square itself is one. -/
theorem square_iff_fifth {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    ((p^2 : ℕ):ℤ)^2 ∣ a (p^2) ↔ (p:ℤ)^5 ∣ a p := by
  rw [Nat.cast_pow,← pow_mul]
  change (p:ℤ)^(2*2) ∣ (raw (p^2)).num ↔ (p:ℤ)^5 ∣ (raw p).num
  rw [scale_test (e:=2) hp.out (by decide),scale_test (e:=1) hp.out (by decide)]
  norm_num only [Nat.cast_ofNat,Nat.reduceMul,Int.reduceAdd,pow_one]
  exact depth_iff (e:=2) h5 (by decide) (k:=6) (by decide)

theorem square_of_power {p e : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (he : 2 ≤ e)
    (pass : ((p^e:ℕ):ℤ)^2 ∣ a (p^e)) : ((p^2:ℕ):ℤ)^2 ∣ a (p^2) := by
  rw [Nat.cast_pow,← pow_mul] at pass
  have d : Deep p ((e:ℤ)+(e*2:ℕ)) (scaled p e) :=
    (scale_test (e:=e) hp.out (by omega : 0 < e*2) (raw (p^e))).mp pass
  have v := (depth_iff h5 (by omega : 1 ≤ e) (k:=6) (by decide)).mp (d.weaken (by omega))
  apply (square_iff_fifth h5).mpr
  apply (scale_test (e:=1) hp.out (by decide : 0<5) (raw p)).mpr
  norm_num only [Nat.cast_ofNat,Int.reduceAdd,pow_one]
  exact v

theorem exact_tower {p e : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (he : 1 ≤ e)
    (nz : raw p ≠ 0) (hval : padicValRat p (raw p) < 5) :
    raw (p^e) ≠ 0 ∧ padicValRat p (raw (p^e)) = 1+padicValRat p (raw p)-e := by
  let d := padicValRat p (raw p)
  have pn : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
  have sn := mul_ne_zero pn nz
  have pv : padicValRat p ((p:ℚ)*raw p)=1+d := by
    rw [padicValRat.mul pn nz,padicValRat.self hp.out.one_lt]
  have low : Deep p (1+d) (scaled p e) :=
    (depth_iff h5 he (by omega : 1+d ≤ 6)).mpr (Or.inr pv.ge)
  have high : ¬ Deep p (2+d) (scaled p e) := by
    intro v
    have := ((depth_iff h5 he (by omega : 2+d ≤ 6)).mp v).resolve_left sn
    omega
  have nonzero : scaled p e ≠ 0 := fun h => high (Or.inl h)
  have rn : raw (p^e) ≠ 0 := fun h => nonzero (by simp [scaled,h])
  have lower := low.resolve_left nonzero
  have upper : ¬ 2+d ≤ padicValRat p (scaled p e) := fun h => high (Or.inr h)
  have vs : padicValRat p (scaled p e) = e + padicValRat p (raw (p^e)) := by
    rw [scaled,padicValRat.mul (pow_ne_zero _ pn) rn,padicValRat.pow,padicValRat.self hp.out.one_lt,mul_one]
  exact ⟨rn,by omega⟩

end A332786Tower

namespace A332786Tower

set_option maxHeartbeats 6000000

set_option maxRecDepth 10000

def digitTest (p c : ℕ) (s : State) : Prop :=
  (p*s.num+s.den*s.pow) % (p^5) = (s.den*(1+c*p^4)) % (p^5)
instance (p c : ℕ) (s : State) : Decidable (digitTest p c s) := inferInstanceAs (Decidable (_ = _))
private theorem digit_of_checkpoint {p c : ℕ} {s : State}
    (h : block (p^5) 1 initial (p-1) = s) (v : digitTest p c s) :
    digitTest p c (block (p^5) 1 initial (p-1)) := h.symm ▸ v

private theorem checkpoint_7_6 : block 16807 1 initial 6 = ⟨720, 9984, 64⟩ :=
  extendBlock 6 (rfl : block 16807 1 initial 0 = initial) (by decide +kernel)

theorem computed_7 : digitTest 7 1 (block (7^5) 1 initial (7-1)) :=
  digit_of_checkpoint checkpoint_7_6 (by decide +kernel)

private theorem checkpoint_16843_2048 : block 1355492887927563092443 1 initial 2048 = ⟨914612387681413889170, 1016712049389327907503, 1021755154599452804194⟩ :=
  extendBlock 2048 (rfl : block 1355492887927563092443 1 initial 0 = initial) (by decide +kernel)

private theorem checkpoint_16843_4096 : block 1355492887927563092443 1 initial 4096 = ⟨208863615044955614644, 584962972554343722148, 1028290916881557235975⟩ :=
  extendBlock 2048 checkpoint_16843_2048 (by decide +kernel)

private theorem checkpoint_16843_6144 : block 1355492887927563092443 1 initial 6144 = ⟨668345704036985720760, 28333491564556089674, 253841828467356072710⟩ :=
  extendBlock 2048 checkpoint_16843_4096 (by decide +kernel)

private theorem checkpoint_16843_8192 : block 1355492887927563092443 1 initial 8192 = ⟨985672654580658955411, 347951218428963653318, 688925439086980631540⟩ :=
  extendBlock 2048 checkpoint_16843_6144 (by decide +kernel)

private theorem checkpoint_16843_10240 : block 1355492887927563092443 1 initial 10240 = ⟨432906870915569504847, 255999833335830348819, 629389857534587100843⟩ :=
  extendBlock 2048 checkpoint_16843_8192 (by decide +kernel)

private theorem checkpoint_16843_12288 : block 1355492887927563092443 1 initial 12288 = ⟨519899673670686415822, 918644070286643044183, 137221203394283012397⟩ :=
  extendBlock 2048 checkpoint_16843_10240 (by decide +kernel)

private theorem checkpoint_16843_14336 : block 1355492887927563092443 1 initial 14336 = ⟨1203738713734675432683, 527182481671145011244, 1154505387241594246435⟩ :=
  extendBlock 2048 checkpoint_16843_12288 (by decide +kernel)

private theorem checkpoint_16843_16384 : block 1355492887927563092443 1 initial 16384 = ⟨492522491357937605574, 216550516753912878431, 155998442520453750774⟩ :=
  extendBlock 2048 checkpoint_16843_14336 (by decide +kernel)

private theorem checkpoint_16843_16842 : block 1355492887927563092443 1 initial 16842 = ⟨522521531550420813011, 401898379517620193347, 409167017253996689955⟩ :=
  extendBlock 458 checkpoint_16843_16384 (by decide +kernel)

theorem computed_16843 : digitTest 16843 808 (block (16843^5) 1 initial (16843-1)) :=
  digit_of_checkpoint checkpoint_16843_16842 (by decide +kernel)

private theorem checkpoint_2124679_2048 : block 43297879464872396318067159919399 1 initial 2048 = ⟨32021303748832635714143665073174, 730803963733120416471164751947, 21057493191888316007438427869153⟩ :=
  extendBlock 2048 (rfl : block 43297879464872396318067159919399 1 initial 0 = initial) (by decide +kernel)

private theorem checkpoint_2124679_4096 : block 43297879464872396318067159919399 1 initial 4096 = ⟨31438297715249168968303864989504, 9582352230136604746197246198256, 120563982004270417731858264622⟩ :=
  extendBlock 2048 checkpoint_2124679_2048 (by decide +kernel)

private theorem checkpoint_2124679_6144 : block 43297879464872396318067159919399 1 initial 6144 = ⟨35132320837559596252575057383982, 10153179936535492731442229604134, 33917046666272150777581391610363⟩ :=
  extendBlock 2048 checkpoint_2124679_4096 (by decide +kernel)

private theorem checkpoint_2124679_8192 : block 43297879464872396318067159919399 1 initial 8192 = ⟨35467034187297607550544772076693, 35022044548305093786643876296302, 15022198990392142139209942045190⟩ :=
  extendBlock 2048 checkpoint_2124679_6144 (by decide +kernel)

private theorem checkpoint_2124679_10240 : block 43297879464872396318067159919399 1 initial 10240 = ⟨28594619931957998377223344213026, 2199746124381830237311425872847, 38750950499941905619947694510241⟩ :=
  extendBlock 2048 checkpoint_2124679_8192 (by decide +kernel)

private theorem checkpoint_2124679_12288 : block 43297879464872396318067159919399 1 initial 12288 = ⟨28589845709381874480699310922502, 21774193091330792067109778558674, 4839196448166900903137661701778⟩ :=
  extendBlock 2048 checkpoint_2124679_10240 (by decide +kernel)

private theorem checkpoint_2124679_14336 : block 43297879464872396318067159919399 1 initial 14336 = ⟨12603538992200520540788065450079, 2496498947097776656067502312981, 38212591073781841607096237194035⟩ :=
  extendBlock 2048 checkpoint_2124679_12288 (by decide +kernel)

private theorem checkpoint_2124679_16384 : block 43297879464872396318067159919399 1 initial 16384 = ⟨14247443539300121484159886217296, 23093456029718060251925408367321, 14028346404470891717947745966255⟩ :=
  extendBlock 2048 checkpoint_2124679_14336 (by decide +kernel)

private theorem checkpoint_2124679_18432 : block 43297879464872396318067159919399 1 initial 18432 = ⟨35225039135071100662804065182450, 4535021527751438100774136021500, 35223412006689488273789660915754⟩ :=
  extendBlock 2048 checkpoint_2124679_16384 (by decide +kernel)

private theorem checkpoint_2124679_20480 : block 43297879464872396318067159919399 1 initial 20480 = ⟨5228171746136105527747811516809, 40404258927432597545696723216830, 34125207847986611603087373565625⟩ :=
  extendBlock 2048 checkpoint_2124679_18432 (by decide +kernel)

private theorem checkpoint_2124679_22528 : block 43297879464872396318067159919399 1 initial 22528 = ⟨18952274830156052067023375529369, 9859706941075880712858064161566, 20230764834820231114523851479387⟩ :=
  extendBlock 2048 checkpoint_2124679_20480 (by decide +kernel)

private theorem checkpoint_2124679_24576 : block 43297879464872396318067159919399 1 initial 24576 = ⟨3906884318838602724361170888773, 21050521131024363349866641902381, 9856443116921562795856775058241⟩ :=
  extendBlock 2048 checkpoint_2124679_22528 (by decide +kernel)

private theorem checkpoint_2124679_26624 : block 43297879464872396318067159919399 1 initial 26624 = ⟨1475715582093280220366586553747, 36914882851405197518909999349414, 31584291467247258630333832149250⟩ :=
  extendBlock 2048 checkpoint_2124679_24576 (by decide +kernel)

private theorem checkpoint_2124679_28672 : block 43297879464872396318067159919399 1 initial 28672 = ⟨24394593921462192990746623154354, 20195640878152783693073457185615, 27881073249512877657207650792339⟩ :=
  extendBlock 2048 checkpoint_2124679_26624 (by decide +kernel)

private theorem checkpoint_2124679_30720 : block 43297879464872396318067159919399 1 initial 30720 = ⟨16361188767068832621311645699690, 35486143808550133017709817776341, 865444073181913193522388866945⟩ :=
  extendBlock 2048 checkpoint_2124679_28672 (by decide +kernel)

private theorem checkpoint_2124679_32768 : block 43297879464872396318067159919399 1 initial 32768 = ⟨18126975409048794859535119147104, 7575021345701448376464993556948, 6715849552201078142577896353331⟩ :=
  extendBlock 2048 checkpoint_2124679_30720 (by decide +kernel)

private theorem checkpoint_2124679_34816 : block 43297879464872396318067159919399 1 initial 34816 = ⟨24534491696498700207236264527582, 2956130734619615455799261487025, 13624566378403450228532419380787⟩ :=
  extendBlock 2048 checkpoint_2124679_32768 (by decide +kernel)

private theorem checkpoint_2124679_36864 : block 43297879464872396318067159919399 1 initial 36864 = ⟨3511537214945439064644614685087, 4174091255544548027417965900847, 17483556817455797406697738792314⟩ :=
  extendBlock 2048 checkpoint_2124679_34816 (by decide +kernel)

private theorem checkpoint_2124679_38912 : block 43297879464872396318067159919399 1 initial 38912 = ⟨34022689124626088705718030932476, 14568347560802027796794020092005, 35181476943647296172091906038384⟩ :=
  extendBlock 2048 checkpoint_2124679_36864 (by decide +kernel)

private theorem checkpoint_2124679_40960 : block 43297879464872396318067159919399 1 initial 40960 = ⟨9865847222877927029620141917563, 25519910582037419919596558949544, 17588970358769280969193667339737⟩ :=
  extendBlock 2048 checkpoint_2124679_38912 (by decide +kernel)

private theorem checkpoint_2124679_43008 : block 43297879464872396318067159919399 1 initial 43008 = ⟨40928976123993467737743211624827, 18166602939439297142196673234031, 8830794801538107317919282257520⟩ :=
  extendBlock 2048 checkpoint_2124679_40960 (by decide +kernel)

private theorem checkpoint_2124679_45056 : block 43297879464872396318067159919399 1 initial 45056 = ⟨6452677027126995606370877419731, 26295904535516737582125798401176, 23325297965541011409672411030134⟩ :=
  extendBlock 2048 checkpoint_2124679_43008 (by decide +kernel)

private theorem checkpoint_2124679_47104 : block 43297879464872396318067159919399 1 initial 47104 = ⟨38804246381576449187892161869556, 23743603537531000364353247184156, 15411831025095689510682827415147⟩ :=
  extendBlock 2048 checkpoint_2124679_45056 (by decide +kernel)

private theorem checkpoint_2124679_49152 : block 43297879464872396318067159919399 1 initial 49152 = ⟨7243518734888116148510952021978, 31964177887849108980118009477860, 28352084086412695471130497164792⟩ :=
  extendBlock 2048 checkpoint_2124679_47104 (by decide +kernel)

private theorem checkpoint_2124679_51200 : block 43297879464872396318067159919399 1 initial 51200 = ⟨42639963526834190954874355797081, 42607575336690748482136491521186, 15693132074348186373575048515147⟩ :=
  extendBlock 2048 checkpoint_2124679_49152 (by decide +kernel)

private theorem checkpoint_2124679_53248 : block 43297879464872396318067159919399 1 initial 53248 = ⟨5166465421547665226332686123737, 15309939559286137089134568348580, 17268430850412863492348447313082⟩ :=
  extendBlock 2048 checkpoint_2124679_51200 (by decide +kernel)

private theorem checkpoint_2124679_55296 : block 43297879464872396318067159919399 1 initial 55296 = ⟨29790376205538309213903820190057, 32353326220517351206495896868405, 38341310182316548049853661707375⟩ :=
  extendBlock 2048 checkpoint_2124679_53248 (by decide +kernel)

private theorem checkpoint_2124679_57344 : block 43297879464872396318067159919399 1 initial 57344 = ⟨9200709846336523429144883177067, 30633041405346738432043591002625, 12102335123791222599402852321442⟩ :=
  extendBlock 2048 checkpoint_2124679_55296 (by decide +kernel)

private theorem checkpoint_2124679_59392 : block 43297879464872396318067159919399 1 initial 59392 = ⟨25639295029837067289133382003371, 13340377258203250005342696703328, 8067829530187392185632528652946⟩ :=
  extendBlock 2048 checkpoint_2124679_57344 (by decide +kernel)

private theorem checkpoint_2124679_61440 : block 43297879464872396318067159919399 1 initial 61440 = ⟨34150870058516602737895675841719, 22420180516372446263762667305297, 14111901788508006023369806598280⟩ :=
  extendBlock 2048 checkpoint_2124679_59392 (by decide +kernel)

private theorem checkpoint_2124679_63488 : block 43297879464872396318067159919399 1 initial 63488 = ⟨21586217211272079750120915013970, 35305645742236527647434593277374, 10970946774997136508728691883747⟩ :=
  extendBlock 2048 checkpoint_2124679_61440 (by decide +kernel)

private theorem checkpoint_2124679_65536 : block 43297879464872396318067159919399 1 initial 65536 = ⟨26227522599776028431921338705065, 39812324212975518161687501025269, 40797655620607556578077790439245⟩ :=
  extendBlock 2048 checkpoint_2124679_63488 (by decide +kernel)

private theorem checkpoint_2124679_67584 : block 43297879464872396318067159919399 1 initial 67584 = ⟨7557120933189951273111116944535, 14784729569332939411443447150835, 20917330070890406324967154318256⟩ :=
  extendBlock 2048 checkpoint_2124679_65536 (by decide +kernel)

private theorem checkpoint_2124679_69632 : block 43297879464872396318067159919399 1 initial 69632 = ⟨26954420070122653030220403923366, 4787470867432665947758695207472, 42117231860975321363681902220416⟩ :=
  extendBlock 2048 checkpoint_2124679_67584 (by decide +kernel)

private theorem checkpoint_2124679_71680 : block 43297879464872396318067159919399 1 initial 71680 = ⟨28238303048525431317849216446134, 24130346387283251773356513472621, 17325713105234111580454030743149⟩ :=
  extendBlock 2048 checkpoint_2124679_69632 (by decide +kernel)

private theorem checkpoint_2124679_73728 : block 43297879464872396318067159919399 1 initial 73728 = ⟨2660378832604306371321223323904, 9727054093285961501492204733840, 7282392987237526667759943082213⟩ :=
  extendBlock 2048 checkpoint_2124679_71680 (by decide +kernel)

private theorem checkpoint_2124679_75776 : block 43297879464872396318067159919399 1 initial 75776 = ⟨8331226778064076823368974844388, 1410579135165877760582957424687, 15660904325128684632443067786903⟩ :=
  extendBlock 2048 checkpoint_2124679_73728 (by decide +kernel)

private theorem checkpoint_2124679_77824 : block 43297879464872396318067159919399 1 initial 77824 = ⟨19352749668995798729851715508534, 14006244502554114347369518918656, 40869607065292853295799176769693⟩ :=
  extendBlock 2048 checkpoint_2124679_75776 (by decide +kernel)

private theorem checkpoint_2124679_79872 : block 43297879464872396318067159919399 1 initial 79872 = ⟨10659649716674582117942795589376, 6894122364682842954314420861749, 9898234760262953649793138676050⟩ :=
  extendBlock 2048 checkpoint_2124679_77824 (by decide +kernel)

private theorem checkpoint_2124679_81920 : block 43297879464872396318067159919399 1 initial 81920 = ⟨650130636263638802648684571889, 13417315883055835745399453386059, 9304823611306704109548007010008⟩ :=
  extendBlock 2048 checkpoint_2124679_79872 (by decide +kernel)

private theorem checkpoint_2124679_83968 : block 43297879464872396318067159919399 1 initial 83968 = ⟨13967981087287702875942966502872, 39067921546017793507717635910035, 22806155807829380587320704393578⟩ :=
  extendBlock 2048 checkpoint_2124679_81920 (by decide +kernel)

private theorem checkpoint_2124679_86016 : block 43297879464872396318067159919399 1 initial 86016 = ⟨23196714355044155819509611566057, 34562836987931220712057587467358, 26263361099573264819996395304595⟩ :=
  extendBlock 2048 checkpoint_2124679_83968 (by decide +kernel)

private theorem checkpoint_2124679_88064 : block 43297879464872396318067159919399 1 initial 88064 = ⟨35240480225358086993889868575174, 16236135090665621920134790356353, 6497115731720136841571718768080⟩ :=
  extendBlock 2048 checkpoint_2124679_86016 (by decide +kernel)

private theorem checkpoint_2124679_90112 : block 43297879464872396318067159919399 1 initial 90112 = ⟨12677260836039908808137014467869, 23565808895419298100134114963354, 24112288380612933761300019799249⟩ :=
  extendBlock 2048 checkpoint_2124679_88064 (by decide +kernel)

private theorem checkpoint_2124679_92160 : block 43297879464872396318067159919399 1 initial 92160 = ⟨9389481329465922987957714396212, 41041713203246581483147902424701, 36746715840405412592916055075154⟩ :=
  extendBlock 2048 checkpoint_2124679_90112 (by decide +kernel)

private theorem checkpoint_2124679_94208 : block 43297879464872396318067159919399 1 initial 94208 = ⟨41886559945470871356311394115983, 15332791353570710016196090844833, 2025287622993048451393756049298⟩ :=
  extendBlock 2048 checkpoint_2124679_92160 (by decide +kernel)

private theorem checkpoint_2124679_96256 : block 43297879464872396318067159919399 1 initial 96256 = ⟨27692553440761317082855242330596, 15259258079349768377236375994459, 22258978969786129913892550955912⟩ :=
  extendBlock 2048 checkpoint_2124679_94208 (by decide +kernel)

private theorem checkpoint_2124679_98304 : block 43297879464872396318067159919399 1 initial 98304 = ⟨34769297513223333464475704832532, 14149804631959323110702289850385, 13827905482462280054717928679104⟩ :=
  extendBlock 2048 checkpoint_2124679_96256 (by decide +kernel)

private theorem checkpoint_2124679_100352 : block 43297879464872396318067159919399 1 initial 100352 = ⟨29106052674644463872061631719281, 27554778583613236905610842470311, 16737623470633063099359361391550⟩ :=
  extendBlock 2048 checkpoint_2124679_98304 (by decide +kernel)

private theorem checkpoint_2124679_102400 : block 43297879464872396318067159919399 1 initial 102400 = ⟨4806767345618213166255317500432, 6899276566166202164532818092609, 11607582491378256816009570724135⟩ :=
  extendBlock 2048 checkpoint_2124679_100352 (by decide +kernel)

private theorem checkpoint_2124679_104448 : block 43297879464872396318067159919399 1 initial 104448 = ⟨33841125173770707832382532441068, 34626850336752100833962201493302, 10471075389062611657616858472279⟩ :=
  extendBlock 2048 checkpoint_2124679_102400 (by decide +kernel)

private theorem checkpoint_2124679_106496 : block 43297879464872396318067159919399 1 initial 106496 = ⟨35179103556330069548908131158458, 26467372077589111304900126526289, 6343848273163708913606034337078⟩ :=
  extendBlock 2048 checkpoint_2124679_104448 (by decide +kernel)

private theorem checkpoint_2124679_108544 : block 43297879464872396318067159919399 1 initial 108544 = ⟨22990356684494643986923880629576, 30161388424800248553227898873293, 43244795025167572447682809970594⟩ :=
  extendBlock 2048 checkpoint_2124679_106496 (by decide +kernel)

private theorem checkpoint_2124679_110592 : block 43297879464872396318067159919399 1 initial 110592 = ⟨16950188746176400782471181088180, 36195182624423507672058406824343, 28966557020956928859301973706681⟩ :=
  extendBlock 2048 checkpoint_2124679_108544 (by decide +kernel)

private theorem checkpoint_2124679_112640 : block 43297879464872396318067159919399 1 initial 112640 = ⟨2603738880669850266398780723127, 8166081252399403958473864540926, 40944268871548021404035316506753⟩ :=
  extendBlock 2048 checkpoint_2124679_110592 (by decide +kernel)

private theorem checkpoint_2124679_114688 : block 43297879464872396318067159919399 1 initial 114688 = ⟨34322446707021731419314883480391, 34665808424862834038810559560170, 35885843315909698626753165857914⟩ :=
  extendBlock 2048 checkpoint_2124679_112640 (by decide +kernel)

private theorem checkpoint_2124679_116736 : block 43297879464872396318067159919399 1 initial 116736 = ⟨33938238271484866926481323962136, 32103282099335526104589390546925, 22916066059636943053405330715401⟩ :=
  extendBlock 2048 checkpoint_2124679_114688 (by decide +kernel)

private theorem checkpoint_2124679_118784 : block 43297879464872396318067159919399 1 initial 118784 = ⟨9522709209708214205401471819748, 29556395299797430009259213784530, 21437831287428572988535533752398⟩ :=
  extendBlock 2048 checkpoint_2124679_116736 (by decide +kernel)

private theorem checkpoint_2124679_120832 : block 43297879464872396318067159919399 1 initial 120832 = ⟨17959051844119305663005705425544, 38785579613307579023703412625339, 32620846512081695546807123109273⟩ :=
  extendBlock 2048 checkpoint_2124679_118784 (by decide +kernel)

private theorem checkpoint_2124679_122880 : block 43297879464872396318067159919399 1 initial 122880 = ⟨37019706195650139008250427886590, 5278333888685099780488601991876, 37962897968256488377358071649739⟩ :=
  extendBlock 2048 checkpoint_2124679_120832 (by decide +kernel)

private theorem checkpoint_2124679_124928 : block 43297879464872396318067159919399 1 initial 124928 = ⟨4712470615615204737004521477790, 1303229007637403142247940069238, 39974364760321708088409602829352⟩ :=
  extendBlock 2048 checkpoint_2124679_122880 (by decide +kernel)

private theorem checkpoint_2124679_126976 : block 43297879464872396318067159919399 1 initial 126976 = ⟨29527677288066518793483740585115, 15072836732306299941175768992710, 43238359497787423794908316176716⟩ :=
  extendBlock 2048 checkpoint_2124679_124928 (by decide +kernel)

private theorem checkpoint_2124679_129024 : block 43297879464872396318067159919399 1 initial 129024 = ⟨11197956765984164018013791325932, 28987185518929907070001359232624, 37989335098212348092637528750267⟩ :=
  extendBlock 2048 checkpoint_2124679_126976 (by decide +kernel)

private theorem checkpoint_2124679_131072 : block 43297879464872396318067159919399 1 initial 131072 = ⟨38829046096687121331671123373580, 24251587635268593699822014187240, 40205750081741082914396136800601⟩ :=
  extendBlock 2048 checkpoint_2124679_129024 (by decide +kernel)

private theorem checkpoint_2124679_133120 : block 43297879464872396318067159919399 1 initial 133120 = ⟨31621106298607458031603065783694, 9402769058404425125573735715114, 15762987554135168586491318000167⟩ :=
  extendBlock 2048 checkpoint_2124679_131072 (by decide +kernel)

private theorem checkpoint_2124679_135168 : block 43297879464872396318067159919399 1 initial 135168 = ⟨9600854513834068637959084898524, 33292511052450054867472976926615, 319218967189812170601824029806⟩ :=
  extendBlock 2048 checkpoint_2124679_133120 (by decide +kernel)

private theorem checkpoint_2124679_137216 : block 43297879464872396318067159919399 1 initial 137216 = ⟨5651226276962155701409239076867, 35658272629401367274888738143836, 16793131207199154849212379433954⟩ :=
  extendBlock 2048 checkpoint_2124679_135168 (by decide +kernel)

private theorem checkpoint_2124679_139264 : block 43297879464872396318067159919399 1 initial 139264 = ⟨28644291292171037839316276075372, 17028718142298646687144489058561, 39575579370412330123049932391431⟩ :=
  extendBlock 2048 checkpoint_2124679_137216 (by decide +kernel)

private theorem checkpoint_2124679_141312 : block 43297879464872396318067159919399 1 initial 141312 = ⟨20450222840680099197815015082556, 13414113460856975251992384095742, 24400872493464903189954388165877⟩ :=
  extendBlock 2048 checkpoint_2124679_139264 (by decide +kernel)

private theorem checkpoint_2124679_143360 : block 43297879464872396318067159919399 1 initial 143360 = ⟨9583229050888783763530679531410, 4260658707471483801630859668779, 36029892965765521747477887175072⟩ :=
  extendBlock 2048 checkpoint_2124679_141312 (by decide +kernel)

private theorem checkpoint_2124679_145408 : block 43297879464872396318067159919399 1 initial 145408 = ⟨8474818575411211823101005251788, 12368365878590243226555719406259, 31116392275051217983110532682289⟩ :=
  extendBlock 2048 checkpoint_2124679_143360 (by decide +kernel)

private theorem checkpoint_2124679_147456 : block 43297879464872396318067159919399 1 initial 147456 = ⟨22296289353982403438680700860905, 38468149113904167317152085972380, 7569373049445556740500597991271⟩ :=
  extendBlock 2048 checkpoint_2124679_145408 (by decide +kernel)

private theorem checkpoint_2124679_149504 : block 43297879464872396318067159919399 1 initial 149504 = ⟨10415900382039444040728142034107, 32794114897586027807133168625225, 21113726945584600728426488185525⟩ :=
  extendBlock 2048 checkpoint_2124679_147456 (by decide +kernel)

private theorem checkpoint_2124679_151552 : block 43297879464872396318067159919399 1 initial 151552 = ⟨23835780520818636674022837991856, 7123845042785531475577527850840, 13205021099693910010043753028928⟩ :=
  extendBlock 2048 checkpoint_2124679_149504 (by decide +kernel)

private theorem checkpoint_2124679_153600 : block 43297879464872396318067159919399 1 initial 153600 = ⟨9697723929562210123943477088937, 4854048198549963483272130065998, 6087846672475261260935516778434⟩ :=
  extendBlock 2048 checkpoint_2124679_151552 (by decide +kernel)

private theorem checkpoint_2124679_155648 : block 43297879464872396318067159919399 1 initial 155648 = ⟨19845037539087204272920807058975, 31317383153588997007263068342209, 17481218983169449671975849643410⟩ :=
  extendBlock 2048 checkpoint_2124679_153600 (by decide +kernel)

private theorem checkpoint_2124679_157696 : block 43297879464872396318067159919399 1 initial 157696 = ⟨25266338538207960953378703528871, 15189408672313565947964832513307, 42088055000441730205713238374235⟩ :=
  extendBlock 2048 checkpoint_2124679_155648 (by decide +kernel)

private theorem checkpoint_2124679_159744 : block 43297879464872396318067159919399 1 initial 159744 = ⟨15936185703126504337650423581942, 2272998019411734593529938435070, 36100579340921059018868867568843⟩ :=
  extendBlock 2048 checkpoint_2124679_157696 (by decide +kernel)

private theorem checkpoint_2124679_161792 : block 43297879464872396318067159919399 1 initial 161792 = ⟨34171307503073809658556726385283, 22305746795040910365692193835105, 21503507244535361805164880642899⟩ :=
  extendBlock 2048 checkpoint_2124679_159744 (by decide +kernel)

private theorem checkpoint_2124679_163840 : block 43297879464872396318067159919399 1 initial 163840 = ⟨22142665691954705855963928671097, 33713460947801520983777414298484, 34300889135883687761157771307870⟩ :=
  extendBlock 2048 checkpoint_2124679_161792 (by decide +kernel)

private theorem checkpoint_2124679_165888 : block 43297879464872396318067159919399 1 initial 165888 = ⟨27852815497722919404736608688556, 31142243187549768867158615800039, 15079210675409675600134625305763⟩ :=
  extendBlock 2048 checkpoint_2124679_163840 (by decide +kernel)

private theorem checkpoint_2124679_167936 : block 43297879464872396318067159919399 1 initial 167936 = ⟨33087607479809923313717788013438, 2250507683277463706888935668777, 5301748763505416681086165456258⟩ :=
  extendBlock 2048 checkpoint_2124679_165888 (by decide +kernel)

private theorem checkpoint_2124679_169984 : block 43297879464872396318067159919399 1 initial 169984 = ⟨579998152885396220301406510788, 39967853451816883126903846331052, 38972793456862862544595826440555⟩ :=
  extendBlock 2048 checkpoint_2124679_167936 (by decide +kernel)

private theorem checkpoint_2124679_172032 : block 43297879464872396318067159919399 1 initial 172032 = ⟨12535512968813783494218715729817, 19579918090401026773050529549903, 3942317746111351038649201288809⟩ :=
  extendBlock 2048 checkpoint_2124679_169984 (by decide +kernel)

private theorem checkpoint_2124679_174080 : block 43297879464872396318067159919399 1 initial 174080 = ⟨32509060630931232815102210654617, 39788387367981763617903421234975, 39854373785152120641244164384319⟩ :=
  extendBlock 2048 checkpoint_2124679_172032 (by decide +kernel)

private theorem checkpoint_2124679_176128 : block 43297879464872396318067159919399 1 initial 176128 = ⟨29404523114966899925056190334556, 27512211440254547854561149893888, 27033923063059746008793848372963⟩ :=
  extendBlock 2048 checkpoint_2124679_174080 (by decide +kernel)

private theorem checkpoint_2124679_178176 : block 43297879464872396318067159919399 1 initial 178176 = ⟨14523682761087018940020910724536, 13398661784315336430598725907837, 38185850012008625899487370993205⟩ :=
  extendBlock 2048 checkpoint_2124679_176128 (by decide +kernel)

private theorem checkpoint_2124679_180224 : block 43297879464872396318067159919399 1 initial 180224 = ⟨7786286089453193655958297653112, 9488780144075669076635237704674, 39248664607239531948851000252854⟩ :=
  extendBlock 2048 checkpoint_2124679_178176 (by decide +kernel)

private theorem checkpoint_2124679_182272 : block 43297879464872396318067159919399 1 initial 182272 = ⟨13004705657020496372728907655909, 42735492799278994263197596085766, 20729331402665081427220343835461⟩ :=
  extendBlock 2048 checkpoint_2124679_180224 (by decide +kernel)

private theorem checkpoint_2124679_184320 : block 43297879464872396318067159919399 1 initial 184320 = ⟨11380722584455611795191580140427, 13925701225452188852008817615129, 25736814328423982037840669972208⟩ :=
  extendBlock 2048 checkpoint_2124679_182272 (by decide +kernel)

private theorem checkpoint_2124679_186368 : block 43297879464872396318067159919399 1 initial 186368 = ⟨32662559462240259793866109067469, 22490708702565482954185370197042, 22284934133169344442945357038609⟩ :=
  extendBlock 2048 checkpoint_2124679_184320 (by decide +kernel)

private theorem checkpoint_2124679_188416 : block 43297879464872396318067159919399 1 initial 188416 = ⟨24557578512187098180172398556880, 381829362943170489783798697718, 24174827830262833815325116038872⟩ :=
  extendBlock 2048 checkpoint_2124679_186368 (by decide +kernel)

private theorem checkpoint_2124679_190464 : block 43297879464872396318067159919399 1 initial 190464 = ⟨26273205201652661354043494264074, 19956456073270244240136229138340, 14497215594291495516827443902028⟩ :=
  extendBlock 2048 checkpoint_2124679_188416 (by decide +kernel)

private theorem checkpoint_2124679_192512 : block 43297879464872396318067159919399 1 initial 192512 = ⟨37399543807793999342454224574666, 16212855796234955677916107689012, 19454389508186343313153426029618⟩ :=
  extendBlock 2048 checkpoint_2124679_190464 (by decide +kernel)

private theorem checkpoint_2124679_194560 : block 43297879464872396318067159919399 1 initial 194560 = ⟨32368353662023365536918012861923, 11302952108088707488474554307332, 39061910169676461362981767790592⟩ :=
  extendBlock 2048 checkpoint_2124679_192512 (by decide +kernel)

private theorem checkpoint_2124679_196608 : block 43297879464872396318067159919399 1 initial 196608 = ⟨33715595988794539365188094735869, 15926316065477859280735596642021, 14624486856370432560864253280060⟩ :=
  extendBlock 2048 checkpoint_2124679_194560 (by decide +kernel)

private theorem checkpoint_2124679_198656 : block 43297879464872396318067159919399 1 initial 198656 = ⟨10326470471475694667893148128875, 8387500669993075680478866230430, 8312830350813457545903652280945⟩ :=
  extendBlock 2048 checkpoint_2124679_196608 (by decide +kernel)

private theorem checkpoint_2124679_200704 : block 43297879464872396318067159919399 1 initial 200704 = ⟨5329908425538833676866731737149, 5071236004482228257652428646781, 5483710641465298509490624948039⟩ :=
  extendBlock 2048 checkpoint_2124679_198656 (by decide +kernel)

private theorem checkpoint_2124679_202752 : block 43297879464872396318067159919399 1 initial 202752 = ⟨38251344579914576845361625032258, 4297954318268473224502363696315, 3028236636265728640045522382208⟩ :=
  extendBlock 2048 checkpoint_2124679_200704 (by decide +kernel)

private theorem checkpoint_2124679_204800 : block 43297879464872396318067159919399 1 initial 204800 = ⟨24429981505102648145470133703810, 41937979910682328684654133565109, 6178801031746804737674145178323⟩ :=
  extendBlock 2048 checkpoint_2124679_202752 (by decide +kernel)

private theorem checkpoint_2124679_206848 : block 43297879464872396318067159919399 1 initial 206848 = ⟨23245644243269365434934562208076, 2462181768961780942553510704909, 17623154510894276274436219220399⟩ :=
  extendBlock 2048 checkpoint_2124679_204800 (by decide +kernel)

private theorem checkpoint_2124679_208896 : block 43297879464872396318067159919399 1 initial 208896 = ⟨40830092313669022079935360669325, 16203258958617361324552958905246, 11092295635361400648803686826145⟩ :=
  extendBlock 2048 checkpoint_2124679_206848 (by decide +kernel)

private theorem checkpoint_2124679_210944 : block 43297879464872396318067159919399 1 initial 210944 = ⟨22816818864943362127017192973435, 1177053786252232297577269085399, 37789088891722559320158610210786⟩ :=
  extendBlock 2048 checkpoint_2124679_208896 (by decide +kernel)

private theorem checkpoint_2124679_212992 : block 43297879464872396318067159919399 1 initial 212992 = ⟨36549135250637739760091122949950, 27388350012322838096077909348671, 28936321065832320030595006972979⟩ :=
  extendBlock 2048 checkpoint_2124679_210944 (by decide +kernel)

private theorem checkpoint_2124679_215040 : block 43297879464872396318067159919399 1 initial 215040 = ⟨28500289990670303966840780712061, 38314298030436048133897064474971, 18820596708070493457137852927936⟩ :=
  extendBlock 2048 checkpoint_2124679_212992 (by decide +kernel)

private theorem checkpoint_2124679_217088 : block 43297879464872396318067159919399 1 initial 217088 = ⟨12961014094167635575063846328347, 5737130382689930181757626833499, 16369408445308387576379260798581⟩ :=
  extendBlock 2048 checkpoint_2124679_215040 (by decide +kernel)

private theorem checkpoint_2124679_219136 : block 43297879464872396318067159919399 1 initial 219136 = ⟨15661260961755993890153802991884, 37008157542214910702179693551458, 32137156469853735081899297001045⟩ :=
  extendBlock 2048 checkpoint_2124679_217088 (by decide +kernel)

private theorem checkpoint_2124679_221184 : block 43297879464872396318067159919399 1 initial 221184 = ⟨37927149909536512175364196154896, 20851717808838564025715711386, 16301558170731092996730263836772⟩ :=
  extendBlock 2048 checkpoint_2124679_219136 (by decide +kernel)

private theorem checkpoint_2124679_223232 : block 43297879464872396318067159919399 1 initial 223232 = ⟨8341039659073718321489561038546, 9250323802808985281646296922401, 38900907779703845792658378480053⟩ :=
  extendBlock 2048 checkpoint_2124679_221184 (by decide +kernel)

private theorem checkpoint_2124679_225280 : block 43297879464872396318067159919399 1 initial 225280 = ⟨9759102227256267814577760086113, 37694835042222184889776869798793, 30401557316937746752466655946718⟩ :=
  extendBlock 2048 checkpoint_2124679_223232 (by decide +kernel)

private theorem checkpoint_2124679_227328 : block 43297879464872396318067159919399 1 initial 227328 = ⟨16342663291988021753766371944092, 12471339387355495681038795073833, 4212847904209273027757291401574⟩ :=
  extendBlock 2048 checkpoint_2124679_225280 (by decide +kernel)

private theorem checkpoint_2124679_229376 : block 43297879464872396318067159919399 1 initial 229376 = ⟨20706880913117621303558677293592, 17840567958446875793018474247186, 35694413707106932893535870643711⟩ :=
  extendBlock 2048 checkpoint_2124679_227328 (by decide +kernel)

private theorem checkpoint_2124679_231424 : block 43297879464872396318067159919399 1 initial 231424 = ⟨7895777138038853070603356599942, 39891681740973446076917114392835, 7068726310664112194113795015686⟩ :=
  extendBlock 2048 checkpoint_2124679_229376 (by decide +kernel)

private theorem checkpoint_2124679_233472 : block 43297879464872396318067159919399 1 initial 233472 = ⟨26855756976002889124438023835420, 32571607715371386696647932281881, 42533975746417023914340059299127⟩ :=
  extendBlock 2048 checkpoint_2124679_231424 (by decide +kernel)

private theorem checkpoint_2124679_235520 : block 43297879464872396318067159919399 1 initial 235520 = ⟨9912922009507523108871544642453, 30530192326894904270674888426124, 21078223574571404153492836601124⟩ :=
  extendBlock 2048 checkpoint_2124679_233472 (by decide +kernel)

private theorem checkpoint_2124679_237568 : block 43297879464872396318067159919399 1 initial 237568 = ⟨29159228198403755325326969224180, 32404429080085160068238138575887, 926177635066171533671418473876⟩ :=
  extendBlock 2048 checkpoint_2124679_235520 (by decide +kernel)

private theorem checkpoint_2124679_239616 : block 43297879464872396318067159919399 1 initial 239616 = ⟨23490647922173685166388547460201, 36560784600550968984260736149287, 36662949979459571476662054552438⟩ :=
  extendBlock 2048 checkpoint_2124679_237568 (by decide +kernel)

private theorem checkpoint_2124679_241664 : block 43297879464872396318067159919399 1 initial 241664 = ⟨12212791696009800984620489322596, 11125319852682535541333911956880, 15905072782915947156105881232030⟩ :=
  extendBlock 2048 checkpoint_2124679_239616 (by decide +kernel)

private theorem checkpoint_2124679_243712 : block 43297879464872396318067159919399 1 initial 243712 = ⟨16902316892599131884094274310325, 2725729673470899046912760958884, 41431307541652192420411059516416⟩ :=
  extendBlock 2048 checkpoint_2124679_241664 (by decide +kernel)

private theorem checkpoint_2124679_245760 : block 43297879464872396318067159919399 1 initial 245760 = ⟨14080209341111557187906317578412, 12951499151170258544420494024605, 736485093287629909615807268244⟩ :=
  extendBlock 2048 checkpoint_2124679_243712 (by decide +kernel)

private theorem checkpoint_2124679_247808 : block 43297879464872396318067159919399 1 initial 247808 = ⟨1635664667454101360356181861242, 29953470067020367940549220062275, 31171203864536613104886612733813⟩ :=
  extendBlock 2048 checkpoint_2124679_245760 (by decide +kernel)

private theorem checkpoint_2124679_249856 : block 43297879464872396318067159919399 1 initial 249856 = ⟨37848153152768258744042012509619, 42815484360424327202884824531875, 36376003432561795585437507905428⟩ :=
  extendBlock 2048 checkpoint_2124679_247808 (by decide +kernel)

private theorem checkpoint_2124679_251904 : block 43297879464872396318067159919399 1 initial 251904 = ⟨22356823784997840034001916792436, 8749646138773007173135515256779, 41025364059109714901559875571741⟩ :=
  extendBlock 2048 checkpoint_2124679_249856 (by decide +kernel)

private theorem checkpoint_2124679_253952 : block 43297879464872396318067159919399 1 initial 253952 = ⟨16939935279476623363970889608974, 21288574600089055568442507168652, 37864662039321434069477600154989⟩ :=
  extendBlock 2048 checkpoint_2124679_251904 (by decide +kernel)

private theorem checkpoint_2124679_256000 : block 43297879464872396318067159919399 1 initial 256000 = ⟨10826687497763638931675102987362, 29596981000461686042573965987799, 39474522039013291470389035981888⟩ :=
  extendBlock 2048 checkpoint_2124679_253952 (by decide +kernel)

private theorem checkpoint_2124679_258048 : block 43297879464872396318067159919399 1 initial 258048 = ⟨11334288490270121778992377884207, 1873865392666874459709118558907, 7875379100591066682741244936372⟩ :=
  extendBlock 2048 checkpoint_2124679_256000 (by decide +kernel)

private theorem checkpoint_2124679_260096 : block 43297879464872396318067159919399 1 initial 260096 = ⟨23599942678849116723128707932310, 5745380003948751590317344168119, 21438462815839475566834743913557⟩ :=
  extendBlock 2048 checkpoint_2124679_258048 (by decide +kernel)

private theorem checkpoint_2124679_262144 : block 43297879464872396318067159919399 1 initial 262144 = ⟨21200266930152513568726122692420, 40474773576756403927089173175246, 41201985738707064461211117472838⟩ :=
  extendBlock 2048 checkpoint_2124679_260096 (by decide +kernel)

private theorem checkpoint_2124679_264192 : block 43297879464872396318067159919399 1 initial 264192 = ⟨13455934846584224031074945313091, 28485823572702561970772387065480, 31886531667626554433837243165081⟩ :=
  extendBlock 2048 checkpoint_2124679_262144 (by decide +kernel)

private theorem checkpoint_2124679_266240 : block 43297879464872396318067159919399 1 initial 266240 = ⟨31274372871012569692226425286620, 7583754129797432100637380177915, 35445063851291995562545305915073⟩ :=
  extendBlock 2048 checkpoint_2124679_264192 (by decide +kernel)

private theorem checkpoint_2124679_268288 : block 43297879464872396318067159919399 1 initial 268288 = ⟨29459151888137874534316827772801, 18290293468429063949182726186735, 20054067256827172817782945290607⟩ :=
  extendBlock 2048 checkpoint_2124679_266240 (by decide +kernel)

private theorem checkpoint_2124679_270336 : block 43297879464872396318067159919399 1 initial 270336 = ⟨26521467868667350842844874273241, 20622310503528215097324431016458, 15538575602331124876770456184671⟩ :=
  extendBlock 2048 checkpoint_2124679_268288 (by decide +kernel)

private theorem checkpoint_2124679_272384 : block 43297879464872396318067159919399 1 initial 272384 = ⟨5984513822988420825630658934841, 22450680322840199024542663945606, 34400696157123893852238809461125⟩ :=
  extendBlock 2048 checkpoint_2124679_270336 (by decide +kernel)

private theorem checkpoint_2124679_274432 : block 43297879464872396318067159919399 1 initial 274432 = ⟨29991176193888686608034588333688, 24277538158785506712387612669478, 34210842562125171794923080362964⟩ :=
  extendBlock 2048 checkpoint_2124679_272384 (by decide +kernel)

private theorem checkpoint_2124679_276480 : block 43297879464872396318067159919399 1 initial 276480 = ⟨43193905964809675362946825004562, 24358867789438417948744957083309, 15547747037377257295443111550177⟩ :=
  extendBlock 2048 checkpoint_2124679_274432 (by decide +kernel)

private theorem checkpoint_2124679_278528 : block 43297879464872396318067159919399 1 initial 278528 = ⟨19887907204438525371355693040710, 10464707700126887549907300958005, 13082256832916036600450831851138⟩ :=
  extendBlock 2048 checkpoint_2124679_276480 (by decide +kernel)

private theorem checkpoint_2124679_280576 : block 43297879464872396318067159919399 1 initial 280576 = ⟨3913928733160143344017498569457, 699184637710515540672403661514, 13437669148923648180625276952022⟩ :=
  extendBlock 2048 checkpoint_2124679_278528 (by decide +kernel)

private theorem checkpoint_2124679_282624 : block 43297879464872396318067159919399 1 initial 282624 = ⟨35823479681572679765651663911542, 42939376170758618165248188137298, 33998372931866090760096222893129⟩ :=
  extendBlock 2048 checkpoint_2124679_280576 (by decide +kernel)

private theorem checkpoint_2124679_284672 : block 43297879464872396318067159919399 1 initial 284672 = ⟨3024799611681447882254230763382, 22888565410125631955376475530141, 42447166212891658156851015318337⟩ :=
  extendBlock 2048 checkpoint_2124679_282624 (by decide +kernel)

private theorem checkpoint_2124679_286720 : block 43297879464872396318067159919399 1 initial 286720 = ⟨15618238997070971814185209635805, 37644856010675123182534743178151, 14204450212655589354072000741492⟩ :=
  extendBlock 2048 checkpoint_2124679_284672 (by decide +kernel)

private theorem checkpoint_2124679_288768 : block 43297879464872396318067159919399 1 initial 288768 = ⟨41096044380736971171044165392369, 13246497005381532503624305833250, 15869977547925611674154799639270⟩ :=
  extendBlock 2048 checkpoint_2124679_286720 (by decide +kernel)

private theorem checkpoint_2124679_290816 : block 43297879464872396318067159919399 1 initial 290816 = ⟨8520160291309333553379366622226, 10763057857490655166541680971627, 24360798363722570454365753649187⟩ :=
  extendBlock 2048 checkpoint_2124679_288768 (by decide +kernel)

private theorem checkpoint_2124679_292864 : block 43297879464872396318067159919399 1 initial 292864 = ⟨39195291769263200602911366646736, 41903303723080284040841336406726, 13177143472215005234287192651334⟩ :=
  extendBlock 2048 checkpoint_2124679_290816 (by decide +kernel)

private theorem checkpoint_2124679_294912 : block 43297879464872396318067159919399 1 initial 294912 = ⟨39161087274231448788054218581736, 30306524944352233376804660573632, 41804750240411333107654280236683⟩ :=
  extendBlock 2048 checkpoint_2124679_292864 (by decide +kernel)

private theorem checkpoint_2124679_296960 : block 43297879464872396318067159919399 1 initial 296960 = ⟨37267542399412968055179294511583, 3401174603209831758514059061250, 16016632465063274702796033818395⟩ :=
  extendBlock 2048 checkpoint_2124679_294912 (by decide +kernel)

private theorem checkpoint_2124679_299008 : block 43297879464872396318067159919399 1 initial 299008 = ⟨4359934498575177933593162669097, 42593196107933308436896732444739, 7413590333192931310345388758681⟩ :=
  extendBlock 2048 checkpoint_2124679_296960 (by decide +kernel)

private theorem checkpoint_2124679_301056 : block 43297879464872396318067159919399 1 initial 301056 = ⟨11382077154858262712314357386348, 33933112925983945016535662964745, 24802424105911449291779480821419⟩ :=
  extendBlock 2048 checkpoint_2124679_299008 (by decide +kernel)

private theorem checkpoint_2124679_303104 : block 43297879464872396318067159919399 1 initial 303104 = ⟨17578745128475884993202006342748, 39974105251477476296320257923773, 4735246023786530339677207378285⟩ :=
  extendBlock 2048 checkpoint_2124679_301056 (by decide +kernel)

private theorem checkpoint_2124679_305152 : block 43297879464872396318067159919399 1 initial 305152 = ⟨18053442922970116746271151170495, 34952633450397192767341043871443, 3164383446323726990126813507411⟩ :=
  extendBlock 2048 checkpoint_2124679_303104 (by decide +kernel)

private theorem checkpoint_2124679_307200 : block 43297879464872396318067159919399 1 initial 307200 = ⟨15665725464960776236752826731299, 39053377981773948314594332617221, 38004365718295427078476156656534⟩ :=
  extendBlock 2048 checkpoint_2124679_305152 (by decide +kernel)

private theorem checkpoint_2124679_309248 : block 43297879464872396318067159919399 1 initial 309248 = ⟨1305399189905832743157051856304, 19057290214876189497607492054218, 38717463670191109719958742586730⟩ :=
  extendBlock 2048 checkpoint_2124679_307200 (by decide +kernel)

private theorem checkpoint_2124679_311296 : block 43297879464872396318067159919399 1 initial 311296 = ⟨22192434634240220628009915809510, 5563209459828110817911630205899, 38461938323846309524200373554103⟩ :=
  extendBlock 2048 checkpoint_2124679_309248 (by decide +kernel)

private theorem checkpoint_2124679_313344 : block 43297879464872396318067159919399 1 initial 313344 = ⟨10971189644821127497848045789538, 6682478699329862330055715688644, 22982673556826914750882941955496⟩ :=
  extendBlock 2048 checkpoint_2124679_311296 (by decide +kernel)

private theorem checkpoint_2124679_315392 : block 43297879464872396318067159919399 1 initial 315392 = ⟨42567798877975392448873302115131, 21310616695283996563035366159137, 26697574838309094937634103794367⟩ :=
  extendBlock 2048 checkpoint_2124679_313344 (by decide +kernel)

private theorem checkpoint_2124679_317440 : block 43297879464872396318067159919399 1 initial 317440 = ⟨33225024586782187587356085325007, 32776464561555822871782297867578, 23459489919907972747981966439985⟩ :=
  extendBlock 2048 checkpoint_2124679_315392 (by decide +kernel)

private theorem checkpoint_2124679_319488 : block 43297879464872396318067159919399 1 initial 319488 = ⟨6592010620960331060253784366952, 38081979156146682987477468056471, 330238040658353533832909610208⟩ :=
  extendBlock 2048 checkpoint_2124679_317440 (by decide +kernel)

private theorem checkpoint_2124679_321536 : block 43297879464872396318067159919399 1 initial 321536 = ⟨1575263856586987751077415499823, 38174851888406326251104797342885, 42094992847254702246391347831208⟩ :=
  extendBlock 2048 checkpoint_2124679_319488 (by decide +kernel)

private theorem checkpoint_2124679_323584 : block 43297879464872396318067159919399 1 initial 323584 = ⟨40761859651098216922525702807686, 8437282639762372143044401075795, 18565250406121694568355317004330⟩ :=
  extendBlock 2048 checkpoint_2124679_321536 (by decide +kernel)

private theorem checkpoint_2124679_325632 : block 43297879464872396318067159919399 1 initial 325632 = ⟨23026091844431672525092459676894, 36963568926039003079455191522143, 30894375382482960768248133987288⟩ :=
  extendBlock 2048 checkpoint_2124679_323584 (by decide +kernel)

private theorem checkpoint_2124679_327680 : block 43297879464872396318067159919399 1 initial 327680 = ⟨24640086419205670675300911298382, 2798306408096756113249155812239, 10314007251786569922145804930163⟩ :=
  extendBlock 2048 checkpoint_2124679_325632 (by decide +kernel)

private theorem checkpoint_2124679_329728 : block 43297879464872396318067159919399 1 initial 329728 = ⟨1825797780889358470098645202701, 13102609101358345615541348008087, 40755603231176265098098580424191⟩ :=
  extendBlock 2048 checkpoint_2124679_327680 (by decide +kernel)

private theorem checkpoint_2124679_331776 : block 43297879464872396318067159919399 1 initial 331776 = ⟨10776572087143581214670594148378, 18821896012106654626113927719465, 37620685420513436961724493008873⟩ :=
  extendBlock 2048 checkpoint_2124679_329728 (by decide +kernel)

private theorem checkpoint_2124679_333824 : block 43297879464872396318067159919399 1 initial 333824 = ⟨19916053679293985764453445289851, 20061310904696917912028900241265, 34103960522478513108410422302794⟩ :=
  extendBlock 2048 checkpoint_2124679_331776 (by decide +kernel)

private theorem checkpoint_2124679_335872 : block 43297879464872396318067159919399 1 initial 335872 = ⟨10205232055682455372326047455825, 13899767835131462600382979711570, 25456772105185325330090528768301⟩ :=
  extendBlock 2048 checkpoint_2124679_333824 (by decide +kernel)

private theorem checkpoint_2124679_337920 : block 43297879464872396318067159919399 1 initial 337920 = ⟨34192261350664182053977129004601, 25155958491096309967933886842830, 19417454657137759378817244320163⟩ :=
  extendBlock 2048 checkpoint_2124679_335872 (by decide +kernel)

private theorem checkpoint_2124679_339968 : block 43297879464872396318067159919399 1 initial 339968 = ⟨7410536078554468889126808346499, 37003545617286318303709320384859, 8976732922794940491196558767286⟩ :=
  extendBlock 2048 checkpoint_2124679_337920 (by decide +kernel)

private theorem checkpoint_2124679_342016 : block 43297879464872396318067159919399 1 initial 342016 = ⟨9683031787045650160658199076558, 42598310579397494208558804773432, 29872848524152483548697588335204⟩ :=
  extendBlock 2048 checkpoint_2124679_339968 (by decide +kernel)

private theorem checkpoint_2124679_344064 : block 43297879464872396318067159919399 1 initial 344064 = ⟨24060635903670276868844634044576, 25402757904994153499284687432114, 42736905164554647268662737345666⟩ :=
  extendBlock 2048 checkpoint_2124679_342016 (by decide +kernel)

private theorem checkpoint_2124679_346112 : block 43297879464872396318067159919399 1 initial 346112 = ⟨37745540365713517461103320638684, 33152025482299352033693846664060, 38640574141519340756474677010991⟩ :=
  extendBlock 2048 checkpoint_2124679_344064 (by decide +kernel)

private theorem checkpoint_2124679_348160 : block 43297879464872396318067159919399 1 initial 348160 = ⟨22973963645116447055338890013146, 17930452080255737839945649352580, 10205651414537560551635879378792⟩ :=
  extendBlock 2048 checkpoint_2124679_346112 (by decide +kernel)

private theorem checkpoint_2124679_350208 : block 43297879464872396318067159919399 1 initial 350208 = ⟨26148025937035509337892762253376, 18206959986687624049229879103145, 4486701597933767098174098613419⟩ :=
  extendBlock 2048 checkpoint_2124679_348160 (by decide +kernel)

private theorem checkpoint_2124679_352256 : block 43297879464872396318067159919399 1 initial 352256 = ⟨38171939891490753098529419710816, 30529231232918230725332068819208, 10546159552332187017126090525984⟩ :=
  extendBlock 2048 checkpoint_2124679_350208 (by decide +kernel)

private theorem checkpoint_2124679_354304 : block 43297879464872396318067159919399 1 initial 354304 = ⟨12040380572144602862190402317535, 34745627345774076322850596390957, 24723263531982596596254158822684⟩ :=
  extendBlock 2048 checkpoint_2124679_352256 (by decide +kernel)

private theorem checkpoint_2124679_356352 : block 43297879464872396318067159919399 1 initial 356352 = ⟨10731647249052220712150778384984, 19979773867493446146346275395431, 29263071503622983934922715247450⟩ :=
  extendBlock 2048 checkpoint_2124679_354304 (by decide +kernel)

private theorem checkpoint_2124679_358400 : block 43297879464872396318067159919399 1 initial 358400 = ⟨37366655683364727092139675500277, 29813039958384701919068563791507, 28013726314733338098277948016575⟩ :=
  extendBlock 2048 checkpoint_2124679_356352 (by decide +kernel)

private theorem checkpoint_2124679_360448 : block 43297879464872396318067159919399 1 initial 360448 = ⟨12181052097419596178014649356043, 8486196272108099192254398383343, 35464030504991552230757993865555⟩ :=
  extendBlock 2048 checkpoint_2124679_358400 (by decide +kernel)

private theorem checkpoint_2124679_362496 : block 43297879464872396318067159919399 1 initial 362496 = ⟨33588593408400822239724440951478, 11990607370554058167488325756069, 15583003413944273026031632288412⟩ :=
  extendBlock 2048 checkpoint_2124679_360448 (by decide +kernel)

private theorem checkpoint_2124679_364544 : block 43297879464872396318067159919399 1 initial 364544 = ⟨39736820301997645283525069448920, 40708023488912221699868970358499, 15746715686890706462078297305745⟩ :=
  extendBlock 2048 checkpoint_2124679_362496 (by decide +kernel)

private theorem checkpoint_2124679_366592 : block 43297879464872396318067159919399 1 initial 366592 = ⟨36173090955802995237534122235262, 20326204172878658618665782111827, 22571519288286345533340411157196⟩ :=
  extendBlock 2048 checkpoint_2124679_364544 (by decide +kernel)

private theorem checkpoint_2124679_368640 : block 43297879464872396318067159919399 1 initial 368640 = ⟨28614840831391640779649736516818, 15600163859311152448119975431416, 12553431024390250832911360011438⟩ :=
  extendBlock 2048 checkpoint_2124679_366592 (by decide +kernel)

private theorem checkpoint_2124679_370688 : block 43297879464872396318067159919399 1 initial 370688 = ⟨12573318852277767384966354983102, 5108842817619823574573513321919, 38680615982092278832369310613901⟩ :=
  extendBlock 2048 checkpoint_2124679_368640 (by decide +kernel)

private theorem checkpoint_2124679_372736 : block 43297879464872396318067159919399 1 initial 372736 = ⟨19941244596421301077415464773228, 43001651197543021039795693078149, 42727125210878157493748762426286⟩ :=
  extendBlock 2048 checkpoint_2124679_370688 (by decide +kernel)

private theorem checkpoint_2124679_374784 : block 43297879464872396318067159919399 1 initial 374784 = ⟨17575210857427658499360854793939, 18442674667260268502436929240981, 872347839978606857674563078907⟩ :=
  extendBlock 2048 checkpoint_2124679_372736 (by decide +kernel)

private theorem checkpoint_2124679_376832 : block 43297879464872396318067159919399 1 initial 376832 = ⟨27776217052454544283823920822010, 13394835458583799194004008870641, 39467891842805497794999902764371⟩ :=
  extendBlock 2048 checkpoint_2124679_374784 (by decide +kernel)

private theorem checkpoint_2124679_378880 : block 43297879464872396318067159919399 1 initial 378880 = ⟨14544012568761262150682289162872, 1456634163013863802421708912284, 23217001043442620656009444557391⟩ :=
  extendBlock 2048 checkpoint_2124679_376832 (by decide +kernel)

private theorem checkpoint_2124679_380928 : block 43297879464872396318067159919399 1 initial 380928 = ⟨38751997921466987488070397809989, 34632564211934994752257400461492, 22663407174173178636085017835875⟩ :=
  extendBlock 2048 checkpoint_2124679_378880 (by decide +kernel)

private theorem checkpoint_2124679_382976 : block 43297879464872396318067159919399 1 initial 382976 = ⟨21882286025104950368839763238520, 19569716842786549251708405059576, 290395433480658350616548101502⟩ :=
  extendBlock 2048 checkpoint_2124679_380928 (by decide +kernel)

private theorem checkpoint_2124679_385024 : block 43297879464872396318067159919399 1 initial 385024 = ⟨15113445578011384632055623062394, 11415423963809571338078997602015, 37339192510407031947845132034415⟩ :=
  extendBlock 2048 checkpoint_2124679_382976 (by decide +kernel)

private theorem checkpoint_2124679_387072 : block 43297879464872396318067159919399 1 initial 387072 = ⟨12994802794779397476811924825534, 6848847381889144960111816554668, 42497272991745215824392685914415⟩ :=
  extendBlock 2048 checkpoint_2124679_385024 (by decide +kernel)

private theorem checkpoint_2124679_389120 : block 43297879464872396318067159919399 1 initial 389120 = ⟨32405601654236391569402203061305, 813324648462622244590786049118, 31363130262266989543068576625314⟩ :=
  extendBlock 2048 checkpoint_2124679_387072 (by decide +kernel)

private theorem checkpoint_2124679_391168 : block 43297879464872396318067159919399 1 initial 391168 = ⟨28093258463397013510456951474836, 25360731340370450313670302379939, 35220666736186173636707151785840⟩ :=
  extendBlock 2048 checkpoint_2124679_389120 (by decide +kernel)

private theorem checkpoint_2124679_393216 : block 43297879464872396318067159919399 1 initial 393216 = ⟨3340845232274217465028938918213, 15694118566339343243409252676000, 22445940315207232054100914869860⟩ :=
  extendBlock 2048 checkpoint_2124679_391168 (by decide +kernel)

private theorem checkpoint_2124679_395264 : block 43297879464872396318067159919399 1 initial 395264 = ⟨37747989042945967269491950330723, 40291412458961288258870354455326, 22776004160186116312515110719192⟩ :=
  extendBlock 2048 checkpoint_2124679_393216 (by decide +kernel)

private theorem checkpoint_2124679_397312 : block 43297879464872396318067159919399 1 initial 397312 = ⟨3271582928428598744165737423241, 5216663119005283068788734584674, 1141548230773872563011873835456⟩ :=
  extendBlock 2048 checkpoint_2124679_395264 (by decide +kernel)

private theorem checkpoint_2124679_399360 : block 43297879464872396318067159919399 1 initial 399360 = ⟨17358670168717588812272956146761, 2781169483051441466370410819071, 8574418084095383756102114664215⟩ :=
  extendBlock 2048 checkpoint_2124679_397312 (by decide +kernel)

private theorem checkpoint_2124679_401408 : block 43297879464872396318067159919399 1 initial 401408 = ⟨37482726525546727715033183461902, 27724284726633940756618475901132, 10608000007029336664132940642164⟩ :=
  extendBlock 2048 checkpoint_2124679_399360 (by decide +kernel)

private theorem checkpoint_2124679_403456 : block 43297879464872396318067159919399 1 initial 403456 = ⟨16710375400249651959079115446519, 13283694483000747000749322935158, 24505363597274937823701602760662⟩ :=
  extendBlock 2048 checkpoint_2124679_401408 (by decide +kernel)

private theorem checkpoint_2124679_405504 : block 43297879464872396318067159919399 1 initial 405504 = ⟨6664987849340929406808352695744, 29406248554717241470309044580105, 28238447441417726191545267125609⟩ :=
  extendBlock 2048 checkpoint_2124679_403456 (by decide +kernel)

private theorem checkpoint_2124679_407552 : block 43297879464872396318067159919399 1 initial 407552 = ⟨34783706356190566895440231893915, 4533576631985237438636423624903, 25377288418484338930642477229968⟩ :=
  extendBlock 2048 checkpoint_2124679_405504 (by decide +kernel)

private theorem checkpoint_2124679_409600 : block 43297879464872396318067159919399 1 initial 409600 = ⟨42017284838526897988802183360875, 9194865010840640445356115193389, 2419397234815081712826791397839⟩ :=
  extendBlock 2048 checkpoint_2124679_407552 (by decide +kernel)

private theorem checkpoint_2124679_411648 : block 43297879464872396318067159919399 1 initial 411648 = ⟨8467441326713749689808031802584, 21757253449962002701162508020308, 9634724566233701428383287423581⟩ :=
  extendBlock 2048 checkpoint_2124679_409600 (by decide +kernel)

private theorem checkpoint_2124679_413696 : block 43297879464872396318067159919399 1 initial 413696 = ⟨946715991403658932684415376789, 39357190890387345652691596496517, 29583761234229701794619796963598⟩ :=
  extendBlock 2048 checkpoint_2124679_411648 (by decide +kernel)

private theorem checkpoint_2124679_415744 : block 43297879464872396318067159919399 1 initial 415744 = ⟨3320537687012320913917675631385, 37393646324743474131175844128382, 23982636944424785774878145339932⟩ :=
  extendBlock 2048 checkpoint_2124679_413696 (by decide +kernel)

private theorem checkpoint_2124679_417792 : block 43297879464872396318067159919399 1 initial 417792 = ⟨10529091934188540810109607433705, 16608691490308232712536156497216, 1864181897910005605401947756396⟩ :=
  extendBlock 2048 checkpoint_2124679_415744 (by decide +kernel)

private theorem checkpoint_2124679_419840 : block 43297879464872396318067159919399 1 initial 419840 = ⟨33964803245464802776875555376547, 15337126875329278105703148924200, 28279910406696161880489400320078⟩ :=
  extendBlock 2048 checkpoint_2124679_417792 (by decide +kernel)

private theorem checkpoint_2124679_421888 : block 43297879464872396318067159919399 1 initial 421888 = ⟨29208263270315567445110440833465, 37565091458846748244901421150048, 2870665174437058034659410316686⟩ :=
  extendBlock 2048 checkpoint_2124679_419840 (by decide +kernel)

private theorem checkpoint_2124679_423936 : block 43297879464872396318067159919399 1 initial 423936 = ⟨1615131111573507294213871243490, 13601450019887773748684475719266, 28320753754321746109976751419915⟩ :=
  extendBlock 2048 checkpoint_2124679_421888 (by decide +kernel)

private theorem checkpoint_2124679_425984 : block 43297879464872396318067159919399 1 initial 425984 = ⟨27530331030650893846241184513116, 1163741447580728142832259888701, 33555393576344878916290788240920⟩ :=
  extendBlock 2048 checkpoint_2124679_423936 (by decide +kernel)

private theorem checkpoint_2124679_428032 : block 43297879464872396318067159919399 1 initial 428032 = ⟨24191150804132831790299828944691, 40848463050674893773245641535533, 26194206379620066673726490957240⟩ :=
  extendBlock 2048 checkpoint_2124679_425984 (by decide +kernel)

private theorem checkpoint_2124679_430080 : block 43297879464872396318067159919399 1 initial 430080 = ⟨28075890471269827634030217499449, 11689555293195458653449011112177, 22386801443968326712905542260459⟩ :=
  extendBlock 2048 checkpoint_2124679_428032 (by decide +kernel)

private theorem checkpoint_2124679_432128 : block 43297879464872396318067159919399 1 initial 432128 = ⟨26065851586444887118846429562720, 32291068160465098783523179353957, 23063440971015093979587586284801⟩ :=
  extendBlock 2048 checkpoint_2124679_430080 (by decide +kernel)

private theorem checkpoint_2124679_434176 : block 43297879464872396318067159919399 1 initial 434176 = ⟨43064752072409041669784327270978, 27888142073407207729478475467282, 1548710485286371170279603109937⟩ :=
  extendBlock 2048 checkpoint_2124679_432128 (by decide +kernel)

private theorem checkpoint_2124679_436224 : block 43297879464872396318067159919399 1 initial 436224 = ⟨2262243673138382253011134789262, 38521624032432051194117884058459, 14541265947930780580172177918452⟩ :=
  extendBlock 2048 checkpoint_2124679_434176 (by decide +kernel)

private theorem checkpoint_2124679_438272 : block 43297879464872396318067159919399 1 initial 438272 = ⟨29732574682833662518108924672426, 4023303828666271190045169426909, 6344252065539517249017249202104⟩ :=
  extendBlock 2048 checkpoint_2124679_436224 (by decide +kernel)

private theorem checkpoint_2124679_440320 : block 43297879464872396318067159919399 1 initial 440320 = ⟨37707022567462560391722998535860, 13977383014109174252647071083814, 34653906864904863669608681783362⟩ :=
  extendBlock 2048 checkpoint_2124679_438272 (by decide +kernel)

private theorem checkpoint_2124679_442368 : block 43297879464872396318067159919399 1 initial 442368 = ⟨17033232273761880198473853911904, 28558274236815964896591129667577, 30501087394374749303781241331557⟩ :=
  extendBlock 2048 checkpoint_2124679_440320 (by decide +kernel)

private theorem checkpoint_2124679_444416 : block 43297879464872396318067159919399 1 initial 444416 = ⟨17100746462393725122234027255200, 2032662840964751218830047797597, 10023543378181292842766250658738⟩ :=
  extendBlock 2048 checkpoint_2124679_442368 (by decide +kernel)

private theorem checkpoint_2124679_446464 : block 43297879464872396318067159919399 1 initial 446464 = ⟨35352140446778650376932196253336, 23493926623174918934629552220631, 41821527471815093175775854832002⟩ :=
  extendBlock 2048 checkpoint_2124679_444416 (by decide +kernel)

private theorem checkpoint_2124679_448512 : block 43297879464872396318067159919399 1 initial 448512 = ⟨3241582559300049965038241556486, 6573365373493599799795635515097, 11789821664339426614493813395387⟩ :=
  extendBlock 2048 checkpoint_2124679_446464 (by decide +kernel)

private theorem checkpoint_2124679_450560 : block 43297879464872396318067159919399 1 initial 450560 = ⟨15655942717307869741517548741380, 18995003898167414240707715381264, 40065089975023259056424551411022⟩ :=
  extendBlock 2048 checkpoint_2124679_448512 (by decide +kernel)

private theorem checkpoint_2124679_452608 : block 43297879464872396318067159919399 1 initial 452608 = ⟨5415547239878530501082379652268, 36161745840320849978835922187668, 18656497257230146781399132820528⟩ :=
  extendBlock 2048 checkpoint_2124679_450560 (by decide +kernel)

private theorem checkpoint_2124679_454656 : block 43297879464872396318067159919399 1 initial 454656 = ⟨29678424117670644580970856762313, 15764295369815967791271977591583, 4600600179459518969704327347241⟩ :=
  extendBlock 2048 checkpoint_2124679_452608 (by decide +kernel)

private theorem checkpoint_2124679_456704 : block 43297879464872396318067159919399 1 initial 456704 = ⟨34307937171745595909572802923595, 40040623348211043340214243715653, 12648409603744552309861500497548⟩ :=
  extendBlock 2048 checkpoint_2124679_454656 (by decide +kernel)

private theorem checkpoint_2124679_458752 : block 43297879464872396318067159919399 1 initial 458752 = ⟨36884534874589771839568959825438, 22147129375912279965536481995881, 31332725556745814681706262625960⟩ :=
  extendBlock 2048 checkpoint_2124679_456704 (by decide +kernel)

private theorem checkpoint_2124679_460800 : block 43297879464872396318067159919399 1 initial 460800 = ⟨24358864306776501125080714955141, 26358922153322211888090968275355, 6139609819903879360401792587723⟩ :=
  extendBlock 2048 checkpoint_2124679_458752 (by decide +kernel)

private theorem checkpoint_2124679_462848 : block 43297879464872396318067159919399 1 initial 462848 = ⟨16674707628554802624653272224515, 18451522374631968201077815875967, 40219207851074830186104886867636⟩ :=
  extendBlock 2048 checkpoint_2124679_460800 (by decide +kernel)

private theorem checkpoint_2124679_464896 : block 43297879464872396318067159919399 1 initial 464896 = ⟨38302321231790511692953755987255, 24217704753234996592292579612620, 28936132782590060082431892438630⟩ :=
  extendBlock 2048 checkpoint_2124679_462848 (by decide +kernel)

private theorem checkpoint_2124679_466944 : block 43297879464872396318067159919399 1 initial 466944 = ⟨26672104211258062408800061821460, 39926673201579723986572141099722, 8081694656260643766726635009186⟩ :=
  extendBlock 2048 checkpoint_2124679_464896 (by decide +kernel)

private theorem checkpoint_2124679_468992 : block 43297879464872396318067159919399 1 initial 468992 = ⟨3511254515718289642839673018181, 8703543330116323276235236645404, 31668439999545698592816191960110⟩ :=
  extendBlock 2048 checkpoint_2124679_466944 (by decide +kernel)

private theorem checkpoint_2124679_471040 : block 43297879464872396318067159919399 1 initial 471040 = ⟨23883869681088248596629037277194, 28857893392213282485432800958931, 5742524630947757332441951964360⟩ :=
  extendBlock 2048 checkpoint_2124679_468992 (by decide +kernel)

private theorem checkpoint_2124679_473088 : block 43297879464872396318067159919399 1 initial 473088 = ⟨5451071383925967862960090162332, 5625721464597003456339467695145, 13341865951165508068594629662883⟩ :=
  extendBlock 2048 checkpoint_2124679_471040 (by decide +kernel)

private theorem checkpoint_2124679_475136 : block 43297879464872396318067159919399 1 initial 475136 = ⟨36021941660016842227133320125159, 29826445008214992244169346826451, 23523278664826358256514837626540⟩ :=
  extendBlock 2048 checkpoint_2124679_473088 (by decide +kernel)

private theorem checkpoint_2124679_477184 : block 43297879464872396318067159919399 1 initial 477184 = ⟨3872366765202183054843738270270, 24958160287122514220744852999627, 41441743311554945907589596024092⟩ :=
  extendBlock 2048 checkpoint_2124679_475136 (by decide +kernel)

private theorem checkpoint_2124679_479232 : block 43297879464872396318067159919399 1 initial 479232 = ⟨9448821869987816586295680821633, 25205805685078364979389956446089, 43091785661870140323517400341878⟩ :=
  extendBlock 2048 checkpoint_2124679_477184 (by decide +kernel)

private theorem checkpoint_2124679_481280 : block 43297879464872396318067159919399 1 initial 481280 = ⟨19205851359822691497469844949341, 19228721890334484045974574767532, 37029626255038081249874947871950⟩ :=
  extendBlock 2048 checkpoint_2124679_479232 (by decide +kernel)

private theorem checkpoint_2124679_483328 : block 43297879464872396318067159919399 1 initial 483328 = ⟨5783343007117803724897789405229, 2911824718222425672534879442152, 36734746794295038078599311236647⟩ :=
  extendBlock 2048 checkpoint_2124679_481280 (by decide +kernel)

private theorem checkpoint_2124679_485376 : block 43297879464872396318067159919399 1 initial 485376 = ⟨39799857652179403860185721415809, 21659267856538766358681926871860, 17057980130333642396334892560252⟩ :=
  extendBlock 2048 checkpoint_2124679_483328 (by decide +kernel)

private theorem checkpoint_2124679_487424 : block 43297879464872396318067159919399 1 initial 487424 = ⟨10880792752569124723802635572127, 38349322810106443917465651152675, 30726471484213728605047730028752⟩ :=
  extendBlock 2048 checkpoint_2124679_485376 (by decide +kernel)

private theorem checkpoint_2124679_489472 : block 43297879464872396318067159919399 1 initial 489472 = ⟨4425314888632337238430733603854, 34562522392872925952485587514388, 26618740316010153836930417073966⟩ :=
  extendBlock 2048 checkpoint_2124679_487424 (by decide +kernel)

private theorem checkpoint_2124679_491520 : block 43297879464872396318067159919399 1 initial 491520 = ⟨9029830296898536752030548027373, 14490954278664106624051526924350, 17372279873874147917474983722038⟩ :=
  extendBlock 2048 checkpoint_2124679_489472 (by decide +kernel)

private theorem checkpoint_2124679_493568 : block 43297879464872396318067159919399 1 initial 493568 = ⟨17382743826138426426833981372244, 9727254005810669341740683397925, 9429690631701057865425423529525⟩ :=
  extendBlock 2048 checkpoint_2124679_491520 (by decide +kernel)

private theorem checkpoint_2124679_495616 : block 43297879464872396318067159919399 1 initial 495616 = ⟨20302803385676744583504542912675, 26497654627706636776967021235121, 21613283669885699364547613232863⟩ :=
  extendBlock 2048 checkpoint_2124679_493568 (by decide +kernel)

private theorem checkpoint_2124679_497664 : block 43297879464872396318067159919399 1 initial 497664 = ⟨38731561104903311253422788297201, 37357941186325620777649640173308, 22290585073356185141308687872667⟩ :=
  extendBlock 2048 checkpoint_2124679_495616 (by decide +kernel)

private theorem checkpoint_2124679_499712 : block 43297879464872396318067159919399 1 initial 499712 = ⟨28861293752076873166394087226368, 22128740700504309372624164337814, 8083232788391613641305097551409⟩ :=
  extendBlock 2048 checkpoint_2124679_497664 (by decide +kernel)

private theorem checkpoint_2124679_501760 : block 43297879464872396318067159919399 1 initial 501760 = ⟨35990076712376534342557398516379, 32656022039308974262644527485042, 29198677805436784582517363682101⟩ :=
  extendBlock 2048 checkpoint_2124679_499712 (by decide +kernel)

private theorem checkpoint_2124679_503808 : block 43297879464872396318067159919399 1 initial 503808 = ⟨30011993473573958412524474360586, 38639463577571916512972785606336, 29192545530927066778685459414516⟩ :=
  extendBlock 2048 checkpoint_2124679_501760 (by decide +kernel)

private theorem checkpoint_2124679_505856 : block 43297879464872396318067159919399 1 initial 505856 = ⟨1165572497549978245345464862429, 32437616675817841385767803282184, 5479822691052017862612426677331⟩ :=
  extendBlock 2048 checkpoint_2124679_503808 (by decide +kernel)

private theorem checkpoint_2124679_507904 : block 43297879464872396318067159919399 1 initial 507904 = ⟨22468217749712637696823945606923, 2562740106718276473213432344135, 21041281756264877721341608794766⟩ :=
  extendBlock 2048 checkpoint_2124679_505856 (by decide +kernel)

private theorem checkpoint_2124679_509952 : block 43297879464872396318067159919399 1 initial 509952 = ⟨2186535665097361246825534603752, 35860052455806176119442219383225, 14464120080979245842695447093884⟩ :=
  extendBlock 2048 checkpoint_2124679_507904 (by decide +kernel)

private theorem checkpoint_2124679_512000 : block 43297879464872396318067159919399 1 initial 512000 = ⟨2238030864993491960372718645896, 7182126990546119198775680167015, 27218683720301815116078018678000⟩ :=
  extendBlock 2048 checkpoint_2124679_509952 (by decide +kernel)

private theorem checkpoint_2124679_514048 : block 43297879464872396318067159919399 1 initial 514048 = ⟨41193105242774659957058990614903, 3679400980204185391318116736789, 36244753910567159907844209252402⟩ :=
  extendBlock 2048 checkpoint_2124679_512000 (by decide +kernel)

private theorem checkpoint_2124679_516096 : block 43297879464872396318067159919399 1 initial 516096 = ⟨34152792712286841493025449010350, 20731567544105236467663927392656, 11767192022140414462617688247692⟩ :=
  extendBlock 2048 checkpoint_2124679_514048 (by decide +kernel)

private theorem checkpoint_2124679_518144 : block 43297879464872396318067159919399 1 initial 518144 = ⟨28705658606820695869910965730444, 14435795781029498747615967753994, 20167679256882225076301376265188⟩ :=
  extendBlock 2048 checkpoint_2124679_516096 (by decide +kernel)

private theorem checkpoint_2124679_520192 : block 43297879464872396318067159919399 1 initial 520192 = ⟨4522526628940531296843057016634, 23454705175234188247159181764009, 21981893972667490784781480638977⟩ :=
  extendBlock 2048 checkpoint_2124679_518144 (by decide +kernel)

private theorem checkpoint_2124679_522240 : block 43297879464872396318067159919399 1 initial 522240 = ⟨16936130347371412975401296713653, 3094082221223157386094582196447, 31160450193126744575148542754643⟩ :=
  extendBlock 2048 checkpoint_2124679_520192 (by decide +kernel)

private theorem checkpoint_2124679_524288 : block 43297879464872396318067159919399 1 initial 524288 = ⟨20752569288890733176560531466818, 31974442603165024509988994168270, 27459404362489751541143658642903⟩ :=
  extendBlock 2048 checkpoint_2124679_522240 (by decide +kernel)

private theorem checkpoint_2124679_526336 : block 43297879464872396318067159919399 1 initial 526336 = ⟨7039782143574813622606166688299, 40462902346611299580245645208545, 42441572306541739803077140849816⟩ :=
  extendBlock 2048 checkpoint_2124679_524288 (by decide +kernel)

private theorem checkpoint_2124679_528384 : block 43297879464872396318067159919399 1 initial 528384 = ⟨13515530998037958416373446948730, 28632371462679603872431866214971, 16176165944070304228569725453630⟩ :=
  extendBlock 2048 checkpoint_2124679_526336 (by decide +kernel)

private theorem checkpoint_2124679_530432 : block 43297879464872396318067159919399 1 initial 530432 = ⟨38300119184347379752032141046046, 32290180514284786477956416587698, 8690062006985373504094106855109⟩ :=
  extendBlock 2048 checkpoint_2124679_528384 (by decide +kernel)

private theorem checkpoint_2124679_532480 : block 43297879464872396318067159919399 1 initial 532480 = ⟨10283864387802998452733734505191, 28731778647121419973474109669107, 6150914122787276809177155731191⟩ :=
  extendBlock 2048 checkpoint_2124679_530432 (by decide +kernel)

private theorem checkpoint_2124679_534528 : block 43297879464872396318067159919399 1 initial 534528 = ⟨42533036106961948388296141926976, 23117080287683795754439435677452, 26219713779687482928240123835434⟩ :=
  extendBlock 2048 checkpoint_2124679_532480 (by decide +kernel)

private theorem checkpoint_2124679_536576 : block 43297879464872396318067159919399 1 initial 536576 = ⟨12943478184993197450466630116878, 27287553692688895626696788966447, 38652040030411685465863229324813⟩ :=
  extendBlock 2048 checkpoint_2124679_534528 (by decide +kernel)

private theorem checkpoint_2124679_538624 : block 43297879464872396318067159919399 1 initial 538624 = ⟨518112484260601458687877607764, 29331076854544922384112222259793, 41256905760628001456733587924553⟩ :=
  extendBlock 2048 checkpoint_2124679_536576 (by decide +kernel)

private theorem checkpoint_2124679_540672 : block 43297879464872396318067159919399 1 initial 540672 = ⟨41865324525986972278075958101698, 22484497397368606846573951393015, 40897625046850050007267866031645⟩ :=
  extendBlock 2048 checkpoint_2124679_538624 (by decide +kernel)

private theorem checkpoint_2124679_542720 : block 43297879464872396318067159919399 1 initial 542720 = ⟨9537451838998988629367093827147, 9015706862667593057749552895186, 19287758659202848832857357669812⟩ :=
  extendBlock 2048 checkpoint_2124679_540672 (by decide +kernel)

private theorem checkpoint_2124679_544768 : block 43297879464872396318067159919399 1 initial 544768 = ⟨1436373179942584082234431042244, 14721125665595814506376090782162, 11439601608795406405939189000620⟩ :=
  extendBlock 2048 checkpoint_2124679_542720 (by decide +kernel)

private theorem checkpoint_2124679_546816 : block 43297879464872396318067159919399 1 initial 546816 = ⟨8030883825002622232981391801058, 33111046833890126527519212653656, 16628201676710404915739615681422⟩ :=
  extendBlock 2048 checkpoint_2124679_544768 (by decide +kernel)

private theorem checkpoint_2124679_548864 : block 43297879464872396318067159919399 1 initial 548864 = ⟨41155905375095206751267687465783, 10757829504431898080635886173174, 12626979665417959577043559347848⟩ :=
  extendBlock 2048 checkpoint_2124679_546816 (by decide +kernel)

private theorem checkpoint_2124679_550912 : block 43297879464872396318067159919399 1 initial 550912 = ⟨15474387725671680789766603875147, 25803282971790938669943575928505, 30609120991824047740381554183581⟩ :=
  extendBlock 2048 checkpoint_2124679_548864 (by decide +kernel)

private theorem checkpoint_2124679_552960 : block 43297879464872396318067159919399 1 initial 552960 = ⟨20361005949489987735367991687480, 23172428302994233257831675322502, 15797127035666544211284458416018⟩ :=
  extendBlock 2048 checkpoint_2124679_550912 (by decide +kernel)

private theorem checkpoint_2124679_555008 : block 43297879464872396318067159919399 1 initial 555008 = ⟨36226527266022906004427891830351, 37258725306438241259266384572091, 23339153715495226700484193101943⟩ :=
  extendBlock 2048 checkpoint_2124679_552960 (by decide +kernel)

private theorem checkpoint_2124679_557056 : block 43297879464872396318067159919399 1 initial 557056 = ⟨279659192690314432987603698430, 38641359714587506266273559902360, 905386454507698157955892363723⟩ :=
  extendBlock 2048 checkpoint_2124679_555008 (by decide +kernel)

private theorem checkpoint_2124679_559104 : block 43297879464872396318067159919399 1 initial 559104 = ⟨14034306116713036438870851919465, 21579251696209087363071265573538, 41760539376765384319663082307953⟩ :=
  extendBlock 2048 checkpoint_2124679_557056 (by decide +kernel)

private theorem checkpoint_2124679_561152 : block 43297879464872396318067159919399 1 initial 561152 = ⟨19215714444803493735417342219101, 39593873630814105037264391169753, 21714184232463087120999937249336⟩ :=
  extendBlock 2048 checkpoint_2124679_559104 (by decide +kernel)

private theorem checkpoint_2124679_563200 : block 43297879464872396318067159919399 1 initial 563200 = ⟨26024751678423187079741952281515, 6017495853032880711823784696603, 9475768829041896754174885090921⟩ :=
  extendBlock 2048 checkpoint_2124679_561152 (by decide +kernel)

private theorem checkpoint_2124679_565248 : block 43297879464872396318067159919399 1 initial 565248 = ⟨8492217888019006701141834879807, 17895984608010161033641463237419, 28236360570453781188684846322348⟩ :=
  extendBlock 2048 checkpoint_2124679_563200 (by decide +kernel)

private theorem checkpoint_2124679_567296 : block 43297879464872396318067159919399 1 initial 567296 = ⟨10412170151260994136548849705194, 19654581562118943627768563534262, 40056690316722947959071600164589⟩ :=
  extendBlock 2048 checkpoint_2124679_565248 (by decide +kernel)

private theorem checkpoint_2124679_569344 : block 43297879464872396318067159919399 1 initial 569344 = ⟨11132056289389310279597847395422, 42092654929211408179306408276202, 23027475762262575531178031124662⟩ :=
  extendBlock 2048 checkpoint_2124679_567296 (by decide +kernel)

private theorem checkpoint_2124679_571392 : block 43297879464872396318067159919399 1 initial 571392 = ⟨4660038128312711755797185783884, 27194523850946300060241484893379, 22219552270413933218498212233251⟩ :=
  extendBlock 2048 checkpoint_2124679_569344 (by decide +kernel)

private theorem checkpoint_2124679_573440 : block 43297879464872396318067159919399 1 initial 573440 = ⟨27118528366971342929844972670865, 21423085844721818731774910260031, 7713652760241990183390465334657⟩ :=
  extendBlock 2048 checkpoint_2124679_571392 (by decide +kernel)

private theorem checkpoint_2124679_575488 : block 43297879464872396318067159919399 1 initial 575488 = ⟨898387193113064963427978696165, 9421952526093186072845496629592, 33655364319097034414454019428545⟩ :=
  extendBlock 2048 checkpoint_2124679_573440 (by decide +kernel)

private theorem checkpoint_2124679_577536 : block 43297879464872396318067159919399 1 initial 577536 = ⟨29114087002596781110626812508751, 10693025207445081617881868882843, 13618107030944403596088514216413⟩ :=
  extendBlock 2048 checkpoint_2124679_575488 (by decide +kernel)

private theorem checkpoint_2124679_579584 : block 43297879464872396318067159919399 1 initial 579584 = ⟨41225445250731929885984385152907, 42959782559454044076408001115718, 33891787093768306193772763312179⟩ :=
  extendBlock 2048 checkpoint_2124679_577536 (by decide +kernel)

private theorem checkpoint_2124679_581632 : block 43297879464872396318067159919399 1 initial 581632 = ⟨34380662474010203654296285463826, 6276410851047178732718139759370, 4744330572542946183679082125250⟩ :=
  extendBlock 2048 checkpoint_2124679_579584 (by decide +kernel)

private theorem checkpoint_2124679_583680 : block 43297879464872396318067159919399 1 initial 583680 = ⟨22401855248152967749528576895722, 26888861990285956687496712660824, 15292644405657330128895131857930⟩ :=
  extendBlock 2048 checkpoint_2124679_581632 (by decide +kernel)

private theorem checkpoint_2124679_585728 : block 43297879464872396318067159919399 1 initial 585728 = ⟨31726538149519546231149307470593, 12267635972088096347919084634521, 27982231775448872689561151846280⟩ :=
  extendBlock 2048 checkpoint_2124679_583680 (by decide +kernel)

private theorem checkpoint_2124679_587776 : block 43297879464872396318067159919399 1 initial 587776 = ⟨22048386927112140822801588254853, 37110179559534418496862478632796, 27688134451514974871413099595739⟩ :=
  extendBlock 2048 checkpoint_2124679_585728 (by decide +kernel)

private theorem checkpoint_2124679_589824 : block 43297879464872396318067159919399 1 initial 589824 = ⟨11171492609149252787895567776538, 34688619495226006025247764267693, 11505441870326780628451621178859⟩ :=
  extendBlock 2048 checkpoint_2124679_587776 (by decide +kernel)

private theorem checkpoint_2124679_591872 : block 43297879464872396318067159919399 1 initial 591872 = ⟨19187514649620318974531919449483, 14794556654967808604557626925428, 12127306012561686621507041541261⟩ :=
  extendBlock 2048 checkpoint_2124679_589824 (by decide +kernel)

private theorem checkpoint_2124679_593920 : block 43297879464872396318067159919399 1 initial 593920 = ⟨2045178859596341014781478472270, 24519559789900722029517782941788, 21556165543677479272555972276873⟩ :=
  extendBlock 2048 checkpoint_2124679_591872 (by decide +kernel)

private theorem checkpoint_2124679_595968 : block 43297879464872396318067159919399 1 initial 595968 = ⟨23405575322828204621621102127285, 19171308221867537589541438428429, 26802150074800404545241028340037⟩ :=
  extendBlock 2048 checkpoint_2124679_593920 (by decide +kernel)

private theorem checkpoint_2124679_598016 : block 43297879464872396318067159919399 1 initial 598016 = ⟨16117475265831027514522546761351, 12139737919357527444150639665833, 30685318315098304889836804944462⟩ :=
  extendBlock 2048 checkpoint_2124679_595968 (by decide +kernel)

private theorem checkpoint_2124679_600064 : block 43297879464872396318067159919399 1 initial 600064 = ⟨23537862190753441878013330714725, 335686772798803910728914831205, 9779709074729485390195095959316⟩ :=
  extendBlock 2048 checkpoint_2124679_598016 (by decide +kernel)

private theorem checkpoint_2124679_602112 : block 43297879464872396318067159919399 1 initial 602112 = ⟨17511557884405521222911560762179, 29508404850353043964019928938439, 2112822876055672888643214924744⟩ :=
  extendBlock 2048 checkpoint_2124679_600064 (by decide +kernel)

private theorem checkpoint_2124679_604160 : block 43297879464872396318067159919399 1 initial 604160 = ⟨41408053405582158358434014053207, 25036569450339034567411409571360, 24646639279733919645730535575482⟩ :=
  extendBlock 2048 checkpoint_2124679_602112 (by decide +kernel)

private theorem checkpoint_2124679_606208 : block 43297879464872396318067159919399 1 initial 606208 = ⟨10042495742557158463238211957111, 39321599801044386414670219490921, 7165453842949014384147001020213⟩ :=
  extendBlock 2048 checkpoint_2124679_604160 (by decide +kernel)

private theorem checkpoint_2124679_608256 : block 43297879464872396318067159919399 1 initial 608256 = ⟨19507166556677385073315325656440, 13813380860313636067674796356070, 41231109564276275783273984429350⟩ :=
  extendBlock 2048 checkpoint_2124679_606208 (by decide +kernel)

private theorem checkpoint_2124679_610304 : block 43297879464872396318067159919399 1 initial 610304 = ⟨25938877522103692362995464892740, 23655592437817793648420515510748, 14008185857099371566599639577009⟩ :=
  extendBlock 2048 checkpoint_2124679_608256 (by decide +kernel)

private theorem checkpoint_2124679_612352 : block 43297879464872396318067159919399 1 initial 612352 = ⟨19426208095314855796386302379544, 18398037247553461662152621843665, 745156337112470040640008758125⟩ :=
  extendBlock 2048 checkpoint_2124679_610304 (by decide +kernel)

private theorem checkpoint_2124679_614400 : block 43297879464872396318067159919399 1 initial 614400 = ⟨2334359163594445311955578865599, 5506193893715660268267283719383, 13821267554504964226504513407240⟩ :=
  extendBlock 2048 checkpoint_2124679_612352 (by decide +kernel)

private theorem checkpoint_2124679_616448 : block 43297879464872396318067159919399 1 initial 616448 = ⟨6345503579351222423401183035716, 17704620281996540193050719470810, 33249467578106419605658666969370⟩ :=
  extendBlock 2048 checkpoint_2124679_614400 (by decide +kernel)

private theorem checkpoint_2124679_618496 : block 43297879464872396318067159919399 1 initial 618496 = ⟨10831569318164335714191938285361, 15378557807980187389536020199808, 4752440027855989481308280660755⟩ :=
  extendBlock 2048 checkpoint_2124679_616448 (by decide +kernel)

private theorem checkpoint_2124679_620544 : block 43297879464872396318067159919399 1 initial 620544 = ⟨10780321053258107481897124777711, 714173672414714899301743675793, 7152248353374525884513246862299⟩ :=
  extendBlock 2048 checkpoint_2124679_618496 (by decide +kernel)

private theorem checkpoint_2124679_622592 : block 43297879464872396318067159919399 1 initial 622592 = ⟨14358079733553084499900536339146, 27573344602926357585995919328837, 15884674915093680160370667339181⟩ :=
  extendBlock 2048 checkpoint_2124679_620544 (by decide +kernel)

private theorem checkpoint_2124679_624640 : block 43297879464872396318067159919399 1 initial 624640 = ⟨16819205934978339159435424935230, 3469790714922799236350822536364, 2847315373426048565998259589331⟩ :=
  extendBlock 2048 checkpoint_2124679_622592 (by decide +kernel)

private theorem checkpoint_2124679_626688 : block 43297879464872396318067159919399 1 initial 626688 = ⟨7979249999531966793985693935687, 23337284896388601002310869070631, 38085018771263003685425615998460⟩ :=
  extendBlock 2048 checkpoint_2124679_624640 (by decide +kernel)

private theorem checkpoint_2124679_628736 : block 43297879464872396318067159919399 1 initial 628736 = ⟨4327074899458369387108955051448, 19015514978219803614897052448016, 38243172992728378605404349480638⟩ :=
  extendBlock 2048 checkpoint_2124679_626688 (by decide +kernel)

private theorem checkpoint_2124679_630784 : block 43297879464872396318067159919399 1 initial 630784 = ⟨16158269592237243570450774763865, 2312461638953700335496256063877, 15669263448985896945407712289200⟩ :=
  extendBlock 2048 checkpoint_2124679_628736 (by decide +kernel)

private theorem checkpoint_2124679_632832 : block 43297879464872396318067159919399 1 initial 632832 = ⟨4683129706593666802458810069587, 18976503566911369972101701094744, 4948420756962693293851499097834⟩ :=
  extendBlock 2048 checkpoint_2124679_630784 (by decide +kernel)

private theorem checkpoint_2124679_634880 : block 43297879464872396318067159919399 1 initial 634880 = ⟨41859759097596333632358367912731, 14936721150842181360886699002296, 2392078301104442826405624316288⟩ :=
  extendBlock 2048 checkpoint_2124679_632832 (by decide +kernel)

private theorem checkpoint_2124679_636928 : block 43297879464872396318067159919399 1 initial 636928 = ⟨30245827640541680742546025634626, 7001994440589337956442275957211, 13977786051817821866839495480460⟩ :=
  extendBlock 2048 checkpoint_2124679_634880 (by decide +kernel)

private theorem checkpoint_2124679_638976 : block 43297879464872396318067159919399 1 initial 638976 = ⟨39428989285852201563473763627885, 4538304074968007145316263637784, 4453507069045242266594493720805⟩ :=
  extendBlock 2048 checkpoint_2124679_636928 (by decide +kernel)

private theorem checkpoint_2124679_641024 : block 43297879464872396318067159919399 1 initial 641024 = ⟨17135591528050162045284148529318, 41481706225804279528863485497398, 36036230855366456820414730361380⟩ :=
  extendBlock 2048 checkpoint_2124679_638976 (by decide +kernel)

private theorem checkpoint_2124679_643072 : block 43297879464872396318067159919399 1 initial 643072 = ⟨28790389653320871086041569478696, 6823437180829687317813159935131, 11092500440040072386790194840518⟩ :=
  extendBlock 2048 checkpoint_2124679_641024 (by decide +kernel)

private theorem checkpoint_2124679_645120 : block 43297879464872396318067159919399 1 initial 645120 = ⟨5236641869443461451642228741838, 4073188904137560818981873557900, 7982611290683638207154985653985⟩ :=
  extendBlock 2048 checkpoint_2124679_643072 (by decide +kernel)

private theorem checkpoint_2124679_647168 : block 43297879464872396318067159919399 1 initial 647168 = ⟨28159376726321239886720228286014, 4899387723034424673666264132321, 36169187785749484966870025856762⟩ :=
  extendBlock 2048 checkpoint_2124679_645120 (by decide +kernel)

private theorem checkpoint_2124679_649216 : block 43297879464872396318067159919399 1 initial 649216 = ⟨32374561050353034189255019026945, 7116127565830500474667327189194, 14389057105324168393476524771897⟩ :=
  extendBlock 2048 checkpoint_2124679_647168 (by decide +kernel)

private theorem checkpoint_2124679_651264 : block 43297879464872396318067159919399 1 initial 651264 = ⟨6621283824988052569602561227391, 18576943271285827479523940613013, 39593198875994996073160181029311⟩ :=
  extendBlock 2048 checkpoint_2124679_649216 (by decide +kernel)

private theorem checkpoint_2124679_653312 : block 43297879464872396318067159919399 1 initial 653312 = ⟨16624723817625124721390570921835, 39126479354835778424454877996548, 22957825120706649530528178320524⟩ :=
  extendBlock 2048 checkpoint_2124679_651264 (by decide +kernel)

private theorem checkpoint_2124679_655360 : block 43297879464872396318067159919399 1 initial 655360 = ⟨8187961183144531137856614059638, 12017605699837002806752464146959, 41366531373087325001411243946846⟩ :=
  extendBlock 2048 checkpoint_2124679_653312 (by decide +kernel)

private theorem checkpoint_2124679_657408 : block 43297879464872396318067159919399 1 initial 657408 = ⟨10941029104262571052533548469828, 21927339638940521343696751438402, 30770294442772603417292225990085⟩ :=
  extendBlock 2048 checkpoint_2124679_655360 (by decide +kernel)

private theorem checkpoint_2124679_659456 : block 43297879464872396318067159919399 1 initial 659456 = ⟨35074587873864153223092790471766, 25647042685242391434672300453618, 36347527922147678707765522680865⟩ :=
  extendBlock 2048 checkpoint_2124679_657408 (by decide +kernel)

private theorem checkpoint_2124679_661504 : block 43297879464872396318067159919399 1 initial 661504 = ⟨37543818854002516714062064566764, 42166509897587109492531180528785, 19963384323152365687698196582744⟩ :=
  extendBlock 2048 checkpoint_2124679_659456 (by decide +kernel)

private theorem checkpoint_2124679_663552 : block 43297879464872396318067159919399 1 initial 663552 = ⟨30559913926617807386550810006705, 6305677014221792890934556499048, 35498963967598522898609673165930⟩ :=
  extendBlock 2048 checkpoint_2124679_661504 (by decide +kernel)

private theorem checkpoint_2124679_665600 : block 43297879464872396318067159919399 1 initial 665600 = ⟨6466243185198843370275149029264, 40206489765302926324623041980207, 30143388750839473339344839495871⟩ :=
  extendBlock 2048 checkpoint_2124679_663552 (by decide +kernel)

private theorem checkpoint_2124679_667648 : block 43297879464872396318067159919399 1 initial 667648 = ⟨31167253582195303590973197504474, 38602832579127342202038713307614, 7510989919931820658133801729989⟩ :=
  extendBlock 2048 checkpoint_2124679_665600 (by decide +kernel)

private theorem checkpoint_2124679_669696 : block 43297879464872396318067159919399 1 initial 669696 = ⟨6235429802375349285174452742105, 26533005008151223924116695698919, 474004789551337476150839693378⟩ :=
  extendBlock 2048 checkpoint_2124679_667648 (by decide +kernel)

private theorem checkpoint_2124679_671744 : block 43297879464872396318067159919399 1 initial 671744 = ⟨436459753875528325440971159455, 34022247995025469535229713716588, 13166160067212457637058320014513⟩ :=
  extendBlock 2048 checkpoint_2124679_669696 (by decide +kernel)

private theorem checkpoint_2124679_673792 : block 43297879464872396318067159919399 1 initial 673792 = ⟨19622953634284261405140007045215, 2394840346470619464936593343915, 12212936620045787492638050204962⟩ :=
  extendBlock 2048 checkpoint_2124679_671744 (by decide +kernel)

private theorem checkpoint_2124679_675840 : block 43297879464872396318067159919399 1 initial 675840 = ⟨29632976980473653348899279614768, 32111105186591653831183196976152, 41307607107879175150242119127178⟩ :=
  extendBlock 2048 checkpoint_2124679_673792 (by decide +kernel)

private theorem checkpoint_2124679_677888 : block 43297879464872396318067159919399 1 initial 677888 = ⟨36339430076816390979572157536587, 32084421177484215821018922312585, 9411448625585313081751873381074⟩ :=
  extendBlock 2048 checkpoint_2124679_675840 (by decide +kernel)

private theorem checkpoint_2124679_679936 : block 43297879464872396318067159919399 1 initial 679936 = ⟨42641599396164842699511041803216, 33028641235370366145966973991892, 33347137634481342546230631276673⟩ :=
  extendBlock 2048 checkpoint_2124679_677888 (by decide +kernel)

private theorem checkpoint_2124679_681984 : block 43297879464872396318067159919399 1 initial 681984 = ⟨21313659393037281631650512041532, 33656068472053091570525867374087, 15111985625342385203448388447908⟩ :=
  extendBlock 2048 checkpoint_2124679_679936 (by decide +kernel)

private theorem checkpoint_2124679_684032 : block 43297879464872396318067159919399 1 initial 684032 = ⟨36835888837579739683804556529767, 8370097125151864592050365916382, 21045222600954772431508002984824⟩ :=
  extendBlock 2048 checkpoint_2124679_681984 (by decide +kernel)

private theorem checkpoint_2124679_686080 : block 43297879464872396318067159919399 1 initial 686080 = ⟨1123116250417530869224332095205, 40207047590311653762888502100221, 777332774930190772018172722947⟩ :=
  extendBlock 2048 checkpoint_2124679_684032 (by decide +kernel)

private theorem checkpoint_2124679_688128 : block 43297879464872396318067159919399 1 initial 688128 = ⟨26595342373034812019900339238723, 11489312776811352495216222054691, 2066656526106772547503869651805⟩ :=
  extendBlock 2048 checkpoint_2124679_686080 (by decide +kernel)

private theorem checkpoint_2124679_690176 : block 43297879464872396318067159919399 1 initial 690176 = ⟨40103091458544282135123888776023, 4360384204082160237787566968228, 7780186899466009001648023079299⟩ :=
  extendBlock 2048 checkpoint_2124679_688128 (by decide +kernel)

private theorem checkpoint_2124679_692224 : block 43297879464872396318067159919399 1 initial 692224 = ⟨15193859932856278977101160449707, 9096945096980138566096962751563, 16368020121739541753917028683719⟩ :=
  extendBlock 2048 checkpoint_2124679_690176 (by decide +kernel)

private theorem checkpoint_2124679_694272 : block 43297879464872396318067159919399 1 initial 694272 = ⟨31020258710672022710599091549944, 25212195842474017881738439836467, 34833540998651443360230114889010⟩ :=
  extendBlock 2048 checkpoint_2124679_692224 (by decide +kernel)

private theorem checkpoint_2124679_696320 : block 43297879464872396318067159919399 1 initial 696320 = ⟨5575995404458295989018689122976, 15846562746536602080105716567600, 6890314400299618304148249458048⟩ :=
  extendBlock 2048 checkpoint_2124679_694272 (by decide +kernel)

private theorem checkpoint_2124679_698368 : block 43297879464872396318067159919399 1 initial 698368 = ⟨3426567367133389106986598498834, 28648022910902669451977782121546, 19477451952316336988237463595545⟩ :=
  extendBlock 2048 checkpoint_2124679_696320 (by decide +kernel)

private theorem checkpoint_2124679_700416 : block 43297879464872396318067159919399 1 initial 700416 = ⟨21674896094441969014963925437105, 21099949081666664685106610599884, 19371596477472259795053882456030⟩ :=
  extendBlock 2048 checkpoint_2124679_698368 (by decide +kernel)

private theorem checkpoint_2124679_702464 : block 43297879464872396318067159919399 1 initial 702464 = ⟨36163195215788552959645727408967, 27533403169267413429043952391408, 4166281528965773247019694781062⟩ :=
  extendBlock 2048 checkpoint_2124679_700416 (by decide +kernel)

private theorem checkpoint_2124679_704512 : block 43297879464872396318067159919399 1 initial 704512 = ⟨37587967648644436155489267996006, 2276014646741928609689321103263, 39514411374810083092498171954712⟩ :=
  extendBlock 2048 checkpoint_2124679_702464 (by decide +kernel)

private theorem checkpoint_2124679_706560 : block 43297879464872396318067159919399 1 initial 706560 = ⟨13322061381824599139913571811488, 24609505907094889605987036171975, 6482118078786417346356197623901⟩ :=
  extendBlock 2048 checkpoint_2124679_704512 (by decide +kernel)

private theorem checkpoint_2124679_708608 : block 43297879464872396318067159919399 1 initial 708608 = ⟨6679056667636567525821740737748, 18420975666224275984554799201899, 5427003885516083612291558196531⟩ :=
  extendBlock 2048 checkpoint_2124679_706560 (by decide +kernel)

private theorem checkpoint_2124679_710656 : block 43297879464872396318067159919399 1 initial 710656 = ⟨39585394777162098167795461695065, 31400996495577965869714386100924, 1102758666322131117571273051796⟩ :=
  extendBlock 2048 checkpoint_2124679_708608 (by decide +kernel)

private theorem checkpoint_2124679_712704 : block 43297879464872396318067159919399 1 initial 712704 = ⟨18445940478998271268191333245152, 27327286019344668447267034686054, 41178246151385277850378069126643⟩ :=
  extendBlock 2048 checkpoint_2124679_710656 (by decide +kernel)

private theorem checkpoint_2124679_714752 : block 43297879464872396318067159919399 1 initial 714752 = ⟨26084811064730589089035567834804, 27078387339718622377229619061038, 25156395893719397239061878821923⟩ :=
  extendBlock 2048 checkpoint_2124679_712704 (by decide +kernel)

private theorem checkpoint_2124679_716800 : block 43297879464872396318067159919399 1 initial 716800 = ⟨34133560893917438775860733621739, 15641036059313309487970520430292, 41675108649128144572874527930337⟩ :=
  extendBlock 2048 checkpoint_2124679_714752 (by decide +kernel)

private theorem checkpoint_2124679_718848 : block 43297879464872396318067159919399 1 initial 718848 = ⟨34686314731224058770331641593461, 38859035934852490733622186899327, 29272333275799535241765585404498⟩ :=
  extendBlock 2048 checkpoint_2124679_716800 (by decide +kernel)

private theorem checkpoint_2124679_720896 : block 43297879464872396318067159919399 1 initial 720896 = ⟨8708820608662756538916846524850, 3849506714314128323779993831590, 15664977040392249595072748361105⟩ :=
  extendBlock 2048 checkpoint_2124679_718848 (by decide +kernel)

private theorem checkpoint_2124679_722944 : block 43297879464872396318067159919399 1 initial 722944 = ⟨8722669554567782147923770504944, 35310854085919911324434288820191, 36335157246435481020167398710190⟩ :=
  extendBlock 2048 checkpoint_2124679_720896 (by decide +kernel)

private theorem checkpoint_2124679_724992 : block 43297879464872396318067159919399 1 initial 724992 = ⟨14205359173992379105312971687709, 38170883687460189289792932831580, 6562797003087129435363596209109⟩ :=
  extendBlock 2048 checkpoint_2124679_722944 (by decide +kernel)

private theorem checkpoint_2124679_727040 : block 43297879464872396318067159919399 1 initial 727040 = ⟨1393644028423722502963509767673, 20144363060705020142090743154958, 19724574579410470264546226665463⟩ :=
  extendBlock 2048 checkpoint_2124679_724992 (by decide +kernel)

private theorem checkpoint_2124679_729088 : block 43297879464872396318067159919399 1 initial 729088 = ⟨28739322079589572010866992299655, 1188400539200898116597744655794, 21121837551686872656761224244709⟩ :=
  extendBlock 2048 checkpoint_2124679_727040 (by decide +kernel)

private theorem checkpoint_2124679_731136 : block 43297879464872396318067159919399 1 initial 731136 = ⟨34910171205151331351722142310824, 16253666164099529360279875563271, 32182277453159038129552324914983⟩ :=
  extendBlock 2048 checkpoint_2124679_729088 (by decide +kernel)

private theorem checkpoint_2124679_733184 : block 43297879464872396318067159919399 1 initial 733184 = ⟨35093973573759690946414774896073, 17613486164453166789349326588144, 35100020960339446120189078544061⟩ :=
  extendBlock 2048 checkpoint_2124679_731136 (by decide +kernel)

private theorem checkpoint_2124679_735232 : block 43297879464872396318067159919399 1 initial 735232 = ⟨30469547871644636345565180778517, 11920771542076188957901710025776, 39413386800524219047506089541727⟩ :=
  extendBlock 2048 checkpoint_2124679_733184 (by decide +kernel)

private theorem checkpoint_2124679_737280 : block 43297879464872396318067159919399 1 initial 737280 = ⟨26966568532310441576453601496048, 617492506102411493802166216576, 11604317128107554883217439179634⟩ :=
  extendBlock 2048 checkpoint_2124679_735232 (by decide +kernel)

private theorem checkpoint_2124679_739328 : block 43297879464872396318067159919399 1 initial 739328 = ⟨8981967487683105173882078328178, 20949386209367974293583011361577, 26759556117786545476654780671569⟩ :=
  extendBlock 2048 checkpoint_2124679_737280 (by decide +kernel)

private theorem checkpoint_2124679_741376 : block 43297879464872396318067159919399 1 initial 741376 = ⟨20146777154446123519597626843828, 3498412757223217622600712148280, 12895305160275762466899874965677⟩ :=
  extendBlock 2048 checkpoint_2124679_739328 (by decide +kernel)

private theorem checkpoint_2124679_743424 : block 43297879464872396318067159919399 1 initial 743424 = ⟨21520053072583866196865814751066, 40611953727337809586108187514700, 39500965369653491865899797691254⟩ :=
  extendBlock 2048 checkpoint_2124679_741376 (by decide +kernel)

private theorem checkpoint_2124679_745472 : block 43297879464872396318067159919399 1 initial 745472 = ⟨20777896257714807422534857211009, 14870223837864524983315679317825, 17942097272218526475124709536304⟩ :=
  extendBlock 2048 checkpoint_2124679_743424 (by decide +kernel)

private theorem checkpoint_2124679_747520 : block 43297879464872396318067159919399 1 initial 747520 = ⟨996916344315372953745743183257, 31361797752171254420713197303365, 24937306925156331027326126490219⟩ :=
  extendBlock 2048 checkpoint_2124679_745472 (by decide +kernel)

private theorem checkpoint_2124679_749568 : block 43297879464872396318067159919399 1 initial 749568 = ⟨4856672269164807007355727920339, 4595029649770485190733013851482, 15699361657238817230079645409016⟩ :=
  extendBlock 2048 checkpoint_2124679_747520 (by decide +kernel)

private theorem checkpoint_2124679_751616 : block 43297879464872396318067159919399 1 initial 751616 = ⟨17525653222259302691491842326608, 13463935753718109933736779088479, 1447975952481951631476273799285⟩ :=
  extendBlock 2048 checkpoint_2124679_749568 (by decide +kernel)

private theorem checkpoint_2124679_753664 : block 43297879464872396318067159919399 1 initial 753664 = ⟨12894702773689636533074240004188, 17993696421103527058932103021003, 4329181438462149586203860432696⟩ :=
  extendBlock 2048 checkpoint_2124679_751616 (by decide +kernel)

private theorem checkpoint_2124679_755712 : block 43297879464872396318067159919399 1 initial 755712 = ⟨22773077368153568274541766156295, 21915435621415017649435596417414, 31455152644498173232831251846723⟩ :=
  extendBlock 2048 checkpoint_2124679_753664 (by decide +kernel)

private theorem checkpoint_2124679_757760 : block 43297879464872396318067159919399 1 initial 757760 = ⟨24608324314547763008354973361328, 27346655973937932283373473345157, 28074800778214622402845745707634⟩ :=
  extendBlock 2048 checkpoint_2124679_755712 (by decide +kernel)

private theorem checkpoint_2124679_759808 : block 43297879464872396318067159919399 1 initial 759808 = ⟨37970237916849992667727937145759, 29634182368372729573037229275399, 28708381600031756228439339372248⟩ :=
  extendBlock 2048 checkpoint_2124679_757760 (by decide +kernel)

private theorem checkpoint_2124679_761856 : block 43297879464872396318067159919399 1 initial 761856 = ⟨23144304944740541944152642822942, 28647556977643321074100908383601, 14522889885299599904761247503473⟩ :=
  extendBlock 2048 checkpoint_2124679_759808 (by decide +kernel)

private theorem checkpoint_2124679_763904 : block 43297879464872396318067159919399 1 initial 763904 = ⟨39357464244127934053652791931969, 23812378639809260061536785212862, 32692003123079175833952263981796⟩ :=
  extendBlock 2048 checkpoint_2124679_761856 (by decide +kernel)

private theorem checkpoint_2124679_765952 : block 43297879464872396318067159919399 1 initial 765952 = ⟨3251356565074230206614492316171, 20164844038028617258611650795704, 30527367336802961073462749493043⟩ :=
  extendBlock 2048 checkpoint_2124679_763904 (by decide +kernel)

private theorem checkpoint_2124679_768000 : block 43297879464872396318067159919399 1 initial 768000 = ⟨7813583859052004233281765657097, 10969435268119532749643752377991, 5869466224708680505357728897444⟩ :=
  extendBlock 2048 checkpoint_2124679_765952 (by decide +kernel)

private theorem checkpoint_2124679_770048 : block 43297879464872396318067159919399 1 initial 770048 = ⟨26752019362843784238020717192584, 36819764219907451170231607040889, 29395119572824891940426700905913⟩ :=
  extendBlock 2048 checkpoint_2124679_768000 (by decide +kernel)

private theorem checkpoint_2124679_772096 : block 43297879464872396318067159919399 1 initial 772096 = ⟨39724909028627386685607005468264, 15133825603301413864014945744990, 38019721965660445908825675008862⟩ :=
  extendBlock 2048 checkpoint_2124679_770048 (by decide +kernel)

private theorem checkpoint_2124679_774144 : block 43297879464872396318067159919399 1 initial 774144 = ⟨23413760771397374078634096679277, 29963756835270189033463558861147, 21328452985523991051080636698476⟩ :=
  extendBlock 2048 checkpoint_2124679_772096 (by decide +kernel)

private theorem checkpoint_2124679_776192 : block 43297879464872396318067159919399 1 initial 776192 = ⟨10989198267708311354172549703472, 28205492226274436125726573100105, 33833029019864074345072652835622⟩ :=
  extendBlock 2048 checkpoint_2124679_774144 (by decide +kernel)

private theorem checkpoint_2124679_778240 : block 43297879464872396318067159919399 1 initial 778240 = ⟨11866479504308115838412906027745, 7032988436529384345376026954443, 1168018957463747352325532432001⟩ :=
  extendBlock 2048 checkpoint_2124679_776192 (by decide +kernel)

private theorem checkpoint_2124679_780288 : block 43297879464872396318067159919399 1 initial 780288 = ⟨3243160750487241489614437581564, 17788784072061115970262663626826, 20157414419359372540793155869990⟩ :=
  extendBlock 2048 checkpoint_2124679_778240 (by decide +kernel)

private theorem checkpoint_2124679_782336 : block 43297879464872396318067159919399 1 initial 782336 = ⟨32581822824023541591451364918844, 7541228167471128937062432163674, 10552913094430793020821212673824⟩ :=
  extendBlock 2048 checkpoint_2124679_780288 (by decide +kernel)

private theorem checkpoint_2124679_784384 : block 43297879464872396318067159919399 1 initial 784384 = ⟨24432413612818779467301915216518, 10569237712671180298200870003704, 15553567503837699864633664883937⟩ :=
  extendBlock 2048 checkpoint_2124679_782336 (by decide +kernel)

private theorem checkpoint_2124679_786432 : block 43297879464872396318067159919399 1 initial 786432 = ⟨24763983806507953805288688486438, 9145573550915410538005411021697, 42954347732268283470953796716182⟩ :=
  extendBlock 2048 checkpoint_2124679_784384 (by decide +kernel)

private theorem checkpoint_2124679_788480 : block 43297879464872396318067159919399 1 initial 788480 = ⟨21099695442401554618275312887663, 37226847104476106582698901937913, 29845521227672617319243248790930⟩ :=
  extendBlock 2048 checkpoint_2124679_786432 (by decide +kernel)

private theorem checkpoint_2124679_790528 : block 43297879464872396318067159919399 1 initial 790528 = ⟨2562715438533949195906836967989, 40691696943940047826301745451513, 8892472265594366468612144624750⟩ :=
  extendBlock 2048 checkpoint_2124679_788480 (by decide +kernel)

private theorem checkpoint_2124679_792576 : block 43297879464872396318067159919399 1 initial 792576 = ⟨30540225421429339690535720438726, 34535467799877634690785001968675, 26505863132692318576232892661632⟩ :=
  extendBlock 2048 checkpoint_2124679_790528 (by decide +kernel)

private theorem checkpoint_2124679_794624 : block 43297879464872396318067159919399 1 initial 794624 = ⟨12101535976541411356898616302297, 39596143842988761584726609152750, 25036592707168974805601621568003⟩ :=
  extendBlock 2048 checkpoint_2124679_792576 (by decide +kernel)

private theorem checkpoint_2124679_796672 : block 43297879464872396318067159919399 1 initial 796672 = ⟨39687305403185841880570517534384, 27087444833793344252681637114904, 25812070282437273968197467541430⟩ :=
  extendBlock 2048 checkpoint_2124679_794624 (by decide +kernel)

private theorem checkpoint_2124679_798720 : block 43297879464872396318067159919399 1 initial 798720 = ⟨21071106468439414285335550119819, 29812565620803612569239381575254, 1525782749196642943643235064886⟩ :=
  extendBlock 2048 checkpoint_2124679_796672 (by decide +kernel)

private theorem checkpoint_2124679_800768 : block 43297879464872396318067159919399 1 initial 800768 = ⟨36746372609623320869371355884650, 6275400722312679165655068966468, 42551493767351596682195464086221⟩ :=
  extendBlock 2048 checkpoint_2124679_798720 (by decide +kernel)

private theorem checkpoint_2124679_802816 : block 43297879464872396318067159919399 1 initial 802816 = ⟨32684876616837391823898335096807, 33530883134468193197337238715124, 11292566596626345133971318425793⟩ :=
  extendBlock 2048 checkpoint_2124679_800768 (by decide +kernel)

private theorem checkpoint_2124679_804864 : block 43297879464872396318067159919399 1 initial 804864 = ⟨35529419367187695905089090765066, 34821242748281836217554760926420, 32671015267393212580983176178160⟩ :=
  extendBlock 2048 checkpoint_2124679_802816 (by decide +kernel)

private theorem checkpoint_2124679_806912 : block 43297879464872396318067159919399 1 initial 806912 = ⟨24849868734664143818900911976727, 34478848757210176539677743193979, 13479432969377663525135682445358⟩ :=
  extendBlock 2048 checkpoint_2124679_804864 (by decide +kernel)

private theorem checkpoint_2124679_808960 : block 43297879464872396318067159919399 1 initial 808960 = ⟨13784389867248265066771012703819, 39221362288918637895583948722623, 25097797734828737225000131554810⟩ :=
  extendBlock 2048 checkpoint_2124679_806912 (by decide +kernel)

private theorem checkpoint_2124679_811008 : block 43297879464872396318067159919399 1 initial 811008 = ⟨13689047584211964048625317003342, 35341467684129336074759071780384, 20722041816956642456124757116763⟩ :=
  extendBlock 2048 checkpoint_2124679_808960 (by decide +kernel)

private theorem checkpoint_2124679_813056 : block 43297879464872396318067159919399 1 initial 813056 = ⟨39750437922742413693453199624412, 40793626591559546716110716830393, 15339568357769437934882337976000⟩ :=
  extendBlock 2048 checkpoint_2124679_811008 (by decide +kernel)

private theorem checkpoint_2124679_815104 : block 43297879464872396318067159919399 1 initial 815104 = ⟨34664726031637697227575162458889, 26596939322237328216895534200798, 9364600727055962844560682402438⟩ :=
  extendBlock 2048 checkpoint_2124679_813056 (by decide +kernel)

private theorem checkpoint_2124679_817152 : block 43297879464872396318067159919399 1 initial 817152 = ⟨4171950383881419732087535271560, 39909266617489453240309233077355, 31730718573311744709094412916422⟩ :=
  extendBlock 2048 checkpoint_2124679_815104 (by decide +kernel)

private theorem checkpoint_2124679_819200 : block 43297879464872396318067159919399 1 initial 819200 = ⟨33184181497690714863144296768329, 30437029231487874386558205313854, 38881492834442915070025274382386⟩ :=
  extendBlock 2048 checkpoint_2124679_817152 (by decide +kernel)

private theorem checkpoint_2124679_821248 : block 43297879464872396318067159919399 1 initial 821248 = ⟨20225324606722883577215213581823, 20582408456849246210905736556442, 13741144912750481326598847457105⟩ :=
  extendBlock 2048 checkpoint_2124679_819200 (by decide +kernel)

private theorem checkpoint_2124679_823296 : block 43297879464872396318067159919399 1 initial 823296 = ⟨37336538065050959042656992213386, 16544815389252341329022992919321, 16015839987883956633708459496978⟩ :=
  extendBlock 2048 checkpoint_2124679_821248 (by decide +kernel)

private theorem checkpoint_2124679_825344 : block 43297879464872396318067159919399 1 initial 825344 = ⟨3609990703511559756986109726908, 13475219529436597841124248486899, 13725271561474535336370519371751⟩ :=
  extendBlock 2048 checkpoint_2124679_823296 (by decide +kernel)

private theorem checkpoint_2124679_827392 : block 43297879464872396318067159919399 1 initial 827392 = ⟨13127503422478548188336449768224, 37129588307848125907564770210239, 24291803584572074992537239501438⟩ :=
  extendBlock 2048 checkpoint_2124679_825344 (by decide +kernel)

private theorem checkpoint_2124679_829440 : block 43297879464872396318067159919399 1 initial 829440 = ⟨19555049416608801393482145740651, 19457703676548205753226502170878, 31867618135801140283617346533259⟩ :=
  extendBlock 2048 checkpoint_2124679_827392 (by decide +kernel)

private theorem checkpoint_2124679_831488 : block 43297879464872396318067159919399 1 initial 831488 = ⟨15832101839234347782867847892919, 10018118088592120020529094579587, 41358741600007154817353392064637⟩ :=
  extendBlock 2048 checkpoint_2124679_829440 (by decide +kernel)

private theorem checkpoint_2124679_833536 : block 43297879464872396318067159919399 1 initial 833536 = ⟨36801473592534236575433108789194, 37589889516841920794856191680997, 36486713994791810766866079363074⟩ :=
  extendBlock 2048 checkpoint_2124679_831488 (by decide +kernel)

private theorem checkpoint_2124679_835584 : block 43297879464872396318067159919399 1 initial 835584 = ⟨42969582016963418721350569546262, 1304306632032215456496056379916, 28981353615521423029492521720643⟩ :=
  extendBlock 2048 checkpoint_2124679_833536 (by decide +kernel)

private theorem checkpoint_2124679_837632 : block 43297879464872396318067159919399 1 initial 837632 = ⟨21024493575013776891220696826645, 3837401024408182172494626181710, 10013369982206138950540553360535⟩ :=
  extendBlock 2048 checkpoint_2124679_835584 (by decide +kernel)

private theorem checkpoint_2124679_839680 : block 43297879464872396318067159919399 1 initial 839680 = ⟨12656061019842730756506551672400, 32163287351450795054933121881780, 36280359680806029591067008656275⟩ :=
  extendBlock 2048 checkpoint_2124679_837632 (by decide +kernel)

private theorem checkpoint_2124679_841728 : block 43297879464872396318067159919399 1 initial 841728 = ⟨27244446179846952520729666472947, 39899993288223098260382478849452, 13366051322157236878884574686692⟩ :=
  extendBlock 2048 checkpoint_2124679_839680 (by decide +kernel)

private theorem checkpoint_2124679_843776 : block 43297879464872396318067159919399 1 initial 843776 = ⟨27189283213297414320359230116486, 21302313919084536753969631662945, 39870850874748036519178979037922⟩ :=
  extendBlock 2048 checkpoint_2124679_841728 (by decide +kernel)

private theorem checkpoint_2124679_845824 : block 43297879464872396318067159919399 1 initial 845824 = ⟨39519399166721130398802182832643, 36646009701409436596188787641834, 27487828095809651466216234420986⟩ :=
  extendBlock 2048 checkpoint_2124679_843776 (by decide +kernel)

private theorem checkpoint_2124679_847872 : block 43297879464872396318067159919399 1 initial 847872 = ⟨32030670231696110752315697434453, 38542818194672679442467929502782, 32645102593565620578724710541213⟩ :=
  extendBlock 2048 checkpoint_2124679_845824 (by decide +kernel)

private theorem checkpoint_2124679_849920 : block 43297879464872396318067159919399 1 initial 849920 = ⟨25616346720711350445133325101169, 24966716889300755028657278589833, 17905737497553543513588979277147⟩ :=
  extendBlock 2048 checkpoint_2124679_847872 (by decide +kernel)

private theorem checkpoint_2124679_851968 : block 43297879464872396318067159919399 1 initial 851968 = ⟨9903608670837675448670653368710, 38236118150588725389137315582963, 1280038474478691620899898895623⟩ :=
  extendBlock 2048 checkpoint_2124679_849920 (by decide +kernel)

private theorem checkpoint_2124679_854016 : block 43297879464872396318067159919399 1 initial 854016 = ⟨33606839324928835291381848436534, 19023750905110953281719194259864, 3278845395873915335428035214050⟩ :=
  extendBlock 2048 checkpoint_2124679_851968 (by decide +kernel)

private theorem checkpoint_2124679_856064 : block 43297879464872396318067159919399 1 initial 856064 = ⟨15988408751979718557556188212581, 34232550842187130433227178185993, 40631733517856880916511237348330⟩ :=
  extendBlock 2048 checkpoint_2124679_854016 (by decide +kernel)

private theorem checkpoint_2124679_858112 : block 43297879464872396318067159919399 1 initial 858112 = ⟨11335838949602105858805309675575, 15204454511634726510197119986774, 34977573267215877570747407080109⟩ :=
  extendBlock 2048 checkpoint_2124679_856064 (by decide +kernel)

private theorem checkpoint_2124679_860160 : block 43297879464872396318067159919399 1 initial 860160 = ⟨13065659293131532144708393769900, 43288849855597937609092064252615, 10999330624490064384510736499136⟩ :=
  extendBlock 2048 checkpoint_2124679_858112 (by decide +kernel)

private theorem checkpoint_2124679_862208 : block 43297879464872396318067159919399 1 initial 862208 = ⟨38002554139041363965113555016691, 18357391011246293198068922047705, 4188723299242050004937276222782⟩ :=
  extendBlock 2048 checkpoint_2124679_860160 (by decide +kernel)

private theorem checkpoint_2124679_864256 : block 43297879464872396318067159919399 1 initial 864256 = ⟨21530469401871993728798268084456, 40292895351195321436012743816570, 8704764893013789326170463629491⟩ :=
  extendBlock 2048 checkpoint_2124679_862208 (by decide +kernel)

private theorem checkpoint_2124679_866304 : block 43297879464872396318067159919399 1 initial 866304 = ⟨36633125173964820183874015336591, 20395805026455247943856659272025, 14625758739888317526061934220558⟩ :=
  extendBlock 2048 checkpoint_2124679_864256 (by decide +kernel)

private theorem checkpoint_2124679_868352 : block 43297879464872396318067159919399 1 initial 868352 = ⟨39772141314748380708572211402078, 32891958477345631414185427217541, 38890288460268923991045017655988⟩ :=
  extendBlock 2048 checkpoint_2124679_866304 (by decide +kernel)

private theorem checkpoint_2124679_870400 : block 43297879464872396318067159919399 1 initial 870400 = ⟨5801854891865270228902258613535, 24523431447121276495900586982456, 22661755526159778295034335731532⟩ :=
  extendBlock 2048 checkpoint_2124679_868352 (by decide +kernel)

private theorem checkpoint_2124679_872448 : block 43297879464872396318067159919399 1 initial 872448 = ⟨20029119219317408851928426752552, 37954564452122354679870925131883, 19163198995509146475098248914653⟩ :=
  extendBlock 2048 checkpoint_2124679_870400 (by decide +kernel)

private theorem checkpoint_2124679_874496 : block 43297879464872396318067159919399 1 initial 874496 = ⟨19706197360009621946823035211331, 13047053931479379557807370878422, 12098109912371300262720638407330⟩ :=
  extendBlock 2048 checkpoint_2124679_872448 (by decide +kernel)

private theorem checkpoint_2124679_876544 : block 43297879464872396318067159919399 1 initial 876544 = ⟨2278963526406826680810203033282, 33381576216547835093580033181412, 29820058602868195056018977635458⟩ :=
  extendBlock 2048 checkpoint_2124679_874496 (by decide +kernel)

private theorem checkpoint_2124679_878592 : block 43297879464872396318067159919399 1 initial 878592 = ⟨24340558353570732924021620286081, 13563991968735852535758126069136, 71924572262167727105587666403⟩ :=
  extendBlock 2048 checkpoint_2124679_876544 (by decide +kernel)

private theorem checkpoint_2124679_880640 : block 43297879464872396318067159919399 1 initial 880640 = ⟨5962978700679522923742333744932, 42374842896372783834328573629054, 33697997952757934850534500707296⟩ :=
  extendBlock 2048 checkpoint_2124679_878592 (by decide +kernel)

private theorem checkpoint_2124679_882688 : block 43297879464872396318067159919399 1 initial 882688 = ⟨37403235190694649294578831054620, 123516444685843570743018081632, 38681398721384348972782878237757⟩ :=
  extendBlock 2048 checkpoint_2124679_880640 (by decide +kernel)

private theorem checkpoint_2124679_884736 : block 43297879464872396318067159919399 1 initial 884736 = ⟨42295288120205973894366231283086, 39829815589788187352527803030505, 35182338821539002297143782491680⟩ :=
  extendBlock 2048 checkpoint_2124679_882688 (by decide +kernel)

private theorem checkpoint_2124679_886784 : block 43297879464872396318067159919399 1 initial 886784 = ⟨20254795942338820289174780862793, 39778842327350011093748320361545, 32270811500185519249816024728587⟩ :=
  extendBlock 2048 checkpoint_2124679_884736 (by decide +kernel)

private theorem checkpoint_2124679_888832 : block 43297879464872396318067159919399 1 initial 888832 = ⟨43190470096973607871652009914381, 24739594285444571395151926887659, 26123885797193652883663937124824⟩ :=
  extendBlock 2048 checkpoint_2124679_886784 (by decide +kernel)

private theorem checkpoint_2124679_890880 : block 43297879464872396318067159919399 1 initial 890880 = ⟨41822351211716524194626951527599, 39661727235198100841369362197572, 39928373167250582762533982242977⟩ :=
  extendBlock 2048 checkpoint_2124679_888832 (by decide +kernel)

private theorem checkpoint_2124679_892928 : block 43297879464872396318067159919399 1 initial 892928 = ⟨5531664334289928123600625316500, 41643606707266399831729242910320, 7360237348543586434913827759878⟩ :=
  extendBlock 2048 checkpoint_2124679_890880 (by decide +kernel)

private theorem checkpoint_2124679_894976 : block 43297879464872396318067159919399 1 initial 894976 = ⟨37750529325634440524604186878230, 27888014639854871853267006496314, 5106396641815215136493227254815⟩ :=
  extendBlock 2048 checkpoint_2124679_892928 (by decide +kernel)

private theorem checkpoint_2124679_897024 : block 43297879464872396318067159919399 1 initial 897024 = ⟨6242697421627384800186951458304, 32954046936237666996657374521792, 34816091363924176759126110063151⟩ :=
  extendBlock 2048 checkpoint_2124679_894976 (by decide +kernel)

private theorem checkpoint_2124679_899072 : block 43297879464872396318067159919399 1 initial 899072 = ⟨32643937247050726632565929918318, 42306692147252469832840728404360, 11037420792107544485817914983987⟩ :=
  extendBlock 2048 checkpoint_2124679_897024 (by decide +kernel)

private theorem checkpoint_2124679_901120 : block 43297879464872396318067159919399 1 initial 901120 = ⟨30768663397022927147118492603258, 24455671495929083393311737456952, 40961946751764238884814357528836⟩ :=
  extendBlock 2048 checkpoint_2124679_899072 (by decide +kernel)

private theorem checkpoint_2124679_903168 : block 43297879464872396318067159919399 1 initial 903168 = ⟨16438040582684465158114368457318, 38445799063972773778095793146454, 18382835111343131694118589035891⟩ :=
  extendBlock 2048 checkpoint_2124679_901120 (by decide +kernel)

private theorem checkpoint_2124679_905216 : block 43297879464872396318067159919399 1 initial 905216 = ⟨14595662790800151304495340212409, 41331042707850080801233393993243, 21294076302179889245589012316434⟩ :=
  extendBlock 2048 checkpoint_2124679_903168 (by decide +kernel)

private theorem checkpoint_2124679_907264 : block 43297879464872396318067159919399 1 initial 907264 = ⟨15134733182928567923574283866667, 9029327080250045591125040574080, 6733688336123426698958172810117⟩ :=
  extendBlock 2048 checkpoint_2124679_905216 (by decide +kernel)

private theorem checkpoint_2124679_909312 : block 43297879464872396318067159919399 1 initial 909312 = ⟨42219412738206870192488030664015, 9192695904236293511014829698208, 24433432585081474086351183541151⟩ :=
  extendBlock 2048 checkpoint_2124679_907264 (by decide +kernel)

private theorem checkpoint_2124679_911360 : block 43297879464872396318067159919399 1 initial 911360 = ⟨12684725723635228752527184236407, 8204846516689522768718478612238, 5709484659495657577649111152542⟩ :=
  extendBlock 2048 checkpoint_2124679_909312 (by decide +kernel)

private theorem checkpoint_2124679_913408 : block 43297879464872396318067159919399 1 initial 913408 = ⟨32770451421233599216040995610796, 25087362283283525910550547478388, 819493428095935999682054351595⟩ :=
  extendBlock 2048 checkpoint_2124679_911360 (by decide +kernel)

private theorem checkpoint_2124679_915456 : block 43297879464872396318067159919399 1 initial 915456 = ⟨7457840527131529372196579531577, 10890686035704139223969231455487, 5771603943875457035098835797571⟩ :=
  extendBlock 2048 checkpoint_2124679_913408 (by decide +kernel)

private theorem checkpoint_2124679_917504 : block 43297879464872396318067159919399 1 initial 917504 = ⟨37807605575545923195057676327774, 41293148573078190326992040906187, 40740105757954536409551861738659⟩ :=
  extendBlock 2048 checkpoint_2124679_915456 (by decide +kernel)

private theorem checkpoint_2124679_919552 : block 43297879464872396318067159919399 1 initial 919552 = ⟨18487768683917867865725046735671, 31764727340333932553560464949087, 2524873727526748081127622596141⟩ :=
  extendBlock 2048 checkpoint_2124679_917504 (by decide +kernel)

private theorem checkpoint_2124679_921600 : block 43297879464872396318067159919399 1 initial 921600 = ⟨15366708031564311061241794910713, 13591830778345411722407686596400, 5260592360293718994412647390353⟩ :=
  extendBlock 2048 checkpoint_2124679_919552 (by decide +kernel)

private theorem checkpoint_2124679_923648 : block 43297879464872396318067159919399 1 initial 923648 = ⟨41769669186848186790662353168859, 20620935009303963630000524214910, 21906015351398537698363585923433⟩ :=
  extendBlock 2048 checkpoint_2124679_921600 (by decide +kernel)

private theorem checkpoint_2124679_925696 : block 43297879464872396318067159919399 1 initial 925696 = ⟨27745299821542843080073540798415, 9070271778473855533244559076417, 22694793930293573698447539514559⟩ :=
  extendBlock 2048 checkpoint_2124679_923648 (by decide +kernel)

private theorem checkpoint_2124679_927744 : block 43297879464872396318067159919399 1 initial 927744 = ⟨22543575692885374735719960443312, 6671749129550567907369979959909, 41727078128619849416178786910536⟩ :=
  extendBlock 2048 checkpoint_2124679_925696 (by decide +kernel)

private theorem checkpoint_2124679_929792 : block 43297879464872396318067159919399 1 initial 929792 = ⟨37430163833538766464894949606614, 13753849128965388259676827045678, 14813044767242729370433275894481⟩ :=
  extendBlock 2048 checkpoint_2124679_927744 (by decide +kernel)

private theorem checkpoint_2124679_931840 : block 43297879464872396318067159919399 1 initial 931840 = ⟨612121184691162910711000932426, 1147607082128764673498322362575, 24415875169866905490876128832027⟩ :=
  extendBlock 2048 checkpoint_2124679_929792 (by decide +kernel)

private theorem checkpoint_2124679_933888 : block 43297879464872396318067159919399 1 initial 933888 = ⟨35244277448728231378205404953019, 37847855104252525891328381398003, 29209521992611364049764042429881⟩ :=
  extendBlock 2048 checkpoint_2124679_931840 (by decide +kernel)

private theorem checkpoint_2124679_935936 : block 43297879464872396318067159919399 1 initial 935936 = ⟨35294215388427479917874958055417, 11231247581079656724668888966429, 21515715180176212510690686735110⟩ :=
  extendBlock 2048 checkpoint_2124679_933888 (by decide +kernel)

private theorem checkpoint_2124679_937984 : block 43297879464872396318067159919399 1 initial 937984 = ⟨4057746340979275547147576370137, 21766670551579861287817792350020, 35022497250787654782894573568453⟩ :=
  extendBlock 2048 checkpoint_2124679_935936 (by decide +kernel)

private theorem checkpoint_2124679_940032 : block 43297879464872396318067159919399 1 initial 940032 = ⟨20885887860057807136422082694371, 23188150895739902019956518533261, 12903636180094705869641345091086⟩ :=
  extendBlock 2048 checkpoint_2124679_937984 (by decide +kernel)

private theorem checkpoint_2124679_942080 : block 43297879464872396318067159919399 1 initial 942080 = ⟨34092476259955479797390228538223, 26211766487302466661763784886424, 33990939248551158952110410038760⟩ :=
  extendBlock 2048 checkpoint_2124679_940032 (by decide +kernel)

private theorem checkpoint_2124679_944128 : block 43297879464872396318067159919399 1 initial 944128 = ⟨4562615064200418606406470633939, 22233734606697433129148706771724, 17241453936250681854518783528208⟩ :=
  extendBlock 2048 checkpoint_2124679_942080 (by decide +kernel)

private theorem checkpoint_2124679_946176 : block 43297879464872396318067159919399 1 initial 946176 = ⟨34494782918892455997387794162245, 18453563914927033614443875528913, 16663048940361036161027664256075⟩ :=
  extendBlock 2048 checkpoint_2124679_944128 (by decide +kernel)

private theorem checkpoint_2124679_948224 : block 43297879464872396318067159919399 1 initial 948224 = ⟨5741683107817119966957367922122, 27625814346904457420397944202885, 3274984238655359977061243630231⟩ :=
  extendBlock 2048 checkpoint_2124679_946176 (by decide +kernel)

private theorem checkpoint_2124679_950272 : block 43297879464872396318067159919399 1 initial 950272 = ⟨27617108314329525889816567950998, 13911576312200823401382719276548, 822343856913401747144719784213⟩ :=
  extendBlock 2048 checkpoint_2124679_948224 (by decide +kernel)

private theorem checkpoint_2124679_952320 : block 43297879464872396318067159919399 1 initial 952320 = ⟨38267932702082025613777669674908, 5911077148486042354785406789507, 3980617695429044671549851268196⟩ :=
  extendBlock 2048 checkpoint_2124679_950272 (by decide +kernel)

private theorem checkpoint_2124679_954368 : block 43297879464872396318067159919399 1 initial 954368 = ⟨5537965640900684847480811587821, 21503085188506352000305320510099, 11872448693774982029128257414786⟩ :=
  extendBlock 2048 checkpoint_2124679_952320 (by decide +kernel)

private theorem checkpoint_2124679_956416 : block 43297879464872396318067159919399 1 initial 956416 = ⟨31464836184549459094623785541612, 27367519417872144363996228342877, 1653214173165995737353529611120⟩ :=
  extendBlock 2048 checkpoint_2124679_954368 (by decide +kernel)

private theorem checkpoint_2124679_958464 : block 43297879464872396318067159919399 1 initial 958464 = ⟨30584505348064260715703509112475, 9302652425113505851435441953763, 20993133078579492302252163378531⟩ :=
  extendBlock 2048 checkpoint_2124679_956416 (by decide +kernel)

private theorem checkpoint_2124679_960512 : block 43297879464872396318067159919399 1 initial 960512 = ⟨11192761209290832297340338901799, 3121862227114426444216826768238, 10682523706888947459945667864020⟩ :=
  extendBlock 2048 checkpoint_2124679_958464 (by decide +kernel)

private theorem checkpoint_2124679_962560 : block 43297879464872396318067159919399 1 initial 962560 = ⟨22189341596081172528100827096016, 6964610675636849576661075487298, 20067982973381527270392732215232⟩ :=
  extendBlock 2048 checkpoint_2124679_960512 (by decide +kernel)

private theorem checkpoint_2124679_964608 : block 43297879464872396318067159919399 1 initial 964608 = ⟨39645756974503416628906253632680, 30928000122546309822878976953593, 40365750669785583435616872279825⟩ :=
  extendBlock 2048 checkpoint_2124679_962560 (by decide +kernel)

private theorem checkpoint_2124679_966656 : block 43297879464872396318067159919399 1 initial 966656 = ⟨33854969335308582211972915537563, 26469375230675613155907776620693, 6979123156170762427513526004403⟩ :=
  extendBlock 2048 checkpoint_2124679_964608 (by decide +kernel)

private theorem checkpoint_2124679_968704 : block 43297879464872396318067159919399 1 initial 968704 = ⟨20796057191418733834473020818872, 38570222211707624202434162783649, 9143716142092493510117514886156⟩ :=
  extendBlock 2048 checkpoint_2124679_966656 (by decide +kernel)

private theorem checkpoint_2124679_970752 : block 43297879464872396318067159919399 1 initial 970752 = ⟨39477859947275878890642425504312, 35212830912299870997082913706449, 41611809410874171360039737923083⟩ :=
  extendBlock 2048 checkpoint_2124679_968704 (by decide +kernel)

private theorem checkpoint_2124679_972800 : block 43297879464872396318067159919399 1 initial 972800 = ⟨27269386851317037916158508936416, 28334182970012325009092065779262, 34875829223992933988378915950913⟩ :=
  extendBlock 2048 checkpoint_2124679_970752 (by decide +kernel)

private theorem checkpoint_2124679_974848 : block 43297879464872396318067159919399 1 initial 974848 = ⟨15591274018583328805161919134265, 16370184029070421724136747118303, 22643430147298605254775190014454⟩ :=
  extendBlock 2048 checkpoint_2124679_972800 (by decide +kernel)

private theorem checkpoint_2124679_976896 : block 43297879464872396318067159919399 1 initial 976896 = ⟨24798352397905401430895256552462, 42218074360685668473959019851948, 4073442155226231432193893664632⟩ :=
  extendBlock 2048 checkpoint_2124679_974848 (by decide +kernel)

private theorem checkpoint_2124679_978944 : block 43297879464872396318067159919399 1 initial 978944 = ⟨15113045035903571656498152624675, 2636059633074151549255682130363, 13878084304122852797639319922326⟩ :=
  extendBlock 2048 checkpoint_2124679_976896 (by decide +kernel)

private theorem checkpoint_2124679_980992 : block 43297879464872396318067159919399 1 initial 980992 = ⟨1034280768927912529972162922908, 6596111356535131390296881682058, 33217164579628787963705001545257⟩ :=
  extendBlock 2048 checkpoint_2124679_978944 (by decide +kernel)

private theorem checkpoint_2124679_983040 : block 43297879464872396318067159919399 1 initial 983040 = ⟨6660403572185810158812204314516, 40406143108394557335484372886683, 13763989337187439379483022278464⟩ :=
  extendBlock 2048 checkpoint_2124679_980992 (by decide +kernel)

private theorem checkpoint_2124679_985088 : block 43297879464872396318067159919399 1 initial 985088 = ⟨21484995638208814937283200389460, 4740741703617646561082558002011, 22441714604756457773399689985681⟩ :=
  extendBlock 2048 checkpoint_2124679_983040 (by decide +kernel)

private theorem checkpoint_2124679_987136 : block 43297879464872396318067159919399 1 initial 987136 = ⟨24601334317042706184855280844231, 41155483619507252967267373521803, 20360684073083580449687396151695⟩ :=
  extendBlock 2048 checkpoint_2124679_985088 (by decide +kernel)

private theorem checkpoint_2124679_989184 : block 43297879464872396318067159919399 1 initial 989184 = ⟨40127645311206867563354528405665, 8105745596325083892898830828083, 34742813356139619032914356008198⟩ :=
  extendBlock 2048 checkpoint_2124679_987136 (by decide +kernel)

private theorem checkpoint_2124679_991232 : block 43297879464872396318067159919399 1 initial 991232 = ⟨41570683510253179559475761089607, 30244689464490535302878292313745, 42491216000939222403255354126753⟩ :=
  extendBlock 2048 checkpoint_2124679_989184 (by decide +kernel)

private theorem checkpoint_2124679_993280 : block 43297879464872396318067159919399 1 initial 993280 = ⟨10656665933732796215673624193518, 4349335419929667555091498809685, 28169085253049982357828702856877⟩ :=
  extendBlock 2048 checkpoint_2124679_991232 (by decide +kernel)

private theorem checkpoint_2124679_995328 : block 43297879464872396318067159919399 1 initial 995328 = ⟨21967771094054977433485553299312, 15557211776137204594771778048965, 37756912544569027604339633853350⟩ :=
  extendBlock 2048 checkpoint_2124679_993280 (by decide +kernel)

private theorem checkpoint_2124679_997376 : block 43297879464872396318067159919399 1 initial 997376 = ⟨29064975942143786739995412722569, 20965561049764841410360309277100, 35231584982531093208198020219046⟩ :=
  extendBlock 2048 checkpoint_2124679_995328 (by decide +kernel)

private theorem checkpoint_2124679_999424 : block 43297879464872396318067159919399 1 initial 999424 = ⟨23063324546531316943346756876047, 17098591980798624870587739250850, 1248622242180026884096724108504⟩ :=
  extendBlock 2048 checkpoint_2124679_997376 (by decide +kernel)

private theorem checkpoint_2124679_1001472 : block 43297879464872396318067159919399 1 initial 1001472 = ⟨25853845862780180992167428810819, 20610324738998962387777857387713, 6128441912124151999566028492666⟩ :=
  extendBlock 2048 checkpoint_2124679_999424 (by decide +kernel)

private theorem checkpoint_2124679_1003520 : block 43297879464872396318067159919399 1 initial 1003520 = ⟨896922914883425189358150724411, 34573365044819948029657410485361, 38666251302840706981377191678782⟩ :=
  extendBlock 2048 checkpoint_2124679_1001472 (by decide +kernel)

private theorem checkpoint_2124679_1005568 : block 43297879464872396318067159919399 1 initial 1005568 = ⟨9536866093388486460346876147482, 34036226559834508789724565073955, 9472753610037710949851586623972⟩ :=
  extendBlock 2048 checkpoint_2124679_1003520 (by decide +kernel)

private theorem checkpoint_2124679_1007616 : block 43297879464872396318067159919399 1 initial 1007616 = ⟨11470687322218357782182816124189, 28405375761927934687543626772365, 24263028315734548412249648636438⟩ :=
  extendBlock 2048 checkpoint_2124679_1005568 (by decide +kernel)

private theorem checkpoint_2124679_1009664 : block 43297879464872396318067159919399 1 initial 1009664 = ⟨22929435382819833087106704860788, 2397406826311507170642169306949, 9697011550295600892668761037764⟩ :=
  extendBlock 2048 checkpoint_2124679_1007616 (by decide +kernel)

private theorem checkpoint_2124679_1011712 : block 43297879464872396318067159919399 1 initial 1011712 = ⟨20575792050914627286937780587809, 7843194061187803075890779233349, 6057732066295717810967901857156⟩ :=
  extendBlock 2048 checkpoint_2124679_1009664 (by decide +kernel)

private theorem checkpoint_2124679_1013760 : block 43297879464872396318067159919399 1 initial 1013760 = ⟨25699457864782156462762909292019, 2016631427392677589466688742823, 33329225053135364322273961312525⟩ :=
  extendBlock 2048 checkpoint_2124679_1011712 (by decide +kernel)

private theorem checkpoint_2124679_1015808 : block 43297879464872396318067159919399 1 initial 1015808 = ⟨30815049879755985390391043773363, 623924006015716990776521528346, 20286030557999117534163502124719⟩ :=
  extendBlock 2048 checkpoint_2124679_1013760 (by decide +kernel)

private theorem checkpoint_2124679_1017856 : block 43297879464872396318067159919399 1 initial 1017856 = ⟨17114550613007312608011451522721, 33382556943775771563593034187484, 10019788467215992973497091885013⟩ :=
  extendBlock 2048 checkpoint_2124679_1015808 (by decide +kernel)

private theorem checkpoint_2124679_1019904 : block 43297879464872396318067159919399 1 initial 1019904 = ⟨18934631685427545658272339880042, 3667185152018967289515586995702, 39141147761752030987797221084771⟩ :=
  extendBlock 2048 checkpoint_2124679_1017856 (by decide +kernel)

private theorem checkpoint_2124679_1021952 : block 43297879464872396318067159919399 1 initial 1021952 = ⟨8280342723374690107509398622244, 2001547398319230064621351359001, 3412469195995234628765176848411⟩ :=
  extendBlock 2048 checkpoint_2124679_1019904 (by decide +kernel)

private theorem checkpoint_2124679_1024000 : block 43297879464872396318067159919399 1 initial 1024000 = ⟨22957567507418889421067181053706, 12898233108130861129104973861468, 214692670937078715556780650977⟩ :=
  extendBlock 2048 checkpoint_2124679_1021952 (by decide +kernel)

private theorem checkpoint_2124679_1026048 : block 43297879464872396318067159919399 1 initial 1026048 = ⟨1264781488848258569973992782042, 10165692841783647254200238174585, 9382520475618125385760170219486⟩ :=
  extendBlock 2048 checkpoint_2124679_1024000 (by decide +kernel)

private theorem checkpoint_2124679_1028096 : block 43297879464872396318067159919399 1 initial 1028096 = ⟨41295922559809688702116721159260, 25747434263333145390880903698640, 37386758154475159063929400894952⟩ :=
  extendBlock 2048 checkpoint_2124679_1026048 (by decide +kernel)

private theorem checkpoint_2124679_1030144 : block 43297879464872396318067159919399 1 initial 1030144 = ⟨12130530727871601649493421117962, 37887732874031996663884839666370, 6924610030029133350816713867797⟩ :=
  extendBlock 2048 checkpoint_2124679_1028096 (by decide +kernel)

private theorem checkpoint_2124679_1032192 : block 43297879464872396318067159919399 1 initial 1032192 = ⟨40558235195479736879257446763114, 36078462871862223520245189855959, 6766922820423336438992140112204⟩ :=
  extendBlock 2048 checkpoint_2124679_1030144 (by decide +kernel)

private theorem checkpoint_2124679_1034240 : block 43297879464872396318067159919399 1 initial 1034240 = ⟨12650689127828023577998370742136, 42642781595133616507369956586989, 30290116418202156035464376243389⟩ :=
  extendBlock 2048 checkpoint_2124679_1032192 (by decide +kernel)

private theorem checkpoint_2124679_1036288 : block 43297879464872396318067159919399 1 initial 1036288 = ⟨32540143026888164667716252830625, 3511126598724325205858856683142, 14462074780183736631503879367031⟩ :=
  extendBlock 2048 checkpoint_2124679_1034240 (by decide +kernel)

private theorem checkpoint_2124679_1038336 : block 43297879464872396318067159919399 1 initial 1038336 = ⟨20680219603585466607410245374693, 7396051551983667909394506879627, 23370750928005176322372257640445⟩ :=
  extendBlock 2048 checkpoint_2124679_1036288 (by decide +kernel)

private theorem checkpoint_2124679_1040384 : block 43297879464872396318067159919399 1 initial 1040384 = ⟨31542207809702646767311889922044, 32973894953732953914480285563575, 18327652724438827832795862288751⟩ :=
  extendBlock 2048 checkpoint_2124679_1038336 (by decide +kernel)

private theorem checkpoint_2124679_1042432 : block 43297879464872396318067159919399 1 initial 1042432 = ⟨10659314410783950142578329891794, 42300811442802716908683621288004, 9111249851307154029870169193128⟩ :=
  extendBlock 2048 checkpoint_2124679_1040384 (by decide +kernel)

private theorem checkpoint_2124679_1044480 : block 43297879464872396318067159919399 1 initial 1044480 = ⟨39420822303990123869805812948929, 1162434378919841920748166028992, 7427597504342380676409138627253⟩ :=
  extendBlock 2048 checkpoint_2124679_1042432 (by decide +kernel)

private theorem checkpoint_2124679_1046528 : block 43297879464872396318067159919399 1 initial 1046528 = ⟨21624613512160406711284102446414, 9049869084964921760982135825702, 25336273046583930681535309021817⟩ :=
  extendBlock 2048 checkpoint_2124679_1044480 (by decide +kernel)

private theorem checkpoint_2124679_1048576 : block 43297879464872396318067159919399 1 initial 1048576 = ⟨32051540834263376700245234463503, 32522272290124562994045019802844, 15143652265777967582852580299537⟩ :=
  extendBlock 2048 checkpoint_2124679_1046528 (by decide +kernel)

private theorem checkpoint_2124679_1050624 : block 43297879464872396318067159919399 1 initial 1050624 = ⟨13807305035399894085835599674531, 24704866206073378885956503586413, 13157516295571728947145567856684⟩ :=
  extendBlock 2048 checkpoint_2124679_1048576 (by decide +kernel)

private theorem checkpoint_2124679_1052672 : block 43297879464872396318067159919399 1 initial 1052672 = ⟨42129647116625585274156183244399, 1614721220185264352329168761721, 20282872138461707226385522133440⟩ :=
  extendBlock 2048 checkpoint_2124679_1050624 (by decide +kernel)

private theorem checkpoint_2124679_1054720 : block 43297879464872396318067159919399 1 initial 1054720 = ⟨40876135175241211935083445565710, 37965429076775634554757348326110, 29313303464562857096794310373301⟩ :=
  extendBlock 2048 checkpoint_2124679_1052672 (by decide +kernel)

private theorem checkpoint_2124679_1056768 : block 43297879464872396318067159919399 1 initial 1056768 = ⟨721182957708601953651854970729, 36655594031442049326343072708633, 34638142221590022423996979586126⟩ :=
  extendBlock 2048 checkpoint_2124679_1054720 (by decide +kernel)

private theorem checkpoint_2124679_1058816 : block 43297879464872396318067159919399 1 initial 1058816 = ⟨28397911114202162599439425354839, 20468264125609530688501079531693, 10336329480072361876981680131621⟩ :=
  extendBlock 2048 checkpoint_2124679_1056768 (by decide +kernel)

private theorem checkpoint_2124679_1060864 : block 43297879464872396318067159919399 1 initial 1060864 = ⟨38994931327922508643337899439525, 38150993081155282604451581440272, 2527159457968142055369687768918⟩ :=
  extendBlock 2048 checkpoint_2124679_1058816 (by decide +kernel)

private theorem checkpoint_2124679_1062912 : block 43297879464872396318067159919399 1 initial 1062912 = ⟨41176899818554869073343059582268, 41957780589228930243517516006373, 392719332045634700869351772068⟩ :=
  extendBlock 2048 checkpoint_2124679_1060864 (by decide +kernel)

private theorem checkpoint_2124679_1064960 : block 43297879464872396318067159919399 1 initial 1064960 = ⟨28699343676588992442915568665109, 4607780572639686962837340266950, 34810104529641905221114220233995⟩ :=
  extendBlock 2048 checkpoint_2124679_1062912 (by decide +kernel)

private theorem checkpoint_2124679_1067008 : block 43297879464872396318067159919399 1 initial 1067008 = ⟨15110206918522130783505300934842, 6166455383696132796569048567190, 23466360702314538997203506232325⟩ :=
  extendBlock 2048 checkpoint_2124679_1064960 (by decide +kernel)

private theorem checkpoint_2124679_1069056 : block 43297879464872396318067159919399 1 initial 1069056 = ⟨21746798246281554843493307470565, 24527893610251375706304620814598, 6186813894632908390545269642945⟩ :=
  extendBlock 2048 checkpoint_2124679_1067008 (by decide +kernel)

private theorem checkpoint_2124679_1071104 : block 43297879464872396318067159919399 1 initial 1071104 = ⟨21310137044378903100114727484446, 10112992051992932850314654552592, 5532755286176316628845715262662⟩ :=
  extendBlock 2048 checkpoint_2124679_1069056 (by decide +kernel)

private theorem checkpoint_2124679_1073152 : block 43297879464872396318067159919399 1 initial 1073152 = ⟨13762096218079407283216931191388, 28681909815753149687363761579332, 28723116702430538133273650562999⟩ :=
  extendBlock 2048 checkpoint_2124679_1071104 (by decide +kernel)

private theorem checkpoint_2124679_1075200 : block 43297879464872396318067159919399 1 initial 1075200 = ⟨6553665471651106278614901645563, 26099835657143341360495021960405, 21726551419703614348881257617899⟩ :=
  extendBlock 2048 checkpoint_2124679_1073152 (by decide +kernel)

private theorem checkpoint_2124679_1077248 : block 43297879464872396318067159919399 1 initial 1077248 = ⟨8417016376956452914384732812590, 33116967198732305554914690815061, 30333898418238605651413132836700⟩ :=
  extendBlock 2048 checkpoint_2124679_1075200 (by decide +kernel)

private theorem checkpoint_2124679_1079296 : block 43297879464872396318067159919399 1 initial 1079296 = ⟨27318531713067368896562358183536, 15070365361939461537662472654154, 31447029632169642275546796822933⟩ :=
  extendBlock 2048 checkpoint_2124679_1077248 (by decide +kernel)

private theorem checkpoint_2124679_1081344 : block 43297879464872396318067159919399 1 initial 1081344 = ⟨17246072677899851651008507820857, 13023519019804380714853440147771, 3510036533612444917331297013119⟩ :=
  extendBlock 2048 checkpoint_2124679_1079296 (by decide +kernel)

private theorem checkpoint_2124679_1083392 : block 43297879464872396318067159919399 1 initial 1083392 = ⟨2215500457381030840240499414611, 39076442536953465301453690918456, 33182399727716315840198344615812⟩ :=
  extendBlock 2048 checkpoint_2124679_1081344 (by decide +kernel)

private theorem checkpoint_2124679_1085440 : block 43297879464872396318067159919399 1 initial 1085440 = ⟨3559423241813238001106469440935, 39892922897487912304152551842307, 30888958922951792506156421160989⟩ :=
  extendBlock 2048 checkpoint_2124679_1083392 (by decide +kernel)

private theorem checkpoint_2124679_1087488 : block 43297879464872396318067159919399 1 initial 1087488 = ⟨34360830248273115081763146753137, 14353662918302364396285771023718, 11393822305050453349040321231367⟩ :=
  extendBlock 2048 checkpoint_2124679_1085440 (by decide +kernel)

private theorem checkpoint_2124679_1089536 : block 43297879464872396318067159919399 1 initial 1089536 = ⟨39119109863258317840328443205480, 37828991220732323341143848648653, 19339335090017307967657304839833⟩ :=
  extendBlock 2048 checkpoint_2124679_1087488 (by decide +kernel)

private theorem checkpoint_2124679_1091584 : block 43297879464872396318067159919399 1 initial 1091584 = ⟨12422803712818185832280697413619, 20207882663510881433530651806216, 13129818934683659833229535651938⟩ :=
  extendBlock 2048 checkpoint_2124679_1089536 (by decide +kernel)

private theorem checkpoint_2124679_1093632 : block 43297879464872396318067159919399 1 initial 1093632 = ⟨5294795092438961356722985031105, 10915930798338045049243604641051, 32049730561639603339085714238621⟩ :=
  extendBlock 2048 checkpoint_2124679_1091584 (by decide +kernel)

private theorem checkpoint_2124679_1095680 : block 43297879464872396318067159919399 1 initial 1095680 = ⟨16925460095203787768722967973394, 10004726097664210387042392299998, 19086171368667595775743486140212⟩ :=
  extendBlock 2048 checkpoint_2124679_1093632 (by decide +kernel)

private theorem checkpoint_2124679_1097728 : block 43297879464872396318067159919399 1 initial 1097728 = ⟨29342909006768228067337825044557, 26884019909563631866920889680963, 26848432629673872706278528002805⟩ :=
  extendBlock 2048 checkpoint_2124679_1095680 (by decide +kernel)

private theorem checkpoint_2124679_1099776 : block 43297879464872396318067159919399 1 initial 1099776 = ⟨1158855082945291684490827203777, 36421890423497528590237542671974, 18848822426503532317828153071841⟩ :=
  extendBlock 2048 checkpoint_2124679_1097728 (by decide +kernel)

private theorem checkpoint_2124679_1101824 : block 43297879464872396318067159919399 1 initial 1101824 = ⟨20152626788648719283247347662534, 41111604109721326152874786425106, 36107589589952906580785875097653⟩ :=
  extendBlock 2048 checkpoint_2124679_1099776 (by decide +kernel)

private theorem checkpoint_2124679_1103872 : block 43297879464872396318067159919399 1 initial 1103872 = ⟨2233863467669867484856718574232, 27471882499561128152244671890376, 6913666386448873590146587373997⟩ :=
  extendBlock 2048 checkpoint_2124679_1101824 (by decide +kernel)

private theorem checkpoint_2124679_1105920 : block 43297879464872396318067159919399 1 initial 1105920 = ⟨28926920335126113295036822506441, 17588757657229856580180891123671, 39557934787758165560937435806674⟩ :=
  extendBlock 2048 checkpoint_2124679_1103872 (by decide +kernel)

private theorem checkpoint_2124679_1107968 : block 43297879464872396318067159919399 1 initial 1107968 = ⟨14385216871861732941778286457147, 21559257516319334103903270365309, 5727658451628796933375704138156⟩ :=
  extendBlock 2048 checkpoint_2124679_1105920 (by decide +kernel)

private theorem checkpoint_2124679_1110016 : block 43297879464872396318067159919399 1 initial 1110016 = ⟨15874509019419432069073819740545, 33963536191074962459831765717187, 5699872322149545590875702381772⟩ :=
  extendBlock 2048 checkpoint_2124679_1107968 (by decide +kernel)

private theorem checkpoint_2124679_1112064 : block 43297879464872396318067159919399 1 initial 1112064 = ⟨16596415337741145336683558076516, 26914029848808182336286159068871, 27302890229608691365044801766968⟩ :=
  extendBlock 2048 checkpoint_2124679_1110016 (by decide +kernel)

private theorem checkpoint_2124679_1114112 : block 43297879464872396318067159919399 1 initial 1114112 = ⟨42322917185404006266174877022233, 37808418179768708263798651679606, 12997346030132990065585806249254⟩ :=
  extendBlock 2048 checkpoint_2124679_1112064 (by decide +kernel)

private theorem checkpoint_2124679_1116160 : block 43297879464872396318067159919399 1 initial 1116160 = ⟨33449680295715413579833853473103, 25453659909836603527521178242147, 15595330425226211951193624492492⟩ :=
  extendBlock 2048 checkpoint_2124679_1114112 (by decide +kernel)

private theorem checkpoint_2124679_1118208 : block 43297879464872396318067159919399 1 initial 1118208 = ⟨30329519875856916208447052256265, 18483013118795248435769978699362, 34930771825277910490799317478629⟩ :=
  extendBlock 2048 checkpoint_2124679_1116160 (by decide +kernel)

private theorem checkpoint_2124679_1120256 : block 43297879464872396318067159919399 1 initial 1120256 = ⟨32727085920036254048681064510333, 22385649447472469004826787393500, 3975448154898334371617660282741⟩ :=
  extendBlock 2048 checkpoint_2124679_1118208 (by decide +kernel)

private theorem checkpoint_2124679_1122304 : block 43297879464872396318067159919399 1 initial 1122304 = ⟨2132701504199385591499407894327, 4144036402893457055145246165049, 4177356068219318431726720330166⟩ :=
  extendBlock 2048 checkpoint_2124679_1120256 (by decide +kernel)

private theorem checkpoint_2124679_1124352 : block 43297879464872396318067159919399 1 initial 1124352 = ⟨18487307654896432298080545396501, 14881699299774916984946999887868, 3479710955306603118606191697583⟩ :=
  extendBlock 2048 checkpoint_2124679_1122304 (by decide +kernel)

private theorem checkpoint_2124679_1126400 : block 43297879464872396318067159919399 1 initial 1126400 = ⟨19322626297783392469642838958874, 2481347817273355220964397313513, 28814591673351686262979695430920⟩ :=
  extendBlock 2048 checkpoint_2124679_1124352 (by decide +kernel)

private theorem checkpoint_2124679_1128448 : block 43297879464872396318067159919399 1 initial 1128448 = ⟨14786914654131288044695140335603, 10050934508966045658661759489222, 4978321709546591441501495694106⟩ :=
  extendBlock 2048 checkpoint_2124679_1126400 (by decide +kernel)

private theorem checkpoint_2124679_1130496 : block 43297879464872396318067159919399 1 initial 1130496 = ⟨33254911093812203058141108528598, 26226481293557131390930465889949, 18013709217222163524841243272293⟩ :=
  extendBlock 2048 checkpoint_2124679_1128448 (by decide +kernel)

private theorem checkpoint_2124679_1132544 : block 43297879464872396318067159919399 1 initial 1132544 = ⟨29343613899587454959797355316327, 2132766697652416779168968980364, 10350117570285899544566273508511⟩ :=
  extendBlock 2048 checkpoint_2124679_1130496 (by decide +kernel)

private theorem checkpoint_2124679_1134592 : block 43297879464872396318067159919399 1 initial 1134592 = ⟨30462157248666141933333044407521, 11961004853854103047384833827990, 35493286549127912153384066868999⟩ :=
  extendBlock 2048 checkpoint_2124679_1132544 (by decide +kernel)

private theorem checkpoint_2124679_1136640 : block 43297879464872396318067159919399 1 initial 1136640 = ⟨18457555095384282182470235076937, 21115088942896934196497454067575, 23589189148502668296104624723774⟩ :=
  extendBlock 2048 checkpoint_2124679_1134592 (by decide +kernel)

private theorem checkpoint_2124679_1138688 : block 43297879464872396318067159919399 1 initial 1138688 = ⟨29975956100837964459178685163162, 9520732614099159291741771586082, 2917186663385285720869979524090⟩ :=
  extendBlock 2048 checkpoint_2124679_1136640 (by decide +kernel)

private theorem checkpoint_2124679_1140736 : block 43297879464872396318067159919399 1 initial 1140736 = ⟨2972158257015216378265177937227, 40901305838969401983096849972578, 26719904884330344425111863116350⟩ :=
  extendBlock 2048 checkpoint_2124679_1138688 (by decide +kernel)

private theorem checkpoint_2124679_1142784 : block 43297879464872396318067159919399 1 initial 1142784 = ⟨37057328584872462563067695906769, 28257176464496344545638149186239, 22327752696845283065159385716614⟩ :=
  extendBlock 2048 checkpoint_2124679_1140736 (by decide +kernel)

private theorem checkpoint_2124679_1144832 : block 43297879464872396318067159919399 1 initial 1144832 = ⟨36415788612534128347851266525108, 26031684755315544460980920197941, 454110836960172298154059745081⟩ :=
  extendBlock 2048 checkpoint_2124679_1142784 (by decide +kernel)

private theorem checkpoint_2124679_1146880 : block 43297879464872396318067159919399 1 initial 1146880 = ⟨20383240705686873450644248579635, 39192293483914773948593453891827, 40320900505516184009340671125275⟩ :=
  extendBlock 2048 checkpoint_2124679_1144832 (by decide +kernel)

private theorem checkpoint_2124679_1148928 : block 43297879464872396318067159919399 1 initial 1148928 = ⟨22806680679908117153890951942972, 40297148018329502680409807906060, 15610594150317777345109654122866⟩ :=
  extendBlock 2048 checkpoint_2124679_1146880 (by decide +kernel)

private theorem checkpoint_2124679_1150976 : block 43297879464872396318067159919399 1 initial 1150976 = ⟨11160065307510049887210852224702, 14628765160675380968311688602233, 37774394881339118669871862288942⟩ :=
  extendBlock 2048 checkpoint_2124679_1148928 (by decide +kernel)

private theorem checkpoint_2124679_1153024 : block 43297879464872396318067159919399 1 initial 1153024 = ⟨19254762461547508052792727521680, 4158137335887242541447425590186, 28749463117443970529244208721635⟩ :=
  extendBlock 2048 checkpoint_2124679_1150976 (by decide +kernel)

private theorem checkpoint_2124679_1155072 : block 43297879464872396318067159919399 1 initial 1155072 = ⟨21606401654344433934791201360690, 23063312997285402909461424098470, 41987683770451596213318797594365⟩ :=
  extendBlock 2048 checkpoint_2124679_1153024 (by decide +kernel)

private theorem checkpoint_2124679_1157120 : block 43297879464872396318067159919399 1 initial 1157120 = ⟨39982457194812467601070099302013, 16967753929849071015695632190353, 5514637158392471704522605703513⟩ :=
  extendBlock 2048 checkpoint_2124679_1155072 (by decide +kernel)

private theorem checkpoint_2124679_1159168 : block 43297879464872396318067159919399 1 initial 1159168 = ⟨41464241044706380664153812838637, 42635419767691718924248203109642, 11704770803980859015896435063105⟩ :=
  extendBlock 2048 checkpoint_2124679_1157120 (by decide +kernel)

private theorem checkpoint_2124679_1161216 : block 43297879464872396318067159919399 1 initial 1161216 = ⟨42071592847280386111516935198597, 29161667268230097457630315395235, 37703337143489563897026799104468⟩ :=
  extendBlock 2048 checkpoint_2124679_1159168 (by decide +kernel)

private theorem checkpoint_2124679_1163264 : block 43297879464872396318067159919399 1 initial 1163264 = ⟨1619894861728812459619811320320, 19572883837626993655933762279061, 39162074257365050786317521346823⟩ :=
  extendBlock 2048 checkpoint_2124679_1161216 (by decide +kernel)

private theorem checkpoint_2124679_1165312 : block 43297879464872396318067159919399 1 initial 1165312 = ⟨18207760961128080692269159735262, 41495920371472888636691371041989, 1282413253713616457547856770827⟩ :=
  extendBlock 2048 checkpoint_2124679_1163264 (by decide +kernel)

private theorem checkpoint_2124679_1167360 : block 43297879464872396318067159919399 1 initial 1167360 = ⟨23298847784147597193817838493723, 17945118378662882593870613474614, 15992886427651674488216240807078⟩ :=
  extendBlock 2048 checkpoint_2124679_1165312 (by decide +kernel)

private theorem checkpoint_2124679_1169408 : block 43297879464872396318067159919399 1 initial 1169408 = ⟨2615800008919126711339993873420, 20503431919406396600920578024114, 19753705858707190023609357974344⟩ :=
  extendBlock 2048 checkpoint_2124679_1167360 (by decide +kernel)

private theorem checkpoint_2124679_1171456 : block 43297879464872396318067159919399 1 initial 1171456 = ⟨5970513503429261206847328457296, 4449954626209073885293385975077, 15868962865348198262454285176034⟩ :=
  extendBlock 2048 checkpoint_2124679_1169408 (by decide +kernel)

private theorem checkpoint_2124679_1173504 : block 43297879464872396318067159919399 1 initial 1173504 = ⟨20137439039787678427342878928592, 16561424061942859171595047327836, 11727442370392857459729243657212⟩ :=
  extendBlock 2048 checkpoint_2124679_1171456 (by decide +kernel)

private theorem checkpoint_2124679_1175552 : block 43297879464872396318067159919399 1 initial 1175552 = ⟨27508066457524273846816664651162, 16533110546122979510602925977839, 42706163249904068159814921934900⟩ :=
  extendBlock 2048 checkpoint_2124679_1173504 (by decide +kernel)

private theorem checkpoint_2124679_1177600 : block 43297879464872396318067159919399 1 initial 1177600 = ⟨2776831774627668521476329680562, 6968582361989033589937943412494, 11415627345550520508621630296249⟩ :=
  extendBlock 2048 checkpoint_2124679_1175552 (by decide +kernel)

private theorem checkpoint_2124679_1179648 : block 43297879464872396318067159919399 1 initial 1179648 = ⟨26467828038110494231342690032045, 8909094030985259053639389911208, 17547797063618835998681584512808⟩ :=
  extendBlock 2048 checkpoint_2124679_1177600 (by decide +kernel)

private theorem checkpoint_2124679_1181696 : block 43297879464872396318067159919399 1 initial 1181696 = ⟨22778154495469766722291016815128, 24554788360972257494182588623366, 26582097615903963225051865407757⟩ :=
  extendBlock 2048 checkpoint_2124679_1179648 (by decide +kernel)

private theorem checkpoint_2124679_1183744 : block 43297879464872396318067159919399 1 initial 1183744 = ⟨4353223057139800771002342732704, 34020777550252494121432492787021, 38953944815379844751035620234656⟩ :=
  extendBlock 2048 checkpoint_2124679_1181696 (by decide +kernel)

private theorem checkpoint_2124679_1185792 : block 43297879464872396318067159919399 1 initial 1185792 = ⟨28046390789167089715777603461504, 16610695392627389544337130521140, 2778264957113820371909196027992⟩ :=
  extendBlock 2048 checkpoint_2124679_1183744 (by decide +kernel)

private theorem checkpoint_2124679_1187840 : block 43297879464872396318067159919399 1 initial 1187840 = ⟨37491884560541429837984460800173, 11385606891656517331050258434563, 7218282836676062437887428828158⟩ :=
  extendBlock 2048 checkpoint_2124679_1185792 (by decide +kernel)

private theorem checkpoint_2124679_1189888 : block 43297879464872396318067159919399 1 initial 1189888 = ⟨32171800042772498920568093986098, 33495595395794694680647349575605, 20858189728571890378563398384750⟩ :=
  extendBlock 2048 checkpoint_2124679_1187840 (by decide +kernel)

private theorem checkpoint_2124679_1191936 : block 43297879464872396318067159919399 1 initial 1191936 = ⟨37221252482746154440801613462760, 42925364755103799150024312330838, 41145764879098423687864385223750⟩ :=
  extendBlock 2048 checkpoint_2124679_1189888 (by decide +kernel)

private theorem checkpoint_2124679_1193984 : block 43297879464872396318067159919399 1 initial 1193984 = ⟨12817023776359836368046871398926, 27256670281971836457974039458541, 38472877353888627027966560774358⟩ :=
  extendBlock 2048 checkpoint_2124679_1191936 (by decide +kernel)

private theorem checkpoint_2124679_1196032 : block 43297879464872396318067159919399 1 initial 1196032 = ⟨3420553707966278629262160340653, 20970617748922863871376121426686, 60675994046600763278987786406⟩ :=
  extendBlock 2048 checkpoint_2124679_1193984 (by decide +kernel)

private theorem checkpoint_2124679_1198080 : block 43297879464872396318067159919399 1 initial 1198080 = ⟨42743789988118780151010750740710, 5440053977193189958458372508764, 27035115602945275073296216614307⟩ :=
  extendBlock 2048 checkpoint_2124679_1196032 (by decide +kernel)

private theorem checkpoint_2124679_1200128 : block 43297879464872396318067159919399 1 initial 1200128 = ⟨5065023174097902303250482397022, 24688485399331709915266232274632, 1147977607850287709214669718974⟩ :=
  extendBlock 2048 checkpoint_2124679_1198080 (by decide +kernel)

private theorem checkpoint_2124679_1202176 : block 43297879464872396318067159919399 1 initial 1202176 = ⟨38773818934465932947589555455825, 17073677074630729101415470426485, 39189814054685137524446999664885⟩ :=
  extendBlock 2048 checkpoint_2124679_1200128 (by decide +kernel)

private theorem checkpoint_2124679_1204224 : block 43297879464872396318067159919399 1 initial 1204224 = ⟨13245062618983190456009926789811, 25968239362412722906547810426286, 29123047567743759737578187326334⟩ :=
  extendBlock 2048 checkpoint_2124679_1202176 (by decide +kernel)

private theorem checkpoint_2124679_1206272 : block 43297879464872396318067159919399 1 initial 1206272 = ⟨240186752090919170919539918514, 14960191376547027203577896306085, 33670477348598159938732822988711⟩ :=
  extendBlock 2048 checkpoint_2124679_1204224 (by decide +kernel)

private theorem checkpoint_2124679_1208320 : block 43297879464872396318067159919399 1 initial 1208320 = ⟨28306546582058808177030882993950, 17083095817930481209950867747143, 27685213138232155839874741575144⟩ :=
  extendBlock 2048 checkpoint_2124679_1206272 (by decide +kernel)

private theorem checkpoint_2124679_1210368 : block 43297879464872396318067159919399 1 initial 1210368 = ⟨29449045370314247139779793706921, 26347738982861631997376662597571, 29732041866298020522592214063945⟩ :=
  extendBlock 2048 checkpoint_2124679_1208320 (by decide +kernel)

private theorem checkpoint_2124679_1212416 : block 43297879464872396318067159919399 1 initial 1212416 = ⟨8232786119428642998979901902243, 22479104831825456685121342305200, 31824056748703854822254516216502⟩ :=
  extendBlock 2048 checkpoint_2124679_1210368 (by decide +kernel)

private theorem checkpoint_2124679_1214464 : block 43297879464872396318067159919399 1 initial 1214464 = ⟨13689921696008944461818716248638, 1936792170667146095941433821962, 701175492105564250511836681257⟩ :=
  extendBlock 2048 checkpoint_2124679_1212416 (by decide +kernel)

private theorem checkpoint_2124679_1216512 : block 43297879464872396318067159919399 1 initial 1216512 = ⟨7574660706532384390408561815461, 36622745126554984536386175304906, 25315224662331929161454347380340⟩ :=
  extendBlock 2048 checkpoint_2124679_1214464 (by decide +kernel)

private theorem checkpoint_2124679_1218560 : block 43297879464872396318067159919399 1 initial 1218560 = ⟨11583285303388100314731042538603, 15452554987117586453335429370244, 23240538694957505682192366323960⟩ :=
  extendBlock 2048 checkpoint_2124679_1216512 (by decide +kernel)

private theorem checkpoint_2124679_1220608 : block 43297879464872396318067159919399 1 initial 1220608 = ⟨1292151554360918735268598698991, 25927995947021073387389456672026, 4141913624543995655496334294179⟩ :=
  extendBlock 2048 checkpoint_2124679_1218560 (by decide +kernel)

private theorem checkpoint_2124679_1222656 : block 43297879464872396318067159919399 1 initial 1222656 = ⟨3836065806782391063546142819590, 24512057155620666193792489072827, 31558922558315137439403995428556⟩ :=
  extendBlock 2048 checkpoint_2124679_1220608 (by decide +kernel)

private theorem checkpoint_2124679_1224704 : block 43297879464872396318067159919399 1 initial 1224704 = ⟨16158785542021485593898903129085, 8602958376882784555612637870257, 37950789649999671822368060674325⟩ :=
  extendBlock 2048 checkpoint_2124679_1222656 (by decide +kernel)

private theorem checkpoint_2124679_1226752 : block 43297879464872396318067159919399 1 initial 1226752 = ⟨42643557079189994999887979907906, 41488543168761151467915406479864, 23086299366626820960235786867249⟩ :=
  extendBlock 2048 checkpoint_2124679_1224704 (by decide +kernel)

private theorem checkpoint_2124679_1228800 : block 43297879464872396318067159919399 1 initial 1228800 = ⟨37978980028139928335239133428571, 22514400042404331176696360527650, 26565850751764924952087850850866⟩ :=
  extendBlock 2048 checkpoint_2124679_1226752 (by decide +kernel)

private theorem checkpoint_2124679_1230848 : block 43297879464872396318067159919399 1 initial 1230848 = ⟨7930859200812484959745834404833, 11580172620080333158619676943043, 3398542601052638320051580807405⟩ :=
  extendBlock 2048 checkpoint_2124679_1228800 (by decide +kernel)

private theorem checkpoint_2124679_1232896 : block 43297879464872396318067159919399 1 initial 1232896 = ⟨30541099355324439804370622825812, 16473814717768251760702091649123, 1975437717849059170055389157285⟩ :=
  extendBlock 2048 checkpoint_2124679_1230848 (by decide +kernel)

private theorem checkpoint_2124679_1234944 : block 43297879464872396318067159919399 1 initial 1234944 = ⟨27460128331732410133326148234273, 14099468504925183120632372443839, 1334236590539594775770810905253⟩ :=
  extendBlock 2048 checkpoint_2124679_1232896 (by decide +kernel)

private theorem checkpoint_2124679_1236992 : block 43297879464872396318067159919399 1 initial 1236992 = ⟨20779041084642139469029836697335, 42312810671673450384048135556026, 30115934143601387066904305233036⟩ :=
  extendBlock 2048 checkpoint_2124679_1234944 (by decide +kernel)

private theorem checkpoint_2124679_1239040 : block 43297879464872396318067159919399 1 initial 1239040 = ⟨32543765461335615432196465534915, 42387105488715427926964950753233, 34545251864900616003548555031131⟩ :=
  extendBlock 2048 checkpoint_2124679_1236992 (by decide +kernel)

private theorem checkpoint_2124679_1241088 : block 43297879464872396318067159919399 1 initial 1241088 = ⟨911366102172804302905657668387, 31311409857700050213853189901753, 1516127751992547043797064726528⟩ :=
  extendBlock 2048 checkpoint_2124679_1239040 (by decide +kernel)

private theorem checkpoint_2124679_1243136 : block 43297879464872396318067159919399 1 initial 1243136 = ⟨15320312526176240186678540949532, 17065324573770583439385692383167, 26737211434124940656594972444100⟩ :=
  extendBlock 2048 checkpoint_2124679_1241088 (by decide +kernel)

private theorem checkpoint_2124679_1245184 : block 43297879464872396318067159919399 1 initial 1245184 = ⟨40838634093685564327048868271428, 26097034370997316580201500739734, 30693783073144323036407625036263⟩ :=
  extendBlock 2048 checkpoint_2124679_1243136 (by decide +kernel)

private theorem checkpoint_2124679_1247232 : block 43297879464872396318067159919399 1 initial 1247232 = ⟨22737042773490995870387650890436, 31976033527534317172094379665939, 12519718837232582705560187428348⟩ :=
  extendBlock 2048 checkpoint_2124679_1245184 (by decide +kernel)

private theorem checkpoint_2124679_1249280 : block 43297879464872396318067159919399 1 initial 1249280 = ⟨37494466077743796387632453402440, 19651991509643737252171252580153, 36542339618553168089392143947163⟩ :=
  extendBlock 2048 checkpoint_2124679_1247232 (by decide +kernel)

private theorem checkpoint_2124679_1251328 : block 43297879464872396318067159919399 1 initial 1251328 = ⟨38401809951083015079411487965111, 32372755256561096385732521910328, 27935949542344689710631618717091⟩ :=
  extendBlock 2048 checkpoint_2124679_1249280 (by decide +kernel)

private theorem checkpoint_2124679_1253376 : block 43297879464872396318067159919399 1 initial 1253376 = ⟨30477079589646767498020683286184, 23263879657045018974921134446097, 30978813601950452462808876259369⟩ :=
  extendBlock 2048 checkpoint_2124679_1251328 (by decide +kernel)

private theorem checkpoint_2124679_1255424 : block 43297879464872396318067159919399 1 initial 1255424 = ⟨405823057163004877667910577070, 6355188506187824849684198318979, 25267058450793609395373223009388⟩ :=
  extendBlock 2048 checkpoint_2124679_1253376 (by decide +kernel)

private theorem checkpoint_2124679_1257472 : block 43297879464872396318067159919399 1 initial 1257472 = ⟨459785441184721624811956612560, 23115584614466181829330942811560, 35386951430131291877058010569803⟩ :=
  extendBlock 2048 checkpoint_2124679_1255424 (by decide +kernel)

private theorem checkpoint_2124679_1259520 : block 43297879464872396318067159919399 1 initial 1259520 = ⟨27453812611442374249241544268332, 21709192007140485324423881010607, 26522628463294761087406913594290⟩ :=
  extendBlock 2048 checkpoint_2124679_1257472 (by decide +kernel)

private theorem checkpoint_2124679_1261568 : block 43297879464872396318067159919399 1 initial 1261568 = ⟨17054752250011626968089999618653, 39682625402208427257123149326648, 1234398462903071976325282839407⟩ :=
  extendBlock 2048 checkpoint_2124679_1259520 (by decide +kernel)

private theorem checkpoint_2124679_1263616 : block 43297879464872396318067159919399 1 initial 1263616 = ⟨6006866123559930334403636699727, 16488823646218475461588300297579, 16665788032428750063057434079663⟩ :=
  extendBlock 2048 checkpoint_2124679_1261568 (by decide +kernel)

private theorem checkpoint_2124679_1265664 : block 43297879464872396318067159919399 1 initial 1265664 = ⟨19624131099967167771899110173721, 18255860849375671128182633317601, 1445142553706277783112640772761⟩ :=
  extendBlock 2048 checkpoint_2124679_1263616 (by decide +kernel)

private theorem checkpoint_2124679_1267712 : block 43297879464872396318067159919399 1 initial 1267712 = ⟨38024687182182229599082285785181, 23051980062427674852743518667197, 33198006989827402046367192870941⟩ :=
  extendBlock 2048 checkpoint_2124679_1265664 (by decide +kernel)

private theorem checkpoint_2124679_1269760 : block 43297879464872396318067159919399 1 initial 1269760 = ⟨19389269101912428693525425126020, 42522548011959437638230902277056, 3027752753545344127635165304744⟩ :=
  extendBlock 2048 checkpoint_2124679_1267712 (by decide +kernel)

private theorem checkpoint_2124679_1271808 : block 43297879464872396318067159919399 1 initial 1271808 = ⟨25112264425887264142312635025397, 41934575806398305626205556227622, 18017215130006739047581254515445⟩ :=
  extendBlock 2048 checkpoint_2124679_1269760 (by decide +kernel)

private theorem checkpoint_2124679_1273856 : block 43297879464872396318067159919399 1 initial 1273856 = ⟨13826318006934924118169682915928, 12828603967649091447226759446211, 7811049592863854183956917711068⟩ :=
  extendBlock 2048 checkpoint_2124679_1271808 (by decide +kernel)

private theorem checkpoint_2124679_1275904 : block 43297879464872396318067159919399 1 initial 1275904 = ⟨6196835921115539764366719588672, 24655533029640682953508247208489, 19718010606691573250422170046773⟩ :=
  extendBlock 2048 checkpoint_2124679_1273856 (by decide +kernel)

private theorem checkpoint_2124679_1277952 : block 43297879464872396318067159919399 1 initial 1277952 = ⟨8809796438921612458524274617994, 17135388224384056170237074710638, 5370090308132340212108970570035⟩ :=
  extendBlock 2048 checkpoint_2124679_1275904 (by decide +kernel)

private theorem checkpoint_2124679_1280000 : block 43297879464872396318067159919399 1 initial 1280000 = ⟨1519547092588507261371722702825, 32443552253321956987964693366064, 3414624542181867092895355533457⟩ :=
  extendBlock 2048 checkpoint_2124679_1277952 (by decide +kernel)

private theorem checkpoint_2124679_1282048 : block 43297879464872396318067159919399 1 initial 1282048 = ⟨3770465979501566468401370854968, 28059820493767994117542401954640, 41055017430632727812387595529408⟩ :=
  extendBlock 2048 checkpoint_2124679_1280000 (by decide +kernel)

private theorem checkpoint_2124679_1284096 : block 43297879464872396318067159919399 1 initial 1284096 = ⟨42895312591324999037266031863190, 19873156691502515553636256340692, 12510403242881063301131676971726⟩ :=
  extendBlock 2048 checkpoint_2124679_1282048 (by decide +kernel)

private theorem checkpoint_2124679_1286144 : block 43297879464872396318067159919399 1 initial 1286144 = ⟨20427789880237133443637892217016, 11354183060685797793040419987190, 38217089189751273510585036461102⟩ :=
  extendBlock 2048 checkpoint_2124679_1284096 (by decide +kernel)

private theorem checkpoint_2124679_1288192 : block 43297879464872396318067159919399 1 initial 1288192 = ⟨7682767965359800318809472451412, 6907447678001704249781856105411, 20975477084400428745298305303909⟩ :=
  extendBlock 2048 checkpoint_2124679_1286144 (by decide +kernel)

private theorem checkpoint_2124679_1290240 : block 43297879464872396318067159919399 1 initial 1290240 = ⟨19793251473124843927568421097634, 31843981115143291020979178552376, 8000380165038182963093695147097⟩ :=
  extendBlock 2048 checkpoint_2124679_1288192 (by decide +kernel)

private theorem checkpoint_2124679_1292288 : block 43297879464872396318067159919399 1 initial 1292288 = ⟨24428508793440436041104751758609, 32133378722355737410980279144988, 41524598332965773923482739447369⟩ :=
  extendBlock 2048 checkpoint_2124679_1290240 (by decide +kernel)

private theorem checkpoint_2124679_1294336 : block 43297879464872396318067159919399 1 initial 1294336 = ⟨40236737375119343956352865182721, 13863949360467015035805306297962, 3985454492852023408717158419409⟩ :=
  extendBlock 2048 checkpoint_2124679_1292288 (by decide +kernel)

private theorem checkpoint_2124679_1296384 : block 43297879464872396318067159919399 1 initial 1296384 = ⟨40322999314644249516721016025479, 36305613613348114695661780214683, 15209450448591787031489921207120⟩ :=
  extendBlock 2048 checkpoint_2124679_1294336 (by decide +kernel)

private theorem checkpoint_2124679_1298432 : block 43297879464872396318067159919399 1 initial 1298432 = ⟨7177719056191089439729391031248, 16900525858341116199406324886952, 31339726314711545440841981920816⟩ :=
  extendBlock 2048 checkpoint_2124679_1296384 (by decide +kernel)

private theorem checkpoint_2124679_1300480 : block 43297879464872396318067159919399 1 initial 1300480 = ⟨12238366061024209667694653926648, 25829108780497173035447627293535, 38414111592622153390488903183339⟩ :=
  extendBlock 2048 checkpoint_2124679_1298432 (by decide +kernel)

private theorem checkpoint_2124679_1302528 : block 43297879464872396318067159919399 1 initial 1302528 = ⟨18589685969967091690167192406571, 10962856329581266426544814566282, 4096683586571574805010166781576⟩ :=
  extendBlock 2048 checkpoint_2124679_1300480 (by decide +kernel)

private theorem checkpoint_2124679_1304576 : block 43297879464872396318067159919399 1 initial 1304576 = ⟨23595881530519005063514719102968, 17443314456382683630575330259638, 2291322071537976586552429647224⟩ :=
  extendBlock 2048 checkpoint_2124679_1302528 (by decide +kernel)

private theorem checkpoint_2124679_1306624 : block 43297879464872396318067159919399 1 initial 1306624 = ⟨8261397061060386435984999076862, 21731872576691666101680651860262, 33605710361234797181877683648825⟩ :=
  extendBlock 2048 checkpoint_2124679_1304576 (by decide +kernel)

private theorem checkpoint_2124679_1308672 : block 43297879464872396318067159919399 1 initial 1308672 = ⟨27993668273838685634121287633061, 33292280545250107028809085204044, 2946601607188680126335571220354⟩ :=
  extendBlock 2048 checkpoint_2124679_1306624 (by decide +kernel)

private theorem checkpoint_2124679_1310720 : block 43297879464872396318067159919399 1 initial 1310720 = ⟨8922425364805641298372577598173, 7846924591459700743664682202354, 413136703743649453177120320815⟩ :=
  extendBlock 2048 checkpoint_2124679_1308672 (by decide +kernel)

private theorem checkpoint_2124679_1312768 : block 43297879464872396318067159919399 1 initial 1312768 = ⟨36782404933662563300087096470612, 270090291280864630624986420027, 9621849594653442137656219403060⟩ :=
  extendBlock 2048 checkpoint_2124679_1310720 (by decide +kernel)

private theorem checkpoint_2124679_1314816 : block 43297879464872396318067159919399 1 initial 1314816 = ⟨14443648379329031197316477852310, 10480764983566772984830371048640, 12951098557305710196701168461350⟩ :=
  extendBlock 2048 checkpoint_2124679_1312768 (by decide +kernel)

private theorem checkpoint_2124679_1316864 : block 43297879464872396318067159919399 1 initial 1316864 = ⟨9757005106823913126341724661348, 22753103571359184078890160161957, 15440898071010119771904484871164⟩ :=
  extendBlock 2048 checkpoint_2124679_1314816 (by decide +kernel)

private theorem checkpoint_2124679_1318912 : block 43297879464872396318067159919399 1 initial 1318912 = ⟨22200584498279271120539770233718, 3989079153296454816707967994862, 29635720887615227514639894125585⟩ :=
  extendBlock 2048 checkpoint_2124679_1316864 (by decide +kernel)

private theorem checkpoint_2124679_1320960 : block 43297879464872396318067159919399 1 initial 1320960 = ⟨35771855025325346087778087816067, 13675169870014343592341518871980, 206010764582366654206840661943⟩ :=
  extendBlock 2048 checkpoint_2124679_1318912 (by decide +kernel)

private theorem checkpoint_2124679_1323008 : block 43297879464872396318067159919399 1 initial 1323008 = ⟨25890488820671293238933487154087, 20495247306210639800347269781879, 35346677706597254531435068502166⟩ :=
  extendBlock 2048 checkpoint_2124679_1320960 (by decide +kernel)

private theorem checkpoint_2124679_1325056 : block 43297879464872396318067159919399 1 initial 1325056 = ⟨36710201439787219028754023735817, 22503464817818407836904289108892, 3079674757789757979353874585941⟩ :=
  extendBlock 2048 checkpoint_2124679_1323008 (by decide +kernel)

private theorem checkpoint_2124679_1327104 : block 43297879464872396318067159919399 1 initial 1327104 = ⟨23082002712589282068071436370485, 37938081181302963819934540093176, 7356204092819885930528479061819⟩ :=
  extendBlock 2048 checkpoint_2124679_1325056 (by decide +kernel)

private theorem checkpoint_2124679_1329152 : block 43297879464872396318067159919399 1 initial 1329152 = ⟨26374528164164911938495243629233, 16572103705570739661409751807351, 29878025159217277285164749948803⟩ :=
  extendBlock 2048 checkpoint_2124679_1327104 (by decide +kernel)

private theorem checkpoint_2124679_1331200 : block 43297879464872396318067159919399 1 initial 1331200 = ⟨27283912828173021153497953589967, 2937558601773662300594446449310, 32446766012127524525557745043428⟩ :=
  extendBlock 2048 checkpoint_2124679_1329152 (by decide +kernel)

private theorem checkpoint_2124679_1333248 : block 43297879464872396318067159919399 1 initial 1333248 = ⟨10560959831663729904296859193229, 17986727577831003895841425755849, 11321512375685567968742229996170⟩ :=
  extendBlock 2048 checkpoint_2124679_1331200 (by decide +kernel)

private theorem checkpoint_2124679_1335296 : block 43297879464872396318067159919399 1 initial 1335296 = ⟨42436096417009127556939526778910, 1108339004500601482980177128242, 929780169068647370879918687737⟩ :=
  extendBlock 2048 checkpoint_2124679_1333248 (by decide +kernel)

private theorem checkpoint_2124679_1337344 : block 43297879464872396318067159919399 1 initial 1337344 = ⟨10096687530231361319771124665215, 30344975077822177794127102938818, 15741716544749906365796207566104⟩ :=
  extendBlock 2048 checkpoint_2124679_1335296 (by decide +kernel)

private theorem checkpoint_2124679_1339392 : block 43297879464872396318067159919399 1 initial 1339392 = ⟨7274793580642217815966904324758, 31274192780763525746239944434381, 36436482281921090619056015242147⟩ :=
  extendBlock 2048 checkpoint_2124679_1337344 (by decide +kernel)

private theorem checkpoint_2124679_1341440 : block 43297879464872396318067159919399 1 initial 1341440 = ⟨33306160891184245485062155036894, 21745297024316452065184270902651, 32890437432746060113147245655798⟩ :=
  extendBlock 2048 checkpoint_2124679_1339392 (by decide +kernel)

private theorem checkpoint_2124679_1343488 : block 43297879464872396318067159919399 1 initial 1343488 = ⟨37645193579637741169673491418883, 40732415023013029094917651073122, 14473510757045297073434991872⟩ :=
  extendBlock 2048 checkpoint_2124679_1341440 (by decide +kernel)

private theorem checkpoint_2124679_1345536 : block 43297879464872396318067159919399 1 initial 1345536 = ⟨39662725462318368446820193324714, 3746457649345957251323276067659, 34930559069372764735325134478564⟩ :=
  extendBlock 2048 checkpoint_2124679_1343488 (by decide +kernel)

private theorem checkpoint_2124679_1347584 : block 43297879464872396318067159919399 1 initial 1347584 = ⟨10928203916519556090832944319830, 20805608650556094178806261437907, 3049626547627828689008792145349⟩ :=
  extendBlock 2048 checkpoint_2124679_1345536 (by decide +kernel)

private theorem checkpoint_2124679_1349632 : block 43297879464872396318067159919399 1 initial 1349632 = ⟨27761835665253082462354667656910, 8419097458484784457651636362199, 35213900202826772307062144055656⟩ :=
  extendBlock 2048 checkpoint_2124679_1347584 (by decide +kernel)

private theorem checkpoint_2124679_1351680 : block 43297879464872396318067159919399 1 initial 1351680 = ⟨14690973377288094453596132986796, 26790207073118203237495386041885, 20708512620400166091241438153883⟩ :=
  extendBlock 2048 checkpoint_2124679_1349632 (by decide +kernel)

private theorem checkpoint_2124679_1353728 : block 43297879464872396318067159919399 1 initial 1353728 = ⟨33667172594758919725390748946983, 3783079606501816953332427398655, 9887128193228519821875741812497⟩ :=
  extendBlock 2048 checkpoint_2124679_1351680 (by decide +kernel)

private theorem checkpoint_2124679_1355776 : block 43297879464872396318067159919399 1 initial 1355776 = ⟨29939533561362929648984580813916, 43004432679103087059597175091010, 20928775151589197341318042454953⟩ :=
  extendBlock 2048 checkpoint_2124679_1353728 (by decide +kernel)

private theorem checkpoint_2124679_1357824 : block 43297879464872396318067159919399 1 initial 1357824 = ⟨17564006829534563575568650042620, 15395298394626902279395384853154, 23707890240157022361340465033681⟩ :=
  extendBlock 2048 checkpoint_2124679_1355776 (by decide +kernel)

private theorem checkpoint_2124679_1359872 : block 43297879464872396318067159919399 1 initial 1359872 = ⟨24017407618520859809067710213347, 36885844263602899247366165843445, 9557740418614794567844263654894⟩ :=
  extendBlock 2048 checkpoint_2124679_1357824 (by decide +kernel)

private theorem checkpoint_2124679_1361920 : block 43297879464872396318067159919399 1 initial 1361920 = ⟨7714292702969366752630696031115, 24229593902520709327380122056219, 38538868375461639317611635891066⟩ :=
  extendBlock 2048 checkpoint_2124679_1359872 (by decide +kernel)

private theorem checkpoint_2124679_1363968 : block 43297879464872396318067159919399 1 initial 1363968 = ⟨32100505654799593504706526700580, 39453227464960566197344732351588, 33467442047353481944873070926979⟩ :=
  extendBlock 2048 checkpoint_2124679_1361920 (by decide +kernel)

private theorem checkpoint_2124679_1366016 : block 43297879464872396318067159919399 1 initial 1366016 = ⟨19651865640877317154044078686061, 27008148843607540954698934671852, 30357161078958518616199932263646⟩ :=
  extendBlock 2048 checkpoint_2124679_1363968 (by decide +kernel)

private theorem checkpoint_2124679_1368064 : block 43297879464872396318067159919399 1 initial 1368064 = ⟨42933790088421415241361670066217, 30344296065862935668233236016411, 15087422686462410936570236041822⟩ :=
  extendBlock 2048 checkpoint_2124679_1366016 (by decide +kernel)

private theorem checkpoint_2124679_1370112 : block 43297879464872396318067159919399 1 initial 1370112 = ⟨5834544801860482057904569513328, 24758038933290136224724683222074, 20041769808171164242119662485158⟩ :=
  extendBlock 2048 checkpoint_2124679_1368064 (by decide +kernel)

private theorem checkpoint_2124679_1372160 : block 43297879464872396318067159919399 1 initial 1372160 = ⟨1452073705174662990790630379157, 9442249829942159363736212129239, 41415256271781909290914853291698⟩ :=
  extendBlock 2048 checkpoint_2124679_1370112 (by decide +kernel)

private theorem checkpoint_2124679_1374208 : block 43297879464872396318067159919399 1 initial 1374208 = ⟨10485406147813541009516811534269, 35518608813214255801669097584587, 30470890205642059252367157536808⟩ :=
  extendBlock 2048 checkpoint_2124679_1372160 (by decide +kernel)

private theorem checkpoint_2124679_1376256 : block 43297879464872396318067159919399 1 initial 1376256 = ⟨4280706482869489426098294526457, 38019278299931389270888246158113, 24079127666469105828433680195197⟩ :=
  extendBlock 2048 checkpoint_2124679_1374208 (by decide +kernel)

private theorem checkpoint_2124679_1378304 : block 43297879464872396318067159919399 1 initial 1378304 = ⟨21555172291047648174266848579509, 16780470153162122915087466159427, 9231057692324847328405416581532⟩ :=
  extendBlock 2048 checkpoint_2124679_1376256 (by decide +kernel)

private theorem checkpoint_2124679_1380352 : block 43297879464872396318067159919399 1 initial 1380352 = ⟨20277092053170848931560053111237, 18625240702771130904050304967167, 41890119857371180168842353570676⟩ :=
  extendBlock 2048 checkpoint_2124679_1378304 (by decide +kernel)

private theorem checkpoint_2124679_1382400 : block 43297879464872396318067159919399 1 initial 1382400 = ⟨31505485257222958275496988424848, 11002464731537065192695890007384, 28969644121848611215268997592015⟩ :=
  extendBlock 2048 checkpoint_2124679_1380352 (by decide +kernel)

private theorem checkpoint_2124679_1384448 : block 43297879464872396318067159919399 1 initial 1384448 = ⟨28341851831925201705117686329305, 14631620881876019352806178706225, 22031977779848735944972872834017⟩ :=
  extendBlock 2048 checkpoint_2124679_1382400 (by decide +kernel)

private theorem checkpoint_2124679_1386496 : block 43297879464872396318067159919399 1 initial 1386496 = ⟨26814578394908041633849725824180, 16983110626117493615937122325978, 42803595802646440187213468876181⟩ :=
  extendBlock 2048 checkpoint_2124679_1384448 (by decide +kernel)

private theorem checkpoint_2124679_1388544 : block 43297879464872396318067159919399 1 initial 1388544 = ⟨42904562506604787850429725134922, 37924568708512559918455994458009, 31030174273381709756587932834027⟩ :=
  extendBlock 2048 checkpoint_2124679_1386496 (by decide +kernel)

private theorem checkpoint_2124679_1390592 : block 43297879464872396318067159919399 1 initial 1390592 = ⟨41285880968711395843816488502312, 3175964206074703224732753673514, 29113993714348565151981641411874⟩ :=
  extendBlock 2048 checkpoint_2124679_1388544 (by decide +kernel)

private theorem checkpoint_2124679_1392640 : block 43297879464872396318067159919399 1 initial 1392640 = ⟨26136406199728403139628213022672, 24959652325701105601617206727269, 36529119249920992146784023335388⟩ :=
  extendBlock 2048 checkpoint_2124679_1390592 (by decide +kernel)

private theorem checkpoint_2124679_1394688 : block 43297879464872396318067159919399 1 initial 1394688 = ⟨38147148785565835707143637838654, 8808147001157598360253352672979, 18561175244739606366342666512013⟩ :=
  extendBlock 2048 checkpoint_2124679_1392640 (by decide +kernel)

private theorem checkpoint_2124679_1396736 : block 43297879464872396318067159919399 1 initial 1396736 = ⟨20250237160176441127291177480785, 25031436262084770169779385338841, 30722456658483407738994949756181⟩ :=
  extendBlock 2048 checkpoint_2124679_1394688 (by decide +kernel)

private theorem checkpoint_2124679_1398784 : block 43297879464872396318067159919399 1 initial 1398784 = ⟨10554955774816606581128472335145, 25230009819906627071967033221793, 35357084960544652394428433846831⟩ :=
  extendBlock 2048 checkpoint_2124679_1396736 (by decide +kernel)

private theorem checkpoint_2124679_1400832 : block 43297879464872396318067159919399 1 initial 1400832 = ⟨29371701452124457454392848265751, 22118855950282205719897634352896, 5554938161880260246715766171942⟩ :=
  extendBlock 2048 checkpoint_2124679_1398784 (by decide +kernel)

private theorem checkpoint_2124679_1402880 : block 43297879464872396318067159919399 1 initial 1402880 = ⟨10062475674770238416755250141269, 33798028698844589211897318674594, 24518784892956985170598564558494⟩ :=
  extendBlock 2048 checkpoint_2124679_1400832 (by decide +kernel)

private theorem checkpoint_2124679_1404928 : block 43297879464872396318067159919399 1 initial 1404928 = ⟨40189028176170105670061241990134, 34620766714426326163576604925898, 32182633365807667216280821652549⟩ :=
  extendBlock 2048 checkpoint_2124679_1402880 (by decide +kernel)

private theorem checkpoint_2124679_1406976 : block 43297879464872396318067159919399 1 initial 1406976 = ⟨19116560970767826413900743236850, 33455059218589558918788790984486, 39596284190276840066581338855290⟩ :=
  extendBlock 2048 checkpoint_2124679_1404928 (by decide +kernel)

private theorem checkpoint_2124679_1409024 : block 43297879464872396318067159919399 1 initial 1409024 = ⟨6531920822542561748433778386256, 11264086144702931513273713659635, 35722400060397304057357859622493⟩ :=
  extendBlock 2048 checkpoint_2124679_1406976 (by decide +kernel)

private theorem checkpoint_2124679_1411072 : block 43297879464872396318067159919399 1 initial 1411072 = ⟨5078844088761980635836449477988, 31144467533794939356761412304670, 22047024516453899589645172808839⟩ :=
  extendBlock 2048 checkpoint_2124679_1409024 (by decide +kernel)

private theorem checkpoint_2124679_1413120 : block 43297879464872396318067159919399 1 initial 1413120 = ⟨35428811676122790790233845409276, 4354585190646144717432198050751, 27369448372102690933037677127114⟩ :=
  extendBlock 2048 checkpoint_2124679_1411072 (by decide +kernel)

private theorem checkpoint_2124679_1415168 : block 43297879464872396318067159919399 1 initial 1415168 = ⟨1673168887552723368252850958122, 19964258551119560637699680807654, 28032717747646658969317806010494⟩ :=
  extendBlock 2048 checkpoint_2124679_1413120 (by decide +kernel)

private theorem checkpoint_2124679_1417216 : block 43297879464872396318067159919399 1 initial 1417216 = ⟨18767312439875759676044600160488, 5402112650769360688833529344707, 27011523554195756286052769890668⟩ :=
  extendBlock 2048 checkpoint_2124679_1415168 (by decide +kernel)

private theorem checkpoint_2124679_1419264 : block 43297879464872396318067159919399 1 initial 1419264 = ⟨11486823846593005252683508611940, 32679959378709518113569171010479, 942658133550829148165148497330⟩ :=
  extendBlock 2048 checkpoint_2124679_1417216 (by decide +kernel)

private theorem checkpoint_2124679_1421312 : block 43297879464872396318067159919399 1 initial 1421312 = ⟨19067166661986411094782144231449, 31173081873242585257979639364818, 31960598904077648647461430094672⟩ :=
  extendBlock 2048 checkpoint_2124679_1419264 (by decide +kernel)

private theorem checkpoint_2124679_1423360 : block 43297879464872396318067159919399 1 initial 1423360 = ⟨8384282173868176025377178100428, 15861831825978363124357078921404, 10061404361948568290722905467240⟩ :=
  extendBlock 2048 checkpoint_2124679_1421312 (by decide +kernel)

private theorem checkpoint_2124679_1425408 : block 43297879464872396318067159919399 1 initial 1425408 = ⟨31827452789040032953025628206829, 18423711379929781943545995873108, 2138692505082816679418247646310⟩ :=
  extendBlock 2048 checkpoint_2124679_1423360 (by decide +kernel)

private theorem checkpoint_2124679_1427456 : block 43297879464872396318067159919399 1 initial 1427456 = ⟨16063326574425006879540039882391, 12694044183191007642599283070389, 4114710227002135655706499170791⟩ :=
  extendBlock 2048 checkpoint_2124679_1425408 (by decide +kernel)

private theorem checkpoint_2124679_1429504 : block 43297879464872396318067159919399 1 initial 1429504 = ⟨8032549004464792463116422933911, 21425008501608958654246965108067, 16748114263889671363056602151435⟩ :=
  extendBlock 2048 checkpoint_2124679_1427456 (by decide +kernel)

private theorem checkpoint_2124679_1431552 : block 43297879464872396318067159919399 1 initial 1431552 = ⟨20045007190677989965414252774330, 18058489964219241015312585853115, 41138287596957919758396419622628⟩ :=
  extendBlock 2048 checkpoint_2124679_1429504 (by decide +kernel)

private theorem checkpoint_2124679_1433600 : block 43297879464872396318067159919399 1 initial 1433600 = ⟨17961526060662026686053595013867, 10335723502486314059459254770339, 33255338126214191032484209458644⟩ :=
  extendBlock 2048 checkpoint_2124679_1431552 (by decide +kernel)

private theorem checkpoint_2124679_1435648 : block 43297879464872396318067159919399 1 initial 1435648 = ⟨29125513616457592956195869527417, 37530179308224781104158614962420, 24475348699585285954150365092079⟩ :=
  extendBlock 2048 checkpoint_2124679_1433600 (by decide +kernel)

private theorem checkpoint_2124679_1437696 : block 43297879464872396318067159919399 1 initial 1437696 = ⟨28217270410583029175142978928074, 9479013510949952477961203041370, 41137401068358350225908650160558⟩ :=
  extendBlock 2048 checkpoint_2124679_1435648 (by decide +kernel)

private theorem checkpoint_2124679_1439744 : block 43297879464872396318067159919399 1 initial 1439744 = ⟨18779797041259891774980335150945, 30440301035918113461585250257699, 8491365999193771450406907355444⟩ :=
  extendBlock 2048 checkpoint_2124679_1437696 (by decide +kernel)

private theorem checkpoint_2124679_1441792 : block 43297879464872396318067159919399 1 initial 1441792 = ⟨17480919426998254207614156352946, 20792007605594377601343874998301, 22732379385714211476136751477597⟩ :=
  extendBlock 2048 checkpoint_2124679_1439744 (by decide +kernel)

private theorem checkpoint_2124679_1443840 : block 43297879464872396318067159919399 1 initial 1443840 = ⟨22114810609596229850856859459239, 4633175838513418198288788195261, 40107049844389221303779818943074⟩ :=
  extendBlock 2048 checkpoint_2124679_1441792 (by decide +kernel)

private theorem checkpoint_2124679_1445888 : block 43297879464872396318067159919399 1 initial 1445888 = ⟨19977354717066813680510700857847, 12685999206031207958176285564010, 22336036347683439933479786605847⟩ :=
  extendBlock 2048 checkpoint_2124679_1443840 (by decide +kernel)

private theorem checkpoint_2124679_1447936 : block 43297879464872396318067159919399 1 initial 1447936 = ⟨38389495113445861871871615603109, 4023176003148422158323206033397, 33336010019972296484114215830349⟩ :=
  extendBlock 2048 checkpoint_2124679_1445888 (by decide +kernel)

private theorem checkpoint_2124679_1449984 : block 43297879464872396318067159919399 1 initial 1449984 = ⟨38033346202112817267155035447427, 11000522774651424960444472757497, 32982165776776751252637152931804⟩ :=
  extendBlock 2048 checkpoint_2124679_1447936 (by decide +kernel)

private theorem checkpoint_2124679_1452032 : block 43297879464872396318067159919399 1 initial 1452032 = ⟨41935292169176631475617434433484, 17994663550932576747932477950410, 42108409382889128506731360008619⟩ :=
  extendBlock 2048 checkpoint_2124679_1449984 (by decide +kernel)

private theorem checkpoint_2124679_1454080 : block 43297879464872396318067159919399 1 initial 1454080 = ⟨34383139765537510430475900191363, 33828483201287209645005103865545, 14263138487306776969652294605585⟩ :=
  extendBlock 2048 checkpoint_2124679_1452032 (by decide +kernel)

private theorem checkpoint_2124679_1456128 : block 43297879464872396318067159919399 1 initial 1456128 = ⟨6406571160255654442896418449340, 35923116167207413689657123586656, 42223945013742514760097856101057⟩ :=
  extendBlock 2048 checkpoint_2124679_1454080 (by decide +kernel)

private theorem checkpoint_2124679_1458176 : block 43297879464872396318067159919399 1 initial 1458176 = ⟨38783714795814418080526116643811, 10560343597952769677231700917531, 24684172557643245637051209881850⟩ :=
  extendBlock 2048 checkpoint_2124679_1456128 (by decide +kernel)

private theorem checkpoint_2124679_1460224 : block 43297879464872396318067159919399 1 initial 1460224 = ⟨41940918233853438222574723468525, 21024157189904377392028508705557, 38303285458304155090430782466847⟩ :=
  extendBlock 2048 checkpoint_2124679_1458176 (by decide +kernel)

private theorem checkpoint_2124679_1462272 : block 43297879464872396318067159919399 1 initial 1462272 = ⟨16450290224430160256813541095136, 7193992787089818507858473527075, 17985610038956683697330758633870⟩ :=
  extendBlock 2048 checkpoint_2124679_1460224 (by decide +kernel)

private theorem checkpoint_2124679_1464320 : block 43297879464872396318067159919399 1 initial 1464320 = ⟨10473364416334323263163677384114, 8957936019926957534020738138216, 34244075661884184925588233070306⟩ :=
  extendBlock 2048 checkpoint_2124679_1462272 (by decide +kernel)

private theorem checkpoint_2124679_1466368 : block 43297879464872396318067159919399 1 initial 1466368 = ⟨17725102136056118645704110346362, 21143989065923215785452699939459, 34052912937353530298426721976817⟩ :=
  extendBlock 2048 checkpoint_2124679_1464320 (by decide +kernel)

private theorem checkpoint_2124679_1468416 : block 43297879464872396318067159919399 1 initial 1468416 = ⟨19450022527617446383648359141188, 14638961341874447102075931667674, 34855278177082053286227111457799⟩ :=
  extendBlock 2048 checkpoint_2124679_1466368 (by decide +kernel)

private theorem checkpoint_2124679_1470464 : block 43297879464872396318067159919399 1 initial 1470464 = ⟨30810714464030602989845873268450, 10429254039922493064930423248574, 14556000833059510235281675852966⟩ :=
  extendBlock 2048 checkpoint_2124679_1468416 (by decide +kernel)

private theorem checkpoint_2124679_1472512 : block 43297879464872396318067159919399 1 initial 1472512 = ⟨15723239764733518780462837925560, 23869558378582217495637297190586, 14530887225153080898692529446743⟩ :=
  extendBlock 2048 checkpoint_2124679_1470464 (by decide +kernel)

private theorem checkpoint_2124679_1474560 : block 43297879464872396318067159919399 1 initial 1474560 = ⟨34486456669607732362082853197772, 23141502835029095570287847142559, 35872108693162643016319908994938⟩ :=
  extendBlock 2048 checkpoint_2124679_1472512 (by decide +kernel)

private theorem checkpoint_2124679_1476608 : block 43297879464872396318067159919399 1 initial 1476608 = ⟨40037279455630504454636071508147, 15208373009617769061047011881209, 24400340989670039794894009923306⟩ :=
  extendBlock 2048 checkpoint_2124679_1474560 (by decide +kernel)

private theorem checkpoint_2124679_1478656 : block 43297879464872396318067159919399 1 initial 1478656 = ⟨12760404997298332730565688401765, 6801633318572325451245576855914, 17594308316689599581934953891855⟩ :=
  extendBlock 2048 checkpoint_2124679_1476608 (by decide +kernel)

private theorem checkpoint_2124679_1480704 : block 43297879464872396318067159919399 1 initial 1480704 = ⟨16124380703374179533801438232533, 38743902517835234204565713352262, 27662693838771766904799351561852⟩ :=
  extendBlock 2048 checkpoint_2124679_1478656 (by decide +kernel)

private theorem checkpoint_2124679_1482752 : block 43297879464872396318067159919399 1 initial 1482752 = ⟨24587415662521241424887208914724, 7296667373000177080043471068495, 34273969008372010039583705789324⟩ :=
  extendBlock 2048 checkpoint_2124679_1480704 (by decide +kernel)

private theorem checkpoint_2124679_1484800 : block 43297879464872396318067159919399 1 initial 1484800 = ⟨16980989253839126590035318132193, 178811074764933450579866712794, 20383607104155376116459010058694⟩ :=
  extendBlock 2048 checkpoint_2124679_1482752 (by decide +kernel)

private theorem checkpoint_2124679_1486848 : block 43297879464872396318067159919399 1 initial 1486848 = ⟨18913058795796301993319268769725, 33870303576894989839972241204287, 26613015993873910410342127818848⟩ :=
  extendBlock 2048 checkpoint_2124679_1484800 (by decide +kernel)

private theorem checkpoint_2124679_1488896 : block 43297879464872396318067159919399 1 initial 1488896 = ⟨2844181118813144939042101703166, 3742305334204314467478951414107, 10337438281445785629828564721669⟩ :=
  extendBlock 2048 checkpoint_2124679_1486848 (by decide +kernel)

private theorem checkpoint_2124679_1490944 : block 43297879464872396318067159919399 1 initial 1490944 = ⟨10503376995474359030165738749823, 905279624928206898956613816935, 28171608376381426299730198548636⟩ :=
  extendBlock 2048 checkpoint_2124679_1488896 (by decide +kernel)

private theorem checkpoint_2124679_1492992 : block 43297879464872396318067159919399 1 initial 1492992 = ⟨33911003891036407634432917875796, 6790499321171317438535708099396, 10507808868385801215289121098737⟩ :=
  extendBlock 2048 checkpoint_2124679_1490944 (by decide +kernel)

private theorem checkpoint_2124679_1495040 : block 43297879464872396318067159919399 1 initial 1495040 = ⟨21680699261182386366472994684737, 35145386610078428992512901504447, 7227344553992544836190820205550⟩ :=
  extendBlock 2048 checkpoint_2124679_1492992 (by decide +kernel)

private theorem checkpoint_2124679_1497088 : block 43297879464872396318067159919399 1 initial 1497088 = ⟨21722940429625868476073758895711, 29393931825849903040174429594381, 10950450214230843035356134494423⟩ :=
  extendBlock 2048 checkpoint_2124679_1495040 (by decide +kernel)

private theorem checkpoint_2124679_1499136 : block 43297879464872396318067159919399 1 initial 1499136 = ⟨16583522982489523424781019529448, 14462221422723738783701616097460, 3341701622976109039195133093714⟩ :=
  extendBlock 2048 checkpoint_2124679_1497088 (by decide +kernel)

private theorem checkpoint_2124679_1501184 : block 43297879464872396318067159919399 1 initial 1501184 = ⟨10230506604147360443950415025833, 38447473377556550706035806191262, 21893457099012479399454655847696⟩ :=
  extendBlock 2048 checkpoint_2124679_1499136 (by decide +kernel)

private theorem checkpoint_2124679_1503232 : block 43297879464872396318067159919399 1 initial 1503232 = ⟨6531846947473457195848658763267, 14869913213913556805582501638599, 14350990541232182692859247888312⟩ :=
  extendBlock 2048 checkpoint_2124679_1501184 (by decide +kernel)

private theorem checkpoint_2124679_1505280 : block 43297879464872396318067159919399 1 initial 1505280 = ⟨5766289602026485997978835984635, 36734175896647698370446801590565, 39094064887710871013108513457886⟩ :=
  extendBlock 2048 checkpoint_2124679_1503232 (by decide +kernel)

private theorem checkpoint_2124679_1507328 : block 43297879464872396318067159919399 1 initial 1507328 = ⟨37357462791002184844422475890959, 37699015704562141715291202222117, 20284193824982281020479251017733⟩ :=
  extendBlock 2048 checkpoint_2124679_1505280 (by decide +kernel)

private theorem checkpoint_2124679_1509376 : block 43297879464872396318067159919399 1 initial 1509376 = ⟨23779207444897925166697983393245, 34811961412505381758568376484319, 24604443285103719334706674025878⟩ :=
  extendBlock 2048 checkpoint_2124679_1507328 (by decide +kernel)

private theorem checkpoint_2124679_1511424 : block 43297879464872396318067159919399 1 initial 1511424 = ⟨9652590575540732912770659242386, 5898075885310614799927087321242, 10577778172335066071365885827531⟩ :=
  extendBlock 2048 checkpoint_2124679_1509376 (by decide +kernel)

private theorem checkpoint_2124679_1513472 : block 43297879464872396318067159919399 1 initial 1513472 = ⟨19323355621420051077703423536791, 33253843898037473418603044179823, 17422718953206259989790948039946⟩ :=
  extendBlock 2048 checkpoint_2124679_1511424 (by decide +kernel)

private theorem checkpoint_2124679_1515520 : block 43297879464872396318067159919399 1 initial 1515520 = ⟨18416545034435029772015158067565, 28448800136789481380417359314764, 14610900557663922794758241754926⟩ :=
  extendBlock 2048 checkpoint_2124679_1513472 (by decide +kernel)

private theorem checkpoint_2124679_1517568 : block 43297879464872396318067159919399 1 initial 1517568 = ⟨39580439561672366565962155085106, 20813900154809838285533473376999, 1784991192044746273828703346582⟩ :=
  extendBlock 2048 checkpoint_2124679_1515520 (by decide +kernel)

private theorem checkpoint_2124679_1519616 : block 43297879464872396318067159919399 1 initial 1519616 = ⟨899034007087775198995350647427, 41713527917763868767423353791066, 39506129913797050707847625600457⟩ :=
  extendBlock 2048 checkpoint_2124679_1517568 (by decide +kernel)

private theorem checkpoint_2124679_1521664 : block 43297879464872396318067159919399 1 initial 1521664 = ⟨23974080033514003111341363440823, 40594886825222774979012483645957, 11467986775401908083743849235144⟩ :=
  extendBlock 2048 checkpoint_2124679_1519616 (by decide +kernel)

private theorem checkpoint_2124679_1523712 : block 43297879464872396318067159919399 1 initial 1523712 = ⟨19043672659054614638069663352014, 40924933023944821698675927725331, 3286064420172611533067757254738⟩ :=
  extendBlock 2048 checkpoint_2124679_1521664 (by decide +kernel)

private theorem checkpoint_2124679_1525760 : block 43297879464872396318067159919399 1 initial 1525760 = ⟨35175332279174260170283179028131, 1731903042306950244016077276255, 42614113179038307749296381604289⟩ :=
  extendBlock 2048 checkpoint_2124679_1523712 (by decide +kernel)

private theorem checkpoint_2124679_1527808 : block 43297879464872396318067159919399 1 initial 1527808 = ⟨26886817723816805398540723483834, 7333786164750458427301823442498, 8875189596155301223051418359873⟩ :=
  extendBlock 2048 checkpoint_2124679_1525760 (by decide +kernel)

private theorem checkpoint_2124679_1529856 : block 43297879464872396318067159919399 1 initial 1529856 = ⟨33933211402965578906896014949705, 15610300120696240355905405256085, 16185893436420987143760439633316⟩ :=
  extendBlock 2048 checkpoint_2124679_1527808 (by decide +kernel)

private theorem checkpoint_2124679_1531904 : block 43297879464872396318067159919399 1 initial 1531904 = ⟨40163047792256137549582556637251, 26786051240531348269065378855910, 27183165287697035111051357599677⟩ :=
  extendBlock 2048 checkpoint_2124679_1529856 (by decide +kernel)

private theorem checkpoint_2124679_1533952 : block 43297879464872396318067159919399 1 initial 1533952 = ⟨17948418207076963538278892045974, 10149448482216339227586442373871, 11232698775636044304761330239513⟩ :=
  extendBlock 2048 checkpoint_2124679_1531904 (by decide +kernel)

private theorem checkpoint_2124679_1536000 : block 43297879464872396318067159919399 1 initial 1536000 = ⟨7617507170646842172244563616831, 8579179535731074419483062687943, 6513004465757750517005320107390⟩ :=
  extendBlock 2048 checkpoint_2124679_1533952 (by decide +kernel)

private theorem checkpoint_2124679_1538048 : block 43297879464872396318067159919399 1 initial 1538048 = ⟨1697849583959446806154188442329, 32302660034633602343479509999984, 38420063409973368739748435536267⟩ :=
  extendBlock 2048 checkpoint_2124679_1536000 (by decide +kernel)

private theorem checkpoint_2124679_1540096 : block 43297879464872396318067159919399 1 initial 1540096 = ⟨7046327962484092599291892462430, 27566276380433227403237179263916, 21022331429078542447749520919298⟩ :=
  extendBlock 2048 checkpoint_2124679_1538048 (by decide +kernel)

private theorem checkpoint_2124679_1542144 : block 43297879464872396318067159919399 1 initial 1542144 = ⟨17427591179139044865232147330357, 41667908414263930081632134816828, 4452622888128848068635132260987⟩ :=
  extendBlock 2048 checkpoint_2124679_1540096 (by decide +kernel)

private theorem checkpoint_2124679_1544192 : block 43297879464872396318067159919399 1 initial 1544192 = ⟨24558515318737237143987306692023, 6489158163488327926177009818316, 41147289669449742045063616192142⟩ :=
  extendBlock 2048 checkpoint_2124679_1542144 (by decide +kernel)

private theorem checkpoint_2124679_1546240 : block 43297879464872396318067159919399 1 initial 1546240 = ⟨22540983328264963991774895048700, 4768304406033708527014103078022, 608254609070907366305483828133⟩ :=
  extendBlock 2048 checkpoint_2124679_1544192 (by decide +kernel)

private theorem checkpoint_2124679_1548288 : block 43297879464872396318067159919399 1 initial 1548288 = ⟨35129449996963537642779813200770, 36870791976103269967606512637581, 16391303265493870352091862844651⟩ :=
  extendBlock 2048 checkpoint_2124679_1546240 (by decide +kernel)

private theorem checkpoint_2124679_1550336 : block 43297879464872396318067159919399 1 initial 1550336 = ⟨25828847408630607092940698118989, 4097565791606960161173940823096, 10872088572944812021556631163114⟩ :=
  extendBlock 2048 checkpoint_2124679_1548288 (by decide +kernel)

private theorem checkpoint_2124679_1552384 : block 43297879464872396318067159919399 1 initial 1552384 = ⟨27340759438286828620043624706660, 20737635203987502760208021762527, 6253926569045186493252488357001⟩ :=
  extendBlock 2048 checkpoint_2124679_1550336 (by decide +kernel)

private theorem checkpoint_2124679_1554432 : block 43297879464872396318067159919399 1 initial 1554432 = ⟨26807782525760282730223824722258, 34237959710464169905992248319634, 24624920891543586579500490270072⟩ :=
  extendBlock 2048 checkpoint_2124679_1552384 (by decide +kernel)

private theorem checkpoint_2124679_1556480 : block 43297879464872396318067159919399 1 initial 1556480 = ⟨2450856440425328030042180280562, 42582251985427214631217757639727, 28561764627868154728593136060248⟩ :=
  extendBlock 2048 checkpoint_2124679_1554432 (by decide +kernel)

private theorem checkpoint_2124679_1558528 : block 43297879464872396318067159919399 1 initial 1558528 = ⟨27100706607918651983177019329322, 1524799274032390094953857178325, 6996193190282259113169903535225⟩ :=
  extendBlock 2048 checkpoint_2124679_1556480 (by decide +kernel)

private theorem checkpoint_2124679_1560576 : block 43297879464872396318067159919399 1 initial 1560576 = ⟨7637888244179385473324632934685, 18278045631612457163420688634873, 34032630572499962321942499771344⟩ :=
  extendBlock 2048 checkpoint_2124679_1558528 (by decide +kernel)

private theorem checkpoint_2124679_1562624 : block 43297879464872396318067159919399 1 initial 1562624 = ⟨12292393831403182051726054284600, 23554178096875112248391371112268, 28017740945196942141918789664851⟩ :=
  extendBlock 2048 checkpoint_2124679_1560576 (by decide +kernel)

private theorem checkpoint_2124679_1564672 : block 43297879464872396318067159919399 1 initial 1564672 = ⟨12492241162877656016916598988262, 41340137783251706394969808099317, 7136906540894566769540191793734⟩ :=
  extendBlock 2048 checkpoint_2124679_1562624 (by decide +kernel)

private theorem checkpoint_2124679_1566720 : block 43297879464872396318067159919399 1 initial 1566720 = ⟨41063504376461750052504462471580, 27205536019120104440142114307329, 28701347833553727963722442748268⟩ :=
  extendBlock 2048 checkpoint_2124679_1564672 (by decide +kernel)

private theorem checkpoint_2124679_1568768 : block 43297879464872396318067159919399 1 initial 1568768 = ⟨37615324046793791560592576673509, 6930326712962952931692602910846, 3954519307029320255985874541112⟩ :=
  extendBlock 2048 checkpoint_2124679_1566720 (by decide +kernel)

private theorem checkpoint_2124679_1570816 : block 43297879464872396318067159919399 1 initial 1570816 = ⟨9456435349844831443103777137684, 33301646436352415185546605912819, 14377349024403935398038002405096⟩ :=
  extendBlock 2048 checkpoint_2124679_1568768 (by decide +kernel)

private theorem checkpoint_2124679_1572864 : block 43297879464872396318067159919399 1 initial 1572864 = ⟨37847577598274047618822855760205, 38460941654859102171893806673145, 789319062355053547291564108177⟩ :=
  extendBlock 2048 checkpoint_2124679_1570816 (by decide +kernel)

private theorem checkpoint_2124679_1574912 : block 43297879464872396318067159919399 1 initial 1574912 = ⟨21351827189507203289101933963188, 10978412438159202051490621328174, 13821933417176688644610356812852⟩ :=
  extendBlock 2048 checkpoint_2124679_1572864 (by decide +kernel)

private theorem checkpoint_2124679_1576960 : block 43297879464872396318067159919399 1 initial 1576960 = ⟨42001157599876947041508358406257, 6058347921360613943449774077549, 42091509636003629053259065855026⟩ :=
  extendBlock 2048 checkpoint_2124679_1574912 (by decide +kernel)

private theorem checkpoint_2124679_1579008 : block 43297879464872396318067159919399 1 initial 1579008 = ⟨13238199674038026354739551230199, 5494535870579542265672093743647, 13745498608707334739974826626427⟩ :=
  extendBlock 2048 checkpoint_2124679_1576960 (by decide +kernel)

private theorem checkpoint_2124679_1581056 : block 43297879464872396318067159919399 1 initial 1581056 = ⟨33196045726736311247292981932893, 29259705254764341151225953593302, 61335720178843686035894532954⟩ :=
  extendBlock 2048 checkpoint_2124679_1579008 (by decide +kernel)

private theorem checkpoint_2124679_1583104 : block 43297879464872396318067159919399 1 initial 1583104 = ⟨19144300766997036277704528515036, 27860608485037590119469432549754, 35454822139970107580046029431858⟩ :=
  extendBlock 2048 checkpoint_2124679_1581056 (by decide +kernel)

private theorem checkpoint_2124679_1585152 : block 43297879464872396318067159919399 1 initial 1585152 = ⟨31883286657061927132827854438760, 16814727906937376959303595804738, 6797564191258333586094002918030⟩ :=
  extendBlock 2048 checkpoint_2124679_1583104 (by decide +kernel)

private theorem checkpoint_2124679_1587200 : block 43297879464872396318067159919399 1 initial 1587200 = ⟨30941743739597806623344798457323, 2312860939167187524019899498888, 35345416278888772307424953405182⟩ :=
  extendBlock 2048 checkpoint_2124679_1585152 (by decide +kernel)

private theorem checkpoint_2124679_1589248 : block 43297879464872396318067159919399 1 initial 1589248 = ⟨28547880359844250613656073462097, 21155469819937753643215262415861, 1426394820863303240812336132646⟩ :=
  extendBlock 2048 checkpoint_2124679_1587200 (by decide +kernel)

private theorem checkpoint_2124679_1591296 : block 43297879464872396318067159919399 1 initial 1591296 = ⟨20703969807909655465606946521610, 41441231033519574028037643211353, 25421580830934505068622753999701⟩ :=
  extendBlock 2048 checkpoint_2124679_1589248 (by decide +kernel)

private theorem checkpoint_2124679_1593344 : block 43297879464872396318067159919399 1 initial 1593344 = ⟨15867926431360363866535358649436, 6912791571714708778583527649518, 17195917364577694253379753260178⟩ :=
  extendBlock 2048 checkpoint_2124679_1591296 (by decide +kernel)

private theorem checkpoint_2124679_1595392 : block 43297879464872396318067159919399 1 initial 1595392 = ⟨13468470824357986860198394435156, 20442244383025784260119740364962, 17728231721484494054175354324890⟩ :=
  extendBlock 2048 checkpoint_2124679_1593344 (by decide +kernel)

private theorem checkpoint_2124679_1597440 : block 43297879464872396318067159919399 1 initial 1597440 = ⟨27761517956837445946210496341438, 26760436524213920865738889495297, 42903135932050718581759058691032⟩ :=
  extendBlock 2048 checkpoint_2124679_1595392 (by decide +kernel)

private theorem checkpoint_2124679_1599488 : block 43297879464872396318067159919399 1 initial 1599488 = ⟨95890351239294472003533184147, 22847133932285894207905433964529, 23449592064498406402171510994759⟩ :=
  extendBlock 2048 checkpoint_2124679_1597440 (by decide +kernel)

private theorem checkpoint_2124679_1601536 : block 43297879464872396318067159919399 1 initial 1601536 = ⟨42429674047470328360507520884080, 33938751511278493190169280611163, 28898995648818234748503123492153⟩ :=
  extendBlock 2048 checkpoint_2124679_1599488 (by decide +kernel)

private theorem checkpoint_2124679_1603584 : block 43297879464872396318067159919399 1 initial 1603584 = ⟨38517333438458483499753084051638, 28375643522683099901383442056147, 23500214434768374413984352109020⟩ :=
  extendBlock 2048 checkpoint_2124679_1601536 (by decide +kernel)

private theorem checkpoint_2124679_1605632 : block 43297879464872396318067159919399 1 initial 1605632 = ⟨25128995128384851274391937948817, 34774211782092716236301875793638, 20635469577927252169123391522203⟩ :=
  extendBlock 2048 checkpoint_2124679_1603584 (by decide +kernel)

private theorem checkpoint_2124679_1607680 : block 43297879464872396318067159919399 1 initial 1607680 = ⟨6944393294497424643540614600156, 5300663494545034273590845694293, 28402890795802479297944180756446⟩ :=
  extendBlock 2048 checkpoint_2124679_1605632 (by decide +kernel)

private theorem checkpoint_2124679_1609728 : block 43297879464872396318067159919399 1 initial 1609728 = ⟨19501096625775580643547779578386, 36400611574549484957362962167490, 36196624383507881339035299893209⟩ :=
  extendBlock 2048 checkpoint_2124679_1607680 (by decide +kernel)

private theorem checkpoint_2124679_1611776 : block 43297879464872396318067159919399 1 initial 1611776 = ⟨13878554893060092103704536693981, 23035259606736803247615185597187, 17167075564835212216961321368718⟩ :=
  extendBlock 2048 checkpoint_2124679_1609728 (by decide +kernel)

private theorem checkpoint_2124679_1613824 : block 43297879464872396318067159919399 1 initial 1613824 = ⟨4381993693973738082223766711994, 30630651299314546554124717101337, 19355655058495698941495379087670⟩ :=
  extendBlock 2048 checkpoint_2124679_1611776 (by decide +kernel)

private theorem checkpoint_2124679_1615872 : block 43297879464872396318067159919399 1 initial 1615872 = ⟨25008542499040256061536881297336, 15778798563691089739768290850522, 14901630034325661130441513391678⟩ :=
  extendBlock 2048 checkpoint_2124679_1613824 (by decide +kernel)

private theorem checkpoint_2124679_1617920 : block 43297879464872396318067159919399 1 initial 1617920 = ⟨27791756554332169655133557832720, 4610760901134604171957761562278, 27639303169859117776998155150321⟩ :=
  extendBlock 2048 checkpoint_2124679_1615872 (by decide +kernel)

private theorem checkpoint_2124679_1619968 : block 43297879464872396318067159919399 1 initial 1619968 = ⟨20838674476398427247210393598514, 34103550858576762681359973646847, 31096633278250547366246906860561⟩ :=
  extendBlock 2048 checkpoint_2124679_1617920 (by decide +kernel)

private theorem checkpoint_2124679_1622016 : block 43297879464872396318067159919399 1 initial 1622016 = ⟨11470857407649716364578598039121, 7234796926852896518067256816907, 39848162490936736289796485242475⟩ :=
  extendBlock 2048 checkpoint_2124679_1619968 (by decide +kernel)

private theorem checkpoint_2124679_1624064 : block 43297879464872396318067159919399 1 initial 1624064 = ⟨15400650833169370837235049079380, 35621664833357974598986343411779, 20995263932320646879693043979324⟩ :=
  extendBlock 2048 checkpoint_2124679_1622016 (by decide +kernel)

private theorem checkpoint_2124679_1626112 : block 43297879464872396318067159919399 1 initial 1626112 = ⟨5749206530787411238262114777363, 38867535325134738791985486164766, 520390816239435514248859060478⟩ :=
  extendBlock 2048 checkpoint_2124679_1624064 (by decide +kernel)

private theorem checkpoint_2124679_1628160 : block 43297879464872396318067159919399 1 initial 1628160 = ⟨37376089884948483477871007040855, 27960533565298314489418662586135, 21018716763103936658858267238828⟩ :=
  extendBlock 2048 checkpoint_2124679_1626112 (by decide +kernel)

private theorem checkpoint_2124679_1630208 : block 43297879464872396318067159919399 1 initial 1630208 = ⟨5859978890704443463086616570616, 11097956347954330962487139016148, 42229469320577649523817420276039⟩ :=
  extendBlock 2048 checkpoint_2124679_1628160 (by decide +kernel)

private theorem checkpoint_2124679_1632256 : block 43297879464872396318067159919399 1 initial 1632256 = ⟨13498665505603660459273462482579, 7631568360992663268254990228188, 24531973891163700979581548673879⟩ :=
  extendBlock 2048 checkpoint_2124679_1630208 (by decide +kernel)

private theorem checkpoint_2124679_1634304 : block 43297879464872396318067159919399 1 initial 1634304 = ⟨43021664005574873994948105068334, 39367132212620198025068077551254, 15169288291734183177095406133389⟩ :=
  extendBlock 2048 checkpoint_2124679_1632256 (by decide +kernel)

private theorem checkpoint_2124679_1636352 : block 43297879464872396318067159919399 1 initial 1636352 = ⟨1951643708793606786289905115026, 13801992065045100915468075083050, 3620414831330336287354445091477⟩ :=
  extendBlock 2048 checkpoint_2124679_1634304 (by decide +kernel)

private theorem checkpoint_2124679_1638400 : block 43297879464872396318067159919399 1 initial 1638400 = ⟨35810088302647862883195297878429, 11511892869367455333117594913106, 25364329554234445190625031165577⟩ :=
  extendBlock 2048 checkpoint_2124679_1636352 (by decide +kernel)

private theorem checkpoint_2124679_1640448 : block 43297879464872396318067159919399 1 initial 1640448 = ⟨20969272359469579247165352694486, 22826599277853832481070257416495, 1812995053770901986513967224893⟩ :=
  extendBlock 2048 checkpoint_2124679_1638400 (by decide +kernel)

private theorem checkpoint_2124679_1642496 : block 43297879464872396318067159919399 1 initial 1642496 = ⟨25299003749490585062800881795629, 38154608923679660123441192089803, 31294393311958620671325910874777⟩ :=
  extendBlock 2048 checkpoint_2124679_1640448 (by decide +kernel)

private theorem checkpoint_2124679_1644544 : block 43297879464872396318067159919399 1 initial 1644544 = ⟨25592694467652972360927250568840, 4577079160793698026535878563775, 39507833472132387965884354616529⟩ :=
  extendBlock 2048 checkpoint_2124679_1642496 (by decide +kernel)

private theorem checkpoint_2124679_1646592 : block 43297879464872396318067159919399 1 initial 1646592 = ⟨9149467159299182253641840949895, 30632439451901327857449377139066, 9638517022529693894988118793827⟩ :=
  extendBlock 2048 checkpoint_2124679_1644544 (by decide +kernel)

private theorem checkpoint_2124679_1648640 : block 43297879464872396318067159919399 1 initial 1648640 = ⟨30484687920593980293826769361433, 32558500963763223538995170995447, 32092433778541715529352582175469⟩ :=
  extendBlock 2048 checkpoint_2124679_1646592 (by decide +kernel)

private theorem checkpoint_2124679_1650688 : block 43297879464872396318067159919399 1 initial 1650688 = ⟨37950138502630433498957252061550, 3556867318300269086482120598817, 22650926523926241762076391784687⟩ :=
  extendBlock 2048 checkpoint_2124679_1648640 (by decide +kernel)

private theorem checkpoint_2124679_1652736 : block 43297879464872396318067159919399 1 initial 1652736 = ⟨2945675812227002092948517106311, 33204873499979921512561663473408, 7688107619049538323022681638597⟩ :=
  extendBlock 2048 checkpoint_2124679_1650688 (by decide +kernel)

private theorem checkpoint_2124679_1654784 : block 43297879464872396318067159919399 1 initial 1654784 = ⟨4630566441929324016444501330724, 26574543066187845863736620632644, 27978783299724034132186387123050⟩ :=
  extendBlock 2048 checkpoint_2124679_1652736 (by decide +kernel)

private theorem checkpoint_2124679_1656832 : block 43297879464872396318067159919399 1 initial 1656832 = ⟨19522800693187859686867951280007, 15497156971293841226790953818183, 16901465135077866867076753525168⟩ :=
  extendBlock 2048 checkpoint_2124679_1654784 (by decide +kernel)

private theorem checkpoint_2124679_1658880 : block 43297879464872396318067159919399 1 initial 1658880 = ⟨1137279169046292215081174687156, 17480393702275713316582208884805, 35331824010602318814677667998227⟩ :=
  extendBlock 2048 checkpoint_2124679_1656832 (by decide +kernel)

private theorem checkpoint_2124679_1660928 : block 43297879464872396318067159919399 1 initial 1660928 = ⟨9944068878349418522868403277319, 11851158902349923756769808703730, 2038223209498835953777480380772⟩ :=
  extendBlock 2048 checkpoint_2124679_1658880 (by decide +kernel)

private theorem checkpoint_2124679_1662976 : block 43297879464872396318067159919399 1 initial 1662976 = ⟨29374169046929844826251920277626, 3406808977678365388649157323425, 42638740372813152572289448683659⟩ :=
  extendBlock 2048 checkpoint_2124679_1660928 (by decide +kernel)

private theorem checkpoint_2124679_1665024 : block 43297879464872396318067159919399 1 initial 1665024 = ⟨21747244403417122726073686643487, 16517971742462784139235909754398, 20912947647838359186543673243785⟩ :=
  extendBlock 2048 checkpoint_2124679_1662976 (by decide +kernel)

private theorem checkpoint_2124679_1667072 : block 43297879464872396318067159919399 1 initial 1667072 = ⟨8245108875010675952237533283926, 41627508145217059601551402353528, 36263026588757511833218907536585⟩ :=
  extendBlock 2048 checkpoint_2124679_1665024 (by decide +kernel)

private theorem checkpoint_2124679_1669120 : block 43297879464872396318067159919399 1 initial 1669120 = ⟨9524612908172160604475269154168, 23843068786176409866170034243465, 37051787672128308321991748515528⟩ :=
  extendBlock 2048 checkpoint_2124679_1667072 (by decide +kernel)

private theorem checkpoint_2124679_1671168 : block 43297879464872396318067159919399 1 initial 1671168 = ⟨11385178976209753166264428013809, 21376958957548761108649513050522, 39335120378616135595168517249200⟩ :=
  extendBlock 2048 checkpoint_2124679_1669120 (by decide +kernel)

private theorem checkpoint_2124679_1673216 : block 43297879464872396318067159919399 1 initial 1673216 = ⟨38380287262268449304275798062683, 23724372492175542253041633564129, 38637787998810367539093725685155⟩ :=
  extendBlock 2048 checkpoint_2124679_1671168 (by decide +kernel)

private theorem checkpoint_2124679_1675264 : block 43297879464872396318067159919399 1 initial 1675264 = ⟨19114555012745229194498470211438, 12865677219636445360234570661530, 33356012276077214258888084247268⟩ :=
  extendBlock 2048 checkpoint_2124679_1673216 (by decide +kernel)

private theorem checkpoint_2124679_1677312 : block 43297879464872396318067159919399 1 initial 1677312 = ⟨24643681254890202135728065767933, 36725931600500617377909197795984, 2299954488094789288286628974779⟩ :=
  extendBlock 2048 checkpoint_2124679_1675264 (by decide +kernel)

private theorem checkpoint_2124679_1679360 : block 43297879464872396318067159919399 1 initial 1679360 = ⟨1944243070959127257368148963819, 3634068461805438198657908804137, 13003071615230814040880546267266⟩ :=
  extendBlock 2048 checkpoint_2124679_1677312 (by decide +kernel)

private theorem checkpoint_2124679_1681408 : block 43297879464872396318067159919399 1 initial 1681408 = ⟨10981994601655685589065614614609, 19656099913681768287814985680500, 261832348988698722804629163316⟩ :=
  extendBlock 2048 checkpoint_2124679_1679360 (by decide +kernel)

private theorem checkpoint_2124679_1683456 : block 43297879464872396318067159919399 1 initial 1683456 = ⟨5574135270546235339623231378992, 39021502780424483706664021390619, 1237445605395216539359224609691⟩ :=
  extendBlock 2048 checkpoint_2124679_1681408 (by decide +kernel)

private theorem checkpoint_2124679_1685504 : block 43297879464872396318067159919399 1 initial 1685504 = ⟨14819735278473389311123670931384, 11086771985883637822044498773758, 32341602548253988999815537853342⟩ :=
  extendBlock 2048 checkpoint_2124679_1683456 (by decide +kernel)

private theorem checkpoint_2124679_1687552 : block 43297879464872396318067159919399 1 initial 1687552 = ⟨26398132435102787069799749749596, 15555629630429861284533815163503, 8199784083386335482760107609523⟩ :=
  extendBlock 2048 checkpoint_2124679_1685504 (by decide +kernel)

private theorem checkpoint_2124679_1689600 : block 43297879464872396318067159919399 1 initial 1689600 = ⟨1779274230022464578714397505723, 23873437644738687776067610607019, 27226496957337547882043740263023⟩ :=
  extendBlock 2048 checkpoint_2124679_1687552 (by decide +kernel)

private theorem checkpoint_2124679_1691648 : block 43297879464872396318067159919399 1 initial 1691648 = ⟨21958591284418230611739097083419, 2128494667722093449208395698745, 31368672221153831986100091565263⟩ :=
  extendBlock 2048 checkpoint_2124679_1689600 (by decide +kernel)

private theorem checkpoint_2124679_1693696 : block 43297879464872396318067159919399 1 initial 1693696 = ⟨7134797955775987055866658653495, 36863704142173394351585627452906, 14850371267794229161192267257968⟩ :=
  extendBlock 2048 checkpoint_2124679_1691648 (by decide +kernel)

private theorem checkpoint_2124679_1695744 : block 43297879464872396318067159919399 1 initial 1695744 = ⟨32263279496972453425039644830142, 8714026666255989934721936189796, 40052623032315920557149738459320⟩ :=
  extendBlock 2048 checkpoint_2124679_1693696 (by decide +kernel)

private theorem checkpoint_2124679_1697792 : block 43297879464872396318067159919399 1 initial 1697792 = ⟨20573105575123656441672375657246, 7104917391371985357507216098057, 12590864064106091506580705535925⟩ :=
  extendBlock 2048 checkpoint_2124679_1695744 (by decide +kernel)

private theorem checkpoint_2124679_1699840 : block 43297879464872396318067159919399 1 initial 1699840 = ⟨6283377417160695495248989183811, 42080958197713944518871313765696, 2614998668815257817340878903547⟩ :=
  extendBlock 2048 checkpoint_2124679_1697792 (by decide +kernel)

private theorem checkpoint_2124679_1701888 : block 43297879464872396318067159919399 1 initial 1701888 = ⟨5206223172477193932691642880134, 34830555948978992793880313244469, 13061655664061140856386430763635⟩ :=
  extendBlock 2048 checkpoint_2124679_1699840 (by decide +kernel)

private theorem checkpoint_2124679_1703936 : block 43297879464872396318067159919399 1 initial 1703936 = ⟨37737511539167707158281116666732, 42074943985838053764485055732322, 20571532027529714958575204785074⟩ :=
  extendBlock 2048 checkpoint_2124679_1701888 (by decide +kernel)

private theorem checkpoint_2124679_1705984 : block 43297879464872396318067159919399 1 initial 1705984 = ⟨2767965538438437856513470340263, 8390639243569116771166204991666, 35558758879547737520852723053023⟩ :=
  extendBlock 2048 checkpoint_2124679_1703936 (by decide +kernel)

private theorem checkpoint_2124679_1708032 : block 43297879464872396318067159919399 1 initial 1708032 = ⟨6224180422928248362923127134486, 28882659787680949323643859297093, 14083935848124305407087546709288⟩ :=
  extendBlock 2048 checkpoint_2124679_1705984 (by decide +kernel)

private theorem checkpoint_2124679_1710080 : block 43297879464872396318067159919399 1 initial 1710080 = ⟨35430599660962706553932648294413, 19619351412723351963467547893606, 41818768598538438063947499051604⟩ :=
  extendBlock 2048 checkpoint_2124679_1708032 (by decide +kernel)

private theorem checkpoint_2124679_1712128 : block 43297879464872396318067159919399 1 initial 1712128 = ⟨37411945887778831647859836321468, 1191415943577280364503631065037, 33529543993921515575053278688538⟩ :=
  extendBlock 2048 checkpoint_2124679_1710080 (by decide +kernel)

private theorem checkpoint_2124679_1714176 : block 43297879464872396318067159919399 1 initial 1714176 = ⟨1709061409732295689788655309542, 7894472577452331733303132263334, 35867966338875772337838326223233⟩ :=
  extendBlock 2048 checkpoint_2124679_1712128 (by decide +kernel)

private theorem checkpoint_2124679_1716224 : block 43297879464872396318067159919399 1 initial 1716224 = ⟨42245054091737164158535150816832, 9627564013096566656567287154865, 42308289041320053996797673631087⟩ :=
  extendBlock 2048 checkpoint_2124679_1714176 (by decide +kernel)

private theorem checkpoint_2124679_1718272 : block 43297879464872396318067159919399 1 initial 1718272 = ⟨42780646643814809283366639385284, 33912081245789328458813526920147, 21418398479762103557612216508913⟩ :=
  extendBlock 2048 checkpoint_2124679_1716224 (by decide +kernel)

private theorem checkpoint_2124679_1720320 : block 43297879464872396318067159919399 1 initial 1720320 = ⟨26206073549193269248447395010388, 4774419046182146548906216442710, 6392255579126374077864785220059⟩ :=
  extendBlock 2048 checkpoint_2124679_1718272 (by decide +kernel)

private theorem checkpoint_2124679_1722368 : block 43297879464872396318067159919399 1 initial 1722368 = ⟨23515079637919780914479158468982, 29747418718852391152433716173061, 23778030593957352448904750756670⟩ :=
  extendBlock 2048 checkpoint_2124679_1720320 (by decide +kernel)

private theorem checkpoint_2124679_1724416 : block 43297879464872396318067159919399 1 initial 1724416 = ⟨28224256111897227796848615791934, 12172771366189183683128777300539, 15619380483528670406517459432913⟩ :=
  extendBlock 2048 checkpoint_2124679_1722368 (by decide +kernel)

private theorem checkpoint_2124679_1726464 : block 43297879464872396318067159919399 1 initial 1726464 = ⟨30060799130849550274696592337, 30554482601549249921384188812492, 40617078219661835353373550601131⟩ :=
  extendBlock 2048 checkpoint_2124679_1724416 (by decide +kernel)

private theorem checkpoint_2124679_1728512 : block 43297879464872396318067159919399 1 initial 1728512 = ⟨41689981831069762477122726517122, 41998188718737823417373193896952, 41784715519134595143824647793775⟩ :=
  extendBlock 2048 checkpoint_2124679_1726464 (by decide +kernel)

private theorem checkpoint_2124679_1730560 : block 43297879464872396318067159919399 1 initial 1730560 = ⟨16712249919585823600186249570072, 35371213231819889234716064776243, 19040994742644723397638690000745⟩ :=
  extendBlock 2048 checkpoint_2124679_1728512 (by decide +kernel)

private theorem checkpoint_2124679_1732608 : block 43297879464872396318067159919399 1 initial 1732608 = ⟨19573256032396022032528895882966, 16701844790424174763910836558349, 21029044218806275132715627861373⟩ :=
  extendBlock 2048 checkpoint_2124679_1730560 (by decide +kernel)

private theorem checkpoint_2124679_1734656 : block 43297879464872396318067159919399 1 initial 1734656 = ⟨22118924221573379388745269880983, 11649351005713899912547256424989, 34307085212051371361966980984985⟩ :=
  extendBlock 2048 checkpoint_2124679_1732608 (by decide +kernel)

private theorem checkpoint_2124679_1736704 : block 43297879464872396318067159919399 1 initial 1736704 = ⟨14558606213314255889243016747087, 15204818840410106264913669322919, 13064455286684663687354290081900⟩ :=
  extendBlock 2048 checkpoint_2124679_1734656 (by decide +kernel)

private theorem checkpoint_2124679_1738752 : block 43297879464872396318067159919399 1 initial 1738752 = ⟨20017891736974292948358654453124, 21255926940247904270059256773269, 9175171556589638341203259983175⟩ :=
  extendBlock 2048 checkpoint_2124679_1736704 (by decide +kernel)

private theorem checkpoint_2124679_1740800 : block 43297879464872396318067159919399 1 initial 1740800 = ⟨10184620700830847926937070164320, 13305969450780207900166804668644, 12511221922274873578991175082157⟩ :=
  extendBlock 2048 checkpoint_2124679_1738752 (by decide +kernel)

private theorem checkpoint_2124679_1742848 : block 43297879464872396318067159919399 1 initial 1742848 = ⟨32095582116586626864660638887091, 15868433225982970039661776806074, 22595370130358471040782456272870⟩ :=
  extendBlock 2048 checkpoint_2124679_1740800 (by decide +kernel)

private theorem checkpoint_2124679_1744896 : block 43297879464872396318067159919399 1 initial 1744896 = ⟨32290808509152279011248476717367, 42433476839912662280911396823051, 21958448594836713222595061119853⟩ :=
  extendBlock 2048 checkpoint_2124679_1742848 (by decide +kernel)

private theorem checkpoint_2124679_1746944 : block 43297879464872396318067159919399 1 initial 1746944 = ⟨15864159228884349940485152393595, 19363677214251451026936043735083, 31606822185078293211081832131113⟩ :=
  extendBlock 2048 checkpoint_2124679_1744896 (by decide +kernel)

private theorem checkpoint_2124679_1748992 : block 43297879464872396318067159919399 1 initial 1748992 = ⟨10519362545135314378036078042408, 29134894235368894343694481035857, 11936144386847671564662948393779⟩ :=
  extendBlock 2048 checkpoint_2124679_1746944 (by decide +kernel)

private theorem checkpoint_2124679_1751040 : block 43297879464872396318067159919399 1 initial 1751040 = ⟨9558055720344943499174069059181, 36307383029019606691214298378482, 24617455635489398601831114051913⟩ :=
  extendBlock 2048 checkpoint_2124679_1748992 (by decide +kernel)

private theorem checkpoint_2124679_1753088 : block 43297879464872396318067159919399 1 initial 1753088 = ⟨39309512196650090932199374670188, 17704774290242209688403263615451, 28792365890523750496365939029180⟩ :=
  extendBlock 2048 checkpoint_2124679_1751040 (by decide +kernel)

private theorem checkpoint_2124679_1755136 : block 43297879464872396318067159919399 1 initial 1755136 = ⟨7476933960049449783356198761688, 21251787036227652272998844506756, 4926502977762458256378761580803⟩ :=
  extendBlock 2048 checkpoint_2124679_1753088 (by decide +kernel)

private theorem checkpoint_2124679_1757184 : block 43297879464872396318067159919399 1 initial 1757184 = ⟨34817715734870967896301126891269, 4807413820651195553187413222017, 23678182519538731427110391961193⟩ :=
  extendBlock 2048 checkpoint_2124679_1755136 (by decide +kernel)

private theorem checkpoint_2124679_1759232 : block 43297879464872396318067159919399 1 initial 1759232 = ⟨28343106828903561992032131104501, 21741469921168322054387699218083, 26757782788366758946464831245695⟩ :=
  extendBlock 2048 checkpoint_2124679_1757184 (by decide +kernel)

private theorem checkpoint_2124679_1761280 : block 43297879464872396318067159919399 1 initial 1761280 = ⟨31642778950138543551823056727168, 17721955589103930273837781922929, 25339259533159229095127607927820⟩ :=
  extendBlock 2048 checkpoint_2124679_1759232 (by decide +kernel)

private theorem checkpoint_2124679_1763328 : block 43297879464872396318067159919399 1 initial 1763328 = ⟨7594286744664199286764827012506, 1074887842851116576741781316778, 5226515743758089765344210393686⟩ :=
  extendBlock 2048 checkpoint_2124679_1761280 (by decide +kernel)

private theorem checkpoint_2124679_1765376 : block 43297879464872396318067159919399 1 initial 1765376 = ⟨34503491137975019934216335931702, 17401977606632652619689081048227, 33137275686685317793513325822848⟩ :=
  extendBlock 2048 checkpoint_2124679_1763328 (by decide +kernel)

private theorem checkpoint_2124679_1767424 : block 43297879464872396318067159919399 1 initial 1767424 = ⟨11721891670970585952788616137742, 42995166660891620690083746439945, 7673321421389715139475887604684⟩ :=
  extendBlock 2048 checkpoint_2124679_1765376 (by decide +kernel)

private theorem checkpoint_2124679_1769472 : block 43297879464872396318067159919399 1 initial 1769472 = ⟨3970335289109493850684284941625, 12141281331431057616188354714415, 41585655056057517780685171837352⟩ :=
  extendBlock 2048 checkpoint_2124679_1767424 (by decide +kernel)

private theorem checkpoint_2124679_1771520 : block 43297879464872396318067159919399 1 initial 1771520 = ⟨39305783756058611755397661265390, 19051885547875194405414855461917, 14150609977477757007635065225371⟩ :=
  extendBlock 2048 checkpoint_2124679_1769472 (by decide +kernel)

private theorem checkpoint_2124679_1773568 : block 43297879464872396318067159919399 1 initial 1773568 = ⟨31100409073320616045998203762514, 25778233913644582945348063091667, 27214675888201379350428597232902⟩ :=
  extendBlock 2048 checkpoint_2124679_1771520 (by decide +kernel)

private theorem checkpoint_2124679_1775616 : block 43297879464872396318067159919399 1 initial 1775616 = ⟨40530300735834991745331310370438, 32601429507317870520414597471180, 2564897637628328549629665997491⟩ :=
  extendBlock 2048 checkpoint_2124679_1773568 (by decide +kernel)

private theorem checkpoint_2124679_1777664 : block 43297879464872396318067159919399 1 initial 1777664 = ⟨11847734392319748344270666695183, 13651953275595653261678047000122, 16404433762546652122755590288530⟩ :=
  extendBlock 2048 checkpoint_2124679_1775616 (by decide +kernel)

private theorem checkpoint_2124679_1779712 : block 43297879464872396318067159919399 1 initial 1779712 = ⟨36544196755157673640367885191532, 1068503507240814901775813795010, 31306195871111148560573962583046⟩ :=
  extendBlock 2048 checkpoint_2124679_1777664 (by decide +kernel)

private theorem checkpoint_2124679_1781760 : block 43297879464872396318067159919399 1 initial 1781760 = ⟨6346302728941159567175835596316, 4253237918388465515556193222132, 38330266557230690257212619755608⟩ :=
  extendBlock 2048 checkpoint_2124679_1779712 (by decide +kernel)

private theorem checkpoint_2124679_1783808 : block 43297879464872396318067159919399 1 initial 1783808 = ⟨35149012049431069155658038959526, 12368398246029685161617233505966, 32159782714375476268127696048979⟩ :=
  extendBlock 2048 checkpoint_2124679_1781760 (by decide +kernel)

private theorem checkpoint_2124679_1785856 : block 43297879464872396318067159919399 1 initial 1785856 = ⟨9798936257982224925284113002236, 2808338955346070197645087068519, 6078782265993795329175083071822⟩ :=
  extendBlock 2048 checkpoint_2124679_1783808 (by decide +kernel)

private theorem checkpoint_2124679_1787904 : block 43297879464872396318067159919399 1 initial 1787904 = ⟨29383445183710220377568325761372, 32438920235458694586316410759347, 6348922953493387611680550300802⟩ :=
  extendBlock 2048 checkpoint_2124679_1785856 (by decide +kernel)

private theorem checkpoint_2124679_1789952 : block 43297879464872396318067159919399 1 initial 1789952 = ⟨19443829362252249256781567350327, 19333932060875698279965186171742, 21619228007745359829517727673344⟩ :=
  extendBlock 2048 checkpoint_2124679_1787904 (by decide +kernel)

private theorem checkpoint_2124679_1792000 : block 43297879464872396318067159919399 1 initial 1792000 = ⟨12456852949585707866831451912600, 22890357041365428139482139711223, 1521698331045675658900862343752⟩ :=
  extendBlock 2048 checkpoint_2124679_1789952 (by decide +kernel)

private theorem checkpoint_2124679_1794048 : block 43297879464872396318067159919399 1 initial 1794048 = ⟨706052363368667710655233421987, 2349705797720344554341841854210, 19549780056311620026555806049514⟩ :=
  extendBlock 2048 checkpoint_2124679_1792000 (by decide +kernel)

private theorem checkpoint_2124679_1796096 : block 43297879464872396318067159919399 1 initial 1796096 = ⟨40370443949927586228788616036890, 15866557139048615165812874289727, 17999426605093233405531051821221⟩ :=
  extendBlock 2048 checkpoint_2124679_1794048 (by decide +kernel)

private theorem checkpoint_2124679_1798144 : block 43297879464872396318067159919399 1 initial 1798144 = ⟨29474745110316905988053845302651, 21578059874586849176411828663821, 1803488664539804845451497755067⟩ :=
  extendBlock 2048 checkpoint_2124679_1796096 (by decide +kernel)

private theorem checkpoint_2124679_1800192 : block 43297879464872396318067159919399 1 initial 1800192 = ⟨30747834334324209863526203157250, 38018989181529705258465116037574, 3300621117277148362124261827343⟩ :=
  extendBlock 2048 checkpoint_2124679_1798144 (by decide +kernel)

private theorem checkpoint_2124679_1802240 : block 43297879464872396318067159919399 1 initial 1802240 = ⟨29176203975409091630908422948979, 15508627425824700891001532728402, 19956722612622987958509025024355⟩ :=
  extendBlock 2048 checkpoint_2124679_1800192 (by decide +kernel)

private theorem checkpoint_2124679_1804288 : block 43297879464872396318067159919399 1 initial 1804288 = ⟨5575472707394176729457304343677, 18626928669998554860896947674728, 27108199287005299493641474116523⟩ :=
  extendBlock 2048 checkpoint_2124679_1802240 (by decide +kernel)

private theorem checkpoint_2124679_1806336 : block 43297879464872396318067159919399 1 initial 1806336 = ⟨14404679618661974493947985694665, 7968577039941937121218279042717, 17318796330250757145687278480423⟩ :=
  extendBlock 2048 checkpoint_2124679_1804288 (by decide +kernel)

private theorem checkpoint_2124679_1808384 : block 43297879464872396318067159919399 1 initial 1808384 = ⟨36871763396213502072793576044789, 36194446523478373275001621610778, 38362241384031830329729247048455⟩ :=
  extendBlock 2048 checkpoint_2124679_1806336 (by decide +kernel)

private theorem checkpoint_2124679_1810432 : block 43297879464872396318067159919399 1 initial 1810432 = ⟨13435666321579796676325588165221, 9670661918650082706328823865690, 28451793058171611591352405502022⟩ :=
  extendBlock 2048 checkpoint_2124679_1808384 (by decide +kernel)

private theorem checkpoint_2124679_1812480 : block 43297879464872396318067159919399 1 initial 1812480 = ⟨22582559686461424325030836667880, 1845727454287281436513809631498, 6817354247146993350232840078628⟩ :=
  extendBlock 2048 checkpoint_2124679_1810432 (by decide +kernel)

private theorem checkpoint_2124679_1814528 : block 43297879464872396318067159919399 1 initial 1814528 = ⟨18402452591988325173601542009695, 10538768834145915818868262925996, 38903306263572892373374919752235⟩ :=
  extendBlock 2048 checkpoint_2124679_1812480 (by decide +kernel)

private theorem checkpoint_2124679_1816576 : block 43297879464872396318067159919399 1 initial 1816576 = ⟨23097997681563284945976277373270, 17597871763942712523028285350253, 31283733562492012349784702095396⟩ :=
  extendBlock 2048 checkpoint_2124679_1814528 (by decide +kernel)

private theorem checkpoint_2124679_1818624 : block 43297879464872396318067159919399 1 initial 1818624 = ⟨34809426587155445780308902612865, 21161007951880454926816007090764, 40170938056052022802788631378974⟩ :=
  extendBlock 2048 checkpoint_2124679_1816576 (by decide +kernel)

private theorem checkpoint_2124679_1820672 : block 43297879464872396318067159919399 1 initial 1820672 = ⟨13835833489859412646626397791559, 26404386022526580567386750976624, 31283578689919481079920658102765⟩ :=
  extendBlock 2048 checkpoint_2124679_1818624 (by decide +kernel)

private theorem checkpoint_2124679_1822720 : block 43297879464872396318067159919399 1 initial 1822720 = ⟨12126208955360562207693793542935, 19770772176226378663448432069968, 15215475836955261197860371910346⟩ :=
  extendBlock 2048 checkpoint_2124679_1820672 (by decide +kernel)

private theorem checkpoint_2124679_1824768 : block 43297879464872396318067159919399 1 initial 1824768 = ⟨32200804872760670826768422739614, 3561801735946807680877982385712, 34807138534888594298090305019869⟩ :=
  extendBlock 2048 checkpoint_2124679_1822720 (by decide +kernel)

private theorem checkpoint_2124679_1826816 : block 43297879464872396318067159919399 1 initial 1826816 = ⟨39761558532208247346384471216519, 25502060113248028023417985103239, 14720138977280620738258819221482⟩ :=
  extendBlock 2048 checkpoint_2124679_1824768 (by decide +kernel)

private theorem checkpoint_2124679_1828864 : block 43297879464872396318067159919399 1 initial 1828864 = ⟨37099255549562028813989497578150, 34346734102710089791002667230504, 1512994491479062775839370603334⟩ :=
  extendBlock 2048 checkpoint_2124679_1826816 (by decide +kernel)

private theorem checkpoint_2124679_1830912 : block 43297879464872396318067159919399 1 initial 1830912 = ⟨9262193180760675539713396921754, 35897025588031944836917338524733, 30364502064446467569725346027693⟩ :=
  extendBlock 2048 checkpoint_2124679_1828864 (by decide +kernel)

private theorem checkpoint_2124679_1832960 : block 43297879464872396318067159919399 1 initial 1832960 = ⟨13155072949741495380835309258515, 6143011257663888055052034562371, 20782370763365313985158344904018⟩ :=
  extendBlock 2048 checkpoint_2124679_1830912 (by decide +kernel)

private theorem checkpoint_2124679_1835008 : block 43297879464872396318067159919399 1 initial 1835008 = ⟨2394445369147237590989709417331, 42192091262305108200869365106759, 37867205782182763672437596053026⟩ :=
  extendBlock 2048 checkpoint_2124679_1832960 (by decide +kernel)

private theorem checkpoint_2124679_1837056 : block 43297879464872396318067159919399 1 initial 1837056 = ⟨29667657059255421429135106241874, 16888907062133665766782763353905, 28576298140011305744515345535646⟩ :=
  extendBlock 2048 checkpoint_2124679_1835008 (by decide +kernel)

private theorem checkpoint_2124679_1839104 : block 43297879464872396318067159919399 1 initial 1839104 = ⟨12166411342759261993971647810303, 5634494248407371657860530453598, 17050493541882082241246567727907⟩ :=
  extendBlock 2048 checkpoint_2124679_1837056 (by decide +kernel)

private theorem checkpoint_2124679_1841152 : block 43297879464872396318067159919399 1 initial 1841152 = ⟨317729277111402441505535401503, 28567555293209940931971969082089, 20142234027288793674153627515063⟩ :=
  extendBlock 2048 checkpoint_2124679_1839104 (by decide +kernel)

private theorem checkpoint_2124679_1843200 : block 43297879464872396318067159919399 1 initial 1843200 = ⟨41722123004819427935344494010712, 6783629338133284885801430414577, 40268160827713354179103141813427⟩ :=
  extendBlock 2048 checkpoint_2124679_1841152 (by decide +kernel)

private theorem checkpoint_2124679_1845248 : block 43297879464872396318067159919399 1 initial 1845248 = ⟨32996117075820245625395885161055, 8017256703706602587006945371701, 6585791252858898586006189506567⟩ :=
  extendBlock 2048 checkpoint_2124679_1843200 (by decide +kernel)

private theorem checkpoint_2124679_1847296 : block 43297879464872396318067159919399 1 initial 1847296 = ⟨14905650256435102640844377712769, 26619083925087460697001789320540, 33042994323950640501382182997921⟩ :=
  extendBlock 2048 checkpoint_2124679_1845248 (by decide +kernel)

private theorem checkpoint_2124679_1849344 : block 43297879464872396318067159919399 1 initial 1849344 = ⟨28151620546094425933734477585535, 10914189411138799375499202989405, 2794760040534720920647236679570⟩ :=
  extendBlock 2048 checkpoint_2124679_1847296 (by decide +kernel)

private theorem checkpoint_2124679_1851392 : block 43297879464872396318067159919399 1 initial 1851392 = ⟨20554174067233344508294543080562, 13119863752083052404419165539415, 37927647735996698906748638092690⟩ :=
  extendBlock 2048 checkpoint_2124679_1849344 (by decide +kernel)

private theorem checkpoint_2124679_1853440 : block 43297879464872396318067159919399 1 initial 1853440 = ⟨26114335970729686780141304325566, 33594110081186967768227712632553, 1240032550200639084082820267488⟩ :=
  extendBlock 2048 checkpoint_2124679_1851392 (by decide +kernel)

private theorem checkpoint_2124679_1855488 : block 43297879464872396318067159919399 1 initial 1855488 = ⟨40086103076025618809136003603668, 20054219815343560998649041977139, 28136729306767838684184786733599⟩ :=
  extendBlock 2048 checkpoint_2124679_1853440 (by decide +kernel)

private theorem checkpoint_2124679_1857536 : block 43297879464872396318067159919399 1 initial 1857536 = ⟨34630536491701091783633024160540, 28326561202332299214583188755900, 2980137003549001769069389939881⟩ :=
  extendBlock 2048 checkpoint_2124679_1855488 (by decide +kernel)

private theorem checkpoint_2124679_1859584 : block 43297879464872396318067159919399 1 initial 1859584 = ⟨26037181311225047213228803720346, 27069104582982415150225137631327, 37901910597573150931028411810977⟩ :=
  extendBlock 2048 checkpoint_2124679_1857536 (by decide +kernel)

private theorem checkpoint_2124679_1861632 : block 43297879464872396318067159919399 1 initial 1861632 = ⟨23319938319330323936120735628786, 556918073464499337319384762212, 19301770173423641936339515643522⟩ :=
  extendBlock 2048 checkpoint_2124679_1859584 (by decide +kernel)

private theorem checkpoint_2124679_1863680 : block 43297879464872396318067159919399 1 initial 1863680 = ⟨19681558339864416131382614511799, 28796516914285772457820854947895, 25803206939042819519921935479818⟩ :=
  extendBlock 2048 checkpoint_2124679_1861632 (by decide +kernel)

private theorem checkpoint_2124679_1865728 : block 43297879464872396318067159919399 1 initial 1865728 = ⟨29632180062011621237981515860531, 22676312936361995871743840990613, 31989339835414082885715518385774⟩ :=
  extendBlock 2048 checkpoint_2124679_1863680 (by decide +kernel)

private theorem checkpoint_2124679_1867776 : block 43297879464872396318067159919399 1 initial 1867776 = ⟨39979810605043581917604315164236, 19400753578516944718729228726128, 13232284514685506111329474442614⟩ :=
  extendBlock 2048 checkpoint_2124679_1865728 (by decide +kernel)

private theorem checkpoint_2124679_1869824 : block 43297879464872396318067159919399 1 initial 1869824 = ⟨20614314197164430429585131968952, 8462009368250490866645401977281, 23891821032532729248362187603102⟩ :=
  extendBlock 2048 checkpoint_2124679_1867776 (by decide +kernel)

private theorem checkpoint_2124679_1871872 : block 43297879464872396318067159919399 1 initial 1871872 = ⟨36303308238006869338640429634293, 26440275161177784797273896127045, 4814680317596725025803895374866⟩ :=
  extendBlock 2048 checkpoint_2124679_1869824 (by decide +kernel)

private theorem checkpoint_2124679_1873920 : block 43297879464872396318067159919399 1 initial 1873920 = ⟨12694046450472024408442259972782, 28859197571967571475949157197748, 4566236323471767905292703856316⟩ :=
  extendBlock 2048 checkpoint_2124679_1871872 (by decide +kernel)

private theorem checkpoint_2124679_1875968 : block 43297879464872396318067159919399 1 initial 1875968 = ⟨10664681023772774539409505737969, 37052240936908615266676120744299, 15879696995746506340306951839834⟩ :=
  extendBlock 2048 checkpoint_2124679_1873920 (by decide +kernel)

private theorem checkpoint_2124679_1878016 : block 43297879464872396318067159919399 1 initial 1878016 = ⟨34644389630184407865636814682258, 9355651485916445089351219809920, 4264820128381551243837739794895⟩ :=
  extendBlock 2048 checkpoint_2124679_1875968 (by decide +kernel)

private theorem checkpoint_2124679_1880064 : block 43297879464872396318067159919399 1 initial 1880064 = ⟨40744244800479055939193127612449, 4710978136304172975854349958898, 10264284641391054267631174307240⟩ :=
  extendBlock 2048 checkpoint_2124679_1878016 (by decide +kernel)

private theorem checkpoint_2124679_1882112 : block 43297879464872396318067159919399 1 initial 1882112 = ⟨7883779990850444636004503969510, 41177092098144246322710634995291, 14938257250964928589679568620247⟩ :=
  extendBlock 2048 checkpoint_2124679_1880064 (by decide +kernel)

private theorem checkpoint_2124679_1884160 : block 43297879464872396318067159919399 1 initial 1884160 = ⟨33133417482354899364631933335654, 16212584916719274318724261325981, 13023656547023616606386257868084⟩ :=
  extendBlock 2048 checkpoint_2124679_1882112 (by decide +kernel)

private theorem checkpoint_2124679_1886208 : block 43297879464872396318067159919399 1 initial 1886208 = ⟨19596147264741758898306814176832, 16561938525977093528307635755900, 34144094868388510647543626864224⟩ :=
  extendBlock 2048 checkpoint_2124679_1884160 (by decide +kernel)

private theorem checkpoint_2124679_1888256 : block 43297879464872396318067159919399 1 initial 1888256 = ⟨30047757070275756905686098284185, 31040380759434334962118663821285, 32201040853356579208061226768261⟩ :=
  extendBlock 2048 checkpoint_2124679_1886208 (by decide +kernel)

private theorem checkpoint_2124679_1890304 : block 43297879464872396318067159919399 1 initial 1890304 = ⟨34476967398266580162569180588082, 948135985909485174884277102113, 23890570250613875608768893764977⟩ :=
  extendBlock 2048 checkpoint_2124679_1888256 (by decide +kernel)

private theorem checkpoint_2124679_1892352 : block 43297879464872396318067159919399 1 initial 1892352 = ⟨39099689904677632353750802167158, 38552756657297790982451359522599, 33754056848350882977444414829681⟩ :=
  extendBlock 2048 checkpoint_2124679_1890304 (by decide +kernel)

private theorem checkpoint_2124679_1894400 : block 43297879464872396318067159919399 1 initial 1894400 = ⟨41887577513359289940639075909688, 39770758421050409921944712318720, 22513088236538557544192861471043⟩ :=
  extendBlock 2048 checkpoint_2124679_1892352 (by decide +kernel)

private theorem checkpoint_2124679_1896448 : block 43297879464872396318067159919399 1 initial 1896448 = ⟨29136924998570158969867351020522, 36941164814086910898862501906068, 2268058588251028482022567025558⟩ :=
  extendBlock 2048 checkpoint_2124679_1894400 (by decide +kernel)

private theorem checkpoint_2124679_1898496 : block 43297879464872396318067159919399 1 initial 1898496 = ⟨33899768237113496433890958033649, 4328917630096636118704497328975, 20028878829766872826622072818039⟩ :=
  extendBlock 2048 checkpoint_2124679_1896448 (by decide +kernel)

private theorem checkpoint_2124679_1900544 : block 43297879464872396318067159919399 1 initial 1900544 = ⟨8678266206541223698218693303717, 41048724114973844107463299279852, 17449670725722642014457006090308⟩ :=
  extendBlock 2048 checkpoint_2124679_1898496 (by decide +kernel)

private theorem checkpoint_2124679_1902592 : block 43297879464872396318067159919399 1 initial 1902592 = ⟨523886572774995935663228543347, 42214104692007390128818349553844, 20761589378758612488133199417041⟩ :=
  extendBlock 2048 checkpoint_2124679_1900544 (by decide +kernel)

private theorem checkpoint_2124679_1904640 : block 43297879464872396318067159919399 1 initial 1904640 = ⟨9351394790033694134525295840728, 3254943967706241788184093488471, 29250515991971530389898612823090⟩ :=
  extendBlock 2048 checkpoint_2124679_1902592 (by decide +kernel)

private theorem checkpoint_2124679_1906688 : block 43297879464872396318067159919399 1 initial 1906688 = ⟨20252707395842657993096528405556, 30876372137938136295604618090211, 26549662775734643311224620672326⟩ :=
  extendBlock 2048 checkpoint_2124679_1904640 (by decide +kernel)

private theorem checkpoint_2124679_1908736 : block 43297879464872396318067159919399 1 initial 1908736 = ⟨29649138814221067892575155762151, 42795906502125640655141985754100, 19641702400692146724017763885557⟩ :=
  extendBlock 2048 checkpoint_2124679_1906688 (by decide +kernel)

private theorem checkpoint_2124679_1910784 : block 43297879464872396318067159919399 1 initial 1910784 = ⟨14160664028875692183505208341235, 10711211030568642365219419915845, 22014699758367535305664550617483⟩ :=
  extendBlock 2048 checkpoint_2124679_1908736 (by decide +kernel)

private theorem checkpoint_2124679_1912832 : block 43297879464872396318067159919399 1 initial 1912832 = ⟨947280180002597980759881109696, 40996704607981386112834951769081, 34692342483370650027003136151665⟩ :=
  extendBlock 2048 checkpoint_2124679_1910784 (by decide +kernel)

private theorem checkpoint_2124679_1914880 : block 43297879464872396318067159919399 1 initial 1914880 = ⟨14837587597943365615444738498430, 10194588025377481226367576365677, 34364971815396921031854298587765⟩ :=
  extendBlock 2048 checkpoint_2124679_1912832 (by decide +kernel)

private theorem checkpoint_2124679_1916928 : block 43297879464872396318067159919399 1 initial 1916928 = ⟨33761529114119902756798435732185, 39612138827780071907108050482291, 39100247735648494797776531726408⟩ :=
  extendBlock 2048 checkpoint_2124679_1914880 (by decide +kernel)

private theorem checkpoint_2124679_1918976 : block 43297879464872396318067159919399 1 initial 1918976 = ⟨19453192423189007190231430611739, 23158622747527472770157702469435, 25110921541187777169342031990137⟩ :=
  extendBlock 2048 checkpoint_2124679_1916928 (by decide +kernel)

private theorem checkpoint_2124679_1921024 : block 43297879464872396318067159919399 1 initial 1921024 = ⟨17726500436455394746648737518340, 20574809347366425850462535918416, 14617585771841629320798618181581⟩ :=
  extendBlock 2048 checkpoint_2124679_1918976 (by decide +kernel)

private theorem checkpoint_2124679_1923072 : block 43297879464872396318067159919399 1 initial 1923072 = ⟨34508642642430370283335145007731, 8858806387299521602160766093492, 38805766216205366697580995351921⟩ :=
  extendBlock 2048 checkpoint_2124679_1921024 (by decide +kernel)

private theorem checkpoint_2124679_1925120 : block 43297879464872396318067159919399 1 initial 1925120 = ⟨4913865321899996940654826368035, 20637736578043880824194443316551, 15665344936567989181671828049475⟩ :=
  extendBlock 2048 checkpoint_2124679_1923072 (by decide +kernel)

private theorem checkpoint_2124679_1927168 : block 43297879464872396318067159919399 1 initial 1927168 = ⟨38520625628741914552270906375909, 34209318691926962929612864205608, 7649177787343355011259518876251⟩ :=
  extendBlock 2048 checkpoint_2124679_1925120 (by decide +kernel)

private theorem checkpoint_2124679_1929216 : block 43297879464872396318067159919399 1 initial 1929216 = ⟨10075948326943071133710217338350, 2537502824942345443115196957033, 22689867992177233747649371656499⟩ :=
  extendBlock 2048 checkpoint_2124679_1927168 (by decide +kernel)

private theorem checkpoint_2124679_1931264 : block 43297879464872396318067159919399 1 initial 1931264 = ⟨3589102657256064682314960453503, 28518287557346669658121317022873, 41822547655917573214937823387312⟩ :=
  extendBlock 2048 checkpoint_2124679_1929216 (by decide +kernel)

private theorem checkpoint_2124679_1933312 : block 43297879464872396318067159919399 1 initial 1933312 = ⟨2003448046984905382575317031188, 10212832281515195367889341347305, 31892761060142392781173033420824⟩ :=
  extendBlock 2048 checkpoint_2124679_1931264 (by decide +kernel)

private theorem checkpoint_2124679_1935360 : block 43297879464872396318067159919399 1 initial 1935360 = ⟨27125447054669158127332579631064, 27278042176249823675009395831905, 12295795612989035355438257352507⟩ :=
  extendBlock 2048 checkpoint_2124679_1933312 (by decide +kernel)

private theorem checkpoint_2124679_1937408 : block 43297879464872396318067159919399 1 initial 1937408 = ⟨28384327531719018377464402800143, 22168817938105242997229577548996, 30391628225527946325436128626625⟩ :=
  extendBlock 2048 checkpoint_2124679_1935360 (by decide +kernel)

private theorem checkpoint_2124679_1939456 : block 43297879464872396318067159919399 1 initial 1939456 = ⟨31907508904863678200774253596721, 5410461880744633460557098739591, 25480204470672363292499290643593⟩ :=
  extendBlock 2048 checkpoint_2124679_1937408 (by decide +kernel)

private theorem checkpoint_2124679_1941504 : block 43297879464872396318067159919399 1 initial 1941504 = ⟨23176308378159179990193473457225, 5895009920523684621549379292329, 23841017086250878795514938487608⟩ :=
  extendBlock 2048 checkpoint_2124679_1939456 (by decide +kernel)

private theorem checkpoint_2124679_1943552 : block 43297879464872396318067159919399 1 initial 1943552 = ⟨32440842998419172084130498252433, 9703810282319199960214900172649, 14118165751012667740303262559957⟩ :=
  extendBlock 2048 checkpoint_2124679_1941504 (by decide +kernel)

private theorem checkpoint_2124679_1945600 : block 43297879464872396318067159919399 1 initial 1945600 = ⟨26781218843310872467290659265267, 16170664588567945603541185822442, 16035441805296531900802624748584⟩ :=
  extendBlock 2048 checkpoint_2124679_1943552 (by decide +kernel)

private theorem checkpoint_2124679_1947648 : block 43297879464872396318067159919399 1 initial 1947648 = ⟨15751119930923121999599743796884, 3245064155183252410754510731313, 8974980403974166172299297792249⟩ :=
  extendBlock 2048 checkpoint_2124679_1945600 (by decide +kernel)

private theorem checkpoint_2124679_1949696 : block 43297879464872396318067159919399 1 initial 1949696 = ⟨28895306654672405007049627296427, 14195645901058039433274693658184, 25570243475829661274130169089426⟩ :=
  extendBlock 2048 checkpoint_2124679_1947648 (by decide +kernel)

private theorem checkpoint_2124679_1951744 : block 43297879464872396318067159919399 1 initial 1951744 = ⟨28024705407108632541685597435868, 19166773180029216419404401432437, 3210874022004574507958465214708⟩ :=
  extendBlock 2048 checkpoint_2124679_1949696 (by decide +kernel)

private theorem checkpoint_2124679_1953792 : block 43297879464872396318067159919399 1 initial 1953792 = ⟨14262496538744195674971604776091, 4288462574167339481992254463813, 22023474654793447649475266317587⟩ :=
  extendBlock 2048 checkpoint_2124679_1951744 (by decide +kernel)

private theorem checkpoint_2124679_1955840 : block 43297879464872396318067159919399 1 initial 1955840 = ⟨26143311436847865957283323209943, 20995794205971674555075675968124, 31255316210235619879633410958276⟩ :=
  extendBlock 2048 checkpoint_2124679_1953792 (by decide +kernel)

private theorem checkpoint_2124679_1957888 : block 43297879464872396318067159919399 1 initial 1957888 = ⟨17296383609779954223925345161005, 23401667495605643211614795849822, 15693033027834866503831004257082⟩ :=
  extendBlock 2048 checkpoint_2124679_1955840 (by decide +kernel)

private theorem checkpoint_2124679_1959936 : block 43297879464872396318067159919399 1 initial 1959936 = ⟨3979589019930773117406213201188, 26897703376887716065909835046624, 33737515225994645189097881697893⟩ :=
  extendBlock 2048 checkpoint_2124679_1957888 (by decide +kernel)

private theorem checkpoint_2124679_1961984 : block 43297879464872396318067159919399 1 initial 1961984 = ⟨11119873136471250432098516728455, 27631636173617628875542523565378, 28735187254098248447545709062473⟩ :=
  extendBlock 2048 checkpoint_2124679_1959936 (by decide +kernel)

private theorem checkpoint_2124679_1964032 : block 43297879464872396318067159919399 1 initial 1964032 = ⟨25461684962416448245408845021248, 41393664768044410319093900705662, 39919008390631763618441002299851⟩ :=
  extendBlock 2048 checkpoint_2124679_1961984 (by decide +kernel)

private theorem checkpoint_2124679_1966080 : block 43297879464872396318067159919399 1 initial 1966080 = ⟨39903976431973831704717040406004, 23487801010479310708550067876589, 4544328717720954785080932559224⟩ :=
  extendBlock 2048 checkpoint_2124679_1964032 (by decide +kernel)

private theorem checkpoint_2124679_1968128 : block 43297879464872396318067159919399 1 initial 1968128 = ⟨28691523375651349474367303018226, 18329108419870345435923060963360, 35938099141453288463683193985763⟩ :=
  extendBlock 2048 checkpoint_2124679_1966080 (by decide +kernel)

private theorem checkpoint_2124679_1970176 : block 43297879464872396318067159919399 1 initial 1970176 = ⟨38453088822168375088188330817840, 38370802793621839015227128296180, 447449969603405714677691931061⟩ :=
  extendBlock 2048 checkpoint_2124679_1968128 (by decide +kernel)

private theorem checkpoint_2124679_1972224 : block 43297879464872396318067159919399 1 initial 1972224 = ⟨17035709233995604733661399447909, 39069386495479457315727637059572, 6640398129641613100988646955513⟩ :=
  extendBlock 2048 checkpoint_2124679_1970176 (by decide +kernel)

private theorem checkpoint_2124679_1974272 : block 43297879464872396318067159919399 1 initial 1974272 = ⟨31999262707317033043053908884048, 10464343430333334396306881725364, 11809019036664556645903454993512⟩ :=
  extendBlock 2048 checkpoint_2124679_1972224 (by decide +kernel)

private theorem checkpoint_2124679_1976320 : block 43297879464872396318067159919399 1 initial 1976320 = ⟨9844442796409403042586179799036, 8505815640829203396224283304305, 31345634460996395004949510616111⟩ :=
  extendBlock 2048 checkpoint_2124679_1974272 (by decide +kernel)

private theorem checkpoint_2124679_1978368 : block 43297879464872396318067159919399 1 initial 1978368 = ⟨14944431236910661458445634498674, 41774190041063735052067018416501, 22185208063341712288426405693000⟩ :=
  extendBlock 2048 checkpoint_2124679_1976320 (by decide +kernel)

private theorem checkpoint_2124679_1980416 : block 43297879464872396318067159919399 1 initial 1980416 = ⟨5426953355729238640819359986369, 22318633223269685596318430667235, 27165473416651479768029361482987⟩ :=
  extendBlock 2048 checkpoint_2124679_1978368 (by decide +kernel)

private theorem checkpoint_2124679_1982464 : block 43297879464872396318067159919399 1 initial 1982464 = ⟨32037880302047173966841507048486, 38506084897430831720617561788465, 12337367684011661602393924785665⟩ :=
  extendBlock 2048 checkpoint_2124679_1980416 (by decide +kernel)

private theorem checkpoint_2124679_1984512 : block 43297879464872396318067159919399 1 initial 1984512 = ⟨30109737796637669783274710728144, 24177032205822372528468605441488, 16079091087728958633860893622499⟩ :=
  extendBlock 2048 checkpoint_2124679_1982464 (by decide +kernel)

private theorem checkpoint_2124679_1986560 : block 43297879464872396318067159919399 1 initial 1986560 = ⟨5881283357678625588936973742322, 26222310756554113455459678312585, 39066984150890944485237484879611⟩ :=
  extendBlock 2048 checkpoint_2124679_1984512 (by decide +kernel)

private theorem checkpoint_2124679_1988608 : block 43297879464872396318067159919399 1 initial 1988608 = ⟨11576554153506797541329918073015, 29884056218965051719995634446998, 22036747708059746994890765840534⟩ :=
  extendBlock 2048 checkpoint_2124679_1986560 (by decide +kernel)

private theorem checkpoint_2124679_1990656 : block 43297879464872396318067159919399 1 initial 1990656 = ⟨28259418659063218180108644626584, 602853220161230290744722523467, 7249013453786925359641078642650⟩ :=
  extendBlock 2048 checkpoint_2124679_1988608 (by decide +kernel)

private theorem checkpoint_2124679_1992704 : block 43297879464872396318067159919399 1 initial 1992704 = ⟨29925360796791207569594947965578, 33416860055433537137532612749810, 35348510728093689461206234516870⟩ :=
  extendBlock 2048 checkpoint_2124679_1990656 (by decide +kernel)

private theorem checkpoint_2124679_1994752 : block 43297879464872396318067159919399 1 initial 1994752 = ⟨25693132270671055959300924261864, 25743998955991812572145213613210, 21233797990924034485050720605444⟩ :=
  extendBlock 2048 checkpoint_2124679_1992704 (by decide +kernel)

private theorem checkpoint_2124679_1996800 : block 43297879464872396318067159919399 1 initial 1996800 = ⟨29807157514577491671570510486224, 9238337181571534305713126077128, 5629534965374638963959700857499⟩ :=
  extendBlock 2048 checkpoint_2124679_1994752 (by decide +kernel)

private theorem checkpoint_2124679_1998848 : block 43297879464872396318067159919399 1 initial 1998848 = ⟨25795151638871209048022393184029, 26516179186826433727388154511156, 11842592510983693915934077996231⟩ :=
  extendBlock 2048 checkpoint_2124679_1996800 (by decide +kernel)

private theorem checkpoint_2124679_2000896 : block 43297879464872396318067159919399 1 initial 2000896 = ⟨38807054758278106918908663829417, 6466651126920921222960387845021, 12976006954169304245262939854734⟩ :=
  extendBlock 2048 checkpoint_2124679_1998848 (by decide +kernel)

private theorem checkpoint_2124679_2002944 : block 43297879464872396318067159919399 1 initial 2002944 = ⟨23953903725305392287783927001704, 18627809001552346731371884790507, 153646149816347678543193027975⟩ :=
  extendBlock 2048 checkpoint_2124679_2000896 (by decide +kernel)

private theorem checkpoint_2124679_2004992 : block 43297879464872396318067159919399 1 initial 2004992 = ⟨37935123003861754700316327137205, 35547039814949366305589088893346, 29242577520865201631249603510160⟩ :=
  extendBlock 2048 checkpoint_2124679_2002944 (by decide +kernel)

private theorem checkpoint_2124679_2007040 : block 43297879464872396318067159919399 1 initial 2007040 = ⟨15568121416505108624270653587022, 12145180085396676822225667387747, 26837065944472322969690914564197⟩ :=
  extendBlock 2048 checkpoint_2124679_2004992 (by decide +kernel)

private theorem checkpoint_2124679_2009088 : block 43297879464872396318067159919399 1 initial 2009088 = ⟨16415916413530218653834633417059, 9687692786648974302612431510521, 15254359036403836608425930572296⟩ :=
  extendBlock 2048 checkpoint_2124679_2007040 (by decide +kernel)

private theorem checkpoint_2124679_2011136 : block 43297879464872396318067159919399 1 initial 2011136 = ⟨31096575611242074615734309076969, 4089393936220320691674647277560, 38307553259340944713969103461347⟩ :=
  extendBlock 2048 checkpoint_2124679_2009088 (by decide +kernel)

private theorem checkpoint_2124679_2013184 : block 43297879464872396318067159919399 1 initial 2013184 = ⟨24256699238871561293079642675048, 9644380256334929115946700766185, 12569866728475137438459558885599⟩ :=
  extendBlock 2048 checkpoint_2124679_2011136 (by decide +kernel)

private theorem checkpoint_2124679_2015232 : block 43297879464872396318067159919399 1 initial 2015232 = ⟨36975264482825175533730698846969, 4829510929609387532241210855618, 433185419512729178778417503582⟩ :=
  extendBlock 2048 checkpoint_2124679_2013184 (by decide +kernel)

private theorem checkpoint_2124679_2017280 : block 43297879464872396318067159919399 1 initial 2017280 = ⟨22758144488449146426509640484678, 42940841087462775502456189664149, 6917913811238807022456761933356⟩ :=
  extendBlock 2048 checkpoint_2124679_2015232 (by decide +kernel)

private theorem checkpoint_2124679_2019328 : block 43297879464872396318067159919399 1 initial 2019328 = ⟨40779326514380507371259070881529, 7195092507664942541798013644476, 607870099312124137231227299472⟩ :=
  extendBlock 2048 checkpoint_2124679_2017280 (by decide +kernel)

private theorem checkpoint_2124679_2021376 : block 43297879464872396318067159919399 1 initial 2021376 = ⟨30441293194098922814218396449770, 25058212238841232259780469965424, 18026158475072327110345744992847⟩ :=
  extendBlock 2048 checkpoint_2124679_2019328 (by decide +kernel)

private theorem checkpoint_2124679_2023424 : block 43297879464872396318067159919399 1 initial 2023424 = ⟨14948648848240391081028863056562, 8925292484367898146384191259618, 31017220715450770777117703295870⟩ :=
  extendBlock 2048 checkpoint_2124679_2021376 (by decide +kernel)

private theorem checkpoint_2124679_2025472 : block 43297879464872396318067159919399 1 initial 2025472 = ⟨31160301624444579132890755421378, 12099189702353403781065884422633, 40710058885499733509913110866778⟩ :=
  extendBlock 2048 checkpoint_2124679_2023424 (by decide +kernel)

private theorem checkpoint_2124679_2027520 : block 43297879464872396318067159919399 1 initial 2027520 = ⟨15170426758956127588180298821601, 18271470976674336716568167580625, 979173576706293728339989947820⟩ :=
  extendBlock 2048 checkpoint_2124679_2025472 (by decide +kernel)

private theorem checkpoint_2124679_2029568 : block 43297879464872396318067159919399 1 initial 2029568 = ⟨7481667115323816014635443171178, 34290947328473018696162873798096, 15580514782463326013013379131422⟩ :=
  extendBlock 2048 checkpoint_2124679_2027520 (by decide +kernel)

private theorem checkpoint_2124679_2031616 : block 43297879464872396318067159919399 1 initial 2031616 = ⟨40567438509932781345327748358659, 4451329474456812294855504793761, 37519688885871508651202489555223⟩ :=
  extendBlock 2048 checkpoint_2124679_2029568 (by decide +kernel)

private theorem checkpoint_2124679_2033664 : block 43297879464872396318067159919399 1 initial 2033664 = ⟨21983997961120836197451174644954, 14721847242054295745008389448440, 8235276778203767717535634025113⟩ :=
  extendBlock 2048 checkpoint_2124679_2031616 (by decide +kernel)

private theorem checkpoint_2124679_2035712 : block 43297879464872396318067159919399 1 initial 2035712 = ⟨43021235892814312326233954886361, 25054268392116445210887524430142, 41016762266830437921742079789641⟩ :=
  extendBlock 2048 checkpoint_2124679_2033664 (by decide +kernel)

private theorem checkpoint_2124679_2037760 : block 43297879464872396318067159919399 1 initial 2037760 = ⟨11533369520810759859659326481166, 22945287202898259164834985727125, 37802933554224223796976006138437⟩ :=
  extendBlock 2048 checkpoint_2124679_2035712 (by decide +kernel)

private theorem checkpoint_2124679_2039808 : block 43297879464872396318067159919399 1 initial 2039808 = ⟨21577668937407496432872339818751, 1986605123248701690280115297589, 5058423408612604916436777504834⟩ :=
  extendBlock 2048 checkpoint_2124679_2037760 (by decide +kernel)

private theorem checkpoint_2124679_2041856 : block 43297879464872396318067159919399 1 initial 2041856 = ⟨7811440392616128997979784828425, 3854555656488594388784239217294, 35205832779001485170154011672467⟩ :=
  extendBlock 2048 checkpoint_2124679_2039808 (by decide +kernel)

private theorem checkpoint_2124679_2043904 : block 43297879464872396318067159919399 1 initial 2043904 = ⟨41763202928808823281899159159301, 38842931403452816815112136381025, 20324991852773798812395392022730⟩ :=
  extendBlock 2048 checkpoint_2124679_2041856 (by decide +kernel)

private theorem checkpoint_2124679_2045952 : block 43297879464872396318067159919399 1 initial 2045952 = ⟨37577736761316546617772236016942, 176507173764906291270196076559, 26229658607717045345745935375788⟩ :=
  extendBlock 2048 checkpoint_2124679_2043904 (by decide +kernel)

private theorem checkpoint_2124679_2048000 : block 43297879464872396318067159919399 1 initial 2048000 = ⟨11152754477078774712738464091624, 5159179552057124054182028951277, 35922308203079252559322507230643⟩ :=
  extendBlock 2048 checkpoint_2124679_2045952 (by decide +kernel)

private theorem checkpoint_2124679_2050048 : block 43297879464872396318067159919399 1 initial 2050048 = ⟨6753725577761159662348286502847, 25191828827984601008932068744076, 14334825317624808784705613429816⟩ :=
  extendBlock 2048 checkpoint_2124679_2048000 (by decide +kernel)

private theorem checkpoint_2124679_2052096 : block 43297879464872396318067159919399 1 initial 2052096 = ⟨617677504107158576078595623847, 32762737730452824949914351745864, 26974831235127043333718953152117⟩ :=
  extendBlock 2048 checkpoint_2124679_2050048 (by decide +kernel)

private theorem checkpoint_2124679_2054144 : block 43297879464872396318067159919399 1 initial 2054144 = ⟨14943864994869012686502860536194, 14816536713387799044386439109657, 32259040689307302365265967756833⟩ :=
  extendBlock 2048 checkpoint_2124679_2052096 (by decide +kernel)

private theorem checkpoint_2124679_2056192 : block 43297879464872396318067159919399 1 initial 2056192 = ⟨21240105880809737845572715098519, 13660163757156609383268062816815, 35272528754748767449010001363960⟩ :=
  extendBlock 2048 checkpoint_2124679_2054144 (by decide +kernel)

private theorem checkpoint_2124679_2058240 : block 43297879464872396318067159919399 1 initial 2058240 = ⟨19248388568465571084877551828563, 34801761419492556267066157894680, 6521526416003880763211861929845⟩ :=
  extendBlock 2048 checkpoint_2124679_2056192 (by decide +kernel)

private theorem checkpoint_2124679_2060288 : block 43297879464872396318067159919399 1 initial 2060288 = ⟨15659485351884312409262495617226, 29033659127786134815736348321542, 12469418935385730453527681366048⟩ :=
  extendBlock 2048 checkpoint_2124679_2058240 (by decide +kernel)

private theorem checkpoint_2124679_2062336 : block 43297879464872396318067159919399 1 initial 2062336 = ⟨28179208258828080559502355955794, 18311508213469676549980835026614, 5664787492017512495617424683849⟩ :=
  extendBlock 2048 checkpoint_2124679_2060288 (by decide +kernel)

private theorem checkpoint_2124679_2064384 : block 43297879464872396318067159919399 1 initial 2064384 = ⟨3718909120206128432001822931564, 32631719396757105613737410578005, 40028059334220258368026761800973⟩ :=
  extendBlock 2048 checkpoint_2124679_2062336 (by decide +kernel)

private theorem checkpoint_2124679_2066432 : block 43297879464872396318067159919399 1 initial 2066432 = ⟨32331983008550543211474989836107, 28788869287380286701842031103630, 23625317615268028973887947551777⟩ :=
  extendBlock 2048 checkpoint_2124679_2064384 (by decide +kernel)

private theorem checkpoint_2124679_2068480 : block 43297879464872396318067159919399 1 initial 2068480 = ⟨34404529834806008784329927964396, 6423706047711371535085645762881, 5803149157853107713270538956971⟩ :=
  extendBlock 2048 checkpoint_2124679_2066432 (by decide +kernel)

private theorem checkpoint_2124679_2070528 : block 43297879464872396318067159919399 1 initial 2070528 = ⟨41429137868854030520553779952591, 21858125182057451669582051672631, 34963399771487737147184015055650⟩ :=
  extendBlock 2048 checkpoint_2124679_2068480 (by decide +kernel)

private theorem checkpoint_2124679_2072576 : block 43297879464872396318067159919399 1 initial 2072576 = ⟨40322068346860030902387400810614, 42851083653734913132345265620976, 19408964642658427916735270162330⟩ :=
  extendBlock 2048 checkpoint_2124679_2070528 (by decide +kernel)

private theorem checkpoint_2124679_2074624 : block 43297879464872396318067159919399 1 initial 2074624 = ⟨19153173645669165585338096639981, 34946327018703311061316823211747, 36748621752973772438353199269462⟩ :=
  extendBlock 2048 checkpoint_2124679_2072576 (by decide +kernel)

private theorem checkpoint_2124679_2076672 : block 43297879464872396318067159919399 1 initial 2076672 = ⟨21804510585883088993827506686443, 35008367836377091162854170300845, 28705870504790354545348084748085⟩ :=
  extendBlock 2048 checkpoint_2124679_2074624 (by decide +kernel)

private theorem checkpoint_2124679_2078720 : block 43297879464872396318067159919399 1 initial 2078720 = ⟨10618001420565425401474975173775, 21289174124354870042746389631763, 18069771462467874329937156643262⟩ :=
  extendBlock 2048 checkpoint_2124679_2076672 (by decide +kernel)

private theorem checkpoint_2124679_2080768 : block 43297879464872396318067159919399 1 initial 2080768 = ⟨21827776825317995835716328419732, 37384858398982120612856745168161, 30689749821649738065225233330597⟩ :=
  extendBlock 2048 checkpoint_2124679_2078720 (by decide +kernel)

private theorem checkpoint_2124679_2082816 : block 43297879464872396318067159919399 1 initial 2082816 = ⟨17047581932853479905536603780696, 23736599819277611093394425217767, 10837592497006708562462137470658⟩ :=
  extendBlock 2048 checkpoint_2124679_2080768 (by decide +kernel)

private theorem checkpoint_2124679_2084864 : block 43297879464872396318067159919399 1 initial 2084864 = ⟨17458885910438724369095530722948, 24510252461189818661746182972766, 12108344552777148831160832258723⟩ :=
  extendBlock 2048 checkpoint_2124679_2082816 (by decide +kernel)

private theorem checkpoint_2124679_2086912 : block 43297879464872396318067159919399 1 initial 2086912 = ⟨28972024728206878286676383766159, 8712131645451008783932609364370, 3458444852615199301387383438806⟩ :=
  extendBlock 2048 checkpoint_2124679_2084864 (by decide +kernel)

private theorem checkpoint_2124679_2088960 : block 43297879464872396318067159919399 1 initial 2088960 = ⟨11050333880714138272743710452389, 12988834078784140526731390137913, 32114627508677885658677943731575⟩ :=
  extendBlock 2048 checkpoint_2124679_2086912 (by decide +kernel)

private theorem checkpoint_2124679_2091008 : block 43297879464872396318067159919399 1 initial 2091008 = ⟨36203081194388454754967476907717, 12453329724301546849722986519197, 23204432031194232950844311226295⟩ :=
  extendBlock 2048 checkpoint_2124679_2088960 (by decide +kernel)

private theorem checkpoint_2124679_2093056 : block 43297879464872396318067159919399 1 initial 2093056 = ⟨33416205536760368105721770967336, 33345915830964661275519172988341, 42569866133794059649362559446998⟩ :=
  extendBlock 2048 checkpoint_2124679_2091008 (by decide +kernel)

private theorem checkpoint_2124679_2095104 : block 43297879464872396318067159919399 1 initial 2095104 = ⟨42332716563951099443569523367223, 644450626036025763798331744652, 22941792590370036977805696052859⟩ :=
  extendBlock 2048 checkpoint_2124679_2093056 (by decide +kernel)

private theorem checkpoint_2124679_2097152 : block 43297879464872396318067159919399 1 initial 2097152 = ⟨22612596045988666605470661091677, 20264009101461545805769115873316, 38421816002791417720041034683385⟩ :=
  extendBlock 2048 checkpoint_2124679_2095104 (by decide +kernel)

private theorem checkpoint_2124679_2099200 : block 43297879464872396318067159919399 1 initial 2099200 = ⟨14261424664084128283437533319936, 31599615185120322029424820195484, 26689394996533143643126269071258⟩ :=
  extendBlock 2048 checkpoint_2124679_2097152 (by decide +kernel)

private theorem checkpoint_2124679_2101248 : block 43297879464872396318067159919399 1 initial 2101248 = ⟨30530591912082637134169924438771, 35481551360158629654796694635797, 24657660963090764935219299916282⟩ :=
  extendBlock 2048 checkpoint_2124679_2099200 (by decide +kernel)

private theorem checkpoint_2124679_2103296 : block 43297879464872396318067159919399 1 initial 2103296 = ⟨17342075201711079775322495459782, 19809008087676968624535362697098, 8459256355782305499934572120678⟩ :=
  extendBlock 2048 checkpoint_2124679_2101248 (by decide +kernel)

private theorem checkpoint_2124679_2105344 : block 43297879464872396318067159919399 1 initial 2105344 = ⟨34497481186375610015780231877863, 36575412276086594072983752065862, 30682892475853461491625536255400⟩ :=
  extendBlock 2048 checkpoint_2124679_2103296 (by decide +kernel)

private theorem checkpoint_2124679_2107392 : block 43297879464872396318067159919399 1 initial 2107392 = ⟨901543937884202524109234608644, 5868139351844845097998483513882, 32893567879225336750931625200020⟩ :=
  extendBlock 2048 checkpoint_2124679_2105344 (by decide +kernel)

private theorem checkpoint_2124679_2109440 : block 43297879464872396318067159919399 1 initial 2109440 = ⟨4034892506162495876228371688699, 7272497703316292303427112991329, 13559343192085363879759956091557⟩ :=
  extendBlock 2048 checkpoint_2124679_2107392 (by decide +kernel)

private theorem checkpoint_2124679_2111488 : block 43297879464872396318067159919399 1 initial 2111488 = ⟨37860105656884249514771807295839, 31097840400022059499473149665164, 29888451819127266221190763524941⟩ :=
  extendBlock 2048 checkpoint_2124679_2109440 (by decide +kernel)

private theorem checkpoint_2124679_2113536 : block 43297879464872396318067159919399 1 initial 2113536 = ⟨30672952081279591350843063475624, 37788883730601711376320965389423, 25678902747359455407888365962877⟩ :=
  extendBlock 2048 checkpoint_2124679_2111488 (by decide +kernel)

private theorem checkpoint_2124679_2115584 : block 43297879464872396318067159919399 1 initial 2115584 = ⟨5782663416473082496740971423144, 683519889819088057689900860416, 19559201115206164726724075146532⟩ :=
  extendBlock 2048 checkpoint_2124679_2113536 (by decide +kernel)

private theorem checkpoint_2124679_2117632 : block 43297879464872396318067159919399 1 initial 2117632 = ⟨19855369969674003765554111347083, 14680483050005238290761554014507, 32634492458908238685705587743516⟩ :=
  extendBlock 2048 checkpoint_2124679_2115584 (by decide +kernel)

private theorem checkpoint_2124679_2119680 : block 43297879464872396318067159919399 1 initial 2119680 = ⟨16313328293835366924497995984554, 9219294248817365006398827334853, 12359549038528750209657514439653⟩ :=
  extendBlock 2048 checkpoint_2124679_2117632 (by decide +kernel)

private theorem checkpoint_2124679_2121728 : block 43297879464872396318067159919399 1 initial 2121728 = ⟨33934783181511115781723600021080, 33024065424802509957520173240194, 24583473240949695495261389186526⟩ :=
  extendBlock 2048 checkpoint_2124679_2119680 (by decide +kernel)

private theorem checkpoint_2124679_2123776 : block 43297879464872396318067159919399 1 initial 2123776 = ⟨25448724070847173793738313257468, 28567351655523936144625643941042, 14740306466066108001764451555412⟩ :=
  extendBlock 2048 checkpoint_2124679_2121728 (by decide +kernel)

private theorem checkpoint_2124679_2124678 : block 43297879464872396318067159919399 1 initial 2124678 = ⟨24620674631675752683628330993976, 9845684504022433818918840150699, 34624923529448779841325803558127⟩ :=
  extendBlock 902 checkpoint_2124679_2123776 (by decide +kernel)

theorem computed_2124679 : digitTest 2124679 920467 (block (2124679^5) 1 initial (2124679-1)) :=
  digit_of_checkpoint checkpoint_2124679_2124678 (by decide +kernel)

end A332786Tower

namespace A332786Tower
open A332786Lift OMA.S_oeis_a332786

theorem depth_three_of_digit {p c : ℕ} [hp : Fact p.Prime] (hc : ¬ p ∣ c)
    (test : digitTest p c (block (p^5) 1 initial (p-1))) :
    raw p ≠ 0 ∧ padicValRat p (raw p) = 3 := by
  have pn : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
  have cn : c ≠ 0 := fun h => hc (h ▸ dvd_zero p)
  have vn : (c:ℚ)*(p:ℚ)^4 ≠ 0 := mul_ne_zero (by exact_mod_cast cn) (pow_ne_zero _ pn)
  have val : padicValRat p ((c:ℚ)*(p:ℚ)^4)=4 := by
    rw [padicValRat.mul (by exact_mod_cast cn) (pow_ne_zero _ pn),padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hc,padicValRat.pow,padicValRat.self hp.out.one_lt]
    norm_num
  have d := digit_sound hp.out test
  have low : Deep p 4 ((p:ℚ)*raw p) := by
    simpa only [sub_add_cancel] using (d.weaken (by decide : (4:ℤ) ≤ 5)).add (Or.inr val.ge)
  have high : ¬ Deep p 5 ((p:ℚ)*raw p) := by
    intro v
    have non := v.sub d
    rw [sub_sub_cancel] at non
    have := non.resolve_left vn
    omega
  have rn : raw p ≠ 0 := fun h => high (Or.inl (by simp [h]))
  have bn := mul_ne_zero pn rn
  have a := low.resolve_left bn
  have b : ¬ 5 ≤ padicValRat p ((p:ℚ)*raw p) := fun h => high (Or.inr h)
  rw [padicValRat.mul pn rn,padicValRat.self hp.out.one_lt] at a b
  exact ⟨rn,by omega⟩

theorem exceptional_tower {p c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hc : ¬p ∣ c)
    (test : digitTest p c (block (p^5) 1 initial (p-1))) :
    (∀ e : ℕ, 1 ≤ e → padicValRat p (raw (p^e)) = 4-(e:ℤ)) ∧
    ∀ e : ℕ, 2 ≤ e → ¬ ((p^e:ℕ):ℤ)^2 ∣ a (p^e) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨nz,v⟩ := depth_three_of_digit hc test
  constructor
  · intro e he
    have h := (exact_tower h5 he nz (by omega)).2
    omega
  · intro e he pass
    have f := (square_iff_fifth h5).mp (square_of_power h5 he pass)
    have h := (scale_test (e:=0) hp (by decide : 0<5) (raw p)).mp f
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_add] at h
    have := h.resolve_left nz
    omega

def ExceptionalConclusion (p : ℕ) : Prop :=
  (∀ e : ℕ, 1 ≤ e → padicValRat p (raw (p^e)) = 4-(e:ℤ)) ∧
  ∀ e : ℕ, 2 ≤ e → ¬ ((p^e:ℕ):ℤ)^2 ∣ a (p^e)

theorem exceptional_7 : ExceptionalConclusion 7 := @exceptional_tower 7 1 (by decide) (by decide) (by decide) computed_7
theorem exceptional_16843 : ExceptionalConclusion 16843 := @exceptional_tower 16843 808 (by norm_num1) (by decide) (by decide) computed_16843
theorem exceptional_2124679 : ExceptionalConclusion 2124679 := @exceptional_tower 2124679 920467 (by norm_num1) (by decide) (by decide) computed_2124679

end A332786Tower

#print axioms A332786Tower.block_correct
#print axioms A332786Tower.digit_sound
#print axioms A332786Tower.tower_mod_six
#print axioms A332786Tower.square_iff_fifth
#print axioms A332786Tower.square_of_power
#print axioms A332786Tower.exact_tower
#print axioms A332786Tower.depth_three_of_digit
#print axioms A332786Tower.exceptional_tower
#print axioms A332786Tower.exceptional_7
#print axioms A332786Tower.exceptional_16843
#print axioms A332786Tower.exceptional_2124679
