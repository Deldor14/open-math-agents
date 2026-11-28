import Mathlib

noncomputable section
open MeasureTheory AddCircle
namespace Erdos142CircleTrial
abbrev T := AddCircle (1 : ℝ)
abbrev haar : Measure T := AddCircle.haarAddCircle
abbrev char (n : ℤ) (x : T) : ℂ := fourier n x

private theorem char_avg (n : ℤ) :
    ∫ x : T, char n x ∂haar = if n=0 then 1 else 0 := by
  split_ifs with h
  · subst n
    simp [char]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := haar)
      (fourier_add_half_inv_index h (by norm_num : (0:ℝ)<1))

private theorem char_points (n : ℤ) (x y : T) : char n (x+y) = char n x * char n y := by
  simp [char, AddCircle.toCircle_add]

private theorem char_times (n j : ℤ) (d : T) : char n (j • d) = char (n*j) d := by
  simp only [char, fourier_apply, mul_smul]

abbrev Mode := ℚ × ℤ × ℤ
def eval (l : List Mode) (x d : T) : ℂ :=
  (l.map (fun m => (m.1 : ℂ) * char m.2.1 x * char m.2.2 d)).sum
def constTerm (l : List Mode) : ℚ :=
  (l.map (fun m => if m.2.1=0 ∧ m.2.2=0 then m.1 else 0)).sum
def addMode (m n : Mode) : Mode := (m.1*n.1, m.2.1+n.2.1, m.2.2+n.2.2)
def prod (l k : List Mode) : List Mode := l.flatMap (fun m => k.map (addMode m))

private theorem eval_cons (m : Mode) (l : List Mode) (x d : T) :
    eval (m::l) x d = (m.1:ℂ)*char m.2.1 x*char m.2.2 d + eval l x d := by
  simp [eval]
private theorem eval_shift (m : Mode) (k : List Mode) (x d : T) :
    eval (k.map (addMode m)) x d = ((m.1:ℂ)*char m.2.1 x*char m.2.2 d)*eval k x d := by
  induction k with
  | nil => simp [eval]
  | cons n ns ih =>
    simp only [List.map_cons, eval_cons, ih, addMode, Rat.cast_mul]
    simp only [char, fourier_add]
    ring

private theorem eval_append (l k : List Mode) (x d : T) :
    eval (l++k) x d = eval l x d + eval k x d := by simp [eval]

theorem eval_prod (l k : List Mode) (x d : T) :
    eval (prod l k) x d = eval l x d * eval k x d := by
  induction l with
  | nil => simp [prod, eval]
  | cons m ms ih =>
    change eval ((k.map (addMode m)) ++ prod ms k) x d = _
    rw [eval_append, eval_shift, ih, eval_cons, add_mul]

private theorem inner_formula (l : List Mode) (x : T) :
    ∫ d, eval l x d ∂haar =
      (l.map (fun m => if m.2.2=0 then (m.1:ℂ)*char m.2.1 x else 0)).sum := by
  induction l with
  | nil => simp [eval]
  | cons m ms ih =>
    simp only [eval_cons, List.map_cons, List.sum_cons]
    rw [integral_add, integral_const_mul, char_avg, ih]
    · split_ifs <;> simp
    · exact ((continuous_const.mul (fourier m.2.2).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      unfold eval
      fun_prop

theorem integral_eval (l : List Mode) :
    ∫ x, (∫ d, eval l x d ∂haar) ∂haar = (constTerm l : ℂ) := by
  simp_rw [inner_formula]
  induction l with
  | nil => simp [constTerm]
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, constTerm, Rat.cast_add] at ih ⊢
    rw [integral_add]
    · rw [ih]
      by_cases h : m.2.2=0
      · simp only [h, if_true, and_true, integral_const_mul, char_avg]
        split_ifs <;> simp
      · simp [h]
    · by_cases h : m.2.2=0
      · simp only [h, if_true]
        exact (continuous_const.mul (fourier m.2.1).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · simp [h]
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      clear ih
      induction ms with
      | nil => exact continuous_const
      | cons a as hi =>
        simp only [List.map_cons, List.sum_cons]
        apply Continuous.add _ hi
        split_ifs
        · exact continuous_const.mul (fourier a.2.1).continuous
        · exact continuous_const

abbrev Coeff := ℚ × ℤ
def line (l : List Coeff) (j : ℤ) : List Mode := l.map (fun m => (m.1,m.2,m.2*j))
def value (l : List Coeff) (x : T) : ℂ := (l.map (fun m => (m.1:ℂ)*char m.2 x)).sum
private theorem eval_line (l : List Coeff) (j : ℤ) (x d : T) :
    eval (line l j) x d = value l (x + j • d) := by
  induction l with
  | nil => simp [line, eval, value]
  | cons m ms ih =>
    change eval ((m.1,m.2,m.2*j)::line ms j) x d = _
    rw [eval_cons, ih]
    simp only [value, List.map_cons, List.sum_cons, char_points, char_times, mul_assoc]

def coefficients : List Coeff := [(1,0),(3/10,1),(3/10,-1),(-1/5,2),(-1/5,-2)]
def trial (x : T) : ℝ := 1 + (3/5)*(char 1 x).re - (2/5)*(char 2 x).re

private theorem value_trial (x : T) : value coefficients x = (trial x : ℂ) := by
  simp only [value, coefficients, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    trial, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.re_eq_add_conj, char, fourier_zero,
    fourier_neg, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg]
  ring

theorem trial_nonneg (x : T) : 0 ≤ trial x := by
  have hn (n : ℤ) : |(char n x).re| ≤ 1 := by
    have h := Complex.abs_re_le_norm (char n x)
    simpa only [char, fourier_apply, Circle.norm_coe] using h
  have h₁ := (abs_le.mp (hn 1)).1
  have h₂ := (abs_le.mp (hn 2)).2
  unfold trial
  linarith

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem trial_moments :
    (∫ x, trial x ∂haar) = 1 ∧ (∫ x, trial x^3 ∂haar) = 209/125 ∧
      (∫ x, (∫ d, trial x * trial (x+d) * trial (x+d+d) ∂haar) ∂haar) = 241/250 := by
  let z := line coefficients 0
  let o := line coefficients 1
  let t := line coefficients 2
  have mass := integral_eval z
  have cube := integral_eval (prod (prod z z) z)
  have corr := integral_eval (prod (prod z o) t)
  have m : constTerm z = 1 := by decide +kernel
  have j : constTerm (prod (prod z z) z) = 209/125 := by decide +kernel
  have l : constTerm (prod (prod z o) t) = 241/250 := by decide +kernel
  rw [m] at mass
  rw [j] at cube
  rw [l] at corr
  simp only [z, o, t, eval_prod, eval_line, value_trial, zero_smul, one_smul,
    add_zero, two_zsmul, ← Complex.ofReal_mul, integral_complex_ofReal] at mass cube corr
  norm_num at mass cube corr
  have realCube := congrArg Complex.re cube
  have realCorr := congrArg Complex.re corr
  norm_num at realCube realCorr
  refine ⟨mass, ?_, ?_⟩
  · simpa only [pow_succ, pow_zero, one_mul] using realCube
  · simpa only [add_assoc] using realCorr

/-- A continuous nonnegative probability density on the ordinary circle beats the
constant density at every real penalty above 56/3. -/
theorem strict_circle_trial (N : ℝ) (h : 56/3 < N) :
    ∃ f : T → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x ∂haar)=1 ∧
      (∫ x, f x^3 ∂haar)+N*(∫ x, (∫ d, f x*f (x+d)*f (x+d+d) ∂haar) ∂haar) < 1+N := by
  obtain ⟨hm,hj,hl⟩ := trial_moments
  refine ⟨trial, ?_, trial_nonneg, hm, ?_⟩
  · unfold trial char
    fun_prop
  · rw [hj,hl]
    linarith

end Erdos142CircleTrial

#print axioms Erdos142CircleTrial.integral_eval
#print axioms Erdos142CircleTrial.trial_moments
#print axioms Erdos142CircleTrial.strict_circle_trial
