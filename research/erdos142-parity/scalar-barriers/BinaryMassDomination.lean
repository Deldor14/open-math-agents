import Mathlib

/-! Domination of the five one-digit defect masses for a biased binary digit.
After reflection the smaller binary probability is p. The auxiliary distribution
is the difference of two independent ternary digits of weights (t, 1-2t, t).
The absolute values one and two have the same auxiliary mass for both signs;
the right sides in these comparisons take the smaller binary mass of the two.
-/

namespace Erdos142BinaryMass

structure Domination (p t k : ℝ) : Prop where
  zero : k * (1 - 4*t + 6*t^2) ≤ 1 - 3*p + 3*p^2
  one : k * (2*t*(1 - 2*t)) ≤ 2*p^2*(1-p)
  two : k * t^2 ≤ p^2*(1-p)

/-- A homogeneous polynomial with nonnegative integer coefficients.
The list entries include the binomial coefficients of the Bernstein basis. -/
private def bern : List ℕ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, x, y => c * y^cs.length + x * bern cs x y

private theorem bern_nonneg (cs : List ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bern cs x y := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg hy _)) (mul_nonneg hx ih)

theorem three_fifths {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2) :
    Domination p ((3 / 2)*p^2) (3 / 5) := by
  have h0 : 0 ≤ 1-3*p+3*p^2 - (3 / 5)*(1-4*((3 / 2)*p^2)+6*((3 / 2)*p^2)^2) := by
    rcases le_total p (1 / 4) with h | h
    ·
      have hcert := bern_nonneg [1024, 2176, 1440, 448, 79] (x := (4 * (p - 0))) (y := (4 * ((1 / 4) - p))) (by linarith) (by linarith)
      norm_num [bern] at hcert
      ring_nf at hcert ⊢
      linarith only [hcert]
    ·
      have hcert := bern_nonneg [79, 184, 648, 736, 112] (x := (4 * (p - (1 / 4)))) (y := (4 * ((1 / 2) - p))) (by linarith) (by linarith)
      norm_num [bern] at hcert
      ring_nf at hcert ⊢
      linarith only [hcert]
  have h1 : 0 ≤ 1-p - (3 / 5)*(3 / 2)*(1-2*((3 / 2)*p^2)) := by
    rcases le_total p (1 / 4) with h | h
    ·
      rcases le_total p (1 / 8) with h | h
      ·
        have hcert := bern_nonneg [64, 48, 11] (x := (8 * (p - 0))) (y := (8 * ((1 / 8) - p))) (by linarith) (by linarith)
        norm_num [bern] at hcert
        ring_nf at hcert ⊢
        linarith only [hcert]
      ·
        rcases le_total p (3 / 16) with h | h
        ·
          have hcert := bern_nonneg [44, 36, 19] (x := (16 * (p - (1 / 8)))) (y := (16 * ((3 / 16) - p))) (by linarith) (by linarith)
          norm_num [bern] at hcert
          ring_nf at hcert ⊢
          linarith only [hcert]
        ·
          have hcert := bern_nonneg [19, 40, 48] (x := (16 * (p - (3 / 16)))) (y := (16 * ((1 / 4) - p))) (by linarith) (by linarith)
          norm_num [bern] at hcert
          ring_nf at hcert ⊢
          linarith only [hcert]
    ·
      have hcert := bern_nonneg [3, 20, 44] (x := (4 * (p - (1 / 4)))) (y := (4 * ((1 / 2) - p))) (by linarith) (by linarith)
      norm_num [bern] at hcert
      ring_nf at hcert ⊢
      linarith only [hcert]
  have h2 : 0 ≤ 1-p - (3 / 5)*(3 / 2)^2*p^2 := by
    have hcert := bern_nonneg [80, 120, 13] (x := (2 * (p - 0))) (y := (2 * ((1 / 2) - p))) (by linarith) (by linarith)
    norm_num [bern] at hcert
    ring_nf at hcert ⊢
    linarith only [hcert]
  constructor
  · linarith only [h0]
  · nlinarith only [mul_nonneg (sq_nonneg p) h1]
  · nlinarith only [mul_nonneg (sq_nonneg p) h2]

theorem nineteen_thirtieths {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2) :
    Domination p (((5 + 3*p) / 4)*p^2) (19 / 30) := by
  have h0 : 0 ≤ 1-3*p+3*p^2 - (19 / 30)*(1-4*(((5 + 3*p) / 4)*p^2)+6*(((5 + 3*p) / 4)*p^2)^2) := by
    rcases le_total p (1 / 4) with h | h
    ·
      have hcert := bern_nonneg [360448, 1425408, 2099200, 1380864, 371952, 26920, 1079] (x := (4 * (p - 0))) (y := (4 * ((1 / 4) - p))) (by linarith) (by linarith)
      norm_num [bern] at hcert
      ring_nf at hcert ⊢
      linarith only [hcert]
    ·
      rcases le_total p (3 / 8) with h | h
      ·
        rcases le_total p (5 / 16) with h | h
        ·
          have hcert := bern_nonneg [4419584, 5580800, 26515712, 129643264, 218314640, 152336168, 38309783] (x := (16 * (p - (1 / 4)))) (y := (16 * ((5 / 16) - p))) (by linarith) (by linarith)
          norm_num [bern] at hcert
          ring_nf at hcert ⊢
          linarith only [hcert]
        ·
          have hcert := bern_nonneg [38309783, 307381228, 993539940, 1652992416, 1495661968, 699416256, 132277696] (x := (16 * (p - (5 / 16)))) (y := (16 * ((3 / 8) - p))) (by linarith) (by linarith)
          norm_num [bern] at hcert
          ring_nf at hcert ⊢
          linarith only [hcert]
      ·
        have hcert := bern_nonneg [2066839, 15346344, 44650768, 64107264, 46512384, 14952448, 1175552] (x := (8 * (p - (3 / 8)))) (y := (8 * ((1 / 2) - p))) (by linarith) (by linarith)
        norm_num [bern] at hcert
        ring_nf at hcert ⊢
        linarith only [hcert]
  have h1 : 0 ≤ 1-p - (19 / 30)*((5 + 3*p) / 4)*(1-2*(((5 + 3*p) / 4)*p^2)) := by
    rcases le_total p (1 / 4) with h | h
    ·
      have hcert := bern_nonneg [12800, 28544, 16432, 712, 195] (x := (4 * (p - 0))) (y := (4 * ((1 / 4) - p))) (by linarith) (by linarith)
      norm_num [bern] at hcert
      ring_nf at hcert ⊢
      linarith only [hcert]
    ·
      have hcert := bern_nonneg [195, 848, 16840, 34880, 18864] (x := (4 * (p - (1 / 4)))) (y := (4 * ((1 / 2) - p))) (by linarith) (by linarith)
      norm_num [bern] at hcert
      ring_nf at hcert ⊢
      linarith only [hcert]
  have h2 : 0 ≤ 1-p - (19 / 30)*((5 + 3*p) / 4)^2*p^2 := by
    have hcert := bern_nonneg [7680, 26880, 32660, 14260, 629] (x := (2 * (p - 0))) (y := (2 * ((1 / 2) - p))) (by linarith) (by linarith)
    norm_num [bern] at hcert
    ring_nf at hcert ⊢
    linarith only [hcert]
  constructor
  · linarith only [h0]
  · nlinarith only [mul_nonneg (sq_nonneg p) h1]
  · nlinarith only [mul_nonneg (sq_nonneg p) h2]

/-- Uniform ternary digits improve the comparison for balanced binary digits. -/
theorem three_quarters {p : ℝ} (hl : 3/8 ≤ p) (hu : p ≤ 1/2) :
    Domination p (1/3) (3/4) := by
  have hmass : 1/12 ≤ p^2*(1-p) := by
    have hdiff : 0 ≤ (p-3/8)*(p*(1-p-3/8) + (3/8)*(1-3/8)) := by
      apply mul_nonneg (by linarith)
      have hprod := mul_nonneg (by linarith : 0 ≤ p) (by linarith : 0 ≤ 1-p-3/8)
      linarith
    nlinarith only [hdiff]
  constructor
  · nlinarith only [sq_nonneg (p-1/2)]
  · nlinarith only [hmass]
  · nlinarith only [hmass]

#print axioms three_fifths
#print axioms nineteen_thirtieths
#print axioms three_quarters

/-- A mixture of an atom at zero and a uniform ternary difference retains
more mass than a single ternary law. The two mixture coefficients are
`a - 3*v` and `9*v`. Its masses at zero, each sign of one, and each
sign of two are respectively `a`, `2*v`, and `v`. -/
theorem mixture_mass {p : ℝ} (hu : p ≤ 1/2) :
    let a := 1 - 3*p + 3*p^2
    let u := p^2*(1-p)
    let v := min u (a/3)
    0 ≤ a-3*v ∧ 0 ≤ 9*v ∧ v ≤ u ∧ 1-Real.sqrt 3/6 ≤ a+6*v := by
  dsimp only
  let a := 1 - 3*p + 3*p^2
  let u := p^2*(1-p)
  change 0 ≤ a-3*min u (a/3) ∧ 0 ≤ 9*min u (a/3) ∧ min u (a/3) ≤ u ∧ _
  have ha : 1/4 ≤ a := by dsimp [a]; nlinarith only [sq_nonneg (p-1/2)]
  have hu₀ : 0 ≤ u := mul_nonneg (sq_nonneg p) (by linarith)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs₀ := Real.sqrt_nonneg (3:ℝ)
  have hslow : 3/2 ≤ Real.sqrt 3 := by nlinarith
  let r := (3-Real.sqrt 3)/6
  have hcrit : -3+18*r-18*r^2 = 0 := by dsimp [r]; nlinarith only [hs]
  have hcub : Real.sqrt 3 ^ 3 = 3*Real.sqrt 3 := by rw [pow_succ, hs]
  have hvalue : 1-3*r+9*r^2-6*r^3 = 1-Real.sqrt 3/6 := by
    dsimp [r]; nlinarith only [hs, hcub]
  have hcoeff : 0 ≤ 9-12*r-6*p := by dsimp [r]; linarith
  have hpos := mul_nonneg (sq_nonneg (p-r)) hcoeff
  have hid : 1-3*p+9*p^2-6*p^3 =
      1-3*r+9*r^2-6*r^3+(p-r)*(-3+18*r-18*r^2)+(p-r)^2*(9-12*r-6*p) := by ring
  rw [hcrit, hvalue] at hid
  refine ⟨by linarith only [min_le_right u (a/3)], ?_, min_le_left _ _, ?_⟩
  · have hm := le_min hu₀ (by linarith : 0 ≤ a/3)
    linarith
  · change 1-Real.sqrt 3/6 ≤ a+6*min u (a/3)
    rcases le_total u (a/3) with h | h
    · rw [min_eq_left h]
      dsimp [a,u]
      nlinarith only [hid,hpos]
    · rw [min_eq_right h]
      linarith only [ha,hslow]

#print axioms mixture_mass

end Erdos142BinaryMass
