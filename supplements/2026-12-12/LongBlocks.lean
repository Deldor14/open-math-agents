import CoverMechanism

namespace CoverCRT
open Finset Nat Filter
open SmoothWindow (H hs Hpos)

private theorem modsize {u a b : ℝ} (up : 1 < u) (ap : 0 < a) (al : a < 1)
    (bp : 1 < b) (M r : ℕ) (pm : 0 < M)
    (bound : M ≤ (⌊u^a⌋₊.factorial^4)^2 * ⌊u^b⌋₊^r) :
    Real.log M ≤ 8*u^a*Real.log u + (r:ℝ)*(b*Real.log u) := by
  let N := ⌊u^a⌋₊
  let Z := ⌊u^b⌋₊
  have pos : 0 < u := by linarith
  have lp := Real.log_pos up
  have np : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow up.le ap.le)
  have zp : 0 < Z := Nat.floor_pos.mpr (Real.one_le_rpow up.le (by linarith))
  have small : (N:ℝ) ≤ u^a := Nat.floor_le (by positivity)
  have top : (N:ℝ) ≤ u :=
    small.trans (by simpa using Real.rpow_le_rpow_of_exponent_le up.le al.le)
  have z : Real.log Z ≤ b*Real.log u := by
    rw [← Real.log_rpow pos]
    exact Real.log_le_log (by positivity) (Nat.floor_le (by positivity))
  have fac : Real.log N.factorial ≤ u^a*Real.log u := by
    have le : (N.factorial:ℝ) ≤ u^N := by
      exact (show (N.factorial:ℝ) ≤ (N:ℝ)^N by exact_mod_cast Nat.factorial_le_pow N).trans
        (pow_le_pow_left₀ (by positivity) top _)
    have h := Real.log_le_log (show (0:ℝ)<N.factorial by exact_mod_cast factorial_pos N) le
    rw [Real.log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right small lp.le)
  have ok : (M:ℝ) ≤ ((N.factorial:ℝ)^4)^2*(Z:ℝ)^r := by exact_mod_cast bound
  have fp := factorial_pos N
  apply (Real.log_le_log (by positivity) ok).trans
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  norm_num
  linarith only [fac,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg r)]

theorem coverLength {c : ℝ} (cp : 0 < c) (lt : c < 65/48) :
    ∀ᶠ X : ℕ in atTop, ∀ (D : Finset ℕ), (D.card:ℝ) ≤ c*Real.log X →
      ∀ y : ℕ, ∃ n : ℕ, y < n ∧ n ≤ y+X ∧ ∀ x ∈ D, ¬ (n+x).Prime := by
  obtain ⟨d,cd,dh⟩ := exists_between lt
  have dp := cp.trans cd
  obtain ⟨a,da,al⟩ := exists_between (show d/(65/48) < (1:ℝ) from
    (div_lt_one (by norm_num)).mpr dh)
  have ap : 0 < a := lt_trans (by positivity) da
  have ad : d < 65/48*a := by linarith only [(div_lt_iff₀ (by norm_num : (0:ℝ)<65/48)).mp da]
  obtain ⟨b,bp,bd⟩ := exists_between ((one_lt_div cp).mpr cd)
  have bc := (lt_div_iff₀ cp).mp bd
  have ep : 0 < 1-b*c/d := sub_pos.mpr ((div_lt_one dp).mpr bc)
  have tend : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually (eventually_gt_atTop 1),tend.eventually (reserve bp cp),
    tend.eventually (initial al ep),tend.eventually (harmonicCost ap ad),eventually_ge_atTop 2]
    with X big many first cost xp
  intro D sz y
  let u := Real.log X
  let N := ⌊u^a⌋₊
  let Z := ⌊u^b⌋₊
  have up : 1 < u := big
  have pos : 0 < u := by linarith
  have np : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow up.le ap.le)
  have top : (N:ℝ) ≤ u := (Nat.floor_le (show 0 ≤ u^a by positivity)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le up.le al.le)
  have enough : N+D.card ≤ Z.primeCounting := by
    have step : (N:ℝ)+(D.card:ℝ) ≤ (1+c)*u := by
      change (D.card:ℝ) ≤ c*u at sz
      linarith only [top,sz]
    have e : (N:ℝ)+(D.card:ℝ) ≤ (Z.primeCounting:ℝ) := step.trans many
    exact_mod_cast e
  obtain ⟨a₀,M,r,pm,bound,rem,good⟩ := cover D N Z np enough
  apply witness D y X a₀ M pm _ good
  have upper := modsize (a:=a) (b:=b) up ap al bp M r pm bound
  have second : (r:ℝ)*(b*Real.log u) ≤ b*c/d*u := by
    have small : d*Real.log u*(r:ℝ) ≤ c*u :=
      ((mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg r)).trans rem).trans sz
    rw [div_mul_eq_mul_div,le_div_iff₀ dp]
    linarith only [mul_le_mul_of_nonneg_left small (show 0 ≤ b by linarith)]
  have log : Real.log ((3:ℝ)*M) ≤ Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    change Real.log 3 + Real.log M ≤ u
    change Real.log 3 + 8*u^a*Real.log u ≤ (1-b*c/d)*u at first
    linarith only [first,upper,second]
  have e := (Real.log_le_log_iff (by positivity) (by positivity)).mp log
  exact_mod_cast e

theorem longBlocks {c : ℝ} (cp : 0 < c) (lt : c < 65/48) :
    ∀ᶠ X : ℕ in atTop, ∀ b K L : ℕ, (K:ℝ)*L ≤ c*Real.log X →
      ∃ n : ℕ, b < n ∧ n ≤ b+X ∧ ∀ h < L, ∀ k, 1 ≤ k → k ≤ K →
        ¬ (n+h+SafeWindows.S k).Prime := by
  filter_upwards [coverLength cp lt] with X result
  intro b K L cap
  let D := (Icc 1 K ×ˢ range L).image (fun x => x.2+SafeWindows.S x.1)
  have bd : D.card ≤ K*L := by
    apply card_image_le.trans
    simp
  obtain ⟨n,lo,hi,no⟩ := result D ((show (D.card:ℝ) ≤ (K:ℝ)*L by exact_mod_cast bd).trans cap) b
  refine ⟨n,lo,hi,?_⟩
  intro h hh k lk uk
  rw [add_assoc]
  exact no _ (mem_image.mpr ⟨(k,h),mem_product.mpr ⟨mem_Icc.mpr ⟨lk,uk⟩,mem_range.mpr hh⟩,rfl⟩)

end CoverCRT
#print axioms CoverCRT.coverLength
#print axioms CoverCRT.longBlocks
