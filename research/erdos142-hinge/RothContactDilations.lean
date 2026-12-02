import RothContactFlatWindows
import ScaleSteps
import TunedRoth
import Mathlib.NumberTheory.Real.GoldenRatio

open Finset Erdos142DyadicContactGaps Erdos142ContactFlatWindows
namespace Erdos142ContactDilations

theorem charge_half {M : ℕ} (rank : 1 ≤ rothNumberNat M) (small : 4*rothNumberNat M ≤ M) :
    (M:ℝ) ≤ 2*charge (1/16) M*rothNumberNat M := by
  let r : ℝ := rothNumberNat M
  have hr : 1≤r := by dsimp [r]; exact_mod_cast rank
  have sr : 4*r ≤ M := by dsimp [r]; exact_mod_cast small
  have pos : 0 < (r+1/16)^2 := sq_pos_of_pos (by linarith)
  have sq := mul_self_le_mul_self (show (0:ℝ)≤r+1/16 by linarith)
    (show r+1/16 ≤ (17/16:ℝ)*r by linarith)
  have cmp : (3/4:ℝ)*M*(r+1/16)^2 ≤ M*(1-1/16)*r*r := by
    nlinarith only [mul_le_mul_of_nonneg_left sq (show 0≤(3/4:ℝ)*M by positivity),
      mul_nonneg (Nat.cast_nonneg M (α:=ℝ)) (sq_nonneg r)]
  have frac : (3/4:ℝ)*M ≤ M*(1-1/16)*r/(r+1/16)^2*r := by
    rw [div_mul_eq_mul_div (M*(1-1/16)*r) _ r]
    exact (le_div_iff₀ pos).mpr cmp
  change (M:ℝ) ≤ 2*((M:ℝ)*(1-1/16)*r/(r+1/16)^2-1)*r
  linarith only [frac,sr]

/-- Every actual endpoint rank gain transfers to a uniform certified count.
L is the cost of magnifying any window rank by a factor of at least 2q. -/
theorem transfer {M B q L : ℕ} (hm : 0<M) (mb : M≤B) (hq : 0<q)
    (rank : 1 ≤ rothNumberNat M) (small : 4*rothNumberNat M≤M)
    (gain : (q+1)*rothNumberNat M ≤ q*rothNumberNat B)
    (amp : ∀ t, 2*q*rothNumberNat t ≤ rothNumberNat (L*t)) :
    M ≤ max L (4*q)*certified (1/16) M B := by
  let C := certified (1/16) M B
  by_cases long : M ≤ L*C
  · exact long.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have short := (amp C).trans (rothNumberNat.mono (by omega : L*C≤M))
  have gain' : ((q:ℝ)+1)*rothNumberNat M ≤ q*rothNumberNat B := by exact_mod_cast gain
  have short' : 2*(q:ℝ)*rothNumberNat C ≤ rothNumberNat M := by exact_mod_cast short
  have hr : (0:ℝ)<rothNumberNat M := by exact_mod_cast (show 0<rothNumberNat M by omega)
  have half := charge_half rank small
  have pos : 0 ≤ charge (1/16) M := by
    by_contra! neg
    nlinarith only [half,mul_neg_of_neg_of_pos neg hr,Nat.cast_nonneg M (α:=ℝ)]
  have cost := inverse_rank (a:=1/16) (by norm_num) hm mb pos
  change charge (1/16) M * ((rothNumberNat B:ℝ)-rothNumberNat M-rothNumberNat C) ≤ C at cost
  have diff : (rothNumberNat M:ℝ) ≤ 2*q*((rothNumberNat B:ℝ)-rothNumberNat M-rothNumberNat C) := by
    linarith only [gain',short']
  have mul := mul_le_mul_of_nonneg_left diff pos
  have up := mul_le_mul_of_nonneg_left cost (show (0:ℝ)≤2*q by positivity)
  have ans : (M:ℝ) ≤ 4*q*C := by nlinarith only [half,mul,up]
  have nat : M ≤ (4*q)*C := by exact_mod_cast ans
  exact nat.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem ternary (k t : ℕ) : 2^k*rothNumberNat t ≤ rothNumberNat (3^k*t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let u := 3^k*t
    have grow : 2*rothNumberNat u ≤ rothNumberNat (3*u) := by
      by_cases h : u=0
      · simp [h]
      · have g := Erdos142Growth.glue u u (3*u) (by omega) le_rfl (by omega)
        omega
    rw [pow_succ,pow_succ]
    simpa [u,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (Nat.mul_le_mul_left 2 ih).trans grow

/-- All input residues, with downward rounding. -/
theorem five_thirds {M : ℕ} (large : 32768 ≤ rothNumberNat M)
    (small : 4*rothNumberNat M≤M) :
    M ≤ 6561*certified (1/16) M (5*M/3) := by
  have base := Erdos142ScaleSteps.five_thirds (M/3)
  have tail : M%3 ≤ 2 := by omega
  have pieces := rothNumberNat_add_le (3*(M/3)) (M%3)
  rw [show 3*(M/3)+M%3=M by omega] at pieces
  have loss := rothNumberNat_le (M%3)
  have last := rothNumberNat.mono (show 5*(M/3) ≤ 5*M/3 by omega)
  have gain : (128+1)*rothNumberNat M ≤ 128*rothNumberNat (5*M/3) := by omega
  exact transfer (L:=6561) (by omega) (by omega) (by decide) (by omega) small gain (ternary 8)

open Erdos142TunedNumeric in
theorem below_golden_floor {n : ℕ} (hn : A ≤ n) (rank : 1≤rothNumberNat n)
    (small : 4*rothNumberNat n ≤ n) :
    n ≤ 3^410*certified (1/16) n ((B+1)*n/A) := by
  have a : 0<A := by decide +kernel
  have ab : A ≤ B+1 := by decide +kernel
  have order : n ≤ (B+1)*n/A := (Nat.le_div_iff_mul_le a).mpr
    (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right n ab)
  have amp (t : ℕ) : 2*D*rothNumberNat t ≤ rothNumberNat (3^410*t) :=
    (Nat.mul_le_mul_right _ (by decide +kernel : 2*D≤2^410)).trans (ternary 410 t)
  have bound := transfer (by omega) order (by decide +kernel : 0<D) rank small
    (Erdos142TunedRoth.nearby_floor_growth n hn) amp
  exact (by simpa only [max_eq_left (by decide +kernel : 4*D≤3^410)] using bound)


open Erdos142TunedNumeric in
theorem tuned_strict : (B+1:ℝ) < A*Real.goldenRatio := by
  have int : (B+1)^2 < (B+1)*A + A^2 := by decide +kernel
  have real : (B+1:ℝ)^2 < (B+1:ℝ)*A + (A:ℝ)^2 := by exact_mod_cast int
  by_contra! h
  have nonneg : 0 ≤ (B+1:ℝ)+(A:ℝ)*Real.goldenRatio-A := by
    have := mul_nonneg (Nat.cast_nonneg A (α:=ℝ)) (sub_nonneg.mpr Real.one_lt_goldenRatio.le)
    linarith only [this,Nat.cast_nonneg B (α:=ℝ)]
  have prod := mul_nonneg (sub_nonneg.mpr h) nonneg
  have eq := congrArg (fun z : ℝ => z*(A:ℝ)^2) Real.goldenRatio_sq
  nlinarith only [prod,eq,real]

open Filter Asymptotics Erdos142TunedNumeric in
theorem eventual_dilations : ∃ t : ℕ, ∀ n ≥ t,
    n ≤ 6561*certified (1/16) n (5*n/3) ∧
    n ≤ 3^410*certified (1/16) n ((B+1)*n/A) := by
  have roth := rothNumberNat_isLittleO_id
  simp only [isLittleO_iff, eventually_atTop, RCLike.norm_natCast] at roth
  obtain ⟨t,ht⟩ := roth (show (0:ℝ)<1/4 by norm_num)
  refine ⟨max (max t A) (3^15),?_⟩
  intro n hn
  have larg := (le_max_right (max t A) (3^15)).trans hn
  have ta := (le_max_left (max t A) (3^15)).trans hn
  have little := ht n ((le_max_left t A).trans ta)
  have sr : 4*rothNumberNat n ≤ n := by exact_mod_cast (show 4*(rothNumberNat n:ℝ) ≤ n by linarith only [little])
  have base : 32768 ≤ rothNumberNat (3^15) := by
    have free : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
    have pos : 1 ≤ rothNumberNat 1 := free.le_rothNumberNat {0} (by decide) (by decide)
    have step := ternary 15 1
    norm_num at step ⊢
    omega
  have many := base.trans (rothNumberNat.mono larg)
  exact ⟨five_thirds many sr,below_golden_floor ((le_max_right t A).trans ta) (by omega) sr⟩

end Erdos142ContactDilations
#print axioms Erdos142ContactDilations.charge_half
#print axioms Erdos142ContactDilations.transfer
#print axioms Erdos142ContactDilations.ternary
#print axioms Erdos142ContactDilations.five_thirds
#print axioms Erdos142ContactDilations.below_golden_floor
#print axioms Erdos142ContactDilations.tuned_strict
#print axioms Erdos142ContactDilations.eventual_dilations
