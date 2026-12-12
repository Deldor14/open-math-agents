import Costante
import Raddoppio

open Filter Topology
open OMA.S_oeis_a249565
namespace TruncatedSquare

/-- A ratio of integers, viewed in the reals to express its limit. -/
noncomputable def ratio (n : ℕ) : ℝ :=
  (n:ℝ)^11 * (a (2*n) : ℝ)^32 / (a n : ℝ)^64

theorem rawLog {n : ℕ} (hn : 0<n) :
    Real.log (ratio n) =
    32*(centered (2*n)-2*centered n)+11*Real.log 2 := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  rw [ratio,Real.log_div (mul_pos (pow_pos hn' _) (pow_pos (realPos _) _)).ne'
    (pow_pos (realPos _) _).ne',Real.log_mul (pow_pos hn' _).ne' (pow_pos (realPos _) _).ne']
  simp only [Real.log_pow,centered,logCount,Nat.cast_mul,Nat.cast_ofNat,
    Real.log_mul (by norm_num : (2:ℝ)≠0) hn'.ne']
  ring

private theorem expIff (f : ℕ → ℝ) (x : ℝ) :
    Tendsto (fun n => Real.exp (f n)) atTop (𝓝 (Real.exp x)) ↔ Tendsto f atTop (𝓝 x) := by
  constructor
  · intro h
    simpa only [Function.comp_def,Real.log_exp] using
      (Real.continuousAt_log (Real.exp_ne_zero x)).tendsto.comp h
  · intro h
    exact (Real.continuous_exp.tendsto x).comp h

private theorem affineIff (f : ℕ → ℝ) (d k : ℝ) :
    Tendsto (fun n => 32*f n+k) atTop (𝓝 (32*d+k)) ↔ Tendsto f atTop (𝓝 d) := by
  constructor
  · intro h
    have fix (x : ℝ) : (32*x+k-k)/32=x := by ring
    simpa only [fix] using (h.sub_const k).div_const 32
  · intro h
    exact (h.const_mul 32).add_const k

theorem equivalenceAt (d : ℝ) :
    Tendsto ratio atTop (𝓝 (Real.exp (32*d+11*Real.log 2))) ↔
    Tendsto normalized atTop (𝓝 (Real.exp (-d))) := by
  let w (n : ℕ) := centered (2*n)-2*centered n
  have raw : ratio =ᶠ[atTop] fun n => Real.exp (32*w n+11*Real.log 2) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← rawLog hn,Real.exp_log]
    exact div_pos (mul_pos (pow_pos (by exact_mod_cast hn) _) (pow_pos (realPos _) _))
      (pow_pos (realPos _) _)
  have amp : normalized =ᶠ[atTop] fun n => Real.exp (centered n) :=
    (eventually_gt_atTop (0:ℕ)).mono (fun _ hn => normalizedEq hn)
  rw [tendsto_congr' raw, expIff, affineIff, tendsto_congr' amp, expIff]
  exact defectIff centered d centeredDyadic

/-- The catalog proposition, using exactly its two limits and its recursive count. -/
def Scaling : Prop := ∃ m c : ℝ, 0<m ∧ 0<c ∧
  Tendsto (fun n : ℕ => Real.rpow (a n : ℝ) (1/(n:ℝ))) atTop (𝓝 m) ∧
  Tendsto (fun n : ℕ => (a n : ℝ)/(m^n*Real.rpow (n:ℝ) (11/32))) atTop (𝓝 c)

theorem catalogIff : Scaling ↔ ∃ q : ℝ, 0<q ∧ Tendsto ratio atTop (𝓝 q) := by
  constructor
  · rintro ⟨m,c,_,hc,limit,amp⟩
    have em : m=mu := tendsto_nhds_unique limit rootLimit
    subst m
    refine ⟨_,Real.exp_pos _,(equivalenceAt (-Real.log c)).2 ?_⟩
    rw [neg_neg,Real.exp_log hc]
    unfold normalized
    exact amp
  · rintro ⟨q,hq,limit⟩
    let d := (Real.log q-11*Real.log 2)/32
    have eq : 32*d+11*Real.log 2=Real.log q := by dsimp [d]; ring
    refine ⟨mu,_,Real.exp_pos _,Real.exp_pos _,rootLimit,(equivalenceAt d).1 ?_⟩
    simpa only [eq,Real.exp_log hq] using limit

/-- The left side is taken directly from the type of the upstream declaration. -/
theorem officialIff : (type_of% OMA.S_oeis_a249565.main) ↔
    ∃ q : ℝ, 0<q ∧ Tendsto ratio atTop (𝓝 q) := catalogIff

#print axioms officialIff
#print axioms catalogIff
#print axioms dyadicBounds
end TruncatedSquare
