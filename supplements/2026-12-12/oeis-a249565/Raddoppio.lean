import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology
namespace TruncatedSquare

/-- A lower bound on each doubling defect gives a sharp upper bound at the initial scale. -/
theorem oneSided (b : ℕ → ℝ) (n : ℕ) (lo : ℝ)
    (sublinear : Tendsto (fun j : ℕ => b (2^j*n)/(2:ℝ)^j) atTop (𝓝 0))
    (defect : ∀ j : ℕ, lo ≤ b (2^(j+1)*n)-2*b (2^j*n)) : b n ≤ -lo := by
  have iter (j : ℕ) : (2:ℝ)^j * (b n+lo) ≤ b (2^j*n)+lo := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (2:ℝ)]
      have h := defect j
      linarith [show (2:ℝ)^j*2*(b n+lo)=2*((2:ℝ)^j*(b n+lo)) by ring]
  have growth : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have tail : Tendsto (fun j : ℕ => (b (2^j*n)+lo)/(2:ℝ)^j) atTop (𝓝 0) := by
    simpa [add_div] using sublinear.add (tendsto_const_nhds.div_atTop growth :
      Tendsto (fun j : ℕ => lo/(2:ℝ)^j) atTop (𝓝 0))
  have bound : b n+lo ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds tail (fun j =>
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm (b n+lo)] using iter j))
  linarith

theorem dyadicBounds (b : ℕ → ℝ) (n : ℕ) (lo hi : ℝ)
    (sublinear : Tendsto (fun j : ℕ => b (2^j*n)/(2:ℝ)^j) atTop (𝓝 0))
    (defect : ∀ j : ℕ, lo ≤ b (2^(j+1)*n)-2*b (2^j*n) ∧
                        b (2^(j+1)*n)-2*b (2^j*n) ≤ hi) :
    -hi ≤ b n ∧ b n ≤ -lo := by
  constructor
  · have h := oneSided (fun k => -b k) n (-hi)
      (by simpa only [neg_div,neg_zero] using sublinear.neg)
      (fun j => by simpa only using (show -hi ≤ -b (2^(j+1)*n)-2*(-b (2^j*n)) by
        linarith [(defect j).2]))
    linarith
  · exact oneSided b n lo sublinear (fun j => (defect j).1)

theorem defectIff (b : ℕ → ℝ) (d : ℝ)
    (sublinear : ∀ n : ℕ, 0<n →
      Tendsto (fun j : ℕ => b (2^j*n)/(2:ℝ)^j) atTop (𝓝 0)) :
    Tendsto (fun n => b (2*n)-2*b n) atTop (𝓝 d) ↔ Tendsto b atTop (𝓝 (-d)) := by
  constructor
  · intro h
    rw [Metric.tendsto_atTop] at h ⊢
    intro eps he
    obtain ⟨N,hN⟩ := h (eps/2) (by linarith)
    refine ⟨max N 1, fun n hn => ?_⟩
    have sn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
    have bounds := dyadicBounds b n (d-eps/2) (d+eps/2) (sublinear n sn) (by
      intro j
      have atLeast : n ≤ 2^j*n := Nat.le_mul_of_pos_left _ (by positivity)
      have e := hN (2^j*n) ((le_trans (le_max_left _ _) hn).trans atLeast)
      rw [Real.dist_eq,abs_lt] at e
      have index : 2^(j+1)*n = 2*(2^j*n) := by ring
      rw [index]
      constructor <;> linarith)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [bounds.1,bounds.2]
  · intro h
    have double : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0<2)) tendsto_id
    have H := (h.comp double).sub (h.const_mul 2)
    convert H using 1 <;> first | rfl | ring

end TruncatedSquare
