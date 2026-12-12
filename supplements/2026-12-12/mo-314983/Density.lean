import Avoid
import General
open OMA.S_mo_314983 Filter Set
open scoped Topology
namespace OnePlane
def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] theorem point0 (x y : ℝ) : point x y 0 = x := rfl
@[simp] theorem point1 (x y : ℝ) : point x y 1 = y := rfl

noncomputable def moment {m : ℕ} (i : Fin m) : Plane := point i.val ((i.val:ℝ)^2)
noncomputable def shifted {m : ℕ} (p : Fin m → Plane) (n : ℕ) (i : Fin m) : Plane :=
  p i + stepSize n • moment i

private theorem orient_shift (p q r u v w : Plane) (s : ℝ) :
    orient (p+s•u) (q+s•v) (r+s•w) = orient p q r +
       s*((q 0-p 0)*(w 1-u 1)+(v 0-u 0)*(r 1-p 1)-
          (q 1-p 1)*(w 0-u 0)-(v 1-u 1)*(r 0-p 0)) +
       s^2*orient u v w := by
  unfold orient
  change ((q 0+s*v 0)-(p 0+s*u 0))*((r 1+s*w 1)-(p 1+s*u 1)) -
    ((q 1+s*v 1)-(p 1+s*u 1))*((r 0+s*w 0)-(p 0+s*u 0)) = _
  ring

private theorem coord_ne {m} {i j : Fin m} (h : i ≠ j) : (i.val:ℝ) ≠ j.val := by
  exact_mod_cast (show i.val ≠ j.val from fun e => h (Fin.ext e))

theorem moments_regular {m} : Regular (@moment m) := by
  refine ⟨fun _ _ h => coord_ne h,?_⟩
  intro i j k ij ik jk
  have hh : orient (moment i) (moment j) (moment k) =
      ((j.val:ℝ)-i.val)*(k.val-i.val)*(k.val-j.val) := by
    simp [orient,moment]; ring
  rw [hh]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (coord_ne ij).symm)
    (sub_ne_zero.mpr (coord_ne ik).symm)) (sub_ne_zero.mpr (coord_ne jk).symm)

theorem shifted_regular {m} (p : Fin m → Plane) :
    ∀ᶠ n in atTop, Regular (shifted p n) := by
  apply Filter.Eventually.and
  · apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    by_cases ne : i≠j
    · have h := avoid_linear (p i 0-p j 0) ((i.val:ℝ)-j.val) (sub_ne_zero.mpr (coord_ne ne))
      filter_upwards [h] with n hn
      intro _ eq
      apply hn
      change p i 0 + stepSize n * (i.val:ℝ) = p j 0 + stepSize n * (j.val:ℝ) at eq
      linear_combination eq
    · exact Eventually.of_forall fun _ h => (ne h).elim
  · apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    apply eventually_all.mpr; intro k
    by_cases ne : i≠j ∧ i≠k ∧ j≠k
    · unfold shifted
      simp only [orient_shift]
      exact (avoid_quadratic _ _ _ (moments_regular.2 i j k ne.1 ne.2.1 ne.2.2)).mono
        fun _ h _ _ _ => h
    · exact Eventually.of_forall fun _ a b c => (ne ⟨a,b,c⟩).elim

theorem regular_dense {m} {p : Fin m → Plane} {S : Set (Fin m → Plane)} (hS : S ∈ 𝓝 p) :
    ∃ q ∈ S, Regular q := by
  have h : Tendsto (shifted p) atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr; intro i
    have hc : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [shifted] using (tendsto_const_nhds (x:=p i)).add (hc.smul (tendsto_const_nhds (x:=moment i)))
  obtain ⟨n,hs,hr⟩ := ((h.eventually hS).and (shifted_regular p)).exists
  exact ⟨shifted p n,hs,hr⟩
end OnePlane
