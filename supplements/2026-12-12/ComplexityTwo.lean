import Mathlib
/-! An explicit complexity-two certificate in Green and Tao's sense for
p together with t_i, p-2t_i, 2p-3t_i. Every class annihilates an
evaluation vector on which the distinguished form is nonzero. -/
namespace A337121Complexity
inductive Form (r : ℕ) where
  | base
  | first (i : Fin r)
  | second (i : Fin r)
  | third (i : Fin r)
  deriving DecidableEq

abbrev Point (r : ℕ) := ℚ × (Fin r → ℚ)

def ev {r : ℕ} (f : Form r) (v : Point r) : ℚ :=
  match f with
  | .base => v.1
  | .first i => v.2 i
  | .second i => v.1-2*v.2 i
  | .third i => 2*v.1-3*v.2 i

def flat {r : ℕ} (a b : ℚ) : Point r := (a,fun _ => b)
def axis {r : ℕ} (i : Fin r) : Point r := (0,fun j => if j=i then 1 else 0)

def Cert {r : ℕ} (f : Form r) (v w z : Point r) : Prop :=
  ev f v ≠ 0 ∧ ev f w ≠ 0 ∧ ev f z ≠ 0 ∧
  ∀ g : Form r, g ≠ f → ev g v = 0 ∨ ev g w = 0 ∨ ev g z = 0

theorem certificate {r : ℕ} (f : Form r) : ∃ v w z, Cert f v w z := by
  cases f with
  | base =>
    refine ⟨flat 1 0,flat 2 1,flat 3 2,by norm_num [ev,flat],by norm_num [ev,flat],
      by norm_num [ev,flat],?_⟩
    intro g h
    cases g <;> norm_num [ev,flat] at *
  | first i =>
    refine ⟨axis i,flat 2 1,flat 3 2,by simp [ev,axis],by norm_num [ev,flat],
      by norm_num [ev,flat],?_⟩
    intro g h
    cases g <;> simp_all [ev,axis,flat] <;> norm_num
  | second i =>
    refine ⟨axis i,flat 1 0,flat 3 2,by norm_num [ev,axis],by norm_num [ev,flat],
      by norm_num [ev,flat],?_⟩
    intro g h
    cases g <;> simp_all [ev,axis,flat] <;> norm_num
  | third i =>
    refine ⟨axis i,flat 1 0,flat 2 1,by norm_num [ev,axis],by norm_num [ev,flat],
      by norm_num [ev,flat],?_⟩
    intro g h
    cases g <;> simp_all [ev,axis,flat] <;> norm_num

/-- Linear combinations of functions all vanishing at a point vanish there.
This turns the covering by the three kernels into a span exclusion. -/
theorem excluded {V : Type*} (F : V → ℚ) (S : Set (V → ℚ)) (v : V)
    (nz : F v ≠ 0) (vanish : ∀ G ∈ S, G v = 0) :
    F ∉ Submodule.span ℚ S := by
  let L : (V → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj v
  have sub : Submodule.span ℚ S ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (fun G hG => vanish G hG)
  exact fun h => nz (sub h)

#print axioms certificate
#print axioms excluded
end A337121Complexity
