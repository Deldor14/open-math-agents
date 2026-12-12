import Mathlib.Algebra.Notation.Support

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function

/- Modified by Deldor14 for the A066868 supplement. Blueprint documentation and Architect integration were removed; the Wiener extract retains the proof through WeakPNT_AP. See README.md and PNT-LICENSE. -/
