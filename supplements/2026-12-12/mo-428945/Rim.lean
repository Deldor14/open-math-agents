import Support
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}

lemma lower (h : Cluster S D) (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ -b) :
    -(1/2) ≤ ⟪a,b⟫ := by
  have := (pair h ha (h.sym _ hb) ne).1
  rw [inner_neg_right] at this
  linarith

lemma diff_neg (h : Cluster S D) (ha : a ∈ D) : a ≠ -a := by
  intro e
  have t := dot_one h ha
  have n : ⟪a,-a⟫ = 1 := by rw [← e,t]
  rw [inner_neg_right,t] at n
  norm_num at n

def rad (a x : Space) := ‖x‖^2 - ⟪a,x⟫^2

lemma rim_both (h : Cluster S D) (ha : a ∈ D) (t : top S w (rad a) x) :
    both (moves S D x) ⊆ {a,-a} := by
  intro v hv
  obtain ⟨p,m⟩ := tied t hv
  have hu := (mem_move.mp (mem_both.mp hv).1).1
  simp only [mem_insert,mem_singleton]
  by_contra! no
  have hi := (pair h hu ha no.1).1
  have lo := lower h hu ha no.2
  rw [real_inner_comm a v] at hi lo
  simp only [rad,norm_add_sq_real,norm_sub_sq_real,h.unit v hu,inner_add_right,
    inner_sub_right] at p m
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]

lemma shift (h : Cluster S D) (ha : a ∈ D) (wa : ⟪w,a⟫ = 0)
    (t : top S w (rad a) x) (q : x+a ∈ S) : top S w (rad a) (x+a) := by
  have e : ⟪w,x+a⟫ = ⟪w,x⟫ := by rw [inner_add_right,wa,add_zero]
  have r : rad a (x+a) = rad a x := by
    unfold rad
    rw [norm_add_sq_real,h.unit _ ha,inner_add_right,dot_one h ha,real_inner_comm a x]
    ring
  exact ⟨q,fun y hy => (t.2.1 y hy).trans_eq e.symm,
    fun y hy he => (t.2.2 y hy (he.trans e)).trans_eq r.symm⟩

lemma forces (h : Cluster S D) (ha : a ∈ D)
    (t : top S w (rad a) x) (hb : b ∈ D) (wb : ⟪w,b⟫ < 0)
    (no : x+b ∉ S) : x+a ∈ S := by
  by_contra fail
  have f := (full h t.1 (by
    intro v hv
    have := rim_both h ha t hv
    simp only [mem_insert,mem_singleton] at this
    rcases this with rfl|e
    · exact fail (mem_move.mp (mem_both.mp hv).1).2
    · subst v
      exact fail (by simpa using (mem_move.mp (mem_both.mp hv).2).2))).1
  have u : b ∈ spread (moves S D x) := by rw [f];exact hb
  rcases mem_spread.mp u with p|m
  · exact no (mem_move.mp p).2
  · have := down t m
    rw [inner_neg_right] at this
    linarith
end Six
