import Targets
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}

def both (U : Finset Space) := U ∩ U.image Neg.neg
def spread (U : Finset Space) := U ∪ U.image Neg.neg

lemma mem_both {U : Finset Space} : a ∈ both U ↔ a ∈ U ∧ -a ∈ U := by
  simp [both,neg_eq_iff_eq_neg]
lemma mem_spread {U : Finset Space} : a ∈ spread U ↔ a ∈ U ∨ -a ∈ U := by
  simp [spread,neg_eq_iff_eq_neg]
lemma mem_move : a ∈ moves S D x ↔ a ∈ D ∧ x+a ∈ S := mem_filter
lemma spread_sub (h : Cluster S D) : spread (moves S D x) ⊆ D := by
  intro v hv
  rcases mem_spread.mp hv with u|u
  · exact (mem_move.mp u).1
  · simpa using h.sym _ (mem_move.mp u).1
lemma budget (h : Cluster S D) (hx : x ∈ S) :
    12 ≤ (spread (moves S D x)).card + (both (moves S D x)).card := by
  unfold both spread
  rw [card_union_add_card_inter, card_image_of_injective _ neg_injective]
  have := h.deg x hx
  omega

lemma full (h : Cluster S D) (hx : x ∈ S) (ht : ∀ v, v ∈ both (moves S D x) → False) :
    spread (moves S D x) = D ∧ D.card = 12 := by
  have he : both (moves S D x) = ∅ := eq_empty_iff_forall_notMem.mpr ht
  have hb := budget h hx
  rw [he,card_empty] at hb
  have hu := spread_sub (x:=x) h
  have := card_le_card hu
  have := h.few
  exact ⟨eq_of_subset_of_card_le hu (by omega),by omega⟩

def top (S : Finset Space) (w : Space) (r : Space → ℝ) (x : Space) : Prop :=
  x ∈ S ∧ (∀ y ∈ S, ⟪w,y⟫ ≤ ⟪w,x⟫) ∧ (∀ y ∈ S, ⟪w,y⟫ = ⟪w,x⟫ → r y ≤ r x)

lemma summit (h : Cluster S D) (w : Space) (r : Space → ℝ) : ∃ x, top S w r x := by
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image (fun y => ⟪w,y⟫) h.live
  obtain ⟨x,hx,hr⟩ := (S.filter fun y => ⟪w,y⟫ = ⟪w,z⟫).exists_max_image r
    ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine ⟨x,hx,fun y hy => (hmax y hy).trans_eq he.symm,fun y hy hy' => ?_⟩
  exact hr y (mem_filter.mpr ⟨hy,hy'.trans he⟩)

lemma down {r : Space → ℝ} (t : top S w r x) (hu : a ∈ moves S D x) : ⟪w,a⟫ ≤ 0 := by
  have l := t.2.1 _ (mem_move.mp hu).2
  rw [inner_add_right] at l
  linarith

lemma tied {r : Space → ℝ} (t : top S w r x) (hu : a ∈ both (moves S D x)) :
    r (x+a) ≤ r x ∧ r (x-a) ≤ r x := by
  obtain ⟨hp,hm⟩ := mem_both.mp hu
  have p := down t hp
  have m := down t hm
  rw [inner_neg_right] at m
  rw [sub_eq_add_neg]
  constructor
  · apply t.2.2 _ (mem_move.mp hp).2
    rw [inner_add_right]; linarith
  · apply t.2.2 _ (mem_move.mp hm).2
    rw [inner_add_right,inner_neg_right]; linarith

lemma expose (h : Cluster S D) (w : Space) :
    ∃ x, x ∈ S ∧ D.card = 12 ∧ ∀ v ∈ D, ⟪w,v⟫ < 0 → x+v ∈ S := by
  obtain ⟨x,t⟩ := summit h w (fun z => ‖z‖^2)
  have f := full h t.1 (by
    intro v hv
    have hu := h.unit _ (mem_move.mp (mem_both.mp hv).1).1
    obtain ⟨p,m⟩ := tied t hv
    simp only [norm_add_sq_real,norm_sub_sq_real,hu] at p m
    linarith)
  refine ⟨x,t.1,f.2,fun v hv hl => ?_⟩
  rcases mem_spread.mp (f.1.symm ▸ hv : v ∈ spread (moves S D x)) with p|m
  · exact (mem_move.mp p).2
  · have := down t m
    rw [inner_neg_right] at this
    linarith

lemma dot_one (h : Cluster S D) (ha : a ∈ D) : ⟪a,a⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,h.unit a ha,one_pow]

lemma pair (h : Cluster S D) (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b) :
    ⟪a,b⟫ ≤ 1/2 ∧ (⟪a,b⟫ = 1/2 → a-b ∈ D) := by
  by_cases k : ⟪a,b⟫ < 1/2
  · exact ⟨k.le,fun e => False.elim (k.ne e)⟩
  obtain ⟨x,hx,_,f⟩ := expose h (-(a+b))
  have p := f _ ha (by rw [inner_neg_left,inner_add_left,dot_one h ha,real_inner_comm a b]; linarith)
  have q := f _ hb (by rw [inner_neg_left,inner_add_left,dot_one h hb]; linarith)
  have l := h.sep _ p _ q (fun e => ne (add_left_cancel e))
  rw [add_sub_add_left_eq_sub] at l
  have e := norm_sub_sq_real a b
  rw [h.unit _ ha,h.unit _ hb] at e
  constructor
  · nlinarith
  · intro eq
    have := h.cover _ p _ q (by rw [add_sub_add_left_eq_sub]; nlinarith)
    rwa [add_sub_add_left_eq_sub] at this
end Six
