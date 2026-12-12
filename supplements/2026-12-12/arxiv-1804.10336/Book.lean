import Plane
namespace TwoPages
open OMA.S_arxiv_1804_10336
abbrev interval := ℤ × ℤ
def nested (p q : interval) : Prop := p.1 ≤ q.1 ∧ q.2 ≤ p.2
def alternate (p q : interval) : Prop :=
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)
instance (p q : interval) : Decidable (alternate p q) := by unfold alternate; infer_instance

def height (e : interval) (x : ℝ) : ℝ := (x-e.1)*(e.2-x)
def plot (page : Bool) (e : interval) (x : ℝ) : ℝ × ℝ :=
  (x, if page then height e x else -height e x)
def within (e : interval) (x : ℝ) := (e.1:ℝ) < x ∧ x < e.2
private theorem pos {e : interval} {x : ℝ} (h : within e x) : 0 < height e x :=
  mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
private theorem strict_height {e f : interval} (h : nested e f) (ne : e≠f)
    {x : ℝ} (hx : within f x) : height f x < height e x := by
  have a : (e.1:ℝ) ≤ f.1 := by exact_mod_cast h.1
  have b : (f.2:ℝ) ≤ e.2 := by exact_mod_cast h.2
  have c := hx.1
  have d := hx.2
  by_cases eq : e.1=f.1
  · have lt : (f.2:ℝ)<e.2 := by
      exact_mod_cast lt_of_le_of_ne h.2 (fun z => ne (Prod.ext eq z.symm))
    unfold height
    rw [eq]
    exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
  · have lt : (e.1:ℝ)<f.1 := by exact_mod_cast lt_of_le_of_ne h.1 eq
    unfold height
    exact (mul_lt_mul_of_pos_right (by linarith) (by linarith : 0 < (f.2:ℝ)-x)).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
private theorem interleave {e f : interval} (ne : e≠f) {x : ℝ}
    (he : within e x) (hf : within f x) (same : height e x = height f x) :
    alternate e f := by
  have n1 : ¬ nested e f := fun h => (strict_height h ne hf).ne same.symm
  have n2 : ¬ nested f e := fun h => (strict_height h ne.symm he).ne same
  have l1 : e.1<f.2 := by exact_mod_cast he.1.trans hf.2
  have l2 : f.1<e.2 := by exact_mod_cast hf.1.trans he.2
  unfold nested at n1 n2
  unfold alternate
  omega
private noncomputable def crossX (e f : interval) : ℝ :=
  ((e.1:ℝ)*e.2-(f.1:ℝ)*f.2)/((e.1:ℝ)+e.2-f.1-f.2)
private theorem at_cross {e f : interval} (h : alternate e f) {x : ℝ}
    (same : height e x = height f x) : crossX e f = x := by
  have nz : (e.1:ℝ)+e.2-f.1-f.2 ≠ 0 := by
    exact_mod_cast (show e.1+e.2-f.1-f.2 ≠ 0 by rcases h with h|h <;> omega)
  apply (div_eq_iff nz).mpr
  unfold height at same
  linarith only [show x*((e.1:ℝ)+e.2-f.1-f.2)-((e.1:ℝ)*e.2-(f.1:ℝ)*f.2)=0 by
    linear_combination same]
private def around (a b : ℤ) := (min a b,max a b)
private def xval (a b : ℤ) (t : ℝ) : ℝ := a+t*((b:ℝ)-a)
private theorem in_arc {a b : ℤ} (ne : a≠b) {t : ℝ} (ht : 0<t ∧ t<1) :
    within (around a b) (xval a b t) := by
  rcases ne.lt_or_gt with h|h
  · have hh : (a:ℝ)<b := by exact_mod_cast h
    simp only [within,around,min_eq_left h.le,max_eq_right h.le,xval]
    constructor <;> nlinarith [mul_pos ht.1 (sub_pos.mpr hh),mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hh)]
  · have hh : (b:ℝ)<a := by exact_mod_cast h
    simp only [within,around,min_eq_right h.le,max_eq_left h.le,xval]
    constructor <;> nlinarith [mul_pos ht.1 (sub_pos.mpr hh),mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hh)]

private theorem end_a (a b : ℤ) (s : Bool) : plot s (around a b) a = ((a:ℝ),0) := by
  rcases le_total a b with h|h <;> cases s <;> simp [plot,height,around,h]
private theorem end_b (a b : ℤ) (s : Bool) : plot s (around a b) b = ((b:ℝ),0) := by
  rcases le_total a b with h|h <;> cases s <;> simp [plot,height,around,h]

private theorem same_sign {p q : Bool} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (if p then a else -a) = (if q then b else -b)) : p=q ∧ a=b := by
  cases p <;> cases q <;> simp at h ⊢ <;> linarith

/-- Endpoints on one line, parabolas above or below it. The entire certificate is integral. -/
theorem draw_book {n m k : ℕ} (G : SimpleGraph (Fin n)) (ord : Fin n ↪ ℤ)
    (ix : DrawingEdge G ↪ Fin m) (bounds : Fin m → interval) (page : Fin m → Bool)
    (spec : ∀ e, bounds (ix e) = (min (ord e.val.1) (ord e.val.2),max (ord e.val.1) (ord e.val.2)))
    (uniq : ∀ i j, i<j → bounds i≠bounds j)
    (pairs : Finset (Fin m × Fin m)) (cap : pairs.card ≤ k)
    (cover : ∀ i j, i<j → page i=page j → alternate (bounds i) (bounds j) → (i,j)∈pairs) :
    drawsWithAtMost G k := by
  classical
  let posn : Fin n ↪ ℝ × ℝ := ⟨fun i => (ord i,0),by
    intro i j h
    apply ord.injective
    have hh : (ord i : ℝ) = ord j := congrArg Prod.fst h
    exact_mod_cast hh⟩
  let X (e : DrawingEdge G) (t : unitInterval) := xval (ord e.val.1) (ord e.val.2) t
  let arc (e : DrawingEdge G) : Path (posn e.val.1) (posn e.val.2) :=
    { toFun := fun t => plot (page (ix e)) (bounds (ix e)) (X e t)
      continuous_toFun := by
        cases h : page (ix e) <;> simp only [plot,h,Bool.false_eq_true,if_false,if_true,X,xval,height] <;> fun_prop
      source' := by
        change plot _ _ (xval _ _ 0) = _
        simp only [xval,zero_mul,add_zero,spec]
        exact end_a _ _ _
      target' := by
        change plot _ _ (xval _ _ 1) = ((ord e.val.2 : ℝ),0)
        have eq : xval (ord e.val.1) (ord e.val.2) 1 = ord e.val.2 := by unfold xval; ring
        rw [eq, spec]
        exact end_b _ _ _ }
  have ne (e : DrawingEdge G) := ord.injective.ne e.property.1.ne
  have insideX (e : DrawingEdge G) (t : unitInterval) (ht : t ∈ Set.Ioo 0 1) :
      within (bounds (ix e)) (X e t) := by rw [spec]; exact in_arc (ne e) ⟨ht.1,ht.2⟩
  refine ⟨posn,arc,?_,?_,?_⟩
  · intro e u v eq
    have hx : X e u=X e v := congrArg Prod.fst eq
    have hn : (ord e.val.2:ℝ)-(ord e.val.1:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne e).symm)
    exact Subtype.ext (mul_right_cancel₀ hn (add_left_cancel hx))
  · intro e t ht v eq
    have hpos := pos (insideX e t ht)
    have hy := congrArg Prod.snd eq
    change (if page (ix e) then _ else _) = (0:ℝ) at hy
    split at hy <;> linarith
  let mark (ij : Fin m × Fin m) : Set (DrawingEdge G) × (ℝ × ℝ) :=
    ({e | ix e=ij.1 ∨ ix e=ij.2},plot (page ij.1) (bounds ij.1) (crossX (bounds ij.1) (bounds ij.2)))
  refine ⟨pairs.image mark,Finset.card_image_le.trans cap,?_⟩
  have ordered (e f : DrawingEdge G) (lt : ix e < ix f)
      (t u : unitInterval) (ht : t∈Set.Ioo 0 1) (hu : u∈Set.Ioo 0 1)
      (meet : arc e t = arc f u) :
      (({e,f} : Set (DrawingEdge G)),arc e t) ∈ pairs.image mark := by
    have hx : X f u = X e t := (congrArg Prod.fst meet).symm
    have he := insideX e t ht
    have hf := insideX f u hu
    rw [hx] at hf
    have eq := congrArg Prod.snd meet
    change (if page (ix e) then _ else _) = (if page (ix f) then _ else _) at eq
    rw [hx] at eq
    have hp := pos he
    have hq := pos hf
    have hboth : page (ix e)=page (ix f) ∧ height (bounds (ix e)) (X e t)=height (bounds (ix f)) (X e t) :=
      same_sign hp hq eq
    have alt := interleave (uniq _ _ lt) he hf hboth.2
    refine Finset.mem_image.mpr ⟨(ix e,ix f),cover _ _ lt hboth.1 alt,?_⟩
    apply Prod.ext
    · ext g; simp [mark]
    · change plot _ _ (crossX _ _) = plot _ _ (X e t)
      rw [at_cross alt hboth.2]
  intro e f hef t ht u hu meet
  rcases lt_or_gt_of_ne (ix.injective.ne hef) with lt|gt
  · exact ordered e f lt t u ht hu meet
  · simpa only [Set.pair_comm f e, ← meet] using ordered f e gt u t hu ht meet.symm
end TwoPages
