import OMAStatements.S_arxiv_1804_10336
namespace CrossPlane
open OMA.S_arxiv_1804_10336

abbrev IP := ℤ × ℤ
abbrev RP := ℝ × ℝ
def liftP (a : IP) : RP := (a.1,a.2)
def line (a b : IP) (t : ℝ) : RP :=
  (a.1+t*((b.1:ℝ)-a.1),a.2+t*((b.2:ℝ)-a.2))
def orient (a b c : IP) : ℤ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def den (a b c d : IP) : ℤ :=
  (b.1-a.1)*(d.2-c.2)-(b.2-a.2)*(d.1-c.1)
def inside (x z : ℤ) : Prop := (0<x ∧ x<z) ∨ (z<x ∧ x<0)
instance (x z : ℤ) : Decidable (inside x z) := by unfold inside; infer_instance

private theorem params {a b c d : IP} {t u : ℝ}
    (h : line a b t = line c d u) :
    (orient a c d : ℝ) = t*(den a b c d : ℝ) ∧
    (orient a c b : ℝ) = u*(den a b c d : ℝ) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [line] at hx hy
  unfold orient den
  push_cast
  constructor
  · linear_combination ((c.2:ℝ)-d.2)*hx + ((d.1:ℝ)-c.1)*hy
  · linear_combination ((a.2:ℝ)-b.2)*hx + ((b.1:ℝ)-a.1)*hy

private theorem interior_ratio {x z : ℤ} {t : ℝ} (ht : 0<t ∧ t<1)
    (hz : z ≠ 0) (h : (x:ℝ)=t*z) : inside x z := by
  have nz : (z:ℝ) ≠ 0 := by exact_mod_cast hz
  rcases lt_or_gt_of_ne nz with hn|hp
  · right
    constructor
    · exact_mod_cast (show (z:ℝ)<x by nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) hn])
    · exact_mod_cast (show (x:ℝ)<0 by rw [h]; exact mul_neg_of_pos_of_neg ht.1 hn)
  · left
    constructor
    · exact_mod_cast (show 0<(x:ℝ) by rw [h]; exact mul_pos ht.1 hp)
    · exact_mod_cast (show (x:ℝ)<z by nlinarith [mul_pos (sub_pos.mpr ht.2) hp])

private theorem line_inj {a b : IP} (hab : a ≠ b) : Function.Injective (line a b) := by
  intro t u h
  by_cases hx : a.1=b.1
  · have hy : a.2 ≠ b.2 := fun he => hab (Prod.ext hx he)
    have hne : (b.2:ℝ)-a.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hy)
    exact mul_right_cancel₀ hne (add_left_cancel (congrArg Prod.snd h))
  · have hne : (b.1:ℝ)-a.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hx)
    exact mul_right_cancel₀ hne (add_left_cancel (congrArg Prod.fst h))

private theorem vertex_orient {a b c : IP} {t : ℝ} (h : line a b t = liftP c) :
    orient a b c = 0 := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [line,liftP] at hx hy
  suffices hh : (orient a b c : ℝ)=0 by exact_mod_cast hh
  unfold orient
  push_cast
  linear_combination ((b.2:ℝ)-a.2)*hx + ((a.1:ℝ)-b.1)*hy

def edgeDen {n : ℕ} (p : Fin n → IP) (e f : Fin n × Fin n) :=
  den (p e.1) (p e.2) (p f.1) (p f.2)
def edgeNum {n : ℕ} (p : Fin n → IP) (e f : Fin n × Fin n) :=
  orient (p e.1) (p f.1) (p f.2)
def edgeNum' {n : ℕ} (p : Fin n → IP) (e f : Fin n × Fin n) :=
  orient (p e.1) (p f.1) (p e.2)

/-- A finite certificate for a straight-line drawing. A listed pair identifies an ordinary
intersection by its two directed parameters. Distinct listed pairs may meet at the same point. -/
theorem draw_of_certificate {n m k : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → IP)
    (edges : Fin m → Fin n × Fin n) (hp : Function.Injective p)
    (index : DrawingEdge G ↪ Fin m) (hindex : ∀ e, edges (index e) = e.val)
    (hv : ∀ i v, v ≠ (edges i).1 → v ≠ (edges i).2 →
        orient (p (edges i).1) (p (edges i).2) (p v) ≠ 0)
    (hn : ∀ i j, i < j → edgeDen p (edges i) (edges j) ≠ 0 ∨
        edgeNum p (edges i) (edges j) ≠ 0)
    (pairs : Finset (Fin m × Fin m)) (hk : pairs.card ≤ k)
    (hc : ∀ i j, i < j →
        inside (edgeNum p (edges i) (edges j)) (edgeDen p (edges i) (edges j)) →
        inside (edgeNum' p (edges i) (edges j)) (edgeDen p (edges i) (edges j)) →
        (i,j) ∈ pairs) : drawsWithAtMost G k := by
  classical
  let pos : Fin n ↪ RP := ⟨fun i => liftP (p i), by
    intro i j h
    apply hp
    apply Prod.ext
    · have hh : ((p i).1:ℝ) = (p j).1 := congrArg Prod.fst h
      exact_mod_cast hh
    · have hh : ((p i).2:ℝ) = (p j).2 := congrArg Prod.snd h
      exact_mod_cast hh⟩
  let arc (e : DrawingEdge G) : Path (pos e.val.1) (pos e.val.2) :=
    { toFun := fun t => line (p e.val.1) (p e.val.2) t
      continuous_toFun := by unfold line; fun_prop
      source' := by simp [line,pos,liftP]
      target' := by simp [line,pos,liftP] }
  have inj (e : DrawingEdge G) : Function.Injective (arc e) := by
    intro u v h
    exact Subtype.ext (line_inj (hp.ne e.property.1.ne) h)
  refine ⟨pos,arc,inj,?_,?_⟩
  · intro e t ht v h
    by_cases h₁ : v=e.val.1
    · subst v
      exact ht.1.ne' (inj e (h.trans (arc e).source.symm))
    by_cases h₂ : v=e.val.2
    · subst v
      exact ht.2.ne (inj e (h.trans (arc e).target.symm))
    have no := hv (index e) v
    rw [hindex] at no
    exact no h₁ h₂ (vertex_orient h)
  let mark (ij : Fin m × Fin m) : Set (DrawingEdge G) × RP :=
    let e := edges ij.1
    let f := edges ij.2
    ({g | index g = ij.1 ∨ index g = ij.2},
      line (p e.1) (p e.2) ((edgeNum p e f : ℝ) / (edgeDen p e f : ℝ)))
  refine ⟨pairs.image mark,Finset.card_image_le.trans hk,?_⟩
  have ordered (e f : DrawingEdge G) (lt : index e < index f)
      (t u : unitInterval) (ht : t ∈ Set.Ioo 0 1) (hu : u ∈ Set.Ioo 0 1)
      (meet : arc e t = arc f u) :
      (({e,f} : Set (DrawingEdge G)),arc e t) ∈ pairs.image mark := by
    have pe := params meet
    have ha : (edgeNum p e.val f.val : ℝ) = t.val * (edgeDen p e.val f.val : ℝ) := pe.1
    have hb : (edgeNum' p e.val f.val : ℝ) = u.val * (edgeDen p e.val f.val : ℝ) := pe.2
    have hn' := hn _ _ lt
    rw [hindex,hindex] at hn'
    have hz : edgeDen p e.val f.val ≠ 0 := by
      intro he
      rw [he, Int.cast_zero,mul_zero] at ha
      exact (hn'.resolve_left (not_not.mpr he)) (by exact_mod_cast ha)
    have mem := hc _ _ lt
    rw [hindex,hindex] at mem
    refine Finset.mem_image.mpr ⟨(index e,index f),
      mem (interior_ratio ⟨ht.1,ht.2⟩ hz ha) (interior_ratio ⟨hu.1,hu.2⟩ hz hb),?_⟩
    apply Prod.ext
    · ext g
      simp [mark]
    · change line _ _ (_ / _) = line _ _ _
      rw [hindex,hindex,ha]
      simp [show (edgeDen p e.val f.val : ℝ) ≠ 0 by exact_mod_cast hz]
  intro e f hef t ht u hu meet
  rcases lt_or_gt_of_ne (index.injective.ne hef) with lt|gt
  · exact ordered e f lt t u ht hu meet
  · simpa only [Set.pair_comm f e, ← meet] using ordered f e gt u t hu ht meet.symm
end CrossPlane
