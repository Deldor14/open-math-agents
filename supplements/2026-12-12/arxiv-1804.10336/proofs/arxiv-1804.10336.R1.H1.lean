import OMAReductions.R_arxiv_1804_10336_R1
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
namespace FigureFive
open CrossPlane OMA.S_arxiv_1804_10336
-- Integer perturbation preserving the crossing pairs in Figure 5 of
-- Clancy, Haythorpe, Newcombe and Pegg, arXiv:1804.10336v2.
def p (i : Fin 30) : IP :=
  (#[(101,12), (77,93), (111,102), (7,79), (64,76), (80,84), (18,70), (34,74), (52,68), (64,69), (23,58), (44,59), (52,64), (61,63), (38,33), (62,54), (47,36), (59,28), (77,28), (34,18), (51,19), (79,19), (67,36), (6,6), (42,14), (110,4), (1,-2), (78,12), (67,97), (-4,96)] : Array (IP))[i.val]!

def edges (i : Fin 45) : Fin 30 × Fin 30 :=
  (#[(0,9), (0,25), (0,27), (1,2), (1,5), (1,6), (2,25), (2,28), (3,4), (3,23), (3,29), (4,5), (4,8), (5,18), (6,7), (6,10), (7,13), (7,19), (8,9), (8,12), (9,13), (10,11), (10,26), (11,12), (11,14), (12,16), (13,15), (14,17), (14,24), (15,17), (15,22), (16,20), (16,22), (17,18), (18,21), (19,20), (19,23), (20,21), (21,27), (22,28), (23,24), (24,25), (26,27), (26,29), (28,29)] : Array (Fin 30 × Fin 30))[i.val]!

def level (i : Fin 30) : ℕ :=
  (#[0, 3, 2, 4, 3, 4, 4, 3, 2, 1, 3, 4, 3, 2, 3, 3, 4, 4, 3, 4, 3, 2, 4, 3, 2, 1, 2, 1, 3, 3] : Array (ℕ))[i.val]!

def pairs : Finset (Fin 45 × Fin 45) := {(0,13), (0,39), (5,8), (5,39), (9,22), (11,39), (16,19), (17,21), (27,31), (28,35), (29,32), (41,42)}

def graph : SimpleGraph (Fin 30) where
  Adj a b := a ≠ b ∧ ∃ i, edges i = (min a b,max a b)
  symm := ⟨fun a b h => ⟨h.1.symm, by simpa only [min_comm b a,max_comm b a] using h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance : DecidableRel graph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ∃ i, edges i = (min a b,max a b)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pc : ∀ i j, p i=p j → i=j := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem vclear : ∀ i v, v ≠ (edges i).1 → v ≠ (edges i).2 →
    orient (p (edges i).1) (p (edges i).2) (p v) ≠ 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem nonparallel : ∀ i j, i<j →
    edgeDen p (edges i) (edges j) ≠ 0 ∨ edgeNum p (edges i) (edges j) ≠ 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem paircheck : ∀ i j, i<j →
    inside (edgeNum p (edges i) (edges j)) (edgeDen p (edges i) (edges j)) →
    inside (edgeNum' p (edges i) (edges j)) (edgeDen p (edges i) (edges j)) →
    (i,j) ∈ pairs := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem upper : drawsWithAtMost graph 12 := by
  classical
  have lab (e : DrawingEdge graph) : ∃ i, edges i = e.val := by
    simpa [min_eq_left e.property.1.le, max_eq_right e.property.1.le] using e.property.2.2
  let ix : DrawingEdge graph ↪ Fin 45 :=
    ⟨fun e => (lab e).choose,fun {a b} h =>
      Subtype.ext (((lab a).choose_spec.symm.trans (congrArg edges h)).trans (lab b).choose_spec)⟩
  exact draw_of_certificate graph p edges (fun _ _ => pc _ _) ix
    (fun e => (lab e).choose_spec) vclear nonparallel pairs (by decide +kernel) paircheck

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cubic : graph.IsRegularOfDegree 3 := by
  have calcDeg : ∀ i, (Finset.univ.filter (graph.Adj i)).card = 3 := by decide +kernel
  intro i
  simpa only [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] using calcDeg i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem connected : graph.Connected := by
  have step : ∀ i : Fin 30, i ≠ 0 → ∃ j, graph.Adj j i ∧ level j < level i := by decide +kernel
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := graph)).mpr
  refine ⟨0,fun i => ?_⟩
  induction i using (measure level).wf.induction with
  | h i ih =>
    by_cases hz : i=0
    · subst i; exact SimpleGraph.Reachable.refl _
    · obtain ⟨j,adj,lt⟩ := step i hz
      exact (ih j lt).trans adj.reachable

end FigureFive
theorem OMA.solution : OMA.R_arxiv_1804_10336_R1.H1 := by
  have transfer (L K : FigureFive.graph.LocallyFinite) :
      @SimpleGraph.IsRegularOfDegree _ FigureFive.graph L 3 →
      @SimpleGraph.IsRegularOfDegree _ FigureFive.graph K 3 := by
    have eq : L = K := Subsingleton.elim _ _
    subst K
    exact id
  refine ⟨FigureFive.graph,fun _ _ => Iff.rfl,FigureFive.connected,?_,FigureFive.upper⟩
  exact transfer _ _ FigureFive.cubic

