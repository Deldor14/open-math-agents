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

/- A finite certificate for a straight-line drawing. A listed pair identifies an ordinary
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
namespace CrossAverage
open scoped BigOperators
open CrossPlane
abbrev Q := Fin 4 ↪ Fin 10
abbrev P := Equiv.Perm (Fin 10)
def moved (σ : P) (x : Q) : Q := x.trans σ.toEmbedding

theorem uniform_sum (W : Q → ℕ) (x : Q) :
    Fintype.card Q * (∑ σ : P, W (moved σ x)) =
    Fintype.card P * (∑ y : Q, W y) := by
  classical
  have same (y : Q) : (∑ σ : P, W (moved σ y)) = ∑ σ : P, W (moved σ x) := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair x y x.injective y.injective
    let r : P ≃ P := Equiv.mulRight τ
    calc
      _ = ∑ σ : P, W (moved (r σ) x) := by
        apply Finset.sum_congr rfl
        intro σ _
        congr 1
        apply Function.Embedding.ext
        intro i
        change σ (y i) = σ (τ (x i))
        rw [hτ]
      _ = _ := r.sum_comp (fun ρ => W (moved ρ x))
  have byPerm (σ : P) : (∑ y : Q, W (moved σ y)) = ∑ y : Q, W y :=
    (Equiv.embeddingCongr (Equiv.refl (Fin 4)) σ).sum_comp W
  calc
    _ = ∑ y : Q, ∑ σ : P, W (moved σ y) := by simp [same]
    _ = ∑ σ : P, ∑ y : Q, W (moved σ y) := Finset.sum_comm
    _ = _ := by simp [byPerm]

end CrossAverage
namespace CrossAverage
open CrossPlane
def template (i : Fin 10) : IP :=
  (#[(360,93),(407,42),(156,307),(29,239),(225,437),(225,286),(232,471),(211,288),(215,349),(89,260)] : Array IP)[i.val]!
def raw (a b c d : Fin 10) : ℕ :=
  let e := (a,b)
  let f := (c,d)
  let z := edgeDen template e f
  if inside (edgeNum template e f) z ∧ inside (edgeNum' template e f) z then 1 else 0
def weight (q : Q) : ℕ := raw (q 0) (q 1) (q 2) (q 3)
private abbrev Quad := (Fin 10 × Fin 10) × (Fin 10 × Fin 10)
private def good (q : Quad) : Prop :=
  q.1.1≠q.1.2 ∧ q.1.1≠q.2.1 ∧ q.1.1≠q.2.2 ∧ q.1.2≠q.2.1 ∧ q.1.2≠q.2.2 ∧ q.2.1≠q.2.2
private instance (q : Quad) : Decidable (good q) := by unfold good; infer_instance
private abbrev R := {q : Quad // good q}
private def equivQ : R ≃ Q where
  toFun := fun ⟨q,h⟩ => ⟨![q.1.1,q.1.2,q.2.1,q.2.2], by
    rcases h with ⟨ab,ac,ad,bc,bd,cd⟩
    intro i j hh; fin_cases i <;> fin_cases j <;> simp_all⟩
  invFun x := ⟨((x 0,x 1),(x 2,x 3)), x.injective.ne (by decide),x.injective.ne (by decide),
    x.injective.ne (by decide),x.injective.ne (by decide),x.injective.ne (by decide),x.injective.ne (by decide)⟩
  left_inv := fun _ => rfl
  right_inv := by
    intro x; apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cardQ : Fintype.card Q = 5040 := by
  rw [← Fintype.card_congr equivQ]
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem total : ∑ q : Q, weight q = 512 := by
  rw [← equivQ.sum_comp weight]
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem template_inj : ∀ i j, template i=template j → i=j := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem clear : ∀ a b c, a≠b → a≠c → b≠c →
    orient (template a) (template b) (template c) ≠ 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lines : ∀ a b c d : Fin 10, a ≠ b → c ≠ d → (a≠c ∨ b≠d) → (a≠d ∨ b≠c) →
    edgeDen template (a,b) (c,d) ≠ 0 ∨ edgeNum template (a,b) (c,d) ≠ 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem distinct_if_cross : ∀ a b c d, raw a b c d ≠ 0 →
    a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem point_bound (a b c d : Fin 10) :
    5040 * (∑ σ : P, raw (σ a) (σ b) (σ c) (σ d)) ≤ Fintype.card P * 512 := by
  let v : Fin 4 → Fin 10 := ![a,b,c,d]
  by_cases hv : Function.Injective v
  · have eq := uniform_sum weight ⟨v,hv⟩
    rw [cardQ,total] at eq
    exact eq.le
  · have z (σ : P) : raw (σ a) (σ b) (σ c) (σ d) = 0 := by
      by_contra hn
      obtain ⟨ab,ac,ad,bc,bd,cd⟩ := distinct_if_cross _ _ _ _ hn
      apply hv
      have ab' := σ.injective.ne_iff.mp ab
      have ac' := σ.injective.ne_iff.mp ac
      have ad' := σ.injective.ne_iff.mp ad
      have bc' := σ.injective.ne_iff.mp bc
      have bd' := σ.injective.ne_iff.mp bd
      have cd' := σ.injective.ne_iff.mp cd
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [v]
    simp [z]
end CrossAverage
namespace CrossAverage
open CrossPlane OMA.S_arxiv_1804_10336
open scoped BigOperators Classical
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem edge_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 3) (hn : n≤10) : Fintype.card (DrawingEdge G) ≤ 15 := by
  classical
  let ix : DrawingEdge G ↪ ↥G.edgeFinset := ⟨fun e => ⟨s(e.val.1,e.val.2), by
    simpa using e.property.2⟩,by
    intro e f h
    rcases Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h) with h|h
    · exact Subtype.ext h
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      have he := e.property.1
      have hf := f.property.1
      change e.val.1=f.val.2 at h₁
      change e.val.2=f.val.1 at h₂
      omega⟩
  have count := Fintype.card_le_of_embedding ix
  simp only [Fintype.card_coe] at count
  have deg := G.sum_degrees_eq_twice_card_edges
  simp only [reg.degree_eq, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_id] at deg
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem below_eleven {g total c : ℕ} (hg : 0<g) (cap : c≤105)
    (bound : 5040*total ≤ c*(g*512)) : ¬ g*11≤total := by
  intro hi
  have up := Nat.mul_le_mul_right (g*512) cap
  have lo := Nat.mul_le_mul_left 5040 hi
  nlinarith only [lo.trans (bound.trans up),hg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem some_good {Ω I : Type} [Fintype Ω] [Nonempty Ω]
    (cand : Finset I) (hcand : cand.card ≤ 105) (cost : Ω → I → ℕ)
    (each : ∀ i, 5040*(∑ σ : Ω, cost σ i) ≤ Fintype.card Ω*512) :
    ∃ σ : Ω, (∑ i ∈ cand, cost σ i) ≤ 10 := by
  classical
  have bound : 5040*(∑ σ : Ω, ∑ i ∈ cand, cost σ i) ≤ cand.card*(Fintype.card Ω*512) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    simpa using Finset.sum_le_sum (s:=cand) (fun i _ => each i)
  by_contra! h
  apply below_eleven Fintype.card_pos hcand bound
  calc
    _ = ∑ _σ : Ω, (11 : ℕ) := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
    _ ≤ _ := Finset.sum_le_sum (fun (σ : Ω) _ => h σ)

/- Average the edge-pair counts over all placements in the same ten-point template. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem small_upper {n : ℕ} (G : SimpleGraph (Fin n)) (reg : G.IsRegularOfDegree 3)
    (hn : n≤10) : drawsWithAtMost G 10 := by
  classical
  let m := Fintype.card (DrawingEdge G)
  have hm : m≤15 := edge_count G reg hn
  let ix := Fintype.equivFin (DrawingEdge G)
  let es (i : Fin m) := (ix.symm i).val
  let f : Fin n ↪ Fin 10 := Fin.castLEEmb hn
  let pts (σ : P) (i : Fin n) := template (σ (f i))
  let cost (σ : P) (ij : Fin m × Fin m) :=
    raw (σ (f (es ij.1).1)) (σ (f (es ij.1).2)) (σ (f (es ij.2).1)) (σ (f (es ij.2).2))
  let cand := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij => ij.1 < ij.2
  have hcand : cand.card ≤ 105 := by
    let big := (Finset.univ : Finset (Fin 15 × Fin 15)).filter fun ij => ij.1 < ij.2
    have cap : big.card=105 := by decide +kernel
    rw [← cap]
    let inc := Fin.castLEEmb hm
    exact Finset.card_le_card_of_injOn (fun ij => (inc ij.1,inc ij.2))
      (by intro ij h; simpa [big,cand,inc] using h)
      (by intro x _ y _ h
          exact Prod.ext (inc.injective (congrArg Prod.fst h)) (inc.injective (congrArg Prod.snd h)))
  have each (ij : Fin m × Fin m) : 5040*(∑ σ : P, cost σ ij) ≤ Fintype.card P*512 :=
    point_bound _ _ _ _
  obtain ⟨σ,hσ⟩ := some_good cand hcand cost each
  let keep := cand.filter (fun ij => cost σ ij = 1)
  have hk : keep.card ≤ 10 := by
    have h : ∀ ij ∈ cand, (if cost σ ij = 1 then 1 else 0) ≤ cost σ ij := by
      intro ij _; split <;> omega
    exact le_trans (by simpa only [Finset.sum_boole, nsmul_eq_mul, Nat.cast_id,
      mul_one] using Finset.sum_le_sum h) hσ
  have hi : Function.Injective (pts σ) := (fun _ _ h => f.injective (σ.injective (template_inj _ _ h)))
  have inj := σ.injective.comp f.injective
  refine draw_of_certificate G (pts σ) es hi ix.toEmbedding (fun e => by simp [es]) ?_ ?_ keep hk ?_
  · intro i v ha hb
    exact clear _ _ _ (inj.ne (ix.symm i).property.1.ne) (inj.ne ha.symm) (inj.ne hb.symm)
  · intro i j lt
    apply lines
    · exact inj.ne (ix.symm i).property.1.ne
    · exact inj.ne (ix.symm j).property.1.ne
    · by_contra! h
      exact lt.ne (ix.symm.injective (Subtype.ext (Prod.ext (inj h.1) (inj h.2))))
    · by_contra! h
      have eq1 := inj h.1
      have eq2 := inj h.2
      have h1 := (ix.symm i).property.1
      have h2 := (ix.symm j).property.1
      change (es i).1 < (es i).2 at h1
      change (es j).1 < (es j).2 at h2
      omega
  · intro i j lt h1 h2
    refine Finset.mem_filter.mpr ⟨by simpa [cand] using lt,?_⟩
    change (if _ then 1 else 0) = 1
    exact if_pos ⟨h1,h2⟩
end CrossAverage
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

/- Endpoints on one line, parabolas above or below it. The entire certificate is integral. -/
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
open OMA.S_arxiv_1804_10336
theorem OMA.solution : OMA.R_arxiv_1804_10336_R1.H3 := by
  intro n G cubic good
  rcases good with small|cert
  · obtain ⟨p,arcs,inj,clear,C,h,all⟩ := CrossAverage.small_upper G cubic small
    exact ⟨p,arcs,inj,clear,C,h.trans (by decide),all⟩
  · obtain ⟨m,ord,ix,b,page,C,spec,uniq,cap,cover⟩ := cert
    exact TwoPages.draw_book G ord ix b page spec uniq C cap cover

