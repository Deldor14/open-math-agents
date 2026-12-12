import Param
import QCoords
open OMA.S_mo_314983 Set
namespace OnePlane

def qo (a b c : QPoint) : ℚ := (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)
def qd (a b c d : QPoint) : ℚ := (b 0-a 0)*(d 1-c 1)-(b 1-a 1)*(d 0-c 0)
def insideQ (x z : ℚ) : Prop := (0<x ∧ x<z) ∨ (z<x ∧ x<0)
def regularQ {n} (p : Fin n → QPoint) : Prop :=
  (∀ i j, i ≠ j → p i 0 ≠ p j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → qo (p i) (p j) (p k) ≠ 0

def crossesQ {n} (p : Fin n → QPoint) (i j k l : Fin n) : Prop :=
  i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧
    insideQ (qo (p i) (p k) (p l)) (qd (p i) (p j) (p k) (p l)) ∧
    insideQ (qo (p i) (p k) (p j)) (qd (p i) (p j) (p k) (p l))

def certificate {n} (G : SimpleGraph (Fin n)) (p : Fin n → QPoint) : Prop :=
  regularQ p ∧ ∀ i j k l u v, G.Adj i j → G.Adj k l → G.Adj u v →
    crossesQ p i j k l → crossesQ p i j u v → s(k,l)=s(u,v)

theorem lift_orient (a b c : QPoint) : orient (embed a) (embed b) (embed c) = (qo a b c : ℝ) := by
  unfold orient embed qo; push_cast; rfl

theorem lift_denom (a b c d : QPoint) : denom (embed a) (embed b) (embed c) (embed d) = (qd a b c d : ℝ) := by
  unfold denom embed qd; push_cast; rfl

theorem lift_regular {n} (p : Fin n → QPoint) : Regular (embed ∘ p) ↔ regularQ p := by
  unfold Regular regularQ; simp only [Function.comp_apply,lift_orient]
  constructor <;> rintro ⟨x,y⟩ <;> constructor
  · intro i j h e; apply x i j h; change (p i 0 : ℝ)=p j 0; exact_mod_cast e
  · intro i j k ij ik jk e; apply y i j k ij ik jk; exact_mod_cast e
  · intro i j h e; apply x i j h; change (p i 0 : ℝ)=p j 0 at e; exact_mod_cast e
  · intro i j k ij ik jk e; apply y i j k ij ik jk; exact_mod_cast e

private theorem lift_proper (a b c d : QPoint) : proper (embed a) (embed b) (embed c) (embed d) ↔
    insideQ (qo a c d) (qd a b c d) ∧ insideQ (qo a c b) (qd a b c d) := by
  simp only [proper,innerParam,insideQ,lift_orient,lift_denom]; norm_cast

theorem crossing_test {n} {p : Fin n → QPoint} (hr : Regular (embed ∘ p)) {i j k l : Fin n}
    (ij : i≠j) (kl : k≠l) (ne : s(k,l) ≠ s(i,j)) :
    crossesQ p i j k l ↔ (edgeInterior (embed ∘ p) s(i,j) ∩ edgeInterior (embed ∘ p) s(k,l)).Nonempty := by
  change _ ↔ (openSegment ℝ (embed (p i)) (embed (p j)) ∩ openSegment ℝ (embed (p k)) (embed (p l))).Nonempty
  constructor
  · rintro ⟨ik,_,jk,_,x,y⟩
    exact (proper_iff (Or.inr (hr.2 i k j ik ij jk.symm))).mp ((lift_proper ..).mpr ⟨x,y⟩)
  · intro meet
    obtain ⟨z,ze,zf⟩ := meet
    obtain ⟨ik,il,jk,jl⟩ := hr.apart ij kl ne ze zf
    exact ⟨ik,il,jk,jl,(lift_proper ..).mp ((proper_iff (Or.inr (hr.2 i k j ik ij jk.symm))).mpr ⟨z,ze,zf⟩)⟩

private theorem separate {n} {p : Fin n → QPoint} {i j k l : Fin n}
    (h : crossesQ p i j k l) : s(k,l) ≠ s(i,j) := by
  intro eq
  have hh : k=i ∨ k=j := Sym2.mem_iff.mp (eq ▸ (Sym2.mem_mk_left k l))
  exact hh.elim (fun f => h.1 f.symm) (fun f => h.2.2.1 f.symm)

theorem certify_iff {n} {G : SimpleGraph (Fin n)} {p : Fin n → QPoint} :
    certificate G p ↔ regularQ p ∧ IsOnePlaneDrawing G (embed ∘ p) := by
  constructor
  · rintro ⟨hr,cert⟩
    have reg := (lift_regular p).mpr hr
    refine ⟨hr,reg.injective,?_⟩
    intro e
    induction e using Sym2.ind with | _ i j =>
      intro e
      have ij : G.Adj i j := e
      constructor
      · rw [Set.disjoint_left]; rintro _ x ⟨k,rfl⟩; exact reg.off ij.ne k x
      · apply (Set.ncard_le_one).mpr
        intro f
        induction f using Sym2.ind with | _ k l =>
          rintro ⟨f,ne,m⟩ g
          induction g using Sym2.ind with | _ u v =>
            rintro ⟨g,ne',m'⟩
            have kl : G.Adj k l := f
            have uv : G.Adj u v := g
            exact cert _ _ _ _ _ _ ij kl uv ((crossing_test reg ij.ne kl.ne ne).mpr m)
              ((crossing_test reg ij.ne uv.ne ne').mpr m')
  · rintro ⟨hr,hd⟩
    have reg := (lift_regular p).mpr hr
    refine ⟨hr,?_⟩
    intro i j k l u v ij kl uv m m'
    apply (Set.ncard_le_one).mp (hd.2 s(i,j) ij).2 s(k,l) ?_ s(u,v) ?_
    · exact ⟨kl,separate m,(crossing_test reg ij.ne kl.ne (separate m)).mp m⟩
    · exact ⟨uv,separate m',(crossing_test reg ij.ne uv.ne (separate m')).mp m'⟩
end OnePlane
