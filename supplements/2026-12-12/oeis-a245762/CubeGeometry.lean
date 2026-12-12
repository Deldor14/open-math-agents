import CubeEncoding
import OMAStatements.S_oeis_a245762

namespace CubeEight
open OMA.S_oeis_a245762
abbrev Vertex := Dir → Bool
def word (x : ℕ) : Vertex := fun i => x.testBit i.val
def flip (x i : ℕ) := x ^^^ 2^i
def first (e : E) := word (base e)
def second (e : E) := word (flip (base e) (axis e))
def pair (e : E) := s(first e, second e)
noncomputable def selected (G : SimpleGraph Vertex) (e : E) : Bool := by
  classical exact decide (G.Adj (first e) (second e))

@[simp] theorem selected_iff (G : SimpleGraph Vertex) (e : E) :
    selected G e = true ↔ G.Adj (first e) (second e) := by classical simp [selected]

set_option maxRecDepth 8192 in
private theorem base_bound : ∀ e : E, base e < 256 := by decide +kernel
private theorem axis_bound (e : E) : axis e < 8 := by unfold axis; omega
private theorem flip_bound {x : ℕ} (h : x<256) (i : Dir) : flip x i.val < 256 :=
  Nat.xor_lt_two_pow (n:=8) h (Nat.pow_lt_pow_right (by decide) i.isLt)

private theorem flip_comm (x i j : ℕ) : flip (flip x i) j = flip (flip x j) i := by
  unfold flip
  rw [Nat.xor_assoc,Nat.xor_comm (2^i) (2^j),← Nat.xor_assoc]

private theorem at_flip (x : ℕ) (i j : Dir) :
    word (flip x i.val) j = if i=j then !(word x j) else word x j := by
  by_cases h : i=j
  · subst j; simp [word,flip,Nat.testBit_xor]
  · have H : i.val ≠ j.val := fun H => h (Fin.ext H)
    simp [word,flip,Nat.testBit_xor,H,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem key_orient : ∀ (u : Fin 256) (j : Dir),
    let e := key u.val j.val
    (base e = u.val ∧ flip (base e) (axis e) = flip u.val j.val) ∨
    (base e = flip u.val j.val ∧ flip (base e) (axis e) = u.val) := by decide +kernel

theorem pair_key {x : ℕ} (hx : x<256) (i : Dir) :
    pair (key x i.val) = s(word x,word (flip x i.val)) := by
  rcases key_orient ⟨x,hx⟩ i with ⟨A,B⟩ | ⟨A,B⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg word A, congrArg word B⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg word A, congrArg word B⟩)

private theorem adj_key {G : SimpleGraph Vertex} {x : ℕ} (hx : x<256) (i : Dir)
    (h : selected G (key x i.val)=true) : G.Adj (word x) (word (flip x i.val)) := by
  change s(word x,word (flip x i.val)) ∈ G.edgeSet
  rw [← pair_key hx]
  exact (selected_iff ..).mp h

private theorem fourCycle {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a≠c) (bd : b≠d) : HasC4 G := by
  refine ⟨a,.cons ab (.cons bc (.cons cd (.cons da .nil))),?_,rfl⟩
  have ab' := ab.ne
  have bc' := bc.ne
  have cd' := cd.ne
  have da' := da.ne
  simp [SimpleGraph.Walk.cons_isCycle_iff,SimpleGraph.Walk.isPath_def,
    ab',bc',cd',da',ac,bd,Ne.symm ab',Ne.symm da',Ne.symm ac]

theorem square_free_of_graph {G : SimpleGraph Vertex} (hG : ¬ HasC4 G) : SquareFree (selected G) := by
  intro e j distinct start
  by_contra! h
  let i : Dir := ⟨axis e,axis_bound e⟩
  let x := base e
  have ij : i ≠ j := fun H => distinct (congrArg Fin.val H)
  have every (b : E) (hb : b ∈ otherEdges e j) : selected G b = true := by
    exact Bool.eq_true_of_not_eq_false (h b hb)
  have h1 := adj_key (flip_bound (base_bound e) j) i (every _ (by simp [otherEdges,i,flip]))
  have h2 := adj_key (base_bound e) j (every _ (by simp [otherEdges]))
  have h3 := adj_key (flip_bound (base_bound e) i) j (every _ (by simp [otherEdges,i,flip]))
  change G.Adj (word (flip x j.val)) (word (flip (flip x j.val) i.val)) at h1
  rw [flip_comm x j.val i.val] at h1
  have diag : word x ≠ word (flip (flip x i.val) j.val) := by
    intro H
    have H' := congrFun H i
    simp [at_flip,Ne.symm ij] at H'
  have diag' : word (flip x i.val) ≠ word (flip x j.val) := by
    intro H
    have H' := congrFun H i
    simp [at_flip,Ne.symm ij] at H'
  exact hG (fourCycle ((selected_iff ..).mp start) h3 h1.symm h2.symm diag diag')

private def packWord (w : Vertex) : ℕ :=
  (w 0).toNat + 2*(w 1).toNat + 4*(w 2).toNat + 8*(w 3).toNat +
  16*(w 4).toNat + 32*(w 5).toNat + 64*(w 6).toNat + 128*(w 7).toNat
private theorem pack_word : ∀ x : Fin 256, packWord (word x.val) = x.val := by decide +kernel
private theorem words_cover : Function.Surjective (fun x : Fin 256 => word x.val) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h => Fin.ext
    ((pack_word x).symm.trans ((congrArg packWord h).trans (pack_word y))),by simp [Vertex,Dir]⟩).2

private theorem neighbor {x : ℕ} {w : Vertex} (h : hammingDist (word x) w = 1) :
    ∃ i : Dir, w = word (flip x i.val) := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have E (j : Dir) : word x j ≠ w j ↔ j=i := by
    have H := congrArg (fun s : Finset Dir => j ∈ s) hi
    simpa using Iff.of_eq H
  refine ⟨i,funext fun j => ?_⟩
  rw [at_flip]
  by_cases eq : i=j
  · subst j
    have diff := (E i).mpr rfl
    cases A : word x i <;> cases B : w i <;> simp_all
  · have same := not_not.mp (mt (E j).mp (Ne.symm eq))
    simp [eq,same]

theorem graph_covered {G : SimpleGraph Vertex} (sub : G ≤ hypercube 8) :
    G.edgeSet ⊆ pair '' {e | selected G e = true} := by
  rintro edge h
  induction edge using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨x,rfl⟩ := words_cover u
    have uv : G.Adj (word x.val) v := h
    obtain ⟨i,rfl⟩ := neighbor (sub uv)
    refine ⟨key x.val i.val,?_,pair_key x.isLt i⟩
    apply (selected_iff ..).mpr
    change pair (key x.val i.val) ∈ G.edgeSet
    rwa [pair_key x.isLt i]

end CubeEight
