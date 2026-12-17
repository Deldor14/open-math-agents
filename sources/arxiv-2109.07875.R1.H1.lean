import OMAReductions.R_arxiv_2109_07875_R1
/-!
# Rotation of cut-open Hamiltonian cycles
For the cylinder of arXiv:2109.07875 (Bodroža-Pantić et al.), the signed seam count of a rotated rectangular walk telescopes. Every interior cut is crossed by a spanning walk. These facts recover the unused seam and prove injectivity for undirected edge sets.
-/
namespace GridSeam
open SimpleGraph
abbrev V (m n : ℕ) := Fin (m+1) × Fin (n+3)
abbrev R (m n : ℕ) := (pathGraph (m+1)).boxProd (pathGraph (n+3))
abbrev C (m n : ℕ) := (pathGraph (m+1)).boxProd (cycleGraph (n+3))
def rot {m n} (k : Fin (n+3)) : V m n ≃ V m n :=
  (Equiv.refl _).prodCongr (Equiv.addRight k)
theorem rot_apply {m n} (k : Fin (n+3)) (v : V m n) : rot k v = (v.1,v.2+k) := rfl
def roll {m n} (k : Fin (n+3)) : R m n →g C m n where
  toFun := rot k
  map_rel' := by
    intro x y h
    rcases boxProd_adj.mp h with ⟨h,e⟩|⟨h,e⟩
    · exact boxProd_adj.mpr (.inl ⟨h,congrArg (· + k) e⟩)
    · apply boxProd_adj.mpr; right; refine ⟨?_,e⟩
      have hh := cycleGraph_adj'.mp (pathGraph_le_cycleGraph h)
      simpa only [rot_apply,add_sub_add_right_eq_sub] using (cycleGraph_adj'.mpr (by
        simpa only [add_sub_add_right_eq_sub] using hh) : (cycleGraph (n+3)).Adj (x.2+k) (y.2+k))
theorem roll_bij {m n} (k : Fin (n+3)) : Function.Bijective (@roll m n k) := (rot k).bijective
def jump {m n} (x y : V m n) : ℤ :=
  if x.1=y.1 then
    if x.2.val+1=n+3 ∧ y.2.val=0 then 1
    else if x.2.val=0 ∧ y.2.val+1=n+3 then -1 else 0
  else 0
def level {n} (k j : Fin (n+3)) : ℤ := if n+3 ≤ j.val+k.val then 1 else 0
private theorem add_val {n} (u k : Fin (n+3)) :
    (u+k).val = if u.val+k.val<n+3 then u.val+k.val else u.val+k.val-(n+3) := by
  rw [Fin.val_add]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : n+3 ≤ u.val+k.val),Nat.mod_eq_of_lt (by omega)]
theorem jump_roll {m n} (k : Fin (n+3)) {x y : V m n} (h : (R m n).Adj x y) :
    jump (rot k x) (rot k y) = level k y.2 - level k x.2 := by
  rcases boxProd_adj.mp h with ⟨hv,eq⟩|⟨hj,eq⟩
  · simp only [jump,rot_apply,if_neg hv.ne,eq,sub_self]
  · have hh := pathGraph_adj.mp hj
    simp only [jump,rot_apply,eq,if_true,level,add_val]
    split_ifs <;> omega
theorem jump_sum {m n} (k : Fin (n+3)) {x y : V m n} (w : (R m n).Walk x y) :
    ((w.map (roll k)).darts.map (fun d => jump d.fst d.snd)).sum =
      level k y.2 - level k x.2 := by
  induction w with
  | nil => simp
  | cons h w ih =>
    simp only [Walk.map_cons,Walk.darts_cons,List.map_cons,List.sum_cons]
    change jump (rot k _) (rot k _) + _ = _
    rw [jump_roll k h, ih]; omega
end GridSeam

namespace GridSeam
open SimpleGraph
def hit {m n} (E : Set (Sym2 (V m n))) (q : Fin (n+3)) : Prop :=
  ∃ x y : V m n, s(x,y) ∈ E ∧ x.2=q ∧ y.2=q+1
private theorem same_side {α : Type} {G : SimpleGraph α} {x y : α} (w : G.Walk x y)
    (side : α → Prop) (h : ∀ a b, s(a,b) ∈ w.edgeSet → (side a ↔ side b)) :
    ∀ z ∈ w.support, side x ↔ side z := by
  induction w with
  | nil => simp
  | @cons a b c adj p ih =>
    have ab := h a b (by simp)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · rfl
    · exact ab.trans (ih (fun u v hv => h u v (by simp [hv])) z hz)
private theorem next_val {n} (q : Fin (n+3)) (hq : q.val+1<n+3) :
    (q+1).val=q.val+1 := by rw [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt hq]
theorem hit_iff {m n} {v : V m n} (w : (R m n).Walk v v) (hw : w.IsHamiltonianCycle)
    (q : Fin (n+3)) : hit w.edgeSet q ↔ q.val+1<n+3 := by
  constructor
  · rintro ⟨a,b,he,ha,hb⟩
    by_contra! h
    have top : q.val+1=n+3 := by omega
    have zero : (q+1).val=0 := by rw [Fin.val_add,Fin.val_one,top,Nat.mod_self]
    have adj := boxProd_adj.mp (w.adj_of_mem_edges he)
    rcases adj with ⟨_,eq⟩|⟨adj,_⟩
    · rw [ha,hb] at eq
      have := congrArg Fin.val eq
      omega
    · have h' := pathGraph_adj.mp adj
      rw [ha,hb,zero] at h'; omega
  · intro hq
    have hnext := next_val q hq
    by_contra no
    let side (a : V m n) := a.2.val ≤ q.val
    have go (a b : V m n) (he : s(a,b) ∈ w.edgeSet) : side a ↔ side b := by
      have adj := boxProd_adj.mp (w.adj_of_mem_edges he)
      rcases adj with ⟨_,eq⟩|⟨adj,_⟩
      · simp only [side,eq]
      have h := pathGraph_adj.mp adj
      constructor <;> intro ha <;> by_contra hb
      · exact no ⟨a,b,he,Fin.ext (by unfold side at *; omega),Fin.ext (by unfold side at *; omega)⟩
      · exact no ⟨b,a,by rwa [Sym2.eq_swap],Fin.ext (by unfold side at *; omega),Fin.ext (by unfold side at *; omega)⟩
    have allside := same_side w side go
    let lo : V m n := (0,q)
    let hi : V m n := (0,q+1)
    have h₀ : side lo := le_rfl
    have h₁ := (allside hi (hw.mem_support hi)).mp ((allside lo (hw.mem_support lo)).mpr h₀)
    change (q+1).val ≤ q.val at h₁
    omega
def spun {m n} (k : Fin (n+3)) (E : Set (Sym2 (V m n))) := Sym2.map (rot k) '' E
theorem hit_spun {m n} (E : Set (Sym2 (V m n))) (q k : Fin (n+3)) :
    hit (spun k E) (q+k) ↔ hit E q := by
  constructor
  · rintro ⟨a,b,⟨e,he,eq⟩,ha,hb⟩
    induction e using Sym2.ind with
    | h u v =>
      rcases (Sym2.mk_eq_mk_iff (p:=(rot k u,rot k v)) (q:=(a,b))).mp eq with eq|eq
      · have au := congrArg Prod.fst eq
        have bv := congrArg Prod.snd eq
        change rot k u = a at au
        change rot k v = b at bv
        subst a; subst b
        exact ⟨u,v,he,add_right_cancel ha,add_right_cancel (by simpa only [rot_apply,add_right_comm q k 1] using hb : v.2+k=(q+1)+k)⟩
      · have av := congrArg Prod.snd eq
        have bu := congrArg Prod.fst eq
        change rot k v = a at av
        change rot k u = b at bu
        subst a; subst b
        exact ⟨v,u,by rwa [Sym2.eq_swap],add_right_cancel ha,add_right_cancel (by simpa only [rot_apply,add_right_comm q k 1] using hb : u.2+k=(q+1)+k)⟩
  · rintro ⟨u,v,he,hu,hv⟩
    refine ⟨rot k u,rot k v,⟨s(u,v),he,rfl⟩,?_,?_⟩
    · change u.2+k=q+k; rw [hu]
    · change v.2+k=q+k+1; rw [hv,add_right_comm]
end GridSeam

open private rectangle cylinder GridVertex cycleCount winding total rectangular contractible noncontractible from OMAStatements.S_arxiv_2109_07875
namespace GridSeam
open SimpleGraph
def rectSets (m n : ℕ) : Set (Set (Sym2 (V m n))) :=
 {E | ∃ (x : V m n) (w : (R m n).Walk x x), w.IsHamiltonianCycle ∧ True ∧ w.edgeSet = E}
def cylSets (m n : ℕ) : Set (Set (Sym2 (V m n))) :=
 {E | ∃ (x : V m n) (w : (C m n).Walk x x), w.IsHamiltonianCycle ∧
   (w.darts.map (fun d => jump d.fst d.snd)).sum = 0 ∧ w.edgeSet = E}
theorem in_cylinder {m n} {E : Set (Sym2 (V m n))} (h : E ∈ rectSets m n) (k : Fin (n+3)) :
    spun k E ∈ cylSets m n := by
  obtain ⟨x,w,hw,_,rfl⟩ := h
  refine ⟨_,w.map (roll k),hw.map (roll_bij k),?_,?_⟩
  · rw [jump_sum,sub_self]
  · exact w.edgeSet_map _
theorem recover {m n} {E F : Set (Sym2 (V m n))} (he : E ∈ rectSets m n)
    (hf : F ∈ rectSets m n) {k l : Fin (n+3)} (eq : spun k E=spun l F) : k=l ∧ E=F := by
  obtain ⟨x,w,hw,_,rfl⟩ := he
  obtain ⟨y,z,hz,_,rfl⟩ := hf
  let top : Fin (n+3) := ⟨n+2,by omega⟩
  have no : ¬hit (spun k w.edgeSet) (top+k) := by
    rw [hit_spun,hit_iff w hw]; change ¬n+2+1<n+3; omega
  have kl : k=l := by
    by_contra ne
    let j := top+k-l
    have jend : j+l=top+k := sub_add_cancel _ _
    have different : j≠top := by
      intro h; rw [h] at jend
      exact ne (add_left_cancel jend).symm
    have below : j.val+1<n+3 := by
      have hh : j.val≠n+2 := fun h => different (Fin.ext h)
      omega
    have yes := (hit_spun z.edgeSet j l).mpr ((hit_iff z hz j).mpr below)
    rw [jend,←eq] at yes
    exact no yes
  subst l
  exact ⟨rfl,(Set.image_injective.mpr (rot k).toEmbedding.sym2Map.injective) eq⟩
/-- Each rectangular Hamiltonian edge set produces one distinct zero-winding edge set
for each possible missing seam of the cylinder. -/
theorem seam_lower (m n : ℕ) :
    (n+3)*rectangular m (n+3) ≤ contractible m (n+3) := by
  classical
  let source := (Set.univ : Set (Fin (n+3))) ×ˢ rectSets m n
  let f (z : Fin (n+3) × Set (Sym2 (V m n))) := spun z.1 z.2
  have result := Set.ncard_le_ncard_of_injOn (s:=source) (t:=cylSets m n) f
    (fun z hz => in_cylinder hz.2 z.1)
    (fun a ha b hb eq => Prod.ext (recover ha.2 hb.2 eq).1 (recover ha.2 hb.2 eq).2)
  change (n+3)*(rectSets m n).ncard ≤ (cylSets m n).ncard
  simpa only [source,Set.ncard_prod,Set.ncard_univ,Nat.card_fin] using result
end GridSeam

theorem OMA.solution : OMA.R_arxiv_2109_07875_R1.H1 := by
  intro m n hn
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3, by omega⟩
  exact GridSeam.seam_lower m k
