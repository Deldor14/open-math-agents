import OMAReductions.R_arxiv_2211_14909_R1
import Mathlib

/-!
# Certified fixed-polyomino enumeration

The frontier search follows D. H. Redelmeier, Counting polyominoes: yet
another attack, Discrete Mathematics 36 (1981), 191–203. The least cell in
the catalogue convention is fixed at the origin. At each step choose the
first perimeter cell of the final shape and exclude the earlier candidates.
Connectedness guarantees that every strict extension crosses the frontier;
the two choices partition the exact target family. A spanning tree leaf
different from the origin proves completeness of the auxiliary finite layers.
The frontier stores previously discovered cells and still-available cells.
A final layer is counted by the length of the available list. Closed finite
computations use kernel reduction.
No values from a sequence table are assumed.
-/

namespace FixedPoly
open OMA.S_arxiv_2211_14909 SimpleGraph
abbrev Cell := ℤ × ℤ
abbrev Shape := Finset Cell

/-- Choose a leaf different from the root in a finite spanning tree. -/
theorem anchored_leaf {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (h : G.Connected) (r : V) :
    ∃ a : V, a ≠ r ∧ (G.induce {a}ᶜ).Connected ∧ ∃ b, G.Adj a b := by
  classical
  obtain ⟨T,le,tr⟩ := h.exists_isTree_le
  obtain ⟨x,y,ne,cx,cy⟩ := tr.exists_ne_and_degree_eq_one
  have pick : ∃ a, a ≠ r ∧ T.degree a = 1 := by
    by_cases hr : x=r
    · exact ⟨y,hr ▸ ne.symm,cy⟩
    · exact ⟨x,hr,cx⟩
  obtain ⟨a,ar,da⟩ := pick
  exact ⟨a,ar,(tr.connected.induce_compl_singleton_of_degree_eq_one da).mono (by tauto),
    h.preconnected.exists_adj_of_nontrivial a⟩

theorem poly_erase {S : Shape} (h : IsPoly S) (big : 1 < S.card) :
    ∃ a ∈ S, a ≠ (0:Cell) ∧ IsPoly (S.erase a) ∧ ∃ b ∈ S.erase a, grid.Adj a b := by
  classical
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using big)
  let r : S := ⟨0,h.1⟩
  obtain ⟨a,ar,conn,b,ab⟩ := anchored_leaf h.2.2 r
  have nz : a.val ≠ 0 := fun e => ar (Subtype.ext e)
  let f : ((grid.induce (S : Set Cell)).induce {a}ᶜ) →g
      grid.induce ((S.erase a.val : Shape) : Set Cell) :=
    { toFun := fun u => ⟨u.val.val, Finset.mem_erase.mpr
        ⟨fun eq => u.property (Subtype.ext eq),u.val.property⟩⟩
      map_rel' := fun p => p }
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp z.property
    exact ⟨⟨⟨z.val,mem⟩,fun eq => ne (congrArg Subtype.val eq)⟩,rfl⟩
  exact ⟨a.val,a.property,nz,⟨Finset.mem_erase.mpr ⟨nz.symm,h.1⟩,
    fun x hx => h.2.1 x (Finset.mem_of_mem_erase hx),conn.map f onto⟩,
    b.val,Finset.mem_erase.mpr ⟨fun e => ab.ne (Subtype.ext e.symm),b.property⟩,ab⟩

def good (c : Cell) : Prop := 0 < c.2 ∨ (c.2=0 ∧ 0 ≤ c.1)
instance (c : Cell) : Decidable (good c) := inferInstanceAs (Decidable (_ ∨ _))

theorem poly_insert {S : Shape} (h : IsPoly S) {a b : Cell}
    (ok : good a) (hb : b ∈ S) (ab : grid.Adj a b) : IsPoly (insert a S) := by
  classical
  refine ⟨Finset.mem_insert_of_mem h.1,?_,?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl|hs
    exact ok
    exact h.2.1 _ hs
  · have one : (grid.induce ({a} : Set Cell)).Preconnected := by
      intro x y
      have eq : x=y := Subsingleton.elim _ _
      subst y
      exact Reachable.rfl
    have H := grid.connected_induce_union one h.2.2.preconnected (Set.mem_singleton a) hb ab
    have sets : ((insert a S : Shape) : Set Cell) = {a} ∪ (S : Set Cell) := by ext; simp
    rw [sets]
    exact H
end FixedPoly

namespace FixedPoly
open OMA.S_arxiv_2211_14909

def neighbors (a : Cell) : Finset Cell :=
  {(a.1+1,a.2), (a.1-1,a.2), (a.1,a.2+1), (a.1,a.2-1)}

theorem mem_neighbors {a b : Cell} : a ∈ neighbors b ↔ grid.Adj a b := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  simp only [neighbors,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,grid,
    SimpleGraph.fromRel_adj,ne_eq]
  omega

def frontier (s : Shape) : Finset Cell :=
  (s.biUnion neighbors).filter (fun a => good a ∧ a ∉ s)

theorem mem_frontier {a : Cell} {s : Shape} : a ∈ frontier s ↔
    (∃ b ∈ s, grid.Adj a b) ∧ good a ∧ a ∉ s := by
  simp [frontier,mem_neighbors]

def children (s : Shape) : Finset Shape := (frontier s).image (fun a => insert a s)
def layer : ℕ → Finset Shape
  | 0 => {{0}}
  | n+1 => (layer n).biUnion children

theorem mem_layer (n : ℕ) (s : Shape) :
    s ∈ layer n ↔ s.card=n+1 ∧ IsPoly s := by
  induction n generalizing s with
  | zero =>
    have root : IsPoly ({0} : Shape) := by
      refine ⟨by simp,?_,?_⟩
      · simp
      · rw [Finset.coe_singleton]
        exact SimpleGraph.Connected.of_subsingleton
    simp only [layer,Finset.mem_singleton,zero_add]
    constructor
    · rintro rfl; exact ⟨by simp,root⟩
    · rintro ⟨card,poly⟩
      obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp card
      have := Finset.mem_singleton.mp poly.1
      subst a
      rfl
  | succ n ih =>
    simp only [layer,Finset.mem_biUnion,children,Finset.mem_image,mem_frontier]
    constructor
    · rintro ⟨t,ht,a,⟨⟨b,hb,ab⟩,ok,fresh⟩,rfl⟩
      obtain ⟨card,poly⟩ := (ih t).mp ht
      exact ⟨by rw [Finset.card_insert_of_notMem fresh,card],poly_insert poly ok hb ab⟩
    · rintro ⟨card,poly⟩
      obtain ⟨a,ha,_,hp,b,hb,ab⟩ := poly_erase poly (by omega)
      exact ⟨s.erase a,(ih _).mpr ⟨by rw [Finset.card_erase_of_mem ha,card]; omega,hp⟩,
        a,⟨⟨b,hb,ab⟩,poly.2.1 a ha,Finset.notMem_erase _ _⟩,Finset.insert_erase ha⟩

theorem number (n : ℕ) : P (n+1) = (layer n).card := by
  let e : {s : Shape // s.card=n+1 ∧ IsPoly s} ≃ ↥(layer n) :=
    Equiv.subtypeEquivRight (fun s => (mem_layer n s).symm)
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
end FixedPoly

namespace FixedPoly
open OMA.S_arxiv_2211_14909

def near (a : Cell) : List Cell :=
  [(a.1+1,a.2), (a.1-1,a.2), (a.1,a.2+1), (a.1,a.2-1)]

theorem mem_near {a b : Cell} : a ∈ near b ↔ grid.Adj a b := by
  rw [← mem_neighbors]
  simp [near,neighbors]

/-- Every proper subset containing a cell of a connected shape has an edge to its complement. -/
theorem boundary {t s : Shape} (h : IsPoly t) (inside : s ⊆ t) (proper : s ≠ t)
    (root : (0:Cell) ∈ s) : ∃ a ∈ t, a ∉ s ∧ ∃ b ∈ s, grid.Adj a b := by
  classical
  by_contra! no
  apply proper
  apply Finset.Subset.antisymm inside
  intro c hc
  let G := grid.induce (t : Set Cell)
  have closed {x y : t} (e : G.Adj x y) (hx : x.val ∈ s) : y.val ∈ s := by
    by_contra nh
    exact no y.val y.property nh x.val hx (show grid.Adj y.val x.val from e.symm)
  have walk {x y : t} (p : G.Walk x y) (hx : x.val ∈ s) : y.val ∈ s := by
    induction p with
    | nil => exact hx
    | cons e _ ih => exact ih (closed e hx)
  obtain ⟨p⟩ := h.2.2 (⟨0,h.1⟩ : t) (⟨c,hc⟩ : t)
  exact walk p root

end FixedPoly

namespace FixedPoly
open OMA.S_arxiv_2211_14909

def newNeighbors (a : Cell) (seen : List Cell) :=
  (near a).filter (fun b => decide (good b ∧ b ∉ seen))

theorem mem_new {a b : Cell} {seen : List Cell} : b ∈ newNeighbors a seen ↔
    grid.Adj b a ∧ good b ∧ b ∉ seen := by simp [newNeighbors,mem_near]

theorem near_nodup (a : Cell) : (near a).Nodup := by
  rcases a with ⟨x,y⟩
  simp [near,Prod.ext_iff] <;> omega

/-- Occupied, previously discovered, and still available cells, respectively. -/
structure Context (s : Shape) (seen r : List Cell) : Prop where
  occupied : ∀ b ∈ s, b ∈ seen
  pending : ∀ b ∈ r, b ∈ seen ∧ b ∉ s ∧ good b ∧ ∃ c ∈ s, grid.Adj b c
  discovered : ∀ b, good b → (∃ c ∈ s, grid.Adj b c) → b ∈ seen
  unique : r.Nodup

def fitsFront (s : Shape) (seen r : List Cell) (t : Shape) : Prop :=
  s ⊆ t ∧ ∀ b ∈ t, b ∈ seen → b ∈ s ∨ b ∈ r

variable {s : Shape} {seen r : List Cell} {a : Cell}
theorem Context.skip (h : Context s seen (a::r)) : Context s seen r :=
  ⟨h.occupied,fun b hb => h.pending b (List.mem_cons_of_mem _ hb),h.discovered,h.unique.tail⟩

theorem Context.take (h : Context s seen (a::r)) : Context (insert a s)
    (newNeighbors a seen ++ seen) (newNeighbors a seen ++ r) := by
  have ha := h.pending a List.mem_cons_self
  refine ⟨?_,?_,?_,?_⟩
  · intro b hb
    exact List.mem_append.mpr (Or.inr (by rcases Finset.mem_insert.mp hb with rfl|hs; exact ha.1; exact h.occupied b hs))
  · intro b hb
    rcases List.mem_append.mp hb with hn|hr
    · obtain ⟨adj,ok,ns⟩ := mem_new.mp hn
      exact ⟨List.mem_append.mpr (Or.inl hn),fun e => ns (by rcases Finset.mem_insert.mp e with rfl|bs; exact ha.1; exact h.occupied b bs),
        ok,a,Finset.mem_insert_self _ _,adj⟩
    · obtain ⟨bs,fresh,ok,c,hc,adj⟩ := h.skip.pending b hr
      have ne : b ≠ a := fun e => (List.nodup_cons.mp h.unique).1 (e ▸ hr)
      exact ⟨List.mem_append.mpr (Or.inr bs),by simpa [ne] using fresh,ok,c,Finset.mem_insert_of_mem hc,adj⟩
  · rintro b ok ⟨c,hc,adj⟩
    rcases Finset.mem_insert.mp hc with rfl|cs
    · by_cases old : b∈seen
      · exact List.mem_append.mpr (Or.inr old)
      · exact List.mem_append.mpr (Or.inl (mem_new.mpr ⟨adj,ok,old⟩))
    · exact List.mem_append.mpr (Or.inr (h.discovered b ok ⟨c,cs,adj⟩))
  · rw [List.nodup_append']
    exact ⟨(near_nodup a).filter _,h.skip.unique,fun b hn hr => (mem_new.mp hn).2.2 (h.skip.pending b hr).1⟩

theorem take_fits {t : Shape} :
    fitsFront (insert a s) (newNeighbors a seen ++ seen) (newNeighbors a seen ++ r) t ↔
      fitsFront s seen (a::r) t ∧ a∈t := by
  simp only [fitsFront,Finset.insert_subset_iff,Finset.mem_insert,List.mem_append,List.mem_cons]
  constructor
  · rintro ⟨⟨ha,ss⟩,cover⟩
    refine ⟨⟨ss,?_⟩,ha⟩
    intro b hb hbs
    rcases cover b hb (Or.inr hbs) with (e|hm)|(new|hr)
    · exact Or.inr (Or.inl e)
    · exact Or.inl hm
    · exact False.elim ((mem_new.mp new).2.2 hbs)
    · exact Or.inr (Or.inr hr)
  · rintro ⟨⟨ss,cover⟩,ha⟩
    refine ⟨⟨ha,ss⟩,?_⟩
    intro b hb hbs
    rcases hbs with hn|hs
    · exact Or.inr (Or.inl hn)
    · rcases cover b hb hs with mem|(e|mem) <;> tauto

theorem skip_fits (h : Context s seen (a::r)) {t : Shape} :
    fitsFront s seen r t ↔ fitsFront s seen (a::r) t ∧ a∉t := by
  have ha := h.pending a List.mem_cons_self
  have nr := (List.nodup_cons.mp h.unique).1
  simp only [fitsFront,List.mem_cons]
  constructor
  · rintro ⟨ss,cover⟩
    exact ⟨⟨ss,fun b hb bs => by have := cover b hb bs; tauto⟩,fun ht =>
      (cover a ht ha.1).elim ha.2.1 nr⟩
  · rintro ⟨⟨ss,cover⟩,neg⟩
    refine ⟨ss,?_⟩
    intro b ht bs
    have ne : b ≠ a := fun e => neg (e ▸ ht)
    have := cover b ht bs
    tauto
end FixedPoly

namespace FixedPoly
open scoped Classical
open OMA.S_arxiv_2211_14909

def loop (f : List Cell → List Cell → ℕ) (seen : List Cell) : List Cell → ℕ
  | [] => 0
  | a::r =>
    let ns := newNeighbors a seen
    f (ns++seen) (ns++r) + loop f seen r

def run : ℕ → List Cell → List Cell → ℕ
  | 0,_,_ => 1
  | 1,_,r => r.length
  | k+2,seen,r => loop (run (k+1)) seen r

private theorem run_one (seen r : List Cell) : loop (run 0) seen r = r.length := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change 1 + loop (run 0) seen r = r.length+1
    rw [ih,Nat.add_comm]

theorem run_succ (k : ℕ) (seen r : List Cell) : run (k+1) seen r = loop (run k) seen r := by
  cases k with
  | zero => exact (run_one ..).symm
  | succ k => rfl

theorem run_correct (k N : ℕ) (s : Shape) (seen r : List Cell) (hc : Context s seen r)
    (poly : IsPoly s) (len : s.card+k=N+1) :
    run k seen r = ((layer N).filter (fitsFront s seen r)).card := by
  classical
  induction k generalizing s seen r with
  | zero =>
    have card : s.card=N+1 := by omega
    have mem := (mem_layer N s).mpr ⟨card,poly⟩
    have eq : (layer N).filter (fitsFront s seen r) = {s} := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨ht,f⟩
        exact (Finset.eq_of_subset_of_card_le f.1 (by rw [card,((mem_layer ..).mp ht).1])).symm
      · rintro rfl
        exact ⟨mem,le_rfl,fun _ hb _ => Or.inl hb⟩
    simp [run,eq]
  | succ k ih =>
    rw [run_succ]
    induction r with
    | nil =>
      have empty : (layer N).filter (fitsFront s seen []) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht,ft⟩ := Finset.mem_filter.mp ht
        obtain ⟨card,pt⟩ := (mem_layer ..).mp ht
        have ne : s ≠ t := by intro e; rw [e,card] at len; omega
        obtain ⟨a,at',fresh,c,cs,adj⟩ := boundary pt ft.1 ne poly.1
        have old := hc.discovered a (pt.2.1 a at') ⟨c,cs,adj⟩
        exact (ft.2 a at' old).elim fresh (by simp)
      rw [empty]; rfl
    | cons a r recurse =>
      have ha := hc.pending a List.mem_cons_self
      obtain ⟨b,hb,ab⟩ := ha.2.2.2
      let E := (layer N).filter (fitsFront s seen (a::r))
      have takeEq : E.filter (fun t => a∈t) =
          (layer N).filter (fitsFront (insert a s) (newNeighbors a seen ++ seen) (newNeighbors a seen ++ r)) := by
        ext t; simp only [E,Finset.mem_filter,take_fits,and_assoc]
      have skipEq : E.filter (fun t => a∉t) = (layer N).filter (fitsFront s seen r) := by
        ext t; simp only [E,Finset.mem_filter,skip_fits hc,and_assoc]
      rw [loop,ih (insert a s) _ _ hc.take (poly_insert poly ha.2.2.1 hb ab)
        (by rw [Finset.card_insert_of_notMem ha.2.1]; omega),recurse hc.skip,← takeEq,← skipEq]
      exact Finset.card_filter_add_card_filter_not _

def rootSeen : List Cell := [0,(1,0),(0,1)]
def rootPending : List Cell := [(1,0),(0,1)]
theorem run_root (k : ℕ) : run k rootSeen rootPending = P (k+1) := by
  classical
  have hc : Context {0} rootSeen rootPending := by
    refine ⟨by simp [rootSeen],?_,?_,by decide⟩
    · intro b hb
      simp only [rootPending,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl <;> refine ⟨by decide,by decide,by decide,0,by simp,?_⟩ <;>
        apply mem_near.mp <;> decide
    · rintro b ok ⟨c,hc,adj⟩
      obtain rfl := Finset.mem_singleton.mp hc
      have := mem_near.mpr adj
      rcases b with ⟨x,y⟩
      simp [rootSeen,near,good,Prod.ext_iff] at this ok ⊢
      omega
  have poly := ((mem_layer 0 ({0} : Shape)).mp (by simp [layer])).2
  rw [run_correct k k {0} _ _ hc poly (by simp; omega),number]
  congr 1
  apply Finset.filter_true_of_mem
  intro t ht
  have h0 : (0:Cell)∈t := ((mem_layer ..).mp ht).2.1
  refine ⟨Finset.singleton_subset_iff.mpr h0,?_⟩
  intro b _ inSeen
  simpa [rootSeen,rootPending] using inSeen
end FixedPoly

namespace FixedPoly
open OMA.S_arxiv_2211_14909
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem initialSmall : ∀ i : Fin 7, run i.val rootSeen rootPending = [1,2,6,19,63,216,760][i.val]! := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem initial8 : run 7 rootSeen rootPending = 2725 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem initial9 : run 8 rootSeen rootPending = 9910 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem initial10 : run 9 rootSeen rootPending = 36446 := by decide +kernel
end FixedPoly

theorem OMA.solution : OMA.R_arxiv_2211_14909_R1.H1 := by
  intro i
  rw [← FixedPoly.run_root]
  fin_cases i
  · exact FixedPoly.initialSmall 0
  · exact FixedPoly.initialSmall 1
  · exact FixedPoly.initialSmall 2
  · exact FixedPoly.initialSmall 3
  · exact FixedPoly.initialSmall 4
  · exact FixedPoly.initialSmall 5
  · exact FixedPoly.initialSmall 6
  · exact FixedPoly.initial8
  · exact FixedPoly.initial9
  · exact FixedPoly.initial10
