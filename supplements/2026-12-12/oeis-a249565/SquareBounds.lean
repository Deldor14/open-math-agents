import Costante
import Mathlib.Tactic

/-! Local comparison for self-avoiding walks on the truncated square lattice.
The count, its transitivity and its connective limit are those of
Deldor14 desk note 1091536. Only the current small square is retained.
For the lower comparison every crossing goes east or north. For the upper
comparison the walk can revisit a square after leaving it, with a fresh mask.
-/
namespace TruncatedSquare.SquareBounds
open OMA.S_oeis_a249565
open TruncatedSquare
abbrev Dir := Fin 4
abbrev Mask := Finset Dir
def atPort (v : Vertex) (d : Dir) : Vertex := (v.1,v.2.1,d)
def cross (v : Vertex) : Vertex :=
  let (x,y,d) := v
  match d.val with
  | 0 => (x+1,y,d+2)
  | 1 => (x,y+1,d+2)
  | 2 => (x-1,y,d+2)
  | _ => (x,y-1,d+2)

private theorem ports (v : Vertex) : neighbors v =
    [atPort v (v.2.2+1),atPort v (v.2.2+3),cross v] := by
  obtain ⟨x,y,d⟩ := v
  fin_cases d <;> rfl
private theorem back (v : Vertex) : cross (cross v) = v := by
  obtain ⟨x,y,d⟩ := v
  fin_cases d <;> simp [cross]
private theorem acrossDir (v : Vertex) : (cross v).2.2 = v.2.2+2 := by
  obtain ⟨x,y,d⟩ := v
  fin_cases d <;> rfl

def step (upper : Bool) (f : Dir → Mask → ℕ) (d : Dir) (s : Mask) : ℕ :=
  (if d+1 ∈ s then 0 else f (d+1) (insert (d+1) s)) +
  (if d+3 ∈ s then 0 else f (d+3) (insert (d+3) s)) +
  (if (if upper then s.card ≠ 1 else d.val < 2) then f (d+2) {d+2} else 0)

def model (upper : Bool) : ℕ → Dir → Mask → ℕ
  | 0, _, _ => 1
  | n+1,d,s => step upper (model upper n) d s

private def term (n : ℕ) (s : List Vertex) (v : Vertex) : ℕ :=
  if v ∈ s then 0 else countFrom n v (v::s)

private theorem three (n : ℕ) (v : Vertex) (u : List Vertex) :
    countFrom (n+1) v u = term n u (atPort v (v.2.2+1)) +
      term n u (atPort v (v.2.2+3)) + term n u (cross v) := by
  rw [recurrence,ports]
  simp [total,term,Nat.add_assoc]

private def Upper (v : Vertex) (s : Mask) (u : List Vertex) : Prop :=
  v.2.2 ∈ s ∧ (∀ e ∈ s, atPort v e ∈ u) ∧ (s.card = 1 → cross v ∈ u)

private theorem upperTurn {v : Vertex} {s : Mask} {u : List Vertex}
    (h : Upper v s u) (e : Dir) (fresh : e ∉ s) :
    Upper (atPort v e) (insert e s) (atPort v e ::u) := by
  refine ⟨Finset.mem_insert_self _ _,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | mem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.2.1 _ mem)
  · have hs := Finset.card_pos.mpr (show s.Nonempty from ⟨_,h.1⟩)
    rw [Finset.card_insert_of_notMem fresh]
    omega

private theorem upperAcross {v : Vertex} {s : Mask} {u : List Vertex}
    (h : Upper v s u) : Upper (cross v) {(cross v).2.2} (cross v ::u) := by
  refine ⟨Finset.mem_singleton_self _,?_,?_⟩
  · intro e he
    rw [Finset.mem_singleton.mp he]
    exact List.mem_cons_self
  · intro _
    rw [back]
    exact List.mem_cons_of_mem _ (h.2.1 _ h.1)

theorem upperCount (n : ℕ) (v : Vertex) (s : Mask) (u : List Vertex)
    (h : Upper v s u) : countFrom n v u ≤ model true n v.2.2 s := by
  induction n generalizing v s u with
  | zero => rfl
  | succ n ih =>
    have turnLe (e : Dir) : term n u (atPort v e) ≤
        (if e ∈ s then 0 else model true n e (insert e s)) := by
      by_cases he : e ∈ s
      · simp [he,term,h.2.1 _ he]
      · simp only [he,if_false,term]
        split_ifs
        · exact Nat.zero_le _
        · exact ih _ _ _ (upperTurn h e he)
    have crossLe : term n u (cross v) ≤
        (if s.card ≠ 1 then model true n (v.2.2+2) {v.2.2+2} else 0) := by
      by_cases hs : s.card = 1
      · simp [hs,term,h.2.2 hs]
      · simp only [hs,ne_eq,not_false_eq_true,if_true,term]
        split_ifs
        · exact Nat.zero_le _
        · simpa only [acrossDir] using ih _ _ _ (upperAcross h)
    rw [three]
    exact Nat.add_le_add (Nat.add_le_add (turnLe _) (turnLe _)) crossLe

private def height (v : Vertex) : ℤ := v.1+v.2.1
private def Lower (v : Vertex) (s : Mask) (u : List Vertex) : Prop :=
  ∀ w ∈ u, height w < height v ∨ (∃ e ∈ s, w = atPort v e)

private theorem lowerTurn {v : Vertex} {s : Mask} {u : List Vertex}
    (h : Lower v s u) (e : Dir) : Lower (atPort v e) (insert e s) (atPort v e ::u) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr ⟨_,Finset.mem_insert_self _ _,rfl⟩
  · rcases h w hw with lt | ⟨j,hj,rfl⟩
    · exact Or.inl lt
    · exact Or.inr ⟨_,Finset.mem_insert_of_mem hj,rfl⟩

private theorem higher {v : Vertex} (h : v.2.2.val < 2) : height v < height (cross v) := by
  obtain ⟨x,y,d⟩ := v
  fin_cases d <;> simp_all [cross,height]

private theorem lowerOld {v : Vertex} {s : Mask} {u : List Vertex} (h : Lower v s u)
    {w : Vertex} (hw : w∈u) : height w ≤ height v := by
  rcases h w hw with lt | ⟨e,_,rfl⟩
  · exact lt.le
  · rfl

theorem lowerCount (n : ℕ) (v : Vertex) (s : Mask) (u : List Vertex)
    (h : Lower v s u) : model false n v.2.2 s ≤ countFrom n v u := by
  induction n generalizing v s u with
  | zero => rfl
  | succ n ih =>
    have turnLe (e : Dir) : (if e ∈ s then 0 else model false n e (insert e s)) ≤
        term n u (atPort v e) := by
      by_cases he : e ∈ s
      · simp [he]
      · have fresh : atPort v e ∉ u := by
          intro H
          rcases h _ H with lt | ⟨j,hj,eq⟩
          · exact (lt_irrefl _ lt)
          · have eqDir : e = j := congrArg (fun w : Vertex => w.2.2) eq
            exact he (eqDir ▸ hj)
        simp only [he,if_false,term,fresh]
        exact ih _ _ _ (lowerTurn h e)
    have crossLe : (if v.2.2.val < 2 then model false n (v.2.2+2) {v.2.2+2} else 0) ≤
        term n u (cross v) := by
      by_cases east : v.2.2.val < 2
      · have lt := higher east
        have fresh : cross v ∉ u := fun hw => (not_le_of_gt lt) (lowerOld h hw)
        have good : Lower (cross v) {(cross v).2.2} (cross v::u) := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact Or.inr ⟨_,Finset.mem_singleton_self _,rfl⟩
          · exact Or.inl (lt_of_le_of_lt (lowerOld h hw) lt)
        simpa [term,fresh,east,acrossDir] using ih _ _ _ good
      · simp [east]
    rw [three]
    exact Nat.add_le_add (Nat.add_le_add (turnLe _) (turnLe _)) crossLe

/-- First step separates the two edges on the small square from the crossing edge. -/
theorem firstUpper (n : ℕ) : a (n+1) ≤
    model true n 1 {0,1} + model true n 3 {0,3} + model true n 2 {2} := by
  let v : Vertex := (0,0,0)
  have L := upperCount n (atPort v 1) {0,1} [atPort v 1,v] (by unfold Upper; decide)
  have R := upperCount n (atPort v 3) {0,3} [atPort v 3,v] (by unfold Upper; decide)
  have C := upperCount n (cross v) {2} [cross v,v] (by unfold Upper; decide)
  change countFrom (n+1) v [v] ≤ _
  rw [three]
  change term n [v] (atPort v 1) + term n [v] (atPort v 3) + term n [v] (cross v) ≤ _
  have bound (z : Vertex) : term n [v] z ≤ countFrom n z [z,v] := by
    unfold term
    split_ifs <;> first | exact Nat.zero_le _ | rfl
  exact Nat.add_le_add (Nat.add_le_add ((bound _).trans L) ((bound _).trans R)) ((bound _).trans C)

/-- A walk entering its first square at the west port is a walk from a catalog vertex. -/
theorem firstLower (n : ℕ) : model false n 2 {2} ≤ a n := by
  let v : Vertex := (0,0,2)
  rw [← starts n v]
  refine lowerCount n v {2} [v] ?_
  intro w hw
  have E : w = v := List.mem_singleton.mp hw
  subst w
  exact Or.inr ⟨2,Finset.mem_singleton_self _,rfl⟩
end TruncatedSquare.SquareBounds
