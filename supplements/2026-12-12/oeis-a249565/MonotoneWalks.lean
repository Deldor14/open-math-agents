import SquareRenewal
namespace TruncatedSquare.SquareBounds
open OMA.S_oeis_a249565
/-- Walks on the catalog graph with their full visited lists. Internal steps
are unrestricted, while inter-square steps must increase x+y. -/
def monotoneWalks : ℕ → Vertex → List Vertex → ℕ
  | 0,_,_ => 1
  | n+1,v,used =>
    let along := fun (e : Dir) =>
      let w := atPort v e
      if w ∈ used then 0 else monotoneWalks n w (w::used)
    along (v.2.2+1) + along (v.2.2+3) +
    (if v.2.2.val < 2 ∧ cross v ∉ used then monotoneWalks n (cross v) (cross v::used) else 0)

private def level (v : Vertex) : ℤ := v.1+v.2.1
private def agrees (v : Vertex) (s : Mask) (used : List Vertex) : Prop :=
  (∀ e, atPort v e ∈ used ↔ e ∈ s) ∧ (∀ w ∈ used, level w ≤ level v)

private theorem nextLevel {v : Vertex} (h : v.2.2.val < 2) : level v < level (cross v) := by
  obtain ⟨x,y,d⟩ := v
  fin_cases d <;> simp_all [cross,level]

private theorem turnAgrees {v : Vertex} {s : Mask} {u : List Vertex} (h : agrees v s u) (e : Dir) :
    agrees (atPort v e) (insert e s) (atPort v e::u) := by
  constructor
  · intro j
    change (atPort v j ∈ atPort v e::u) ↔ _
    simp only [List.mem_cons,Finset.mem_insert,h.1]
    have eq : atPort v j = atPort v e ↔ j=e := by simp [atPort]
    rw [eq]
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rfl
    · exact h.2 _ hw

private theorem enterAgrees {v : Vertex} {s : Mask} {u : List Vertex} (h : agrees v s u)
    (lt : level v < level (cross v)) : agrees (cross v) {(cross v).2.2} (cross v::u) := by
  constructor
  · intro j
    have fresh : atPort (cross v) j ∉ u := fun hw => (not_le_of_gt lt) (h.2 (atPort (cross v) j) hw)
    simp only [List.mem_cons,fresh,or_false,Finset.mem_singleton]
    constructor
    · exact fun E => congrArg (fun w : Vertex => w.2.2) E
    · rintro rfl; rfl
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rfl
    · exact (h.2 _ hw).trans lt.le

theorem monotoneModel (n : ℕ) (v : Vertex) (s : Mask) (u : List Vertex)
    (h : agrees v s u) : monotoneWalks n v u = model false n v.2.2 s := by
  induction n generalizing v s u with
  | zero => rfl
  | succ n ih =>
    rw [monotoneWalks,model,step]
    simp only [Bool.false_eq_true,if_false]
    have T (e : Dir) :
        (if atPort v e ∈ u then 0 else monotoneWalks n (atPort v e) (atPort v e::u)) =
        (if e ∈ s then 0 else model false n e (insert e s)) := by
      simp only [h.1]
      split_ifs
      · rfl
      · exact ih _ _ _ (turnAgrees h e)
    rw [T,T]
    by_cases east : v.2.2.val < 2
    · have lt := nextLevel east
      have fresh : cross v ∉ u := fun hw => (not_le_of_gt lt) (h.2 _ hw)
      simp only [east,fresh,not_false_eq_true,and_self,if_true]
      have E : (cross v).2.2 = v.2.2+2 := by
        obtain ⟨x,y,d⟩ := v
        fin_cases d <;> rfl
      rw [ih _ _ _ (enterAgrees h lt),E]
    · simp [east]

theorem monotoneExact (n : ℕ) :
    monotoneWalks n (0,0,2) [(0,0,2)] = renewal false n := by
  rw [← renewalExact false n 2 (Or.inr (by decide))]
  refine monotoneModel n (0,0,2) {2} [(0,0,2)] ?_
  constructor
  · intro e; simp [atPort]
  · intro w hw; have eq := List.mem_singleton.mp hw; subst w; rfl
end TruncatedSquare.SquareBounds
