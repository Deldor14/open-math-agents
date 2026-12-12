import SquareTransfer
namespace TruncatedSquare.SquareBounds
/-- The state after a crossing is determined by the arrival port. The free
function T supplies subsequent counts. B accounts for a block of internal
steps which has not crossed by the cutoff. -/
def untilCross (u : Bool) (T : ℕ → Dir → ℕ) (B : Dir → Mask → ℕ) :
    ℕ → Dir → Mask → ℕ
  | 0,d,s => B d s
  | k+1,d,s =>
    (if d+1 ∈ s then 0 else untilCross u T B k (d+1) (insert (d+1) s)) +
    (if d+3 ∈ s then 0 else untilCross u T B k (d+3) (insert (d+3) s)) +
    (if allowed u d s then T k (d+2) else 0)

theorem stopAtCross (u : Bool) (n k : ℕ) (d : Dir) (s : Mask) :
    model u (n+k) d s = untilCross u (fun j e => model u (n+j) e {e}) (model u n) k d s := by
  induction k generalizing d s with
  | zero => rfl
  | succ k ih =>
    simp only [model,step,untilCross,allowed,← ih]
    split_ifs <;> rfl

/-- A list-valued version used solely for a 4-step coefficient certificate.
A left leaf has crossed with a remaining budget k. A right leaf is still
inside the initial square at the cutoff. -/
def leaves (u : Bool) : ℕ → Dir → Mask → List ((ℕ × Dir) ⊕ (Dir × Mask))
  | 0,d,s => [.inr (d,s)]
  | k+1,d,s =>
    (if d+1 ∈ s then [] else leaves u k (d+1) (insert (d+1) s)) ++
    (if d+3 ∈ s then [] else leaves u k (d+3) (insert (d+3) s)) ++
    (if allowed u d s then [.inl (k,d+2)] else [])

private theorem evaluate (u : Bool) (k : ℕ) (T : ℕ → Dir → ℕ) (B : Dir → Mask → ℕ)
    (d : Dir) (s : Mask) : untilCross u T B k d s =
    ((leaves u k d s).map (Sum.elim (fun p => T p.1 p.2) (fun p => B p.1 p.2))).sum := by
  induction k generalizing d s with
  | zero => simp [untilCross,leaves]
  | succ k ih =>
    rw [untilCross,leaves]
    simp only [List.map_append,List.sum_append]
    split_ifs <;> simp only [ih,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Sum.elim_inl,add_zero]

private def entrance (u : Bool) (d : Dir) : Prop := u = true ∨ 2 ≤ d.val
private instance (u d) : Decidable (entrance u d) := by unfold entrance; infer_instance

private def budgets (u : Bool) : List ℕ := if u then [0,0,1,1,2,2] else [0,1,1,2]

private theorem table : ∀ (u : Bool) (d : Dir), entrance u d →
    (∀ e ∈ leaves u 4 d {d}, ∃ t : Fin 3, ∃ p : Dir, entrance u p ∧ e = .inl (t.val,p)) ∧
    ((leaves u 4 d {d}).map (Sum.elim Prod.fst (fun _ => 999))).Perm (budgets u) := by
  decide

/-- Scalar renewal sequence after arrival in a new small square. -/
def renewal (u : Bool) : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => if u then 4 else 3
  | 3 => if u then 8 else 6
  | n+4 => (if u then 2 else 1)*renewal u n + 2*renewal u (n+1) +
           (if u then 2 else 1)*renewal u (n+2)

private theorem initial : ∀ (u : Bool) (d : Dir) (n : Fin 4),
    entrance u d → model u n.val d {d} = renewal u n.val := by decide

theorem renewalExact (u : Bool) (n : ℕ) (d : Dir) (hd : u = true ∨ 2 ≤ d.val) :
    model u n d {d} = renewal u n := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases small : n<4
    · exact initial u d ⟨n,small⟩ hd
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
      rw [stopAtCross u m 4, evaluate]
      obtain ⟨valid,perm⟩ := table u d hd
      let budget : ((ℕ × Dir) ⊕ (Dir × Mask)) → ℕ := Sum.elim Prod.fst (fun _ => 999)
      have replace :
          (leaves u 4 d {d}).map (Sum.elim (fun p => model u (m+p.1) p.2 {p.2})
            (fun p => model u m p.1 p.2)) =
          ((leaves u 4 d {d}).map budget).map (fun t => renewal u (m+t)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro e he
        obtain ⟨t,p,hp,rfl⟩ := valid e he
        exact ih (m+t.val) (by have := t.isLt; omega) p hp
      rw [replace, (perm.map (fun t => renewal u (m+t))).sum_eq]
      cases u <;> simp [budgets,renewal] <;> omega
end TruncatedSquare.SquareBounds
