import OMAStatements.S_arxiv_2211_14909
namespace PolyStatement
open OMA.S_arxiv_2211_14909
abbrev Cell := ℤ × ℤ
abbrev Shape := Finset Cell
def collection (n : ℕ) (A : Finset Shape) : Prop :=
  ∀ s, s ∈ A ↔ s.card=n ∧ IsPoly s
def height (s : Shape) : ℤ := if h : s.Nonempty then s.sup' h Prod.snd else 0
def displacements (s t : Shape) : Finset ℤ :=
  ((s.filter (fun a => a.2=height s)) ×ˢ (t.filter (fun b => b.2=0))).image (fun x => x.1.1-x.2.1)
def upperWidth (s : Shape) := ((s.filter (fun a => a.2=height s)).image Prod.fst).card
def lowerWidth (s : Shape) := ((s.filter (fun b => b.2=0)).image Prod.fst).card

def bounds : Prop :=
  (∀ n m : ℕ, ∀ A B : Finset Shape, collection (n+1) A → collection (m+1) B →
    (∑ s ∈ A, ∑ t ∈ B, (upperWidth s+lowerWidth t-1)) ≤
      (∑ s ∈ A, ∑ t ∈ B, (displacements s t).card) ∧
    (∑ s ∈ A, ∑ t ∈ B, (displacements s t).card) ≤ P (n+m+2)) ∧
  (∀ A : Finset Shape, collection 4 A →
    (∑ s ∈ A, ∑ t ∈ A, (displacements s t).card) = 893) ∧
  (∀ n : ℕ, 2 * P (n+1) ≤ P (n+2)) ∧
  (∀ n : ℕ, ∃ f : ({s : Shape // s.card=n+1 ∧ IsPoly s} × Bool) ↪
      {t : Shape // t.card=n+2 ∧ IsPoly t},
    ∀ q, ∃ a ∈ q.1.val,
      (∀ b ∈ q.1.val, b.2 < a.2 ∨ b.2=a.2 ∧ b.1≤a.1) ∧
      (f q).val = insert (if q.2 then (a.1,a.2+1) else (a.1+1,a.2)) q.1.val)
/-- Lower bound obtained by adding a rightward row followed by one cell
over its original tip, with disjoint contributions from all smaller areas. -/
def cumulative : Prop := ∀ n : ℕ,
    2 * P (n+1) + ∑ i ∈ Finset.range n, P (i+1) ≤ P (n+2)
end PolyStatement
