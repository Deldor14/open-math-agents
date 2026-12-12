import OMAStatements.S_arxiv_1809_10938

/-! Supplemental statements against the unmodified Gowers–Janzer catalogue definitions. -/
namespace TensorBounds
open OMA.S_arxiv_1809_10938
open scoped BigOperators

private def dot {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) : ZMod 2 :=
  ∑ j : (∀ i, Fin (n i)), R j * T j

private def chi {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) : ℝ :=
  if dot R T = 0 then 1 else -1

private noncomputable def outputs {d : ℕ} {n : Fin (d+1) → ℕ} (R : Tensor n) : ℕ :=
  Nat.card (Set.range (fun (v : Fin (n 0) → ZMod 2) (j : ∀ i : Fin d, Fin (n i.succ)) =>
    ∑ k, v k * R (Fin.cases k j)))

def contractionBound : Prop := ∀ {d : ℕ} {n : Fin (d+1) → ℕ} (R : Tensor n),
  (outputs R - 1) * Fintype.card (Factors n) ≤
  outputs R * 2^d *
    (Finset.univ.filter (fun u : Factors n => dot R (pureTensor u) = 1)).card

def secondWeight : Prop := ∀ {d : ℕ} {n : Fin d → ℕ} (R : Tensor n), R ≠ 0 →
  (¬∃ z, R = pureTensor z) → 3 * Fintype.card (Factors n) ≤
  2 * 2^d * (Finset.univ.filter (fun u : Factors n => dot R (pureTensor u) = 1)).card

def minimizers : Prop := ∀ {d : ℕ} {n : Fin d → ℕ} (R : Tensor n), R ≠ 0 →
  (2^d * (Finset.univ.filter (fun u : Factors n => dot R (pureTensor u) = 1)).card =
    Fintype.card (Factors n) ↔ ∃ z, R = pureTensor z)

noncomputable def localization : Prop := by
  classical
  exact ∀ {d : ℕ} {n : Fin d → ℕ} {η : ℝ} (A : Set (Tensor n)), ClosedAt A η →
    let a := (Set.toFinite A).toFinset
    let M : ℝ := Fintype.card (Factors n)
    let U : ℝ := ({u : Factors n | ∀ i, u i ≠ 0}.ncard : ℝ)
    (3*M - (2:ℝ)^d*(1-η)*U) * Fintype.card (Tensor n) * a.card ≤
      M*(3*(a.card : ℝ)^2 + ∑ R ∈ Finset.univ.filter (fun R : Tensor n =>
        R ≠ 0 ∧ ∃ z, R = pureTensor z), (∑ x ∈ a, chi R x)^2)

def density : Prop := ∀ {d : ℕ} {n : Fin d → ℕ} {η : ℝ} (A : Set (Tensor n)),
  ClosedAt A η → (∀ z : Factors n, pureTensor z ≠ 0 →
    (∑ x ∈ (Set.toFinite A).toFinset, chi (pureTensor z) x) = 0) →
  let M : ℝ := Fintype.card (Factors n)
  let U : ℝ := ({u : Factors n | ∀ i, u i ≠ 0}.ncard : ℝ)
  (3*M - (2:ℝ)^d*(1-η)*U) * Fintype.card (Tensor n) ≤ 3*M*A.ncard
def sharp : Prop := ∀ k : ℕ, ∃ R : Tensor (fun _ : Fin (k+2) => 2),
  (Finset.univ.filter (fun u : Factors (fun _ : Fin (k+2) => 2) =>
    dot R (pureTensor u) = 1)).card = 6*2^k ∧
  Fintype.card (Factors (fun _ : Fin (k+2) => 2)) = 16*4^k
end TensorBounds
