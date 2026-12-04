import OMAReductions.R_oeis_a003313_R1

/-! A complete prefix search through length six. No monotonicity of the
chain is used: two arbitrary earlier terms may be added, even if they agree. -/
namespace AdditionChainPrefix
open OMA.S_oeis_a003313

private def lower (x : ℕ) := Nat.log 2 x + Nat.clog 2 (binaryWeight x)

private def sums (xs : List ℕ) : List ℕ :=
  (xs.flatMap fun a => xs.map (a + ·)).dedup

private theorem sum_mem {xs : List ℕ} {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) :
    a + b ∈ sums xs := by
  simp only [sums,List.mem_dedup,List.mem_flatMap,List.mem_map]
  exact ⟨a,ha,b,hb,rfl⟩

private def test (d x : ℕ) := decide (x ≤ 31 → lower x ≤ d)

private def certify : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0,d,x,_ => test d x
  | f+1,d,x,xs => test d x && (sums (x::xs)).all fun y => certify f (d+1) y (x::xs)

private theorem follow {n r : ℕ} {c : ℕ → ℕ} (chain : IsAdditionChain n r c)
    (end_bound : n ≤ 31) (fuel : ℕ) :
    ∀ d xs, d ≤ r → r ≤ d+fuel → (∀ i ≤ d, c i ∈ c d :: xs) →
      certify fuel d (c d) xs = true → lower n ≤ r := by
  induction fuel with
  | zero =>
    intro d xs dr rd _ checked
    have eq : d=r := by omega
    subst d
    simpa [certify,test,chain.2.1,end_bound] using checked
  | succ fuel ih =>
    intro d xs dr rd earlier checked
    obtain ⟨here,children⟩ := Bool.and_eq_true_iff.mp checked
    by_cases done : d = r
    · subst d
      simpa [test,chain.2.1,end_bound] using here
    obtain ⟨i,hi,j,hj,sum⟩ := chain.2.2 (d+1) (by omega) (by omega)
    have next : c (d+1) ∈ sums (c d :: xs) := by
      rw [sum]
      exact sum_mem (earlier i (by omega)) (earlier j (by omega))
    apply ih (d+1) (c d::xs) (by omega) (by omega) _ (List.all_eq_true.mp children _ next)
    intro k hk
    by_cases last : k=d+1
    · simp [last]
    · exact List.mem_cons_of_mem _ (earlier k (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked : certify 6 0 1 [] = true := by decide +kernel

private theorem cap : ∀ n : Fin 32, lower n.val ≤ 7 := by decide +kernel

theorem finite_bound {n r : ℕ} {c : ℕ → ℕ} (hn : n ≤ 31) (h : IsAdditionChain n r c) :
    lower n ≤ r := by
  by_cases small : r ≤ 6
  · apply follow h hn 6 0 [] (by omega) (by omega)
    · intro i hi
      have : i=0 := by omega
      simp [this]
    · simpa only [h.1] using checked
  · exact (cap ⟨n,by omega⟩).trans (by omega)

end AdditionChainPrefix

theorem OMA.solution : OMA.R_oeis_a003313_R1.H1 := by
  intro n _ hn r c chain
  exact AdditionChainPrefix.finite_bound hn chain
