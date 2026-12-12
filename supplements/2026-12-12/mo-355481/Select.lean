import Profile
open Real
namespace ReverseBall

lemma select {L M : ℕ} (hL : 0 < L) (V b : ℕ → ℕ)
    (inc : ∀ i, V i+b i ≤ V (i+1)) (pos : ∀ i < 4*L, 0 < b i)
    (cap : ∀ i, V i ≤ M)
    {z a : ℝ} (hz : 1 ≤ z) (bound : log M - log L ≤ z)
    (ha : 0 < a) (small : a*z ≤ 1) (cost : (L:ℝ)*a = 8*(1+log z)) :
    ∃ i, L ≤ V i ∧ V i + L ≤ M ∧
      let w := min (V i : ℝ) ((M:ℝ) - V i)
      (b i : ℝ) ≤ a * (w * (log M - log w)) := by
  have dist : ∀ i d, i+d ≤ 4*L → V i + d ≤ V (i+d) := by
    intro i d
    induction d with
    | zero => simp
    | succ d ih =>
      intro h
      have := ih (by omega)
      have := inc (i+d)
      have := pos (i+d) (by omega)
      rw [← Nat.add_assoc i d 1]
      omega
  have inner (i : ℕ) (l : L ≤ i) (r : i ≤ 3*L) : L ≤ V i ∧ V i + L ≤ M := by
    have low := dist 0 i (by omega)
    simp only [zero_add] at low
    have high := (dist i L (by omega)).trans (cap _)
    omega
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have step (i : ℕ) : (b i : ℝ) ≤ (V (i+1) : ℝ) - V i := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast inc i
  have mono : Monotone V := monotone_nat_of_le_succ (fun i => (Nat.le_add_right _ _).trans (inc i))
  by_contra neg
  have bad (i : ℕ) (l : L ≤ i) (r : i ≤ 3*L) :
      let w := min (V i : ℝ) ((M:ℝ) - V i)
      a * (w * (log M - log w)) ≤ (V (i+1) : ℝ) - V i := by
    obtain ⟨hl,hr⟩ := inner i l r
    exact (le_of_not_ge (fun h => neg ⟨i,hl,hr,h⟩)).trans (step i)
  by_cases mid : 2*V (2*L) ≤ M
  · have half (i : ℕ) (hi : i ≤ L) : 2 * (V (L+i) : ℝ) ≤ M := by
      have := mono (show L+i ≤ 2*L by omega)
      exact_mod_cast (show 2*V (L+i) ≤ M by omega)
    apply no_fast hL' hz bound ha small cost (fun i => (V (L+i) : ℝ)) _ half
    · intro i _
      exact_mod_cast mono (show L+i ≤ L+(i+1) by omega)
    · intro i hi
      left
      have q := bad (L+i) (by omega) (by omega)
      dsimp only at q
      rw [min_eq_left (by linarith [half i hi.le])] at q
      simpa only [Nat.add_assoc] using q
    intro i hi
    exact_mod_cast (inner (L+i) (by omega) (by omega)).1
  · have half (i : ℕ) (hi : i ≤ L) : 2 * ((M:ℝ) - V (3*L-i)) ≤ M := by
      have t := mono (show 2*L ≤ 3*L-i by omega)
      have h : (M:ℝ) ≤ 2 * (V (3*L-i) : ℝ) := by exact_mod_cast (show M ≤ 2*V (3*L-i) by omega)
      linarith
    apply no_fast hL' hz bound ha small cost (fun i => (M:ℝ) - V (3*L-i)) _ half
    · intro i _
      exact sub_le_sub_left (by exact_mod_cast mono (show 3*L-(i+1) ≤ 3*L-i by omega)) _
    · intro i hi
      right
      have q := bad (3*L-(i+1)) (by omega) (by omega)
      dsimp only at q
      rw [min_eq_right (by linarith [half (i+1) hi]),
          show 3*L-(i+1)+1 = 3*L-i by omega] at q
      linarith
    intro i hi
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast (inner (3*L-i) (by omega) (by omega)).2
end ReverseBall
