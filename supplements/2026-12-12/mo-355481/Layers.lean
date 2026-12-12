import Ball
open OMA.S_mo_355481 Finset
namespace ReverseBall
variable {n : ℕ}

def inside (A : ArcSet n) (x : Fin n) (i : ℕ) :=
  A.filter (fun e => e.1 ∈ ball A x i)

def cross (A : ArcSet n) (x : Fin n) (i : ℕ) :=
  A.filter (fun e => e.1 ∉ ball A x i ∧ e.2 ∈ ball A x i)

lemma inc (A : ArcSet n) (x : Fin n) (i : ℕ) :
    (inside A x i).card + (cross A x i).card ≤ (inside A x (i+1)).card := by
  have dis : Disjoint (inside A x i) (cross A x i) := by
    refine disjoint_left.mpr ?_
    intro e he hf
    exact (mem_filter.mp hf).2.1 (mem_filter.mp he).2
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro e he
  rcases mem_union.mp he with h|h
  · obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ha,grow A x i hb⟩
  · obtain ⟨ha,_,hb⟩ := mem_filter.mp h
    apply mem_filter.mpr
    refine ⟨ha,?_⟩
    rw [ball]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e.2,hb,ha⟩)

lemma many {A : ArcSet n} {q : ℕ} (cy : ∃ l, HasCycleOfLength A l)
    (long : ∀ l, HasCycleOfLength A l → q < l) :
    ∃ x, ∀ i < q, 0 < (cross A x i).card := by
  obtain ⟨_,t,rfl,v,hv⟩ := cy
  refine ⟨v 0,?_⟩
  intro i hi
  by_contra hn
  have step : ∀ j, v j ∉ ball A (v 0) i → v (j+1) ∉ ball A (v 0) i := by
    intro j h h'
    exact hn (card_pos.mpr ⟨_,mem_filter.mpr ⟨hv j,h,h'⟩⟩)
  have hy : v (0+1) ∈ ball A (v 0) i := by
    by_contra h
    exact advance (fun j => v j ∉ ball A (v 0) i) step _ h 0 (center _ _ _)
  obtain ⟨l,hl,c⟩ := close (hv 0) hy
  exact (not_lt.mpr (hl.trans hi)) (long l c)

lemma middle (L M : ℕ) (hL : 0 < L) (V b : ℕ → ℕ)
    (inc : ∀ i, V i + b i ≤ V (i+1)) (pos : ∀ i < 3*L, 0 < b i)
    (hi : ∀ i, V i ≤ M) :
    ∃ i, L ≤ V i ∧ V i + L ≤ M ∧ L * b i ≤ M := by
  have step : ∀ i d, i+d ≤ 3*L → V i + d ≤ V (i+d) := by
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
  by_contra! h
  have aux : ∀ d ≤ L, (M+1)*d ≤ L*V (L+d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      have low := step 0 (L+d) (by omega)
      have high := step (L+d) L (by omega)
      have u := hi (L+d+L)
      simp only [zero_add] at low
      have big := h (L+d) (by omega) (by omega)
      have ih' := ih (by omega)
      have pay := Nat.mul_le_mul_left L (inc (L+d))
      rw [Nat.mul_add] at pay
      rw [Nat.mul_succ,← Nat.add_assoc L d 1]
      omega
  have bad := (aux L le_rfl).trans (Nat.mul_le_mul_left _ (hi _))
  rw [Nat.mul_comm L M] at bad
  exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self M) hL)) bad

end ReverseBall
