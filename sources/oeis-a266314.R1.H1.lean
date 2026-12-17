import OMAReductions.R_oeis_a266314_R1

-- Credit: @Deldor14
-- OEIS A266314, exponent 3. Andrew Adler's five polynomial identities
-- appear in Crux Mathematicorum 27 (2001), p. 430, in Hojoo Lee's remark.
-- Source: https://cms.math.ca/wp-content/uploads/crux-pdfs/CRUXv27n7.pdf#page=14
-- The positivity issue was noted on the parent board (note 787400).
-- For -1 ≤ t ≤ 3 we give positive triples directly. Outside that interval
-- the two square coordinates are nonzero and the cube base is positive.

private def represented (m : ℤ) : Prop :=
  ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x^3 = y^2 + z^2

private lemma fromIdentity (m x y z : ℤ) (hx : 0 < x) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : m + x^3 = y^2 + z^2) : represented m :=
  ⟨x, |y|, |z|, hx, abs_pos.mpr hy, abs_pos.mpr hz, by rw [sq_abs, sq_abs, he]⟩

private lemma outside (t : ℤ) (h : t ≤ -2 ∨ 4 ≤ t) :
    4 ≤ t^2 ∧ 4*t ≤ t^2 ∧ (t ≤ -2 ∧ t^3 ≤ -2*t^2 ∨ 4 ≤ t ∧ 4*t^2 ≤ t^3) := by
  rcases h with h | h
  · exact ⟨by nlinarith, by nlinarith, Or.inl ⟨h, by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)]⟩⟩
  · exact ⟨by nlinarith, by nlinarith, Or.inr ⟨h, by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)]⟩⟩

private lemma oddCase (t : ℤ) : represented (2*t + 1) := by
  by_cases h : t ≤ -2 ∨ 4 ≤ t
  · obtain ⟨hs, hd, hc⟩ := outside t h
    refine fromIdentity _ (t^2 - 2*t) (t^3 - 3*t^2 + t) (t^2 - t - 1) ?_ ?_ ?_ (by ring)
    · linarith
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro he <;> nlinarith
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro he <;> nlinarith
  · have lo : -1 ≤ t := by omega
    have hi : t ≤ 3 := by omega
    interval_cases t
    · exact ⟨3, 1, 5, by decide⟩
    · exact ⟨1, 1, 1, by decide⟩
    · exact ⟨5, 8, 8, by decide⟩
    · exact ⟨2, 2, 3, by decide⟩
    · exact ⟨1, 2, 2, by decide⟩

private lemma twiceOdd (t : ℤ) : represented (4*t + 2) := by
  by_cases h : t ≤ -2 ∨ 4 ≤ t
  · obtain ⟨hs, hd, hc⟩ := outside t h
    refine fromIdentity _ (2*t^2 - 2*t - 1) (2*t^3 - 2*t^2 - t) (2*t^3 - 4*t^2 - t + 1) ?_ ?_ ?_ (by ring)
    · linarith
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro he <;> nlinarith
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro he <;> nlinarith
  · have lo : -1 ≤ t := by omega
    have hi : t ≤ 3 := by omega
    interval_cases t
    · exact ⟨3, 3, 4, by decide⟩
    · exact ⟨2, 1, 3, by decide⟩
    · exact ⟨7, 5, 18, by decide⟩
    · exact ⟨2, 3, 3, by decide⟩
    · exact ⟨3, 4, 5, by decide⟩

private lemma fourOdd (t : ℤ) : represented (8*t + 4) := by
  by_cases h : t ≤ -2 ∨ 4 ≤ t
  · obtain ⟨hs, hd, hc⟩ := outside t h
    refine fromIdentity _ (t^2 + 1) (t^3 + t + 2) (t^2 - 2*t - 1) ?_ ?_ ?_ (by ring)
    · linarith
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro he <;> nlinarith
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro he <;> nlinarith
  · have lo : -1 ≤ t := by omega
    have hi : t ≤ 3 := by omega
    interval_cases t
    · exact ⟨6, 4, 14, by decide⟩
    · exact ⟨1, 1, 2, by decide⟩
    · exact ⟨1, 2, 3, by decide⟩
    · exact ⟨5, 1, 12, by decide⟩
    · exact ⟨1, 2, 5, by decide⟩

private lemma eightOdd (t : ℤ) : represented (16*t + 8) := by
  by_cases h : t ≤ -2 ∨ 4 ≤ t
  · obtain ⟨hs, hd, hc⟩ := outside t h
    refine fromIdentity _ (2*t^2 - 4*t) (2*t^3 - 8*t^2 + 4*t + 2) (2*t^3 - 4*t^2 - 2) ?_ ?_ ?_ (by ring)
    · linarith
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro he <;> nlinarith
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro he <;> nlinarith
  · have lo : -1 ≤ t := by omega
    have hi : t ≤ 3 := by omega
    interval_cases t
    · exact ⟨5, 6, 9, by decide⟩
    · exact ⟨4, 6, 6, by decide⟩
    · exact ⟨1, 3, 4, by decide⟩
    · exact ⟨1, 4, 5, by decide⟩
    · exact ⟨5, 9, 10, by decide⟩

private lemma sixteen (t : ℤ) : represented (16*t) := by
  by_cases h : t ≤ -2 ∨ 4 ≤ t
  · obtain ⟨hs, hd, hc⟩ := outside t h
    refine fromIdentity _ (t^2 + 5) (t^3 + 7*t - 2) (t^2 + 2*t + 11) ?_ ?_ ?_ (by ring)
    · linarith
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro he <;> nlinarith
    · rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro he <;> nlinarith
  · have lo : -1 ≤ t := by omega
    have hi : t ≤ 3 := by omega
    interval_cases t
    · exact ⟨5, 3, 10, by decide⟩
    · exact ⟨2, 2, 2, by decide⟩
    · exact ⟨1, 1, 4, by decide⟩
    · exact ⟨2, 2, 6, by decide⟩
    · exact ⟨5, 2, 13, by decide⟩

theorem OMA.solution : OMA.R_oeis_a266314_R1.H1 := by
  intro m
  change represented m
  by_cases h1 : m % 2 = 1
  · rw [show m = 2*(m/2) + 1 by omega]
    exact oddCase _
  by_cases h2 : m % 4 = 2
  · rw [show m = 4*(m/4) + 2 by omega]
    exact twiceOdd _
  by_cases h3 : m % 8 = 4
  · rw [show m = 8*(m/8) + 4 by omega]
    exact fourOdd _
  by_cases h4 : m % 16 = 8
  · rw [show m = 16*(m/16) + 8 by omega]
    exact eightOdd _
  rw [show m = 16*(m/16) by omega]
  exact sixteen _
