import OMAReductions.R_Erdos402_erdos_402_variants_equality_R2

/- Equality in Graham’s gcd problem for sets of at most four positive integers. -/

-- Credit: @Deldor14
-- Source: Balasubramanian and Soundararajan, Acta Arith. 75 (1996), pp. 1–2.
-- The introduction states the small case, including the exceptional set for N = 4.
-- https://matwbn.icm.edu.pl/ksiazki/aa/aa75/aa7511.pdf

private theorem small_sets :
    ∀ A ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ).powerset,
      A.card ≤ 4 → A.Nonempty → A.gcd id = 1 →
      (∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * A.card) →
      A = Finset.Icc 1 A.card ∨
      A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
      A = {2, 3, 4, 6} := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R2.H2 := by
  intro A hcard h0 hne hg h
  have hn := Finset.card_pos.mpr hne
  have bound : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * A.card := by
    intro a ha b hb
    have e := (div_le_iff₀ (by exact_mod_cast hn : (0 : ℚ) < A.card)).mp (h a ha b hb)
    exact_mod_cast e
  refine small_sets A (Finset.mem_powerset.mpr ?_) hcard hne hg bound
  intro a ha
  have hpos : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; contradiction)
  -- Each reduced numerator is at most four, so it divides 12.
  have hd : a ∣ A.gcd (fun b => 12 * id b) := by
    apply Finset.dvd_gcd
    intro b hb
    have hgpos := Nat.gcd_pos_of_pos_left b hpos
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left a b
    have hkpos : 0 < k := Nat.pos_of_ne_zero (fun e => by simp [e] at hk; omega)
    have hkle : k ≤ 4 := by
      apply le_trans _ hcard
      apply Nat.le_of_mul_le_mul_left _ hgpos
      rw [← hk]
      exact bound a ha b hb
    have hk12 : k ∣ 12 := by interval_cases k <;> decide
    calc
      a = k * a.gcd b := hk.trans (Nat.mul_comm _ _)
      _ ∣ 12 * id b := mul_dvd_mul hk12 (Nat.gcd_dvd_right a b)
  rw [Finset.gcd_mul_left, hg, mul_one, normalize_eq] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 12) hd
  interval_cases a <;> first | decide | norm_num at hd
