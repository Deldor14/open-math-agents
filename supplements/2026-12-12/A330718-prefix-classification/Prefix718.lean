import A330718PrimePowers
/-! Divisibility is inherited by base-p prefixes. The LTE lemma and the split into p-multiples and units are adapted from @wispiANt, PR 123063 (blob 416c0fcb058d4ece6c67ef75c1af353e88faaef1).
https://github.com/lefttosolve2/open-math-agents/pull/123063
The digit extension adapts the prefix argument for A332786 in Deldor14's earlier supplement.
-/
namespace Mixed718
open A332786Lift Harmonic718
theorem ds_gen (p : ℕ) [Fact p.Prime] (Z n : ℕ) (hn : n ≠ 0)
    (h : p ^ (padicValNat p n + 1) ∣ Z) :
    (Z : ℚ) / n = 0 ∨ 1 ≤ padicValRat p ((Z : ℚ) / n) := by
  rcases Nat.eq_zero_or_pos Z with hZ | hZ
  · left; simp [hZ]
  right
  have hZ' : Z ≠ 0 := by omega
  rw [padicValRat.div (by exact_mod_cast hZ') (by exact_mod_cast hn), padicValRat.of_nat,
    padicValRat.of_nat]
  have := (padicValNat_dvd_iff_le hZ').mp h
  omega

theorem ds_sum (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, g i = 0 ∨ 1 ≤ padicValRat p (g i)) :
    ∑ i ∈ s, g i = 0 ∨ 1 ≤ padicValRat p (∑ i ∈ s, g i) := by
  apply Finset.sum_induction g (fun x => x = 0 ∨ 1 ≤ padicValRat p x) _ (Or.inl rfl) h
  intro a b ha hb
  rcases ha with ha | ha
  · simpa [ha] using hb
  rcases hb with hb | hb
  · simpa [hb] using Or.inr ha
  by_cases hab : a + b = 0
  · exact Or.inl hab
  · exact Or.inr (le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab))

theorem ds_lte (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ) (hj : j ≠ 0) :
    p ^ (padicValNat p j + 1) ∣ 2 ^ (p * j) - 2 ^ j := by
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h1 : 1 < 2 ^ (p - 1) := Nat.one_lt_two_pow (by omega)
  have hferm : p ∣ 2 ^ (p - 1) - 1 := by
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp.out (n := 2)
      ((Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2))
    exact (Nat.modEq_iff_dvd' (by omega)).mp h.symm
  have hnd : ¬ p ∣ 2 ^ (p - 1) := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow hd)
    exact hp2 this
  have hv := padicValNat.pow_sub_pow (p := p) (x := 2 ^ (p - 1)) (y := 1) hodd h1 hferm hnd hj
  rw [one_pow] at hv
  have hv1 : 1 ≤ padicValNat p (2 ^ (p - 1) - 1) := by
    have hne : 2 ^ (p - 1) - 1 ≠ 0 := by omega
    exact (padicValNat_dvd_iff_le hne).mp (by simpa using hferm)
  have hne2 : (2 ^ (p - 1)) ^ j - 1 ≠ 0 := by
    have : 1 < (2 ^ (p - 1)) ^ j := Nat.one_lt_pow hj h1
    omega
  have hd : p ^ (padicValNat p j + 1) ∣ (2 ^ (p - 1)) ^ j - 1 :=
    (padicValNat_dvd_iff_le hne2).mpr (by omega)
  have heq : 2 ^ (p * j) - 2 ^ j = 2 ^ j * ((2 ^ (p - 1)) ^ j - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_mul, ← pow_add]
    congr 2
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [heq]
  exact Dvd.dvd.mul_left hd _

theorem prefix_zero {p : ℕ} [pr : Fact p.Prime] (hp2 : p≠2) (m : ℕ) :
    Deep p 1 ((p:ℚ)*total (p*m)-total m) := by
  let hp := pr.out
  set Sm := ∑ k ∈ Finset.Icc 1 m, ((2 : ℚ) ^ k - 2) / k with hSm
  set Spm := ∑ k ∈ Finset.Icc 1 (p * m), ((2 : ℚ) ^ k - 2) / k with hSpm
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set A := ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => ¬ p ∣ k), (p : ℚ) * (((2 : ℚ) ^ k - 2) / k)
  set E := ∑ j ∈ Finset.Icc 1 m, (((2 : ℚ) ^ (p * j) - 2 ^ j) / j)
  have himg : (Finset.Icc 1 m).image (fun j => p * j) =
      (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p j⟩
      exact le_trans h1 (Nat.le_mul_of_pos_left j hp.pos)
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp.pos⟩, rfl⟩
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at h1
      · exact h
  have h1 : ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k),
      (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) =
      ∑ j ∈ Finset.Icc 1 m, (p : ℚ) * (((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  have h2 : ∑ j ∈ Finset.Icc 1 m, (p : ℚ) * (((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) =
      Sm + E := by
    rw [hSm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : (j : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : j ≠ 0)
    push_cast
    field_simp
    ring
  have h3 : (p : ℚ) * Spm = ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k),
      (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) + A := by
    rw [hSpm, Finset.mul_sum, Finset.sum_filter_add_sum_filter_not]
  have hid : (p : ℚ) * Spm = Sm + (A + E) := by
    rw [h3, h1, h2]; ring
  have hR : A + E = 0 ∨ 1 ≤ padicValRat p (A + E) := by
    have hA : A = 0 ∨ 1 ≤ padicValRat p A := by
      apply ds_sum
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1.1
      have hc : (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) = ((p * (2 ^ k - 2) : ℕ) : ℚ) / k := by
        rw [Nat.cast_mul, Nat.cast_sub h2k]; push_cast; ring
      rw [hc]
      apply ds_gen p _ k hk0
      rw [padicValNat.eq_zero_of_not_dvd hk.2, zero_add, pow_one]
      exact dvd_mul_right p _
    have hE : E = 0 ∨ 1 ≤ padicValRat p E := by
      apply ds_sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj0 : j ≠ 0 := by omega
      have hle : 2 ^ j ≤ 2 ^ (p * j) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left j hp.pos)
      have hc : (((2 : ℚ) ^ (p * j) - 2 ^ j) / j) = ((2 ^ (p * j) - 2 ^ j : ℕ) : ℚ) / j := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hc]
      exact ds_gen p _ j hj0 (ds_lte p hp2 j hj0)
    rcases hA with hA | hA
    · rw [hA, zero_add]; exact hE
    rcases hE with hE | hE
    · rw [hE, add_zero]; exact Or.inr hA
    by_cases hAE : A + E = 0
    · exact Or.inl hAE
    · exact Or.inr (le_trans (le_min hA hE) (padicValRat.min_le_padicValRat_add hAE))
  change Deep p 1 ((p:ℚ)*Spm-Sm)
  rw [hid,add_sub_cancel_left]
  exact hR

theorem term_unit {p : ℕ} [Fact p.Prime] (n : ℕ) (nd : ¬ p ∣ n+1) :
    Deep p 0 (((2:ℚ)^(n+1)-2)/(n+1:ℕ)) := by
  rw [div_eq_mul_inv]
  exact ((by exact_mod_cast deep_nat p (2^(n+1)) : Deep p 0 ((2:ℚ)^(n+1))).sub
    (deep_nat p 2)).times_unit (inv_unit nd)

theorem digit_descent {p : ℕ} [hp : Fact p.Prime] (hp2 : p≠2) (n r : ℕ) (hr : r<p) :
    Deep p 1 ((p:ℚ)*total (p*n+r)-total n) := by
  induction r with
  | zero => simpa using prefix_zero hp2 n
  | succ r ih =>
    have nd : ¬p ∣ p*n+r+1 := by
      rw [Nat.add_assoc,Nat.dvd_add_right (dvd_mul_right p n)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hr
    have q := (show Deep p 1 (p:ℚ) from Or.inr (by rw [padicValRat.self hp.out.one_lt])).times_unit
      (term_unit (p*n+r) nd)
    have h := (ih (by omega)).add q
    change Deep p 1 (_*(∑ k ∈ Finset.Icc 1 (p*n+r+1), ((2:ℚ)^k-2)/k)-total n)
    rw [Finset.sum_Icc_succ_top (by omega : 1≤p*n+r+1)]
    convert h using 1 <;> unfold total <;> push_cast <;> ring

theorem parent {p n : ℕ} [hp : Fact p.Prime] (hp2 : p≠2) (hi : Deep p 0 (total n)) :
    Deep p 1 (total (n/p)) := by
  have sm := (show Deep p 1 (p:ℚ) from Or.inr (by rw [padicValRat.self hp.out.one_lt])).times_unit hi
  have d := digit_descent hp2 (n/p) (n%p) (Nat.mod_lt n hp.out.pos)
  rw [Nat.div_add_mod] at d
  simpa only [sub_sub_cancel] using sm.sub d

end Mixed718
