import OMAReductions.R_oeis_a008839_R1_H3_R1

/-!
# A008839, third branch, first group of residues
Credit: @Deldor14

For k = r + 16384*t a general truncation lemma evaluates the last
16*m digits of 5^k with m binomial terms, provided r >= 16*m.
Each power of D = 5^16384 - 1 contributes 16 factors of two.
The factor 5^r supplies all factors of five needed to discard the tail.
Only a residue of D is needed, and we use falling factorials so the
number of factors in each coefficient is independent of t.

For this branch eleven terms suffice to test 176 places for arbitrary k.
A separate kernel calculation with two short powers per lift certifies
all 104448 cases below 2^23 using just 128 places.
This generalizes the quadratic calculation in my disjoint #299629.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H3_R1_H1_R1

private lemma digit (x i m : ℕ) (h : i < m) :
    x / 10^i % 10 = x % 10^m / 10^i % 10 := by
  have hd : 10^i * 10 ∣ 10^m := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10^m),
    Nat.mod_mod_of_dvd x hd]

private lemma stride (r t : ℕ) :
    5^(r + 16384*t) % 10^128 = (5^r * (60729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890625^(t%16) * 81082039945688049692728564631304565966347975096723849098775577969688414554359741221443470815533061113455914892256259918212890625^(t/16))) % 10^128 := by
  have h : (5 : ℕ)^16384 ≡ 60729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890625 [MOD 10^128] := by decide +kernel
  have h16 : (60729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890625 : ℕ)^16 ≡ 81082039945688049692728564631304565966347975096723849098775577969688414554359741221443470815533061113455914892256259918212890625 [MOD 10^128] := by decide +kernel
  rw [pow_add, pow_mul]
  apply (Nat.ModEq.refl (5^r)).mul
  apply (h.pow t).trans
  conv_lhs => rw [← Nat.mod_add_div t 16, pow_add, pow_mul]
  exact (Nat.ModEq.refl _).mul (h16.pow _)



/-- Truncating at m terms is exact modulo 10^(16*m), even if t < m. -/
lemma truncated (r t m D : ℕ) (hr : 16*m ≤ r) (hd : 2^16 ∣ D)
    (step : (5:ℕ)^16384 ≡ D + 1 [MOD 10^(16*m)]) :
    5^(r + 16384*t) ≡ 5^r * (∑ i ∈ Finset.range m,
      D^i * (t.descFactorial i / i.factorial)) [MOD 10^(16*m)] := by
  have vanish : 10^(16*m) ∣ 5^r * D^m := by
    rw [show (10:ℕ)^(16*m) = 5^(16*m) * (2^16)^m by
      rw [← pow_mul, ← mul_pow]; rfl]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 hr) (pow_dvd_pow_of_dvd hd m)
  let f := fun i : ℕ => 5^r * (D^i * t.choose i)
  have tail : (∑ i ∈ Finset.range (t+1), f (m+i)) ≡ 0 [MOD 10^(16*m)] := by
    apply Nat.ModEq.sum_zero
    intro i _
    apply Nat.modEq_zero_iff_dvd.mpr
    dsimp only [f]
    rw [pow_add, ← mul_assoc, ← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left vanish _) _
  have pad : (∑ i ∈ Finset.range m, f (t+1+i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [f, Nat.choose_eq_zero_of_lt (show t < t+1+i by omega), mul_zero]
  have cut : (∑ i ∈ Finset.range (t+1), f i) ≡
      ∑ i ∈ Finset.range m, f i [MOD 10^(16*m)] := by
    have eq := Finset.sum_range_add f (t+1) m
    rw [pad, add_zero, Nat.add_comm (t+1) m, Finset.sum_range_add] at eq
    rw [← eq]
    simpa only [add_zero] using tail.add_left (∑ i ∈ Finset.range m, f i)
  rw [pow_add, pow_mul 5 16384 t]
  refine ((step.pow t).mul_left (5^r)).trans ?_
  rw [add_pow D 1 t]
  simp only [one_pow, mul_one, ← Nat.choose_eq_descFactorial_div_factorial, Finset.mul_sum]
  exact cut

/-- Eleven terms give the suffix needed in the four residual problems. -/
lemma suffix (r t : ℕ) (hr : 176 ≤ r) :
    5^(r + 16384*t) % 10^176 =
    (5^r * (∑ i ∈ Finset.range 11,
       21538341082381021009275837314991332682597447988360729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890624^i * (t.descFactorial i / i.factorial))) % 10^176 :=
  truncated r t 11 21538341082381021009275837314991332682597447988360729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890624 hr (by decide +kernel) (by decide +kernel)

/-- Rows 1 to 51 after the eleven-term sieve. -/
def H1 : Prop := ∀ k : ℕ, 8388608 ≤ k →
    k % 16384 ∈ ([510, 511, 514, 515, 529, 530, 542, 553, 554, 555, 558, 570, 574, 575, 577, 578, 579, 594, 601, 603, 607, 609, 627, 633, 634, 635, 638, 639, 643, 658, 667, 675, 682, 683, 686, 687, 689, 691, 698, 715, 729, 730, 731, 737, 738, 739, 745, 746, 1522, 1523, 1534] : List ℕ) →
    (∀ j : ℕ, j < 160 →
      (5^(k % 16384) * (∑ i ∈ Finset.range 11, 21538341082381021009275837314991332682597447988360729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890624^i * ((k / 16384).descFactorial i / i.factorial))) % 10^176 /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 52 to 102 after the eleven-term sieve. -/
def H2 : Prop := ∀ k : ℕ, 8388608 ≤ k →
    k % 16384 ∈ ([1553, 1554, 1555, 1561, 1562, 1566, 1569, 1577, 1578, 1582, 1583, 1587, 1598, 1603, 1611, 1618, 1630, 1631, 1633, 1642, 1646, 1647, 1649, 1651, 1658, 1659, 1681, 1682, 1683, 1690, 1691, 1695, 1706, 1707, 1713, 1715, 1721, 1722, 1729, 1739, 1745, 1746, 1747, 1754, 1755, 1759, 1769, 2546, 2547, 2558, 2562] : List ℕ) →
    (∀ j : ℕ, j < 160 →
      (5^(k % 16384) * (∑ i ∈ Finset.range 11, 21538341082381021009275837314991332682597447988360729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890624^i * ((k / 16384).descFactorial i / i.factorial))) % 10^176 /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 103 to 153 after the eleven-term sieve. -/
def H3 : Prop := ∀ k : ℕ, 8388608 ≤ k →
    k % 16384 ∈ ([2563, 2577, 2590, 2601, 2602, 2603, 2606, 2607, 2622, 2623, 2635, 2642, 2649, 2651, 2657, 2658, 2681, 2683, 2687, 2691, 2705, 2706, 2731, 2739, 2745, 2746, 2753, 2755, 2770, 2777, 2778, 2779, 2782, 2783, 2785, 2786, 2787, 3570, 3571, 3583, 3602, 3603, 3610, 3614, 3615, 3625, 3626, 3627, 3630, 3631, 3646] : List ℕ) →
    (∀ j : ℕ, j < 160 →
      (5^(k % 16384) * (∑ i ∈ Finset.range 11, 21538341082381021009275837314991332682597447988360729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890624^i * ((k / 16384).descFactorial i / i.factorial))) % 10^176 /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 154 to 204 after the eleven-term sieve. -/
def H4 : Prop := ∀ k : ℕ, 8388608 ≤ k →
    k % 16384 ∈ ([3647, 3649, 3650, 3651, 3666, 3679, 3681, 3690, 3694, 3697, 3699, 3705, 3706, 3707, 3710, 3711, 3715, 3729, 3730, 3731, 3738, 3739, 3743, 3754, 3758, 3759, 3761, 3763, 3769, 3770, 3779, 3793, 3794, 3801, 3802, 3803, 3806, 3807, 3809, 3810, 3811, 3817, 3818, 4595, 4606, 4607, 4610, 4625, 4626, 4627, 4638] : List ℕ) →
    (∀ j : ℕ, j < 160 →
      (5^(k % 16384) * (∑ i ∈ Finset.range 11, 21538341082381021009275837314991332682597447988360729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890624^i * ((k / 16384).descFactorial i / i.factorial))) % 10^176 /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)


set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H3_R1.H1 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([510, 511, 514, 515, 529, 530, 542, 553, 554, 555, 558, 570, 574, 575, 577, 578, 579, 594, 601, 603, 607, 609, 627, 633, 634, 635, 638, 639, 643, 658, 667, 675, 682, 683, 686, 687, 689, 691, 698, 715, 729, 730, 731, 737, 738, 739, 745, 746, 1522, 1523, 1534] ++ [1553, 1554, 1555, 1561, 1562, 1566, 1569, 1577, 1578, 1582, 1583, 1587, 1598, 1603, 1611, 1618, 1630, 1631, 1633, 1642, 1646, 1647, 1649, 1651, 1658, 1659, 1681, 1682, 1683, 1690, 1691, 1695, 1706, 1707, 1713, 1715, 1721, 1722, 1729, 1739, 1745, 1746, 1747, 1754, 1755, 1759, 1769, 2546, 2547, 2558, 2562]) ++ ([2563, 2577, 2590, 2601, 2602, 2603, 2606, 2607, 2622, 2623, 2635, 2642, 2649, 2651, 2657, 2658, 2681, 2683, 2687, 2691, 2705, 2706, 2731, 2739, 2745, 2746, 2753, 2755, 2770, 2777, 2778, 2779, 2782, 2783, 2785, 2786, 2787, 3570, 3571, 3583, 3602, 3603, 3610, 3614, 3615, 3625, 3626, 3627, 3630, 3631, 3646] ++ [3647, 3649, 3650, 3651, 3666, 3679, 3681, 3690, 3694, 3697, 3699, 3705, 3706, 3707, 3710, 3711, 3715, 3729, 3730, 3731, 3738, 3739, 3743, 3754, 3758, 3759, 3761, 3763, 3769, 3770, 3779, 3793, 3794, 3801, 3802, 3803, 3806, 3807, 3809, 3810, 3811, 3817, 3818, 4595, 4606, 4607, 4610, 4625, 4626, 4627, 4638]))
  have proj : ([510, 511, 514, 515, 529, 530, 542, 553, 554, 555, 558, 570, 574, 575, 577, 578, 579, 594, 601, 603, 607, 609, 627, 633, 634, 635, 638, 639, 643, 658, 667, 675, 682, 683, 686, 687, 689, 691, 698, 715, 729, 730, 731, 737, 738, 739, 745, 746, 1522, 1523, 1534, 1553, 1554, 1555, 1561, 1562, 1566, 1569, 1577, 1578, 1582, 1583, 1587, 1598, 1603, 1611, 1618, 1630, 1631, 1633, 1642, 1646, 1647, 1649, 1651, 1658, 1659, 1681, 1682, 1683, 1690, 1691, 1695, 1706, 1707, 1713, 1715, 1721, 1722, 1729, 1739, 1745, 1746, 1747, 1754, 1755, 1759, 1769, 2546, 2547, 2558, 2562, 2563, 2577, 2590, 2601, 2602, 2603, 2606, 2607, 2622, 2623, 2635, 2642, 2649, 2651, 2657, 2658, 2681, 2683, 2687, 2691, 2705, 2706, 2731, 2739, 2745, 2746, 2753, 2755, 2770, 2777, 2778, 2779, 2782, 2783, 2785, 2786, 2787, 3570, 3571, 3583, 3602, 3603, 3610, 3614, 3615, 3625, 3626, 3627, 3630, 3631, 3646, 3647, 3649, 3650, 3651, 3666, 3679, 3681, 3690, 3694, 3697, 3699, 3705, 3706, 3707, 3710, 3711, 3715, 3729, 3730, 3731, 3738, 3739, 3743, 3754, 3758, 3759, 3761, 3763, 3769, 3770, 3779, 3793, 3794, 3801, 3802, 3803, 3806, 3807, 3809, 3810, 3811, 3817, 3818, 4595, 4606, 4607, 4610, 4625, 4626, 4627, 4638] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 510 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (510 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
  have size (i : ℕ) (hi : i < 176) : 10^(i+1) ≤ 5^k := by
    calc
      _ ≤ 10^176 := Nat.pow_le_pow_right (by decide) hi
      _ ≤ 5^256 := by decide +kernel
      _ ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hl : 8388608 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∀ j : ℕ, j < 160 →
        (5^(k % 16384) * (∑ i ∈ Finset.range 11, 21538341082381021009275837314991332682597447988360729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890624^i * ((k / 16384).descFactorial i / i.factorial))) % 10^176 /
          10^(16+j) % 10 ≠ 0 := by
      intro j hj bad
      apply zero
      apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
      have ha := suffix (k % 16384) (k / 16384) (by omega)
      rw [Nat.mod_add_div] at ha
      rw [digit _ _ 176 (by omega), ha]
      exact bad
    dsimp only [rows] at hk
    simp only [List.mem_append] at hk
    rcases hk with (h|h)|(h|h)
    · exact p1 k hl h sieve
    · exact p2 k hl h sieve
    · exact p3 k hl h sieve
    · exact p4 k hl h sieve
  · have cert : (rows.all fun r => (List.range 512).all fun t =>
        let x := (5^r * (60729103793479123438719928771791173841725189793491439736611641367216147494854889960489742473104257669547223486006259918212890625^(t%16) * 81082039945688049692728564631304565966347975096723849098775577969688414554359741221443470815533061113455914892256259918212890625^(t/16))) % 10^128
        (List.range 112).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
      decide +kernel
    have checks := List.all_eq_true.mp cert _ hk
    have hc := List.all_eq_true.mp checks (k / 16384)
      (List.mem_range.mpr (by omega))
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨j,hj,hz⟩ := hc
    apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
    have he := stride (k % 16384) (k / 16384)
    rw [Nat.mod_add_div] at he
    rw [digit _ _ 128 (by omega), he]
    exact hz

end OMA.R_oeis_a008839_R1_H3_R1_H1_R1
