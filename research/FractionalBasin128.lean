import OMAReductions.R_arxiv_2006_11634_R1

/-! Exact interval certificates for returns under the fractional Collatz map.
Represent [l/d,u/d) by three natural numbers, retaining the shared denominator
after each step. The right endpoint is excluded at every branch boundary. -/

namespace FractionalBasinChecker
open OMA.S_arxiv_2006_11634
open OMA.R_arxiv_2006_11634_R1 (lower_branch upper_branch)

def trace (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, u, d => decide (u*b ≤ a*d)
  | n+1, l, u, d =>
    let k := l/d
    if 2*l < (2*k+1)*d then
      decide (k*d ≤ l ∧ 2*u ≤ (2*k+1)*d) && trace a b n l u (2*d)
    else
      decide ((2*k+1)*d ≤ 2*l ∧ u ≤ (k+1)*d) && trace a b n (3*l+d) (3*u+d) (2*d)

def Returns (x : ℝ) : Prop := ∃ i : ℕ, step^[i] x ≤ 4

theorem returns_back {x : ℝ} (h : Returns (step x)) : Returns x := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i+1,hi⟩

theorem trace_sound (a b : ℕ) (hb : 0 < b) (n l u d : ℕ) (hd : 0 < d)
    (h : trace a b n l u d = true) (x : ℝ) (hx : 0 ≤ x)
    (hl : (l : ℝ) ≤ d*x) (hu : (d : ℝ)*x < u)
    (known : ∀ y : ℝ, 0 ≤ y → (b : ℝ)*y < a → Returns y) : Returns x := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  induction n generalizing l u d x with
  | zero =>
    change decide (u*b ≤ a*d) = true at h
    have H := of_decide_eq_true h
    have hh : (u : ℝ)*b ≤ a*d := by exact_mod_cast H
    apply known x hx
    apply lt_of_mul_lt_mul_left (a := (d : ℝ)) _ hd'.le
    have strong := mul_lt_mul_of_pos_right hu (show 0 < (b : ℝ) by exact_mod_cast hb)
    nlinarith only [strong,hh]
  | succ n ih =>
    let k := l/d
    change (if 2*l < (2*k+1)*d then _ else _) = true at h
    by_cases low : 2*l < (2*k+1)*d
    · rw [if_pos low,Bool.and_eq_true] at h
      obtain ⟨A,B⟩ := of_decide_eq_true h.1
      have A' : (k : ℝ)*d ≤ l := by exact_mod_cast A
      have B' : 2*(u : ℝ) ≤ (2*(k : ℝ)+1)*d := by exact_mod_cast B
      have law : step x = x/2 := by
        apply lower_branch (k : ℤ)
        · push_cast
          apply le_of_mul_le_mul_left (a := (d : ℝ)) _ hd'
          nlinarith only [A',hl]
        · push_cast
          apply lt_of_mul_lt_mul_left (a := (d : ℝ)) _ hd'.le
          nlinarith only [B',hu]
      apply returns_back
      rw [law]
      apply ih l u (2*d) (by omega) h.2 (x/2) (by positivity)
      all_goals push_cast; first | nlinarith only [hl,hu] | positivity
    · rw [if_neg low,Bool.and_eq_true] at h
      obtain ⟨A,B⟩ := of_decide_eq_true h.1
      have A' : (2*(k : ℝ)+1)*d ≤ 2*l := by exact_mod_cast A
      have B' : (u : ℝ) ≤ (k+1)*d := by exact_mod_cast B
      have law : step x = (3*x+1)/2 := by
        apply upper_branch (k : ℤ)
        · push_cast
          apply le_of_mul_le_mul_left (a := (d : ℝ)) _ hd'
          nlinarith only [A',hl]
        · push_cast
          apply lt_of_mul_lt_mul_left (a := (d : ℝ)) _ hd'.le
          nlinarith only [B',hu]
      apply returns_back
      rw [law]
      apply ih (3*l+d) (3*u+d) (2*d) (by omega) h.2 ((3*x+1)/2) (by positivity)
      all_goals push_cast; first | nlinarith only [hl,hu] | positivity

#print axioms trace_sound
/-- Every nonnegative seed strictly below a/b has an iterate at most four. -/
def Basin (a b : ℕ) : Prop := ∀ x : ℝ, 0 ≤ x → (b : ℝ)*x < a → Returns x

theorem initial : Basin 5 1 := by
  intro x hx small
  by_cases h : x ≤ 4
  · exact ⟨0,h⟩
  have within : x ∈ Set.Ico (1/2 : ℝ) 5 := ⟨by linarith,by norm_num at small; linarith⟩
  obtain ⟨N,period⟩ := OMA.R_arxiv_2006_11634_R1.central_basins.2 x within
  have hfloor : ⌊step^[N] x⌋ = 1 := by simpa [floorCycle] using period 0
  have hhi := (Int.floor_eq_iff.mp hfloor).2
  exact ⟨N,by norm_num at hhi; linarith⟩

theorem extend (a b c d n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (test : trace a b n (a*d) (c*b) (b*d) = true) (old : Basin a b) : Basin c d := by
  intro x hx top
  by_cases below : (b : ℝ)*x < a
  · exact old x hx below
  apply trace_sound a b hb n (a*d) (c*b) (b*d) (Nat.mul_pos hb hd) test x hx _ _ old
  · have H := mul_le_mul_of_nonneg_right (le_of_not_gt below) (Nat.cast_nonneg (α:=ℝ) d)
    push_cast
    nlinarith only [H]
  · have H := mul_lt_mul_of_pos_right top (show 0 < (b : ℝ) by exact_mod_cast hb)
    push_cast
    nlinarith only [H]

#print axioms initial
#print axioms extend


set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem block_0 : Basin 185 27 := by
  have cell0 := extend 5 1 11 2 1 (by decide) (by decide) (by decide +kernel) initial
  have cell1 := extend 11 2 149 27 9 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 149 27 455 81 7 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 455 81 4111 729 15 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 4111 729 17 3 20 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 17 3 6 1 2 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 6 1 13 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 13 2 20 3 2 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 20 3 61 9 4 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 61 9 551 81 12 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 551 81 14957 2187 13 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 14957 2187 185 27 13 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_12 : Basin 45151 6561 := by
  have cell0 := extend 185 27 4999 729 10 (by decide) (by decide) (by decide +kernel) block_0
  have cell1 := extend 4999 729 404951 59049 28 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 404951 59049 45023 6561 20 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 45023 6561 32838407 4782969 31 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 32838407 4782969 405463 59049 37 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 405463 59049 751493642574013484375 109418989131512359209 84 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 751493642574013484375 109418989131512359209 3093752563580926733 450283905890997363 76 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3093752563580926733 450283905890997363 15029 2187 68 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 15029 2187 405847 59049 23 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 405847 59049 1218565 177147 20 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1218565 177147 10969133 1594323 23 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 10969133 1594323 45151 6561 21 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_24 : Basin 157785182920655 22876792454961 := by
  have cell0 := extend 45151 6561 32931719 4782969 31 (by decide) (by decide) (by decide +kernel) block_12
  have cell1 := extend 32931719 4782969 406615 59049 37 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 406615 59049 753628321831570805207 109418989131512359209 84 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 753628321831570805207 109418989131512359209 3102537251883631757 450283905890997363 76 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3102537251883631757 450283905890997363 12772276344816767 1853020188851841 68 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 12772276344816767 1853020188851841 135709 19683 60 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 135709 19683 83824512423067649759 12157665459056928801 93 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 83824512423067649759 12157665459056928801 1419581264649799 205891132094649 69 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1419581264649799 205891132094649 24040924015 3486784401 53 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 24040924015 3486784401 5843219604061 847288609443 47 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 5843219604061 847288609443 216435424999 31381059609 58 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 216435424999 31381059609 157785182920655 22876792454961 74 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_36 : Basin 17 2 := by
  have cell0 := extend 157785182920655 22876792454961 115025467068634231 16677181699666569 118 (by decide) (by decide) (by decide +kernel) block_24
  have cell1 := extend 115025467068634231 16677181699666569 2672145847 387420489 77 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2672145847 387420489 157862353919951 22876792454961 45 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 157862353919951 22876792454961 8020631845 1162261467 63 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8020631845 1162261467 559 81 59 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 559 81 15173 2187 13 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 15173 2187 1693 243 13 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1693 243 7 1 12 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 7 1 15 2 1 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 15 2 23 3 4 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 23 3 8 1 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 8 1 17 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_48 : Basin 7015 729 := by
  have cell0 := extend 17 2 26 3 2 (by decide) (by decide) (by decide +kernel) block_36
  have cell1 := extend 26 3 703 81 9 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 703 81 79 9 7 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 79 9 241 27 5 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 241 27 2177 243 10 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2177 243 9 1 13 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 9 1 19 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 19 2 257 27 5 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 257 27 775 81 7 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 775 81 6983 729 13 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 6983 729 2333 243 10 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2333 243 7015 729 13 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_60 : Basin 393983319475592135389 36472996377170786403 := by
  have cell0 := extend 7015 729 29 3 10 (by decide) (by decide) (by decide +kernel) block_48
  have cell1 := extend 29 3 10 1 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 10 1 21 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 21 2 32 3 2 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 32 3 289 27 5 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 289 27 7843 729 10 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 7843 729 97 9 12 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 97 9 2621 243 9 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2621 243 23605 2187 13 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 23605 2187 17216365 1594323 29 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 17216365 1594323 212573 19683 36 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 212573 19683 393983319475592135389 36472996377170786403 77 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_72 : Basin 71135 6561 := by
  have cell0 := extend 393983319475592135389 36472996377170786403 1621923599438962927 150094635296999121 69 (by decide) (by decide) (by decide +kernel) block_60
  have cell1 := extend 1621923599438962927 150094635296999121 7879 729 61 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 7879 729 212765 19683 21 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 212765 19683 638807 59049 18 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 638807 59049 5750287 531441 21 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5750287 531441 23669 2187 20 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 23669 2187 17263021 1594323 29 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 17263021 1594323 213149 19683 36 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 213149 19683 395050659104370795805 36472996377170786403 77 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 395050659104370795805 36472996377170786403 1626315943590315439 150094635296999121 69 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1626315943590315439 150094635296999121 6694974870550357 617673396283947 61 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 6694974870550357 617673396283947 71135 6561 53 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_84 : Basin 7951 729 := by
  have cell0 := extend 71135 6561 43938533788043313013 4052555153018976267 89 (by decide) (by decide) (by decide +kernel) block_72
  have cell1 := extend 43938533788043313013 4052555153018976267 744105821007341 68630377364883 67 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 744105821007341 68630377364883 12601592741 1162261467 51 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 12601592741 1162261467 3062824570271 282429536481 40 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3062824570271 282429536481 113447889101 10460353203 56 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 113447889101 10460353203 82705390202821 7625597484987 69 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 82705390202821 7625597484987 60292263817594877 5559060566555523 117 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 60292263817594877 5559060566555523 1400643005 129140163 75 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1400643005 129140163 82743975702469 7625597484987 44 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 82743975702469 7625597484987 4204026167 387420489 48 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4204026167 387420489 293 27 56 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 293 27 7951 729 10 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_96 : Basin 27 2 := by
  have cell0 := extend 7951 729 887 81 12 (by decide) (by decide) (by decide +kernel) block_84
  have cell1 := extend 887 81 11 1 7 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 11 1 23 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 23 2 313 27 9 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 313 27 35 3 5 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 35 3 12 1 2 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 12 1 25 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 25 2 38 3 2 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 38 3 1031 81 7 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1031 81 115 9 9 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 115 9 13 1 4 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 13 1 27 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_108 : Basin 31 2 := by
  have cell0 := extend 27 2 365 27 7 (by decide) (by decide) (by decide +kernel) block_96
  have cell1 := extend 365 27 41 3 5 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 41 3 14 1 2 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 14 1 29 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 29 2 44 3 2 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 44 3 133 9 4 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 133 9 401 27 5 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 401 27 3613 243 12 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3613 243 1207 81 9 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1207 81 3629 243 12 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3629 243 15 1 9 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 15 1 31 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_120 : Basin 109663 6561 := by
  have cell0 := extend 31 2 47 3 4 (by decide) (by decide) (by decide +kernel) block_108
  have cell1 := extend 47 3 16 1 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 16 1 33 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 33 2 50 3 2 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 50 3 1351 81 7 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1351 81 12167 729 10 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 12167 729 8873903 531441 28 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 8873903 531441 109567 6561 29 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 109567 6561 203070492467324532095 12157665459056928801 72 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 203070492467324532095 12157665459056928801 835977572268981317 50031545098999707 64 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 835977572268981317 50031545098999707 4061 243 56 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 4061 243 109663 6561 20 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_132 : Basin 6494506615 387420489 := by
  have cell0 := extend 109663 6561 329245 19683 16 (by decide) (by decide) (by decide +kernel) block_120
  have cell1 := extend 329245 19683 2963717 177147 20 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2963717 177147 12199 729 18 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 12199 729 8897231 531441 28 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8897231 531441 109855 6561 29 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 109855 6561 203604162281713862303 12157665459056928801 72 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 203604162281713862303 12157665459056928801 838173744344657573 50031545098999707 64 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 838173744344657573 50031545098999707 3450433001322503 205891132094649 56 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3450433001322503 205891132094649 36661 2187 48 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 36661 2187 22644692752858152551 1350851717672992089 88 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 22644692752858152551 1350851717672992089 383491306731151 22876792454961 66 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 383491306731151 22876792454961 6494506615 387420489 50 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_144 : Basin 35 2 := by
  have cell0 := extend 6494506615 387420489 1578483874549 94143178827 37 (by decide) (by decide) (by decide +kernel) block_132
  have cell1 := extend 1578483874549 94143178827 58467336751 3486784401 55 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 58467336751 3486784401 42623628015575 2541865828329 67 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 42623628015575 2541865828329 31072642003223359 1853020188851841 115 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 31072642003223359 1853020188851841 721844863 43046721 74 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 721844863 43046721 42642920765399 2541865828329 42 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 42642920765399 2541865828329 2166583165 129140163 45 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2166583165 129140163 151 9 55 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 151 9 4097 243 9 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4097 243 457 27 10 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 457 27 17 1 5 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 17 1 35 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_156 : Basin 1207864689549181 68630377364883 := by
  have cell0 := extend 35 2 1201086380673637 68630377364883 53 (by decide) (by decide) (by decide +kernel) block_144
  have cell1 := extend 1201086380673637 68630377364883 291987135806004703 16677181699666569 61 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 291987135806004703 16677181699666569 70984399198250736301 4052555153018976267 69 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 70984399198250736301 4052555153018976267 473 27 77 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 473 27 12775 729 23 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 12775 729 115103 6561 16 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 115103 6561 1423 81 13 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1423 81 345901 19683 8 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 345901 19683 84082615 4782969 8 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 84082615 4782969 20439415477 1162261467 8 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 20439415477 1162261467 4968657009103 282429536481 8 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 4968657009103 282429536481 1207864689549181 68630377364883 8 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_168 : Basin 1758836749225 94143178827 := by
  have cell0 := extend 1207864689549181 68630377364883 293634264862761895 16677181699666569 8 (by decide) (by decide) (by decide +kernel) block_156
  have cell1 := extend 293634264862761895 16677181699666569 71384651559042733957 4052555153018976267 8 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 71384651559042733957 4052555153018976267 17354540779379632280383 984770902183611232881 8 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 17354540779379632280383 984770902183611232881 4219219444725506113914061 239299329230617529590083 8 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 4219219444725506113914061 239299329230617529590083 4285 243 8 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4285 243 53 3 12 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 53 3 18 1 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 18 1 37 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 37 2 56 3 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 56 3 103788969167204497 5559060566555523 61 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 103788969167204497 5559060566555523 427259891108203 22876792454961 53 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 427259891108203 22876792454961 1758836749225 94143178827 45 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_180 : Basin 90018103 4782969 := by
  have cell0 := extend 1758836749225 94143178827 7240220659 387420489 37 (by decide) (by decide) (by decide +kernel) block_168
  have cell1 := extend 7240220659 387420489 29803777 1594323 29 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 29803777 1594323 122683 6561 21 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 122683 6561 505 27 13 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 505 27 169 9 5 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 169 9 2424978701 129140163 51 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2424978701 129140163 808348079 43046721 35 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 808348079 43046721 2425109773 129140163 51 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2425109773 129140163 123215 6561 35 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 123215 6561 370157 19683 16 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 370157 19683 4573 243 15 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 4573 243 90018103 4782969 39 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_192 : Basin 187 9 := by
  have cell0 := extend 90018103 4782969 123535 6561 24 (by decide) (by decide) (by decide +kernel) block_180
  have cell1 := extend 123535 6561 1112839 59049 24 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1112839 59049 30054845 1594323 26 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 30054845 1594323 509 27 26 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 509 27 19 1 5 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 19 1 39 2 1 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 39 2 529 27 5 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 529 27 59 3 7 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 59 3 20 1 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 20 1 41 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 41 2 62 3 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 62 3 187 9 5 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_204 : Basin 34406245 1594323 := by
  have cell0 := extend 187 9 21 1 4 (by decide) (by decide) (by decide +kernel) block_192
  have cell1 := extend 21 1 43 2 1 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 43 2 47029 2187 13 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 47029 2187 581 27 12 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 581 27 11436791 531441 36 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 11436791 531441 15695 729 21 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 15695 729 141383 6561 21 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 141383 6561 3818365 177147 23 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3818365 177147 11463287 531441 23 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 11463287 531441 103185967 4782969 24 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 103185967 4782969 928804775 43046721 40 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 928804775 43046721 34406245 1594323 32 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_216 : Basin 47213 2187 := by
  have cell0 := extend 34406245 1594323 2031696664493 94143178827 42 (by decide) (by decide) (by decide +kernel) block_204
  have cell1 := extend 2031696664493 94143178827 3239194407943068311 150094635296999121 128 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3239194407943068311 150094635296999121 929001383 43046721 82 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 929001383 43046721 87459345892259073517 4052555153018976267 67 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 87459345892259073517 4052555153018976267 101652670877031866961374191807 4710128697246244834921603689 121 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 101652670877031866961374191807 4710128697246244834921603689 225754151813 10460353203 128 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 225754151813 10460353203 2031854475181 94143178827 40 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2031854475181 94143178827 18287227147541 847288609443 59 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 18287227147541 847288609443 25085658781 1162261467 69 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 25085658781 1162261467 2787528437 129140163 37 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2787528437 129140163 103251503 4782969 32 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 103251503 4782969 47213 2187 40 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_228 : Basin 1751 81 := by
  have cell0 := extend 47213 2187 34423141 1594323 29 (by decide) (by decide) (by decide +kernel) block_216
  have cell1 := extend 34423141 1594323 1275007 59049 24 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1275007 59049 1481920542121381 68630377364883 75 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1481920542121381 68630377364883 75292326359 3486784401 82 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 75292326359 3486784401 2032959920557 94143178827 40 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2032959920557 94143178827 18297176155925 847288609443 55 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 18297176155925 847288609443 929625511 43046721 55 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 929625511 43046721 34435429 1594323 36 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 34435429 1594323 309984397 14348907 29 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 309984397 14348907 3827069 177147 50 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3827069 177147 34460005 1594323 29 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 34460005 1594323 1751 81 24 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_240 : Basin 205 9 := by
  have cell0 := extend 1751 81 3245273185607618423 150094635296999121 66 (by decide) (by decide) (by decide +kernel) block_228
  have cell1 := extend 3245273185607618423 150094635296999121 13359667018578029 617673396283947 58 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13359667018578029 617673396283947 54996152531231 2541865828329 50 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 54996152531231 2541865828329 226392314405 10460353203 42 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 226392314405 10460353203 931931783 43046721 34 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 931931783 43046721 3836189 177147 26 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3836189 177147 15791 729 18 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 15791 729 65 3 10 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 65 3 22 1 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 22 1 45 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 45 2 68 3 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 68 3 205 9 4 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_252 : Basin 18007 729 := by
  have cell0 := extend 205 9 1847 81 8 (by decide) (by decide) (by decide +kernel) block_240
  have cell1 := extend 1847 81 617 27 7 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 617 27 1855 81 8 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1855 81 23 1 7 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 23 1 47 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 47 2 71 3 4 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 71 3 24 1 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 24 1 49 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 49 2 74 3 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 74 3 1456663 59049 32 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1456663 59049 1999 81 18 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1999 81 18007 729 18 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_264 : Basin 258776137949 10460353203 := by
  have cell0 := extend 18007 729 486317 19683 16 (by decide) (by decide) (by decide +kernel) block_252
  have cell1 := extend 486317 19683 1459975 59049 16 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1459975 59049 13141823 531441 21 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13141823 531441 118292791 4782969 35 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 118292791 4782969 4381973 177147 29 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4381973 177147 258756411613 10460353203 39 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 258756411613 10460353203 412543009271897383 16677181699666569 124 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 412543009271897383 16677181699666569 118317367 4782969 78 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 118317367 4782969 11138798360065757981 450283905890997363 64 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 11138798360065757981 450283905890997363 12946451524766523616394633423 523347633027360537213511521 116 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 12946451524766523616394633423 523347633027360537213511521 28751972149 1162261467 124 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 28751972149 1162261467 258776137949 10460353203 37 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_276 : Basin 118395383 4782969 := by
  have cell0 := extend 258776137949 10460353203 2329052350405 94143178827 54 (by decide) (by decide) (by decide +kernel) block_264
  have cell1 := extend 2329052350405 94143178827 3194896589 129140163 62 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3194896589 129140163 355017637 14348907 34 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 355017637 14348907 13150015 531441 29 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 13150015 531441 6013 243 35 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 6013 243 4384085 177147 24 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 4384085 177147 162383 6561 21 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 162383 6561 188735133279125 7625597484987 70 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 188735133279125 7625597484987 9589108519 387420489 78 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 9589108519 387420489 258914318621 10460353203 37 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 258914318621 10460353203 2330295976453 94143178827 51 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2330295976453 94143178827 118395383 4782969 51 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_288 : Basin 18211 729 := by
  have cell0 := extend 118395383 4782969 4385621 177147 32 (by decide) (by decide) (by decide +kernel) block_276
  have cell1 := extend 4385621 177147 39478781 1594323 24 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 39478781 1594323 487405 19683 43 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 487405 19683 4388693 177147 24 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 4388693 177147 223 9 21 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 223 9 673 27 5 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 673 27 9656868083 387420489 35 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 9656868083 387420489 3219043409 129140163 35 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3219043409 129140163 9657392371 387420489 35 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 9657392371 387420489 490673 19683 35 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 490673 19683 1474067 59049 18 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1474067 59049 18211 729 16 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_300 : Basin 1511383 59049 := by
  have cell0 := extend 18211 729 358478089 14348907 40 (by decide) (by decide) (by decide +kernel) block_288
  have cell1 := extend 358478089 14348907 491953 19683 26 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 491953 19683 25 1 26 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 25 1 51 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 51 2 689 27 5 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 689 27 6205 243 8 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 6205 243 4525525 177147 26 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 4525525 177147 55877 2187 24 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 55877 2187 2071 81 13 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2071 81 55925 2187 18 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 55925 2187 167903 6561 15 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 167903 6561 1511383 59049 18 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_312 : Basin 368096885 14348907 := by
  have cell0 := extend 1511383 59049 6221 243 16 (by decide) (by decide) (by decide +kernel) block_300
  have cell1 := extend 6221 243 4537189 177147 26 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 4537189 177147 56021 2187 24 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 56021 2187 18695 729 13 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 18695 729 11547488329374574957 450283905890997363 86 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 11547488329374574957 450283905890997363 195558452108069 7625597484987 64 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 195558452108069 7625597484987 3311823389 129140163 48 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3311823389 129140163 804932467079 31381059609 35 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 804932467079 31381059609 29814799109 1162261467 53 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 29814799109 1162261467 21735458312509 847288609443 53 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 21735458312509 847288609443 15845157699753653 617673396283947 108 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 15845157699753653 617673396283947 368096885 14348907 72 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_324 : Basin 27 1 := by
  have cell0 := extend 368096885 14348907 1104814943 43046721 35 (by decide) (by decide) (by decide +kernel) block_312
  have cell1 := extend 1104814943 43046721 77 3 51 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 77 3 26 1 2 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 26 1 53 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 53 2 80 3 2 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 80 3 721 27 5 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 721 27 241 9 7 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 241 9 6509 243 16 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 6509 243 58645 2187 13 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 58645 2187 725 27 12 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 725 27 2183 81 7 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2183 81 27 1 8 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_336 : Basin 2327 81 := by
  have cell0 := extend 27 1 55 2 1 (by decide) (by decide) (by decide +kernel) block_324
  have cell1 := extend 55 2 745 27 7 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 745 27 83 3 5 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 83 3 28 1 2 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 28 1 57 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 57 2 86 3 2 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 86 3 1234012711 43046721 32 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1234012711 43046721 411348493 14348907 32 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 411348493 14348907 1234078247 43046721 32 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1234078247 43046721 62701 2187 32 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 62701 2187 188359 6561 15 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 188359 6561 2327 81 13 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_348 : Basin 61 2 := by
  have cell0 := extend 2327 81 45806213 1594323 32 (by decide) (by decide) (by decide +kernel) block_336
  have cell1 := extend 45806213 1594323 62861 2187 23 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 62861 2187 566261 19683 23 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 566261 19683 15293143 531441 21 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 15293143 531441 259 9 21 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 259 9 29 1 4 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 29 1 59 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 59 2 193615 6561 13 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 193615 6561 797 27 21 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 797 27 89 3 5 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 89 3 30 1 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 30 1 61 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_360 : Basin 11984905655 387420489 := by
  have cell0 := extend 61 2 92 3 2 (by decide) (by decide) (by decide +kernel) block_348
  have cell1 := extend 92 3 277 9 4 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 277 9 833 27 5 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 833 27 2503 81 7 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2503 81 22535 729 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 22535 729 147859495 4782969 40 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 147859495 4782969 608509 19683 31 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 608509 19683 16434863 531441 21 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 16434863 531441 147930151 4782969 24 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 147930151 4782969 1826551 59049 24 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1826551 59049 7517 243 21 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7517 243 11984905655 387420489 37 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_372 : Basin 235922536628293 7625597484987 := by
  have cell0 := extend 11984905655 387420489 49322285 1594323 40 (by decide) (by decide) (by decide +kernel) block_360
  have cell1 := extend 49322285 1594323 13930077268777810061 450283905890997363 69 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13930077268777810061 450283905890997363 1547794181946887525 50031545098999707 77 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1547794181946887525 50031545098999707 13930218006266165389 450283905890997363 129 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 13930218006266165389 450283905890997363 202975 6561 96 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 202975 6561 5480453 177147 40 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5480453 177147 147973255 4782969 26 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 147973255 4782969 443927957 14348907 26 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 443927957 14348907 6369891750807367 205891132094649 78 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6369891750807367 205891132094649 970872719335 31381059609 96 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 970872719335 31381059609 3995367997 129140163 110 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3995367997 129140163 235922536628293 7625597484987 67 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_384 : Basin 141318492546090079663095951683985692671261107936204187967958075034084535 4567759074507740406477787437675267212178680251724974985372646979033929 := by
  have cell0 := extend 235922536628293 7625597484987 2123303903396461 68630377364883 132 (by decide) (by decide) (by decide +kernel) block_372
  have cell1 := extend 2123303903396461 68630377364883 78640890282007 2541865828329 83 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 78640890282007 2541865828329 57329209955107199 1853020188851841 112 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 57329209955107199 1853020188851841 91401278115011423873197 2954312706550833698643 121 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 91401278115011423873197 2954312706550833698643 125378982463877220341 4052555153018976267 189 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 125378982463877220341 4052555153018976267 5397154078500365696746506293 174449211009120179071170507 121 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5397154078500365696746506293 174449211009120179071170507 145723160151791675941147385239 4710128697246244834921603689 121 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 145723160151791675941147385239 4710128697246244834921603689 16191462240112783108666906783 523347633027360537213511521 215 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 16191462240112783108666906783 523347633027360537213511521 232329785877893249185879246539348085 7509466514979724803946715958257547 222 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 232329785877893249185879246539348085 7509466514979724803946715958257547 7179723240668570583445265443940753589891440725329144251040622085405 232066203043628532565045340531182604896544238770765380550355483363 329 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 7179723240668570583445265443940753589891440725329144251040622085405 232066203043628532565045340531182604896544238770765380550355483363 193852527498063665717349094097267213703286102057355844691074265123343 6265787482177970379256224194341930332206694446810665274859598050801 329 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 193852527498063665717349094097267213703286102057355844691074265123343 6265787482177970379256224194341930332206694446810665274859598050801 141318492546090079663095951683985692671261107936204187967958075034084535 4567759074507740406477787437675267212178680251724974985372646979033929 362 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_396 : Basin 76263870947742289409850115255839034044109048775238989623 2465034704958067503996131453373943813074726512397600969 := by
  have cell0 := extend 141318492546090079663095951683985692671261107936204187967958075034084535 4567759074507740406477787437675267212178680251724974985372646979033929 313843090319783722203610745502799936149415784816402861 10144175740568179028790664417176723510595582355545683 433 (by decide) (by decide) (by decide +kernel) block_384
  have cell1 := extend 313843090319783722203610745502799936149415784816402861 10144175740568179028790664417176723510595582355545683 13509915946773638141512838398058444469906018670563395283064813 436673502879206784130402698570834024654748577491697818855443 338 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13509915946773638141512838398058444469906018670563395283064813 436673502879206784130402698570834024654748577491697818855443 797747026741130959931950072248245699914195306630903544064510048629 25785133671514281396116148947909178321838248752307264505595053707 343 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 797747026741130959931950072248245699914195306630903544064510048629 25785133671514281396116148947909178321838248752307264505595053707 8473763438635554296072398292521944258426266712637001023 273892744995340833777347939263771534786080723599733441 318 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8473763438635554296072398292521944258426266712637001023 273892744995340833777347939263771534786080723599733441 927190629595075472190563188237470716990029425706752343122548740593734481431 29969067287845284806900763378587428179104321131567560879029936829441608169 329 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 927190629595075472190563188237470716990029425706752343122548740593734481431 29969067287845284806900763378587428179104321131567560879029936829441608169 40529747840328620112530689473042543954131395563283154792236999 1310020508637620352391208095712502073964245732475093456566329 381 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 40529747840328620112530689473042543954131395563283154792236999 1310020508637620352391208095712502073964245732475093456566329 1501101771864050031975902034240801696168435322399740102166981 48519278097689642681155855396759336072749841943521979872827 343 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1501101771864050031975902034240801696168435322399740102166981 48519278097689642681155855396759336072749841943521979872827 9848728725200592745671809647923031041694450844802732860447793637 318334983598941745631063567258138003973311712991447709945617947 302 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 9848728725200592745671809647923031041694450844802732860447793637 318334983598941745631063567258138003973311712991447709945617947 40529747840333004617442682181797155008629544412342122589865927 1310020508637620352391208095712502073964245732475093456566329 302 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 40529747840333004617442682181797155008629544412342122589865927 1310020508637620352391208095712502073964245732475093456566329 4503305315592880846746371554181506930921664108709048272772431 145557834293068928043467566190278008218249525830565939618481 299 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4503305315592880846746371554181506930921664108709048272772431 145557834293068928043467566190278008218249525830565939618481 21539169722016686318678948381124817532727079950873679462273721274199 696198609130885597695136021593547814689632716312296141651066450089 451 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 21539169722016686318678948381124817532727079950873679462273721274199 696198609130885597695136021593547814689632716312296141651066450089 76263870947742289409850115255839034044109048775238989623 2465034704958067503996131453373943813074726512397600969 329 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_408 : Basin 1094303191689955975243061944936868492132208266462544708992864765 35370553733215749514562618584237555997034634776827523327290883 := by
  have cell0 := extend 76263870947742289409850115255839034044109048775238989623 2465034704958067503996131453373943813074726512397600969 265915675580579985779697445433525104656219433373455345231255147303 8595044557171427132038716315969726107279416250769088168531684569 281 (by decide) (by decide) (by decide +kernel) block_396
  have cell1 := extend 265915675580579985779697445433525104656219433373455345231255147303 8595044557171427132038716315969726107279416250769088168531684569 25421290315928963633415725500707368493551448499416983485 821678234986022501332043817791314604358242170799200323 402 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 25421290315928963633415725500707368493551448499416983485 821678234986022501332043817791314604358242170799200323 6177373546770961170372006602903305901115728468973386791015 199667811101603467823686647723289448859052847504205678489 264 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 6177373546770961170372006602903305901115728468973386791015 199667811101603467823686647723289448859052847504205678489 121589243521093228345786163633712466371732329313441359376602965 3930061525912861057173624287137506221892737197425280369698987 484 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 121589243521093228345786163633712466371732329313441359376602965 3930061525912861057173624287137506221892737197425280369698987 797747026741898797791566710745820601711754559283907156539112208757 25785133671514281396116148947909178321838248752307264505595053707 305 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 797747026741898797791566710745820601711754559283907156539112208757 25785133671514281396116148947909178321838248752307264505595053707 3282909575069563933388621007003619109951419812519545693009655287 106111661199647248543687855752712667991103904330482569981872649 324 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3282909575069563933388621007003619109951419812519545693009655287 106111661199647248543687855752712667991103904330482569981872649 88638558526879722779169394033685956541957036411839861386184700173 2865014852390475710679572105323242035759805416923029389510561523 302 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 88638558526879722779169394033685956541957036411839861386184700173 2865014852390475710679572105323242035759805416923029389510561523 4434724038447947965656849507161325756569169595227522925012708205298000496462224863 143341119796678074027577337316118932770382415738332565090012937927177499182473761 484 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4434724038447947965656849507161325756569169595227522925012708205298000496462224863 143341119796678074027577337316118932770382415738332565090012937927177499182473761 265915675580651140958921196857763794212020721026016605557946159911 8595044557171427132038716315969726107279416250769088168531684569 429 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 265915675580651140958921196857763794212020721026016605557946159911 8595044557171427132038716315969726107279416250769088168531684569 21539169722033053705829355329153221370413568309660267606577832496983 696198609130885597695136021593547814689632716312296141651066450089 305 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 21539169722033053705829355329153221370413568309660267606577832496983 696198609130885597695136021593547814689632716312296141651066450089 40529747840368306786294936952352698616798019859199535612315591 1310020508637620352391208095712502073964245732475093456566329 403 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 40529747840368306786294936952352698616798019859199535612315591 1310020508637620352391208095712502073964245732475093456566329 1094303191689955975243061944936868492132208266462544708992864765 35370553733215749514562618584237555997034634776827523327290883 302 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_420 : Basin 21211147599453275730369402740352698037189107592183266031540751722576367856228576140395367 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 := by
  have cell0 := extend 1094303191689955975243061944936868492132208266462544708992864765 35370553733215749514562618584237555997034634776827523327290883 2393241080225938301125711143288482879048774877017134919571850013791 77355401014542844188348446843727534965514746256921793516785161121 318 (by decide) (by decide) (by decide +kernel) block_408
  have cell1 := extend 2393241080225938301125711143288482879048774877017134919571850013791 77355401014542844188348446843727534965514746256921793516785161121 29546186175628904867667461691082214323398917036601965122490099119 955004950796825236893190701774414011919935138974343129836853841 305 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 29546186175628904867667461691082214323398917036601965122490099119 955004950796825236893190701774414011919935138974343129836853841 88638558526888211180679011917834883543465452583618023042394304781 2865014852390475710679572105323242035759805416923029389510561523 329 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 88638558526888211180679011917834883543465452583618023042394304781 2865014852390475710679572105323242035759805416923029389510561523 1271866432916376150870434618766553645588527227063104304977914761806203503 41109831670569663658300086939077404909608122265524774868353822811305361 329 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1271866432916376150870434618766553645588527227063104304977914761806203503 41109831670569663658300086939077404909608122265524774868353822811305361 64617509166101556834356005000817630282677450783567151138852864437765 2088595827392656793085408064780643444068898148936888424953199350267 329 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 64617509166101556834356005000817630282677450783567151138852864437765 2088595827392656793085408064780643444068898148936888424953199350267 797747026741996893781464360949690433037726476200186462731396757877 25785133671514281396116148947909178321838248752307264505595053707 329 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 797747026741996893781464360949690433037726476200186462731396757877 25785133671514281396116148947909178321838248752307264505595053707 423955477638793807376099951750525701080539611181259057190517833382358565 13703277223523221219433362313025801636536040755174924956117940937101787 338 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 423955477638793807376099951750525701080539611181259057190517833382358565 13703277223523221219433362313025801636536040755174924956117940937101787 309063543198680698916018052522829859238765900867428986909392820021812733789 9989689095948428268966921126195809393034773710522520293009978943147202723 329 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 309063543198680698916018052522829859238765900867428986909392820021812733789 9989689095948428268966921126195809393034773710522520293009978943147202723 2356794177717030583027462051668136990750688581421276039995902630072145443872431163827183 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 465 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2356794177717030583027462051668136990750688581421276039995902630072145443872431163827183 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 304356784267828298524693351067840058158343502154531590104161880454539784179155038141944523115021 9837555143550917382917826742065912104786424172347944295354628212558981144492673444236470334963 509 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 304356784267828298524693351067840058158343502154531590104161880454539784179155038141944523115021 9837555143550917382917826742065912104786424172347944295354628212558981144492673444236470334963 9698741472086545751177752204201464723969003674100425112145874448247235471954947665941 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 497 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 9698741472086545751177752204201464723969003674100425112145874448247235471954947665941 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 21211147599453275730369402740352698037189107592183266031540751722576367856228576140395367 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 541 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_432 : Basin 3282909575069961461833975012597370512225918641500892106661344759 106111661199647248543687855752712667991103904330482569981872649 := by
  have cell0 := extend 21211147599453275730369402740352698037189107592183266031540751722576367856228576140395367 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 54749679487016691601178282361251664916864486217546647016827419807005099760787247 1769643454279976222562683176742209046547931058497932902345838739841697520771281 441 (by decide) (by decide) (by decide +kernel) block_420
  have cell1 := extend 54749679487016691601178282361251664916864486217546647016827419807005099760787247 1769643454279976222562683176742209046547931058497932902345838739841697520771281 3815599298749145051022616489089826789198534401589633527509091058445541197 123329495011708990974900260817232214728824366796574324605061468433916083 497 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3815599298749145051022616489089826789198534401589633527509091058445541197 123329495011708990974900260817232214728824366796574324605061468433916083 164249038461050108836762698613673080200059568136504961872729622348784405508971917 5308930362839928667688049530226627139643793175493798707037516219525092562313843 484 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 164249038461050108836762698613673080200059568136504961872729622348784405508971917 5308930362839928667688049530226627139643793175493798707037516219525092562313843 75102440997279428379150913095302632165942070066231836985340438212058445405511 2427494450315468069358961833665581682507450011656972431201424883184770261689 484 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 75102440997279428379150913095302632165942070066231836985340438212058445405511 2427494450315468069358961833665581682507450011656972431201424883184770261689 2027765906926544617659092069860859885823222846705462879314687632774948755592829 65542350158517637872691969508970705427701150314738255642438471845988797065603 362 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2027765906926544617659092069860859885823222846705462879314687632774948755592829 65542350158517637872691969508970705427701150314738255642438471845988797065603 1478241346149451033266872487543692535923748481117022085197034713235652062058760693 47780373265559358009192445772039644256794138579444188363337645975725833060824587 484 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1478241346149451033266872487543692535923748481117022085197034713235652062058760693 47780373265559358009192445772039644256794138579444188363337645975725833060824587 103021181066226928931814115978786850979939275258252937447456347506098638111 3329896365316142756322307042065269797678257903507506764336659647715734241 429 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 103021181066226928931814115978786850979939275258252937447456347506098638111 3329896365316142756322307042065269797678257903507506764336659647715734241 47106164182088222615058798064922174549884342935648284487680608098159677 1522586358169246802159262479225089070726226750574991661790882326344643 484 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 47106164182088222615058798064922174549884342935648284487680608098159677 1522586358169246802159262479225089070726226750574991661790882326344643 675921968975515154645132654037719875701348198036623661250902357838922756736895 21847450052839212624230656502990235142567050104912751880812823948662932355201 433 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 675921968975515154645132654037719875701348198036623661250902357838922756736895 21847450052839212624230656502990235142567050104912751880812823948662932355201 11446797896247443195604447931454209032200801689591496213670186394880843239 369988485035126972924700782451696644186473100389722973815184405301748249 390 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 11446797896247443195604447931454209032200801689591496213670186394880843239 369988485035126972924700782451696644186473100389722973815184405301748249 21539169722033964022585189804668465390363213304567022579345280700247 696198609130885597695136021593547814689632716312296141651066450089 338 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 21539169722033964022585189804668465390363213304567022579345280700247 696198609130885597695136021593547814689632716312296141651066450089 3282909575069961461833975012597370512225918641500892106661344759 106111661199647248543687855752712667991103904330482569981872649 305 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_444 : Basin 11272473491401527498660436185456759599767685970152482059913253130882669341029173052613429956855 364353894205589532700660249706144892769867561938812751679801044909591894240469386823572975369 := by
  have cell0 := extend 3282909575069961461833975012597370512225918641500892106661344759 106111661199647248543687855752712667991103904330482569981872649 34340393688742536309514715042663408185783634328249253241657231602192767413 1109965455105380918774102347355089932559419301169168921445553215905244747 403 (by decide) (by decide) (by decide +kernel) block_432
  have cell1 := extend 34340393688742536309514715042663408185783634328249253241657231602192767413 1109965455105380918774102347355089932559419301169168921445553215905244747 29546186175630027300924931824523394753350443141961060878683104687 955004950796825236893190701774414011919935138974343129836853841 329 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 29546186175630027300924931824523394753350443141961060878683104687 955004950796825236893190701774414011919935138974343129836853841 9848728725210258529921081748939171679994931292955708238715036133 318334983598941745631063567258138003973311712991447709945617947 302 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 9848728725210258529921081748939171679994931292955708238715036133 318334983598941745631063567258138003973311712991447709945617947 6083297720779888543724053832825755006514509278740718858092675076776776188003191 196627050475552913618075908526912116283103450944214766927315415537966391196809 392 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6083297720779888543724053832825755006514509278740718858092675076776776188003191 196627050475552913618075908526912116283103450944214766927315415537966391196809 1077637941342995013690203924413210464504873493330913747808086738935899926631099407021 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 440 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1077637941342995013690203924413210464504873493330913747808086738935899926631099407021 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 119737549038110569058887843668418849241437093489937382484073825455354427893948933765 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 394 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 119737549038110569058887843668418849241437093489937382484073825455354427893948933765 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 21211147599454175084911275066835015592818764364004742082552725489851789700734035494372199 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 484 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 21211147599454175084911275066835015592818764364004742082552725489851789700734035494372199 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 2356794177717130663148311939558575598274168303940444444032741547517918751281904015631343 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 484 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2356794177717130663148311939558575598274168303940444444032741547517918751281904015631343 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 21211147599454176851758339845219345176116265106923257910036622365470747822340236786991975 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 381 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 21211147599454176851758339845219345176116265106923257910036622365470747822340236786991975 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 1252497054600169689908912565796252337871135938714745825193143496309028804709468114758956206335 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 429 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1252497054600169689908912565796252337871135938714745825193143496309028804709468114758956206335 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 417499018200056572952311625041767064587960730295574262836879887573056604857954705579079538773 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 409 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 417499018200056572952311625041767064587960730295574262836879887573056604857954705579079538773 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 11272473491401527498660436185456759599767685970152482059913253130882669341029173052613429956855 364353894205589532700660249706144892769867561938812751679801044909591894240469386823572975369 489 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_456 : Basin 119737549038110697680240075845943867328368004561311317890789512414234415559904913029 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 := by
  have cell0 := extend 11272473491401527498660436185456759599767685970152482059913253130882669341029173052613429956855 364353894205589532700660249706144892769867561938812751679801044909591894240469386823572975369 2739211058410571206259240554427761230846312572554137974039077321257725970077266525430994444622453 88537996291958256446260440678593208943077817551131498658191653913030830300434060998128233014667 484 (by decide) (by decide) (by decide +kernel) block_444
  have cell1 := extend 2739211058410571206259240554427761230846312572554137974039077321257725970077266525430994444622453 88537996291958256446260440678593208943077817551131498658191653913030830300434060998128233014667 1252497054600169747804957184454350049656628443058699751828135829129310824438260118715521026303 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 489 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1252497054600169747804957184454350049656628443058699751828135829129310824438260118715521026303 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 572700985185262803267028212275071593087899169773624216810731153877613521148885613930699741 18511095575145533338447403836109581505353226740782032803932380476024584374357028238763043 409 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 572700985185262803267028212275071593087899169773624216810731153877613521148885613930699741 18511095575145533338447403836109581505353226740782032803932380476024584374357028238763043 87288673248782625333488705068763585043939107289083663795119579887788463573432562118845 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 422 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 87288673248782625333488705068763585043939107289083663795119579887788463573432562118845 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 3757491163800509290475616119326157310565206954120308951400115604874926506177939730288556333821 121451298068529844233553416568714964256622520646270917226600348303197298080156462274524325123 394 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 3757491163800509290475616119326157310565206954120308951400115604874926506177939730288556333821 121451298068529844233553416568714964256622520646270917226600348303197298080156462274524325123 5154308866667365626833415544063469473434074101322851605241239438358061082818765428634958533 166599860176309800046026634524986233548179040667038295235391424284221259369213254148867387 394 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5154308866667365626833415544063469473434074101322851605241239438358061082818765428634958533 166599860176309800046026634524986233548179040667038295235391424284221259369213254148867387 139166339400018880970759191355041443249203204539459794378231016838836714818730417191357133511 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 394 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 139166339400018880970759191355041443249203204539459794378231016838836714818730417191357133511 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 785598059239043738429339894267892864351545762034160213373819773716281054761280639858341 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 429 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 785598059239043738429339894267892864351545762034160213373819773716281054761280639858341 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 927190629596081718658859522486799942820498835798544326780217207818178622999 29969067287845284806900763378587428179104321131567560879029936829441608169 430 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 927190629596081718658859522486799942820498835798544326780217207818178622999 29969067287845284806900763378587428179104321131567560879029936829441608169 164249038461057109439698676402712708829058222907280385969392279596494657188978061 5308930362839928667688049530226627139643793175493798707037516219525092562313843 430 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 164249038461057109439698676402712708829058222907280385969392279596494657188978061 5308930362839928667688049530226627139643793175493798707037516219525092562313843 6083297720779893917324873834889236418835746067588461692339486286436017435804535 196627050475552913618075908526912116283103450944214766927315415537966391196809 422 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 6083297720779893917324873834889236418835746067588461692339486286436017435804535 196627050475552913618075908526912116283103450944214766927315415537966391196809 119737549038110697680240075845943867328368004561311317890789512414234415559904913029 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 394 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_468 : Basin 404879580062500579585835183018969753393969906230828857023489784810321414794331531147612930827056277218446803010043459098295514158767029 13086697590606049824350852503626336293843757278081792174783812611032824335644861742036169574998713491171057585998608659296292858913867 := by
  have cell0 := extend 119737549038110697680240075845943867328368004561311317890789512414234415559904913029 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 8344715666364748323434089774303403821081228251487719118645905132706290017999 269721605590607563262106870407286853611938890184108047911269431464974473521 484 (by decide) (by decide) (by decide +kernel) block_456
  have cell1 := extend 8344715666364748323434089774303403821081228251487719118645905132706290017999 269721605590607563262106870407286853611938890184108047911269431464974473521 9698741472086975642491042985079230037124721366394095209613778158193176661901924691989 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 546 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 9698741472086975642491042985079230037124721366394095209613778158193176661901924691989 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 261866019746348397561228934921649510480414375108844190268443787634308211171545757078071 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 497 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 261866019746348397561228934921649510480414375108844190268443787634308211171545757078071 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 1478241346149516900997051730466671833336286645610287116255326402276167251354569205 47780373265559358009192445772039644256794138579444188363337645975725833060824587 422 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1478241346149516900997051730466671833336286645610287116255326402276167251354569205 47780373265559358009192445772039644256794138579444188363337645975725833060824587 225307322991848616108859754207702441911488802127794661887405846978035667638229 7282483350946404208076885500996745047522350034970917293604274649554310785067 430 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 225307322991848616108859754207702441911488802127794661887405846978035667638229 7282483350946404208076885500996745047522350034970917293604274649554310785067 103021181066231659170549782274150114082742613124861041242911641489316580639 3329896365316142756322307042065269797678257903507506764336659647715734241 397 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 103021181066231659170549782274150114082742613124861041242911641489316580639 3329896365316142756322307042065269797678257903507506764336659647715734241 1252497054600174634459508030602860615339129051512891632522479922965829726099837155704723458303 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 430 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1252497054600174634459508030602860615339129051512891632522479922965829726099837155704723458303 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 75102440997282924529596030529583148341257950520576569687766412563911175724359 2427494450315468069358961833665581682507450011656972431201424883184770261689 389 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 75102440997282924529596030529583148341257950520576569687766412563911175724359 2427494450315468069358961833665581682507450011656972431201424883184770261689 2027765906926642253308207466710829315152329778756577347041424406385328441775741 65542350158517637872691969508970705427701150314738255642438471845988797065603 392 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2027765906926642253308207466710829315152329778756577347041424406385328441775741 65542350158517637872691969508970705427701150314738255642438471845988797065603 87288673248783138394121935164896359140051581076774315452411628228651559163117944205501 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 430 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 87288673248783138394121935164896359140051581076774315452411628228651559163117944205501 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 17698266960266077539857966943206688918053975916223583190456152605907872489676727952846612457244099978881776868566313315269 572051244350389846769299534113832523103781279047445012311130964732658735101919489469143082938722672929266113335592178747 489 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 17698266960266077539857966943206688918053975916223583190456152605907872489676727952846612457244099978881776868566313315269 572051244350389846769299534113832523103781279047445012311130964732658735101919489469143082938722672929266113335592178747 404879580062500579585835183018969753393969906230828857023489784810321414794331531147612930827056277218446803010043459098295514158767029 13086697590606049824350852503626336293843757278081792174783812611032824335644861742036169574998713491171057585998608659296292858913867 565 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_480 : Basin 696989357643351154114554773015693663 22528399544939174411840147874772641 := by
  have cell0 := extend 404879580062500579585835183018969753393969906230828857023489784810321414794331531147612930827056277218446803010043459098295514158767029 13086697590606049824350852503626336293843757278081792174783812611032824335644861742036169574998713491171057585998608659296292858913867 193852527498314815428993449225205426634077562466305413892949708638735 6265787482177970379256224194341930332206694446810665274859598050801 684 (by decide) (by decide) (by decide +kernel) block_468
  have cell1 := extend 193852527498314815428993449225205426634077562466305413892949708638735 6265787482177970379256224194341930332206694446810665274859598050801 2393241080226132482079253476373807093430388893244258485393239977055 77355401014542844188348446843727534965514746256921793516785161121 329 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2393241080226132482079253476373807093430388893244258485393239977055 77355401014542844188348446843727534965514746256921793516785161121 121589243521116612371983458080403725329055789841755854297290581 3930061525912861057173624287137506221892737197425280369698987 329 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 121589243521116612371983458080403725329055789841755854297290581 3930061525912861057173624287137506221892737197425280369698987 797747026742052220387447159610561951730753783810178557713743657333 25785133671514281396116148947909178321838248752307264505595053707 305 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 797747026742052220387447159610561951730753783810178557713743657333 25785133671514281396116148947909178321838248752307264505595053707 55596361920950068514889707105178219397797152181851543092127 1797010299914431210413179829509605039731475627537851106401 324 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 55596361920950068514889707105178219397797152181851543092127 1797010299914431210413179829509605039731475627537851106401 927190629596121293176718568224700506120858176957476731097625322636417005079 29969067287845284806900763378587428179104321131567560879029936829441608169 329 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 927190629596121293176718568224700506120858176957476731097625322636417005079 29969067287845284806900763378587428179104321131567560879029936829441608169 40529747840374335480548926926890288816732974526655616334055367 1310020508637620352391208095712502073964245732475093456566329 381 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 40529747840374335480548926926890288816732974526655616334055367 1310020508637620352391208095712502073964245732475093456566329 1501101771865743193754355273272199654042567876598720159271365 48519278097689642681155855396759336072749841943521979872827 343 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1501101771865743193754355273272199654042567876598720159271365 48519278097689642681155855396759336072749841943521979872827 9848728725211701580100241349208033043306634532902241015109657061 318334983598941745631063567258138003973311712991447709945617947 302 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 9848728725211701580100241349208033043306634532902241015109657061 318334983598941745631063567258138003973311712991447709945617947 40529747840378719985460919635644899871231123375714584131684295 1310020508637620352391208095712502073964245732475093456566329 302 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 40529747840378719985460919635644899871231123375714584131684295 1310020508637620352391208095712502073964245732475093456566329 6272904218712789134575656689960047703 202755595904452569706561330872953769 299 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 6272904218712789134575656689960047703 202755595904452569706561330872953769 696989357643351154114554773015693663 22528399544939174411840147874772641 273 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_492 : Basin 11803576066927312621836938075335 381520424476945831628649898809 := by
  have cell0 := extend 696989357643351154114554773015693663 22528399544939174411840147874772641 35410727919744622585123795113557 1144561273430837494885949696427 219 (by decide) (by decide) (by decide +kernel) block_480
  have cell1 := extend 35410727919744622585123795113557 1144561273430837494885949696427 2090968072949962959435442743268023325 67585198634817523235520443624317923 184 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2090968072949962959435442743268023325 67585198634817523235520443624317923 145723160170238420014856936855 4710128697246244834921603689 205 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 145723160170238420014856936855 4710128697246244834921603689 48574386729561721362855496157 1570042899082081611640534563 132 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 48574386729561721362855496157 1570042899082081611640534563 822611504521642535611925 26588814358957503287787 235 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 822611504521642535611925 26588814358957503287787 199894595715852726465330671 6461081889226673298932241 215 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 199894595715852726465330671 6461081889226673298932241 3385232530922731460311 109418989131512359209 134 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3385232530922731460311 109418989131512359209 91401278475651237783725 2954312706550833698643 105 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 91401278475651237783725 2954312706550833698643 274203836552853620193799 8862938119652501095929 124 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 274203836552853620193799 8862938119652501095929 2467834531227482395429439 79766443076872509863361 167 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2467834531227482395429439 79766443076872509863361 77443262562907503120136987480082471 2503155504993241601315571986085849 221 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 77443262562907503120136987480082471 2503155504993241601315571986085849 11803576066927312621836938075335 381520424476945831628649898809 167 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_504 : Basin 77443282711165812029586060496259111 2503155504993241601315571986085849 := by
  have cell0 := extend 11803576066927312621836938075335 381520424476945831628649898809 1547888685967763557 50031545098999707 132 (by decide) (by decide) (by decide +kernel) block_492
  have cell1 := extend 1547888685967763557 50031545098999707 41792994796007522983 1350851717672992089 132 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 41792994796007522983 1350851717672992089 599683802671782479412984269 19383245667680019896796723 105 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 599683802671782479412984269 19383245667680019896796723 4643666332781197615 150094635296999121 97 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 4643666332781197615 150094635296999121 171987647045190781 5559060566555523 105 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 171987647045190781 5559060566555523 1547888892126193765 50031545098999707 100 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1547888892126193765 50031545098999707 515963009855049079 16677181699666569 112 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 515963009855049079 16677181699666569 13931001403525278605 450283905890997363 105 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 13931001403525278605 450283905890997363 1128411127979198728093 36472996377170786403 132 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1128411127979198728093 36472996377170786403 41793005310087463591 1350851717672992089 137 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 41793005310087463591 1350851717672992089 10155700305744416441477 328256967394537077627 221 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 10155700305744416441477 328256967394537077627 77443282711165812029586060496259111 2503155504993241601315571986085849 162 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_516 : Basin 2090968637551513042083080629856967709 67585198634817523235520443624317923 := by
  have cell0 := extend 77443282711165812029586060496259111 2503155504993241601315571986085849 437169597633719794086185294021 14130386091738734504764811067 207 (by decide) (by decide) (by decide +kernel) block_504
  have cell1 := extend 437169597633719794086185294021 14130386091738734504764811067 599683947624399499071715789 19383245667680019896796723 186 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 599683947624399499071715789 19383245667680019896796723 8604809201338951324255514061517487 278128389443693511257285776231761 226 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 8604809201338951324255514061517487 278128389443693511257285776231761 199894649400286750458379759 6461081889226673298932241 167 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 199894649400286750458379759 6461081889226673298932241 5397155536690046023893370933 174449211009120179071170507 167 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5397155536690046023893370933 174449211009120179071170507 1111226463560394023991261518998537574581837 35917545547686059365808220080151141317043 272 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1111226463560394023991261518998537574581837 35917545547686059365808220080151141317043 106232212437921218041258560209663 3433683820292512484657849089281 197 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 106232212437921218041258560209663 3433683820292512484657849089281 169368459633645213408624667384041956653 5474401089420219382077155933569751763 189 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 169368459633645213408624667384041956653 5474401089420219382077155933569751763 8604809207717181718451164928094895 278128389443693511257285776231761 246 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 8604809207717181718451164928094895 278128389443693511257285776231761 318696637332653120055254261483773 10301051460877537453973547267843 276 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 318696637332653120055254261483773 10301051460877537453973547267843 77443282872099160696467485672523815 2503155504993241601315571986085849 265 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 77443282872099160696467485672523815 2503155504993241601315571986085849 2090968637551513042083080629856967709 67585198634817523235520443624317923 219 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_528 : Basin 599683948777321003678562765 19383245667680019896796723 := by
  have cell0 := extend 2090968637551513042083080629856967709 67585198634817523235520443624317923 30003114520472149440835906343733755388504607 969773729787523602876821942164080815560161 262 (by decide) (by decide) (by decide +kernel) block_516
  have cell1 := extend 30003114520472149440835906343733755388504607 969773729787523602876821942164080815560161 232329848621133185367860973716396149 7509466514979724803946715958257547 215 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 232329848621133185367860973716396149 7509466514979724803946715958257547 956089912035738292028719946160887 30903154382632612361920641803529 265 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 956089912035738292028719946160887 30903154382632612361920641803529 48574399839433786251895114205 1570042899082081611640534563 216 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 48574399839433786251895114205 1570042899082081611640534563 8604809209083864093384158188221103 278128389443693511257285776231761 162 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 8604809209083864093384158188221103 278128389443693511257285776231761 2090968637838811046002330798280088605 67585198634817523235520443624317923 219 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2090968637838811046002330798280088605 67585198634817523235520443624317923 232329848657353588717518562829031541 7509466514979724803946715958257547 207 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 232329848657353588717518562829031541 7509466514979724803946715958257547 956089912187591889243496975063799 30903154382632612361920641803529 297 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 956089912187591889243496975063799 30903154382632612361920641803529 508105379023015376274152041246573965191 16423203268260658146231467800709255289 205 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 508105379023015376274152041246573965191 16423203268260658146231467800709255289 25814427630273906829189047501428749 834385168331080533771857328695283 189 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 25814427630273906829189047501428749 834385168331080533771857328695283 56456153227708847838700874920951805711 1824800363140073127359051977856583921 205 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 56456153227708847838700874920951805711 1824800363140073127359051977856583921 599683948777321003678562765 19383245667680019896796723 162 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_540 : Basin 7403505634633245339967165 239299329230617529590083 := by
  have cell0 := extend 599683948777321003678562765 19383245667680019896796723 91401303033174724683949 2954312706550833698643 226 (by decide) (by decide) (by decide +kernel) block_528
  have cell1 := extend 91401303033174724683949 2954312706550833698643 48574399909217062478000949725 1570042899082081611640534563 137 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 48574399909217062478000949725 1570042899082081611640534563 956089917802559086581827919567607 30903154382632612361920641803529 167 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 956089917802559086581827919567607 30903154382632612361920641803529 822611731802172149526037 26588814358957503287787 167 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 822611731802172149526037 26588814358957503287787 30467101198708226035087 984770902183611232881 121 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 30467101198708226035087 984770902183611232881 48574400192866151908770056669 1570042899082081611640534563 167 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 48574400192866151908770056669 1570042899082081611640534563 1311508805502534006716144355919 42391158275216203514294433201 132 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1311508805502534006716144355919 42391158275216203514294433201 599683953396888321453849037 19383245667680019896796723 215 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 599683953396888321453849037 19383245667680019896796723 22210516813827743472491575 717897987691852588770249 132 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 22210516813827743472491575 717897987691852588770249 199894651612680067404135919 6461081889226673298932241 197 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 199894651612680067404135919 6461081889226673298932241 822611735179871870053909 26588814358957503287787 165 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 822611735179871870053909 26588814358957503287787 7403505634633245339967165 239299329230617529590083 137 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_552 : Basin 66631557777589527229715621 2153693963075557766310747 := by
  have cell0 := extend 7403505634633245339967165 239299329230617529590083 91401304159074631526573 2954312706550833698643 272 (by decide) (by decide) (by decide +kernel) block_540
  have cell1 := extend 91401304159074631526573 2954312706550833698643 48574400507566434870351890909 1570042899082081611640534563 137 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 48574400507566434870351890909 1570042899082081611640534563 125379018129285646325 4052555153018976267 167 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 125379018129285646325 4052555153018976267 376137058785903450079 12157665459056928801 132 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 376137058785903450079 12157665459056928801 2123304708702829 68630377364883 221 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2123304708702829 68630377364883 1799051986207940940364115303 58149737003040059690390169 118 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1799051986207940940364115303 58149737003040059690390169 3934526694131914741755672993517 127173474825648610542883299603 132 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3934526694131914741755672993517 127173474825648610542883299603 48574403922762310569183939037 1570042899082081611640534563 180 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 48574403922762310569183939037 1570042899082081611640534563 35410740525806855165110124549717 1144561273430837494885949696427 180 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 35410740525806855165110124549717 1144561273430837494885949696427 106232222786346385109959548355327 3433683820292512484657849089281 121 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 106232222786346385109959548355327 3433683820292512484657849089281 169368477623473698286437024414981154093 5474401089420219382077155933569751763 180 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 169368477623473698286437024414981154093 5474401089420219382077155933569751763 66631557777589527229715621 2153693963075557766310747 180 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_564 : Basin 970883532775 31381059609 := by
  have cell0 := extend 66631557777589527229715621 2153693963075557766310747 107875066991 3486784401 112 (by decide) (by decide) (by decide +kernel) block_552
  have cell1 := extend 107875066991 3486784401 1128411861590963210141 36472996377170786403 83 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1128411861590963210141 36472996377170786403 19109754921391573 617673396283947 80 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 19109754921391573 617673396283947 125379310534142527477 4052555153018976267 75 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 125379310534142527477 4052555153018976267 6272920966286092189331581649771385943 202755595904452569706561330872953769 177 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 6272920966286092189331581649771385943 202755595904452569706561330872953769 1311511953188123333145213602383 42391158275216203514294433201 145 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1311511953188123333145213602383 42391158275216203514294433201 707769973375183 22876792454961 159 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 707769973375183 22876792454961 6369946940245831 205891132094649 78 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 6369946940245831 205891132094649 323627298125 10460353203 59 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 323627298125 10460353203 1331800255 43046721 86 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1331800255 43046721 35958639653 1162261467 59 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 35958639653 1162261467 970883532775 31381059609 83 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_576 : Basin 3995433533 129140163 := by
  have cell0 := extend 970883532775 31381059609 26213857482077 847288609443 81 (by decide) (by decide) (by decide +kernel) block_564
  have cell1 := extend 26213857482077 847288609443 2912652695477 94143178827 72 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2912652695477 94143178827 515967695157448055 16677181699666569 113 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 515967695157448055 16677181699666569 8737966475039 282429536481 83 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8737966475039 282429536481 78641715052567 2541865828329 67 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 78641715052567 2541865828329 107876181103 3486784401 83 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 107876181103 3486784401 19109941905233365 617673396283947 83 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 19109941905233365 617673396283947 199896785837029806515092975 6461081889226673298932241 113 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 199896785837029806515092975 6461081889226673298932241 515968568880254327 16677181699666569 113 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 515968568880254327 16677181699666569 2912657938357 94143178827 83 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2912657938357 94143178827 323629591885 10460353203 59 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 323629591885 10460353203 3995433533 129140163 59 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_588 : Basin 193855707257473075905771846327406495723134965790997455347547210713615 6265787482177970379256224194341930332206694446810665274859598050801 := by
  have cell0 := extend 3995433533 129140163 235926406463557 7625597484987 67 (by decide) (by decide) (by decide +kernel) block_576
  have cell1 := extend 235926406463557 7625597484987 2123338731913837 68630377364883 132 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2123338731913837 68630377364883 78642180227095 2541865828329 83 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 78642180227095 2541865828329 57330150325076351 1853020188851841 112 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 57330150325076351 1853020188851841 91402777368481752197293 2954312706550833698643 121 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 91402777368481752197293 2954312706550833698643 125381039052999755765 4052555153018976267 189 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 125381039052999755765 4052555153018976267 5397242607918535113956050997 174449211009120179071170507 121 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 5397242607918535113956050997 174449211009120179071170507 145725550446082250205805092247 4710128697246244834921603689 121 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 145725550446082250205805092247 4710128697246244834921603689 16191727828367291360295540895 523347633027360537213511521 215 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 16191727828367291360295540895 523347633027360537213511521 232333596779057480419231115949463669 7509466514979724803946715958257547 222 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 232333596779057480419231115949463669 7509466514979724803946715958257547 7179841009535585775609071082094060331367324567315870571650731181341 232066203043628532565045340531182604896544238770765380550355483363 329 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7179841009535585775609071082094060331367324567315870571650731181341 232066203043628532565045340531182604896544238770765380550355483363 193855707257473075905771846327406495723134965790997455347547210713615 6265787482177970379256224194341930332206694446810665274859598050801 329 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_600 : Basin 21539523028617731895170365295584737757154731476833858424104048562007 696198609130885597695136021593547814689632716312296141651066450089 := by
  have cell0 := extend 193855707257473075905771846327406495723134965790997455347547210713615 6265787482177970379256224194341930332206694446810665274859598050801 141320810590699539690456138059757229263730929598028922136526852369392823 4567759074507740406477787437675267212178680251724974985372646979033929 362 (by decide) (by decide) (by decide +kernel) block_588
  have cell1 := extend 141320810590699539690456138059757229263730929598028922136526852369392823 4567759074507740406477787437675267212178680251724974985372646979033929 313848238282167305970504634470426871030642397424017837 10144175740568179028790664417176723510595582355545683 433 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 313848238282167305970504634470426871030642397424017837 10144175740568179028790664417176723510595582355545683 13510137549674082766906448673052859167823348801258479630358509 436673502879206784130402698570834024654748577491697818855443 338 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13510137549674082766906448673052859167823348801258479630358509 436673502879206784130402698570834024654748577491697818855443 797760112170799314616817365376390893411515733518317579687855503733 25785133671514281396116148947909178321838248752307264505595053707 343 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 797760112170799314616817365376390893411515733518317579687855503733 25785133671514281396116148947909178321838248752307264505595053707 8473902433619911057778533294647871500219385253042605375 273892744995340833777347939263771534786080723599733441 318 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 8473902433619911057778533294647871500219385253042605375 273892744995340833777347939263771534786080723599733441 927205838285758139430073371048907768573223925629984424002528488690692158999 29969067287845284806900763378587428179104321131567560879029936829441608169 329 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 927205838285758139430073371048907768573223925629984424002528488690692158999 29969067287845284806900763378587428179104321131567560879029936829441608169 40530412649029953988711520298025788047883385955368407834118087 1310020508637620352391208095712502073964245732475093456566329 381 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 40530412649029953988711520298025788047883385955368407834118087 1310020508637620352391208095712502073964245732475093456566329 1501126394408543879241858731462403329270360892476971696310725 48519278097689642681155855396759336072749841943521979872827 343 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1501126394408543879241858731462403329270360892476971696310725 48519278097689642681155855396759336072749841943521979872827 9848890273715016877583751538393959356476184510079449349624898021 318334983598941745631063567258138003973311712991447709945617947 302 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 9848890273715016877583751538393959356476184510079449349624898021 318334983598941745631063567258138003973311712991447709945617947 40530412649034338493623513006780399102381534804427375631747015 1310020508637620352391208095712502073964245732475093456566329 302 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 40530412649034338493623513006780399102381534804427375631747015 1310020508637620352391208095712502073964245732475093456566329 4503379183226362388544241645846311830227440818940743055203663 145557834293068928043467566190278008218249525830565939618481 299 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 4503379183226362388544241645846311830227440818940743055203663 145557834293068928043467566190278008218249525830565939618481 21539523028617731895170365295584737757154731476833858424104048562007 696198609130885597695136021593547814689632716312296141651066450089 451 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_612 : Basin 40530412649069640662475767777335942710550010251284788654196679 1310020508637620352391208095712502073964245732475093456566329 := by
  have cell0 := extend 21539523028617731895170365295584737757154731476833858424104048562007 696198609130885597695136021593547814689632716312296141651066450089 76265121902601500265205330274972379220247115638889428791 2465034704958067503996131453373943813074726512397600969 329 (by decide) (by decide) (by decide +kernel) block_600
  have cell1 := extend 76265121902601500265205330274972379220247115638889428791 2465034704958067503996131453373943813074726512397600969 265920037390469437341319876476240169155326242335926690439036965671 8595044557171427132038716315969726107279416250769088168531684569 281 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 265920037390469437341319876476240169155326242335926690439036965671 8595044557171427132038716315969726107279416250769088168531684569 25421707300882033918534130507085150218930804120633796541 821678234986022501332043817791314604358242170799200323 402 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 25421707300882033918534130507085150218930804120633796541 821678234986022501332043817791314604358242170799200323 6177474874114557249655779019453106860382911884929072363623 199667811101603467823686647723289448859052847504205678489 264 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6177474874114557249655779019453106860382911884929072363623 199667811101603467823686647723289448859052847504205678489 121591237947197229974328656108662198652988300489697118502246229 3930061525912861057173624287137506221892737197425280369698987 484 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 121591237947197229974328656108662198652988300489697118502246229 3930061525912861057173624287137506221892737197425280369698987 797760112171567152476434003873965795209074986171321192162457663861 25785133671514281396116148947909178321838248752307264505595053707 305 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 797760112171567152476434003873965795209074986171321192162457663861 25785133671514281396116148947909178321838248752307264505595053707 3282963424574371977359268303827261881545331034278451189402023415 106111661199647248543687855752712667991103904330482569981872649 324 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3282963424574371977359268303827261881545331034278451189402023415 106111661199647248543687855752712667991103904330482569981872649 88640012463509539966376871047924311374992639399330309788778639629 2865014852390475710679572105323242035759805416923029389510561523 302 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 88640012463509539966376871047924311374992639399330309788778639629 2865014852390475710679572105323242035759805416923029389510561523 4434796781144013751900742286732762019742989809330844347667144061073558062581964255 143341119796678074027577337316118932770382415738332565090012937927177499182473761 484 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4434796781144013751900742286732762019742989809330844347667144061073558062581964255 143341119796678074027577337316118932770382415738332565090012937927177499182473761 265920037390540592520543627900478858711127529988487950765727978279 8595044557171427132038716315969726107279416250769088168531684569 429 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 265920037390540592520543627900478858711127529988487950765727978279 8595044557171427132038716315969726107279416250769088168531684569 21539523028634099282320772243613141594841219835620446568408159784791 696198609130885597695136021593547814689632716312296141651066450089 305 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 21539523028634099282320772243613141594841219835620446568408159784791 696198609130885597695136021593547814689632716312296141651066450089 40530412649069640662475767777335942710550010251284788654196679 1310020508637620352391208095712502073964245732475093456566329 403 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_624 : Basin 9698900560362841625693145713124195831530148482344389063491125664828379869058817716245 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 := by
  have cell0 := extend 40530412649069640662475767777335942710550010251284788654196679 1310020508637620352391208095712502073964245732475093456566329 1094321141524891989899944377211416082663512007048846541123654141 35370553733215749514562618584237555997034634776827523327290883 302 (by decide) (by decide) (by decide +kernel) block_612
  have cell1 := extend 1094321141524891989899944377211416082663512007048846541123654141 35370553733215749514562618584237555997034634776827523327290883 2393280336514943365180313022672918459540736157679377026441886379103 77355401014542844188348446843727534965514746256921793516785161121 318 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2393280336514943365180313022672918459540736157679377026441886379103 77355401014542844188348446843727534965514746256921793516785161121 29546670821172177263403287362494999267744118032432114590021412271 955004950796825236893190701774414011919935138974343129836853841 305 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 29546670821172177263403287362494999267744118032432114590021412271 955004950796825236893190701774414011919935138974343129836853841 88640012463518028367886488932073238376501055571108471444988244237 2865014852390475710679572105323242035759805416923029389510561523 329 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 88640012463518028367886488932073238376501055571108471444988244237 2865014852390475710679572105323242035759805416923029389510561523 1271887295317861291116676296148497474920755622019526912495033757823978095 41109831670569663658300086939077404909608122265524774868353822811305361 329 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1271887295317861291116676296148497474920755622019526912495033757823978095 41109831670569663658300086939077404909608122265524774868353822811305361 64618569085904693563830255744197390955960405361447688024343846301189 2088595827392656793085408064780643444068898148936888424953199350267 329 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 64618569085904693563830255744197390955960405361447688024343846301189 2088595827392656793085408064780643444068898148936888424953199350267 797760112171665248466331654077835626535046903087600498354742212981 25785133671514281396116148947909178321838248752307264505595053707 329 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 797760112171665248466331654077835626535046903087600498354742212981 25785133671514281396116148947909178321838248752307264505595053707 423962431772622187458180510877840310857949076166733259696224165388283429 13703277223523221219433362313025801636536040755174924956117940937101787 338 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 423962431772622187458180510877840310857949076166733259696224165388283429 13703277223523221219433362313025801636536040755174924956117940937101787 309068612762241587995854780126642209766497400841839680536052736054131959645 9989689095948428268966921126195809393034773710522520293009978943147202723 329 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 309068612762241587995854780126642209766497400841839680536052736054131959645 9989689095948428268966921126195809393034773710522520293009978943147202723 2356832836168170480534702674336360649888046769824559280172798675701363532368671586051055 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 465 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2356832836168170480534702674336360649888046769824559280172798675701363532368671586051055 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 304361776626509832424581698759435956419798377994316297475774384621152445690107951155124175686157 9837555143550917382917826742065912104786424172347944295354628212558981144492673444236470334963 509 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 304361776626509832424581698759435956419798377994316297475774384621152445690107951155124175686157 9837555143550917382917826742065912104786424172347944295354628212558981144492673444236470334963 9698900560362841625693145713124195831530148482344389063491125664828379869058817716245 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 497 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_636 : Basin 21539523028635009599076606719128385614790864830527201541175607988055 696198609130885597695136021593547814689632716312296141651066450089 := by
  have cell0 := extend 9698900560362841625693145713124195831530148482344389063491125664828379869058817716245 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 21211495525513534807934568344366710969425331287812815193132816133239330652694739940410215 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 541 (by decide) (by decide) (by decide +kernel) block_624
  have cell1 := extend 21211495525513534807934568344366710969425331287812815193132816133239330652694739940410215 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 54750577544992812419004119146084211375800538243513578160709343952382353663500079 1769643454279976222562683176742209046547931058497932902345838739841697520771281 441 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 54750577544992812419004119146084211375800538243513578160709343952382353663500079 1769643454279976222562683176742209046547931058497932902345838739841697520771281 3815661885953600471761341521235658277195219586458901350060448046498864973 123329495011708990974900260817232214728824366796574324605061468433916083 497 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3815661885953600471761341521235658277195219586458901350060448046498864973 123329495011708990974900260817232214728824366796574324605061468433916083 164251732634978471290240208968170719576867724214405755304375394784916167217110413 5308930362839928667688049530226627139643793175493798707037516219525092562313843 484 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 164251732634978471290240208968170719576867724214405755304375394784916167217110413 5308930362839928667688049530226627139643793175493798707037516219525092562313843 75103672901224724425551237903029033344180824560013635536618797807912017288519 2427494450315468069358961833665581682507450011656972431201424883184770261689 484 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 75103672901224724425551237903029033344180824560013635536618797807912017288519 2427494450315468069358961833665581682507450011656972431201424883184770261689 2027799168333067610911900839669472717635669218037571440199203341862995196434045 65542350158517637872691969508970705427701150314738255642438471845988797065603 362 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2027799168333067610911900839669472717635669218037571440199203341862995196434045 65542350158517637872691969508970705427701150314738255642438471845988797065603 1478265593714806295348170080734171290315021885818129226081846665160837917432007157 47780373265559358009192445772039644256794138579444188363337645975725833060824587 484 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1478265593714806295348170080734171290315021885818129226081846665160837917432007157 47780373265559358009192445772039644256794138579444188363337645975725833060824587 103022870920747225291759691846724301155849775249723168656342986183538380063 3329896365316142756322307042065269797678257903507506764336659647715734241 429 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 103022870920747225291759691846724301155849775249723168656342986183538380063 3329896365316142756322307042065269797678257903507506764336659647715734241 47106936863624709290845526856846020080707616822923195877203533876595773 1522586358169246802159262479225089070726226750574991661790882326344643 484 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 47106936863624709290845526856846020080707616822923195877203533876595773 1522586358169246802159262479225089070726226750574991661790882326344643 675933056111022819062735577307257486305496988480659848212407594201604903683967 21847450052839212624230656502990235142567050104912751880812823948662932355201 433 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 675933056111022819062735577307257486305496988480659848212407594201604903683967 21847450052839212624230656502990235142567050104912751880812823948662932355201 11446985657860809457820623027891703496190857244199299681324257359040814567 369988485035126972924700782451696644186473100389722973815184405301748249 390 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 11446985657860809457820623027891703496190857244199299681324257359040814567 369988485035126972924700782451696644186473100389722973815184405301748249 21539523028635009599076606719128385614790864830527201541175607988055 696198609130885597695136021593547814689632716312296141651066450089 338 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_648 : Basin 417505866428700652376026779625574881133166321296650678984496491368135701580798207654771791957 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 := by
  have cell0 := extend 21539523028635009599076606719128385614790864830527201541175607988055 696198609130885597695136021593547814689632716312296141651066450089 3282963424574769505804622309421013283819829863259797603053712887 106111661199647248543687855752712667991103904330482569981872649 305 (by decide) (by decide) (by decide +kernel) block_636
  have cell1 := extend 3282963424574769505804622309421013283819829863259797603053712887 106111661199647248543687855752712667991103904330482569981872649 34340956973582635096163240331975891577753800992072663644619444494672681397 1109965455105380918774102347355089932559419301169168921445553215905244747 403 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 34340956973582635096163240331975891577753800992072663644619444494672681397 1109965455105380918774102347355089932559419301169168921445553215905244747 29546670821173299696660757495936179697695644137791210346214417839 955004950796825236893190701774414011919935138974343129836853841 329 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 29546670821173299696660757495936179697695644137791210346214417839 955004950796825236893190701774414011919935138974343129836853841 9848890273724682661833023639410099994776664958232424727892140517 318334983598941745631063567258138003973311712991447709945617947 302 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 9848890273724682661833023639410099994776664958232424727892140517 318334983598941745631063567258138003973311712991447709945617947 6083397504999457523482480142251593501951848392737044540746222204040915510526839 196627050475552913618075908526912116283103450944214766927315415537966391196809 392 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 6083397504999457523482480142251593501951848392737044540746222204040915510526839 196627050475552913618075908526912116283103450944214766927315415537966391196809 1077655617818138999747469869849069476456111805358020853513114651889360415198196079277 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 440 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1077655617818138999747469869849069476456111805358020853513114651889360415198196079277 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 119739513090904345287472948716847628347130239270727060895743593561294482179181897349 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 394 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 119739513090904345287472948716847628347130239270727060895743593561294482179181897349 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 21211495525514434162476440670849028525054988059634291244144789900514752497200199294387047 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 484 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 21211495525514434162476440670849028525054988059634291244144789900514752497200199294387047 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 2356832836168270560655552562226799257411526492343727684209637593147136839778144437855215 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 484 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2356832836168270560655552562226799257411526492343727684209637593147136839778144437855215 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 21211495525514435929323505449233358108352488802552807071628686776133710618806400587006823 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 381 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 21211495525514435929323505449233358108352488802552807071628686776133710618806400587006823 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 1252517599286101928180058029547675787506752711717975073635993307694266094877998620986032965887 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 429 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1252517599286101928180058029547675787506752711717975073635993307694266094877998620986032965887 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 417505866428700652376026779625574881133166321296650678984496491368135701580798207654771791957 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 409 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_660 : Basin 6083397504999462897083300144315074914273085181584787374993033413700156758328183 196627050475552913618075908526912116283103450944214766927315415537966391196809 := by
  have cell0 := extend 417505866428700652376026779625574881133166321296650678984496491368135701580798207654771791957 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 11272658393574917643100745359219570646488236927181545295898901433349804952545947608657120792823 364353894205589532700660249706144892769867561938812751679801044909591894240469386823572975369 489 (by decide) (by decide) (by decide +kernel) block_648
  have cell1 := extend 11272658393574917643100745359219570646488236927181545295898901433349804952545947608657120792823 364353894205589532700660249706144892769867561938812751679801044909591894240469386823572975369 2739255989638705011358235683652124315199406455112200340383589858757239923675842742549611317762677 88537996291958256446260440678593208943077817551131498658191653913030830300434060998128233014667 484 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2739255989638705011358235683652124315199406455112200340383589858757239923675842742549611317762677 88537996291958256446260440678593208943077817551131498658191653913030830300434060998128233014667 1252517599286101986076102648205773499292245216061929000270985640514548114606790624942597785855 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 489 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1252517599286101986076102648205773499292245216061929000270985640514548114606790624942597785855 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 572710379188889798361287683583449942258277209555622044173716892965513516653472036531100637 18511095575145533338447403836109581505353226740782032803932380476024584374357028238763043 409 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 572710379188889798361287683583449942258277209555622044173716892965513516653472036531100637 18511095575145533338447403836109581505353226740782032803932380476024584374357028238763043 87290105043269288204127246649068165011989410563279339357226840837018763147367392571581 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 422 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 87290105043269288204127246649068165011989410563279339357226840837018763147367392571581 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 3757552797858306005289052510580427659472057273129996696728665039030638376683531248969786612477 121451298068529844233553416568714964256622520646270917226600348303197298080156462274524325123 394 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3757552797858306005289052510580427659472057273129996696728665039030638376683531248969786612477 121451298068529844233553416568714964256622520646270917226600348303197298080156462274524325123 5154393412700008582681750785838874615967476459360832051508111090149161042360043232038566597 166599860176309800046026634524986233548179040667038295235391424284221259369213254148867387 394 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 5154393412700008582681750785838874615967476459360832051508111090149161042360043232038566597 166599860176309800046026634524986233548179040667038295235391424284221259369213254148867387 139168622142900240778664242882977382097605068206485266427436551437196413726344917883254551239 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 394 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 139168622142900240778664242882977382097605068206485266427436551437196413726344917883254551239 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 785610945389423704265086768490634084063998491501921293432785122259353750926694113932965 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 429 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 785610945389423704265086768490634084063998491501921293432785122259353750926694113932965 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 927205838286764385898369705298236994403693335721776407660196955915136300567 29969067287845284806900763378587428179104321131567560879029936829441608169 430 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 927205838286764385898369705298236994403693335721776407660196955915136300567 29969067287845284806900763378587428179104321131567560879029936829441608169 164251732634985471893176186757210348205866378985181179401038052032626418897116557 5308930362839928667688049530226627139643793175493798707037516219525092562313843 430 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 164251732634985471893176186757210348205866378985181179401038052032626418897116557 5308930362839928667688049530226627139643793175493798707037516219525092562313843 6083397504999462897083300144315074914273085181584787374993033413700156758328183 196627050475552913618075908526912116283103450944214766927315415537966391196809 422 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_672 : Basin 17698557264610433579961446391457560988954444962479190389560638963718220921116013339188132327875543057740931571538180877253 572051244350389846769299534113832523103781279047445012311130964732658735101919489469143082938722672929266113335592178747 := by
  have cell0 := extend 6083397504999462897083300144315074914273085181584787374993033413700156758328183 196627050475552913618075908526912116283103450944214766927315415537966391196809 119739513090904473908825180894372646434061150342100996302459280520174469845137876613 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 394 (by decide) (by decide) (by decide +kernel) block_660
  have cell1 := extend 119739513090904473908825180894372646434061150342100996302459280520174469845137876613 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 8344852544580892328589681419606337285329978750796807846565722865578909116111 269721605590607563262106870407286853611938890184108047911269431464974473521 484 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 8344852544580892328589681419606337285329978750796807846565722865578909116111 269721605590607563262106870407286853611938890184108047911269431464974473521 9698900560363271517006436494001961144685866174638059160959029374774321059005794742293 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 546 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 9698900560363271517006436494001961144685866174638059160959029374774321059005794742293 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 261870315129808386173144559662563250384565284931431216954765570481999109893350248436279 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 497 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 261870315129808386173144559662563250384565284931431216954765570481999109893350248436279 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 1478265593714872163078349323657150587727560050311394257140138354201353106727815669 47780373265559358009192445772039644256794138579444188363337645975725833060824587 422 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1478265593714872163078349323657150587727560050311394257140138354201353106727815669 47780373265559358009192445772039644256794138579444188363337645975725833060824587 225311018703684504248060728630881645446205065609140057541240925765596383287253 7282483350946404208076885500996745047522350034970917293604274649554310785067 430 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 225311018703684504248060728630881645446205065609140057541240925765596383287253 7282483350946404208076885500996745047522350034970917293604274649554310785067 103022870920751955530495358142087564258653113116331272451798280166756322591 3329896365316142756322307042065269797678257903507506764336659647715734241 397 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 103022870920751955530495358142087564258653113116331272451798280166756322591 3329896365316142756322307042065269797678257903507506764336659647715734241 1252517599286106872730653494354284064974745824516120880965329734351067016268367661931800217855 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 430 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1252517599286106872730653494354284064974745824516120880965329734351067016268367661931800217855 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 75103672901228220575996355337309549519496705014358368239044772159764747607367 2427494450315468069358961833665581682507450011656972431201424883184770261689 389 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 75103672901228220575996355337309549519496705014358368239044772159764747607367 2427494450315468069358961833665581682507450011656972431201424883184770261689 2027799168333165246561016236519442146964776150088685907925940115473374882616957 65542350158517637872691969508970705427701150314738255642438471845988797065603 392 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2027799168333165246561016236519442146964776150088685907925940115473374882616957 65542350158517637872691969508970705427701150314738255642438471845988797065603 87290105043269801264760476745200939108101884350969991014518889177881858737052774658237 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 430 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 87290105043269801264760476745200939108101884350969991014518889177881858737052774658237 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 17698557264610433579961446391457560988954444962479190389560638963718220921116013339188132327875543057740931571538180877253 572051244350389846769299534113832523103781279047445012311130964732658735101919489469143082938722672929266113335592178747 489 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_684 : Basin 6273007113044223377876157164033168471 202755595904452569706561330872953769 := by
  have cell0 := extend 17698557264610433579961446391457560988954444962479190389560638963718220921116013339188132327875543057740931571538180877253 572051244350389846769299534113832523103781279047445012311130964732658735101919489469143082938722672929266113335592178747 404886221294735186244038709194398830834234197553405059504603012396562549143648256275636240526682931055699257046592537984134427354569653 13086697590606049824350852503626336293843757278081792174783812611032824335644861742036169574998713491171057585998608659296292858913867 565 (by decide) (by decide) (by decide +kernel) block_672
  have cell1 := extend 404886221294735186244038709194398830834234197553405059504603012396562549143648256275636240526682931055699257046592537984134427354569653 13086697590606049824350852503626336293843757278081792174783812611032824335644861742036169574998713491171057585998608659296292858913867 193855707257724225617416201455344708653926426199947024549422654229007 6265787482177970379256224194341930332206694446810665274859598050801 684 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 193855707257724225617416201455344708653926426199947024549422654229007 6265787482177970379256224194341930332206694446810665274859598050801 2393280336515137546133855355758242673922350173906500592263276342367 77355401014542844188348446843727534965514746256921793516785161121 329 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2393280336515137546133855355758242673922350173906500592263276342367 77355401014542844188348446843727534965514746256921793516785161121 121591237947220614000525950555353457610311761018011613422933845 3930061525912861057173624287137506221892737197425280369698987 329 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 121591237947220614000525950555353457610311761018011613422933845 3930061525912861057173624287137506221892737197425280369698987 797760112171720575072314452738707145228074210697592593337089112437 25785133671514281396116148947909178321838248752307264505595053707 305 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 797760112171720575072314452738707145228074210697592593337089112437 25785133671514281396116148947909178321838248752307264505595053707 55597273867042433228443658854126428031201802925452713245599 1797010299914431210413179829509605039731475627537851106401 324 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 55597273867042433228443658854126428031201802925452713245599 1797010299914431210413179829509605039731475627537851106401 927205838286803960416228751036137557704052676880708811977605070733374682647 29969067287845284806900763378587428179104321131567560879029936829441608169 329 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 927205838286803960416228751036137557704052676880708811977605070733374682647 29969067287845284806900763378587428179104321131567560879029936829441608169 40530412649075669356729757751873532910484964918740869375936455 1310020508637620352391208095712502073964245732475093456566329 381 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 40530412649075669356729757751873532910484964918740869375936455 1310020508637620352391208095712502073964245732475093456566329 1501126394410237041020311970493801287144493446675951753415109 48519278097689642681155855396759336072749841943521979872827 343 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1501126394410237041020311970493801287144493446675951753415109 48519278097689642681155855396759336072749841943521979872827 9848890273726125712012183239678961358088368198178957504286761445 318334983598941745631063567258138003973311712991447709945617947 302 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 9848890273726125712012183239678961358088368198178957504286761445 318334983598941745631063567258138003973311712991447709945617947 40530412649080053861641750460628143964983113767799837173565383 1310020508637620352391208095712502073964245732475093456566329 302 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 40530412649080053861641750460628143964983113767799837173565383 1310020508637620352391208095712502073964245732475093456566329 6273007113044223377876157164033168471 202755595904452569706561330872953769 299 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_696 : Basin 77444532863295580197920943950120999 2503155504993241601315571986085849 := by
  have cell0 := extend 6273007113044223377876157164033168471 202755595904452569706561330872953769 697000790346843847814610381246040415 22528399544939174411840147874772641 273 (by decide) (by decide) (by decide +kernel) block_684
  have cell1 := extend 697000790346843847814610381246040415 22528399544939174411840147874772641 35411308761257232131435617916501 1144561273430837494885949696427 219 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 35411308761257232131435617916501 1144561273430837494885949696427 2091002371060441040535609567959063581 67585198634817523235520443624317923 184 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2091002371060441040535609567959063581 67585198634817523235520443624317923 145725550464528994279514643863 4710128697246244834921603689 205 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 145725550464528994279514643863 4710128697246244834921603689 48575183494325246117741398493 1570042899082081611640534563 132 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 48575183494325246117741398493 1570042899082081611640534563 822624997802875490528789 26588814358957503287787 235 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 822624997802875490528789 26588814358957503287787 199897874583192334510128623 6461081889226673298932241 215 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 199897874583192334510128623 6461081889226673298932241 3385288058829039916759 109418989131512359209 134 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3385288058829039916759 109418989131512359209 91402777729121566107821 2954312706550833698643 105 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 91402777729121566107821 2954312706550833698643 274208334313264605166087 8862938119652501095929 124 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 274208334313264605166087 8862938119652501095929 2467875011071181260180031 79766443076872509863361 167 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2467875011071181260180031 79766443076872509863361 77444532863295580197920943950120999 2503155504993241601315571986085849 221 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_708 : Basin 10155866889463341810821 328256967394537077627 := by
  have cell0 := extend 77444532863295580197920943950120999 2503155504993241601315571986085849 11803769680764849137274212342983 381520424476945831628649898809 167 (by decide) (by decide) (by decide +kernel) block_696
  have cell1 := extend 11803769680764849137274212342983 381520424476945831628649898809 1547914075956930661 50031545098999707 132 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1547914075956930661 50031545098999707 41793680325715034791 1350851717672992089 132 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 41793680325715034791 1350851717672992089 599693639273801303547378125 19383245667680019896796723 105 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 599693639273801303547378125 19383245667680019896796723 4643742502748698927 150094635296999121 97 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4643742502748698927 150094635296999121 171990468155098237 5559060566555523 105 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 171990468155098237 5559060566555523 1547914282115360869 50031545098999707 100 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1547914282115360869 50031545098999707 515971473184771447 16677181699666569 112 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 515971473184771447 16677181699666569 13931229913427782541 450283905890997363 105 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 13931229913427782541 450283905890997363 1128429637281301546909 36472996377170786403 132 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1128429637281301546909 36472996377170786403 41793690839794975399 1350851717672992089 137 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 41793690839794975399 1350851717672992089 10155866889463341810821 328256967394537077627 221 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_720 : Basin 77444553172487237774251442142562343 2503155504993241601315571986085849 := by
  have cell0 := extend 10155866889463341810821 328256967394537077627 77444553011553889107370016966297639 2503155504993241601315571986085849 162 (by decide) (by decide) (by decide +kernel) block_708
  have cell1 := extend 77444553011553889107370016966297639 2503155504993241601315571986085849 437176768516591516880158415045 14130386091738734504764811067 207 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 437176768516591516880158415045 14130386091738734504764811067 599693784226418323206109645 19383245667680019896796723 186 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 599693784226418323206109645 19383245667680019896796723 8604950345826515444009287002632879 278128389443693511257285776231761 226 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8604950345826515444009287002632879 278128389443693511257285776231761 199897928267626358503177711 6461081889226673298932241 167 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 199897928267626358503177711 6461081889226673298932241 5397244066108215441102915637 174449211009120179071170507 167 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5397244066108215441102915637 174449211009120179071170507 1111244690982524605889215276479168699270733 35917545547686059365808220080151141317043 272 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1111244690982524605889215276479168699270733 35917545547686059365808220080151141317043 106233954962459046680194028618495 3433683820292512484657849089281 197 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 106233954962459046680194028618495 3433683820292512484657849089281 169371237780593937977738180184016217389 5474401089420219382077155933569751763 189 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 169371237780593937977738180184016217389 5474401089420219382077155933569751763 8604950352204745838204937869210287 278128389443693511257285776231761 246 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 8604950352204745838204937869210287 278128389443693511257285776231761 318701864906266605972060666710269 10301051460877537453973547267843 276 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 318701864906266605972060666710269 10301051460877537453973547267843 77444553172487237774251442142562343 2503155504993241601315571986085849 265 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_732 : Basin 56457079276691756028405379187609892623 1824800363140073127359051977856583921 := by
  have cell0 := extend 77444553172487237774251442142562343 2503155504993241601315571986085849 2091002935661991123183247454548007965 67585198634817523235520443624317923 219 (by decide) (by decide) (by decide +kernel) block_720
  have cell1 := extend 2091002935661991123183247454548007965 67585198634817523235520443624317923 30003606660869675152080657795710795755104799 969773729787523602876821942164080815560161 262 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 30003606660869675152080657795710795755104799 969773729787523602876821942164080815560161 232333659522297416601212843126511733 7509466514979724803946715958257547 215 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 232333659522297416601212843126511733 7509466514979724803946715958257547 956105594756578749779139161840375 30903154382632612361920641803529 265 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 956105594756578749779139161840375 30903154382632612361920641803529 48575196604197311006781016541 1570042899082081611640534563 216 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 48575196604197311006781016541 1570042899082081611640534563 8604950353571428213137931129336495 278128389443693511257285776231761 162 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 8604950353571428213137931129336495 278128389443693511257285776231761 2091002935949289127102497622971128861 67585198634817523235520443624317923 219 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2091002935949289127102497622971128861 67585198634817523235520443624317923 232333659558517819950870432239147125 7509466514979724803946715958257547 207 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 232333659558517819950870432239147125 7509466514979724803946715958257547 956105594908432346993916190743287 30903154382632612361920641803529 297 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 956105594908432346993916190743287 30903154382632612361920641803529 508113713463861549981492579646496747399 16423203268260658146231467800709255289 205 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 508113713463861549981492579646496747399 16423203268260658146231467800709255289 25814851063736599188450366324774925 834385168331080533771857328695283 189 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 25814851063736599188450366324774925 834385168331080533771857328695283 56457079276691756028405379187609892623 1824800363140073127359051977856583921 205 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_744 : Basin 822625228461104824970773 26588814358957503287787 := by
  have cell0 := extend 56457079276691756028405379187609892623 1824800363140073127359051977856583921 599693785379339827812956621 19383245667680019896796723 162 (by decide) (by decide) (by decide +kernel) block_732
  have cell1 := extend 599693785379339827812956621 19383245667680019896796723 91402802286645053008045 2954312706550833698643 226 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 91402802286645053008045 2954312706550833698643 48575196673980587232886852061 1570042899082081611640534563 137 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 48575196673980587232886852061 1570042899082081611640534563 956105600523399544332247135247095 30903154382632612361920641803529 167 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 956105600523399544332247135247095 30903154382632612361920641803529 822625225083405104442901 26588814358957503287787 167 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 822625225083405104442901 26588814358957503287787 30467600949865002143119 984770902183611232881 121 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 30467600949865002143119 984770902183611232881 48575196957629676663655959005 1570042899082081611640534563 167 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 48575196957629676663655959005 1570042899082081611640534563 1311530318151149175098063718991 42391158275216203514294433201 132 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1311530318151149175098063718991 42391158275216203514294433201 599693789998907145588242893 19383245667680019896796723 215 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 599693789998907145588242893 19383245667680019896796723 22210881132421033255246903 717897987691852588770249 132 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 22210881132421033255246903 717897987691852588770249 199897930480019675448933871 6461081889226673298932241 197 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 199897930480019675448933871 6461081889226673298932241 822625228461104824970773 26588814358957503287787 165 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_756 : Basin 169371255770422422855550537214955414829 5474401089420219382077155933569751763 := by
  have cell0 := extend 822625228461104824970773 26588814358957503287787 7403627074164341934218941 239299329230617529590083 137 (by decide) (by decide) (by decide +kernel) block_744
  have cell1 := extend 7403627074164341934218941 239299329230617529590083 91402803412544959850669 2954312706550833698643 272 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 91402803412544959850669 2954312706550833698643 48575197272329959625237793245 1570042899082081611640534563 137 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 48575197272329959625237793245 1570042899082081611640534563 125381074718408181749 4052555153018976267 167 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 125381074718408181749 4052555153018976267 376143228553271056351 12157665459056928801 132 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 376143228553271056351 12157665459056928801 2123339537220205 68630377364883 221 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2123339537220205 68630377364883 1799081496013997412767296871 58149737003040059690390169 118 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1799081496013997412767296871 58149737003040059690390169 3934591232077760246901431082733 127173474825648610542883299603 132 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3934591232077760246901431082733 127173474825648610542883299603 48575200687525835324069841373 1570042899082081611640534563 180 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 48575200687525835324069841373 1570042899082081611640534563 35411321367319464711421947352661 1144561273430837494885949696427 180 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 35411321367319464711421947352661 1144561273430837494885949696427 106233965310884213748895016764159 3433683820292512484657849089281 121 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 106233965310884213748895016764159 3433683820292512484657849089281 169371255770422422855550537214955414829 5474401089420219382077155933569751763 180 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_768 : Basin 107878409327 3486784401 := by
  have cell0 := extend 169371255770422422855550537214955414829 5474401089420219382077155933569751763 66632650733369396577981605 2153693963075557766310747 180 (by decide) (by decide) (by decide +kernel) block_756
  have cell1 := extend 66632650733369396577981605 2153693963075557766310747 107876836463 3486784401 112 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 107876836463 3486784401 1128430370893066028957 36472996377170786403 83 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1128430370893066028957 36472996377170786403 19110068378047957 617673396283947 80 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 19110068378047957 617673396283947 125381367123265062901 4052555153018976267 75 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 125381367123265062901 4052555153018976267 6273023860617526432632082123844506711 202755595904452569706561330872953769 177 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 6273023860617526432632082123844506711 202755595904452569706561330872953769 1311533465836738501527132965455 42391158275216203514294433201 145 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1311533465836738501527132965455 42391158275216203514294433201 707781582880975 22876792454961 159 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 707781582880975 22876792454961 6370051425797959 205891132094649 78 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6370051425797959 205891132094649 323632606541 10460353203 59 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 323632606541 10460353203 11986431671 387420489 86 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 11986431671 387420489 107878409327 3486784401 86 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_780 : Basin 148012679 4782969 := by
  have cell0 := extend 107878409327 3486784401 16442383 531441 96 (by decide) (by decide) (by decide +kernel) block_768
  have cell1 := extend 16442383 531441 49331245 1594323 40 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 49331245 1594323 609053 19683 40 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 609053 19683 2913102505397 94143178827 45 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2913102505397 94143178827 599784322100465907693688781 19383245667680019896796723 129 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 599784322100465907693688781 19383245667680019896796723 19113033310069717 617673396283947 102 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 19113033310069717 617673396283947 26218190984029 847288609443 78 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 26218190984029 847288609443 11988248759 387420489 61 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 11988248759 387420489 323684813645 10460353203 45 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 323684813645 10460353203 16444943 531441 42 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 16444943 531441 323701631821 10460353203 37 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 323701631821 10460353203 148012679 4782969 34 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_792 : Basin 145781086274110564842470733719 4710128697246244834921603689 := by
  have cell0 := extend 148012679 4782969 11989944503 387420489 37 (by decide) (by decide) (by decide +kernel) block_780
  have cell1 := extend 11989944503 387420489 49343021 1594323 40 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 49343021 1594323 13935933727646280077 450283905890997363 69 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13935933727646280077 450283905890997363 1548444899598939749 50031545098999707 77 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1548444899598939749 50031545098999707 13936074465134635405 450283905890997363 129 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 13936074465134635405 450283905890997363 78670177032727 2541865828329 96 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 78670177032727 2541865828329 3935998583521206712106224950509 127173474825648610542883299603 119 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3935998583521206712106224950509 127173474825648610542883299603 1799730842615535615741601639 58149737003040059690390169 115 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1799730842615535615741601639 58149737003040059690390169 7406316768256000521321661 239299329230617529590083 124 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 7406316768256000521321661 239299329230617529590083 1799741763088027251796158311 58149737003040059690390169 115 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1799741763088027251796158311 58149737003040059690390169 22219245452673180916790839 717897987691852588770249 100 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 22219245452673180916790839 717897987691852588770249 145781086274110564842470733719 4710128697246244834921603689 96 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_804 : Basin 11809199419515289767273180303047 381520424476945831628649898809 := by
  have cell0 := extend 145781086274110564842470733719 4710128697246244834921603689 2869409488646767410641620562468581 92709463147897837085761925410587 129 (by decide) (by decide) (by decide +kernel) block_792
  have cell1 := extend 2869409488646767410641620562468581 92709463147897837085761925410587 91437831385291237009069 2954312706550833698643 129 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 91437831385291237009069 2954312706550833698643 19117462904308693 617673396283947 85 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 19117462904308693 617673396283947 236019121032773 7625597484987 51 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 236019121032773 7625597484987 822952398423822003592213 26588814358957503287787 85 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 822952398423822003592213 26588814358957503287787 1332343487 43046721 126 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1332343487 43046721 1827671 59049 50 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1827671 59049 35974070821 1162261467 37 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 35974070821 1162261467 971308300775 31381059609 104 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 971308300775 31381059609 26225860991837 847288609443 67 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 26225860991837 847288609443 41812626445060273319 1350851717672992089 105 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 41812626445060273319 1350851717672992089 11809199419515289767273180303047 381520424476945831628649898809 102 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_816 : Basin 16458191 531441 := by
  have cell0 := extend 11809199419515289767273180303047 381520424476945831628649898809 1128949921215882120605 36472996377170786403 99 (by decide) (by decide) (by decide +kernel) block_804
  have cell1 := extend 1128949921215882120605 36472996377170786403 2124350574913645 68630377364883 70 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2124350574913645 68630377364883 66664525157480380425882277 2153693963075557766310747 110 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 66664525157480380425882277 2153693963075557766310747 3997351997 129140163 135 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3997351997 129140163 376334022849554258399 12157665459056928801 91 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 376334022849554258399 12157665459056928801 6373272867322183 205891132094649 69 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 6373272867322183 205891132094649 107932698223 3486784401 51 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 107932698223 3486784401 16451087 531441 40 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 16451087 531441 22567 729 28 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 22567 729 148069447 4782969 40 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 148069447 4782969 609373 19683 31 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 609373 19683 16458191 531441 21 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_828 : Basin 71477 2187 := by
  have cell0 := extend 16458191 531441 148140103 4782969 24 (by decide) (by decide) (by decide +kernel) block_816
  have cell1 := extend 148140103 4782969 1829143 59049 24 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1829143 59049 67765 2187 21 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 67765 2187 610141 19683 16 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 610141 19683 31 1 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 31 1 63 2 1 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 63 2 95 3 4 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 95 3 32 1 2 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 32 1 65 2 1 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 65 2 98 3 2 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 98 3 2647 81 12 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2647 81 71477 2187 16 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_840 : Basin 156416135 4782969 := by
  have cell0 := extend 71477 2187 156322183 4782969 31 (by decide) (by decide) (by decide +kernel) block_828
  have cell1 := extend 156322183 4782969 113959788911 3486784401 94 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 113959788911 3486784401 341896143949 10460353203 39 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 341896143949 10460353203 397380325405893977311 12157665459056928801 91 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 397380325405893977311 12157665459056928801 20189788803310805 617673396283947 94 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 20189788803310805 617673396283947 545141889875436151 16677181699666569 58 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 545141889875436151 16677181699666569 4221354301 129140163 72 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 4221354301 129140163 469097621 14348907 45 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 469097621 14348907 214495 6561 34 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 214495 6561 17375759 531441 39 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 17375759 531441 643613 19683 37 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 643613 19683 156416135 4782969 29 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_852 : Basin 7969 243 := by
  have cell0 := extend 156416135 4782969 1931095 59049 27 (by decide) (by decide) (by decide +kernel) block_840
  have cell1 := extend 1931095 59049 469284245 14348907 27 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 469284245 14348907 5793797 177147 29 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5793797 177147 17382415 531441 24 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 17382415 531441 156443783 4782969 27 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 156443783 4782969 52149293 1594323 27 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 52149293 1594323 156451975 4782969 27 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 156451975 4782969 7949 243 27 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 7949 243 23879 729 12 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 23879 729 295 9 10 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 295 9 5806969 177147 29 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 5806969 177147 7969 243 20 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_864 : Basin 114620468107 3486784401 := by
  have cell0 := extend 7969 243 71785 2187 16 (by decide) (by decide) (by decide +kernel) block_852
  have cell1 := extend 71785 2187 1938707 59049 18 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1938707 59049 5820217 177147 18 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5820217 177147 52390145 1594323 21 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 52390145 1594323 471576841 14348907 37 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 471576841 14348907 17468843 531441 31 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 17468843 531441 1031538862051 31381059609 40 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1031538862051 31381059609 1644612976521034009 50031545098999707 121 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1644612976521034009 50031545098999707 471675145 14348907 75 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 471675145 14348907 44405098804966032803 1350851717672992089 66 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 44405098804966032803 1350851717672992089 51611356888056974286507363185 1570042899082081611640534563 118 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 51611356888056974286507363185 1570042899082081611640534563 114620468107 3486784401 121 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_876 : Basin 9289802846203 282429536481 := by
  have cell0 := extend 114620468107 3486784401 1031617767395 31381059609 39 (by decide) (by decide) (by decide +kernel) block_864
  have cell1 := extend 1031617767395 31381059609 9284828342011 282429536481 56 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 9284828342011 282429536481 12736539635 387420489 64 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 12736539635 387420489 1415287579 43046721 35 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1415287579 43046721 52422913 1594323 31 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 52422913 1594323 23971 729 37 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 23971 729 17477291 531441 26 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 17477291 531441 647345 19683 21 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 647345 19683 752398667288171 22876792454961 72 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 752398667288171 22876792454961 38227293913 1162261467 75 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 38227293913 1162261467 1032170490083 31381059609 39 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1032170490083 31381059609 9289802846203 282429536481 53 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_888 : Basin 2719 81 := by
  have cell0 := extend 9289802846203 282429536481 471987209 14348907 48 (by decide) (by decide) (by decide +kernel) block_876
  have cell1 := extend 471987209 14348907 17483435 531441 29 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 17483435 531441 157383683 4782969 26 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 157383683 4782969 1943059 59049 45 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1943059 59049 17495723 531441 26 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 17495723 531441 889 27 21 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 889 27 33 1 5 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 33 1 67 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 67 2 905 27 20 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 905 27 24455 729 10 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 24455 729 220159 6561 18 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 220159 6561 2719 81 16 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_900 : Basin 104 3 := by
  have cell0 := extend 2719 81 39014892821 1162261467 35 (by decide) (by decide) (by decide +kernel) block_888
  have cell1 := extend 39014892821 1162261467 13005313799 387420489 35 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13005313799 387420489 39016989973 1162261467 35 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 39016989973 1162261467 1982375 59049 35 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1982375 59049 5955317 177147 20 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5955317 177147 73573 2187 18 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 73573 2187 1448261263 43046721 37 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1448261263 43046721 1987495 59049 28 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1987495 59049 101 3 24 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 101 3 34 1 2 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 34 1 69 2 1 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 69 2 104 3 2 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_912 : Basin 110 3 := by
  have cell0 := extend 104 3 937 27 7 (by decide) (by decide) (by decide +kernel) block_900
  have cell1 := extend 937 27 313 9 5 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 313 9 941 27 7 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 941 27 35 1 5 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 35 1 71 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 71 2 961 27 5 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 961 27 25955 729 16 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 25955 729 233851 6561 15 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 233851 6561 107 3 13 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 107 3 36 1 2 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 36 1 73 2 1 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 73 2 110 3 2 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_924 : Basin 131121598007 3486784401 := by
  have cell0 := extend 110 3 331 9 5 (by decide) (by decide) (by decide +kernel) block_912
  have cell1 := extend 331 9 37 1 4 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 37 1 75 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 75 2 738173 19683 24 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 738173 19683 1013 27 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1013 27 9125 243 8 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 9125 243 246439 6561 15 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 246439 6561 739829 19683 15 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 739829 19683 6659485 177147 18 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6659485 177147 59943557 1594323 34 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 59943557 1594323 2220511 59049 28 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2220511 59049 131121598007 3486784401 37 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_936 : Basin 2221567 59049 := by
  have cell0 := extend 131121598007 3486784401 209051034919226453 5559060566555523 116 (by decide) (by decide) (by decide +kernel) block_924
  have cell1 := extend 209051034919226453 5559060566555523 59955845 1594323 70 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 59955845 1594323 5644446497681378551 150094635296999121 62 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5644446497681378551 150094635296999121 6560450367887821897732901965 174449211009120179071170507 115 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6560450367887821897732901965 174449211009120179071170507 14569696319 387420489 116 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 14569696319 387420489 131131461175 3486784401 35 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 131131461175 3486784401 1180216705007 31381059609 53 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1180216705007 31381059609 1618971655 43046721 61 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1618971655 43046721 179900303 4782969 32 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 179900303 4782969 6663581 177147 28 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 6663581 177147 3047 81 34 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3047 81 2221567 59049 23 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_948 : Basin 38 1 := by
  have cell0 := extend 2221567 59049 82285 2187 18 (by decide) (by decide) (by decide +kernel) block_936
  have cell1 := extend 82285 2187 95638499553727 2541865828329 69 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 95638499553727 2541865828329 4859124341 129140163 70 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 4859124341 129140163 131200551511 3486784401 35 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 131200551511 3486784401 1180838518031 31381059609 50 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1180838518031 31381059609 59994853 1594323 45 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 59994853 1594323 2222335 59049 24 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2222335 59049 20005111 531441 23 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 20005111 531441 246983 6561 42 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 246983 6561 2223871 59049 23 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2223871 59049 113 3 18 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 113 3 38 1 2 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_960 : Basin 2298119 59049 := by
  have cell0 := extend 38 1 77 2 1 (by decide) (by decide) (by decide +kernel) block_948
  have cell1 := extend 77 2 116 3 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 116 3 349 9 4 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 349 9 3143 81 7 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3143 81 2292287 59049 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2292287 59049 28303 729 23 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 28303 729 1049 27 10 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1049 27 28327 729 16 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 28327 729 85045 2187 13 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 85045 2187 765533 19683 16 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 765533 19683 3151 81 15 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3151 81 2298119 59049 16 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_972 : Basin 39 1 := by
  have cell0 := extend 2298119 59049 28375 729 23 (by decide) (by decide) (by decide +kernel) block_960
  have cell1 := extend 28375 729 9469 243 10 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 9469 243 5848791482335787039 150094635296999121 85 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5848791482335787039 150094635296999121 99050158968199 2541865828329 62 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 99050158968199 2541865828329 1677435055 43046721 45 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1677435055 43046721 407696410141 10460353203 34 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 407696410141 10460353203 15101109799 387420489 43 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 15101109799 387420489 11008943924495 282429536481 48 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 11008943924495 282429536481 8025524415924151 205891132094649 81 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 8025524415924151 205891132094649 186439927 4782969 62 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 186439927 4782969 559581925 14348907 32 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 559581925 14348907 39 1 50 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_984 : Basin 2452135 59049 := by
  have cell0 := extend 39 1 79 2 1 (by decide) (by decide) (by decide +kernel) block_972
  have cell1 := extend 79 2 119 3 4 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 119 3 40 1 2 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 40 1 81 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 81 2 122 3 2 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 122 3 3295 81 13 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3295 81 367 9 8 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 367 9 1105 27 5 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1105 27 41 1 7 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 41 1 83 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 83 2 1121 27 5 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1121 27 2452135 59049 20 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_996 : Basin 66389549 1594323 := by
  have cell0 := extend 2452135 59049 272687 6561 16 (by decide) (by decide) (by decide +kernel) block_984
  have cell1 := extend 272687 6561 3367 81 13 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3367 81 10109 243 20 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 10109 243 273055 6561 16 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 273055 6561 30343 729 13 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 30343 729 273119 6561 21 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 273119 6561 91061 2187 16 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 91061 2187 4555927714151218824407 109418989131512359209 132 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4555927714151218824407 109418989131512359209 1107091101071491025164309 26588814358957503287787 115 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1107091101071491025164309 26588814358957503287787 231465336470601341 5559060566555523 115 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 231465336470601341 5559060566555523 199152263 4782969 86 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 199152263 4782969 66389549 1594323 40 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1008 : Basin 1792534207 43046721 := by
  have cell0 := extend 66389549 1594323 8573560250258759 205891132094649 70 (by decide) (by decide) (by decide +kernel) block_996
  have cell1 := extend 8573560250258759 205891132094649 41007082351320373521295 984770902183611232881 105 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 41007082351320373521295 984770902183611232881 269047494400668328934120431 6461081889226673298932241 135 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 269047494400668328934120431 6461081889226673298932241 29894231632942076404419127 717897987691852588770249 92 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 29894231632942076404419127 717897987691852588770249 1107194105789411602192405 26588814358957503287787 119 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1107194105789411602192405 26588814358957503287787 807144567684085315981693901 19383245667680019896796723 121 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 807144567684085315981693901 19383245667680019896796723 7264302289748388561246548533 174449211009120179071170507 105 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 7264302289748388561246548533 174449211009120179071170507 2421434883643876665356385127 58149737003040059690390169 142 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2421434883643876665356385127 58149737003040059690390169 7264307012114871430891762229 174449211009120179071170507 132 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 7264307012114871430891762229 174449211009120179071170507 1518786165426238865821 36472996377170786403 142 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1518786165426238865821 36472996377170786403 435583977293 10460353203 107 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 435583977293 10460353203 1792534207 43046721 47 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1020 : Basin 8574008997532999 205891132094649 := by
  have cell0 := extend 1792534207 43046721 48398947877 1162261467 40 (by decide) (by decide) (by decide +kernel) block_1008
  have cell1 := extend 48398947877 1162261467 317548319787589 7625597484987 80 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 317548319787589 7625597484987 435594725197 10460353203 51 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 435594725197 10460353203 11761091134751 282429536481 54 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 11761091134751 282429536481 35283810275165 847288609443 48 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 35283810275165 847288609443 807180598227588279072871373 19383245667680019896796723 105 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 807180598227588279072871373 19383245667680019896796723 145201037935 3486784401 94 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 145201037935 3486784401 317554879679045 7625597484987 67 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 317554879679045 7625597484987 3920436412853 94143178827 67 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3920436412853 94143178827 105851850255895 2541865828329 80 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 105851850255895 2541865828329 952667189173967 22876792454961 53 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 952667189173967 22876792454961 8574008997532999 205891132094649 85 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1032 : Basin 369083435506942844160007 8862938119652501095929 := by
  have cell0 := extend 8574008997532999 205891132094649 231498277293129341 5559060566555523 94 (by decide) (by decide) (by decide +kernel) block_1020
  have cell1 := extend 231498277293129341 5559060566555523 6250456235693561647 150094635296999121 85 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 6250456235693561647 150094635296999121 317556087638597 7625597484987 81 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 317556087638597 7625597484987 8574015439983943 205891132094649 104 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8574015439983943 205891132094649 506287052335680525791 12157665459056928801 89 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 506287052335680525791 12157665459056928801 231498434059435645 5559060566555523 89 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 231498434059435645 5559060566555523 694495439617260407 16677181699666569 85 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 694495439617260407 16677181699666569 2083486593729688165 50031545098999707 85 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2083486593729688165 50031545098999707 18751379893323007373 450283905890997363 104 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 18751379893323007373 450283905890997363 6250460330944878383 150094635296999121 104 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 6250460330944878383 150094635296999121 168762430035023344117 4052555153018976267 189 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 168762430035023344117 4052555153018976267 369083435506942844160007 8862938119652501095929 94 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1044 : Basin 47663495710870800396716663603285 1144561273430837494885949696427 := by
  have cell0 := extend 369083435506942844160007 8862938119652501095929 25330335473258583717613174625504642821 608266787713357709119683992618861307 224 (by decide) (by decide) (by decide +kernel) block_1032
  have cell1 := extend 25330335473258583717613174625504642821 608266787713357709119683992618861307 807185474498519113727890381 19383245667680019896796723 165 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 807185474498519113727890381 19383245667680019896796723 2814481723576460166506408288847926813 67585198634817523235520443624317923 164 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2814481723576460166506408288847926813 67585198634817523235520443624317923 21794007848353504218072143519 523347633027360537213511521 207 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 21794007848353504218072143519 523347633027360537213511521 196146071225477348321354943383 4710128697246244834921603689 178 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 196146071225477348321354943383 4710128697246244834921603689 938160581594955333447703899308820319 22528399544939174411840147874772641 178 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 938160581594955333447703899308820319 22528399544939174411840147874772641 65382024135356323012922082269 1570042899082081611640534563 207 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 65382024135356323012922082269 1570042899082081611640534563 1765314652835212342066307524687 42391158275216203514294433201 178 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1765314652835212342066307524687 42391158275216203514294433201 269061827907297050194222063 6461081889226673298932241 154 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 269061827907297050194222063 6461081889226673298932241 7264669362720392392098771509 174449211009120179071170507 154 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 7264669362720392392098771509 174449211009120179071170507 196146072867237570881505037207 4710128697246244834921603689 173 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 196146072867237570881505037207 4710128697246244834921603689 47663495710870800396716663603285 1144561273430837494885949696427 219 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1056 : Basin 498577001194403955643318221604167196472687 11972515182562019788602740026717047105681 := by
  have cell0 := extend 47663495710870800396716663603285 1144561273430837494885949696427 142990487208170264916064314228991 3433683820292512484657849089281 142 (by decide) (by decide) (by decide +kernel) block_1044
  have cell1 := extend 142990487208170264916064314228991 3433683820292512484657849089281 428971461775626522200021589525245 10301051460877537453973547267843 142 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 428971461775626522200021589525245 10301051460877537453973547267843 588438219192008523003220763333 14130386091738734504764811067 151 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 588438219192008523003220763333 14130386091738734504764811067 683919067883841062632663256726967221639 16423203268260658146231467800709255289 222 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 683919067883841062632663256726967221639 16423203268260658146231467800709255289 1765314658756617189727073593423 42391158275216203514294433201 162 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1765314658756617189727073593423 42391158275216203514294433201 5295943978631034810616043387117 127173474825648610542883299603 180 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5295943978631034810616043387117 127173474825648610542883299603 47663495812401679778414035697749 1144561273430837494885949696427 188 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 47663495812401679778414035697749 1144561273430837494885949696427 428971462349394049868683482989309 10301051460877537453973547267843 215 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 428971462349394049868683482989309 10301051460877537453973547267843 104240065353018374302415687422137895 2503155504993241601315571986085849 189 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 104240065353018374302415687422137895 2503155504993241601315571986085849 15887831940615470914717775375047 381520424476945831628649898809 173 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 15887831940615470914717775375047 381520424476945831628649898809 312720196087974895248340769555087989 7509466514979724803946715958257547 197 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 312720196087974895248340769555087989 7509466514979724803946715958257547 498577001194403955643318221604167196472687 11972515182562019788602740026717047105681 222 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1068 : Basin 65382024780992365592756388829 1570042899082081611640534563 := by
  have cell0 := extend 498577001194403955643318221604167196472687 11972515182562019788602740026717047105681 428971462406062447663119225553661 10301051460877537453973547267843 219 (by decide) (by decide) (by decide +kernel) block_1056
  have cell1 := extend 428971462406062447663119225553661 10301051460877537453973547267843 2051757206575851621673001225247569934485 49269609804781974438694403402127765867 246 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2051757206575851621673001225247569934485 49269609804781974438694403402127765867 11582229485719264724163362324140207 278128389443693511257285776231761 205 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 11582229485719264724163362324140207 278128389443693511257285776231761 1286914387369303070441186323499255 30903154382632612361920641803529 188 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1286914387369303070441186323499255 30903154382632612361920641803529 47663495831291145709892616552533 1144561273430837494885949696427 215 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 47663495831291145709892616552533 1144561273430837494885949696427 428971462519399243251990710682365 10301051460877537453973547267843 215 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 428971462519399243251990710682365 10301051460877537453973547267843 104240065394329636294559343751550503 2503155504993241601315571986085849 189 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 104240065394329636294559343751550503 2503155504993241601315571986085849 142990487531652368992635011367167 3433683820292512484657849089281 173 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 142990487531652368992635011367167 3433683820292512484657849089281 3860743163430171826527059630332645 92709463147897837085761925410587 162 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3860743163430171826527059630332645 92709463147897837085761925410587 34746688473289398077972795022406157 834385168331080533771857328695283 188 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 34746688473289398077972795022406157 834385168331080533771857328695283 21794008161948153471134520991 523347633027360537213511521 162 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 21794008161948153471134520991 523347633027360537213511521 65382024780992365592756388829 1570042899082081611640534563 154 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1080 : Basin 21794008670008234634054915743 523347633027360537213511521 := by
  have cell0 := extend 65382024780992365592756388829 1570042899082081611640534563 807185492945263187437441997 19383245667680019896796723 178 (by decide) (by decide) (by decide +kernel) block_1068
  have cell1 := extend 807185492945263187437441997 19383245667680019896796723 123027814838047366300333 2954312706550833698643 164 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 123027814838047366300333 2954312706550833698643 3321751009634478144849983 79766443076872509863361 157 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3321751009634478144849983 79766443076872509863361 9965253100961028472477885 239299329230617529590083 110 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 9965253100961028472477885 239299329230617529590083 89687278052764444328156837 2153693963075557766310747 142 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 89687278052764444328156837 2153693963075557766310747 21794008627926599715905001119 523347633027360537213511521 124 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 21794008627926599715905001119 523347633027360537213511521 29895759446998273493289527 717897987691852588770249 142 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 29895759446998273493289527 717897987691852588770249 807185505357183760470528973 19383245667680019896796723 132 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 807185505357183760470528973 19383245667680019896796723 2421556518377394290625280871 58149737003040059690390169 132 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2421556518377394290625280871 58149737003040059690390169 11582229759180400411297141738098863 278128389443693511257285776231761 188 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 11582229759180400411297141738098863 278128389443693511257285776231761 142990490880197785131144972763391 3433683820292512484657849089281 203 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 142990490880197785131144972763391 3433683820292512484657849089281 21794008670008234634054915743 523347633027360537213511521 157 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1092 : Basin 65382026102258424270712505309 1570042899082081611640534563 := by
  have cell0 := extend 21794008670008234634054915743 523347633027360537213511521 25330336497280679701533148849833559813 608266787713357709119683992618861307 173 (by decide) (by decide) (by decide +kernel) block_1080
  have cell1 := extend 25330336497280679701533148849833559813 608266787713357709119683992618861307 7264669559743868890303230517 174449211009120179071170507 162 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 7264669559743868890303230517 174449211009120179071170507 428971472837696815821021477307133 10301051460877537453973547267843 178 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 428971472837696815821021477307133 10301051460877537453973547267843 55397445924616823829742087209658317289399 1330279464729113309844748891857449678409 189 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 55397445924616823829742087209658317289399 1330279464729113309844748891857449678409 11582229766693371890893494210711727 278128389443693511257285776231761 249 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 11582229766693371890893494210711727 278128389443693511257285776231761 196146078122307832075041999767 4710128697246244834921603689 188 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 196146078122307832075041999767 4710128697246244834921603689 1765314703395918393854730823759 42391158275216203514294433201 188 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1765314703395918393854730823759 42391158275216203514294433201 47663496994050979875512554848341 1144561273430837494885949696427 178 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 47663496994050979875512554848341 1144561273430837494885949696427 21794008688454978707764467359 523347633027360537213511521 157 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 21794008688454978707764467359 523347633027360537213511521 25330336518720619530016368442957940485 608266787713357709119683992618861307 173 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 25330336518720619530016368442957940485 608266787713357709119683992618861307 5295944113913997484453521897709 127173474825648610542883299603 162 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 5295944113913997484453521897709 127173474825648610542883299603 65382026102258424270712505309 1570042899082081611640534563 124 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1104 : Basin 694496947150781303 16677181699666569 := by
  have cell0 := extend 65382026102258424270712505309 1570042899082081611640534563 89687278629225196631580325 2153693963075557766310747 173 (by decide) (by decide) (by decide +kernel) block_1092
  have cell1 := extend 89687278629225196631580325 2153693963075557766310747 21794008768006562525636908703 523347633027360537213511521 124 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 21794008768006562525636908703 523347633027360537213511521 269061837040597094501587951 6461081889226673298932241 142 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 269061837040597094501587951 6461081889226673298932241 369083453521341353641991 8862938119652501095929 142 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 369083453521341353641991 8862938119652501095929 18751382092346262925 450283905890997363 224 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 18751382092346262925 450283905890997363 56254150675085299879 1350851717672992089 104 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 56254150675085299879 1350851717672992089 25722063499821013 617673396283947 89 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 25722063499821013 617673396283947 952669336657615 22876792454961 94 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 952669336657615 22876792454961 8574028324885831 205891132094649 85 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 8574028324885831 205891132094649 231498799131655805 5559060566555523 94 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 231498799131655805 5559060566555523 6250470325333776175 150094635296999121 85 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 6250470325333776175 150094635296999121 694496947150781303 16677181699666569 81 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1116 : Basin 2083491270949073509 50031545098999707 := by
  have cell0 := extend 694496947150781303 16677181699666569 2858012304940141 68630377364883 94 (by decide) (by decide) (by decide +kernel) block_1104
  have cell1 := extend 2858012304940141 68630377364883 807187151747357602302284749 19383245667680019896796723 115 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 807187151747357602302284749 19383245667680019896796723 41009356247786140330895 984770902183611232881 107 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 41009356247786140330895 984770902183611232881 18751420476468987277 450283905890997363 157 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 18751420476468987277 450283905890997363 77166340823318399 1853020188851841 92 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 77166340823318399 1853020188851841 123028072153356295586477 2954312706550833698643 170 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 123028072153356295586477 2954312706550833698643 2421561552755854857659939687 58149737003040059690390169 173 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2421561552755854857659939687 58149737003040059690390169 3321757970658618117687359 79766443076872509863361 124 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3321757970658618117687359 79766443076872509863361 369084220963668514129927 8862938119652501095929 173 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 369084220963668514129927 8862938119652501095929 506288376091845793247 12157665459056928801 170 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 506288376091845793247 12157665459056928801 1107252683297941353912341 26588814358957503287787 124 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1107252683297941353912341 26588814358957503287787 2083491270949073509 50031545098999707 124 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1128 : Basin 2051761609000015742458823595007243384981 49269609804781974438694403402127765867 := by
  have cell0 := extend 2083491270949073509 50031545098999707 2421561628246655261620763495 58149737003040059690390169 124 (by decide) (by decide) (by decide +kernel) block_1116
  have cell1 := extend 2421561628246655261620763495 58149737003040059690390169 29895822713282349477644855 717897987691852588770249 110 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 29895822713282349477644855 717897987691852588770249 13669786340297301511813 328256967394537077627 121 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13669786340297301511813 328256967394537077627 56254264865380798631 1350851717672992089 124 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 56254264865380798631 1350851717672992089 123028077370538969383597 2954312706550833698643 124 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 123028077370538969383597 2954312706550833698643 1518865155763328074141 36472996377170786403 151 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1518865155763328074141 36472996377170786403 41009359240794230090639 984770902183611232881 124 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 41009359240794230090639 984770902183611232881 369084233448623047526407 8862938119652501095929 205 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 369084233448623047526407 8862938119652501095929 9965274307616421910583485 239299329230617529590083 110 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 9965274307616421910583485 239299329230617529590083 8443463410829859658913629126012191319 202755595904452569706561330872953769 162 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 8443463410829859658913629126012191319 202755595904452569706561330872953769 227973512102309731104951028601522159405 5474401089420219382077155933569751763 162 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 227973512102309731104951028601522159405 5474401089420219382077155933569751763 2051761609000015742458823595007243384981 49269609804781974438694403402127765867 205 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1140 : Basin 923875231355605978075863630717735115984028188438302002927 22185312344622607535965183080365494317672538611578408721 := by
  have cell0 := extend 2051761609000015742458823595007243384981 49269609804781974438694403402127765867 579478080204445505196753721319146586067877922575093 13915193059764305937984450503671774362956903094027 300 (by decide) (by decide) (by decide +kernel) block_1128
  have cell1 := extend 579478080204445505196753721319146586067877922575093 13915193059764305937984450503671774362956903094027 683920536386157355829117423398110428551 16423203268260658146231467800709255289 205 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 683920536386157355829117423398110428551 16423203268260658146231467800709255289 166192690342628519091618177261676273641253 3990838394187339929534246675572349035227 205 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 166192690342628519091618177261676273641253 3990838394187339929534246675572349035227 3271170724041662912798908764840686039337480655 78551672112789411833022577315290546060373041 188 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3271170724041662912798908764840686039337480655 78551672112789411833022577315290546060373041 7154050373517664402168976029020790772779200185189 171792506910670443678820376588540424234035840667 299 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 7154050373517664402168976029020790772779200185189 171792506910670443678820376588540424234035840667 3801955684559883130205190872956954285675590765342185749 91297581665113611259115979754590511595360241199911147 279 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3801955684559883130205190872956954285675590765342185749 91297581665113611259115979754590511595360241199911147 140813173502321137902037303735172083350358215204830863 3381391913522726342930221472392241170198527451848561 279 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 140813173502321137902037303735172083350358215204830863 3381391913522726342930221472392241170198527451848561 2771625694049746713778115700138359755614372244582078000333 66555937033867822607895549241096482953017615834735226163 368 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2771625694049746713778115700138359755614372244582078000333 66555937033867822607895549241096482953017615834735226163 2020515130965119849729658265162980833781776356573100355490757 48519278097689642681155855396759336072749841943521979872827 284 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2020515130965119849729658265162980833781776356573100355490757 48519278097689642681155855396759336072749841943521979872827 3801955684576608689104088840313106074380077036471671061 91297581665113611259115979754590511595360241199911147 316 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3801955684576608689104088840313106074380077036471671061 91297581665113611259115979754590511595360241199911147 422439520509751006855928239098208214835155690802740141 10144175740568179028790664417176723510595582355545683 273 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 422439520509751006855928239098208214835155690802740141 10144175740568179028790664417176723510595582355545683 923875231355605978075863630717735115984028188438302002927 22185312344622607535965183080365494317672538611578408721 364 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1152 : Basin 142990794374201721473197985399039 3433683820292512484657849089281 := by
  have cell0 := extend 923875231355605978075863630717735115984028188438302002927 22185312344622607535965183080365494317672538611578408721 1495734213124221491031866936202980965343309 35917545547686059365808220080151141317043 279 (by decide) (by decide) (by decide +kernel) block_1140
  have cell1 := extend 1495734213124221491031866936202980965343309 35917545547686059365808220080151141317043 428972382898688785020118260482813 10301051460877537453973547267843 205 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 428972382898688785020118260482813 10301051460877537453973547267843 2421561657435337667632102247 58149737003040059690390169 390 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2421561657435337667632102247 58149737003040059690390169 89687468804576594214215333 2153693963075557766310747 110 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 89687468804576594214215333 2153693963075557766310747 6155284828994135203552132279422212172223 147808829414345923316083210206383297601 188 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 6155284828994135203552132279422212172223 147808829414345923316083210206383297601 11582254340742812922449904372994223 278128389443693511257285776231761 215 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 11582254340742812922449904372994223 278128389443693511257285776231761 312720867201264874725762047245550197 7509466514979724803946715958257547 249 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 312720867201264874725762047245550197 7509466514979724803946715958257547 227973512189799464927535868709187288877 5474401089420219382077155933569751763 222 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 227973512189799464927535868709187288877 5474401089420219382077155933569751763 65382164760553949815224959965 1570042899082081611640534563 254 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 65382164760553949815224959965 1570042899082081611640534563 1765318448903891526485264951375 42391158275216203514294433201 176 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1765318448903891526485264951375 42391158275216203514294433201 47663598121585662835819564990549 1144561273430837494885949696427 156 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 47663598121585662835819564990549 1144561273430837494885949696427 142990794374201721473197985399039 3433683820292512484657849089281 156 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1164 : Basin 3321758108918906775636031 79766443076872509863361 := by
  have cell0 := extend 142990794374201721473197985399039 3433683820292512484657849089281 428972383141494630351072537051901 10301051460877537453973547267843 156 (by decide) (by decide) (by decide +kernel) block_1152
  have cell1 := extend 428972383141494630351072537051901 10301051460877537453973547267843 2814487805803171075406492507212617245 67585198634817523235520443624317923 219 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2814487805803171075406492507212617245 67585198634817523235520443624317923 3860751448311230605022609995176677 92709463147897837085761925410587 241 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3860751448311230605022609995176677 92709463147897837085761925410587 2814487805870266458395104426408810013 67585198634817523235520443624317923 176 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2814487805870266458395104426408810013 67585198634817523235520443624317923 1286917149462262822916174772865271 30903154382632612361920641803529 222 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1286917149462262822916174772865271 30903154382632612361920641803529 227973512275888564146019412394357751597 5474401089420219382077155933569751763 279 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 227973512275888564146019412394357751597 5474401089420219382077155933569751763 683920536828284662457700927320522816903 16423203268260658146231467800709255289 222 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 683920536828284662457700927320522816903 16423203268260658146231467800709255289 196146494355448825740513086359 4710128697246244834921603689 279 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 196146494355448825740513086359 4710128697246244834921603689 5295955348187414105352558983405 127173474825648610542883299603 156 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 5295955348187414105352558983405 127173474825648610542883299603 2421561659164719924542372711 58149737003040059690390169 173 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2421561659164719924542372711 58149737003040059690390169 123028078003857666982573 2954312706550833698643 127 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 123028078003857666982573 2954312706550833698643 3321758108918906775636031 79766443076872509863361 205 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1176 : Basin 3801955696157836010388286156067724600643587581119125781 91297581665113611259115979754590511595360241199911147 := by
  have cell0 := extend 3321758108918906775636031 79766443076872509863361 89687468985846479215877797 2153693963075557766310747 142 (by decide) (by decide) (by decide +kernel) block_1164
  have cell1 := extend 89687468985846479215877797 2153693963075557766310747 369084234574522954369031 8862938119652501095929 134 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 369084234574522954369031 8862938119652501095929 9965274338015719395334333 239299329230617529590083 110 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 9965274338015719395334333 239299329230617529590083 8443463436586838152812262625247248983 202755595904452569706561330872953769 162 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8443463436586838152812262625247248983 202755595904452569706561330872953769 227973512797748150440214133080868716333 5474401089420219382077155933569751763 162 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 227973512797748150440214133080868716333 5474401089420219382077155933569751763 2051761615258961516476191535321362397333 49269609804781974438694403402127765867 205 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2051761615258961516476191535321362397333 49269609804781974438694403402127765867 579478081972156659012192721945692892266322796188405 13915193059764305937984450503671774362956903094027 300 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 579478081972156659012192721945692892266322796188405 13915193059764305937984450503671774362956903094027 683920538472472613834906736836150099335 16423203268260658146231467800709255289 205 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 683920538472472613834906736836150099335 16423203268260658146231467800709255289 166192690849603126787024980427119913641765 3990838394187339929534246675572349035227 205 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 166192690849603126787024980427119913641765 3990838394187339929534246675572349035227 3271170734020444116067600871546113205467558351 78551672112789411833022577315290546060373041 188 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3271170734020444116067600871546113205467558351 78551672112789411833022577315290546060373041 7154050395341258893717605666385559985105680106341 171792506910670443678820376588540424234035840667 299 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7154050395341258893717605666385559985105680106341 171792506910670443678820376588540424234035840667 3801955696157836010388286156067724600643587581119125781 91297581665113611259115979754590511595360241199911147 279 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1188 : Basin 11582254376074745012845835098968239 278128389443693511257285776231761 := by
  have cell0 := extend 3801955696157836010388286156067724600643587581119125781 91297581665113611259115979754590511595360241199911147 140813173931874948279188980887422835756580319492865679 3381391913522726342930221472392241170198527451848561 279 (by decide) (by decide) (by decide +kernel) block_1176
  have cell1 := extend 140813173931874948279188980887422835756580319492865679 3381391913522726342930221472392241170198527451848561 2771625702504654363431592161526111315226041923283467283661 66555937033867822607895549241096482953017615834735226163 368 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2771625702504654363431592161526111315226041923283467283661 66555937033867822607895549241096482953017615834735226163 2020515137128747526327042605514651720738683552346413143036869 48519278097689642681155855396759336072749841943521979872827 284 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2020515137128747526327042605514651720738683552346413143036869 48519278097689642681155855396759336072749841943521979872827 3801955696174561569287184123423876389348073852248611093 91297581665113611259115979754590511595360241199911147 316 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3801955696174561569287184123423876389348073852248611093 91297581665113611259115979754590511595360241199911147 422439521798412437987383270554960472053822003666844589 10144175740568179028790664417176723510595582355545683 273 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 422439521798412437987383270554960472053822003666844589 10144175740568179028790664417176723510595582355545683 923875234173908527960355784513652302521251414672098430703 22185312344622607535965183080365494317672538611578408721 364 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 923875234173908527960355784513652302521251414672098430703 22185312344622607535965183080365494317672538611578408721 1495734217686992960290528164691973725347917 35917545547686059365808220080151141317043 279 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1495734217686992960290528164691973725347917 35917545547686059365808220080151141317043 428972384207278862442189768852221 10301051460877537453973547267843 205 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 428972384207278862442189768852221 10301051460877537453973547267843 2421561664822366956426558311 58149737003040059690390169 390 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2421561664822366956426558311 58149737003040059690390169 89687469078170271576972965 2153693963075557766310747 110 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 89687469078170271576972965 2153693963075557766310747 6155284847770972525604236100364569209279 147808829414345923316083210206383297601 188 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 6155284847770972525604236100364569209279 147808829414345923316083210206383297601 11582254376074745012845835098968239 278128389443693511257285776231761 215 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1200 : Basin 227973512971326983481282516873704308525 5474401089420219382077155933569751763 := by
  have cell0 := extend 11582254376074745012845835098968239 278128389443693511257285776231761 312720868155227041166452176846848629 7509466514979724803946715958257547 249 (by decide) (by decide) (by decide +kernel) block_1188
  have cell1 := extend 312720868155227041166452176846848629 7509466514979724803946715958257547 227973512885237884262798973188533845805 5474401089420219382077155933569751763 222 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 227973512885237884262798973188533845805 5474401089420219382077155933569751763 65382164960003740612675273693 1570042899082081611640534563 254 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 65382164960003740612675273693 1570042899082081611640534563 1765318454289035878016423422031 42391158275216203514294433201 176 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1765318454289035878016423422031 42391158275216203514294433201 47663598266984560327160843698261 1144561273430837494885949696427 156 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 47663598266984560327160843698261 1144561273430837494885949696427 142990794810398413947221821522175 3433683820292512484657849089281 156 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 142990794810398413947221821522175 3433683820292512484657849089281 428972384450084707773144045421309 10301051460877537453973547267843 156 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 428972384450084707773144045421309 10301051460877537453973547267843 2814487814388830573372703673624303133 67585198634817523235520443624317923 219 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2814487814388830573372703673624303133 67585198634817523235520443624317923 3860751460088541301821253570501349 92709463147897837085761925410587 241 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3860751460088541301821253570501349 92709463147897837085761925410587 2814487814455925956361315592820495901 67585198634817523235520443624317923 176 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2814487814455925956361315592820495901 67585198634817523235520443624317923 1286917153388033055182389297973495 30903154382632612361920641803529 222 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1286917153388033055182389297973495 30903154382632612361920641803529 227973512971326983481282516873704308525 5474401089420219382077155933569751763 279 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1212 : Basin 227973513138845214703187785261858094893 5474401089420219382077155933569751763 := by
  have cell0 := extend 227973512971326983481282516873704308525 5474401089420219382077155933569751763 683920538914599920463490240758562487687 16423203268260658146231467800709255289 222 (by decide) (by decide) (by decide +kernel) block_1200
  have cell1 := extend 683920538914599920463490240758562487687 16423203268260658146231467800709255289 196146494953798198132864027543 4710128697246244834921603689 279 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 196146494953798198132864027543 4710128697246244834921603689 5295955364342847159946034395373 127173474825648610542883299603 156 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5295955364342847159946034395373 127173474825648610542883299603 2421561666551749213336828775 58149737003040059690390169 173 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2421561666551749213336828775 58149737003040059690390169 5295955365200620759373528545517 127173474825648610542883299603 127 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5295955365200620759373528545517 127173474825648610542883299603 65382165006120600796949152733 1570042899082081611640534563 127 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 65382165006120600796949152733 1570042899082081611640534563 29895823050075955204966967 717897987691852588770249 127 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 29895823050075955204966967 717897987691852588770249 7264685001240514708844900917 174449211009120179071170507 134 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 7264685001240514708844900917 174449211009120179071170507 807187222424108384572036045 19383245667680019896796723 134 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 807187222424108384572036045 19383245667680019896796723 7264685002393436213451747893 174449211009120179071170507 154 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 7264685002393436213451747893 174449211009120179071170507 2421561667848785906019531623 58149737003040059690390169 134 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2421561667848785906019531623 58149737003040059690390169 227973513138845214703187785261858094893 5474401089420219382077155933569751763 241 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1224 : Basin 47663598343573279993381764169813 1144561273430837494885949696427 := by
  have cell0 := extend 227973513138845214703187785261858094893 5474401089420219382077155933569751763 264964829822405769953889086914929933889206403711 6362685441135942358474828762538534230890216321 188 (by decide) (by decide) (by decide +kernel) block_1212
  have cell1 := extend 264964829822405769953889086914929933889206403711 6362685441135942358474828762538534230890216321 938162605535123106582776488215447391 22528399544939174411840147874772641 257 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 938162605535123106582776488215447391 22528399544939174411840147874772641 7264685004699279222665441845 174449211009120179071170507 188 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 7264685004699279222665441845 174449211009120179071170507 588439485509768825551867650757 14130386091738734504764811067 134 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 588439485509768825551867650757 14130386091738734504764811067 89687469222285459652828837 2153693963075557766310747 127 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 89687469222285459652828837 2153693963075557766310747 6155284857661652267261311364070831352255 147808829414345923316083210206383297601 188 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 6155284857661652267261311364070831352255 147808829414345923316083210206383297601 11582254394685803891737518773555375 278128389443693511257285776231761 215 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 11582254394685803891737518773555375 278128389443693511257285776231761 312720868657725630896527636060701301 7509466514979724803946715958257547 249 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 312720868657725630896527636060701301 7509466514979724803946715958257547 227973513251559356176023982955432443693 5474401089420219382077155933569751763 222 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 227973513251559356176023982955432443693 5474401089420219382077155933569751763 65382165065063712719974204381 1570042899082081611640534563 254 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 65382165065063712719974204381 1570042899082081611640534563 1765318457125655124913494550607 42391158275216203514294433201 176 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1765318457125655124913494550607 42391158275216203514294433201 47663598343573279993381764169813 1144561273430837494885949696427 156 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1236 : Basin 7264685023223288177482068533 174449211009120179071170507 := by
  have cell0 := extend 47663598343573279993381764169813 1144561273430837494885949696427 142990795040164572945884582936831 3433683820292512484657849089281 156 (by decide) (by decide) (by decide +kernel) block_1224
  have cell1 := extend 142990795040164572945884582936831 3433683820292512484657849089281 428972385139383184769132329665277 10301051460877537453973547267843 156 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 428972385139383184769132329665277 10301051460877537453973547267843 2814487818911317880943382806548977181 67585198634817523235520443624317923 219 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2814487818911317880943382806548977181 67585198634817523235520443624317923 3860751466292227594785148128697061 92709463147897837085761925410587 241 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3860751466292227594785148128697061 92709463147897837085761925410587 2814487818978413263931994725745169949 67585198634817523235520443624317923 176 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2814487818978413263931994725745169949 67585198634817523235520443624317923 1286917155455928486170354150705399 30903154382632612361920641803529 222 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1286917155455928486170354150705399 30903154382632612361920641803529 227973513337648455394507526640602906413 5474401089420219382077155933569751763 279 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 227973513337648455394507526640602906413 5474401089420219382077155933569751763 683920540013564336203165270059258281351 16423203268260658146231467800709255289 222 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 683920540013564336203165270059258281351 16423203268260658146231467800709255289 196146495268978114454760819607 4710128697246244834921603689 279 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 196146495268978114454760819607 4710128697246244834921603689 5295955372852704900637247781101 127173474825648610542883299603 156 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 5295955372852704900637247781101 127173474825648610542883299603 4556595502474356311255 109418989131512359209 173 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 4556595502474356311255 109418989131512359209 7264685023223288177482068533 174449211009120179071170507 121 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1248 : Basin 1286917171120575454368964932176119 30903154382632612361920641803529 := by
  have cell0 := extend 7264685023223288177482068533 174449211009120179071170507 1107252708930855932254229 26588814358957503287787 138 (by decide) (by decide) (by decide +kernel) block_1236
  have cell1 := extend 1107252708930855932254229 26588814358957503287787 123028079270495062180525 2954312706550833698643 124 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 123028079270495062180525 2954312706550833698643 13669786648160557289093 328256967394537077627 151 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13669786648160557289093 328256967394537077627 7264685089774668720996151861 174449211009120179071170507 173 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 7264685089774668720996151861 174449211009120179071170507 142990796650553470773322223878399 3433683820292512484657849089281 154 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 142990796650553470773322223878399 3433683820292512484657849089281 29440537001671756675131992291275819562263691335 706965049015104706497203195837614914543357369 213 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 29440537001671756675131992291275819562263691335 706965049015104706497203195837614914543357369 3801955747237959856031505111778073495982148946696165653 91297581665113611259115979754590511595360241199911147 249 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3801955747237959856031505111778073495982148946696165653 91297581665113611259115979754590511595360241199911147 264964833025679634042467257604712832542615978623 6362685441135942358474828762538534230890216321 249 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 264964833025679634042467257604712832542615978623 6362685441135942358474828762538534230890216321 121154473268848611797126847889232237377878109 2909321189362570808630465826492242446680483 222 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 121154473268848611797126847889232237377878109 2909321189362570808630465826492242446680483 683920547871061016958818358927848439175 16423203268260658146231467800709255289 213 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 683920547871061016958818358927848439175 16423203268260658146231467800709255289 5295955433950614871611009513709 127173474825648610542883299603 188 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 5295955433950614871611009513709 127173474825648610542883299603 1286917171120575454368964932176119 30903154382632612361920641803529 154 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1260 : Basin 269062416137511551530834927 6461081889226673298932241 := by
  have cell0 := extend 1286917171120575454368964932176119 30903154382632612361920641803529 34746763622673388907191311518167565 834385168331080533771857328695283 197 (by decide) (by decide) (by decide +kernel) block_1248
  have cell1 := extend 34746763622673388907191311518167565 834385168331080533771857328695283 15887866311296577580572318968519 381520424476945831628649898809 197 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 15887866311296577580572318968519 381520424476945831628649898809 3860751514683988978310395456363237 92709463147897837085761925410587 154 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3860751514683988978310395456363237 92709463147897837085761925410587 47663598952779198673195537760341 1144561273430837494885949696427 154 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 47663598952779198673195537760341 1144561273430837494885949696427 21794055306217494310407558815 523347633027360537213511521 127 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 21794055306217494310407558815 523347633027360537213511521 3321758163384314769147967 79766443076872509863361 173 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3321758163384314769147967 79766443076872509863361 21794055357810731641563960991 523347633027360537213511521 134 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 21794055357810731641563960991 523347633027360537213511521 168762798994188906997 4052555153018976267 156 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 168762798994188906997 4052555153018976267 4556595590435286533335 109418989131512359209 151 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4556595590435286533335 109418989131512359209 9965274565007695926433981 239299329230617529590083 121 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 9965274565007695926433981 239299329230617529590083 938162629255232520627947079539361631 22528399544939174411840147874772641 143 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 938162629255232520627947079539361631 22528399544939174411840147874772641 269062416137511551530834927 6461081889226673298932241 197 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1272 : Basin 1107252790991806759688213 26588814358957503287787 := by
  have cell0 := extend 269062416137511551530834927 6461081889226673298932241 2421561754460976000632290151 58149737003040059690390169 124 (by decide) (by decide) (by decide +kernel) block_1260
  have cell1 := extend 2421561754460976000632290151 58149737003040059690390169 29895824271483840082725431 717897987691852588770249 110 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 29895824271483840082725431 717897987691852588770249 13669787052780836310661 328256967394537077627 121 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13669787052780836310661 328256967394537077627 807187257916255768251093965 19383245667680019896796723 124 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 807187257916255768251093965 19383245667680019896796723 1107252758593597135640597 26588814358957503287787 104 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1107252758593597135640597 26588814358957503287787 7264685375577727818857509429 174449211009120179071170507 121 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 7264685375577727818857509429 174449211009120179071170507 506288414574752765407 12157665459056928801 110 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 506288414574752765407 12157665459056928801 4556595801541519066327 109418989131512359209 89 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4556595801541519066327 109418989131512359209 6250474362603034415 150094635296999121 104 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6250474362603034415 150094635296999121 9965275053624066240321725 239299329230617529590083 104 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 9965275053624066240321725 239299329230617529590083 41009362545926183185295 984770902183611232881 132 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 41009362545926183185295 984770902183611232881 1107252790991806759688213 26588814358957503287787 142 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1284 : Basin 1073784683915927733896711581119867391623688947647921783995035444085 25785133671514281396116148947909178321838248752307264505595053707 := by
  have cell0 := extend 1107252790991806759688213 26588814358957503287787 2421561861230941576797289319 58149737003040059690390169 110 (by decide) (by decide) (by decide +kernel) block_1272
  have cell1 := extend 2421561861230941576797289319 58149737003040059690390169 168762809989305184757 4052555153018976267 134 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 168762809989305184757 4052555153018976267 369084266748432206350343 8862938119652501095929 115 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 369084266748432206350343 8862938119652501095929 588439537837791035275763557061 14130386091738734504764811067 142 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 588439537837791035275763557061 14130386091738734504764811067 3321758418750288366635071 79766443076872509863361 142 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 3321758418750288366635071 79766443076872509863361 3221354051351633104376302473473969468352711918978321288900645169759 77355401014542844188348446843727534965514746256921793516785161121 306 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3221354051351633104376302473473969468352711918978321288900645169759 77355401014542844188348446843727534965514746256921793516785161121 163661741169874908698368520179453690191334201512100955874410837 3930061525912861057173624287137506221892737197425280369698987 283 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 163661741169874908698368520179453690191334201512100955874410837 3930061525912861057173624287137506221892737197425280369698987 63405911797650026481684428970463955947109464868818819618919347984188989 1522586358169246802159262479225089070726226750574991661790882326344643 303 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 63405911797650026481684428970463955947109464868818819618919347984188989 1522586358169246802159262479225089070726226750574991661790882326344643 3744055685760313752787996647936767306224563175570850940972794623634611088453 89907201863535854420702290135762284537312963394702682637089810488324824507 303 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3744055685760313752787996647936767306224563175570850940972794623634611088453 89907201863535854420702290135762284537312963394702682637089810488324824507 138668729103208956507597627578194326412795584579650915363812292646229216031 3329896365316142756322307042065269797678257903507506764336659647715734241 340 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 138668729103208956507597627578194326412795584579650915363812292646229216031 3329896365316142756322307042065269797678257903507506764336659647715734241 101089503518108622471155560568391708946313131332225905243578908063865118337863 2427494450315468069358961833665581682507450011656972431201424883184770261689 318 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 101089503518108622471155560568391708946313131332225905243578908063865118337863 2427494450315468069358961833665581682507450011656972431201424883184770261689 1073784683915927733896711581119867391623688947647921783995035444085 25785133671514281396116148947909178321838248752307264505595053707 337 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1296 : Basin 807187309231090158184846285 19383245667680019896796723 := by
  have cell0 := extend 1073784683915927733896711581119867391623688947647921783995035444085 25785133671514281396116148947909178321838248752307264505595053707 11582255440859441999411170128089263 278128389443693511257285776231761 283 (by decide) (by decide) (by decide +kernel) block_1284
  have cell1 := extend 11582255440859441999411170128089263 278128389443693511257285776231761 1765318616425941056840337844303 42391158275216203514294433201 197 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1765318616425941056840337844303 42391158275216203514294433201 89687477450372973975002789 2153693963075557766310747 224 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 89687477450372973975002789 2153693963075557766310747 2421561895771756315752463207 58149737003040059690390169 151 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2421561895771756315752463207 58149737003040059690390169 1107252818259695128533013 26588814358957503287787 121 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1107252818259695128533013 26588814358957503287787 588439545163814563517858882245 14130386091738734504764811067 151 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 588439545163814563517858882245 14130386091738734504764811067 29895826129040565489355319 717897987691852588770249 110 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 29895826129040565489355319 717897987691852588770249 807187305772325644364305357 19383245667680019896796723 178 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 807187305772325644364305357 19383245667680019896796723 588439546964101492961450435269 14130386091738734504764811067 127 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 588439546964101492961450435269 14130386091738734504764811067 2421561921928662951520303975 58149737003040059690390169 157 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2421561921928662951520303975 58149737003040059690390169 89687478675352072619777701 2153693963075557766310747 142 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 89687478675352072619777701 2153693963075557766310747 807187309231090158184846285 19383245667680019896796723 157 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1308 : Basin 1765318654720300889950798080079 42391158275216203514294433201 := by
  have cell0 := extend 807187309231090158184846285 19383245667680019896796723 588439548945973559380620387013 14130386091738734504764811067 151 (by decide) (by decide) (by decide +kernel) block_1296
  have cell1 := extend 588439548945973559380620387013 14130386091738734504764811067 269062437178977722466180079 6461081889226673298932241 110 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 269062437178977722466180079 6461081889226673298932241 3321758490807882404563007 79766443076872509863361 157 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3321758490807882404563007 79766443076872509863361 3221354121231194834052900472851725795505047215596243872928235727455 77355401014542844188348446843727534965514746256921793516785161121 306 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3221354121231194834052900472851725795505047215596243872928235727455 77355401014542844188348446843727534965514746256921793516785161121 163661744720124450418461900222016121078512746277529121500971349 3930061525912861057173624287137506221892737197425280369698987 283 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 163661744720124450418461900222016121078512746277529121500971349 3930061525912861057173624287137506221892737197425280369698987 63405913173089440006908907392216333734448880512149389840334412931319357 1522586358169246802159262479225089070726226750574991661790882326344643 303 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 63405913173089440006908907392216333734448880512149389840334412931319357 1522586358169246802159262479225089070726226750574991661790882326344643 3744055766978635682038976874262823462189168329893877781977132793697712188485 89907201863535854420702290135762284537312963394702682637089810488324824507 303 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3744055766978635682038976874262823462189168329893877781977132793697712188485 89907201863535854420702290135762284537312963394702682637089810488324824507 138668732111294953887263561886566776633706886591614872438047039685603330847 3329896365316142756322307042065269797678257903507506764336659647715734241 340 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 138668732111294953887263561886566776633706886591614872438047039685603330847 3329896365316142756322307042065269797678257903507506764336659647715734241 101089505711003314560932026679195225157357470498947629950696038655568848038727 2427494450315468069358961833665581682507450011656972431201424883184770261689 318 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 101089505711003314560932026679195225157357470498947629950696038655568848038727 2427494450315468069358961833665581682507450011656972431201424883184770261689 1073784707209114977122244247579119500674467379853895978670898963317 25785133671514281396116148947909178321838248752307264505595053707 337 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1073784707209114977122244247579119500674467379853895978670898963317 25785133671514281396116148947909178321838248752307264505595053707 11582255692108736864448899735015599 278128389443693511257285776231761 283 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 11582255692108736864448899735015599 278128389443693511257285776231761 1765318654720300889950798080079 42391158275216203514294433201 197 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1320 : Basin 21794058524421528148488410783 523347633027360537213511521 := by
  have cell0 := extend 1765318654720300889950798080079 42391158275216203514294433201 89687479395928012999057061 2153693963075557766310747 224 (by decide) (by decide) (by decide +kernel) block_1308
  have cell1 := extend 89687479395928012999057061 2153693963075557766310747 2421561948301742369401928551 58149737003040059690390169 151 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2421561948301742369401928551 58149737003040059690390169 4556596045633100432599 109418989131512359209 121 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 4556596045633100432599 109418989131512359209 123028093795043665101485 2954312706550833698643 170 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 123028093795043665101485 2954312706550833698643 2421561978729187351823842151 58149737003040059690390169 173 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2421561978729187351823842151 58149737003040059690390169 3321758554984177094592575 79766443076872509863361 124 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3321758554984177094592575 79766443076872509863361 369084285888730622674951 8862938119652501095929 173 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 369084285888730622674951 8862938119652501095929 506288465152287643103 12157665459056928801 170 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 506288465152287643103 12157665459056928801 1107252878073127679547413 26588814358957503287787 124 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1107252878073127679547413 26588814358957503287787 807187349340289177034838989 19383245667680019896796723 124 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 807187349340289177034838989 19383245667680019896796723 196146526129497942977690045335 4710128697246244834921603689 142 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 196146526129497942977690045335 4710128697246244834921603689 21794058524421528148488410783 523347633027360537213511521 178 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1332 : Basin 13669791232849167208069 328256967394537077627 := by
  have cell0 := extend 21794058524421528148488410783 523347633027360537213511521 9965275974715743153854653 239299329230617529590083 157 (by decide) (by decide) (by decide +kernel) block_1320
  have cell1 := extend 9965275974715743153854653 239299329230617529590083 269062452470246569760922607 6461081889226673298932241 157 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 269062452470246569760922607 6461081889226673298932241 13669788840586743074437 328256967394537077627 142 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13669788840586743074437 328256967394537077627 369084303199441690380295 8862938119652501095929 124 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 369084303199441690380295 8862938119652501095929 18751425286832358797 450283905890997363 107 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 18751425286832358797 450283905890997363 168762836377584251381 4052555153018976267 104 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 168762836377584251381 4052555153018976267 231499091189431933 5559060566555523 115 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 231499091189431933 5559060566555523 4556596636345722455255 109418989131512359209 132 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4556596636345722455255 109418989131512359209 123028111433134319977133 2954312706550833698643 115 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 123028111433134319977133 2954312706550833698643 6250475736992569135 150094635296999121 115 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 6250475736992569135 150094635296999121 29895832093175638982380087 717897987691852588770249 162 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 29895832093175638982380087 717897987691852588770249 13669791232849167208069 328256967394537077627 104 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1344 : Basin 273247 6561 := by
  have cell0 := extend 13669791232849167208069 328256967394537077627 168762866889031922165 4052555153018976267 115 (by decide) (by decide) (by decide +kernel) block_1332
  have cell1 := extend 168762866889031922165 4052555153018976267 807187630967356658236675021 19383245667680019896796723 115 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 807187630967356658236675021 19383245667680019896796723 41009380594684431035279 984770902183611232881 107 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 41009380594684431035279 984770902183611232881 18751431609024218509 450283905890997363 157 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 18751431609024218509 450283905890997363 11761376347423 282429536481 92 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 11761376347423 282429536481 317558503557701 7625597484987 67 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 317558503557701 7625597484987 35284397477725 847288609443 67 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 35284397477725 847288609443 694505039674473335 16677181699666569 70 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 694505039674473335 16677181699666569 435611502413 10460353203 70 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 435611502413 10460353203 11761544119583 282429536481 54 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 11761544119583 282429536481 199185031 4782969 48 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 199185031 4782969 273247 6561 40 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1356 : Basin 16567767475 387420489 := by
  have cell0 := extend 273247 6561 2460247 59049 16 (by decide) (by decide) (by decide +kernel) block_1344
  have cell1 := extend 2460247 59049 125 3 18 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 125 3 42 1 2 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 42 1 85 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 85 2 128 3 2 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 128 3 1153 27 5 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1153 27 31139 729 12 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 31139 729 93481 2187 12 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 93481 2187 841457 19683 15 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 841457 19683 7574137 177147 31 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 7574137 177147 280571 6561 24 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 280571 6561 16567767475 387420489 34 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1368 : Basin 280703 6561 := by
  have cell0 := extend 16567767475 387420489 26414479671533449 617673396283947 113 (by decide) (by decide) (by decide +kernel) block_1356
  have cell1 := extend 26414479671533449 617673396283947 7575673 177147 67 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 7575673 177147 713199520489186163 16677181699666569 59 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 713199520489186163 16677181699666569 828940283583664413002644577 19383245667680019896796723 108 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 828940283583664413002644577 19383245667680019896796723 1840941787 43046721 113 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1840941787 43046721 16569000371 387420489 32 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 16569000371 387420489 149125197643 3486784401 50 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 149125197643 3486784401 204563651 4782969 58 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 204563651 4782969 22731115 531441 29 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 22731115 531441 841969 19683 24 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 841969 19683 385 9 31 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 385 9 280703 6561 20 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1380 : Basin 31247 729 := by
  have cell0 := extend 280703 6561 10397 243 15 (by decide) (by decide) (by decide +kernel) block_1368
  have cell1 := extend 10397 243 12084259315103 282429536481 62 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 12084259315103 282429536481 613967125 14348907 67 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 613967125 14348907 16577636663 387420489 32 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 16577636663 387420489 149202924271 3486784401 47 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 149202924271 3486784401 7580549 177147 42 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 7580549 177147 280799 6561 21 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 280799 6561 2527703 59049 16 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2527703 59049 31207 729 39 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 31207 729 280991 6561 20 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 280991 6561 1157 27 15 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1157 27 31247 729 12 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1392 : Basin 149641758295 3486784401 := by
  have cell0 := extend 31247 729 93805 2187 12 (by decide) (by decide) (by decide +kernel) block_1380
  have cell1 := extend 93805 2187 844373 19683 15 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 844373 19683 7600381 177147 31 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 7600381 177147 281543 6561 24 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 281543 6561 16625163103 387420489 34 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 16625163103 387420489 26505986841353293 617673396283947 113 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 26505986841353293 617673396283947 7601917 177147 67 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 7601917 177147 715670214074321951 16677181699666569 59 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 715670214074321951 16677181699666569 831811875534431823357725573 19383245667680019896796723 108 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 831811875534431823357725573 19383245667680019896796723 1847319079 43046721 113 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1847319079 43046721 16626395999 387420489 32 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 16626395999 387420489 149641758295 3486784401 50 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1404 : Basin 208065731 4782969 := by
  have cell0 := extend 149641758295 3486784401 205272239 4782969 58 (by decide) (by decide) (by decide +kernel) block_1392
  have cell1 := extend 205272239 4782969 22809847 531441 29 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 22809847 531441 844885 19683 24 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 844885 19683 7604989 177147 31 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 7604989 177147 616110605 14348907 24 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 616110605 14348907 2535679 59049 32 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2535679 59049 68465381 1594323 50 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 68465381 1594323 3479 81 24 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3479 81 43 1 10 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 43 1 87 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 87 2 624180809 14348907 29 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 624180809 14348907 208065731 4782969 29 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1416 : Basin 45 1 := by
  have cell0 := extend 208065731 4782969 624213577 14348907 29 (by decide) (by decide) (by decide +kernel) block_1404
  have cell1 := extend 624213577 14348907 31715 729 29 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 31715 729 95273 2187 13 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 95273 2187 1177 27 12 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1177 27 131 3 5 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 131 3 44 1 2 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 44 1 89 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 89 2 134 3 2 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 134 3 3623 81 8 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3623 81 97901 2187 12 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 97901 2187 403 9 20 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 403 9 45 1 4 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1428 : Basin 8306005 177147 := by
  have cell0 := extend 45 1 91 2 1 (by decide) (by decide) (by decide +kernel) block_1416
  have cell1 := extend 91 2 1229 27 8 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1229 27 137 3 5 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 137 3 46 1 2 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 46 1 93 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 93 2 140 3 2 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 140 3 421 9 4 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 421 9 1265 27 5 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1265 27 11389 243 15 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 11389 243 74726909 1594323 35 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 74726909 1594323 307535 6561 27 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 307535 6561 8306005 177147 18 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1440 : Basin 224355463 4782969 := by
  have cell0 := extend 8306005 177147 74762237 1594323 23 (by decide) (by decide) (by decide +kernel) block_1428
  have cell1 := extend 74762237 1594323 923117 19683 23 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 923117 19683 3799 81 20 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3799 81 6057022909 129140163 32 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6057022909 129140163 24926863 531441 35 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 24926863 531441 7040085952037404591 150094635296999121 67 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 7040085952037404591 150094635296999121 782235681823277047 16677181699666569 67 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 782235681823277047 16677181699666569 7040156320781582255 150094635296999121 127 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 7040156320781582255 150094635296999121 102581 2187 92 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 102581 2187 2769751 59049 35 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2769751 59049 74783789 1594323 24 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 74783789 1594323 224355463 4782969 24 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1452 : Basin 8182955725560951643869038645 174449211009120179071170507 := by
  have cell0 := extend 224355463 4782969 3219261064086125 68630377364883 77 (by decide) (by decide) (by decide +kernel) block_1440
  have cell1 := extend 3219261064086125 68630377364883 490666536269 10460353203 86 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 490666536269 10460353203 2019207359 43046721 108 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2019207359 43046721 119232201228311 2541865828329 66 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 119232201228311 2541865828329 1073090347925711 22876792454961 129 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1073090347925711 22876792454961 39744089445725 847288609443 81 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 39744089445725 847288609443 28973441675695573 617673396283947 110 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 28973441675695573 617673396283947 46193024508597517553039 984770902183611232881 119 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 46193024508597517553039 984770902183611232881 63364917090775106215 1350851717672992089 184 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 63364917090775106215 1350851717672992089 2727651907751702878218448231 58149737003040059690390169 119 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2727651907751702878218448231 58149737003040059690390169 73646601525436878776393959901 1570042899082081611640534563 119 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 73646601525436878776393959901 1570042899082081611640534563 8182955725560951643869038645 174449211009120179071170507 211 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1464 : Basin 4977420193200119997107748751837871854842777374566607715214833143 106111661199647248543687855752712667991103904330482569981872649 := by
  have cell0 := extend 8182955725560951643869038645 174449211009120179071170507 117416470691443245393597409262716967 2503155504993241601315571986085849 221 (by decide) (by decide) (by decide +kernel) block_1452
  have cell1 := extend 117416470691443245393597409262716967 2503155504993241601315571986085849 3628539320841556713816806945392240562428477735793033022278703623263 77355401014542844188348446843727534965514746256921793516785161121 319 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3628539320841556713816806945392240562428477735793033022278703623263 77355401014542844188348446843727534965514746256921793516785161121 97970561662728161255217251081023928573677500103146366558013732236805 2088595827392656793085408064780643444068898148936888424953199350267 308 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 97970561662728161255217251081023928573677500103146366558013732236805 2088595827392656793085408064780643444068898148936888424953199350267 71420539452129663232627607081605390870993667343389589814874478680214589 1522586358169246802159262479225089070726226750574991661790882326344643 360 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 71420539452129663232627607081605390870993667343389589814874478680214589 1522586358169246802159262479225089070726226750574991661790882326344643 158612241116653224273270483487596088659807156134125711 3381391913522726342930221472392241170198527451848561 430 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 158612241116653224273270483487596088659807156134125711 3381391913522726342930221472392241170198527451848561 6827736890533353534778152982124361239062134098196980611341647 145557834293068928043467566190278008218249525830565939618481 337 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 6827736890533353534778152982124361239062134098196980611341647 145557834293068928043467566190278008218249525830565939618481 403171035649151193531994394282107713010737361440836316116520866599 8595044557171427132038716315969726107279416250769088168531684569 341 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 403171035649151193531994394282107713010737361440836316116520866599 8595044557171427132038716315969726107279416250769088168531684569 4282530510150333953665757136138267385010813476918456085 91297581665113611259115979754590511595360241199911147 314 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4282530510150333953665757136138267385010813476918456085 91297581665113611259115979754590511595360241199911147 468590159345511950229765054681833263191532099708637431707779359768440842077 9989689095948428268966921126195809393034773710522520293009978943147202723 327 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 468590159345511950229765054681833263191532099708637431707779359768440842077 9989689095948428268966921126195809393034773710522520293009978943147202723 20483210671603913448330546085806688989393072070387426305546221 436673502879206784130402698570834024654748577491697818855443 379 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 20483210671603913448330546085806688989393072070387426305546221 436673502879206784130402698570834024654748577491697818855443 758637432281639956434810326353194070763009301523790381062295 16173092699229880893718618465586445357583280647840659957609 341 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 758637432281639956434810326353194070763009301523790381062295 16173092699229880893718618465586445357583280647840659957609 4977420193200119997107748751837871854842777374566607715214833143 106111661199647248543687855752712667991103904330482569981872649 300 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1476 : Basin 2241252205856753661833020976466682700412981866903483556688022925636863164761524725 47780373265559358009192445772039644256794138579444188363337645975725833060824587 := by
  have cell0 := extend 4977420193200119997107748751837871854842777374566607715214833143 106111661199647248543687855752712667991103904330482569981872649 20483210671606105700786542440183994516642146494916910204360685 436673502879206784130402698570834024654748577491697818855443 300 (by decide) (by decide) (by decide +kernel) block_1464
  have cell1 := extend 20483210671606105700786542440183994516642146494916910204360685 436673502879206784130402698570834024654748577491697818855443 2275912296845285244713763704789133133497206975326285126322629 48519278097689642681155855396759336072749841943521979872827 295 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2275912296845285244713763704789133133497206975326285126322629 48519278097689642681155855396759336072749841943521979872827 10885617962530157425621996860828000068811812094822222421412038378781 232066203043628532565045340531182604896544238770765380550355483363 449 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 10885617962530157425621996860828000068811812094822222421412038378781 232066203043628532565045340531182604896544238770765380550355483363 38542774591364155955591079536815174324233645473019094973 821678234986022501332043817791314604358242170799200323 327 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 38542774591364155955591079536815174324233645473019094973 821678234986022501332043817791314604358242170799200323 134390345216485230745188508769424173345989619395189187310382854413 2865014852390475710679572105323242035759805416923029389510561523 280 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 134390345216485230745188508769424173345989619395189187310382854413 2865014852390475710679572105323242035759805416923029389510561523 12847591530462152233596536719985570014168764611508358463 273892744995340833777347939263771534786080723599733441 398 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 12847591530462152233596536719985570014168764611508358463 273892744995340833777347939263771534786080723599733441 3121964741902414496489951076072201192034373042404061008589 66555937033867822607895549241096482953017615834735226163 259 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3121964741902414496489951076072201192034373042404061008589 66555937033867822607895549241096482953017615834735226163 61449632014865424349088685864712484222848287522958226416584647 1310020508637620352391208095712502073964245732475093456566329 479 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 61449632014865424349088685864712484222848287522958226416584647 1310020508637620352391208095712502073964245732475093456566329 403171035649535112461802713530895163909516987767338122353821946663 8595044557171427132038716315969726107279416250769088168531684569 303 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 403171035649535112461802713530895163909516987767338122353821946663 8595044557171427132038716315969726107279416250769088168531684569 1659140064401389841451591812793928332974227223648186608168473085 35370553733215749514562618584237555997034634776827523327290883 322 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1659140064401389841451591812793928332974227223648186608168473085 35370553733215749514562618584237555997034634776827523327290883 44796781738838274008031292367730185276938485775407102258010777007 955004950796825236893190701774414011919935138974343129836853841 300 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 44796781738838274008031292367730185276938485775407102258010777007 955004950796825236893190701774414011919935138974343129836853841 2241252205856753661833020976466682700412981866903483556688022925636863164761524725 47780373265559358009192445772039644256794138579444188363337645975725833060824587 479 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1488 : Basin 156196719781998420836170179782447564518222079385468246836864739834764234015 3329896365316142756322307042065269797678257903507506764336659647715734241 := by
  have cell0 := extend 2241252205856753661833020976466682700412981866903483556688022925636863164761524725 47780373265559358009192445772039644256794138579444188363337645975725833060824587 134390345216520808334800384481543518123890263221469817473728360717 2865014852390475710679572105323242035759805416923029389510561523 427 (by decide) (by decide) (by decide +kernel) block_1476
  have cell1 := extend 134390345216520808334800384481543518123890263221469817473728360717 2865014852390475710679572105323242035759805416923029389510561523 10885617962538341119197200334842201987655056274215516493564093990173 232066203043628532565045340531182604896544238770765380550355483363 303 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 10885617962538341119197200334842201987655056274215516493564093990173 232066203043628532565045340531182604896544238770765380550355483363 20483210671623756785212669825461766320726384218345616715585517 436673502879206784130402698570834024654748577491697818855443 402 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 20483210671623756785212669825461766320726384218345616715585517 436673502879206784130402698570834024654748577491697818855443 553046688133847279207291408899140505398943239027410275050980863 11790184577738583171520872861412518665678211592275841109096961 300 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 553046688133847279207291408899140505398943239027410275050980863 11790184577738583171520872861412518665678211592275841109096961 1209513106948726291260913646118196028685306562884721092038722533749 25785133671514281396116148947909178321838248752307264505595053707 314 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1209513106948726291260913646118196028685306562884721092038722533749 25785133671514281396116148947909178321838248752307264505595053707 14932260579613923306649262629170176163686114374796706416217858533 318334983598941745631063567258138003973311712991447709945617947 303 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 14932260579613923306649262629170176163686114374796706416217858533 318334983598941745631063567258138003973311712991447709945617947 44796781738842518208786101309804648777692693861296183086115579311 955004950796825236893190701774414011919935138974343129836853841 319 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 44796781738842518208786101309804648777692693861296183086115579311 955004950796825236893190701774414011919935138974343129836853841 642784855069949686044933990539789723612531633909139614967016351371652645 13703277223523221219433362313025801636536040755174924956117940937101787 319 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 642784855069949686044933990539789723612531633909139614967016351371652645 13703277223523221219433362313025801636536040755174924956117940937101787 32656853887616221216025570511205589048683541749939723640251965443927 696198609130885597695136021593547814689632716312296141651066450089 319 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 32656853887616221216025570511205589048683541749939723640251965443927 696198609130885597695136021593547814689632716312296141651066450089 403171035649584160456751538632830079572502946225477775449964221223 8595044557171427132038716315969726107279416250769088168531684569 319 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 403171035649584160456751538632830079572502946225477775449964221223 8595044557171427132038716315969726107279416250769088168531684569 214261618356650773891288869594100484146359145716492016087945240180696247 4567759074507740406477787437675267212178680251724974985372646979033929 337 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 214261618356650773891288869594100484146359145716492016087945240180696247 4567759074507740406477787437675267212178680251724974985372646979033929 156196719781998420836170179782447564518222079385468246836864739834764234015 3329896365316142756322307042065269797678257903507506764336659647715734241 319 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1500 : Basin 23806846484072319107889276112331935453396542592919974187472117770137279 507528786056415600719754159741696356908742250191663887263627442114881 := by
  have cell0 := extend 156196719781998420836170179782447564518222079385468246836864739834764234015 3329896365316142756322307042065269797678257903507506764336659647715734241 1191093313532826356903612647120837755667081757611037219451951575993565578160054421583525 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 463 (by decide) (by decide) (by decide +kernel) block_1488
  have cell1 := extend 1191093313532826356903612647120837755667081757611037219451951575993565578160054421583525 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 153817984657839302159499646657597681096636155105990452434640044929363055613659631311678339946671 3279185047850305794305942247355304034928808057449314765118209404186327048164224481412156778321 508 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 153817984657839302159499646657597681096636155105990452434640044929363055613659631311678339946671 3279185047850305794305942247355304034928808057449314765118209404186327048164224481412156778321 4901618574209162033571928041552457712979306227586834776048246939998073934429485518855 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 482 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 4901618574209162033571928041552457712979306227586834776048246939998073934429485518855 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 10719839821795437453693635961757272361220190998195225810856378209905619634128837627227085 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 536 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 10719839821795437453693635961757272361220190998195225810856378209905619634128837627227085 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 27669780319221675171016255043416200632856898285189645658804683026809499467188837 589881151426658740854227725580736348849310352832644300781946246613899173590427 440 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 27669780319221675171016255043416200632856898285189645658804683026809499467188837 589881151426658740854227725580736348849310352832644300781946246613899173590427 1928354565209857357340458288014452097054071261927579151188722440628423279 41109831670569663658300086939077404909608122265524774868353822811305361 482 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1928354565209857357340458288014452097054071261927579151188722440628423279 41109831670569663658300086939077404909608122265524774868353822811305361 83009340957665042529662690895207644623303749597501447387537730544313051514871599 1769643454279976222562683176742209046547931058497932902345838739841697520771281 479 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 83009340957665042529662690895207644623303749597501447387537730544313051514871599 1769643454279976222562683176742209046547931058497932902345838739841697520771281 37955802907025625534468616853262246363388943368392080564537123253226684413037 809164816771822689786320611221860560835816670552324143733808294394923420563 479 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 37955802907025625534468616853262246363388943368392080564537123253226684413037 809164816771822689786320611221860560835816670552324143733808294394923420563 1024806678489691915141661363181925060482894948405187815597750228361805843974015 21847450052839212624230656502990235142567050104912751880812823948662932355201 360 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1024806678489691915141661363181925060482894948405187815597750228361805843974015 21847450052839212624230656502990235142567050104912751880812823948662932355201 747084068618985409634968318067186208671339930321751740659073630947113669872851111 15926791088519786003064148590679881418931379526481396121112548658575277686941529 479 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 747084068618985409634968318067186208671339930321751740659073630947113669872851111 15926791088519786003064148590679881418931379526481396121112548658575277686941529 52065573260666154925294109163070970456249347279711053184450950361001941429 1109965455105380918774102347355089932559419301169168921445553215905244747 427 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 52065573260666154925294109163070970456249347279711053184450950361001941429 1109965455105380918774102347355089932559419301169168921445553215905244747 23806846484072319107889276112331935453396542592919974187472117770137279 507528786056415600719754159741696356908742250191663887263627442114881 479 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1512 : Basin 1191093313532876396964037591066057059428821618870621421470371034716452231864790847485605 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 := by
  have cell0 := extend 23806846484072319107889276112331935453396542592919974187472117770137279 507528786056415600719754159741696356908742250191663887263627442114881 341602226163230779426604769769358310374435274035797289272253316244238533760981 7282483350946404208076885500996745047522350034970917293604274649554310785067 430 (by decide) (by decide) (by decide +kernel) block_1500
  have cell1 := extend 341602226163230779426604769769358310374435274035797289272253316244238533760981 7282483350946404208076885500996745047522350034970917293604274649554310785067 5785063695629576093289674096135720623464813028194035269137623931657379661 123329495011708990974900260817232214728824366796574324605061468433916083 389 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 5785063695629576093289674096135720623464813028194035269137623931657379661 123329495011708990974900260817232214728824366796574324605061468433916083 10885617962538796277575117572599823997629878771668893979947818091805 232066203043628532565045340531182604896544238770765380550355483363 337 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 10885617962538796277575117572599823997629878771668893979947818091805 232066203043628532565045340531182604896544238770765380550355483363 1659140064401588605674268815590804034111476638138859814994317821 35370553733215749514562618584237555997034634776827523327290883 303 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1659140064401588605674268815590804034111476638138859814994317821 35370553733215749514562618584237555997034634776827523327290883 17355191086888831641219707912557552414985053714319488107736208003747257831 369988485035126972924700782451696644186473100389722973815184405301748249 402 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 17355191086888831641219707912557552414985053714319488107736208003747257831 369988485035126972924700782451696644186473100389722973815184405301748249 14932260579614484523277997695890766378661877427476254294314361317 318334983598941745631063567258138003973311712991447709945617947 319 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 14932260579614484523277997695890766378661877427476254294314361317 318334983598941745631063567258138003973311712991447709945617947 4977420193204952889232384802345942173993017598643095404348454391 106111661199647248543687855752712667991103904330482569981872649 300 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 4977420193204952889232384802345942173993017598643095404348454391 106111661199647248543687855752712667991103904330482569981872649 3074420035469203090798372901167362855971105214527728556867556774311382492534397 65542350158517637872691969508970705427701150314738255642438471845988797065603 390 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3074420035469203090798372901167362855971105214527728556867556774311382492534397 65542350158517637872691969508970705427701150314738255642438471845988797065603 544624286023262968843218844367908049029637234502859342790188893454000652032439890831 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 438 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 544624286023262968843218844367908049029637234502859342790188893454000652032439890831 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 60513809558140335862568019852131959818185267615791187784941970948349512693295598807 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 376 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 60513809558140335862568019852131959818185267615791187784941970948349512693295598807 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 10719839821795887130964572124998431139035019384105963836362365093543330556381567304215501 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 479 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 10719839821795887130964572124998431139035019384105963836362365093543330556381567304215501 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 1191093313532876396964037591066057059428821618870621421470371034716452231864790847485605 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 479 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1524 : Basin 397031104510958891011297154229536185606352036650546506504909973843971479455253266485815 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 := by
  have cell0 := extend 1191093313532876396964037591066057059428821618870621421470371034716452231864790847485605 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 10719839821795888014388104514190595930683769755565221750104313531352809617184667950525389 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 379 (by decide) (by decide) (by decide +kernel) block_1512
  have cell1 := extend 10719839821795888014388104514190595930683769755565221750104313531352809617184667950525389 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 632995821637225391856320361596388111394269220504387963553605100838025363359187194172507232341 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 427 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 632995821637225391856320361596388111394269220504387963553605100838025363359187194172507232341 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 210998607212408468776777172086970846446880782196792148404117728014365289430461731720549479111 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 406 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 210998607212408468776777172086970846446880782196792148404117728014365289430461731720549479111 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 5696962394735028671446994801012737282012154245399376488569926739592933319554664757443977140989 121451298068529844233553416568714964256622520646270917226600348303197298080156462274524325123 487 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 5696962394735028671446994801012737282012154245399376488569926739592933319554664757443977140989 121451298068529844233553416568714964256622520646270917226600348303197298080156462274524325123 1384361861920611979203997017326979483580335922535590903462570602947701456755372272881851927813671 29512665430652752148753480226197736314359272517043832886063884637676943433478020332709411004889 482 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1384361861920611979203997017326979483580335922535590903462570602947701456755372272881851927813671 29512665430652752148753480226197736314359272517043832886063884637676943433478020332709411004889 632995821637225420804342670925436967287015472676364926871101267248166373223583196150789642325 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 487 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 632995821637225420804342670925436967287015472676364926871101267248166373223583196150789642325 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 289435675188488990523255340110220726794841789343609113872687640351477524636835645005143711 6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681 406 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 289435675188488990523255340110220726794841789343609113872687640351477524636835645005143711 6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681 44114567167884315088591819989447320680922793159371431877337577386764337572784386232383 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 419 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 44114567167884315088591819989447320680922793159371431877337577386764337572784386232383 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 1898987464911676285943400295757864482658707230501199628571157860487996136102329275523365554431 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 376 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1898987464911676285943400295757864482658707230501199628571157860487996136102329275523365554431 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 2604921076696401113424378877785899108975066890772598851826518289893067417970918256675623831 55533286725436600015342211508328744516059680222346098411797141428073753123071084716289129 376 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2604921076696401113424378877785899108975066890772598851826518289893067417970918256675623831 55533286725436600015342211508328744516059680222346098411797141428073753123071084716289129 70332869070802834585586715532883159675568407952731569517674769828697353076526668239348469997 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 376 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 70332869070802834585586715532883159675568407952731569517674769828697353076526668239348469997 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 397031104510958891011297154229536185606352036650546506504909973843971479455253266485815 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 427 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1536 : Basin 37955802907027373609691175570402504451046883595564446915750110429153049572461 809164816771822689786320611221860560835816670552324143733808294394923420563 := by
  have cell0 := extend 397031104510958891011297154229536185606352036650546506504909973843971479455253266485815 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 468590159346015073463913221806497876106766804754533423536613593380662912861 9989689095948428268966921126195809393034773710522520293009978943147202723 428 (by decide) (by decide) (by decide +kernel) block_1524
  have cell1 := extend 468590159346015073463913221806497876106766804754533423536613593380662912861 9989689095948428268966921126195809393034773710522520293009978943147202723 83009340957668542831130679789727458937803076982889159435869059168168177354874671 1769643454279976222562683176742209046547931058497932902345838739841697520771281 428 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 83009340957668542831130679789727458937803076982889159435869059168168177354874671 1769643454279976222562683176742209046547931058497932902345838739841697520771281 3074420035469205777598782902199103562131723608951599973990962379141003116435069 65542350158517637872691969508970705427701150314738255642438471845988797065603 417 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3074420035469205777598782902199103562131723608951599973990962379141003116435069 65542350158517637872691969508970705427701150314738255642438471845988797065603 60513809558140400173244135940894468861650723151478155488299814427789506526273588439 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 376 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 60513809558140400173244135940894468861650723151478155488299814427789506526273588439 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 4217311434114142088927396032219583052809270607441210900641497471597307421253 89907201863535854420702290135762284537312963394702682637089810488324824507 479 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4217311434114142088927396032219583052809270607441210900641497471597307421253 89907201863535854420702290135762284537312963394702682637089810488324824507 4901618574209376979228573431991340369557165073733669824782198794971044529402974031879 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 544 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 4901618574209376979228573431991340369557165073733669824782198794971044529402974031879 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 132343701503653206046156869826021339717066906098910895073555256145764422943977194057917 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 482 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 132343701503653206046156869826021339717066906098910895073555256145764422943977194057917 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 747084068619018343500057939528675857377609012568384256188219475467371264520755367 15926791088519786003064148590679881418931379526481396121112548658575277686941529 417 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 747084068619018343500057939528675857377609012568384256188219475467371264520755367 15926791088519786003064148590679881418931379526481396121112548658575277686941529 113867408721082042089109358020684011796998126069725817159303635930610218949959 2427494450315468069358961833665581682507450011656972431201424883184770261689 428 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 113867408721082042089109358020684011796998126069725817159303635930610218949959 2427494450315468069358961833665581682507450011656972431201424883184770261689 52065573260668520044661942310752602007651016213015105082178597352610912693 1109965455105380918774102347355089932559419301169168921445553215905244747 395 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 52065573260668520044661942310752602007651016213015105082178597352610912693 1109965455105380918774102347355089932559419301169168921445553215905244747 632995821637227864131618093999692250128265776903460867218273314166425824054371714645390858325 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 428 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 632995821637227864131618093999692250128265776903460867218273314166425824054371714645390858325 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 37955802907027373609691175570402504451046883595564446915750110429153049572461 809164816771822689786320611221860560835816670552324143733808294394923420563 387 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1548 : Basin 758637432282486537324036945868893049700075578623280409614487 16173092699229880893718618465586445357583280647840659957609 := by
  have cell0 := extend 37955802907027373609691175570402504451046883595564446915750110429153049572461 809164816771822689786320611221860560835816670552324143733808294394923420563 1024806678489740732966219061606909775147448414430745049461118615166995687065471 21847450052839212624230656502990235142567050104912751880812823948662932355201 390 (by decide) (by decide) (by decide +kernel) block_1536
  have cell1 := extend 1024806678489740732966219061606909775147448414430745049461118615166995687065471 21847450052839212624230656502990235142567050104912751880812823948662932355201 44114567167884571618908435037513707728979030053216757705983601557195885367627077275711 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 428 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 44114567167884571618908435037513707728979030053216757705983601557195885367627077275711 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 8944475354191437077723866727288983212877618171286365763946598130409379367355350558001496742445170434929099453172422020759 190683748116796615589766511371277507701260426349148337437043654910886245033973163156381027646240890976422037778530726249 487 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 8944475354191437077723866727288983212877618171286365763946598130409379367355350558001496742445170434929099453172422020759 190683748116796615589766511371277507701260426349148337437043654910886245033973163156381027646240890976422037778530726249 204620906296351298096976066926755932745958912661761393874208861173666178119773242530812493676027924191085244436021497659030472555869159 4362232530202016608116950834542112097947919092693930724927937537010941445214953914012056524999571163723685861999536219765430952971289 563 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 204620906296351298096976066926755932745958912661761393874208861173666178119773242530812493676027924191085244436021497659030472555869159 4362232530202016608116950834542112097947919092693930724927937537010941445214953914012056524999571163723685861999536219765430952971289 97970561662853736111039428644993035039073230307621151158951453994501 2088595827392656793085408064780643444068898148936888424953199350267 669 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 97970561662853736111039428644993035039073230307621151158951453994501 2088595827392656793085408064780643444068898148936888424953199350267 1209513106948823381737684812660858135876113570998282874949417515381 25785133671514281396116148947909178321838248752307264505595053707 319 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1209513106948823381737684812660858135876113570998282874949417515381 25785133671514281396116148947909178321838248752307264505595053707 61449632014877116362187333088058113701510017787115473876928455 1310020508637620352391208095712502073964245732475093456566329 319 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 61449632014877116362187333088058113701510017787115473876928455 1310020508637620352391208095712502073964245732475093456566329 403171035649611823759742937963265838919016600030473822941137670951 8595044557171427132038716315969726107279416250769088168531684569 303 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 403171035649611823759742937963265838919016600030473822941137670951 8595044557171427132038716315969726107279416250769088168531684569 28097682677127439459180383524174043872187155362182080063797 599003433304810403471059943169868346577158542512617035467 322 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 28097682677127439459180383524174043872187155362182080063797 599003433304810403471059943169868346577158542512617035467 468590159346034860722842744675448157756946475333999625695317650789782103901 9989689095948428268966921126195809393034773710522520293009978943147202723 327 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 468590159346034860722842744675448157756946475333999625695317650789782103901 9989689095948428268966921126195809393034773710522520293009978943147202723 20483210671626771132339664812730561420693861552073657076455405 436673502879206784130402698570834024654748577491697818855443 379 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 20483210671626771132339664812730561420693861552073657076455405 436673502879206784130402698570834024654748577491697818855443 758637432282486537324036945868893049700075578623280409614487 16173092699229880893718618465586445357583280647840659957609 341 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1560 : Basin 46193024688917424508303 984770902183611232881 := by
  have cell0 := extend 758637432282486537324036945868893049700075578623280409614487 16173092699229880893718618465586445357583280647840659957609 4977420193205674414321964602480372855648869218616361792545764855 106111661199647248543687855752712667991103904330482569981872649 300 (by decide) (by decide) (by decide +kernel) block_1548
  have cell1 := extend 4977420193205674414321964602480372855648869218616361792545764855 106111661199647248543687855752712667991103904330482569981872649 20483210671628963384795661167107866947942935976603140975269869 436673502879206784130402698570834024654748577491697818855443 300 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 20483210671628963384795661167107866947942935976603140975269869 436673502879206784130402698570834024654748577491697818855443 3170244708673803328905588566792182813 67585198634817523235520443624317923 295 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3170244708673803328905588566792182813 67585198634817523235520443624317923 352249412079165439459250744486975605 7509466514979724803946715958257547 272 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 352249412079165439459250744486975605 7509466514979724803946715958257547 17896124172110784208376222506183 381520424476945831628649898809 218 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 17896124172110784208376222506183 381520424476945831628649898809 1056748236247451066923641445571397983 22528399544939174411840147874772641 183 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1056748236247451066923641445571397983 22528399544939174411840147874772641 73646601534660250813248735709 1570042899082081611640534563 203 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 73646601534660250813248735709 1570042899082081611640534563 24548867181294540950034503839 523347633027360537213511521 131 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 24548867181294540950034503839 523347633027360537213511521 415737221320647518353927 8862938119652501095929 234 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 415737221320647518353927 8862938119652501095929 101024144839464142115820709 2153693963075557766310747 211 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 101024144839464142115820709 2153693963075557766310747 1710852763649951123357 36472996377170786403 129 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1710852763649951123357 36472996377170786403 46193024688917424508303 984770902183611232881 102 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1572 : Basin 7040548019411138863 150094635296999121 := by
  have cell0 := extend 46193024688917424508303 984770902183611232881 138579074629702226946221 2954312706550833698643 119 (by decide) (by decide) (by decide +kernel) block_1560
  have cell1 := extend 138579074629702226946221 2954312706550833698643 1247211672793219949358613 26588814358957503287787 165 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1247211672793219949358613 26588814358957503287787 39138823865619291826954422404388877 834385168331080533771857328695283 219 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 39138823865619291826954422404388877 834385168331080533771857328695283 5965374770876480616189910687469 127173474825648610542883299603 165 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 5965374770876480616189910687469 127173474825648610542883299603 782282933833715063 16677181699666569 131 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 782282933833715063 16677181699666569 21121639350949260173 450283905890997363 121 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 21121639350949260173 450283905890997363 303072442280504576355958255 6461081889226673298932241 104 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 303072442280504576355958255 6461081889226673298932241 2346848938940098661 50031545098999707 94 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2346848938940098661 50031545098999707 86920333617021311 1853020188851841 100 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 86920333617021311 1853020188851841 782283036912930167 16677181699666569 99 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 782283036912930167 16677181699666569 260761035210802301 5559060566555523 110 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 260761035210802301 5559060566555523 7040548019411138863 150094635296999121 100 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1584 : Basin 85596629998392643267991859680949270287 1824800363140073127359051977856583921 := by
  have cell0 := extend 7040548019411138863 150094635296999121 570284396719127828447 12157665459056928801 121 (by decide) (by decide) (by decide +kernel) block_1572
  have cell1 := extend 570284396719127828447 12157665459056928801 21121644607989230477 450283905890997363 135 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 21121644607989230477 450283905890997363 5132559647437964400343 109418989131512359209 219 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5132559647437964400343 109418989131512359209 39138833939748446281678958912477197 834385168331080533771857328695283 161 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 39138833939748446281678958912477197 834385168331080533771857328695283 220939863165483019460553448855 4710128697246244834921603689 205 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 220939863165483019460553448855 4710128697246244834921603689 303072514756813086185324015 6461081889226673298932241 184 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 303072514756813086185324015 6461081889226673298932241 4348759332243424580670637993464037 92709463147897837085761925410587 216 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 4348759332243424580670637993464037 92709463147897837085761925410587 101024171681681154112345253 2153693963075557766310747 165 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 101024171681681154112345253 2153693963075557766310747 2727652636846543041791880551 58149737003040059690390169 165 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2727652636846543041791880551 58149737003040059690390169 561599489371478021889932129512627310843759 11972515182562019788602740026717047105681 262 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 561599489371478021889932129512627310843759 11972515182562019788602740026717047105681 53688386855676027768072254953045 1144561273430837494885949696427 196 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 53688386855676027768072254953045 1144561273430837494885949696427 85596629998392643267991859680949270287 1824800363140073127359051977856583921 188 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1596 : Basin 483195481824234713348735261165821 10301051460877537453973547267843 := by
  have cell0 := extend 85596629998392643267991859680949270287 1824800363140073127359051977856583921 4348759335432539777768463426752741 92709463147897837085761925410587 245 (by decide) (by decide) (by decide +kernel) block_1584
  have cell1 := extend 4348759335432539777768463426752741 92709463147897837085761925410587 161065160576472816269956055286527 3433683820292512484657849089281 275 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 161065160576472816269956055286527 3433683820292512484657849089281 39138834020215120615119671500609549 834385168331080533771857328695283 264 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 39138834020215120615119671500609549 834385168331080533771857328695283 1056748518548226108247460388865870175 22528399544939174411840147874772641 218 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1056748518548226108247460388865870175 22528399544939174411840147874772641 15163186215200661987564090162227557830178997 323257909929174534292273980721360271853387 260 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 15163186215200661987564090162227557830178997 323257909929174534292273980721360271853387 117416502063063213484588272851240999 2503155504993241601315571986085849 211 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 117416502063063213484588272851240999 2503155504993241601315571986085849 483195481748307914741346746714365 10301051460877537453973547267843 264 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 483195481748307914741346746714365 10301051460877537453973547267843 24548873736230573394554312863 523347633027360537213511521 184 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 24548873736230573394554312863 523347633027360537213511521 4348759336115880965234960056815845 92709463147897837085761925410587 161 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4348759336115880965234960056815845 92709463147897837085761925410587 1056748518691875110207085473077430623 22528399544939174411840147874772641 218 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1056748518691875110207085473077430623 22528399544939174411840147874772641 117416502081173415159417067407558695 2503155504993241601315571986085849 205 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 117416502081173415159417067407558695 2503155504993241601315571986085849 483195481824234713348735261165821 10301051460877537453973547267843 295 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1608 : Basin 303072517643057497376390639 6461081889226673298932241 := by
  have cell0 := extend 483195481824234713348735261165821 10301051460877537453973547267843 256789890056217797828114598590071858477 5474401089420219382077155933569751763 203 (by decide) (by decide) (by decide +kernel) block_1596
  have cell1 := extend 256789890056217797828114598590071858477 5474401089420219382077155933569751763 13046278009858800170223166638830255 278128389443693511257285776231761 188 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13046278009858800170223166638830255 278128389443693511257285776231761 28532210007711102773910279456785333509 608266787713357709119683992618861307 203 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 28532210007711102773910279456785333509 608266787713357709119683992618861307 303072515333273838488747503 6461081889226673298932241 161 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 303072515333273838488747503 6461081889226673298932241 46193036967679167958415 984770902183611232881 216 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 46193036967679167958415 984770902183611232881 24548873771122211507607230623 523347633027360537213511521 135 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 24548873771122211507607230623 523347633027360537213511521 483195484631718312017900733417725 10301051460877537453973547267843 165 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 483195484631718312017900733417725 10301051460877537453973547267843 415737334960912325310983 8862938119652501095929 165 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 415737334960912325310983 8862938119652501095929 15397679083051381556357 328256967394537077627 119 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 15397679083051381556357 328256967394537077627 24548873912946756222991784095 523347633027360537213511521 165 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 24548873912946756222991784095 523347633027360537213511521 662819595797136370610454583493 14130386091738734504764811067 131 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 662819595797136370610454583493 14130386091738734504764811067 303072517643057497376390639 6461081889226673298932241 211 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1620 : Basin 24548875777894835553198725279 523347633027360537213511521 := by
  have cell0 := extend 303072517643057497376390639 6461081889226673298932241 11224908071529180501040829 239299329230617529590083 131 (by decide) (by decide) (by decide +kernel) block_1608
  have cell1 := extend 11224908071529180501040829 239299329230617529590083 101024172787877812585223333 2153693963075557766310747 196 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 101024172787877812585223333 2153693963075557766310747 415737336649762185574919 8862938119652501095929 162 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 415737336649762185574919 8862938119652501095929 3741636038855058924915263 79766443076872509863361 135 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3741636038855058924915263 79766443076872509863361 46193037530629121379727 984770902183611232881 262 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 46193037530629121379727 984770902183611232881 24548874070296897703782701215 523347633027360537213511521 135 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 24548874070296897703782701215 523347633027360537213511521 63364934923479319207 1350851717672992089 165 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 63364934923479319207 1350851717672992089 190094806969461213173 4052555153018976267 121 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 190094806969461213173 4052555153018976267 1073090750578895 22876792454961 219 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1073090750578895 22876792454961 909217615937810480130456013 19383245667680019896796723 116 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 909217615937810480130456013 19383245667680019896796723 1988458926203565472634983713359 42391158275216203514294433201 131 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1988458926203565472634983713359 42391158275216203514294433201 24548875777894835553198725279 523347633027360537213511521 170 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1632 : Basin 3219288658805357 68630377364883 := by
  have cell0 := extend 24548875777894835553198725279 523347633027360537213511521 17896130475141900498369387224263 381520424476945831628649898809 170 (by decide) (by decide) (by decide +kernel) block_1620
  have cell1 := extend 17896130475141900498369387224263 381520424476945831628649898809 53688392029888611302422749025877 1144561273430837494885949696427 116 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 53688392029888611302422749025877 1144561273430837494885949696427 85596638993306885706898038196418869007 1824800363140073127359051977856583921 170 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 85596638993306885706898038196418869007 1824800363140073127359051977856583921 33674727882640689909242935 717897987691852588770249 170 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 33674727882640689909242935 717897987691852588770249 54518664229 1162261467 110 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 54518664229 1162261467 570284763525010069471 12157665459056928801 81 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 570284763525010069471 12157665459056928801 9657823026743111 205891132094649 78 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 9657823026743111 205891132094649 63365081125907759783 1350851717672992089 73 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 63365081125907759783 1350851717672992089 3170253082460454856283551046697851933 67585198634817523235520443624317923 175 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3170253082460454856283551046697851933 67585198634817523235520443624317923 662821169639931033824989206725 14130386091738734504764811067 143 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 662821169639931033824989206725 14130386091738734504764811067 357697785430085 7625597484987 138 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 357697785430085 7625597484987 3219288658805357 68630377364883 77 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1644 : Basin 101025239900052682140701861 2153693963075557766310747 := by
  have cell0 := extend 3219288658805357 68630377364883 163557041263 3486784401 58 (by decide) (by decide) (by decide +kernel) block_1632
  have cell1 := extend 163557041263 3486784401 673074581 14348907 85 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 673074581 14348907 18173030071 387420489 54 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 18173030071 387420489 490671942989 10460353203 81 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 490671942989 10460353203 13248143509279 282429536481 80 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 13248143509279 282429536481 1472016877543 31381059609 70 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1472016877543 31381059609 260763377862001789 5559060566555523 112 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 260763377862001789 5559060566555523 4416054826933 94143178827 81 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4416054826933 94143178827 39744501831005 847288609443 66 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 39744501831005 847288609443 54519221285 1162261467 81 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 54519221285 1162261467 9657916518664007 205891132094649 81 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 9657916518664007 205891132094649 101025239900052682140701861 2153693963075557766310747 112 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1656 : Basin 73647796672582165908722813405 1570042899082081611640534563 := by
  have cell0 := extend 101025239900052682140701861 2153693963075557766310747 260763814723404925 5559060566555523 112 (by decide) (by decide) (by decide +kernel) block_1644
  have cell1 := extend 260763814723404925 5559060566555523 1472019498983 31381059609 81 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1472019498983 31381059609 163558188143 3486784401 54 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 163558188143 3486784401 2019240127 43046721 58 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2019240127 43046721 119234136145943 2541865828329 66 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 119234136145943 2541865828329 1073107762184399 22876792454961 129 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1073107762184399 22876792454961 39744734418269 847288609443 81 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 39744734418269 847288609443 28973911860680149 617673396283947 110 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 28973911860680149 617673396283947 46193774135332681715087 984770902183611232881 119 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 46193774135332681715087 984770902183611232881 63365945385336373927 1350851717672992089 184 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 63365945385336373927 1350851717672992089 2727696172460787586823220583 58149737003040059690390169 119 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2727696172460787586823220583 58149737003040059690390169 73647796672582165908722813405 1570042899082081611640534563 119 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1668 : Basin 758649743553886880067788674963994887313972086562406178134167 16173092699229880893718618465586445357583280647840659957609 := by
  have cell0 := extend 73647796672582165908722813405 1570042899082081611640534563 8183088519688205769683355701 174449211009120179071170507 211 (by decide) (by decide) (by decide +kernel) block_1656
  have cell1 := extend 8183088519688205769683355701 174449211009120179071170507 117418376142025361010273343967774759 2503155504993241601315571986085849 221 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 117418376142025361010273343967774759 2503155504993241601315571986085849 3628598205275064309898709764468893933166419656786396182583758171231 77355401014542844188348446843727534965514746256921793516785161121 319 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3628598205275064309898709764468893933166419656786396182583758171231 77355401014542844188348446843727534965514746256921793516785161121 97972151542432866349428627196093569583601931969967171886250205031941 2088595827392656793085408064780643444068898148936888424953199350267 308 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 97972151542432866349428627196093569583601931969967171886250205031941 2088595827392656793085408064780643444068898148936888424953199350267 71421698474434393246307700269491159167228578174301956899158867347868733 1522586358169246802159262479225089070726226750574991661790882326344643 360 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 71421698474434393246307700269491159167228578174301956899158867347868733 1522586358169246802159262479225089070726226750574991661790882326344643 158614815097845016156717427971409556100420462437933199 3381391913522726342930221472392241170198527451848561 430 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 158614815097845016156717427971409556100420462437933199 3381391913522726342930221472392241170198527451848561 6827847691983575847474958119621568588020799163544522784988495 145557834293068928043467566190278008218249525830565939618481 337 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 6827847691983575847474958119621568588020799163544522784988495 145557834293068928043467566190278008218249525830565939618481 403177578363985370874428040846180309759397574884543333928193594151 8595044557171427132038716315969726107279416250769088168531684569 341 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 403177578363985370874428040846180309759397574884543333928193594151 8595044557171427132038716315969726107279416250769088168531684569 4282600007642512334518824637201231005907372747121258261 91297581665113611259115979754590511595360241199911147 314 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4282600007642512334518824637201231005907372747121258261 91297581665113611259115979754590511595360241199911147 468597763690853283849520146087551788983129349670253472147769233816919680861 9989689095948428268966921126195809393034773710522520293009978943147202723 327 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 468597763690853283849520146087551788983129349670253472147769233816919680861 9989689095948428268966921126195809393034773710522520293009978943147202723 20483543075954580386420961498298311036269067266430052826486765 436673502879206784130402698570834024654748577491697818855443 379 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 20483543075954580386420961498298311036269067266430052826486765 436673502879206784130402698570834024654748577491697818855443 758649743553886880067788674963994887313972086562406178134167 16173092699229880893718618465586445357583280647840659957609 341 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1680 : Basin 44797508707153182601635030874849362693456287269152326459307746735 955004950796825236893190701774414011919935138974343129836853841 := by
  have cell0 := extend 758649743553886880067788674963994887313972086562406178134167 16173092699229880893718618465586445357583280647840659957609 4977500967457332063063719697073336012233644207204965959803385335 106111661199647248543687855752712667991103904330482569981872649 300 (by decide) (by decide) (by decide +kernel) block_1668
  have cell1 := extend 4977500967457332063063719697073336012233644207204965959803385335 106111661199647248543687855752712667991103904330482569981872649 20483543075956772638876957852675616563518141690959536725301229 436673502879206784130402698570834024654748577491697818855443 300 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 20483543075956772638876957852675616563518141690959536725301229 436673502879206784130402698570834024654748577491697818855443 2275949230662026015612698750621535583150095330442132517538245 48519278097689642681155855396759336072749841943521979872827 295 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2275949230662026015612698750621535583150095330442132517538245 48519278097689642681155855396759336072749841943521979872827 10885794615830680213867705318057960181025637857802311902327202022685 232066203043628532565045340531182604896544238770765380550355483363 449 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 10885794615830680213867705318057960181025637857802311902327202022685 232066203043628532565045340531182604896544238770765380550355483363 38543400068793761383268687046381846912302678904844314557 821678234986022501332043817791314604358242170799200323 327 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 38543400068793761383268687046381846912302678904844314557 821678234986022501332043817791314604358242170799200323 134392526121429956525999724290781705595543023876424859914273763597 2865014852390475710679572105323242035759805416923029389510561523 280 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 134392526121429956525999724290781705595543023876424859914273763597 2865014852390475710679572105323242035759805416923029389510561523 12847800022938687376155739223174460876858442422116764991 273892744995340833777347939263771534786080723599733441 398 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 12847800022938687376155739223174460876858442422116764991 273892744995340833777347939263771534786080723599733441 3122015405574212536131837284347101671667964750381903794893 66555937033867822607895549241096482953017615834735226163 259 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3122015405574212536131837284347101671667964750381903794893 66555937033867822607895549241096482953017615834735226163 61450629227917425163359932102187350363476273111086105979406279 1310020508637620352391208095712502073964245732475093456566329 479 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 61450629227917425163359932102187350363476273111086105979406279 1310020508637620352391208095712502073964245732475093456566329 403177578364369289804236360094967760658177201211045140165494674215 8595044557171427132038716315969726107279416250769088168531684569 303 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 403177578364369289804236360094967760658177201211045140165494674215 8595044557171427132038716315969726107279416250769088168531684569 1659166989153793863436915461205749718771182834527639356364657149 35370553733215749514562618584237555997034634776827523327290883 322 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1659166989153793863436915461205749718771182834527639356364657149 35370553733215749514562618584237555997034634776827523327290883 44797508707153182601635030874849362693456287269152326459307746735 955004950796825236893190701774414011919935138974343129836853841 300 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1692 : Basin 214265095423564963932329149157757789035063878209229117340798406183658679 4567759074507740406477787437675267212178680251724974985372646979033929 := by
  have cell0 := extend 44797508707153182601635030874849362693456287269152326459307746735 955004950796825236893190701774414011919935138974343129836853841 2241288577204786554954967366252400831999891973955144268015240853524641947821394421 47780373265559358009192445772039644256794138579444188363337645975725833060824587 479 (by decide) (by decide) (by decide +kernel) block_1680
  have cell1 := extend 2241288577204786554954967366252400831999891973955144268015240853524641947821394421 47780373265559358009192445772039644256794138579444188363337645975725833060824587 134392526121465534115611600002901050373443667702705490077619269901 2865014852390475710679572105323242035759805416923029389510561523 427 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 134392526121465534115611600002901050373443667702705490077619269901 2865014852390475710679572105323242035759805416923029389510561523 10885794615838863907442908792072162099868882037195605974479257634077 232066203043628532565045340531182604896544238770765380550355483363 303 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 10885794615838863907442908792072162099868882037195605974479257634077 232066203043628532565045340531182604896544238770765380550355483363 20483543075974423723303085237953388367602379414388243236526061 436673502879206784130402698570834024654748577491697818855443 402 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 20483543075974423723303085237953388367602379414388243236526061 436673502879206784130402698570834024654748577491697818855443 553055663051315286535732625036414300664595109320561191116375551 11790184577738583171520872861412518665678211592275841109096961 300 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 553055663051315286535732625036414300664595109320561191116375551 11790184577738583171520872861412518665678211592275841109096961 1209532735093228823288214585810413818931287203215842145473740716405 25785133671514281396116148947909178321838248752307264505595053707 314 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1209532735093228823288214585810413818931287203215842145473740716405 25785133671514281396116148947909178321838248752307264505595053707 14932502902385559504517175464876568635858714872711781149983515109 318334983598941745631063567258138003973311712991447709945617947 303 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 14932502902385559504517175464876568635858714872711781149983515109 318334983598941745631063567258138003973311712991447709945617947 44797508707157426802389839816923826194210495355041407287412549039 955004950796825236893190701774414011919935138974343129836853841 319 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 44797508707157426802389839816923826194210495355041407287412549039 955004950796825236893190701774414011919935138974343129836853841 642795286270692256168054829230761638278645831387350918725575849380539941 13703277223523221219433362313025801636536040755174924956117940937101787 319 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 642795286270692256168054829230761638278645831387350918725575849380539941 13703277223523221219433362313025801636536040755174924956117940937101787 32657383847517789580762695882895469385325019038879992082997456375639 696198609130885597695136021593547814689632716312296141651066450089 319 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 32657383847517789580762695882895469385325019038879992082997456375639 696198609130885597695136021593547814689632716312296141651066450089 403177578364418337799185185196902676321163159669184793261636948775 8595044557171427132038716315969726107279416250769088168531684569 319 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 403177578364418337799185185196902676321163159669184793261636948775 8595044557171427132038716315969726107279416250769088168531684569 214265095423564963932329149157757789035063878209229117340798406183658679 4567759074507740406477787437675267212178680251724974985372646979033929 337 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1704 : Basin 52066418187926303105266897097039695544204597275446168788894269699721812405 1109965455105380918774102347355089932559419301169168921445553215905244747 := by
  have cell0 := extend 214265095423564963932329149157757789035063878209229117340798406183658679 4567759074507740406477787437675267212178680251724974985372646979033929 156199254563778865376088543584353739782087829372673593650194697850923846943 3329896365316142756322307042065269797678257903507506764336659647715734241 319 (by decide) (by decide) (by decide +kernel) block_1692
  have cell1 := extend 156199254563778865376088543584353739782087829372673593650194697850923846943 3329896365316142756322307042065269797678257903507506764336659647715734241 1191112642758396305657232958454949585235760851812678839540399598808174622408174632695461 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 463 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1191112642758396305657232958454949585235760851812678839540399598808174622408174632695461 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 153820480837180069109443820503395630227363593025882806120446297012669386369136087818268166232239 3279185047850305794305942247355304034928808057449314765118209404186327048164224481412156778321 508 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 153820480837180069109443820503395630227363593025882806120446297012669386369136087818268166232239 3279185047850305794305942247355304034928808057449314765118209404186327048164224481412156778321 4901698118347309970829624796013823266759878631708816751720872548288646132981420544007 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 482 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 4901698118347309970829624796013823266759878631708816751720872548288646132981420544007 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 10720013784825566992476218763764278827338302846010000391652410415237101032361919527234509 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 536 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 10720013784825566992476218763764278827338302846010000391652410415237101032361919527234509 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 27670229348209735579929173435832473862324924298173111230745645099498126418545253 589881151426658740854227725580736348849310352832644300781946246613899173590427 440 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 27670229348209735579929173435832473862324924298173111230745645099498126418545253 589881151426658740854227725580736348849310352832644300781946246613899173590427 1928385858812085067709820804087367841052413854362213062464400934655085167 41109831670569663658300086939077404909608122265524774868353822811305361 482 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1928385858812085067709820804087367841052413854362213062464400934655085167 41109831670569663658300086939077404909608122265524774868353822811305361 83010688044629223756401446072456464311707827636451844103360616762378932368940847 1769643454279976222562683176742209046547931058497932902345838739841697520771281 479 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 83010688044629223756401446072456464311707827636451844103360616762378932368940847 1769643454279976222562683176742209046547931058497932902345838739841697520771281 37956418858998273557668779257125446952508320615282979840176303051153470354541 809164816771822689786320611221860560835816670552324143733808294394923420563 479 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 37956418858998273557668779257125446952508320615282979840176303051153470354541 809164816771822689786320611221860560835816670552324143733808294394923420563 1024823309192953411768065748086231476389118134071242096040008082905829064394623 21847450052839212624230656502990235142567050104912751880812823948662932355201 360 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1024823309192953411768065748086231476389118134071242096040008082905829064394623 21847450052839212624230656502990235142567050104912751880812823948662932355201 747096192401663040675617114662425585866976632672305311101479606909706597559474343 15926791088519786003064148590679881418931379526481396121112548658575277686941529 479 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 747096192401663040675617114662425585866976632672305311101479606909706597559474343 15926791088519786003064148590679881418931379526481396121112548658575277686941529 52066418187926303105266897097039695544204597275446168788894269699721812405 1109965455105380918774102347355089932559419301169168921445553215905244747 427 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1716 : Basin 10720013784826016669747154927005437605153131231920738417158397298874811954614649204222925 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 := by
  have cell0 := extend 52066418187926303105266897097039695544204597275446168788894269699721812405 1109965455105380918774102347355089932559419301169168921445553215905244747 23807232824840562445782640508293858218808179536557429882233580659355327 507528786056415600719754159741696356908742250191663887263627442114881 479 (by decide) (by decide) (by decide +kernel) block_1704
  have cell1 := extend 23807232824840562445782640508293858218808179536557429882233580659355327 507528786056415600719754159741696356908742250191663887263627442114881 341607769730984611635406231404127115676509669257815382753005934425579607234517 7282483350946404208076885500996745047522350034970917293604274649554310785067 430 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 341607769730984611635406231404127115676509669257815382753005934425579607234517 7282483350946404208076885500996745047522350034970917293604274649554310785067 5785157576436259224397761644354467855459840805497937002964659413737365325 123329495011708990974900260817232214728824366796574324605061468433916083 389 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5785157576436259224397761644354467855459840805497937002964659413737365325 123329495011708990974900260817232214728824366796574324605061468433916083 10885794615839319065820826029829784109843704534648983460862981735709 232066203043628532565045340531182604896544238770765380550355483363 337 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 10885794615839319065820826029829784109843704534648983460862981735709 232066203043628532565045340531182604896544238770765380550355483363 1659166989153992627659592464002625419908432249018312563190501885 35370553733215749514562618584237555997034634776827523327290883 303 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1659166989153992627659592464002625419908432249018312563190501885 35370553733215749514562618584237555997034634776827523327290883 17355472729308881034543970557213794110970137046231193309217314449987214823 369988485035126972924700782451696644186473100389722973815184405301748249 402 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 17355472729308881034543970557213794110970137046231193309217314449987214823 369988485035126972924700782451696644186473100389722973815184405301748249 14932502902386120721145910531597158850834477925391329028080017893 318334983598941745631063567258138003973311712991447709945617947 319 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 14932502902386120721145910531597158850834477925391329028080017893 318334983598941745631063567258138003973311712991447709945617947 4977500967462164955188355747581406331383884431281453648937006583 106111661199647248543687855752712667991103904330482569981872649 300 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4977500967462164955188355747581406331383884431281453648937006583 106111661199647248543687855752712667991103904330482569981872649 3074469927578987580677586055880282103689774771525891398194330337943452153796221 65542350158517637872691969508970705427701150314738255642438471845988797065603 390 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3074469927578987580677586055880282103689774771525891398194330337943452153796221 65542350158517637872691969508970705427701150314738255642438471845988797065603 544633124260834961871851817085837555005256390516412895642702849930730896315988226959 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 438 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 544633124260834961871851817085837555005256390516412895642702849930730896315988226959 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 60514791584537223976860572376346349371031840506186026990776855001319539835912080599 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 376 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 60514791584537223976860572376346349371031840506186026990776855001319539835912080599 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 10720013784826016669747154927005437605153131231920738417158397298874811954614649204222925 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 479 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1728 : Basin 70334010442243514489539241296851129099769339786244305542277537127877202530333918585297178861 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 := by
  have cell0 := extend 10720013784826016669747154927005437605153131231920738417158397298874811954614649204222925 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 1191112642758446345717657902400168888997500713072263041558819057531061276112911058597541 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 479 (by decide) (by decide) (by decide +kernel) block_1716
  have cell1 := extend 1191112642758446345717657902400168888997500713072263041558819057531061276112911058597541 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 10720013784826017553170687316197602396801881603379996330900345736684291015417749850532813 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 379 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 10720013784826017553170687316197602396801881603379996330900345736684291015417749850532813 228532044137599177017869183161846685251274404207185590172004697234871412029099114058803 633006093980191510991893093472099836212077607006002587775030006530644008443452447286045612117 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 427 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 633006093980191510991893093472099836212077607006002587775030006530644008443452447286045612117 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 211002031326730508488634749378874754719483577697330356477926029911904837791883482758395605703 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 406 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 211002031326730508488634749378874754719483577697330356477926029911904837791883482758395605703 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 5697054845821723743667149387894142805372429723913908106562750890826501125313052035465822558973 121451298068529844233553416568714964256622520646270917226600348303197298080156462274524325123 487 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5697054845821723743667149387894142805372429723913908106562750890826501125313052035465822558973 121451298068529844233553416568714964256622520646270917226600348303197298080156462274524325123 1384384327534678881753494581939161025756882863814622086634826871697458433554660381441160364383783 29512665430652752148753480226197736314359272517043832886063884637676943433478020332709411004889 482 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1384384327534678881753494581939161025756882863814622086634826871697458433554660381441160364383783 29512665430652752148753480226197736314359272517043832886063884637676943433478020332709411004889 633006093980191539939915402801148692104823859177979551092526172940785018307848449264328022101 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 487 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 633006093980191539939915402801148692104823859177979551092526172940785018307848449264328022101 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 289440372190302488070385075764409901380030809234608027554180509895427522389128856305344159 6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681 406 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 289440372190302488070385075764409901380030809234608027554180509895427522389128856305344159 6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681 44115283065127646523911090779599610664947944796469269658391207861379487359751801458751 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 419 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 44115283065127646523911090779599610664947944796469269658391207861379487359751801458751 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 1899018281940574643350118491384999657112132390006043501235432577565852071355125034863980693759 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 376 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1899018281940574643350118491384999657112132390006043501235432577565852071355125034863980693759 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 2604963349712722591348546498673601680241768069791589074959954115788617397741557158377427863 55533286725436600015342211508328744516059680222346098411797141428073753123071084716289129 376 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2604963349712722591348546498673601680241768069791589074959954115788617397741557158377427863 55533286725436600015342211508328744516059680222346098411797141428073753123071084716289129 70334010442243514489539241296851129099769339786244305542277537127877202530333918585297178861 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 376 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1740 : Basin 633006093980193983267190825875403974946074163405075491439698219859044469138636967758929238101 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 := by
  have cell0 := extend 70334010442243514489539241296851129099769339786244305542277537127877202530333918585297178861 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 397037547586148873929170591340906795462578401384427046534392648115507827537960003523127 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 427 (by decide) (by decide) (by decide +kernel) block_1728
  have cell1 := extend 397037547586148873929170591340906795462578401384427046534392648115507827537960003523127 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 468597763691356407083668313212216401898364054716149463976603467429141751645 9989689095948428268966921126195809393034773710522520293009978943147202723 428 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 468597763691356407083668313212216401898364054716149463976603467429141751645 9989689095948428268966921126195809393034773710522520293009978943147202723 83010688044632724057869434966976278626207155021839556151691945386234058208943919 1769643454279976222562683176742209046547931058497932902345838739841697520771281 428 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 83010688044632724057869434966976278626207155021839556151691945386234058208943919 1769643454279976222562683176742209046547931058497932902345838739841697520771281 3074469927578990267477996056912022809850393165949762815317735942773072777696893 65542350158517637872691969508970705427701150314738255642438471845988797065603 417 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3074469927578990267477996056912022809850393165949762815317735942773072777696893 65542350158517637872691969508970705427701150314738255642438471845988797065603 60514791584537288287536688465108858414497296041872994694134698480759533668890070231 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 376 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 60514791584537288287536688465108858414497296041872994694134698480759533668890070231 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 4217379873222214091505191854871049784933645857095755264601406338033616970309 89907201863535854420702290135762284537312963394702682637089810488324824507 479 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 4217379873222214091505191854871049784933645857095755264601406338033616970309 89907201863535854420702290135762284537312963394702682637089810488324824507 4901698118347524916486270186452705923337737477855651800454824403261616727954909057031 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 544 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 4901698118347524916486270186452705923337737477855651800454824403261616727954909057031 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 132345849195383200352114682196478209669142361010204408416716147569609872304879439737021 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 482 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 132345849195383200352114682196478209669142361010204408416716147569609872304879439737021 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 747096192401695974540706736123915234573245714918937826630625451429964192207378599 15926791088519786003064148590679881418931379526481396121112548658575277686941529 417 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 747096192401695974540706736123915234573245714918937826630625451429964192207378599 15926791088519786003064148590679881418931379526481396121112548658575277686941529 113869256576999986158709845232273613564356257810398514986221175324390576774471 2427494450315468069358961833665581682507450011656972431201424883184770261689 428 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 113869256576999986158709845232273613564356257810398514986221175324390576774471 2427494450315468069358961833665581682507450011656972431201424883184770261689 52066418187928668224634730244721327095606266208750220686621916691330783669 1109965455105380918774102347355089932559419301169168921445553215905244747 395 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 52066418187928668224634730244721327095606266208750220686621916691330783669 1109965455105380918774102347355089932559419301169168921445553215905244747 633006093980193983267190825875403974946074163405075491439698219859044469138636967758929238101 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 428 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1752 : Basin 20483543075977438070430080225222183467569856748116283597395949 436673502879206784130402698570834024654748577491697818855443 := by
  have cell0 := extend 633006093980193983267190825875403974946074163405075491439698219859044469138636967758929238101 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 37956418859000021632891337974265705040166260842455346191389290227079835513965 809164816771822689786320611221860560835816670552324143733808294394923420563 387 (by decide) (by decide) (by decide +kernel) block_1740
  have cell1 := extend 37956418859000021632891337974265705040166260842455346191389290227079835513965 809164816771822689786320611221860560835816670552324143733808294394923420563 1024823309193002229592623446511216191053671600096799329903376469711018907486079 21847450052839212624230656502990235142567050104912751880812823948662932355201 390 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1024823309193002229592623446511216191053671600096799329903376469711018907486079 21847450052839212624230656502990235142567050104912751880812823948662932355201 44115283065127903054227705827665997713004181690314595487037232031811035154594492502079 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 428 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 44115283065127903054227705827665997713004181690314595487037232031811035154594492502079 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 8944620506363615097775606451414419248327852694414169363498841309314553583074993251172256677760891974358676804658355801751 190683748116796615589766511371277507701260426349148337437043654910886245033973163156381027646240890976422037778530726249 487 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8944620506363615097775606451414419248327852694414169363498841309314553583074993251172256677760891974358676804658355801751 190683748116796615589766511371277507701260426349148337437043654910886245033973163156381027646240890976422037778530726249 204624226912468601426077830014470471466091058323049495114765474966786745294431605094824148525841251109711471454296037101949929153770471 4362232530202016608116950834542112097947919092693930724927937537010941445214953914012056524999571163723685861999536219765430952971289 563 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 204624226912468601426077830014470471466091058323049495114765474966786745294431605094824148525841251109711471454296037101949929153770471 4362232530202016608116950834542112097947919092693930724927937537010941445214953914012056524999571163723685861999536219765430952971289 97972151542558441205250804760062676048997662174441956487187926789637 2088595827392656793085408064780643444068898148936888424953199350267 669 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 97972151542558441205250804760062676048997662174441956487187926789637 2088595827392656793085408064780643444068898148936888424953199350267 1209532735093325913764985752353075926122094211329403928384435698037 25785133671514281396116148947909178321838248752307264505595053707 319 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1209532735093325913764985752353075926122094211329403928384435698037 25785133671514281396116148947909178321838248752307264505595053707 61450629227929117176458579325532979842138003375243353439750087 1310020508637620352391208095712502073964245732475093456566329 319 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 61450629227929117176458579325532979842138003375243353439750087 1310020508637620352391208095712502073964245732475093456566329 403177578364446001102176584527338435667676813474180840752810398503 8595044557171427132038716315969726107279416250769088168531684569 303 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 403177578364446001102176584527338435667676813474180840752810398503 8595044557171427132038716315969726107279416250769088168531684569 28098138650173621815957359398648148188889480733982665140533 599003433304810403471059943169868346577158542512617035467 322 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 28098138650173621815957359398648148188889480733982665140533 599003433304810403471059943169868346577158542512617035467 468597763691376194342597836081166683548543725295615666135307524838260942685 9989689095948428268966921126195809393034773710522520293009978943147202723 327 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 468597763691376194342597836081166683548543725295615666135307524838260942685 9989689095948428268966921126195809393034773710522520293009978943147202723 20483543075977438070430080225222183467569856748116283597395949 436673502879206784130402698570834024654748577491697818855443 379 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1764 : Basin 1710880527603105351581 36472996377170786403 := by
  have cell0 := extend 20483543075977438070430080225222183467569856748116283597395949 436673502879206784130402698570834024654748577491697818855443 758649743554733460957015294479693866251038363661896206686359 16173092699229880893718618465586445357583280647840659957609 341 (by decide) (by decide) (by decide +kernel) block_1752
  have cell1 := extend 758649743554733460957015294479693866251038363661896206686359 16173092699229880893718618465586445357583280647840659957609 4977500967462886480277935547715837013039736051254720037134317047 106111661199647248543687855752712667991103904330482569981872649 300 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 4977500967462886480277935547715837013039736051254720037134317047 106111661199647248543687855752712667991103904330482569981872649 20483543075979630322886076579599488994818931172645767496210413 436673502879206784130402698570834024654748577491697818855443 300 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 20483543075979630322886076579599488994818931172645767496210413 436673502879206784130402698570834024654748577491697818855443 3170296155839520450555838803828743197 67585198634817523235520443624317923 295 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3170296155839520450555838803828743197 67585198634817523235520443624317923 352255128430911786309278548602148981 7509466514979724803946715958257547 272 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 352255128430911786309278548602148981 7509466514979724803946715958257547 17896414592867088981532133907655 381520424476945831628649898809 218 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 17896414592867088981532133907655 381520424476945831628649898809 1056765385302690107473724857916918111 22528399544939174411840147874772641 183 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1056765385302690107473724857916918111 22528399544939174411840147874772641 73647796681805537945577589213 1570042899082081611640534563 203 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 73647796681805537945577589213 1570042899082081611640534563 24549265563676303327477455007 523347633027360537213511521 131 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 24549265563676303327477455007 523347633027360537213511521 415743967961263995812359 8862938119652501095929 234 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 415743967961263995812359 8862938119652501095929 101025784273133946138219685 2153693963075557766310747 211 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 101025784273133946138219685 2153693963075557766310747 1710880527603105351581 36472996377170786403 129 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1776 : Basin 260765266875663485 5559060566555523 := by
  have cell0 := extend 1710880527603105351581 36472996377170786403 46193774315652588670351 984770902183611232881 102 (by decide) (by decide) (by decide +kernel) block_1764
  have cell1 := extend 46193774315652588670351 984770902183611232881 138581323509907719432365 2954312706550833698643 119 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 138581323509907719432365 2954312706550833698643 1247231912715069381733909 26588814358957503287787 165 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1247231912715069381733909 26588814358957503287787 39139459015813330365846400639408141 834385168331080533771857328695283 219 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 39139459015813330365846400639408141 834385168331080533771857328695283 5965471577795248873908547821293 127173474825648610542883299603 165 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5965471577795248873908547821293 127173474825648610542883299603 782295628828298615 16677181699666569 131 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 782295628828298615 16677181699666569 21121982115803016077 450283905890997363 121 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 21121982115803016077 450283905890997363 303077360581513988423155183 6461081889226673298932241 104 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 303077360581513988423155183 6461081889226673298932241 2346887023923849317 50031545098999707 94 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2346887023923849317 50031545098999707 86921744171975039 1853020188851841 100 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 86921744171975039 1853020188851841 782295731907513719 16677181699666569 99 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 782295731907513719 16677181699666569 260765266875663485 5559060566555523 110 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1788 : Basin 53689258117944942087539989157461 1144561273430837494885949696427 := by
  have cell0 := extend 260765266875663485 5559060566555523 7040662274362390831 150094635296999121 100 (by decide) (by decide) (by decide +kernel) block_1776
  have cell1 := extend 7040662274362390831 150094635296999121 570293651370179237855 12157665459056928801 121 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 570293651370179237855 12157665459056928801 21121987372842986381 450283905890997363 135 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 21121987372842986381 450283905890997363 5132642939297427085015 109418989131512359209 219 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 5132642939297427085015 109418989131512359209 39139469089942484820570937147496461 834385168331080533771857328695283 161 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 39139469089942484820570937147496461 834385168331080533771857328695283 220943448606918880857540009367 4710128697246244834921603689 205 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 220943448606918880857540009367 4710128697246244834921603689 303077433057822498252520943 6461081889226673298932241 184 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 303077433057822498252520943 6461081889226673298932241 4348829904487206640547524464021733 92709463147897837085761925410587 216 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4348829904487206640547524464021733 92709463147897837085761925410587 101025811115350958134744229 2153693963075557766310747 165 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 101025811115350958134744229 2153693963075557766310747 2727696901555627750396652903 58149737003040059690390169 165 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2727696901555627750396652903 58149737003040059690390169 561608603082543312838909008252942873188207 11972515182562019788602740026717047105681 262 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 561608603082543312838909008252942873188207 11972515182562019788602740026717047105681 53689258117944942087539989157461 1144561273430837494885949696427 196 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1800 : Basin 117418407531755530776093002112616487 2503155504993241601315571986085849 := by
  have cell0 := extend 53689258117944942087539989157461 1144561273430837494885949696427 85598019071867005552548616080936400655 1824800363140073127359051977856583921 188 (by decide) (by decide) (by decide +kernel) block_1788
  have cell1 := extend 85598019071867005552548616080936400655 1824800363140073127359051977856583921 4348829907676321837645349897310437 92709463147897837085761925410587 245 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 4348829907676321837645349897310437 92709463147897837085761925410587 161067774363279559228359257899775 3433683820292512484657849089281 275 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 161067774363279559228359257899775 3433683820292512484657849089281 39139469170409159154011649735628813 834385168331080533771857328695283 264 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 39139469170409159154011649735628813 834385168331080533771857328695283 1056765667603465148797543801211390303 22528399544939174411840147874772641 218 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1056765667603465148797543801211390303 22528399544939174411840147874772641 15163432285399424843186465888216078013479093 323257909929174534292273980721360271853387 260 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 15163432285399424843186465888216078013479093 323257909929174534292273980721360271853387 117418407513645329101264207556298791 2503155504993241601315571986085849 211 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 117418407513645329101264207556298791 2503155504993241601315571986085849 483203323108728143616556354554109 10301051460877537453973547267843 264 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 483203323108728143616556354554109 10301051460877537453973547267843 24549272118612335771997264031 523347633027360537213511521 184 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 24549272118612335771997264031 523347633027360537213511521 4348829908359663025111846527373541 92709463147897837085761925410587 161 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4348829908359663025111846527373541 92709463147897837085761925410587 1056765667747114150757168885422950751 22528399544939174411840147874772641 218 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1056765667747114150757168885422950751 22528399544939174411840147874772641 117418407531755530776093002112616487 2503155504993241601315571986085849 205 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1812 : Basin 662830352121443954801414265029 14130386091738734504764811067 := by
  have cell0 := extend 117418407531755530776093002112616487 2503155504993241601315571986085849 483203323184654942223944869005565 10301051460877537453973547267843 295 (by decide) (by decide) (by decide +kernel) block_1800
  have cell1 := extend 483203323184654942223944869005565 10301051460877537453973547267843 256794057276640884681784867790033249581 5474401089420219382077155933569751763 203 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 256794057276640884681784867790033249581 5474401089420219382077155933569751763 13046489726590146349853826050503343 278128389443693511257285776231761 188 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13046489726590146349853826050503343 278128389443693511257285776231761 28532673032202556868762531590114376965 608266787713357709119683992618861307 203 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 28532673032202556868762531590114376965 608266787713357709119683992618861307 303077433634283250555944431 6461081889226673298932241 161 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 303077433634283250555944431 6461081889226673298932241 46193786594414332120463 984770902183611232881 216 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 46193786594414332120463 984770902183611232881 24549272153503973885050181791 523347633027360537213511521 135 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 24549272153503973885050181791 523347633027360537213511521 483203325992138540893110341257469 10301051460877537453973547267843 165 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 483203325992138540893110341257469 10301051460877537453973547267843 415744081601528802769415 8862938119652501095929 165 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 415744081601528802769415 8862938119652501095929 15397928958629769610373 328256967394537077627 119 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 15397928958629769610373 328256967394537077627 24549272295328518600434735263 523347633027360537213511521 165 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 24549272295328518600434735263 523347633027360537213511521 662830352121443954801414265029 14130386091738734504764811067 131 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1824 : Basin 1988491195176488225207862757967 42391158275216203514294433201 := by
  have cell0 := extend 662830352121443954801414265029 14130386091738734504764811067 303077435944066909443587567 6461081889226673298932241 211 (by decide) (by decide) (by decide +kernel) block_1812
  have cell1 := extend 303077435944066909443587567 6461081889226673298932241 11225090230825825392418493 239299329230617529590083 131 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 11225090230825825392418493 239299329230617529590083 101025812221547616607622309 2153693963075557766310747 196 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 101025812221547616607622309 2153693963075557766310747 415744083290378663033351 8862938119652501095929 162 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 415744083290378663033351 8862938119652501095929 3741696758620607222041151 79766443076872509863361 135 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 3741696758620607222041151 79766443076872509863361 46193787157364285541775 984770902183611232881 262 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 46193787157364285541775 984770902183611232881 24549272452678660081225652383 523347633027360537213511521 135 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 24549272452678660081225652383 523347633027360537213511521 63365963218040586919 1350851717672992089 165 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 63365963218040586919 1350851717672992089 190097891853145016309 4052555153018976267 121 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 190097891853145016309 4052555153018976267 1073108164837583 22876792454961 219 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1073108164837583 22876792454961 909232370840838716332046797 19383245667680019896796723 116 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 909232370840838716332046797 19383245667680019896796723 1988491195176488225207862757967 42391158275216203514294433201 131 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1836 : Basin 357703590182981 7625597484987 := by
  have cell0 := extend 1988491195176488225207862757967 42391158275216203514294433201 24549274160276597930641676447 523347633027360537213511521 170 (by decide) (by decide) (by decide +kernel) block_1824
  have cell1 := extend 24549274160276597930641676447 523347633027360537213511521 17896420895898205271525298625735 381520424476945831628649898809 170 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 17896420895898205271525298625735 381520424476945831628649898809 53689263292157525621890483230293 1144561273430837494885949696427 116 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 53689263292157525621890483230293 1144561273430837494885949696427 85598028066781247991454794596405999375 1824800363140073127359051977856583921 170 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 85598028066781247991454794596405999375 1824800363140073127359051977856583921 33675274360530624583375927 717897987691852588770249 170 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 33675274360530624583375927 717897987691852588770249 54519548965 1162261467 110 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 54519548965 1162261467 570294018176061478879 12157665459056928801 81 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 570294018176061478879 12157665459056928801 9657979755071303 205891132094649 78 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 9657979755071303 205891132094649 63366109420469027495 1350851717672992089 73 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 63366109420469027495 1350851717672992089 3170304529626171977933801283734412317 67585198634817523235520443624317923 175 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3170304529626171977933801283734412317 67585198634817523235520443624317923 662831925964238618015948888261 14130386091738734504764811067 143 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 662831925964238618015948888261 14130386091738734504764811067 357703590182981 7625597484987 138 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1848 : Basin 6058694461 129140163 := by
  have cell0 := extend 357703590182981 7625597484987 3219340901581421 68630377364883 77 (by decide) (by decide) (by decide +kernel) block_1836
  have cell1 := extend 3219340901581421 68630377364883 163559695471 3486784401 58 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 163559695471 3486784401 6057785917 129140163 85 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 6057785917 129140163 54520335397 1162261467 85 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 54520335397 1162261467 8309765 177147 86 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 8309765 177147 24931343 531441 35 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 24931343 531441 307807 6561 39 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 307807 6561 1472241782503 31381059609 43 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1472241782503 31381059609 303122701994846290496310511 6461081889226673298932241 127 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 303122701994846290496310511 6461081889226673298932241 9659462221082183 205891132094649 100 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 9659462221082183 205891132094649 13250310260255 282429536481 77 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 13250310260255 282429536481 6058694461 129140163 59 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1860 : Basin 909557044141607817819199181 19383245667680019896796723 := by
  have cell0 := extend 6058694461 129140163 163585799023 3486784401 43 (by decide) (by decide) (by decide +kernel) block_1848
  have cell1 := extend 163585799023 3486784401 8311045 177147 40 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 8311045 177147 163594208111 3486784401 35 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 163594208111 3486784401 74803501 1594323 32 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 74803501 1594323 6059542333 129140163 32 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 6059542333 129140163 24937231 531441 35 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 24937231 531441 7043014181471639599 150094635296999121 67 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 7043014181471639599 150094635296999121 782561040649303159 16677181699666569 67 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 782561040649303159 16677181699666569 7043084550215817263 150094635296999121 127 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 7043084550215817263 150094635296999121 39758732821085 847288609443 92 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 39758732821085 847288609443 1989194870898211457810259691855 42391158275216203514294433201 113 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1989194870898211457810259691855 42391158275216203514294433201 909557044141607817819199181 19383245667680019896796723 110 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1872 : Basin 18180745655 387420489 := by
  have cell0 := extend 909557044141607817819199181 19383245667680019896796723 3743041605666436515592511 79766443076872509863361 123 (by decide) (by decide) (by decide +kernel) block_1860
  have cell1 := extend 3743041605666436515592511 79766443076872509863361 909562504377853635846477517 19383245667680019896796723 113 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 909562504377853635846477517 19383245667680019896796723 11229272390951899223190461 239299329230617529590083 99 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 11229272390951899223190461 239299329230617529590083 73675564586596323227055634141 1570042899082081611640534563 94 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 73675564586596323227055634141 1570042899082081611640534563 1450156321514700011501770602136055 30903154382632612361920641803529 127 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1450156321514700011501770602136055 30903154382632612361920641803529 46211301143737424120975 984770902183611232881 127 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 46211301143737424120975 984770902183611232881 9661677018201671 205891132094649 83 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 9661677018201671 205891132094649 119280493430551 2541865828329 50 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 119280493430551 2541865828329 415907668271737252344071 8862938119652501095929 83 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 415907668271737252344071 8862938119652501095929 673346197 14348907 124 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 673346197 14348907 923677 19683 48 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 923677 19683 18180745655 387420489 35 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1884 : Basin 8314117 177147 := by
  have cell0 := extend 18180745655 387420489 490884326989 10460353203 94 (by decide) (by decide) (by decide +kernel) block_1872
  have cell1 := extend 490884326989 10460353203 13254145264159 282429536481 66 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13254145264159 282429536481 21131455175475635341 450283905890997363 100 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 21131455175475635341 450283905890997363 5968186447170469188908031801325 127173474825648610542883299603 100 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 5968186447170469188908031801325 127173474825648610542883299603 570553793337469524703 12157665459056928801 97 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 570553793337469524703 12157665459056928801 1073613683684303 22876792454961 69 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1073613683684303 22876792454961 33691211572586116507326263 717897987691852588770249 108 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 33691211572586116507326263 717897987691852588770249 2020199359 43046721 134 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2020199359 43046721 190193289001286617333 4052555153018976267 89 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 190193289001286617333 4052555153018976267 3220951622343533 68630377364883 67 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3220951622343533 68630377364883 54547479845 1162261467 50 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 54547479845 1162261467 8314117 177147 39 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1896 : Basin 48 1 := by
  have cell0 := extend 8314117 177147 11405 243 26 (by decide) (by decide) (by decide +kernel) block_1884
  have cell1 := extend 11405 243 74831885 1594323 35 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 74831885 1594323 307967 6561 27 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 307967 6561 8317669 177147 18 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8317669 177147 74867213 1594323 23 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 74867213 1594323 924413 19683 23 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 924413 19683 34247 729 20 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 34247 729 308351 6561 13 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 308351 6561 47 1 15 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 47 1 95 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 95 2 143 3 4 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 143 3 48 1 2 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1908 : Basin 104963594174880275229274789 2153693963075557766310747 := by
  have cell0 := extend 48 1 97 2 1 (by decide) (by decide) (by decide +kernel) block_1896
  have cell1 := extend 97 2 146 3 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 146 3 3943 81 8 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3943 81 11837 243 8 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 11837 243 106549 2187 12 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 106549 2187 959069 19683 28 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 959069 19683 35527 729 21 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 35527 729 2097875135 43046721 31 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2097875135 43046721 3344703944794733 68630377364883 108 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3344703944794733 68630377364883 959261 19683 62 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 959261 19683 90308077679180671 1853020188851841 56 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 90308077679180671 1853020188851841 104963594174880275229274789 2153693963075557766310747 105 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1920 : Basin 1321 27 := by
  have cell0 := extend 104963594174880275229274789 2153693963075557766310747 233107079 4782969 108 (by decide) (by decide) (by decide +kernel) block_1908
  have cell1 := extend 233107079 4782969 2098029247 43046721 29 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2098029247 43046721 18882787511 387420489 47 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 18882787511 387420489 25902607 531441 54 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 25902607 531441 2878295 59049 26 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2878295 59049 106613 2187 21 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 106613 2187 959645 19683 28 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 959645 19683 77744557 1594323 21 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 77744557 1594323 319967 6561 27 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 319967 6561 8639365 177147 47 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 8639365 177147 439 9 21 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 439 9 1321 27 7 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1932 : Basin 236940295 4782969 := by
  have cell0 := extend 1321 27 49 1 5 (by decide) (by decide) (by decide +kernel) block_1920
  have cell1 := extend 49 1 99 2 1 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 99 2 1337 27 10 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1337 27 36103 729 13 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 36103 729 78958253 1594323 29 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 78958253 1594323 57561025189 1162261467 89 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 57561025189 1162261467 172691464175 3486784401 37 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 172691464175 3486784401 200716440279456476789 4052555153018976267 86 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 200716440279456476789 4052555153018976267 10197839967702727 205891132094649 89 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 10197839967702727 205891132094649 275350475220995837 5559060566555523 56 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 275350475220995837 5559060566555523 2132200511 43046721 70 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2132200511 43046721 236940295 4782969 43 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1944 : Basin 4015 81 := by
  have cell0 := extend 236940295 4782969 108341 2187 32 (by decide) (by decide) (by decide +kernel) block_1932
  have cell1 := extend 108341 2187 8776453 177147 24 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 8776453 177147 325087 6561 35 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 325087 6561 79005229 1594323 27 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 79005229 1594323 975389 19683 26 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 975389 19683 237033607 4782969 26 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 237033607 4782969 2926423 59049 27 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2926423 59049 8779781 177147 21 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 8779781 177147 79019053 1594323 26 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 79019053 1594323 26340367 531441 26 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 26340367 531441 79023149 1594323 26 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 79023149 1594323 4015 81 26 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1956 : Basin 103 2 := by
  have cell0 := extend 4015 81 12061 243 10 (by decide) (by decide) (by decide +kernel) block_1944
  have cell1 := extend 12061 243 149 3 8 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 149 3 50 1 2 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 50 1 101 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 101 2 152 3 2 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 152 3 1369 27 15 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1369 27 457 9 5 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 457 9 12349 243 8 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 12349 243 111173 2187 16 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 111173 2187 1373 27 15 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1373 27 51 1 5 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 51 1 103 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1968 : Basin 1445 27 := by
  have cell0 := extend 103 2 1393 27 5 (by decide) (by decide) (by decide +kernel) block_1956
  have cell1 := extend 1393 27 12545 243 8 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 12545 243 112969 2187 16 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 112969 2187 155 3 12 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 155 3 52 1 2 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 52 1 105 2 1 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 105 2 158 3 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 158 3 475 9 5 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 475 9 53 1 4 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 53 1 107 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 107 2 1053085 19683 21 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1053085 19683 1445 27 18 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1980 : Basin 359935 6561 := by
  have cell0 := extend 1445 27 39055 729 13 (by decide) (by decide) (by decide +kernel) block_1968
  have cell1 := extend 39055 729 4343 81 10 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 4343 81 161 3 7 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 161 3 54 1 2 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 54 1 109 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 109 2 164 3 2 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 164 3 493 9 4 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 493 9 4439 81 13 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4439 81 1481 27 8 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1481 27 1721353386119 31381059609 35 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1721353386119 31381059609 63756314629 1162261467 43 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 63756314629 1162261467 359935 6561 40 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_1992 : Basin 11671535763355831 205891132094649 := by
  have cell0 := extend 359935 6561 40007 729 16 (by decide) (by decide) (by decide +kernel) block_1980
  have cell1 := extend 40007 729 4447 81 13 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 4447 81 55 1 8 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 55 1 111 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 111 2 167 3 4 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 167 3 56 1 2 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 56 1 113 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 113 2 170 3 2 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 170 3 3346135 59049 21 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3346135 59049 4591 81 16 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4591 81 123973 2187 21 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 123973 2187 11671535763355831 205891132094649 75 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2004 : Basin 271390711 4782969 := by
  have cell0 := extend 11671535763355831 205891132094649 197659189343 3486784401 53 (by decide) (by decide) (by decide +kernel) block_1992
  have cell1 := extend 197659189343 3486784401 3347399 59049 35 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3347399 59049 813573605 14348907 24 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 813573605 14348907 30134783 531441 32 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 30134783 531441 21968715559 387420489 37 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 21968715559 387420489 16015202031119 282429536481 72 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 16015202031119 282429536481 372047 6561 51 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 372047 6561 1116653 19683 21 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1116653 19683 16024133270543 282429536481 40 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 16024133270543 282429536481 10050901 177147 39 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 10050901 177147 2442385327 43046721 50 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2442385327 43046721 271390711 4782969 26 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2016 : Basin 30263147 531441 := by
  have cell0 := extend 271390711 4782969 2442647471 43046721 29 (by decide) (by decide) (by decide +kernel) block_2004
  have cell1 := extend 2442647471 43046721 13789 243 27 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13789 243 372367 6561 21 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 372367 6561 511 9 13 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 511 9 1537 27 5 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1537 27 1120625 19683 21 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1120625 19683 41507 729 16 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 41507 729 48242894081585 847288609443 62 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 48242894081585 847288609443 2451085531 43046721 67 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2451085531 43046721 66181406489 1162261467 34 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 66181406489 1162261467 595649435617 10460353203 48 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 595649435617 10460353203 30263147 531441 43 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2028 : Basin 58 1 := by
  have cell0 := extend 30263147 531441 1121009 19683 21 (by decide) (by decide) (by decide +kernel) block_2016
  have cell1 := extend 1121009 19683 10091129 177147 18 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 10091129 177147 124585 2187 32 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 124585 2187 1121777 19683 21 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1121777 19683 57 1 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 57 1 115 2 1 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 115 2 1553 27 5 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1553 27 13981 243 13 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 13981 243 4663 81 8 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4663 81 13997 243 13 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 13997 243 173 3 8 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 173 3 58 1 2 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2040 : Basin 2949411513717393373 50031545098999707 := by
  have cell0 := extend 58 1 117 2 1 (by decide) (by decide) (by decide +kernel) block_2028
  have cell1 := extend 117 2 176 3 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 176 3 1585 27 5 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1585 27 14273 243 13 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 14273 243 529 9 8 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 529 9 14285 243 15 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 14285 243 42887 729 10 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 42887 729 386047 6561 15 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 386047 6561 1589 27 13 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1589 27 14309 243 13 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 14309 243 4775 81 8 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 4775 81 2949411513717393373 50031545098999707 83 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2052 : Basin 390875 6561 := by
  have cell0 := extend 2949411513717393373 50031545098999707 49948723788821 847288609443 61 (by decide) (by decide) (by decide +kernel) block_2040
  have cell1 := extend 49948723788821 847288609443 845891981 14348907 43 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 845891981 14348907 205591597271 3486784401 32 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 205591597271 3486784401 7615124981 129140163 40 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 7615124981 129140163 5551543551661 94143178827 45 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5551543551661 94143178827 4047077396644517 68630377364883 80 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 4047077396644517 68630377364883 94017125 1594323 59 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 94017125 1594323 282182447 4782969 29 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 282182447 4782969 59 1 48 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 59 1 119 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 119 2 14465 243 8 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 14465 243 390875 6561 13 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2064 : Basin 62 1 := by
  have cell0 := extend 390875 6561 1609 27 21 (by decide) (by decide) (by decide +kernel) block_2052
  have cell1 := extend 1609 27 179 3 5 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 179 3 60 1 2 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 60 1 121 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 121 2 182 3 2 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 182 3 4919 81 8 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 4919 81 547 9 7 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 547 9 61 1 4 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 61 1 123 2 1 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 123 2 1661 27 10 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1661 27 185 3 5 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 185 3 62 1 2 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2076 : Basin 100373293 1594323 := by
  have cell0 := extend 62 1 125 2 1 (by decide) (by decide) (by decide +kernel) block_2064
  have cell1 := extend 125 2 188 3 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 188 3 565 9 4 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 565 9 1697 27 5 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1697 27 5095 81 8 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5095 81 15293 243 8 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 15293 243 137653 2187 20 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 137653 2187 45895 729 15 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 45895 729 2296200355264194805405 36472996377170786403 105 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2296200355264194805405 36472996377170786403 557977019595571763130119 8862938119652501095929 113 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 557977019595571763130119 8862938119652501095929 116659178329726591 1853020188851841 113 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 116659178329726591 1853020188851841 100373293 1594323 73 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2088 : Basin 219535380847 3486784401 := by
  have cell0 := extend 100373293 1594323 33460495 531441 37 (by decide) (by decide) (by decide +kernel) block_2076
  have cell1 := extend 33460495 531441 4321095313811821 68630377364883 69 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 4321095313811821 68630377364883 20667669659357455299461 328256967394537077627 104 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 20667669659357455299461 328256967394537077627 135600594181871943350215589 2153693963075557766310747 134 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 135600594181871943350215589 2153693963075557766310747 15066765481086346967004605 239299329230617529590083 89 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 15066765481086346967004605 239299329230617529590083 558028521954532051644167 8862938119652501095929 116 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 558028521954532051644167 8862938119652501095929 406802824786655994640313071 6461081889226673298932241 119 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 406802824786655994640313071 6461081889226673298932241 3661226013375714310468469351 58149737003040059690390169 104 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3661226013375714310468469351 58149737003040059690390169 1220409064655778342626590925 19383245667680019896796723 140 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1220409064655778342626590925 19383245667680019896796723 3661228374558955745291076199 58149737003040059690390169 129 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3661228374558955745291076199 58149737003040059690390169 765471915442647897311 12157665459056928801 140 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 765471915442647897311 12157665459056928801 219535380847 3486784401 105 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2100 : Basin 480146393329477 7625597484987 := by
  have cell0 := extend 219535380847 3486784401 903441557 14348907 45 (by decide) (by decide) (by decide +kernel) block_2088
  have cell1 := extend 903441557 14348907 24393184183 387420489 39 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 24393184183 387420489 160045092807959 2541865828329 78 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 160045092807959 2541865828329 219540754799 3486784401 50 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 219540754799 3486784401 5927617156789 94143178827 53 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5927617156789 94143178827 17783119905823 282429536481 47 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 17783119905823 282429536481 406820840058407476185901807 6461081889226673298932241 102 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 406820840058407476185901807 6461081889226673298932241 73181649701 1162261467 92 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 73181649701 1162261467 160048372753687 2541865828329 64 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 160048372753687 2541865828329 1975908736231 31381059609 64 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1975908736231 31381059609 53349569432669 847288609443 78 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 53349569432669 847288609443 480146393329477 7625597484987 51 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2112 : Basin 85056640876348168103 1350851717672992089 := by
  have cell0 := extend 480146393329477 7625597484987 4321319687448941 68630377364883 83 (by decide) (by decide) (by decide +kernel) block_2100
  have cell1 := extend 4321319687448941 68630377364883 116675648740990591 1853020188851841 92 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 116675648740990591 1853020188851841 3150243890396280677 50031545098999707 81 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3150243890396280677 50031545098999707 160048976733463 2541865828329 80 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 160048976733463 2541865828329 4321322908674413 68630377364883 100 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4321322908674413 68630377364883 255169803744349751029 4052555153018976267 86 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 255169803744349751029 4052555153018976267 116675727124143743 1853020188851841 86 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 116675727124143743 1853020188851841 350027250091907965 5559060566555523 83 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 350027250091907965 5559060566555523 1050081887714677367 16677181699666569 83 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1050081887714677367 16677181699666569 9450737264310003247 150094635296999121 100 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 9450737264310003247 150094635296999121 3150245938021939045 50031545098999707 100 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3150245938021939045 50031545098999707 85056640876348168103 1350851717672992089 188 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2124 : Basin 98858057883159826246572785885 1570042899082081611640534563 := by
  have cell0 := extend 85056640876348168103 1350851717672992089 186018874106746838929325 2954312706550833698643 92 (by decide) (by decide) (by decide +kernel) block_2112
  have cell1 := extend 186018874106746838929325 2954312706550833698643 12766545534581518143659867978188798295 202755595904452569706561330872953769 222 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 12766545534581518143659867978188798295 202755595904452569706561330872953769 406823278193872893513411311 6461081889226673298932241 157 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 406823278193872893513411311 6461081889226673298932241 1418505061560699670459124218361349727 22528399544939174411840147874772641 162 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1418505061560699670459124218361349727 22528399544939174411840147874772641 10984228529681312198571657013 174449211009120179071170507 205 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 10984228529681312198571657013 174449211009120179071170507 98858057062279714966497738973 1570042899082081611640534563 165 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 98858057062279714966497738973 1570042899082081611640534563 472835024054967529125825307633538933 7509466514979724803946715958257547 165 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 472835024054967529125825307633538933 7509466514979724803946715958257547 32952685884191841775067796895 523347633027360537213511521 205 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 32952685884191841775067796895 523347633027360537213511521 889722519463475538285536167877 14130386091738734504764811067 165 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 889722519463475538285536167877 14130386091738734504764811067 135607760935186303980266405 2153693963075557766310747 151 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 135607760935186303980266405 2153693963075557766310747 3661409549861716225894580839 58149737003040059690390169 151 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3661409549861716225894580839 58149737003040059690390169 98858057883159826246572785885 1570042899082081611640534563 172 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2136 : Basin 157611675796484068424828170770586919 2503155504993241601315571986085849 := by
  have cell0 := extend 98858057883159826246572785885 1570042899082081611640534563 24022508067673873114172656751047 381520424476945831628649898809 218 (by decide) (by decide) (by decide +kernel) block_2124
  have cell1 := extend 24022508067673873114172656751047 381520424476945831628649898809 72067524240800551205475131962709 1144561273430837494885949696427 140 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 72067524240800551205475131962709 1144561273430837494885949696427 216202572797959517342339719307263 3433683820292512484657849089281 140 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 216202572797959517342339719307263 3433683820292512484657849089281 296574173944627383919071183511 4710128697246244834921603689 146 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 296574173944627383919071183511 4710128697246244834921603689 344696734486630641007370206330268486701 5474401089420219382077155933569751763 221 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 344696734486630641007370206330268486701 5474401089420219382077155933569751763 889722522424177962115919202245 14130386091738734504764811067 161 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 889722522424177962115919202245 14130386091738734504764811067 2669167568453125507065168910159 42391158275216203514294433201 178 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2669167568453125507065168910159 42391158275216203514294433201 24022508118439312805021342798279 381520424476945831628649898809 184 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 24022508118439312805021342798279 381520424476945831628649898809 216202573084843281176670666039295 3433683820292512484657849089281 213 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 216202573084843281176670666039295 3433683820292512484657849089281 52537225260674727418093772375416589 834385168331080533771857328695283 188 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 52537225260674727418093772375416589 834385168331080533771857328695283 8007502707720559762630329337325 127173474825648610542883299603 172 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 8007502707720559762630329337325 127173474825648610542883299603 157611675796484068424828170770586919 2503155504993241601315571986085849 195 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2148 : Basin 10984228686478636825102845749 174449211009120179071170507 := by
  have cell0 := extend 157611675796484068424828170770586919 2503155504993241601315571986085849 251283919794295647786426234139869772753957 3990838394187339929534246675572349035227 221 (by decide) (by decide) (by decide +kernel) block_2136
  have cell1 := extend 251283919794295647786426234139869772753957 3990838394187339929534246675572349035227 216202573113177480073888537321471 3433683820292512484657849089281 218 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 216202573113177480073888537321471 3433683820292512484657849089281 1034090204922056139909616346524139594887 16423203268260658146231467800709255289 245 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1034090204922056139909616346524139594887 16423203268260658146231467800709255289 5837469474433581280624562124775397 92709463147897837085761925410587 203 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 5837469474433581280624562124775397 92709463147897837085761925410587 648607719415090303947579935383549 10301051460877537453973547267843 184 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 648607719415090303947579935383549 10301051460877537453973547267843 24022508127884045770760633225671 381520424476945831628649898809 213 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 24022508127884045770760633225671 381520424476945831628649898809 216202573169845877868324279885823 3433683820292512484657849089281 213 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 216202573169845877868324279885823 3433683820292512484657849089281 52537225281330358414165600540122893 834385168331080533771857328695283 188 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 52537225281330358414165600540122893 834385168331080533771857328695283 72067524402541603243760480531797 1144561273430837494885949696427 172 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 72067524402541603243760480531797 1144561273430837494885949696427 1945823158906402219444490136068087 30903154382632612361920641803529 161 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1945823158906402219444490136068087 30903154382632612361920641803529 17512408431366545794615040399318959 278128389443693511257285776231761 184 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 17512408431366545794615040399318959 278128389443693511257285776231761 10984228686478636825102845749 174449211009120179071170507 157 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2160 : Basin 72067526076814311313015461229909 1144561273430837494885949696427 := by
  have cell0 := extend 10984228686478636825102845749 174449211009120179071170507 32952686207009863064984950175 523347633027360537213511521 151 (by decide) (by decide) (by decide +kernel) block_2148
  have cell1 := extend 32952686207009863064984950175 523347633027360537213511521 406823287417244930368187119 6461081889226673298932241 165 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 406823287417244930368187119 6461081889226673298932241 62006292870115488766607 984770902183611232881 162 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 62006292870115488766607 984770902183611232881 1674169911996717824068885 26588814358957503287787 154 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1674169911996717824068885 26588814358957503287787 5022509772018950491170623 79766443076872509863361 108 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5022509772018950491170623 79766443076872509863361 45202588020228148458463543 717897987691852588770249 140 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 45202588020228148458463543 717897987691852588770249 10984228919467859947488085813 174449211009120179071170507 121 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 10984228919467859947488085813 174449211009120179071170507 15067529388114445511439805 239299329230617529590083 140 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 15067529388114445511439805 239299329230617529590083 406823293623205216884730607 6461081889226673298932241 129 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 406823293623205216884730607 6461081889226673298932241 1220469882022537155261038797 19383245667680019896796723 129 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1220469882022537155261038797 19383245667680019896796723 5837469611164149124191451831754725 92709463147897837085761925410587 184 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 5837469611164149124191451831754725 92709463147897837085761925410587 72067526076814311313015461229909 1144561273430837494885949696427 200 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2172 : Basin 2669167636094606843983908165455 42391158275216203514294433201 := by
  have cell0 := extend 72067526076814311313015461229909 1144561273430837494885949696427 10984228940508677406563043125 174449211009120179071170507 154 (by decide) (by decide) (by decide +kernel) block_2160
  have cell1 := extend 10984228940508677406563043125 174449211009120179071170507 12766546046592566135619855090353256791 202755595904452569706561330872953769 172 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 12766546046592566135619855090353256791 202755595904452569706561330872953769 3661409648373454474996810343 58149737003040059690390169 161 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3661409648373454474996810343 58149737003040059690390169 216202578328994664152839663198207 3433683820292512484657849089281 165 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 216202578328994664152839663198207 3433683820292512484657849089281 27920436206429930799845168420138733591101 443426488243037769948249630619149892803 188 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 27920436206429930799845168420138733591101 443426488243037769948249630619149892803 5837469614920634863989628068061157 92709463147897837085761925410587 243 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5837469614920634863989628068061157 92709463147897837085761925410587 98858060510694956843341267165 1570042899082081611640534563 184 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 98858060510694956843341267165 1570042899082081611640534563 889722544743828564179747817413 14130386091738734504764811067 184 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 889722544743828564179747817413 14130386091738734504764811067 24022508709263962853570602373575 381520424476945831628649898809 165 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 24022508709263962853570602373575 381520424476945831628649898809 10984228949732049443417818933 174449211009120179071170507 154 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 10984228949732049443417818933 174449211009120179071170507 12766546057312536049861464886915447127 202755595904452569706561330872953769 172 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 12766546057312536049861464886915447127 202755595904452569706561330872953769 2669167636094606843983908165455 42391158275216203514294433201 161 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2184 : Basin 3150250935216387941 50031545098999707 := by
  have cell0 := extend 2669167636094606843983908165455 42391158275216203514294433201 32952686867642892403963008415 523347633027360537213511521 121 (by decide) (by decide) (by decide +kernel) block_2172
  have cell1 := extend 32952686867642892403963008415 523347633027360537213511521 45202588308458524610175287 717897987691852588770249 172 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 45202588308458524610175287 717897987691852588770249 10984228989507841352354039605 174449211009120179071170507 121 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 10984228989507841352354039605 174449211009120179071170507 135607765501836326133949349 2153693963075557766310747 140 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 135607765501836326133949349 2153693963075557766310747 186018883113946093670317 2954312706550833698643 140 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 186018883113946093670317 2954312706550833698643 9450738363821631023 150094635296999121 222 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 9450738363821631023 150094635296999121 28352217290488148621 450283905890997363 100 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 28352217290488148621 450283905890997363 12963977315957831 205891132094649 86 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 12963977315957831 205891132094649 480147467071301 7625597484987 81 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 480147467071301 7625597484987 4321329351125357 68630377364883 83 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4321329351125357 68630377364883 116675909660253823 1853020188851841 92 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 116675909660253823 1853020188851841 3150250935216387941 50031545098999707 81 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2196 : Basin 558057810708796927504135 8862938119652501095929 := by
  have cell0 := extend 3150250935216387941 50031545098999707 350028003858668413 5559060566555523 80 (by decide) (by decide) (by decide +kernel) block_2184
  have cell1 := extend 350028003858668413 5559060566555523 1440444548697551 22876792454961 81 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1440444548697551 22876792454961 406824116818292137800608495 6461081889226673298932241 111 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 406824116818292137800608495 6461081889226673298932241 20668806607590338704261 328256967394537077627 105 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 20668806607590338704261 328256967394537077627 9450757555882993199 150094635296999121 154 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 9450757555882993199 150094635296999121 38892007109801173 617673396283947 89 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 38892007109801173 617673396283947 62006421527769953409679 984770902183611232881 169 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 62006421527769953409679 984770902183611232881 1220472399211767438778368205 19383245667680019896796723 172 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1220472399211767438778368205 19383245667680019896796723 1674173392508787810487573 26588814358957503287787 121 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1674173392508787810487573 26588814358957503287787 186019266835109673914285 2954312706550833698643 172 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 186019266835109673914285 2954312706550833698643 255170465622432384757 4052555153018976267 169 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 255170465622432384757 4052555153018976267 558057810708796927504135 8862938119652501095929 121 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2208 : Basin 114899156232724902116155040289689371663 1824800363140073127359051977856583921 := by
  have cell0 := extend 558057810708796927504135 8862938119652501095929 1050084226324370039 16677181699666569 121 (by decide) (by decide) (by decide +kernel) block_2196
  have cell1 := extend 1050084226324370039 16677181699666569 1220472436957167640758780109 19383245667680019896796723 121 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1220472436957167640758780109 19383245667680019896796723 15067561021256483503617469 239299329230617529590083 108 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 15067561021256483503617469 239299329230617529590083 6889602664714406935511 109418989131512359209 119 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6889602664714406935511 109418989131512359209 28352274385635897997 450283905890997363 121 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 28352274385635897997 450283905890997363 62006424136361290308239 984770902183611232881 121 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 62006424136361290308239 984770902183611232881 765511410611192501471 12157665459056928801 148 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 765511410611192501471 12157665459056928801 20668808104094383584133 328256967394537077627 121 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 20668808104094383584133 328256967394537077627 186019273077586940612525 2954312706550833698643 203 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 186019273077586940612525 2954312706550833698643 5022520375346647210223423 79766443076872509863361 108 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 5022520375346647210223423 79766443076872509863361 4255524304732338591074574784818254621 67585198634817523235520443624317923 161 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 4255524304732338591074574784818254621 67585198634817523235520443624317923 114899156232724902116155040289689371663 1824800363140073127359051977856583921 161 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2220 : Basin 212910456211636866599429230285300228002677109127294351 3381391913522726342930221472392241170198527451848561 := by
  have cell0 := extend 114899156232724902116155040289689371663 1824800363140073127359051977856583921 1034092406134138200302527531403976320135 16423203268260658146231467800709255289 203 (by decide) (by decide) (by decide +kernel) block_2208
  have cell1 := extend 1034092406134138200302527531403976320135 16423203268260658146231467800709255289 292058238945516803588040935743518588761098445136551 4638397686588101979328150167890591454318967698009 299 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 292058238945516803588040935743518588761098445136551 4638397686588101979328150167890591454318967698009 344697468737788787605597289665840090157 5474401089420219382077155933569751763 203 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 344697468737788787605597289665840090157 5474401089420219382077155933569751763 83761484903678816200731463076766861659831 1330279464729113309844748891857449678409 203 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 83761484903678816200731463076766861659831 1330279464729113309844748891857449678409 1648677307372963025038291478639558110678802501 26183890704263137277674192438430182020124347 184 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1648677307372963025038291478639558110678802501 26183890704263137277674192438430182020124347 3605657271243943941697624743941818790428606066039 57264168970223481226273458862846808078011946889 297 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3605657271243943941697624743941818790428606066039 57264168970223481226273458862846808078011946889 1916194105890793833645781433104242228103688756204411399 30432527221704537086371993251530170531786747066637049 278 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1916194105890793833645781433104242228103688756204411399 30432527221704537086371993251530170531786747066637049 70970152070081023341507022112984748536878862177723525 1127130637840908780976740490797413723399509150616187 278 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 70970152070081023341507022112984748536878862177723525 1127130637840908780976740490797413723399509150616187 1396905503197184660657040441609362624966022391596828204527 22185312344622607535965183080365494317672538611578408721 365 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1396905503197184660657040441609362624966022391596828204527 22185312344622607535965183080365494317672538611578408721 1018344111832174865311688441814283639569679818610470507724183 16173092699229880893718618465586445357583280647840659957609 283 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1018344111832174865311688441814283639569679818610470507724183 16173092699229880893718618465586445357583280647840659957609 1916194105899156613095230416782318122455931891769154055 30432527221704537086371993251530170531786747066637049 314 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1916194105899156613095230416782318122455931891769154055 30432527221704537086371993251530170531786747066637049 212910456211636866599429230285300228002677109127294351 3381391913522726342930221472392241170198527451848561 260 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2232 : Basin 24022559273031304333724107444679 381520424476945831628649898809 := by
  have cell0 := extend 212910456211636866599429230285300228002677109127294351 3381391913522726342930221472392241170198527451848561 465635167735240090293926012538928473711626183987747402917 7395104114874202511988394360121831439224179537192802907 362 (by decide) (by decide) (by decide +kernel) block_2220
  have cell1 := extend 465635167735240090293926012538928473711626183987747402917 7395104114874202511988394360121831439224179537192802907 753853364153391755410234838114849006224495 11972515182562019788602740026717047105681 278 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 753853364153391755410234838114849006224495 11972515182562019788602740026717047105681 216203033359490648752388054786047 3433683820292512484657849089281 203 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 216203033359490648752388054786047 3433683820292512484657849089281 1220472451551508843764449485 19383245667680019896796723 389 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1220472451551508843764449485 19383245667680019896796723 45202683396134223401492791 717897987691852588770249 108 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 45202683396134223401492791 717897987691852588770249 3102277219399458588995413341412169969045 49269609804781974438694403402127765867 184 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3102277219399458588995413341412169969045 49269609804781974438694403402127765867 5837481901945355379767833149202405 92709463147897837085761925410587 213 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 5837481901945355379767833149202405 92709463147897837085761925410587 157612011353129058163538809615818023 2503155504993241601315571986085849 246 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 157612011353129058163538809615818023 2503155504993241601315571986085849 114899156276469769027447460343521936399 1824800363140073127359051977856583921 221 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 114899156276469769027447460343521936399 1824800363140073127359051977856583921 32952756196790655176219235743 523347633027360537213511521 251 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 32952756196790655176219235743 523347633027360537213511521 889724417497815130495014881221 14130386091738734504764811067 173 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 889724417497815130495014881221 14130386091738734504764811067 24022559273031304333724107444679 381520424476945831628649898809 154 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2244 : Basin 62006424453020639107727 984770902183611232881 := by
  have cell0 := extend 24022559273031304333724107444679 381520424476945831628649898809 72067677823816279484041967547733 1144561273430837494885949696427 154 (by decide) (by decide) (by decide +kernel) block_2232
  have cell1 := extend 72067677823816279484041967547733 1144561273430837494885949696427 216203033480893571417865193070591 3433683820292512484657849089281 154 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 216203033480893571417865193070591 3433683820292512484657849089281 1418508102674055124909166327543694943 22528399544939174411840147874772641 218 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1418508102674055124909166327543694943 22528399544939174411840147874772641 1945827301346931608692265318490103 30903154382632612361920641803529 240 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1945827301346931608692265318490103 30903154382632612361920641803529 1418508102707602816403472287141791327 22528399544939174411840147874772641 173 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1418508102707602816403472287141791327 22528399544939174411840147874772641 648609100461570180185074160066557 10301051460877537453973547267843 221 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 648609100461570180185074160066557 10301051460877537453973547267843 114899156319514318636689232186107167759 1824800363140073127359051977856583921 278 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 114899156319514318636689232186107167759 1824800363140073127359051977856583921 344697468958852440919889041627046284333 5474401089420219382077155933569751763 221 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 344697468958852440919889041627046284333 5474401089420219382077155933569751763 98858268627265453676076810461 1570042899082081611640534563 278 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 98858268627265453676076810461 1570042899082081611640534563 2669173253231315154433426708303 42391158275216203514294433201 154 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2669173253231315154433426708303 42391158275216203514294433201 1220472452416199972219584717 19383245667680019896796723 172 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1220472452416199972219584717 19383245667680019896796723 62006424453020639107727 984770902183611232881 126 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2256 : Basin 3605657282155741187471939562624203396591846026615 57264168970223481226273458862846808078011946889 := by
  have cell0 := extend 62006424453020639107727 984770902183611232881 1674173461638932139461909 26588814358957503287787 203 (by decide) (by decide) (by decide +kernel) block_2244
  have cell1 := extend 1674173461638932139461909 26588814358957503287787 45202683486769165902324023 717897987691852588770249 140 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 45202683486769165902324023 717897987691852588770249 186019273640536894033837 2954312706550833698643 132 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 186019273640536894033837 2954312706550833698643 5022520390546295952598847 79766443076872509863361 108 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 5022520390546295952598847 79766443076872509863361 4255524317610827838023891534435783453 67585198634817523235520443624317923 161 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4255524317610827838023891534435783453 67585198634817523235520443624317923 114899156580444111783786592529362650127 1824800363140073127359051977856583921 161 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 114899156580444111783786592529362650127 1824800363140073127359051977856583921 1034092409263611087311211501561035826311 16423203268260658146231467800709255289 203 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1034092409263611087311211501561035826311 16423203268260658146231467800709255289 292058239829372380495760436056791741860320881943207 4638397686588101979328150167890591454318967698009 299 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 292058239829372380495760436056791741860320881943207 4638397686588101979328150167890591454318967698009 344697469780946416608491946384859925549 5474401089420219382077155933569751763 203 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 344697469780946416608491946384859925549 5474401089420219382077155933569751763 83761485157166120048434864659488681660087 1330279464729113309844748891857449678409 203 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 83761485157166120048434864659488681660087 1330279464729113309844748891857449678409 1648677312362353626672637531992271693743841349 26183890704263137277674192438430182020124347 184 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1648677312362353626672637531992271693743841349 26183890704263137277674192438430182020124347 3605657282155741187471939562624203396591846026615 57264168970223481226273458862846808078011946889 297 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2268 : Basin 3102277228787877250021465251883348487573 49269609804781974438694403402127765867 := by
  have cell0 := extend 3605657282155741187471939562624203396591846026615 57264168970223481226273458862846808078011946889 1916194111689770273737329074659627385587687164092881415 30432527221704537086371993251530170531786747066637049 278 (by decide) (by decide) (by decide +kernel) block_2256
  have cell1 := extend 1916194111689770273737329074659627385587687164092881415 30432527221704537086371993251530170531786747066637049 70970152284857928530082860689110124739989914321740933 1127130637840908780976740490797413723399509150616187 278 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 70970152284857928530082860689110124739989914321740933 1127130637840908780976740490797413723399509150616187 1396905507424638485483778672303238404771857230947522846191 22185312344622607535965183080365494317672538611578408721 365 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1396905507424638485483778672303238404771857230947522846191 22185312344622607535965183080365494317672538611578408721 1018344114913988703610380611990119083048133416497126901497239 16173092699229880893718618465586445357583280647840659957609 283 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1018344114913988703610380611990119083048133416497126901497239 16173092699229880893718618465586445357583280647840659957609 1916194111698133053186778058337703279939930299657624071 30432527221704537086371993251530170531786747066637049 314 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1916194111698133053186778058337703279939930299657624071 30432527221704537086371993251530170531786747066637049 212910456855967582165156746013676356612010265559346575 3381391913522726342930221472392241170198527451848561 260 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 212910456855967582165156746013676356612010265559346575 3381391913522726342930221472392241170198527451848561 465635169144391365236172089436887066980237797104645616805 7395104114874202511988394360121831439224179537192802907 362 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 465635169144391365236172089436887066980237797104645616805 7395104114874202511988394360121831439224179537192802907 753853366434777490039565452359345386226799 11972515182562019788602740026717047105681 278 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 753853366434777490039565452359345386226799 11972515182562019788602740026717047105681 216203034013785687463423808970751 3433683820292512484657849089281 203 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 216203034013785687463423808970751 3433683820292512484657849089281 1220472455245023488161677517 19383245667680019896796723 389 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1220472455245023488161677517 19383245667680019896796723 45202683532931062082871607 717897987691852588770249 108 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 45202683532931062082871607 717897987691852588770249 3102277228787877250021465251883348487573 49269609804781974438694403402127765867 184 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2280 : Basin 648609102424455296318181422620669 10301051460877537453973547267843 := by
  have cell0 := extend 3102277228787877250021465251883348487573 49269609804781974438694403402127765867 5837481919611321424965798512189413 92709463147897837085761925410587 213 (by decide) (by decide) (by decide +kernel) block_2268
  have cell1 := extend 5837481919611321424965798512189413 92709463147897837085761925410587 157612011830110141383883874416467239 2503155504993241601315571986085849 246 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 157612011830110141383883874416467239 2503155504993241601315571986085849 114899156624188978695079012583195214863 1824800363140073127359051977856583921 221 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 114899156624188978695079012583195214863 1824800363140073127359051977856583921 32952756296515550574944392607 523347633027360537213511521 251 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 32952756296515550574944392607 523347633027360537213511521 889724420190387306260594116549 14130386091738734504764811067 173 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 889724420190387306260594116549 14130386091738734504764811067 24022559345730753079394746798535 381520424476945831628649898809 154 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 24022559345730753079394746798535 381520424476945831628649898809 72067678041914625721053885609301 1144561273430837494885949696427 154 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 72067678041914625721053885609301 1144561273430837494885949696427 216203034135188610128900947255295 3433683820292512484657849089281 154 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 216203034135188610128900947255295 3433683820292512484657849089281 1418508106966884873892271910749537887 22528399544939174411840147874772641 218 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1418508106966884873892271910749537887 22528399544939174411840147874772641 1945827307235586957091587106152439 30903154382632612361920641803529 240 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1945827307235586957091587106152439 30903154382632612361920641803529 1418508107000432565386577870347634271 22528399544939174411840147874772641 173 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1418508107000432565386577870347634271 22528399544939174411840147874772641 648609102424455296318181422620669 10301051460877537453973547267843 221 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2292 : Basin 1220472456758232962958164173 19383245667680019896796723 := by
  have cell0 := extend 648609102424455296318181422620669 10301051460877537453973547267843 114899156667233528304320784425780446223 1824800363140073127359051977856583921 278 (by decide) (by decide) (by decide +kernel) block_2280
  have cell1 := extend 114899156667233528304320784425780446223 1824800363140073127359051977856583921 344697470002010069922783698346066119725 5474401089420219382077155933569751763 221 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 344697470002010069922783698346066119725 5474401089420219382077155933569751763 98858268926440139872252281053 1570042899082081611640534563 278 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 98858268926440139872252281053 1570042899082081611640534563 2669173261309031681730164414287 42391158275216203514294433201 154 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2669173261309031681730164414287 42391158275216203514294433201 1220472456109714616616812749 19383245667680019896796723 172 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1220472456109714616616812749 19383245667680019896796723 2669173261737918481443911489359 42391158275216203514294433201 126 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2669173261737918481443911489359 42391158275216203514294433201 32952756319573980667081332127 523347633027360537213511521 126 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 32952756319573980667081332127 523347633027360537213511521 15067561189653286367278525 239299329230617529590083 126 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 15067561189653286367278525 239299329230617529590083 3661417369121777384267645543 58149737003040059690390169 132 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3661417369121777384267645543 58149737003040059690390169 406824152156667528935484143 6461081889226673298932241 132 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 406824152156667528935484143 6461081889226673298932241 3661417369698238136571069031 58149737003040059690390169 153 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3661417369698238136571069031 58149737003040059690390169 1220472456758232962958164173 19383245667680019896796723 132 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2304 : Basin 889724421608696929709129680837 14130386091738734504764811067 := by
  have cell0 := extend 1220472456758232962958164173 19383245667680019896796723 114899156750992643915273418619857339407 1824800363140073127359051977856583921 240 (by decide) (by decide) (by decide +kernel) block_2292
  have cell1 := extend 114899156750992643915273418619857339407 1824800363140073127359051977856583921 133542862484725542036690348251221389316418237909 2120895147045314119491609587512844743630072107 184 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 133542862484725542036690348251221389316418237909 2120895147045314119491609587512844743630072107 472836036025051415693361602086852469 7509466514979724803946715958257547 256 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 472836036025051415693361602086852469 7509466514979724803946715958257547 3661417370851159641177916007 58149737003040059690390169 184 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3661417370851159641177916007 58149737003040059690390169 296574807103507535193394627223 4710128697246244834921603689 132 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 296574807103507535193394627223 4710128697246244834921603689 45202683604988656120799543 717897987691852588770249 126 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 45202683604988656120799543 717897987691852588770249 3102277233733217120850002883736479559061 49269609804781974438694403402127765867 184 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3102277233733217120850002883736479559061 49269609804781974438694403402127765867 5837481928916850864411640349482981 92709463147897837085761925410587 213 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 5837481928916850864411640349482981 92709463147897837085761925410587 157612012081359436248921604023393575 2503155504993241601315571986085849 246 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 157612012081359436248921604023393575 2503155504993241601315571986085849 114899156807349714651691517466644513807 1824800363140073127359051977856583921 221 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 114899156807349714651691517466644513807 1824800363140073127359051977856583921 32952756349045536628593857951 523347633027360537213511521 251 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 32952756349045536628593857951 523347633027360537213511521 889724421608696929709129680837 14130386091738734504764811067 173 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2316 : Basin 2296534249425763548829 36472996377170786403 := by
  have cell0 := extend 889724421608696929709129680837 14130386091738734504764811067 24022559384025112912505207034311 381520424476945831628649898809 154 (by decide) (by decide) (by decide +kernel) block_2304
  have cell1 := extend 24022559384025112912505207034311 381520424476945831628649898809 72067678156797705220385266316629 1144561273430837494885949696427 154 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 72067678156797705220385266316629 1144561273430837494885949696427 216203034479837848626895089377279 3433683820292512484657849089281 154 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 216203034479837848626895089377279 3433683820292512484657849089281 1418508109228128527677611477211874911 22528399544939174411840147874772641 218 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1418508109228128527677611477211874911 22528399544939174411840147874772641 1945827310337430103573534385250295 30903154382632612361920641803529 240 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1945827310337430103573534385250295 30903154382632612361920641803529 1418508109261676219171917436809971295 22528399544939174411840147874772641 173 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1418508109261676219171917436809971295 22528399544939174411840147874772641 648609103458403011812163848986621 10301051460877537453973547267843 221 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 648609103458403011812163848986621 10301051460877537453973547267843 114899156850394264260933289309229745167 1824800363140073127359051977856583921 278 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 114899156850394264260933289309229745167 1824800363140073127359051977856583921 344697470551492277792621212996414016557 5474401089420219382077155933569751763 221 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 344697470551492277792621212996414016557 5474401089420219382077155933569751763 98858269084030098033200677085 1570042899082081611640534563 278 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 98858269084030098033200677085 1570042899082081611640534563 2669173265563960552075771107151 42391158275216203514294433201 154 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2669173265563960552075771107151 42391158275216203514294433201 2296534249425763548829 36472996377170786403 172 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2328 : Basin 2669173296112915537562651973455 42391158275216203514294433201 := by
  have cell0 := extend 2296534249425763548829 36472996377170786403 3661417380113164118586229351 58149737003040059690390169 119 (by decide) (by decide) (by decide +kernel) block_2316
  have cell1 := extend 3661417380113164118586229351 58149737003040059690390169 558057823525254216675079 8862938119652501095929 137 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 558057823525254216675079 8862938119652501095929 62006425086339336706703 984770902183611232881 121 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 62006425086339336706703 984770902183611232881 6889602818646034824151 109418989131512359209 148 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6889602818646034824151 109418989131512359209 3661417413388854390343271015 58149737003040059690390169 172 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 3661417413388854390343271015 58149737003040059690390169 72067678961992154134104086787413 1144561273430837494885949696427 153 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 72067678961992154134104086787413 1144561273430837494885949696427 14838096009005062455315530011610845600222405229 235655016338368235499067731945871638181119123 211 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 14838096009005062455315530011610845600222405229 235655016338368235499067731945871638181119123 1916194137229832196558938552514801833256967846881401351 30432527221704537086371993251530170531786747066637049 243 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1916194137229832196558938552514801833256967846881401351 30432527221704537086371993251530170531786747066637049 133542864086362474080979433596112838643123025365 2120895147045314119491609587512844743630072107 243 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 133542864086362474080979433596112838643123025365 2120895147045314119491609587512844743630072107 61062123499318067700001834915698159096719135 969773729787523602876821942164080815560161 221 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 61062123499318067700001834915698159096719135 969773729787523602876821942164080815560161 344697474480240618170447757430709095469 5474401089420219382077155933569751763 211 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 344697474480240618170447757430709095469 5474401089420219382077155933569751763 2669173296112915537562651973455 42391158275216203514294433201 184 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2340 : Basin 472836047885106122715946897748809589 7509466514979724803946715958257547 := by
  have cell0 := extend 2669173296112915537562651973455 42391158275216203514294433201 648609111290726495911469239721981 10301051460877537453973547267843 153 (by decide) (by decide) (by decide +kernel) block_2328
  have cell1 := extend 648609111290726495911469239721981 10301051460877537453973547267843 17512446006058541209224298647199663 278128389443693511257285776231761 196 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 17512446006058541209224298647199663 278128389443693511257285776231761 8007519893061113095557601134061 127173474825648610542883299603 196 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 8007519893061113095557601134061 127173474825648610542883299603 1945827334533310795336158049083383 30903154382632612361920641803529 153 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1945827334533310795336158049083383 30903154382632612361920641803529 24022559688628072252412093829575 381520424476945831628649898809 153 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 24022559688628072252412093829575 381520424476945831628649898809 10984252258613307244739364661 174449211009120179071170507 126 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 10984252258613307244739364661 174449211009120179071170507 1674173488871636136217877 26588814358957503287787 172 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1674173488871636136217877 26588814358957503287787 10984252284409925910317565749 174449211009120179071170507 132 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 10984252284409925910317565749 174449211009120179071170507 85056825355930949543 1350851717672992089 154 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 85056825355930949543 1350851717672992089 2296534293406228659869 36472996377170786403 148 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2296534293406228659869 36472996377170786403 5022520504042284218148671 79766443076872509863361 119 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 5022520504042284218148671 79766443076872509863361 472836047885106122715946897748809589 7509466514979724803946715958257547 142 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2352 : Basin 20668809756660360131461 328256967394537077627 := by
  have cell0 := extend 472836047885106122715946897748809589 7509466514979724803946715958257547 135608055050293554648572837 2153693963075557766310747 196 (by decide) (by decide) (by decide +kernel) block_2340
  have cell1 := extend 135608055050293554648572837 2153693963075557766310747 1220472500064328010264543437 19383245667680019896796723 121 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1220472500064328010264543437 19383245667680019896796723 15067561800357228806157757 239299329230617529590083 108 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 15067561800357228806157757 239299329230617529590083 6889603020956174334935 109418989131512359209 119 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6889603020956174334935 109418989131512359209 406824169902741220775013103 6461081889226673298932241 121 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 406824169902741220775013103 6461081889226673298932241 558057848356624818368263 8862938119652501095929 100 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 558057848356624818368263 8862938119652501095929 3661417556290383939273949799 58149737003040059690390169 119 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3661417556290383939273949799 58149737003040059690390169 255170484863885870837 4052555153018976267 108 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 255170484863885870837 4052555153018976267 2296534398959344926365 36472996377170786403 86 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2296534398959344926365 36472996377170786403 3150252953851017061 50031545098999707 100 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3150252953851017061 50031545098999707 5022520748350469375092543 79766443076872509863361 100 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 5022520748350469375092543 79766443076872509863361 20668809756660360131461 328256967394537077627 131 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2364 : Basin 50949334167440222580470940589806784753574474001389114693656358179130020879213 809164816771822689786320611221860560835816670552324143733808294394923420563 := by
  have cell0 := extend 20668809756660360131461 328256967394537077627 558057864555729630392071 8862938119652501095929 140 (by decide) (by decide) (by decide +kernel) block_2352
  have cell1 := extend 558057864555729630392071 8862938119652501095929 1220472553449310798347043021 19383245667680019896796723 108 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1220472553449310798347043021 19383245667680019896796723 85056830853489088423 1350851717672992089 132 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 85056830853489088423 1350851717672992089 186019289727491520024493 2954312706550833698643 111 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 186019289727491520024493 2954312706550833698643 296574833267518640055342580375 4710128697246244834921603689 140 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 296574833267518640055342580375 4710128697246244834921603689 1674173616554622934961429 26588814358957503287787 140 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1674173616554622934961429 26588814358957503287787 1623569592511573692886209311210939323337275083865314276703120111733 25785133671514281396116148947909178321838248752307264505595053707 305 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1623569592511573692886209311210939323337275083865314276703120111733 25785133671514281396116148947909178321838248752307264505595053707 82485880839256264525379864137583096132649223622288024665488583 1310020508637620352391208095712502073964245732475093456566329 279 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 82485880839256264525379864137583096132649223622288024665488583 1310020508637620352391208095712502073964245732475093456566329 31956720291853221041202091565102826152009103559505241753091487713151935 507528786056415600719754159741696356908742250191663887263627442114881 302 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 31956720291853221041202091565102826152009103559505241753091487713151935 507528786056415600719754159741696356908742250191663887263627442114881 1887012376524079518797448705657677367201833748351209250925912280232026348311 29969067287845284806900763378587428179104321131567560879029936829441608169 302 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1887012376524079518797448705657677367201833748351209250925912280232026348311 29969067287845284806900763378587428179104321131567560879029936829441608169 69889347279157168713185864962774708172677501940410042142628922931067230389 1109965455105380918774102347355089932559419301169168921445553215905244747 333 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 69889347279157168713185864962774708172677501940410042142628922931067230389 1109965455105380918774102347355089932559419301169168921445553215905244747 50949334167440222580470940589806784753574474001389114693656358179130020879213 809164816771822689786320611221860560835816670552324143733808294394923420563 316 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2376 : Basin 45202688331521962604273975 717897987691852588770249 := by
  have cell0 := extend 50949334167440222580470940589806784753574474001389114693656358179130020879213 809164816771822689786320611221860560835816670552324143733808294394923420563 541189864236549580514375148717918558865484181949345436081783564327 8595044557171427132038716315969726107279416250769088168531684569 330 (by decide) (by decide) (by decide +kernel) block_2364
  have cell1 := extend 541189864236549580514375148717918558865484181949345436081783564327 8595044557171427132038716315969726107279416250769088168531684569 5837482452003669918248466026749925 92709463147897837085761925410587 279 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 5837482452003669918248466026749925 92709463147897837085761925410587 889724501258839895672551327685 14130386091738734504764811067 195 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 889724501258839895672551327685 14130386091738734504764811067 45202687719032413281886519 717897987691852588770249 222 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 45202687719032413281886519 717897987691852588770249 1220472570719718167824629965 19383245667680019896796723 148 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1220472570719718167824629965 19383245667680019896796723 558057878189673814814471 8862938119652501095929 119 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 558057878189673814814471 8862938119652501095929 296574836930530404176390242967 4710128697246244834921603689 148 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 296574836930530404176390242967 4710128697246244834921603689 15067562729135591509472701 239299329230617529590083 108 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 15067562729135591509472701 239299329230617529590083 406824193830776158831618799 6461081889226673298932241 165 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 406824193830776158831618799 6461081889226673298932241 296574837830673868898186019479 4710128697246244834921603689 126 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 296574837830673868898186019479 4710128697246244834921603689 1220472583798171485708550349 19383245667680019896796723 154 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1220472583798171485708550349 19383245667680019896796723 45202688331521962604273975 717897987691852588770249 140 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2388 : Basin 5837482577628317350767330830213093 92709463147897837085761925410587 := by
  have cell0 := extend 45202688331521962604273975 717897987691852588770249 406824195560158415741889263 6461081889226673298932241 154 (by decide) (by decide) (by decide +kernel) block_2376
  have cell1 := extend 406824195560158415741889263 6461081889226673298932241 296574838821609902107770995351 4710128697246244834921603689 148 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 296574838821609902107770995351 4710128697246244834921603689 135608065571026640116245413 2153693963075557766310747 108 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 135608065571026640116245413 2153693963075557766310747 1674173652583419953925397 26588814358957503287787 154 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1674173652583419953925397 26588814358957503287787 1623569627451354557724508310899817486913442732174275568716915390581 25785133671514281396116148947909178321838248752307264505595053707 305 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1623569627451354557724508310899817486913442732174275568716915390581 25785133671514281396116148947909178321838248752307264505595053707 82485882614381035385426554158864311576238496005002107478768839 1310020508637620352391208095712502073964245732475093456566329 279 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 82485882614381035385426554158864311576238496005002107478768839 1310020508637620352391208095712502073964245732475093456566329 31956720979572927803814330775979015045678811381170526863799020186717119 507528786056415600719754159741696356908742250191663887263627442114881 302 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 31956720979572927803814330775979015045678811381170526863799020186717119 507528786056415600719754159741696356908742250191663887263627442114881 1887012417133240483422938818820705445184136325512722671428081365263576898327 29969067287845284806900763378587428179104321131567560879029936829441608169 302 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1887012417133240483422938818820705445184136325512722671428081365263576898327 29969067287845284806900763378587428179104321131567560879029936829441608169 69889348783200167403018832116960933283133152946392020679746296450754287797 1109965455105380918774102347355089932559419301169168921445553215905244747 333 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 69889348783200167403018832116960933283133152946392020679746296450754287797 1109965455105380918774102347355089932559419301169168921445553215905244747 50949335263887568625359173645208542859096643584749977047214923474981885729645 809164816771822689786320611221860560835816670552324143733808294394923420563 316 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 50949335263887568625359173645208542859096643584749977047214923474981885729645 809164816771822689786320611221860560835816670552324143733808294394923420563 541189875883143202127141481947544613390873398052332533419715323943 8595044557171427132038716315969726107279416250769088168531684569 330 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 541189875883143202127141481947544613390873398052332533419715323943 8595044557171427132038716315969726107279416250769088168531684569 5837482577628317350767330830213093 92709463147897837085761925410587 279 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2400 : Basin 98858284514290012294665289949 1570042899082081611640534563 := by
  have cell0 := extend 5837482577628317350767330830213093 92709463147897837085761925410587 889724520406019812227781445573 14130386091738734504764811067 195 (by decide) (by decide) (by decide +kernel) block_2388
  have cell1 := extend 889724520406019812227781445573 14130386091738734504764811067 45202688691809932793913655 717897987691852588770249 222 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 45202688691809932793913655 717897987691852588770249 1220472596984711194649362637 19383245667680019896796723 148 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1220472596984711194649362637 19383245667680019896796723 2296534521005135609501 36472996377170786403 119 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2296534521005135609501 36472996377170786403 62006432348613638167183 984770902183611232881 169 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 62006432348613638167183 984770902183611232881 1220472612198433685860319437 19383245667680019896796723 172 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1220472612198433685860319437 19383245667680019896796723 1674173684671567298940181 26588814358957503287787 121 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1674173684671567298940181 26588814358957503287787 186019299297640728186797 2954312706550833698643 172 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 186019299297640728186797 2954312706550833698643 255170510152653309685 4052555153018976267 169 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 255170510152653309685 4052555153018976267 558057908096390090321671 8862938119652501095929 121 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 558057908096390090321671 8862938119652501095929 406824215614757925166885615 6461081889226673298932241 121 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 406824215614757925166885615 6461081889226673298932241 98858284514290012294665289949 1570042899082081611640534563 140 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2412 : Basin 15067565711203128255985085 239299329230617529590083 := by
  have cell0 := extend 98858284514290012294665289949 1570042899082081611640534563 10984253867715324163779790645 174449211009120179071170507 165 (by decide) (by decide) (by decide +kernel) block_2400
  have cell1 := extend 10984253867715324163779790645 174449211009120179071170507 5022521208896307831859007 79766443076872509863361 156 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 5022521208896307831859007 79766443076872509863361 135608073216661063763616677 2153693963075557766310747 154 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 135608073216661063763616677 2153693963075557766310747 6889603914859127716823 109418989131512359209 140 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6889603914859127716823 109418989131512359209 186019307952996262039469 2954312706550833698643 121 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 186019307952996262039469 2954312706550833698643 9450759961064678959 150094635296999121 105 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 9450759961064678959 150094635296999121 85056844047628621735 1350851717672992089 100 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 85056844047628621735 1350851717672992089 116676055689141887 1853020188851841 111 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 116676055689141887 1853020188851841 2296534816361446620829 36472996377170786403 129 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2296534816361446620829 36472996377170786403 62006441167658965605007 984770902183611232881 111 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 62006441167658965605007 984770902183611232881 3150253641045784421 50031545098999707 111 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3150253641045784421 50031545098999707 15067565711203128255985085 239299329230617529590083 138 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2424 : Basin 100389677 1594323 := by
  have cell0 := extend 15067565711203128255985085 239299329230617529590083 6889605110990339783639 109418989131512359209 100 (by decide) (by decide) (by decide +kernel) block_2412
  have cell1 := extend 6889605110990339783639 109418989131512359209 85056859303352457127 1350851717672992089 111 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 85056859303352457127 1350851717672992089 406824356428291665767803631 6461081889226673298932241 111 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 406824356428291665767803631 6461081889226673298932241 20668818781039484056453 328256967394537077627 105 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 20668818781039484056453 328256967394537077627 9450763122160608815 150094635296999121 154 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 9450763122160608815 150094635296999121 5927759763125 94143178827 89 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5927759763125 94143178827 160050184693015 2541865828329 64 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 160050184693015 2541865828329 17783413507103 282429536481 64 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 17783413507103 282429536481 350032050120514429 5559060566555523 69 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 350032050120514429 5559060566555523 219549143407 3486784401 69 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 219549143407 3486784401 5927843649205 94143178827 53 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 5927843649205 94143178827 100389677 1594323 47 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2436 : Basin 309375047 4782969 := by
  have cell0 := extend 100389677 1594323 137717 2187 37 (by decide) (by decide) (by decide +kernel) block_2424
  have cell1 := extend 137717 2187 1239965 19683 15 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1239965 19683 63 1 16 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 63 1 127 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 127 2 191 3 4 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 191 3 64 1 2 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 64 1 129 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 129 2 194 3 2 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 194 3 141445 2187 18 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 141445 2187 5239 81 13 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 5239 81 6089201246965 94143178827 59 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 6089201246965 94143178827 309375047 4782969 64 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2448 : Basin 3829715 59049 := by
  have cell0 := extend 309375047 4782969 8353388413 129140163 27 (by decide) (by decide) (by decide +kernel) block_2436
  have cell1 := extend 8353388413 129140163 75182592869 1162261467 35 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 75182592869 1162261467 3819799 59049 40 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3819799 59049 141493 2187 18 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 141493 2187 1273693 19683 15 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1273693 19683 15725 243 27 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 15725 243 141589 2187 18 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 141589 2187 583 9 13 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 583 9 15745 243 8 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 15745 243 47267 729 10 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 47267 729 425467 6561 13 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 425467 6561 3829715 59049 29 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2460 : Basin 425723 6561 := by
  have cell0 := extend 3829715 59049 141865 2187 23 (by decide) (by decide) (by decide +kernel) block_2448
  have cell1 := extend 141865 2187 8377151633 129140163 32 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 8377151633 129140163 13355938986723971 205891132094649 100 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13355938986723971 205891132094649 3830483 59049 64 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3830483 59049 360614637320438737 5559060566555523 58 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 360614637320438737 5559060566555523 419136478711829248328328907 6461081889226673298932241 105 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 419136478711829248328328907 6461081889226673298932241 930833993 14348907 110 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 930833993 14348907 8377768081 129140163 31 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 8377768081 129140163 75402009881 1162261467 48 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 75402009881 1162261467 103433281 1594323 56 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 103433281 1594323 11493497 177147 27 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 11493497 177147 425723 6561 21 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2472 : Basin 133 2 := by
  have cell0 := extend 425723 6561 3832019 59049 29 (by decide) (by decide) (by decide +kernel) block_2460
  have cell1 := extend 3832019 59049 310446787 4782969 23 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 310446787 4782969 1277681 19683 27 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1277681 19683 34498411 531441 48 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 34498411 531441 1753 27 21 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1753 27 65 1 5 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 65 1 131 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 131 2 1769 27 7 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1769 27 5311 81 8 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 5311 81 197 3 7 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 197 3 66 1 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 66 1 133 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2484 : Basin 509665539756085 7625597484987 := by
  have cell0 := extend 133 2 200 3 2 (by decide) (by decide) (by decide +kernel) block_2472
  have cell1 := extend 200 3 1801 27 8 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1801 27 601 9 5 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 601 9 371224341974345453 5559060566555523 73 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 371224341974345453 5559060566555523 6286739430565 94143178827 58 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 6286739430565 94143178827 106467229 1594323 40 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 106467229 1594323 958467205 14348907 27 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 958467205 14348907 698737272509 10460353203 42 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 698737272509 10460353203 509379740094517 7625597484987 77 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 509379740094517 7625597484987 11833333 177147 54 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 11833333 177147 35516383 531441 26 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 35516383 531441 509665539756085 7625597484987 45 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2496 : Basin 68 1 := by
  have cell0 := extend 509665539756085 7625597484987 319680215 4782969 43 (by decide) (by decide) (by decide +kernel) block_2484
  have cell1 := extend 319680215 4782969 77682816533 1162261467 54 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 77682816533 1162261467 8631890093 129140163 31 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 8631890093 129140163 77691205141 1162261467 34 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 77691205141 1162261467 438575 6561 32 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 438575 6561 1805 27 26 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1805 27 67 1 5 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 67 1 135 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 135 2 1825 27 5 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1825 27 49315 729 10 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 49315 729 203 3 18 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 203 3 68 1 2 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2508 : Basin 212 3 := by
  have cell0 := extend 68 1 137 2 1 (by decide) (by decide) (by decide +kernel) block_2496
  have cell1 := extend 137 2 206 3 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 206 3 619 9 5 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 619 9 69 1 4 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 69 1 139 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 139 2 1368253 19683 15 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1368253 19683 1877 27 20 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1877 27 5639 81 7 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 5639 81 209 3 8 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 209 3 70 1 2 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 70 1 141 2 1 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 141 2 212 3 2 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2520 : Basin 393897371194916285 5559060566555523 := by
  have cell0 := extend 212 3 637 9 4 (by decide) (by decide) (by decide +kernel) block_2508
  have cell1 := extend 637 9 5735 81 13 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 5735 81 37629175 531441 34 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 37629175 531441 154861 2187 26 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 154861 2187 4182527 59049 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4182527 59049 37646839 531441 21 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 37646839 531441 464839 6561 21 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 464839 6561 1913 27 18 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1913 27 3050034815 43046721 27 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3050034815 43046721 12552005 177147 27 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 12552005 177147 3545058748568202149 50031545098999707 66 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3545058748568202149 50031545098999707 393897371194916285 5559060566555523 62 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2532 : Basin 14589666403895111 205891132094649 := by
  have cell0 := extend 393897371194916285 5559060566555523 3545093932940290981 50031545098999707 126 (by decide) (by decide) (by decide +kernel) block_2520
  have cell1 := extend 3545093932940290981 50031545098999707 51655 729 91 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 51655 729 1394717 19683 24 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1394717 19683 37657615 531441 23 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 37657615 531441 112974893 1594323 23 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 112974893 1594323 1621068928270543 22876792454961 75 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1621068928270543 22876792454961 247076660335 3486784401 81 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 247076660335 3486784401 1016778133 14348907 100 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1016778133 14348907 60039744918877 847288609443 62 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 60039744918877 847288609443 540357972705349 7625597484987 127 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 540357972705349 7625597484987 20013259491103 282429536481 80 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 20013259491103 282429536481 14589666403895111 205891132094649 108 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2544 : Basin 203018025250770834621336983193715477523248583428879672753015714061 2865014852390475710679572105323242035759805416923029389510561523 := by
  have cell0 := extend 14589666403895111 205891132094649 23260640737996027315333 328256967394537077627 118 (by decide) (by decide) (by decide +kernel) block_2532
  have cell1 := extend 23260640737996027315333 328256967394537077627 31907600498333051789 450283905890997363 183 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 31907600498333051789 450283905890997363 1373517576709691449057622477 19383245667680019896796723 116 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1373517576709691449057622477 19383245667680019896796723 37084974579232119656803735711 523347633027360537213511521 116 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 37084974579232119656803735711 523347633027360537213511521 4120552731281995851779714407 58149737003040059690390169 210 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4120552731281995851779714407 58149737003040059690390169 59125427929887162963684633295706125 834385168331080533771857328695283 219 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 59125427929887162963684633295706125 834385168331080533771857328695283 1827162227256535497606461547170074870375157992272670143392149338485 25785133671514281396116148947909178321838248752307264505595053707 314 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1827162227256535497606461547170074870375157992272670143392149338485 25785133671514281396116148947909178321838248752307264505595053707 49333380135929523426456193551308738194183566409729331349832399343447 696198609130885597695136021593547814689632716312296141651066450089 306 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 49333380135929523426456193551308738194183566409729331349832399343447 696198609130885597695136021593547814689632716312296141651066450089 35964034119093039416673680620673543613951204796790626851069053061164735 507528786056415600719754159741696356908742250191663887263627442114881 352 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 35964034119093039416673680620673543613951204796790626851069053061164735 507528786056415600719754159741696356908742250191663887263627442114881 79869685877247066527123611989196751191603332642370949 1127130637840908780976740490797413723399509150616187 428 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 79869685877247066527123611989196751191603332642370949 1127130637840908780976740490797413723399509150616187 3438128084315521588729654418760560287567441970070251295607237 48519278097689642681155855396759336072749841943521979872827 333 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3438128084315521588729654418760560287567441970070251295607237 48519278097689642681155855396759336072749841943521979872827 203018025250770834621336983193715477523248583428879672753015714061 2865014852390475710679572105323242035759805416923029389510561523 333 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2556 : Basin 1572075027123518552012958129576283343176022790507819708655 22185312344622607535965183080365494317672538611578408721 := by
  have cell0 := extend 203018025250770834621336983193715477523248583428879672753015714061 2865014852390475710679572105323242035759805416923029389510561523 2156481518686019245376064564694898777771300111992546567 30432527221704537086371993251530170531786747066637049 311 (by decide) (by decide) (by decide +kernel) block_2544
  have cell1 := extend 2156481518686019245376064564694898777771300111992546567 30432527221704537086371993251530170531786747066637049 235960027855414046493043680861949266494605178806072469236058009708078288159 3329896365316142756322307042065269797678257903507506764336659647715734241 325 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 235960027855414046493043680861949266494605178806072469236058009708078288159 3329896365316142756322307042065269797678257903507506764336659647715734241 10314384252948491188187006825998483498805660798108996122582351 145557834293068928043467566190278008218249525830565939618481 378 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 10314384252948491188187006825998483498805660798108996122582351 145557834293068928043467566190278008218249525830565939618481 382014231590691625033024932920861442941101864203201967190749 5391030899743293631239539488528815119194426882613553319203 333 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 382014231590691625033024932920861442941101864203201967190749 5391030899743293631239539488528815119194426882613553319203 2506395373466667873311155685211054705419906004671717619271062013 35370553733215749514562618584237555997034634776827523327290883 299 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2506395373466667873311155685211054705419906004671717619271062013 35370553733215749514562618584237555997034634776827523327290883 10314384252949587314415005003187136262430198010373738071989583 145557834293068928043467566190278008218249525830565939618481 299 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 10314384252949587314415005003187136262430198010373738071989583 145557834293068928043467566190278008218249525830565939618481 1146042694772257562803741161627359789427395127987062893140119 16173092699229880893718618465586445357583280647840659957609 294 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1146042694772257562803741161627359789427395127987062893140119 16173092699229880893718618465586445357583280647840659957609 5481486681772350134905172653835863801888663420539572107464411769951 77355401014542844188348446843727534965514746256921793516785161121 447 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 5481486681772350134905172653835863801888663420539572107464411769951 77355401014542844188348446843727534965514746256921793516785161121 19408333668179748394684213738039472929509863098309414207 273892744995340833777347939263771534786080723599733441 325 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 19408333668179748394684213738039472929509863098309414207 273892744995340833777347939263771534786080723599733441 67672675083641027991040849735599293678954777267081765220109854127 955004950796825236893190701774414011919935138974343129836853841 278 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 67672675083641027991040849735599293678954777267081765220109854127 955004950796825236893190701774414011919935138974343129836853841 6469444556063632922427826349870080262882062426354134805 91297581665113611259115979754590511595360241199911147 397 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 6469444556063632922427826349870080262882062426354134805 91297581665113611259115979754590511595360241199911147 1572075027123518552012958129576283343176022790507819708655 22185312344622607535965183080365494317672538611578408721 246 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2568 : Basin 22557558361220729977208582438531393390833002787143815398030598629 318334983598941745631063567258138003973311712991447709945617947 := by
  have cell0 := extend 1572075027123518552012958129576283343176022790507819708655 22185312344622607535965183080365494317672538611578408721 30943152758872315566609544281641659123751518050224962117720045 436673502879206784130402698570834024654748577491697818855443 474 (by decide) (by decide) (by decide +kernel) block_2556
  have cell1 := extend 30943152758872315566609544281641659123751518050224962117720045 436673502879206784130402698570834024654748577491697818855443 203018025250962794086241142818109202972638396592130575871666254093 2865014852390475710679572105323242035759805416923029389510561523 302 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 203018025250962794086241142818109202972638396592130575871666254093 2865014852390475710679572105323242035759805416923029389510561523 835465124489564212311556342827670425819952717620231224638785023 11790184577738583171520872861412518665678211592275841109096961 319 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 835465124489564212311556342827670425819952717620231224638785023 11790184577738583171520872861412518665678211592275841109096961 22557558361218607876831177967494161640455898744199274983978197477 318334983598941745631063567258138003973311712991447709945617947 299 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 22557558361218607876831177967494161640455898744199274983978197477 318334983598941745631063567258138003973311712991447709945617947 1128589498472636723918042562528681290915956623214982476404567737147719221224233127 15926791088519786003064148590679881418931379526481396121112548658575277686941529 474 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1128589498472636723918042562528681290915956623214982476404567737147719221224233127 15926791088519786003064148590679881418931379526481396121112548658575277686941529 67672675083658816785846787591658966067905099180222080301782607279 955004950796825236893190701774414011919935138974343129836853841 425 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 67672675083658816785846787591658966067905099180222080301782607279 955004950796825236893190701774414011919935138974343129836853841 5481486681776441981692774390842964761310285510236219143540439575647 77355401014542844188348446843727534965514746256921793516785161121 302 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 5481486681776441981692774390842964761310285510236219143540439575647 77355401014542844188348446843727534965514746256921793516785161121 10314384252958412856628068695826022164472316872088091327601999 145557834293068928043467566190278008218249525830565939618481 400 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 10314384252958412856628068695826022164472316872088091327601999 145557834293068928043467566190278008218249525830565939618481 278488374829880070132232516593139005810417988112417777710339925 3930061525912861057173624287137506221892737197425280369698987 299 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 278488374829880070132232516593139005810417988112417777710339925 3930061525912861057173624287137506221892737197425280369698987 609054075752948859196476181217082877396292989567745090103627109159 8595044557171427132038716315969726107279416250769088168531684569 311 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 609054075752948859196476181217082877396292989567745090103627109159 8595044557171427132038716315969726107279416250769088168531684569 7519186120406785277596475242461444415838609139563594493099865591 106111661199647248543687855752712667991103904330482569981872649 302 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7519186120406785277596475242461444415838609139563594493099865591 106111661199647248543687855752712667991103904330482569981872649 22557558361220729977208582438531393390833002787143815398030598629 318334983598941745631063567258138003973311712991447709945617947 314 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2580 : Basin 41799611054545850635258459310394190486076529975167045844159838395463475344231013 589881151426658740854227725580736348849310352832644300781946246613899173590427 := by
  have cell0 := extend 22557558361220729977208582438531393390833002787143815398030598629 318334983598941745631063567258138003973311712991447709945617947 323676307072228713225705888988732495412355157080432294976194499175343287 4567759074507740406477787437675267212178680251724974985372646979033929 314 (by decide) (by decide) (by decide +kernel) block_2568
  have cell1 := extend 323676307072228713225705888988732495412355157080432294976194499175343287 4567759074507740406477787437675267212178680251724974985372646979033929 16444460045329924874295307925868385826790042994355244510401160463645 232066203043628532565045340531182604896544238770765380550355483363 314 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 16444460045329924874295307925868385826790042994355244510401160463645 232066203043628532565045340531182604896544238770765380550355483363 203018025250987318083715555369076660804131375821200402419737391373 2865014852390475710679572105323242035759805416923029389510561523 314 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 203018025250987318083715555369076660804131375821200402419737391373 2865014852390475710679572105323242035759805416923029389510561523 107892102357410010346724066036662786608542686233533503874868061253520445 1522586358169246802159262479225089070726226750574991661790882326344643 333 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 107892102357410010346724066036662786608542686233533503874868061253520445 1522586358169246802159262479225089070726226750574991661790882326344643 78653342618551900877472141064901327225390749343318707879155146525334739381 1109965455105380918774102347355089932559419301169168921445553215905244747 314 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 78653342618551900877472141064901327225390749343318707879155146525334739381 1109965455105380918774102347355089932559419301169168921445553215905244747 599778731657850200248433530656008631264120034438985009543975874982613741154640157348407 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 462 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 599778731657850200248433530656008631264120034438985009543975874982613741154640157348407 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 77455523170228035378800813703358057887472878895903445344839724032045915648190519736074529436389 1093061682616768598101980749118434678309602685816438255039403134728775682721408160470718926107 506 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 77455523170228035378800813703358057887472878895903445344839724032045915648190519736074529436389 1093061682616768598101980749118434678309602685816438255039403134728775682721408160470718926107 2468225233159877402780314667260137306821254577305624794682560041957189033365413321389 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 474 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2468225233159877402780314667260137306821254577305624794682560041957189033365413321389 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 5398008584920651923016462844738943961485307899798810503790189887825288385735935332623343 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 535 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 5398008584920651923016462844738943961485307899798810503790189887825288385735935332623343 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 13933203684848614042317165475971556374570000868066930212865999221173732929192823 196627050475552913618075908526912116283103450944214766927315415537966391196809 436 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 13933203684848614042317165475971556374570000868066930212865999221173732929192823 196627050475552913618075908526912116283103450944214766927315415537966391196809 971028921216690289279945825163738949345303651341377038072420190782762533 13703277223523221219433362313025801636536040755174924956117940937101787 474 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 971028921216690289279945825163738949345303651341377038072420190782762533 13703277223523221219433362313025801636536040755174924956117940937101787 41799611054545850635258459310394190486076529975167045844159838395463475344231013 589881151426658740854227725580736348849310352832644300781946246613899173590427 474 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2592 : Basin 2506395373469084319373473710465089864995026116709961463837872637 35370553733215749514562618584237555997034634776827523327290883 := by
  have cell0 := extend 41799611054545850635258459310394190486076529975167045844159838395463475344231013 589881151426658740854227725580736348849310352832644300781946246613899173590427 19112762256308116548865361861834766608500441129288094306224196342345829443279 269721605590607563262106870407286853611938890184108047911269431464974473521 474 (by decide) (by decide) (by decide +kernel) block_2580
  have cell1 := extend 19112762256308116548865361861834766608500441129288094306224196342345829443279 269721605590607563262106870407286853611938890184108047911269431464974473521 516044580920319159674869124341460902765208649220079366445677251505680077379541 7282483350946404208076885500996745047522350034970917293604274649554310785067 352 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 516044580920319159674869124341460902765208649220079366445677251505680077379541 7282483350946404208076885500996745047522350034970917293604274649554310785067 376196499490912669151328183798706417905491861748622769683055573583319381217582477 5308930362839928667688049530226627139643793175493798707037516219525092562313843 474 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 376196499490912669151328183798706417905491861748622769683055573583319381217582477 5308930362839928667688049530226627139643793175493798707037516219525092562313843 26217780872850640949109404972761333550217910190050388079133067383151844839 369988485035126972924700782451696644186473100389722973815184405301748249 425 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 26217780872850640949109404972761333550217910190050388079133067383151844839 369988485035126972924700782451696644186473100389722973815184405301748249 11988011373045562154064597082789583786183061671491931074946663458754453 169176262018805200239918053247232118969580750063887962421209147371627 474 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 11988011373045562154064597082789583786183061671491931074946663458754453 169176262018805200239918053247232118969580750063887962421209147371627 172014860306773123747981865801511946028471362023727130851727370563711652011335 2427494450315468069358961833665581682507450011656972431201424883184770261689 428 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 172014860306773123747981865801511946028471362023727130851727370563711652011335 2427494450315468069358961833665581682507450011656972431201424883184770261689 2913086763650072878473987091537399014187210575229780022002988877234342511 41109831670569663658300086939077404909608122265524774868353822811305361 387 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2913086763650072878473987091537399014187210575229780022002988877234342511 41109831670569663658300086939077404909608122265524774868353822811305361 5481486681776669560881733009721775766297696758962907886732301626463 77355401014542844188348446843727534965514746256921793516785161121 333 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 5481486681776669560881733009721775766297696758962907886732301626463 77355401014542844188348446843727534965514746256921793516785161121 835465124489663594422894844226108276388577424865567828051707391 11790184577738583171520872861412518665678211592275841109096961 302 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 835465124489663594422894844226108276388577424865567828051707391 11790184577738583171520872861412518665678211592275841109096961 8739260290950270316097304086687392314856939040558031216170634736090586957 123329495011708990974900260817232214728824366796574324605061468433916083 400 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 8739260290950270316097304086687392314856939040558031216170634736090586957 123329495011708990974900260817232214728824366796574324605061468433916083 7519186120407065885910842775821739523326490665903368432148116983 106111661199647248543687855752712667991103904330482569981872649 314 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7519186120407065885910842775821739523326490665903368432148116983 106111661199647248543687855752712667991103904330482569981872649 2506395373469084319373473710465089864995026116709961463837872637 35370553733215749514562618584237555997034634776827523327290883 299 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2604 : Basin 145746231792863691558208081379338673481051629490736892092117841313295683672548768515836469 2056788397238392593160822648456620167261469637864670311548042275113842708261892026529227 := by
  have cell0 := extend 2506395373469084319373473710465089864995026116709961463837872637 35370553733215749514562618584237555997034634776827523327290883 1548133742761021151711301778835176545556836132316320654374184799130022712444799 21847450052839212624230656502990235142567050104912751880812823948662932355201 389 (by decide) (by decide) (by decide +kernel) block_2592
  have cell1 := extend 1548133742761021151711301778835176545556836132316320654374184799130022712444799 21847450052839212624230656502990235142567050104912751880812823948662932355201 274247248128886638420981716237721630107218779863897161023809621389017222255183341189 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 436 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 274247248128886638420981716237721630107218779863897161023809621389017222255183341189 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 30471916458765185042325375932040158308248207431503092740106004881065522595421510045 430023359390034222082732011948356798311147247214997695270038813781532497547421283 375 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 30471916458765185042325375932040158308248207431503092740106004881065522595421510045 430023359390034222082732011948356798311147247214997695270038813781532497547421283 5398008584920876761651930926359523350392722092754179516543183329644143846862300171117551 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 474 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 5398008584920876761651930926359523350392722092754179516543183329644143846862300171117551 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 599778731657875220278646002628618283144989965068777110553185604344057068007008370299447 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 474 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 599778731657875220278646002628618283144989965068777110553185604344057068007008370299447 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 5398008584920877203363697120955605746217097278483808473414157548548883377263850494272495 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 378 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5398008584920877203363697120955605746217097278483808473414157548548883377263850494272495 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 318747008930992878228781540364281369850035027301198998762480334646849668681077976017263325895 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 425 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 318747008930992878228781540364281369850035027301198998762480334646849668681077976017263325895 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 106249002976997628488595705898847861274407196781397746530618125416461640382392325503944642797 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 405 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 106249002976997628488595705898847861274407196781397746530618125416461640382392325503944642797 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 2868723080378935976429089636601154468382180876140733397156063427846999542790691789101075958015 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 486 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2868723080378935976429089636601154468382180876140733397156063427846999542790691789101075958015 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 697099708532081448293457422034522697842561173353969423878962615580130218949932473163044199074317 9837555143550917382917826742065912104786424172347944295354628212558981144492673444236470334963 481 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 697099708532081448293457422034522697842561173353969423878962615580130218949932473163044199074317 9837555143550917382917826742065912104786424172347944295354628212558981144492673444236470334963 318747008930992892702792695028805797796408153387187480421228417851920173613275977006404530887 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 486 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 318747008930992892702792695028805797796408153387187480421228417851920173613275977006404530887 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 145746231792863691558208081379338673481051629490736892092117841313295683672548768515836469 2056788397238392593160822648456620167261469637864670311548042275113842708261892026529227 405 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2616 : Basin 66642081295319605444925902368076198017486692564285047516555415515752317258056702201919 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 := by
  have cell0 := extend 145746231792863691558208081379338673481051629490736892092117841313295683672548768515836469 2056788397238392593160822648456620167261469637864670311548042275113842708261892026529227 22214027098439825018245065813078836393445809751295582598594717841005537381748228173845 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 417 (by decide) (by decide) (by decide +kernel) block_2604
  have cell1 := extend 22214027098439825018245065813078836393445809751295582598594717841005537381748228173845 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 956241026792978689873564226577194183788054866397614865242612282927509029055617774554711906389 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 375 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 956241026792978689873564226577194183788054866397614865242612282927509029055617774554711906389 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 1311716086135773323381413140811004345240210058756690442315225335184546001172637642457193437 18511095575145533338447403836109581505353226740782032803932380476024584374357028238763043 375 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1311716086135773323381413140811004345240210058756690442315225335184546001172637642457193437 18511095575145533338447403836109581505353226740782032803932380476024584374357028238763043 35416334325665881992862397718229059188106472537366342201690472050775008427317154000897536079 499799580528929400138079903574958700644537122001114885706174272852663778107639762446602161 375 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 35416334325665881992862397718229059188106472537366342201690472050775008427317154000897536079 499799580528929400138079903574958700644537122001114885706174272852663778107639762446602161 199926243885958452771190979479964677280035736869762053191788349250596057085830948761789 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 425 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 199926243885958452771190979479964677280035736869762053191788349250596057085830948761789 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 235960027855665608110117764424281572952222531329020465150475126514189323551 3329896365316142756322307042065269797678257903507506764336659647715734241 427 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 235960027855665608110117764424281572952222531329020465150475126514189323551 3329896365316142756322307042065269797678257903507506764336659647715734241 41799611054547600785992453757654097643326193667860901868325502707391038264232549 589881151426658740854227725580736348849310352832644300781946246613899173590427 427 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 41799611054547600785992453757654097643326193667860901868325502707391038264232549 589881151426658740854227725580736348849310352832644300781946246613899173590427 1548133742761022495111506779351046898637145329528256362935887601544833024395135 21847450052839212624230656502990235142567050104912751880812823948662932355201 409 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1548133742761022495111506779351046898637145329528256362935887601544833024395135 21847450052839212624230656502990235142567050104912751880812823948662932355201 30471916458765217197663433976421412829980935199346576591784926620785519511910504861 430023359390034222082732011948356798311147247214997695270038813781532497547421283 375 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 30471916458765217197663433976421412829980935199346576591784926620785519511910504861 430023359390034222082732011948356798311147247214997695270038813781532497547421283 2123640250700993686867148397799085240494187464286389230760263704213374514711 29969067287845284806900763378587428179104321131567560879029936829441608169 474 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2123640250700993686867148397799085240494187464286389230760263704213374514711 29969067287845284806900763378587428179104321131567560879029936829441608169 2468225233159984875608637362479578635110184000379042319049535969443674330852157577901 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 541 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2468225233159984875608637362479578635110184000379042319049535969443674330852157577901 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 66642081295319605444925902368076198017486692564285047516555415515752317258056702201919 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 474 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2628 : Basin 30943152758878161573158867893314473863082383182303585847891949 436673502879206784130402698570834024654748577491697818855443 := by
  have cell0 := extend 66642081295319605444925902368076198017486692564285047516555415515752317258056702201919 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 376196499490929136083872994529451242258626402871939027447628495843448178541534605 5308930362839928667688049530226627139643793175493798707037516219525092562313843 409 (by decide) (by decide) (by decide +kernel) block_2616
  have cell1 := extend 376196499490929136083872994529451242258626402871939027447628495843448178541534605 5308930362839928667688049530226627139643793175493798707037516219525092562313843 57338286768926932389447839315952936178916971370139070651518722112502571185261 809164816771822689786320611221860560835816670552324143733808294394923420563 427 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 57338286768926932389447839315952936178916971370139070651518722112502571185261 809164816771822689786320611221860560835816670552324143733808294394923420563 26217780872851823508793321546602149325918744656702414027996890878956330471 369988485035126972924700782451696644186473100389722973815184405301748249 394 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 26217780872851823508793321546602149325918744656702414027996890878956330471 369988485035126972924700782451696644186473100389722973815184405301748249 318747008930994114366430406565933439217033305500735450594814441311049899028670236253705138887 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 427 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 318747008930994114366430406565933439217033305500735450594814441311049899028670236253705138887 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 19112762256308990586476641220404895652329411242874277481830689930309012022991 269721605590607563262106870407286853611938890184108047911269431464974473521 386 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 19112762256308990586476641220404895652329411242874277481830689930309012022991 269721605590607563262106870407286853611938890184108047911269431464974473521 516044580920343568587147973553953260097485382232857983377361444908274998925269 7282483350946404208076885500996745047522350034970917293604274649554310785067 389 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 516044580920343568587147973553953260097485382232857983377361444908274998925269 7282483350946404208076885500996745047522350034970917293604274649554310785067 22214027098439953283403373337112029917473928198218245512917729926221311279169573695509 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 427 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 22214027098439953283403373337112029917473928198218245512917729926221311279169573695509 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 4504018301781851308126894448873037857722352490034707604879473007689837391183337472860145209163625365960620066215966131421 63561249372265538529922170457092502567086808783049445812347884970295415011324387718793675882080296992140679259510242083 486 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4504018301781851308126894448873037857722352490034707604879473007689837391183337472860145209163625365960620066215966131421 63561249372265538529922170457092502567086808783049445812347884970295415011324387718793675882080296992140679259510242083 103037491903209318483174191935801651722637442846329685391259086843001579300755780251074922925513890622829903195010671532809474770096461 1454077510067338869372316944847370699315973030897976908309312512336980481738317971337352174999857054574561953999845406588476984323763 562 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 103037491903209318483174191935801651722637442846329685391259086843001579300755780251074922925513890622829903195010671532809474770096461 1454077510067338869372316944847370699315973030897976908309312512336980481738317971337352174999857054574561953999845406588476984323763 49333380135992310854367282333293291426881431511966723650301260222295 696198609130885597695136021593547814689632716312296141651066450089 668 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 49333380135992310854367282333293291426881431511966723650301260222295 696198609130885597695136021593547814689632716312296141651066450089 609054075752997404434861764488413930991696493624525981558974599975 8595044557171427132038716315969726107279416250769088168531684569 314 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 609054075752997404434861764488413930991696493624525981558974599975 8595044557171427132038716315969726107279416250769088168531684569 30943152758878161573158867893314473863082383182303585847891949 436673502879206784130402698570834024654748577491697818855443 314 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2640 : Basin 37084974583843805675231123615 523347633027360537213511521 := by
  have cell0 := extend 30943152758878161573158867893314473863082383182303585847891949 436673502879206784130402698570834024654748577491697818855443 203018025251001149735211255034294540477388202723698426165324116237 2865014852390475710679572105323242035759805416923029389510561523 302 (by decide) (by decide) (by decide +kernel) block_2628
  have cell1 := extend 203018025251001149735211255034294540477388202723698426165324116237 2865014852390475710679572105323242035759805416923029389510561523 14148675244114521463502035085948666660523104104843142871143 199667811101603467823686647723289448859052847504205678489 319 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 14148675244114521463502035085948666660523104104843142871143 199667811101603467823686647723289448859052847504205678489 235960027855675501739582525858756713777312366618753566229827155218748919071 3329896365316142756322307042065269797678257903507506764336659647715734241 325 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 235960027855675501739582525858756713777312366618753566229827155218748919071 3329896365316142756322307042065269797678257903507506764336659647715734241 10314384252959920030191566189460419714456055538952111508036943 145557834293068928043467566190278008218249525830565939618481 378 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 10314384252959920030191566189460419714456055538952111508036943 145557834293068928043467566190278008218249525830565939618481 382014231591114915477638242678710932409635002752946981466845 5391030899743293631239539488528815119194426882613553319203 333 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 382014231591114915477638242678710932409635002752946981466845 5391030899743293631239539488528815119194426882613553319203 2506395373469445081918263610532305205822951926696594657936527869 35370553733215749514562618584237555997034634776827523327290883 299 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2506395373469445081918263610532305205822951926696594657936527869 35370553733215749514562618584237555997034634776827523327290883 10314384252961016156419564366649072478080592751216853457444175 145557834293068928043467566190278008218249525830565939618481 299 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 10314384252961016156419564366649072478080592751216853457444175 145557834293068928043467566190278008218249525830565939618481 1596386554109371251658714357333477727 22528399544939174411840147874772641 294 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1596386554109371251658714357333477727 22528399544939174411840147874772641 177376283792079340530283158236530727 2503155504993241601315571986085849 268 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 177376283792079340530283158236530727 2503155504993241601315571986085849 9011648823468216409459552902893 127173474825648610542883299603 216 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 9011648823468216409459552902893 127173474825648610542883299603 532128851381215395863794080764827765 7509466514979724803946715958257547 181 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 532128851381215395863794080764827765 7509466514979724803946715958257547 37084974583843805675231123615 523347633027360537213511521 202 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2652 : Basin 152613068121790067061134501 2153693963075557766310747 := by
  have cell0 := extend 37084974583843805675231123615 523347633027360537213511521 12361658196151830564552837173 174449211009120179071170507 127 (by decide) (by decide) (by decide +kernel) block_2640
  have cell1 := extend 12361658196151830564552837173 174449211009120179071170507 209345767013599176026285 2954312706550833698643 222 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 209345767013599176026285 2954312706550833698643 50871021413577997352295479 717897987691852588770249 210 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 50871021413577997352295479 717897987691852588770249 861505214554504026079 12157665459056928801 127 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 861505214554504026079 12157665459056928801 23260640828155980792965 328256967394537077627 100 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 23260640828155980792965 328256967394537077627 69781922765942919089551 984770902183611232881 111 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 69781922765942919089551 984770902183611232881 628037305456436225227271 8862938119652501095929 164 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 628037305456436225227271 8862938119652501095929 19708476127531492669105854090310319 278128389443693511257285776231761 218 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 19708476127531492669105854090310319 278128389443693511257285776231761 3003882964575848409852102560335 42391158275216203514294433201 164 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3003882964575848409852102560335 42391158275216203514294433201 393920997200135293 5559060566555523 127 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 393920997200135293 5559060566555523 10635866993123129647 150094635296999121 111 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 10635866993123129647 150094635296999121 152613068121790067061134501 2153693963075557766310747 102 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2664 : Basin 2189831243313028596516279317633783 30903154382632612361920641803529 := by
  have cell0 := extend 152613068121790067061134501 2153693963075557766310747 1181763060319882615 16677181699666569 92 (by decide) (by decide) (by decide +kernel) block_2652
  have cell1 := extend 1181763060319882615 16677181699666569 43769003506652629 617673396283947 92 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 43769003506652629 617673396283947 393921048739742845 5559060566555523 97 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 393921048739742845 5559060566555523 131307027699827071 1853020188851841 108 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 131307027699827071 1853020188851841 3545289782255069285 50031545098999707 92 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 3545289782255069285 50031545098999707 287168475936073402357 4052555153018976267 111 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 287168475936073402357 4052555153018976267 10635869621643114799 150094635296999121 134 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 10635869621643114799 150094635296999121 2584516321907567593373 36472996377170786403 218 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2584516321907567593373 36472996377170786403 19708481164596069896468122344354479 278128389443693511257285776231761 159 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 19708481164596069896468122344354479 278128389443693511257285776231761 111254953032282550536096991709 1570042899082081611640534563 203 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 111254953032282550536096991709 1570042899082081611640534563 152613104359944321975817381 2153693963075557766310747 181 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 152613104359944321975817381 2153693963075557766310747 2189831243313028596516279317633783 30903154382632612361920641803529 211 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2676 : Basin 243314582784300213613002297901823 3433683820292512484657849089281 := by
  have cell0 := extend 2189831243313028596516279317633783 30903154382632612361920641803529 50871034834686503350557751 717897987691852588770249 164 (by decide) (by decide) (by decide +kernel) block_2664
  have cell1 := extend 50871034834686503350557751 717897987691852588770249 1373517941257111530844338637 19383245667680019896796723 164 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1373517941257111530844338637 19383245667680019896796723 282795163882832680909733188094099829939493 3990838394187339929534246675572349035227 241 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 282795163882832680909733188094099829939493 3990838394187339929534246675572349035227 27034953640076486799850452425927 381520424476945831628649898809 192 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 27034953640076486799850452425927 381520424476945831628649898809 43102448393053000488555771836784065797 608266787713357709119683992618861307 186 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 43102448393053000488555771836784065797 608266787713357709119683992618861307 2189831244907586195065192034278135 30903154382632612361920641803529 243 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2189831244907586195065192034278135 30903154382632612361920641803529 81104860924951826882421002491477 1144561273430837494885949696427 273 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 81104860924951826882421002491477 1144561273430837494885949696427 19708481204829407063188478638420655 278128389443693511257285776231761 262 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 19708481204829407063188478638420655 278128389443693511257285776231761 532128992531602916525703552412063861 7509466514979724803946715958257547 216 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 532128992531602916525703552412063861 7509466514979724803946715958257547 7635469425921860082830757411234005627065063 107752636643058178097424660240453423951129 259 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 7635469425921860082830757411234005627065063 107752636643058178097424660240453423951129 59125443615697147009180065089968141 834385168331080533771857328695283 210 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 59125443615697147009180065089968141 834385168331080533771857328695283 243314582784300213613002297901823 3433683820292512484657849089281 262 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2688 : Basin 243314584226005412251279291253503 3433683820292512484657849089281 := by
  have cell0 := extend 243314582784300213613002297901823 3433683820292512484657849089281 12361661473619846786812741685 174449211009120179071170507 183 (by decide) (by decide) (by decide +kernel) block_2676
  have cell1 := extend 12361661473619846786812741685 174449211009120179071170507 2189831245249256788798440349309687 30903154382632612361920641803529 159 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2189831245249256788798440349309687 30903154382632612361920641803529 532128992603427417505516094517844085 7509466514979724803946715958257547 216 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 532128992603427417505516094517844085 7509466514979724803946715958257547 59125443624752247846594462368126989 834385168331080533771857328695283 203 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 59125443624752247846594462368126989 834385168331080533771857328695283 243314582822263612916696555127551 3433683820292512484657849089281 294 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 243314582822263612916696555127551 3433683820292512484657849089281 129307345209678935477736825283964221199 1824800363140073127359051977856583921 202 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 129307345209678935477736825283964221199 1824800363140073127359051977856583921 6569493736503349003654464282120421 92709463147897837085761925410587 186 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 6569493736503349003654464282120421 92709463147897837085761925410587 14367482801807777671808420393829143639 202755595904452569706561330872953769 202 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 14367482801807777671808420393829143639 202755595904452569706561330872953769 152613104648174698127529125 2153693963075557766310747 159 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 152613104648174698127529125 2153693963075557766310747 23260646967536852518021 328256967394537077627 211 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 23260646967536852518021 328256967394537077627 12361661491065665843339200565 174449211009120179071170507 134 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 12361661491065665843339200565 174449211009120179071170507 243314584226005412251279291253503 3433683820292512484657849089281 151 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2700 : Basin 31907609414685158285 450283905890997363 := by
  have cell0 := extend 243314584226005412251279291253503 3433683820292512484657849089281 209345823833731579504813 2954312706550833698643 164 (by decide) (by decide) (by decide +kernel) block_2688
  have cell1 := extend 209345823833731579504813 2954312706550833698643 7753549036091446957783 109418989131512359209 118 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 7753549036091446957783 109418989131512359209 12361661561977938201031477301 174449211009120179071170507 164 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 12361661561977938201031477301 174449211009120179071170507 333764862247191307722688093591 4710128697246244834921603689 127 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 333764862247191307722688093591 4710128697246244834921603689 152613105803066527571350693 2153693963075557766310747 210 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 152613105803066527571350693 2153693963075557766310747 5652337257303026505452095 79766443076872509863361 127 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5652337257303026505452095 79766443076872509863361 50871035387784832586996791 717897987691852588770249 192 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 50871035387784832586996791 717897987691852588770249 209345824678156509636781 2954312706550833698643 161 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 209345824678156509636781 2954312706550833698643 1884112426607008214101525 26588814358957503287787 134 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1884112426607008214101525 26588814358957503287787 23260647249011829228677 328256967394537077627 241 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 23260647249011829228677 328256967394537077627 12361661640653008941426935861 174449211009120179071170507 134 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 12361661640653008941426935861 174449211009120179071170507 31907609414685158285 450283905890997363 151 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2712 : Basin 4863226702053997 68630377364883 := by
  have cell0 := extend 31907609414685158285 450283905890997363 95722829343567102631 1350851717672992089 111 (by decide) (by decide) (by decide +kernel) block_2700
  have cell1 := extend 95722829343567102631 1350851717672992089 540358174031941 7625597484987 218 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 540358174031941 7625597484987 457839348913518576714694127 6461081889226673298932241 115 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 457839348913518576714694127 6461081889226673298932241 1001294656147652103569874262213 14130386091738734504764811067 127 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1001294656147652103569874262213 14130386091738734504764811067 12361662494451977866134947893 174449211009120179071170507 165 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 12361662494451977866134947893 174449211009120179071170507 9011651974983774554456135261933 127173474825648610542883299603 165 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 9011651974983774554456135261933 127173474825648610542883299603 27034956227182778567025699462343 381520424476945831628649898809 111 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 27034956227182778567025699462343 381520424476945831628649898809 43102452890510121708008861094518865157 608266787713357709119683992618861307 165 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 43102452890510121708008861094518865157 608266787713357709119683992618861307 16957013605935653719416509 239299329230617529590083 165 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 16957013605935653719416509 239299329230617529590083 27453042359 387420489 108 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 27453042359 387420489 287168659339014522869 4052555153018976267 80 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 287168659339014522869 4052555153018976267 4863226702053997 68630377364883 77 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2724 : Basin 131308199025426815 1853020188851841 := by
  have cell0 := extend 4863226702053997 68630377364883 31907682515899378573 450283905890997363 72 (by decide) (by decide) (by decide +kernel) block_2712
  have cell1 := extend 31907682515899378573 450283905890997363 1596390741002697015347695597286312287 22528399544939174411840147874772641 173 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1596390741002697015347695597286312287 22528399544939174411840147874772641 333765649168588639329955405207 4710128697246244834921603689 140 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 333765649168588639329955405207 4710128697246244834921603689 180119825629207 2541865828329 137 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 180119825629207 2541865828329 1621082725630159 22876792454961 75 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1621082725630159 22876792454961 82359651365 1162261467 56 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 82359651365 1162261467 338928775 4782969 81 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 338928775 4782969 9151085117 129140163 53 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 9151085117 129140163 247079363695 3486784401 80 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 247079363695 3486784401 6671143344053 94143178827 78 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 6671143344053 94143178827 741238615373 10460353203 69 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 741238615373 10460353203 131308199025426815 1853020188851841 108 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2736 : Basin 20013581977375 282429536481 := by
  have cell0 := extend 131308199025426815 1853020188851841 2223717943271 31381059609 80 (by decide) (by decide) (by decide +kernel) block_2724
  have cell1 := extend 2223717943271 31381059609 20013465683743 282429536481 62 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 20013465683743 282429536481 27453320887 387420489 70 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 27453320887 387420489 4863273448014445 68630377364883 67 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 4863273448014445 68630377364883 50871568943872267364736055 717897987691852588770249 108 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 50871568943872267364736055 717897987691852588770249 131308417456128383 1853020188851841 108 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 131308417456128383 1853020188851841 741239926093 10460353203 80 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 741239926093 10460353203 82360224805 1162261467 53 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 82360224805 1162261467 1016794517 14348907 56 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1016794517 14348907 60040712377693 847288609443 62 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 60040712377693 847288609443 540366679834693 7625597484987 127 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 540366679834693 7625597484987 20013581977375 282429536481 80 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2748 : Basin 3438183485040632745078056987509163962046774502744022382430661 48519278097689642681155855396759336072749841943521979872827 := by
  have cell0 := extend 20013581977375 282429536481 14589901496387399 205891132094649 108 (by decide) (by decide) (by decide +kernel) block_2736
  have cell1 := extend 14589901496387399 205891132094649 23261015551363609396357 328256967394537077627 118 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 23261015551363609396357 328256967394537077627 31908114645613685645 450283905890997363 183 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 31908114645613685645 450283905890997363 1373539709064233803360008653 19383245667680019896796723 116 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1373539709064233803360008653 19383245667680019896796723 37085572152804763222968162463 523347633027360537213511521 116 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 37085572152804763222968162463 523347633027360537213511521 4120619128345622914686872935 58149737003040059690390169 210 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 4120619128345622914686872935 58149737003040059690390169 59126380655178220772022600648235021 834385168331080533771857328695283 219 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 59126380655178220772022600648235021 834385168331080533771857328695283 1827191669473289295647412956708401555744128952769351723544676612469 25785133671514281396116148947909178321838248752307264505595053707 314 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1827191669473289295647412956708401555744128952769351723544676612469 25785133671514281396116148947909178321838248752307264505595053707 49334175075781875973561881608843558699145782343139734013950635741015 696198609130885597695136021593547814689632716312296141651066450089 306 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 49334175075781875973561881608843558699145782343139734013950635741015 696198609130885597695136021593547814689632716312296141651066450089 35964613630245404423513727214616427762068660212246810393211247394991807 507528786056415600719754159741696356908742250191663887263627442114881 352 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 35964613630245404423513727214616427762068660212246810393211247394991807 507528786056415600719754159741696356908742250191663887263627442114881 79870972867842962468847084231103484911909985794274693 1127130637840908780976740490797413723399509150616187 428 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 79870972867842962468847084231103484911909985794274693 1127130637840908780976740490797413723399509150616187 3438183485040632745078056987509163962046774502744022382430661 48519278097689642681155855396759336072749841943521979872827 333 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2760 : Basin 6469548802301900493707427601464525694226901331658338069 91297581665113611259115979754590511595360241199911147 := by
  have cell0 := extend 3438183485040632745078056987509163962046774502744022382430661 48519278097689642681155855396759336072749841943521979872827 203021296608187923292553806475751775897578690150733181658852077837 2865014852390475710679572105323242035759805416923029389510561523 333 (by decide) (by decide) (by decide +kernel) block_2748
  have cell1 := extend 203021296608187923292553806475751775897578690150733181658852077837 2865014852390475710679572105323242035759805416923029389510561523 2156516267432108435802598315226380588219579747093947655 30432527221704537086371993251530170531786747066637049 311 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2156516267432108435802598315226380588219579747093947655 30432527221704537086371993251530170531786747066637049 235963830028084713302921226564808529390403803786880489456052946732317707551 3329896365316142756322307042065269797678257903507506764336659647715734241 325 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 235963830028084713302921226564808529390403803786880489456052946732317707551 3329896365316142756322307042065269797678257903507506764336659647715734241 10314550455123824657232214532244294522243658396130309383052623 145557834293068928043467566190278008218249525830565939618481 378 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 10314550455123824657232214532244294522243658396130309383052623 145557834293068928043467566190278008218249525830565939618481 382020387226815086849514107226261851216583256722509865726685 5391030899743293631239539488528815119194426882613553319203 333 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 382020387226815086849514107226261851216583256722509865726685 5391030899743293631239539488528815119194426882613553319203 2506435760595273906289141157828786784115339420990896741565338109 35370553733215749514562618584237555997034634776827523327290883 299 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2506435760595273906289141157828786784115339420990896741565338109 35370553733215749514562618584237555997034634776827523327290883 10314550455124920783460212709432947285868195608395051332459855 145557834293068928043467566190278008218249525830565939618481 299 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 10314550455124920783460212709432947285868195608395051332459855 145557834293068928043467566190278008218249525830565939618481 1146061161680627948253208684543561014253839305544986588747927 16173092699229880893718618465586445357583280647840659957609 294 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1146061161680627948253208684543561014253839305544986588747927 16173092699229880893718618465586445357583280647840659957609 5481575008422611529028026882450843857995576302029616847921993591903 77355401014542844188348446843727534965514746256921793516785161121 447 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 5481575008422611529028026882450843857995576302029616847921993591903 77355401014542844188348446843727534965514746256921793516785161121 19408646406894551108523017492822809223544379814222023999 273892744995340833777347939263771534786080723599733441 325 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 19408646406894551108523017492822809223544379814222023999 273892744995340833777347939263771534786080723599733441 67673765536113390881446457496278059803731479507699601522055308719 955004950796825236893190701774414011919935138974343129836853841 278 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 67673765536113390881446457496278059803731479507699601522055308719 955004950796825236893190701774414011919935138974343129836853841 6469548802301900493707427601464525694226901331658338069 91297581665113611259115979754590511595360241199911147 397 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2772 : Basin 7519307281792603376530431660314640651924909388521131859982693879 106111661199647248543687855752712667991103904330482569981872649 := by
  have cell0 := extend 6469548802301900493707427601464525694226901331658338069 91297581665113611259115979754590511595360241199911147 1572100358959417571833901233713733582992818644496741101807 22185312344622607535965183080365494317672538611578408721 246 (by decide) (by decide) (by decide +kernel) block_2760
  have cell1 := extend 1572100358959417571833901233713733582992818644496741101807 22185312344622607535965183080365494317672538611578408721 30943651365398315973745167400379092194065510844288901899130861 436673502879206784130402698570834024654748577491697818855443 474 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 30943651365398315973745167400379092194065510844288901899130861 436673502879206784130402698570834024654748577491697818855443 203021296608379882757457966100145501346968503313984084777502617869 2865014852390475710679572105323242035759805416923029389510561523 302 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 203021296608379882757457966100145501346968503313984084777502617869 2865014852390475710679572105323242035759805416923029389510561523 835478586865766223304218167033581118718430523059957598736877055 11790184577738583171520872861412518665678211592275841109096961 319 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 835478586865766223304218167033581118718430523059957598736877055 11790184577738583171520872861412518665678211592275841109096961 22557921845376062173633047221053750348714799491071887084626682341 318334983598941745631063567258138003973311712991447709945617947 299 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 22557921845376062173633047221053750348714799491071887084626682341 318334983598941745631063567258138003973311712991447709945617947 1128607684146653170479015757421540356709411676740812832068176701091608612754167975 15926791088519786003064148590679881418931379526481396121112548658575277686941529 474 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1128607684146653170479015757421540356709411676740812832068176701091608612754167975 15926791088519786003064148590679881418931379526481396121112548658575277686941529 67673765536131179676252395352337732192681801420839916603728061871 955004950796825236893190701774414011919935138974343129836853841 425 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 67673765536131179676252395352337732192681801420839916603728061871 955004950796825236893190701774414011919935138974343129836853841 5481575008426703375815628619457944817417198391726263883998021397599 77355401014542844188348446843727534965514746256921793516785161121 302 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 5481575008426703375815628619457944817417198391726263883998021397599 77355401014542844188348446843727534965514746256921793516785161121 10314550455133746325673276402071833187910314470109404588072271 145557834293068928043467566190278008218249525830565939618481 400 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 10314550455133746325673276402071833187910314470109404588072271 145557834293068928043467566190278008218249525830565939618481 278492862288614073796453124661775903443243923258993235743037269 3930061525912861057173624287137506221892737197425280369698987 299 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 278492862288614073796453124661775903443243923258993235743037269 3930061525912861057173624287137506221892737197425280369698987 609063889825200125210126651063191772519283309733305616821136200487 8595044557171427132038716315969726107279416250769088168531684569 311 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 609063889825200125210126651063191772519283309733305616821136200487 8595044557171427132038716315969726107279416250769088168531684569 7519307281792603376530431660314640651924909388521131859982693879 106111661199647248543687855752712667991103904330482569981872649 302 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2784 : Basin 971044568017804144464627083200196821344474947558693993710259437796093477 13703277223523221219433362313025801636536040755174924956117940937101787 := by
  have cell0 := extend 7519307281792603376530431660314640651924909388521131859982693879 106111661199647248543687855752712667991103904330482569981872649 22557921845378184274010451692090982099091903534016427498679083493 318334983598941745631063567258138003973311712991447709945617947 314 (by decide) (by decide) (by decide +kernel) block_2772
  have cell1 := extend 22557921845378184274010451692090982099091903534016427498679083493 318334983598941745631063567258138003973311712991447709945617947 323681522672599998287266308334218452745412255819537946855474248179786935 4567759074507740406477787437675267212178680251724974985372646979033929 314 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 323681522672599998287266308334218452745412255819537946855474248179786935 4567759074507740406477787437675267212178680251724974985372646979033929 16444725025280709056663870611713325995110781638825378731773905929501 232066203043628532565045340531182604896544238770765380550355483363 314 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 16444725025280709056663870611713325995110781638825378731773905929501 232066203043628532565045340531182604896544238770765380550355483363 203021296608404406754932378651112959178461482543053911325573755149 2865014852390475710679572105323242035759805416923029389510561523 314 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 203021296608404406754932378651112959178461482543053911325573755149 2865014852390475710679572105323242035759805416923029389510561523 107893840890867105367244205818491439052895052479902054501294644255001661 1522586358169246802159262479225089070726226750574991661790882326344643 333 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 107893840890867105367244205818491439052895052479902054501294644255001661 1522586358169246802159262479225089070726226750574991661790882326344643 78654610009442123147431322965854414857323624336921381285820125533414545845 1109965455105380918774102347355089932559419301169168921445553215905244747 314 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 78654610009442123147431322965854414857323624336921381285820125533414545845 1109965455105380918774102347355089932559419301169168921445553215905244747 599788396270635174625243686323064546048459581539805819588199886389918263278700262904375 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 462 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 599788396270635174625243686323064546048459581539805819588199886389918263278700262904375 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 77456771259898418853772900626257032452836597855849622187742850073699081025928747989369442579173 1093061682616768598101980749118434678309602685816438255039403134728775682721408160470718926107 506 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 77456771259898418853772900626257032452836597855849622187742850073699081025928747989369442579173 1093061682616768598101980749118434678309602685816438255039403134728775682721408160470718926107 2468265005228951371409163044490820083711540779366615782518872846102475132641380833965 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 474 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2468265005228951371409163044490820083711540779366615782518872846102475132641380833965 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 5398095566435716692407754245742447194544363823706197794188205990491029084852476282627055 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 535 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 5398095566435716692407754245742447194544363823706197794188205990491029084852476282627055 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 13933428199342644246773624672179692989304013874558662998836480257518046404871031 196627050475552913618075908526912116283103450944214766927315415537966391196809 436 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 13933428199342644246773624672179692989304013874558662998836480257518046404871031 196627050475552913618075908526912116283103450944214766927315415537966391196809 971044568017804144464627083200196821344474947558693993710259437796093477 13703277223523221219433362313025801636536040755174924956117940937101787 474 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2796 : Basin 7519307281792883984844799193674935759412790914860905799030945271 106111661199647248543687855752712667991103904330482569981872649 := by
  have cell0 := extend 971044568017804144464627083200196821344474947558693993710259437796093477 13703277223523221219433362313025801636536040755174924956117940937101787 41800284598027941248627836899018600330278568994642244202071281504496415771265637 589881151426658740854227725580736348849310352832644300781946246613899173590427 474 (by decide) (by decide) (by decide +kernel) block_2784
  have cell1 := extend 41800284598027941248627836899018600330278568994642244202071281504496415771265637 589881151426658740854227725580736348849310352832644300781946246613899173590427 19113070232294440560465443063766366903060129752733543944043786241309222414031 269721605590607563262106870407286853611938890184108047911269431464974473521 474 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 19113070232294440560465443063766366903060129752733543944043786241309222414031 269721605590607563262106870407286853611938890184108047911269431464974473521 516052896271949907988071316793614110718320242053106506666806178777691687589845 7282483350946404208076885500996745047522350034970917293604274649554310785067 352 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 516052896271949907988071316793614110718320242053106506666806178777691687589845 7282483350946404208076885500996745047522350034970917293604274649554310785067 376202561382251484671652582096326106503310212923899554904258561564615845060894093 5308930362839928667688049530226627139643793175493798707037516219525092562313843 474 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 376202561382251484671652582096326106503310212923899554904258561564615845060894093 5308930362839928667688049530226627139643793175493798707037516219525092562313843 26218203336480715039095798939745696094195535187917945881354727052511780327 369988485035126972924700782451696644186473100389722973815184405301748249 425 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 26218203336480715039095798939745696094195535187917945881354727052511780327 369988485035126972924700782451696644186473100389722973815184405301748249 11988204543429683823011279280770545168888880143310658922327394903363477 169176262018805200239918053247232118969580750063887962421209147371627 474 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 11988204543429683823011279280770545168888880143310658922327394903363477 169176262018805200239918053247232118969580750063887962421209147371627 172017632090650039852382596618896348679508559634736177592103679654382188748103 2427494450315468069358961833665581682507450011656972431201424883184770261689 428 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 172017632090650039852382596618896348679508559634736177592103679654382188748103 2427494450315468069358961833665581682507450011656972431201424883184770261689 2913133704053414444028030865646772630184724463881730888916506618274335343 41109831670569663658300086939077404909608122265524774868353822811305361 387 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2913133704053414444028030865646772630184724463881730888916506618274335343 41109831670569663658300086939077404909608122265524774868353822811305361 5481575008426930955004587238336755822404609640452952627189883448415 77355401014542844188348446843727534965514746256921793516785161121 333 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 5481575008426930955004587238336755822404609640452952627189883448415 77355401014542844188348446843727534965514746256921793516785161121 835478586865865605415556668432018969287055230305294202149799423 11790184577738583171520872861412518665678211592275841109096961 302 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 835478586865865605415556668432018969287055230305294202149799423 11790184577738583171520872861412518665678211592275841109096961 8739401112160295012759435409015513162849480706513883816911187959210565453 123329495011708990974900260817232214728824366796574324605061468433916083 400 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 8739401112160295012759435409015513162849480706513883816911187959210565453 123329495011708990974900260817232214728824366796574324605061468433916083 7519307281792883984844799193674935759412790914860905799030945271 106111661199647248543687855752712667991103904330482569981872649 314 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2808 : Basin 318752145102475952270579060966661660205312346637994792531940870698229496155408603563173720775 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 := by
  have cell0 := extend 7519307281792883984844799193674935759412790914860905799030945271 106111661199647248543687855752712667991103904330482569981872649 2506435760597690352351459183082821943690459533029140586132148733 35370553733215749514562618584237555997034634776827523327290883 299 (by decide) (by decide) (by decide +kernel) block_2796
  have cell1 := extend 2506435760597690352351459183082821943690459533029140586132148733 35370553733215749514562618584237555997034634776827523327290883 1548158688815913396650908356191636169416170910815402075037571580946057543075711 21847450052839212624230656502990235142567050104912751880812823948662932355201 389 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1548158688815913396650908356191636169416170910815402075037571580946057543075711 21847450052839212624230656502990235142567050104912751880812823948662932355201 274251667247672634935298202596686383095028357870673937450066599627382344396957509253 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 436 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 274251667247672634935298202596686383095028357870673937450066599627382344396957509253 3870210234510307998744588107535211184800325224934979257430349324033792477926791547 30472407471963629099471652194147353084671493876700512343023446907550536166729750941 430023359390034222082732011948356798311147247214997695270038813781532497547421283 375 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 30472407471963629099471652194147353084671493876700512343023446907550536166729750941 430023359390034222082732011948356798311147247214997695270038813781532497547421283 5398095566435941531043222327363026583451778016661566806941199432309884545978841121121263 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 474 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5398095566435941531043222327363026583451778016661566806941199432309884545978841121121263 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 599788396270660194655456158295674197929329512169597920597409615751361590131068475855415 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 474 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 599788396270660194655456158295674197929329512169597920597409615751361590131068475855415 8464149782874043593254414191179506861158311266932799636000173971661904149225893113289 5398095566435941972754988521959108979276153202391195763812173651214624076380391444276207 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 378 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 5398095566435941972754988521959108979276153202391195763812173651214624076380391444276207 76177348045866392339289727720615561750424801402395196724001565744957137343033038019601 318752145102475937796567906302137232258939220552006310873192787493158991223210602574032515783 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 425 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 318752145102475937796567906302137232258939220552006310873192787493158991223210602574032515783 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 106250715034158648344524494544799815410708594531666850567522276365231414563103201022867706093 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 405 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 106250715034158648344524494544799815410708594531666850567522276365231414563103201022867706093 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 2868769305922283512539166930041857230062318615397999206152475503463783445669885428111998667007 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 486 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2868769305922283512539166930041857230062318615397999206152475503463783445669885428111998667007 40483766022843281411184472189571654752207506882090305742200116101065766026718820758174775041 697110941339114899568206204340613468930834643993485015465090749955008707349576527442698417359373 9837555143550917382917826742065912104786424172347944295354628212558981144492673444236470334963 481 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 697110941339114899568206204340613468930834643993485015465090749955008707349576527442698417359373 9837555143550917382917826742065912104786424172347944295354628212558981144492673444236470334963 318752145102475952270579060966661660205312346637994792531940870698229496155408603563173720775 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 486 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2820 : Basin 2468265005229058844237485739710261412000470202440033306885848773588960430128125090477 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 := by
  have cell0 := extend 318752145102475952270579060966661660205312346637994792531940870698229496155408603563173720775 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 145748580293770440331772949206433260773646139436236348932864276085270682548695374165936693 2056788397238392593160822648456620167261469637864670311548042275113842708261892026529227 405 (by decide) (by decide) (by decide +kernel) block_2808
  have cell1 := extend 145748580293770440331772949206433260773646139436236348932864276085270682548695374165936693 2056788397238392593160822648456620167261469637864670311548042275113842708261892026529227 22214385047061490735904701208154981385458385569844501489121533078313112275231935787029 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 417 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 22214385047061490735904701208154981385458385569844501489121533078313112275231935787029 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 956256435307427868576923324390761771014767446150036801574749641466436996682015654225019476053 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 375 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 956256435307427868576923324390761771014767446150036801574749641466436996682015654225019476053 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 1311737222643934062343496951254855630873560648266185553881943248132320991057957093308095453 18511095575145533338447403836109581505353226740782032803932380476024584374357028238763043 375 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1311737222643934062343496951254855630873560648266185553881943248132320991057957093308095453 18511095575145533338447403836109581505353226740782032803932380476024584374357028238763043 35416905011386221944838660600213043900206938454122710213991855700364933154220779173871890511 499799580528929400138079903574958700644537122001114885706174272852663778107639762446602161 375 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 35416905011386221944838660600213043900206938454122710213991855700364933154220779173871890511 499799580528929400138079903574958700644537122001114885706174272852663778107639762446602161 199929465423553444230127698035649982208148919236702323206529686386364231127184317280445 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 425 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 199929465423553444230127698035649982208148919236702323206529686386364231127184317280445 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 235963830028336274919995310127140835848021156309828485370470063538428742943 3329896365316142756322307042065269797678257903507506764336659647715734241 427 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 235963830028336274919995310127140835848021156309828485370470063538428742943 3329896365316142756322307042065269797678257903507506764336659647715734241 41800284598029691399361831346278507487528232687336100226236945816423978691267173 589881151426658740854227725580736348849310352832644300781946246613899173590427 427 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 41800284598029691399361831346278507487528232687336100226236945816423978691267173 589881151426658740854227725580736348849310352832644300781946246613899173590427 1548158688815914740051113356707506522496480108027337783599274383360867855026047 21847450052839212624230656502990235142567050104912751880812823948662932355201 409 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1548158688815914740051113356707506522496480108027337783599274383360867855026047 21847450052839212624230656502990235142567050104912751880812823948662932355201 30472407471963661254809710238528607606404221644543996194702368647270533083218745757 430023359390034222082732011948356798311147247214997695270038813781532497547421283 375 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 30472407471963661254809710238528607606404221644543996194702368647270533083218745757 430023359390034222082732011948356798311147247214997695270038813781532497547421283 2123674470255029688156046309124818606556375089113661412740218137431529289239 29969067287845284806900763378587428179104321131567560879029936829441608169 474 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2123674470255029688156046309124818606556375089113661412740218137431529289239 29969067287845284806900763378587428179104321131567560879029936829441608169 2468265005229058844237485739710261412000470202440033306885848773588960430128125090477 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 541 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2832 : Basin 609063889825248670448512234334522826114686813790086508276483691303 8595044557171427132038716315969726107279416250769088168531684569 := by
  have cell0 := extend 2468265005229058844237485739710261412000470202440033306885848773588960430128125090477 34831892110592771988701292967816900663202927024414813316873143916304132301341123923 66643155141184602597904808553304632993524420019931804188135861227675041938507825041471 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 474 (by decide) (by decide) (by decide +kernel) block_2820
  have cell1 := extend 66643155141184602597904808553304632993524420019931804188135861227675041938507825041471 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 376202561382267951604197392827070930856444754047215812668831483824744642384846221 5308930362839928667688049530226627139643793175493798707037516219525092562313843 409 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 376202561382267951604197392827070930856444754047215812668831483824744642384846221 5308930362839928667688049530226627139643793175493798707037516219525092562313843 57339210696885904424248082921747737062596037240475419564977491809392750097517 809164816771822689786320611221860560835816670552324143733808294394923420563 427 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 57339210696885904424248082921747737062596037240475419564977491809392750097517 809164816771822689786320611221860560835816670552324143733808294394923420563 26218203336481897598779715513586511869896369654569971830218550548316265959 369988485035126972924700782451696644186473100389722973815184405301748249 394 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 26218203336481897598779715513586511869896369654569971830218550548316265959 369988485035126972924700782451696644186473100389722973815184405301748249 318752145102477173934216772503789301625937498751542762705526894157359221570802862810474328775 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 427 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 318752145102477173934216772503789301625937498751542762705526894157359221570802862810474328775 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 19113070232295314598076722422336495946889099866319727119650279829272404993743 269721605590607563262106870407286853611938890184108047911269431464974473521 386 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 19113070232295314598076722422336495946889099866319727119650279829272404993743 269721605590607563262106870407286853611938890184108047911269431464974473521 516052896271974316900350166006106468050596975065885123598490372180286609135573 7282483350946404208076885500996745047522350034970917293604274649554310785067 389 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 516052896271974316900350166006106468050596975065885123598490372180286609135573 7282483350946404208076885500996745047522350034970917293604274649554310785067 22214385047061619001063008732188174909486504016767164403444545163528886172653281308693 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 427 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 22214385047061619001063008732188174909486504016767164403444545163528886172653281308693 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 4504090877867940318152764310935755875447469751598609404655594597142424499043158819445525176821486135675408741958933021917 63561249372265538529922170457092502567086808783049445812347884970295415011324387718793675882080296992140679259510242083 486 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4504090877867940318152764310935755875447469751598609404655594597142424499043158819445525176821486135675408741958933021917 63561249372265538529922170457092502567086808783049445812347884970295415011324387718793675882080296992140679259510242083 103039152211267970147725073479658921082703515676973736011537393739561862888084961533080750350420554082143016704147941254269203069047117 1454077510067338869372316944847370699315973030897976908309312512336980481738317971337352174999857054574561953999845406588476984323763 562 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 103039152211267970147725073479658921082703515676973736011537393739561862888084961533080750350420554082143016704147941254269203069047117 1454077510067338869372316944847370699315973030897976908309312512336980481738317971337352174999857054574561953999845406588476984323763 49334175075844663401472970390828111931843647445377126314419496619863 696198609130885597695136021593547814689632716312296141651066450089 668 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 49334175075844663401472970390828111931843647445377126314419496619863 696198609130885597695136021593547814689632716312296141651066450089 609063889825248670448512234334522826114686813790086508276483691303 8595044557171427132038716315969726107279416250769088168531684569 314 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2844 : Basin 532137425908834916138835786937587829 7509466514979724803946715958257547 := by
  have cell0 := extend 609063889825248670448512234334522826114686813790086508276483691303 8595044557171427132038716315969726107279416250769088168531684569 30943651365404161980294491012051906933396375976367525629302765 436673502879206784130402698570834024654748577491697818855443 314 (by decide) (by decide) (by decide +kernel) block_2832
  have cell1 := extend 30943651365404161980294491012051906933396375976367525629302765 436673502879206784130402698570834024654748577491697818855443 203021296608418238406428078316330838851718309445551935071160480013 2865014852390475710679572105323242035759805416923029389510561523 302 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 203021296608418238406428078316330838851718309445551935071160480013 2865014852390475710679572105323242035759805416923029389510561523 14148903230637612641890523023185718818874266790743435409511 199667811101603467823686647723289448859052847504205678489 319 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 14148903230637612641890523023185718818874266790743435409511 199667811101603467823686647723289448859052847504205678489 235963830028346168549460071561615976673110991599561586449822092242988338463 3329896365316142756322307042065269797678257903507506764336659647715734241 325 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 235963830028346168549460071561615976673110991599561586449822092242988338463 3329896365316142756322307042065269797678257903507506764336659647715734241 10314550455135253499236773895706230737894053136973424768507215 145557834293068928043467566190278008218249525830565939618481 378 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 10314550455135253499236773895706230737894053136973424768507215 145557834293068928043467566190278008218249525830565939618481 382020387227238377294127416984111340685116395272254880002781 5391030899743293631239539488528815119194426882613553319203 333 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 382020387227238377294127416984111340685116395272254880002781 5391030899743293631239539488528815119194426882613553319203 2506435760598051114896249083150037284518385343015773780230803965 35370553733215749514562618584237555997034634776827523327290883 299 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2506435760598051114896249083150037284518385343015773780230803965 35370553733215749514562618584237555997034634776827523327290883 10314550455136349625464772072894883501518590349238166717914447 145557834293068928043467566190278008218249525830565939618481 299 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 10314550455136349625464772072894883501518590349238166717914447 145557834293068928043467566190278008218249525830565939618481 1596412277692229812483839475851757919 22528399544939174411840147874772641 294 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1596412277692229812483839475851757919 22528399544939174411840147874772641 177379141967952513955297060294117415 2503155504993241601315571986085849 268 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 177379141967952513955297060294117415 2503155504993241601315571986085849 9011794033846368796037508603629 127173474825648610542883299603 216 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 9011794033846368796037508603629 127173474825648610542883299603 532137425908834916138835786937587829 7509466514979724803946715958257547 181 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2856 : Basin 10636038375550007599 150094635296999121 := by
  have cell0 := extend 532137425908834916138835786937587829 7509466514979724803946715958257547 37085572157416449241395550367 523347633027360537213511521 202 (by decide) (by decide) (by decide +kernel) block_2844
  have cell1 := extend 37085572157416449241395550367 523347633027360537213511521 12361857387342711753274312757 174449211009120179071170507 127 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 12361857387342711753274312757 174449211009120179071170507 209349140333907414755501 2954312706550833698643 222 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 209349140333907414755501 2954312706550833698643 50871841130412899363494967 717897987691852588770249 210 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 50871841130412899363494967 717897987691852588770249 861519096531081140191 12157665459056928801 127 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 861519096531081140191 12157665459056928801 23261015641523562873989 328256967394537077627 100 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 23261015641523562873989 328256967394537077627 69783047206045665332623 984770902183611232881 111 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 69783047206045665332623 984770902183611232881 628047425417360941414919 8862938119652501095929 164 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 628047425417360941414919 8862938119652501095929 19708793702628511938551843207819951 278128389443693511257285776231761 218 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 19708793702628511938551843207819951 278128389443693511257285776231761 3003931368035232538711421127247 42391158275216203514294433201 164 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3003931368035232538711421127247 42391158275216203514294433201 393927344697427069 5559060566555523 127 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 393927344697427069 5559060566555523 10636038375550007599 150094635296999121 111 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2868 : Basin 152615563510449028009415845 2153693963075557766310747 := by
  have cell0 := extend 10636038375550007599 150094635296999121 152615527272294773094732965 2153693963075557766310747 102 (by decide) (by decide) (by decide +kernel) block_2856
  have cell1 := extend 152615527272294773094732965 2153693963075557766310747 1181782102811757943 16677181699666569 92 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1181782102811757943 16677181699666569 43769708784129493 617673396283947 92 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 43769708784129493 617673396283947 393927396237034621 5559060566555523 97 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 393927396237034621 5559060566555523 131309143532257663 1853020188851841 108 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 131309143532257663 1853020188851841 3545346909730695269 50031545098999707 92 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3545346909730695269 50031545098999707 287173103261599107061 4052555153018976267 111 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 287173103261599107061 4052555153018976267 10636041004069992751 150094635296999121 134 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 10636041004069992751 150094635296999121 2584557967837298935709 36472996377170786403 218 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2584557967837298935709 36472996377170786403 19708798739693089165914111461864111 278128389443693511257285776231761 159 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 19708798739693089165914111461864111 278128389443693511257285776231761 111256745753000481234590271965 1570042899082081611640534563 203 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 111256745753000481234590271965 1570042899082081611640534563 152615563510449028009415845 2153693963075557766310747 181 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2880 : Basin 59126396340988204817518032442497037 834385168331080533771857328695283 := by
  have cell0 := extend 152615563510449028009415845 2153693963075557766310747 2189866529434919626454722552912631 30903154382632612361920641803529 211 (by decide) (by decide) (by decide +kernel) block_2868
  have cell1 := extend 2189866529434919626454722552912631 30903154382632612361920641803529 50871854551521405361757239 717897987691852588770249 164 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 50871854551521405361757239 717897987691852588770249 1373540073611653885146724813 19383245667680019896796723 164 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1373540073611653885146724813 19383245667680019896796723 282799720738365326384221627464257611111717 3990838394187339929534246675572349035227 241 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 282799720738365326384221627464257611111717 3990838394187339929534246675572349035227 27035389271210943959584319528135 381520424476945831628649898809 192 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 27035389271210943959584319528135 381520424476945831628649898809 43103142929790181630834150036777630981 608266787713357709119683992618861307 186 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 43103142929790181630834150036777630981 608266787713357709119683992618861307 2189866531029477225003635269556983 30903154382632612361920641803529 243 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2189866531029477225003635269556983 30903154382632612361920641803529 81106167818355198361622603798101 1144561273430837494885949696427 273 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 81106167818355198361622603798101 1144561273430837494885949696427 19708798779926426332634467755930287 278128389443693511257285776231761 262 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 19708798779926426332634467755930287 278128389443693511257285776231761 532137567059222436800745258584823925 7509466514979724803946715958257547 216 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 532137567059222436800745258584823925 7509466514979724803946715958257547 7635592461021241510641945274228265718715111 107752636643058178097424660240453423951129 259 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7635592461021241510641945274228265718715111 107752636643058178097424660240453423951129 59126396340988204817518032442497037 834385168331080533771857328695283 210 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2892 : Basin 12361860682256547032060676149 174449211009120179071170507 := by
  have cell0 := extend 59126396340988204817518032442497037 834385168331080533771857328695283 243318503464510328050607101821695 3433683820292512484657849089281 262 (by decide) (by decide) (by decide +kernel) block_2880
  have cell1 := extend 243318503464510328050607101821695 3433683820292512484657849089281 12361860664810727975534217269 174449211009120179071170507 183 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 12361860664810727975534217269 174449211009120179071170507 2189866531371147818736883584588535 30903154382632612361920641803529 159 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2189866531371147818736883584588535 30903154382632612361920641803529 532137567131046937780557800690604149 7509466514979724803946715958257547 216 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 532137567131046937780557800690604149 7509466514979724803946715958257547 59126396350043305654932429720655885 834385168331080533771857328695283 203 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 59126396350043305654932429720655885 834385168331080533771857328695283 243318503502473727354301359047423 3433683820292512484657849089281 294 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 243318503502473727354301359047423 3433683820292512484657849089281 129309428819890478904571959883944916751 1824800363140073127359051977856583921 202 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 129309428819890478904571959883944916751 1824800363140073127359051977856583921 6569599594869022093469793987956965 92709463147897837085761925410587 186 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 6569599594869022093469793987956965 92709463147897837085761925410587 14367714314053504719234546460493665367 202755595904452569706561330872953769 202 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 14367714314053504719234546460493665367 202755595904452569706561330872953769 152615563798679404161127589 2153693963075557766310747 159 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 152615563798679404161127589 2153693963075557766310747 23261021780904434599045 328256967394537077627 211 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 23261021780904434599045 328256967394537077627 12361860682256547032060676149 174449211009120179071170507 134 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2904 : Basin 12361860831843890130148411445 174449211009120179071170507 := by
  have cell0 := extend 12361860682256547032060676149 174449211009120179071170507 243318504906215526688884095173375 3433683820292512484657849089281 151 (by decide) (by decide) (by decide +kernel) block_2892
  have cell1 := extend 243318504906215526688884095173375 3433683820292512484657849089281 209349197154039818234029 2954312706550833698643 164 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 209349197154039818234029 2954312706550833698643 7753673973880640984791 109418989131512359209 118 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 7753673973880640984791 109418989131512359209 12361860753168819389752952885 174449211009120179071170507 164 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 12361860753168819389752952885 174449211009120179071170507 333770240409345099818167934359 4710128697246244834921603689 127 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 333770240409345099818167934359 4710128697246244834921603689 152615564953571233604949157 2153693963075557766310747 210 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 152615564953571233604949157 2153693963075557766310747 5652428336951348951140927 79766443076872509863361 127 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 5652428336951348951140927 79766443076872509863361 50871855104619734598196279 717897987691852588770249 192 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 50871855104619734598196279 717897987691852588770249 209349197998464748365997 2954312706550833698643 161 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 209349197998464748365997 2954312706550833698643 1884142786489782362664469 26588814358957503287787 134 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1884142786489782362664469 26588814358957503287787 23261022062379411309701 328256967394537077627 241 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 23261022062379411309701 328256967394537077627 12361860831843890130148411445 174449211009120179071170507 134 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2916 : Basin 287173286664540227573 4052555153018976267 := by
  have cell0 := extend 12361860831843890130148411445 174449211009120179071170507 31908123561965792141 450283905890997363 151 (by decide) (by decide) (by decide +kernel) block_2904
  have cell1 := extend 31908123561965792141 450283905890997363 95724371785409004199 1350851717672992089 111 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 95724371785409004199 1350851717672992089 540366881161285 7625597484987 218 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 540366881161285 7625597484987 457846726365032694815489519 6461081889226673298932241 115 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 457846726365032694815489519 6461081889226673298932241 1001310790634113479856313784517 14130386091738734504764811067 127 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1001310790634113479856313784517 14130386091738734504764811067 12361861685642859054856423477 174449211009120179071170507 165 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 12361861685642859054856423477 174449211009120179071170507 9011797185361926941034090962669 127173474825648610542883299603 165 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 9011797185361926941034090962669 127173474825648610542883299603 27035391858317235726759566564551 381520424476945831628649898809 111 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 27035391858317235726759566564551 381520424476945831628649898809 43103147427247302850287239294512430341 608266787713357709119683992618861307 165 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 43103147427247302850287239294512430341 608266787713357709119683992618861307 16957286844880621056483005 239299329230617529590083 165 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 16957286844880621056483005 239299329230617529590083 27453484727 387420489 108 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 27453484727 387420489 287173286664540227573 4052555153018976267 80 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2928 : Basin 154997 2187 := by
  have cell0 := extend 287173286664540227573 4052555153018976267 4863305066218093 68630377364883 77 (by decide) (by decide) (by decide +kernel) block_2916
  have cell1 := extend 4863305066218093 68630377364883 31908196663180012429 450283905890997363 72 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 31908196663180012429 450283905890997363 1596416464585555576172820715804592479 22528399544939174411840147874772641 173 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1596416464585555576172820715804592479 22528399544939174411840147874772641 333771027330742431425435245975 4710128697246244834921603689 140 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 333771027330742431425435245975 4710128697246244834921603689 180122728005655 2541865828329 137 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 180122728005655 2541865828329 1621108847018191 22876792454961 75 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1621108847018191 22876792454961 82360978469 1162261467 56 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 82360978469 1162261467 3050416319 43046721 81 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3050416319 43046721 27453877943 387420489 81 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 27453877943 387420489 4184407 59049 81 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4184407 59049 12554245 177147 24 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 12554245 177147 154997 2187 35 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2940 : Basin 3546522863285319653 50031545098999707 := by
  have cell0 := extend 154997 2187 741351067853 10460353203 42 (by decide) (by decide) (by decide +kernel) block_2928
  have cell1 := extend 741351067853 10460353203 152638197978960924131310629 2153693963075557766310747 116 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 152638197978960924131310629 2153693963075557766310747 4864046299223533 68630377364883 99 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 4864046299223533 68630377364883 6672226719541 94143178827 75 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6672226719541 94143178827 3050870591 43046721 56 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 3050870591 43046721 82374030245 1162261467 42 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 82374030245 1162261467 4185047 59049 39 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 4185047 59049 82378234789 1162261467 32 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 82378234789 1162261467 37667471 531441 31 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 37667471 531441 3051294527 43046721 27 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3051294527 43046721 12557189 177147 27 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 12557189 177147 3546522863285319653 50031545098999707 66 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2952 : Basin 4865153697783277 68630377364883 := by
  have cell0 := extend 3546522863285319653 50031545098999707 394060050607929341 5559060566555523 62 (by decide) (by decide) (by decide +kernel) block_2940
  have cell1 := extend 394060050607929341 5559060566555523 3546558047657408485 50031545098999707 126 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3546558047657408485 50031545098999707 20020581178783 282429536481 91 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 20020581178783 282429536481 1001662628494975096157512251461 14130386091738734504764811067 112 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1001662628494975096157512251461 14130386091738734504764811067 458009063015417245559065711 6461081889226673298932241 108 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 458009063015417245559065711 6461081889226673298932241 1884815210012697009440149 26588814358957503287787 121 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1884815210012697009440149 26588814358957503287787 458011793133540154572704879 6461081889226673298932241 112 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 458011793133540154572704879 6461081889226673298932241 5654519417014385866526911 79766443076872509863361 97 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 5654519417014385866526911 79766443076872509863361 37099456109811841882134572831 523347633027360537213511521 92 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 37099456109811841882134572831 523347633027360537213511521 730228686487788774477872074701949 10301051460877537453973547267843 126 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 730228686487788774477872074701949 10301051460877537453973547267843 23269779055565980599301 328256967394537077627 126 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 23269779055565980599301 328256967394537077627 4865153697783277 68630377364883 81 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2964 : Basin 16965255450908367018458173 239299329230617529590083 := by
  have cell0 := extend 4865153697783277 68630377364883 60063891019997 847288609443 46 (by decide) (by decide) (by decide +kernel) block_2952
  have cell1 := extend 60063891019997 847288609443 209430990489144043021357 2954312706550833698643 81 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 209430990489144043021357 2954312706550833698643 339064583 4782969 123 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 339064583 4782969 465119 6561 37 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 465119 6561 9154942909 129140163 34 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 9154942909 129140163 247185555695 3486784401 73 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 247185555695 3486784401 6674144221493 94143178827 54 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 6674144221493 94143178827 10640774905386317231 150094635296999121 89 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 10640774905386317231 150094635296999121 3005288802722842696211163117263 42391158275216203514294433201 97 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3005288802722842696211163117263 42391158275216203514294433201 287303174245244250485 4052555153018976267 96 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 287303174245244250485 4052555153018976267 540619640584645 7625597484987 67 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 540619640584645 7625597484987 16965255450908367018458173 239299329230617529590083 100 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2976 : Basin 17245 243 := by
  have cell0 := extend 16965255450908367018458173 239299329230617529590083 1017274133 14348907 129 (by decide) (by decide) (by decide +kernel) block_2964
  have cell1 := extend 1017274133 14348907 95772070359479804711 1350851717672992089 81 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 95772070359479804711 1350851717672992089 1621914207399247 22876792454961 66 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1621914207399247 22876792454961 27467450167 387420489 48 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 27467450167 387420489 4186583 59049 35 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4186583 59049 5743 81 24 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5743 81 37681663 531441 34 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 37681663 531441 155077 2187 26 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 155077 2187 4188359 59049 16 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4188359 59049 37699327 531441 21 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 37699327 531441 465487 6561 21 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 465487 6561 17245 243 18 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_2988 : Basin 73 1 := by
  have cell0 := extend 17245 243 155269 2187 12 (by decide) (by decide) (by decide +kernel) block_2976
  have cell1 := extend 155269 2187 71 1 13 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 71 1 143 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 143 2 215 3 4 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 215 3 72 1 2 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 72 1 145 2 1 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 145 2 218 3 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 218 3 5887 81 15 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 5887 81 655 9 7 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 655 9 1969 27 5 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1969 27 17729 243 15 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 17729 243 73 1 8 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3000 : Basin 117350701 1594323 := by
  have cell0 := extend 73 1 147 2 1 (by decide) (by decide) (by decide +kernel) block_2988
  have cell1 := extend 147 2 1985 27 5 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1985 27 5959 81 7 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5959 81 53639 729 10 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 53639 729 482815 6561 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 482815 6561 17885 243 20 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 17885 243 1056112021 14348907 29 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1056112021 14348907 1683790368624847 22876792454961 97 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1683790368624847 22876792454961 482911 6561 61 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 482911 6561 45462875537732309 617673396283947 54 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 45462875537732309 617673396283947 52840746081286063909022519 717897987691852588770249 100 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 52840746081286063909022519 717897987691852588770249 117350701 1594323 107 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3012 : Basin 149 2 := by
  have cell0 := extend 117350701 1594323 1056189077 14348907 27 (by decide) (by decide) (by decide +kernel) block_3000
  have cell1 := extend 1056189077 14348907 9505963837 129140163 45 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 9505963837 129140163 13039877 177147 53 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13039877 177147 1448989 19683 24 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1448989 19683 53671 729 18 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 53671 729 483103 6561 16 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 483103 6561 39137999 531441 20 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 39137999 531441 161077 2187 24 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 161077 2187 4349207 59049 43 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4349207 59049 221 3 18 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 221 3 74 1 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 74 1 149 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3024 : Basin 119267309 1594323 := by
  have cell0 := extend 149 2 224 3 2 (by decide) (by decide) (by decide +kernel) block_3012
  have cell1 := extend 224 3 2017 27 5 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2017 27 673 9 8 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 673 9 18173 243 12 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 18173 243 39744847 531441 27 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 39744847 531441 28974222839 387420489 88 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 28974222839 387420489 86926862821 1162261467 35 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 86926862821 1162261467 101033645998564734439 1350851717672992089 81 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 101033645998564734439 1350851717672992089 5133235172533805 68630377364883 88 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 5133235172533805 68630377364883 138601747704923839 1853020188851841 51 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 138601747704923839 1853020188851841 1073274709 14348907 59 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1073274709 14348907 119267309 1594323 42 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3036 : Basin 2021 27 := by
  have cell0 := extend 119267309 1594323 54535 729 24 (by decide) (by decide) (by decide +kernel) block_3024
  have cell1 := extend 54535 729 4417751 59049 23 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 4417751 59049 163637 2187 27 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 163637 2187 39768335 531441 26 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 39768335 531441 490975 6561 24 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 490975 6561 119313965 1594323 24 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 119313965 1594323 1473053 19683 26 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1473053 19683 4419415 59049 20 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4419415 59049 39775247 531441 24 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 39775247 531441 13258757 177147 24 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 13258757 177147 39777295 531441 24 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 39777295 531441 2021 27 24 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3048 : Basin 2041 27 := by
  have cell0 := extend 2021 27 6071 81 8 (by decide) (by decide) (by decide +kernel) block_3036
  have cell1 := extend 6071 81 75 1 7 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 75 1 151 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 151 2 4460051 59049 16 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 4460051 59049 64002389903345 847288609443 42 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 64002389903345 847288609443 40144555 531441 40 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 40144555 531441 9755192401 129140163 51 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 9755192401 129140163 1083968521 14348907 27 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1083968521 14348907 9756240977 129140163 31 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 9756240977 129140163 55075 729 29 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 55075 729 1487281 19683 23 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1487281 19683 2041 27 15 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3060 : Basin 78 1 := by
  have cell0 := extend 2041 27 227 3 5 (by decide) (by decide) (by decide +kernel) block_3048
  have cell1 := extend 227 3 76 1 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 76 1 153 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 153 2 230 3 2 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 230 3 6215 81 7 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 6215 81 55951 729 15 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 55951 729 691 9 10 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 691 9 77 1 4 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 77 1 155 2 1 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 155 2 2093 27 7 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2093 27 233 3 5 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 233 3 78 1 2 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3072 : Basin 200462957450887 2541865828329 := by
  have cell0 := extend 78 1 157 2 1 (by decide) (by decide) (by decide +kernel) block_3060
  have cell1 := extend 157 2 236 3 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 236 3 709 9 4 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 709 9 2129 27 5 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2129 27 125715965 1594323 24 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 125715965 1594323 377164279 4782969 35 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 377164279 4782969 13970261 177147 24 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 13970261 177147 10184475917 129140163 31 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 10184475917 129140163 377205239 4782969 34 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 377205239 4782969 274983077983 3486784401 51 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 274983077983 3486784401 7424551494149 94143178827 97 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7424551494149 94143178827 200462957450887 2541865828329 83 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3084 : Basin 11837794825628030047 150094635296999121 := by
  have cell0 := extend 200462957450887 2541865828329 232990422227361948052093 2954312706550833698643 92 (by decide) (by decide) (by decide +kernel) block_3072
  have cell1 := extend 232990422227361948052093 2954312706550833698643 5412501998657597 68630377364883 131 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 5412501998657597 68630377364883 22273721591311 282429536481 64 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 22273721591311 282429536481 66821433209389 847288609443 97 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 66821433209389 847288609443 824957622557 10460353203 64 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 824957622557 10460353203 22273889363471 282429536481 43 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 22273889363471 282429536481 2474906422103 31381059609 51 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2474906422103 31381059609 10184869133 129140163 62 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 10184869133 129140163 48713950692958757 617673396283947 62 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 48713950692958757 617673396283947 7424884941317 94143178827 51 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 7424884941317 94143178827 19165 243 58 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 19165 243 11837794825628030047 150094635296999121 78 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3096 : Basin 3397916831 43046721 := by
  have cell0 := extend 11837794825628030047 150094635296999121 200474818113479 2541865828329 62 (by decide) (by decide) (by decide +kernel) block_3084
  have cell1 := extend 200474818113479 2541865828329 3395082479 43046721 45 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3395082479 43046721 30564130919 387420489 32 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 30564130919 387420489 22281721201999 282429536481 43 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 22281721201999 282429536481 16243383346191863 205891132094649 81 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 16243383346191863 205891132094649 377347895 4782969 59 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 377347895 4782969 6391 81 24 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 6391 81 172597 2187 13 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 172597 2187 19181 243 13 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 19181 243 11847677599968573199 150094635296999121 78 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 11847677599968573199 150094635296999121 200642183764727 2541865828329 62 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 200642183764727 2541865828329 3397916831 43046721 45 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3108 : Basin 6535 81 := by
  have cell0 := extend 3397916831 43046721 30589640087 387420489 32 (by decide) (by decide) (by decide +kernel) block_3096
  have cell1 := extend 30589640087 387420489 22300317385471 282429536481 43 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 22300317385471 282429536481 16256939963942951 205891132094649 81 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 16256939963942951 205891132094649 377662823 4782969 59 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 377662823 4782969 1133512757 14348907 24 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1133512757 14348907 79 1 50 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 79 1 159 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 159 2 239 3 4 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 239 3 80 1 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 80 1 161 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 161 2 242 3 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 242 3 6535 81 7 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3120 : Basin 727 9 := by
  have cell0 := extend 6535 81 58823 729 23 (by decide) (by decide) (by decide +kernel) block_3108
  have cell1 := extend 58823 729 529535 6561 13 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 529535 6561 19613 243 16 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 19613 243 14297989 177147 77 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 14297989 177147 42896015 531441 24 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 42896015 531441 49857314470069589 617673396283947 70 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 49857314470069589 617673396283947 2533108806247 31381059609 77 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2533108806247 31381059609 68396085252317 847288609443 40 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 68396085252317 847288609443 529631 6561 46 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 529631 6561 58855 729 27 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 58855 729 529823 6561 13 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 529823 6561 727 9 16 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3132 : Basin 1169769365 14348907 := by
  have cell0 := extend 727 9 19649 243 10 (by decide) (by decide) (by decide +kernel) block_3120
  have cell1 := extend 19649 243 2185 27 8 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2185 27 81 1 5 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 81 1 163 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 163 2 94726703069 1162261467 39 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 94726703069 1162261467 129942181 1594323 48 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 129942181 1594323 389859311 4782969 39 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 389859311 4782969 94742628317 1162261467 39 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 94742628317 1162261467 2201 27 48 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2201 27 4813655 59049 26 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4813655 59049 129970733 1594323 43 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 129970733 1594323 1169769365 14348907 26 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3144 : Basin 453254830322995645 5559060566555523 := by
  have cell0 := extend 1169769365 14348907 59431 729 43 (by decide) (by decide) (by decide +kernel) block_3132
  have cell1 := extend 59431 729 1169798357 14348907 46 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1169798357 14348907 69076776894109 847288609443 45 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 69076776894109 847288609443 110131132143141585511 1350851717672992089 113 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 110131132143141585511 1350851717672992089 1604701 19683 77 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1604701 19683 43327951 531441 24 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 43327951 531441 389959751 4782969 29 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 389959751 4782969 3509703295 43046721 61 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3509703295 43046721 129992045 1594323 40 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 129992045 1594323 151084745380371263 1853020188851841 118 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 151084745380371263 1853020188851841 7675900445429 94143178827 142 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7675900445429 94143178827 453254830322995645 5559060566555523 61 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3156 : Basin 207257550426071 2541865828329 := by
  have cell0 := extend 453254830322995645 5559060566555523 207249580462039 2541865828329 118 (by decide) (by decide) (by decide +kernel) block_3144
  have cell1 := extend 207249580462039 2541865828329 36713659685867314381 450283905890997363 104 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 36713659685867314381 450283905890997363 852879691405 10460353203 104 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 852879691405 10460353203 50361759100668181 617673396283947 67 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 50361759100668181 617673396283947 621750536548229 7625597484987 77 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 621750536548229 7625597484987 3509801599 43046721 138 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3509801599 43046721 16787343201043207 205891132094649 51 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 16787343201043207 205891132094649 94765953893 1162261467 62 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 94765953893 1162261467 10529666941 129140163 62 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 10529666941 129140163 284303104559 3486784401 46 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 284303104559 3486784401 7676200600309 94143178827 69 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7676200600309 94143178827 207257550426071 2541865828329 48 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3168 : Basin 2974110224367298632925 36472996377170786403 := by
  have cell0 := extend 207257550426071 2541865828329 389992519 4782969 59 (by decide) (by decide) (by decide +kernel) block_3156
  have cell1 := extend 389992519 4782969 3509998207 43046721 61 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3509998207 43046721 1170043093 14348907 40 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1170043093 14348907 31591294583 387420489 46 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 31591294583 387420489 12239115515793514223 150094635296999121 99 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 12239115515793514223 150094635296999121 5596304412060589 68630377364883 108 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5596304412060589 68630377364883 2168123982432850543997269 26588814358957503287787 108 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2168123982432850543997269 26588814358957503287787 4079710005201035173 50031545098999707 121 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4079710005201035173 50031545098999707 151100390924327743 1853020188851841 75 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 151100390924327743 1853020188851841 31110231608977151027320306972807 381520424476945831628649898809 140 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 31110231608977151027320306972807 381520424476945831628649898809 110152188832125621863 1350851717672992089 119 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 110152188832125621863 1350851717672992089 2974110224367298632925 36472996377170786403 108 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3180 : Basin 128026096166226586065579945757 1570042899082081611640534563 := by
  have cell0 := extend 2974110224367298632925 36472996377170786403 4079713303735918501 50031545098999707 118 (by decide) (by decide) (by decide +kernel) block_3168
  have cell1 := extend 4079713303735918501 50031545098999707 110152276793055843943 1350851717672992089 86 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 110152276793055843943 1350851717672992089 2974111614149996141789 36472996377170786403 108 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2974111614149996141789 36472996377170786403 16788947595920135 205891132094649 140 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 16788947595920135 205891132094649 453301859967750589 5559060566555523 104 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 453301859967750589 5559060566555523 722710287296775333553607 8862938119652501095929 104 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 722710287296775333553607 8862938119652501095929 12239165612292054767 150094635296999121 99 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 12239165612292054767 150094635296999121 1359907778926507319 16677181699666569 108 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1359907778926507319 16677181699666569 12239174408385076975 150094635296999121 75 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 12239174408385076975 150094635296999121 526856337583062475543843759 6461081889226673298932241 116 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 526856337583062475543843759 6461081889226673298932241 19513198542277502506695677 239299329230617529590083 111 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 19513198542277502506695677 239299329230617529590083 128026096166226586065579945757 1570042899082081611640534563 169 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3192 : Basin 14225122230770703299111654261 174449211009120179071170507 := by
  have cell0 := extend 128026096166226586065579945757 1570042899082081611640534563 3456704601210484306640303749135 42391158275216203514294433201 169 (by decide) (by decide) (by decide +kernel) block_3180
  have cell1 := extend 3456704601210484306640303749135 42391158275216203514294433201 839979218358600209554293943006781 10301051460877537453973547267843 156 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 839979218358600209554293943006781 10301051460877537453973547267843 1837034550574437174687533436849953567 22528399544939174411840147874772641 156 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1837034550574437174687533436849953567 22528399544939174411840147874772641 22679438919860722050258519955306607 278128389443693511257285776231761 161 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 22679438919860722050258519955306607 278128389443693511257285776231761 204114950356117750907662946778954727 2503155504993241601315571986085849 211 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 204114950356117750907662946778954727 2503155504993241601315571986085849 2519937659911503907121398527845047 30903154382632612361920641803529 161 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2519937659911503907121398527845047 30903154382632612361920641803529 526856365253178586108171183 6461081889226673298932241 156 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 526856365253178586108171183 6461081889226673298932241 1152234873538819690727584016389 14130386091738734504764811067 143 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1152234873538819690727584016389 14130386091738734504764811067 10370113899628309079505417857069 127173474825648610542883299603 161 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 10370113899628309079505417857069 127173474825648610542883299603 3456704658395390935139913758735 42391158275216203514294433201 115 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3456704658395390935139913758735 42391158275216203514294433201 10370114050744036531334064695341 127173474825648610542883299603 161 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 10370114050744036531334064695341 127173474825648610542883299603 14225122230770703299111654261 174449211009120179071170507 115 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3204 : Basin 2135114558689770666948234795081179754978009221 26183890704263137277674192438430182020124347 := by
  have cell0 := extend 14225122230770703299111654261 174449211009120179071170507 384078301411400609793425968471 4710128697246244834921603689 143 (by decide) (by decide) (by decide +kernel) block_3192
  have cell1 := extend 384078301411400609793425968471 4710128697246244834921603689 10370114185331481293118953285677 127173474825648610542883299603 237 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 10370114185331481293118953285677 127173474825648610542883299603 2519937749000054411101678057317047 30903154382632612361920641803529 195 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2519937749000054411101678057317047 30903154382632612361920641803529 49599934726024842619023468218343873605 608266787713357709119683992618861307 150 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 49599934726024842619023468218343873605 608266787713357709119683992618861307 68038319300372721555081574728755533 834385168331080533771857328695283 143 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 68038319300372721555081574728755533 834385168331080533771857328695283 446399412981119937753233493203678707309 5474401089420219382077155933569751763 159 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 446399412981119937753233493203678707309 5474401089420219382077155933569751763 976275516253725659177847234412028844756271 11972515182562019788602740026717047105681 284 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 976275516253725659177847234412028844756271 11972515182562019788602740026717047105681 1837034621729033501629892655125961503 22528399544939174411840147874772641 211 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1837034621729033501629892655125961503 22528399544939174411840147874772641 279993083759528632173354972904639 3433683820292512484657849089281 195 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 279993083759528632173354972904639 3433683820292512484657849089281 1152234913678934795119568332805 14130386091738734504764811067 134 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1152234913678934795119568332805 14130386091738734504764811067 19216031017574112036254786172500161312559326381 235655016338368235499067731945871638181119123 195 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 19216031017574112036254786172500161312559326381 235655016338368235499067731945871638181119123 2135114558689770666948234795081179754978009221 26183890704263137277674192438430182020124347 195 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3216 : Basin 93331030192973660447434004769173 1144561273430837494885949696427 := by
  have cell0 := extend 2135114558689770666948234795081179754978009221 26183890704263137277674192438430182020124347 31110342744889103194142668404871 381520424476945831628649898809 260 (by decide) (by decide) (by decide +kernel) block_3204
  have cell1 := extend 31110342744889103194142668404871 381520424476945831628649898809 93331028839130219389742592567701 1144561273430837494885949696427 143 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 93331028839130219389742592567701 1144561273430837494885949696427 204114960108654490213420554361453543 2503155504993241601315571986085849 167 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 204114960108654490213420554361453543 2503155504993241601315571986085849 1580569169546512053162720013 19383245667680019896796723 143 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1580569169546512053162720013 19383245667680019896796723 612344881758855489698423604576367541 7509466514979724803946715958257547 184 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 612344881758855489698423604576367541 7509466514979724803946715958257547 3456704783833250636364864747535 42391158275216203514294433201 216 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3456704783833250636364864747535 42391158275216203514294433201 93331029919076404440994582374805 1144561273430837494885949696427 216 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 93331029919076404440994582374805 1144561273430837494885949696427 42675368168051635794099092063 523347633027360537213511521 161 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 42675368168051635794099092063 523347633027360537213511521 325425180174438627610792144371856378315877 3990838394187339929534246675572349035227 224 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 325425180174438627610792144371856378315877 3990838394187339929534246675572349035227 26359439594697436305376410465990889679594485 323257909929174534292273980721360271853387 208 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 26359439594697436305376410465990889679594485 323257909929174534292273980721360271853387 12052784451656334711646067214659393688959 147808829414345923316083210206383297601 202 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 12052784451656334711646067214659393688959 147808829414345923316083210206383297601 93331030192973660447434004769173 1144561273430837494885949696427 222 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3228 : Basin 526857094868986909613003695 6461081889226673298932241 := by
  have cell0 := extend 93331030192973660447434004769173 1144561273430837494885949696427 2519937834553101945914784924066487 30903154382632612361920641803529 161 (by decide) (by decide) (by decide +kernel) block_3216
  have cell1 := extend 2519937834553101945914784924066487 30903154382632612361920641803529 1152234949982127132179965913093 14130386091738734504764811067 200 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1152234949982127132179965913093 14130386091738734504764811067 58539600238518525947474935 717897987691852588770249 211 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 58539600238518525947474935 717897987691852588770249 526856420593410807236826031 6461081889226673298932241 116 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 526856420593410807236826031 6461081889226673298932241 384078353781707035054843006295 4710128697246244834921603689 111 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 384078353781707035054843006295 4710128697246244834921603689 175618819162299651551976421 2153693963075557766310747 119 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 175618819162299651551976421 2153693963075557766310747 279993122743457158257445722684607 3433683820292512484657849089281 129 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 279993122743457158257445722684607 3433683820292512484657849089281 4741708154275578739322466599 58149737003040059690390169 184 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4741708154275578739322466599 58149737003040059690390169 240903742641524949803501 2954312706550833698643 111 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 240903742641524949803501 2954312706550833698643 4079727734826033061 50031545098999707 140 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4079727734826033061 50031545098999707 12239192000571121391 150094635296999121 75 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 12239192000571121391 150094635296999121 526857094868986909613003695 6461081889226673298932241 116 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3240 : Basin 8922389621854451013271 109418989131512359209 := by
  have cell0 := extend 526857094868986909613003695 6461081889226673298932241 19513226589904333398146045 239299329230617529590083 111 (by decide) (by decide) (by decide +kernel) block_3228
  have cell1 := extend 19513226589904333398146045 239299329230617529590083 128026280186706223544385810205 1570042899082081611640534563 169 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 128026280186706223544385810205 1570042899082081611640534563 3456709569763434518568062089231 42391158275216203514294433201 169 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3456709569763434518568062089231 42391158275216203514294433201 839980425716967111052739219650109 10301051460877537453973547267843 156 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 839980425716967111052739219650109 10301051460877537453973547267843 1837037191067185588264633256868911903 22528399544939174411840147874772641 156 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1837037191067185588264633256868911903 22528399544939174411840147874772641 22679471518536628390716542424676463 278128389443693511257285776231761 161 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 22679471518536628390716542424676463 278128389443693511257285776231761 204115243744200907971785149003283431 2503155504993241601315571986085849 211 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 204115243744200907971785149003283431 2503155504993241601315571986085849 621815419088773 7625597484987 161 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 621815419088773 7625597484987 16789033495266055 205891132094649 67 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 16789033495266055 205891132094649 4079736651178139557 50031545098999707 89 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4079736651178139557 50031545098999707 151101438896347967 1853020188851841 124 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 151101438896347967 1853020188851841 8922389621854451013271 109418989131512359209 104 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3252 : Basin 31610248807 387420489 := by
  have cell0 := extend 8922389621854451013271 109418989131512359209 852973342349 10460353203 67 (by decide) (by decide) (by decide +kernel) block_3240
  have cell1 := extend 852973342349 10460353203 1359916429661730103 16677181699666569 67 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1359916429661730103 16677181699666569 6504484056749435213861887 79766443076872509863361 85 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 6504484056749435213861887 79766443076872509863361 1339220752425357735864191784505229589319 16423203268260658146231467800709255289 157 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1339220752425357735864191784505229589319 16423203268260658146231467800709255289 4815127 59049 138 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4815127 59049 3510321791 43046721 29 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3510321791 43046721 178357 2187 27 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 178357 2187 1605469 19683 18 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1605469 19683 6607 81 21 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6607 81 59479 729 13 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 59479 729 43361087 531441 24 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 43361087 531441 31610248807 387420489 62 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3264 : Basin 19837 243 := by
  have cell0 := extend 31610248807 387420489 853493495005 10460353203 40 (by decide) (by decide) (by decide +kernel) block_3252
  have cell1 := extend 853493495005 10460353203 207399590374855 2541865828329 62 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 207399590374855 2541865828329 5599823299859453 68630377364883 69 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5599823299859453 68630377364883 36740607796145293085 450283905890997363 92 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 36740607796145293085 450283905890997363 390266167 4782969 73 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 390266167 4782969 94841494325 1162261467 39 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 94841494325 1162261467 130099645 1594323 48 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 130099645 1594323 390331703 4782969 39 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 390331703 4782969 94857419573 1162261467 39 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 94857419573 1162261467 2561284546199 31381059609 48 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2561284546199 31381059609 1606573 19683 39 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1606573 19683 19837 243 21 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3276 : Basin 865906869661 10460353203 := by
  have cell0 := extend 19837 243 4820423 59049 40 (by decide) (by decide) (by decide +kernel) block_3264
  have cell1 := extend 4820423 59049 535631 6561 16 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 535631 6561 4820935 59049 20 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 4820935 59049 1607149 19683 18 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1607149 19683 4821959 59049 21 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4821959 59049 245 3 18 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 245 3 82 1 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 82 1 165 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 165 2 248 3 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 248 3 2233 27 8 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2233 27 745 9 5 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 745 9 865906869661 10460353203 34 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3288 : Basin 763 9 := by
  have cell0 := extend 865906869661 10460353203 32071867559 387420489 40 (by decide) (by decide) (by decide +kernel) block_3276
  have cell1 := extend 32071867559 387420489 181061 2187 29 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 181061 2187 20125 243 15 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 20125 243 2237 27 8 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2237 27 83 1 5 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 83 1 167 2 1 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 167 2 2257 27 5 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2257 27 251 3 7 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 251 3 84 1 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 84 1 169 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 169 2 254 3 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 254 3 763 9 5 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3300 : Basin 561607 6561 := by
  have cell0 := extend 763 9 85 1 4 (by decide) (by decide) (by decide +kernel) block_3288
  have cell1 := extend 85 1 171 2 1 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 171 2 2309 27 10 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2309 27 62351 729 13 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 62351 729 5870083070360357 68630377364883 67 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5870083070360357 68630377364883 99410725405 1162261467 51 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 99410725405 1162261467 1683541 19683 34 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1683541 19683 15155965 177147 21 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 15155965 177147 11048927861 129140163 32 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 11048927861 129140163 8054672604973 94143178827 54 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 8054672604973 94143178827 187117 2187 48 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 187117 2187 561607 6561 13 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3312 : Basin 781 9 := by
  have cell0 := extend 561607 6561 8059138224685 94143178827 39 (by decide) (by decide) (by decide +kernel) block_3300
  have cell1 := extend 8059138224685 94143178827 5054975 59049 37 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 5054975 59049 1228367117 14348907 48 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1228367117 14348907 136492517 1594323 24 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 136492517 1594323 1228498189 14348907 27 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1228498189 14348907 6935 81 26 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 6935 81 187277 2187 20 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 187277 2187 257 3 12 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 257 3 86 1 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 86 1 173 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 173 2 260 3 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 260 3 781 9 4 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3324 : Basin 194117 2187 := by
  have cell0 := extend 781 9 7031 81 12 (by decide) (by decide) (by decide +kernel) block_3312
  have cell1 := extend 7031 81 2345 27 7 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2345 27 7039 81 10 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 7039 81 87 1 7 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 87 1 175 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 175 2 263 3 4 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 263 3 88 1 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 88 1 177 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 177 2 266 3 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 266 3 7183 81 13 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 7183 81 21565 243 8 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 21565 243 194117 2187 13 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3336 : Basin 5289815 59049 := by
  have cell0 := extend 194117 2187 799 9 12 (by decide) (by decide) (by decide +kernel) block_3324
  have cell1 := extend 799 9 2401 27 5 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2401 27 89 1 8 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 89 1 179 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 179 2 2417 27 5 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2417 27 21757 243 10 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 21757 243 428308727 4782969 23 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 428308727 4782969 15863893 177147 27 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 15863893 177147 7255 81 18 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 7255 81 195893 2187 13 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 195893 2187 587743 6561 13 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 587743 6561 5289815 59049 37 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3348 : Basin 227725666320407 2541865828329 := by
  have cell0 := extend 5289815 59049 142830125 1594323 27 (by decide) (by decide) (by decide +kernel) block_3336
  have cell1 := extend 142830125 1594323 1763357 19683 24 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1763357 19683 47610895 531441 27 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 47610895 531441 6148498696430189 68630377364883 70 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6148498696430189 68630377364883 312376362095 3486784401 56 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 312376362095 3486784401 428500103 4782969 62 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 428500103 4782969 104125901861 1162261467 54 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 104125901861 1162261467 142834733 1594323 45 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 142834733 1594323 312379565167 3486784401 78 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 312379565167 3486784401 3856541887 43046721 62 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3856541887 43046721 8434264053685 94143178827 53 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 8434264053685 94143178827 227725666320407 2541865828329 59 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3360 : Basin 312408285295 3486784401 := by
  have cell0 := extend 227725666320407 2541865828329 104127286309 1162261467 56 (by decide) (by decide) (by decide +kernel) block_3348
  have cell1 := extend 104127286309 1162261467 428508295 4782969 69 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 428508295 4782969 104127892517 1162261467 54 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 104127892517 1162261467 1285541269 14348907 45 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1285541269 14348907 8434470508469 94143178827 40 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 8434470508469 94143178827 166015703419289983 1853020188851841 73 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 166015703419289983 1853020188851841 5290327 59049 73 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 5290327 59049 142843949 1594323 27 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 142843949 1594323 1285611925 14348907 24 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1285611925 14348907 11570638397 129140163 35 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 11570638397 129140163 8435006925749 94143178827 62 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 8435006925749 94143178827 312408285295 3486784401 45 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3372 : Basin 22061 243 := by
  have cell0 := extend 312408285295 3486784401 15872005 177147 40 (by decide) (by decide) (by decide +kernel) block_3360
  have cell1 := extend 15872005 177147 21773 243 37 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 21773 243 428623655 4782969 23 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 428623655 4782969 15875557 177147 27 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 15875557 177147 65351 729 18 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 65351 729 269 3 10 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 269 3 90 1 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 90 1 181 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 181 2 272 3 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 272 3 2449 27 5 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2449 27 817 9 7 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 817 9 22061 243 12 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3384 : Basin 7511 81 := by
  have cell0 := extend 22061 243 2453 27 8 (by decide) (by decide) (by decide +kernel) block_3372
  have cell1 := extend 2453 27 7367 81 7 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 7367 81 66319 729 10 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 66319 729 91 1 13 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 91 1 183 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 183 2 2473 27 7 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2473 27 275 3 5 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 275 3 92 1 2 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 92 1 185 2 1 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 185 2 278 3 2 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 278 3 5475199 59049 16 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 5475199 59049 7511 81 21 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3396 : Basin 69191 729 := by
  have cell0 := extend 7511 81 835 9 8 (by decide) (by decide) (by decide +kernel) block_3384
  have cell1 := extend 835 9 93 1 4 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 93 1 187 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 187 2 2525 27 12 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2525 27 281 3 5 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 281 3 94 1 2 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 94 1 189 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 189 2 284 3 2 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 284 3 853 9 4 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 853 9 2561 27 5 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2561 27 7687 81 7 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7687 81 69191 729 18 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3408 : Basin 204478259374865776203311909 2153693963075557766310747 := by
  have cell0 := extend 69191 729 23069 243 13 (by decide) (by decide) (by decide +kernel) block_3396
  have cell1 := extend 23069 243 1154179010361625867103 12157665459056928801 104 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1154179010361625867103 12157665459056928801 280465666151061298414381 2954312706550833698643 111 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 280465666151061298414381 2954312706550833698643 58638425863005269 617673396283947 111 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 58638425863005269 617673396283947 50452367 531441 54 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 50452367 531441 16818821 177147 35 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 16818821 177147 2171986053133391 22876792454961 67 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2171986053133391 22876792454961 10388544324244483829335 109418989131512359209 97 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 10388544324244483829335 109418989131512359209 68159246084781897969492919 717897987691852588770249 132 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 68159246084781897969492919 717897987691852588770249 7573265962081609738433983 79766443076872509863361 86 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 7573265962081609738433983 79766443076872509863361 280491417330541442671405 2954312706550833698643 115 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 280491417330541442671405 2954312706550833698643 204478259374865776203311909 2153693963075557766310747 118 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3420 : Basin 204487267010741516976106277 2153693963075557766310747 := by
  have cell0 := extend 204478259374865776203311909 2153693963075557766310747 1840304629521697165182633037 19383245667680019896796723 97 (by decide) (by decide) (by decide +kernel) block_3408
  have cell1 := extend 1840304629521697165182633037 19383245667680019896796723 613435073272502507962761583 6461081889226673298932241 138 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 613435073272502507962761583 6461081889226673298932241 1840305810113317882593936461 19383245667680019896796723 127 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1840305810113317882593936461 19383245667680019896796723 384762235297833436789 4052555153018976267 138 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 384762235297833436789 4052555153018976267 110348821157 1162261467 100 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 110348821157 1162261467 454112263 4782969 43 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 454112263 4782969 12261162173 129140163 27 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 12261162173 129140163 80446190708701 847288609443 54 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 80446190708701 847288609443 110351508133 1162261467 43 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 110351508133 1162261467 2979499108199 31381059609 51 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2979499108199 31381059609 8938631542325 94143178827 45 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 8938631542325 94143178827 204487267010741516976106277 2153693963075557766310747 94 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3432 : Basin 58646700260213845 617673396283947 := by
  have cell0 := extend 204487267010741516976106277 2153693963075557766310747 36784535095 387420489 89 (by decide) (by decide) (by decide +kernel) block_3420
  have cell1 := extend 36784535095 387420489 80447830681565 847288609443 62 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 80447830681565 847288609443 993184544717 10460353203 62 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 993184544717 10460353203 26815999484575 282429536481 54 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 26815999484575 282429536481 241344129578903 2541865828329 48 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 241344129578903 2541865828329 2172098239951951 22876792454961 81 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2172098239951951 22876792454961 58646661068637269 617673396283947 89 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 58646661068637269 617673396283947 1583460536047973623 16677181699666569 73 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1583460536047973623 16677181699666569 80448132671453 847288609443 73 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 80448132671453 847288609443 2172099850564687 22876792454961 99 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2172099850564687 22876792454961 128260327731011371559 1350851717672992089 83 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 128260327731011371559 1350851717672992089 58646700260213845 617673396283947 83 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3444 : Basin 237669089779980385363570439809812391 2503155504993241601315571986085849 := by
  have cell0 := extend 58646700260213845 617673396283947 175940135140379903 1853020188851841 81 (by decide) (by decide) (by decide +kernel) block_3432
  have cell1 := extend 175940135140379903 1853020188851841 527820474140616445 5559060566555523 81 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 527820474140616445 5559060566555523 4750384404704501477 50031545098999707 92 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 4750384404704501477 50031545098999707 1583461559860802807 16677181699666569 92 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1583461559860802807 16677181699666569 42753462391119582733 450283905890997363 181 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 42753462391119582733 450283905890997363 93501822504465225081103 984770902183611232881 91 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 93501822504465225081103 984770902183611232881 6417065366608167833447694210906558109 67585198634817523235520443624317923 221 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 6417065366608167833447694210906558109 67585198634817523235520443624317923 204488486078474225639861029 2153693963075557766310747 156 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 204488486078474225639861029 2153693963075557766310747 713007264037839697631535467159803637 7509466514979724803946715958257547 161 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 713007264037839697631535467159803637 7509466514979724803946715958257547 5521189133342176129131023591 58149737003040059690390169 195 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 5521189133342176129131023591 58149737003040059690390169 49690702347653537751855625247 523347633027360537213511521 162 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 49690702347653537751855625247 523347633027360537213511521 237669089779980385363570439809812391 2503155504993241601315571986085849 162 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3456 : Basin 1341648977272432120784966860613 14130386091738734504764811067 := by
  have cell0 := extend 237669089779980385363570439809812391 2503155504993241601315571986085849 16563567547600480977069483701 174449211009120179071170507 195 (by decide) (by decide) (by decide +kernel) block_3444
  have cell1 := extend 16563567547600480977069483701 174449211009120179071170507 447216324080360891560228885783 4710128697246244834921603689 162 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 447216324080360891560228885783 4710128697246244834921603689 68162829461439078284518327 717897987691852588770249 143 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 68162829461439078284518327 717897987691852588770249 1840396397764698122895688781 19383245667680019896796723 143 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1840396397764698122895688781 19383245667680019896796723 49690702758093593391893148703 523347633027360537213511521 170 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 49690702758093593391893148703 523347633027360537213511521 12074840771249760862357770025325 127173474825648610542883299603 213 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 12074840771249760862357770025325 127173474825648610542883299603 36224522332638748518551890930759 381520424476945831628649898809 138 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 36224522332638748518551890930759 381520424476945831628649898809 108673567035695177418612834501845 1144561273430837494885949696427 138 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 108673567035695177418612834501845 1144561273430837494885949696427 149072108421854732765355859037 1570042899082081611640534563 145 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 149072108421854732765355859037 1570042899082081611640534563 173260767424885357067364629154062535311 1824800363140073127359051977856583921 216 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 173260767424885357067364629154062535311 1824800363140073127359051977856583921 447216325560712103475420402967 4710128697246244834921603689 157 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 447216325560712103475420402967 4710128697246244834921603689 1341648977272432120784966860613 14130386091738734504764811067 176 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3468 : Basin 108673567221638357681605114791125 1144561273430837494885949696427 := by
  have cell0 := extend 1341648977272432120784966860613 14130386091738734504764811067 12074840796632480707782113048941 127173474825648610542883299603 183 (by decide) (by decide) (by decide +kernel) block_3456
  have cell1 := extend 12074840796632480707782113048941 127173474825648610542883299603 108673567179137059335778307867861 1144561273430837494885949696427 211 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 108673567179137059335778307867861 1144561273430837494885949696427 26407676825059210464675529075824175 278128389443693511257285776231761 181 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 26407676825059210464675529075824175 278128389443693511257285776231761 4024946932997887983072311885263 42391158275216203514294433201 170 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 4024946932997887983072311885263 42391158275216203514294433201 79223030482407574479300014049641101 834385168331080533771857328695283 194 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 79223030482407574479300014049641101 834385168331080533771857328695283 126307099629512380548135491515863611216183 1330279464729113309844748891857449678409 216 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 126307099629512380548135491515863611216183 1330279464729113309844748891857449678409 108673567193304158784387243508949 1144561273430837494885949696427 214 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 108673567193304158784387243508949 1144561273430837494885949696427 519782303005738179645846751228854673325 5474401089420219382077155933569751763 243 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 519782303005738179645846751228854673325 5474401089420219382077155933569751763 2934186314408106946493241383289463 30903154382632612361920641803529 200 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2934186314408106946493241383289463 30903154382632612361920641803529 326020701617691408216118892236415 3433683820292512484657849089281 183 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 326020701617691408216118892236415 3433683820292512484657849089281 12074840801354847190651758262637 127173474825648610542883299603 211 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 12074840801354847190651758262637 127173474825648610542883299603 108673567221638357681605114791125 1144561273430837494885949696427 211 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3480 : Basin 5521189328235450003589237991 58149737003040059690390169 := by
  have cell0 := extend 108673567221638357681605114791125 1144561273430837494885949696427 26407676835387025962711443158177327 278128389443693511257285776231761 181 (by decide) (by decide) (by decide +kernel) block_3468
  have cell1 := extend 26407676835387025962711443158177327 278128389443693511257285776231761 36224522413509274537694565215303 381520424476945831628649898809 170 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 36224522413509274537694565215303 381520424476945831628649898809 978062105183639878449231841667965 10301051460877537453973547267843 157 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 978062105183639878449231841667965 10301051460877537453973547267843 8802558947257221815850401162364773 92709463147897837085761925410587 183 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8802558947257221815850401162364773 92709463147897837085761925410587 5521189211740838442396617959 58149737003040059690390169 154 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5521189211740838442396617959 58149737003040059690390169 16563567709009491622028060341 174449211009120179071170507 143 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 16563567709009491622028060341 174449211009120179071170507 204488490690160244067248933 2153693963075557766310747 162 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 204488490690160244067248933 2153693963075557766310747 31167274918755012922117 328256967394537077627 161 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 31167274918755012922117 328256967394537077627 841516425058185162582407 8862938119652501095929 138 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 841516425058185162582407 8862938119652501095929 2524549293188953997229205 26588814358957503287787 107 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2524549293188953997229205 26588814358957503287787 22720943674729382994026813 239299329230617529590083 138 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 22720943674729382994026813 239299329230617529590083 5521189328235450003589237991 58149737003040059690390169 119 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3492 : Basin 49690704071861158690277389343 523347633027360537213511521 := by
  have cell0 := extend 5521189328235450003589237991 58149737003040059690390169 7573647915595659010651583 79766443076872509863361 135 (by decide) (by decide) (by decide +kernel) block_3480
  have cell1 := extend 7573647915595659010651583 79766443076872509863361 204488493793140387325520677 2153693963075557766310747 127 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 204488493793140387325520677 2153693963075557766310747 613465481955881914279985519 6461081889226673298932241 127 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 613465481955881914279985519 6461081889226673298932241 2934186382773390868276686236779127 30903154382632612361920641803529 183 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2934186382773390868276686236779127 30903154382632612361920641803529 36224523250645628572322055564359 381520424476945831628649898809 199 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 36224523250645628572322055564359 381520424476945831628649898809 5521189338755858733126716647 58149737003040059690390169 138 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5521189338755858733126716647 58149737003040059690390169 6417065622613691829427687766988787357 67585198634817523235520443624317923 170 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 6417065622613691829427687766988787357 67585198634817523235520443624317923 1840396447020567247446803533 19383245667680019896796723 157 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1840396447020567247446803533 19383245667680019896796723 108673569801212750823862806447317 1144561273430837494885949696427 162 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 108673569801212750823862806447317 1144561273430837494885949696427 14034122517922138361580625815172558444351 147808829414345923316083210206383297601 184 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 14034122517922138361580625815172558444351 147808829414345923316083210206383297601 2934186384651633738175774354932343 30903154382632612361920641803529 241 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2934186384651633738175774354932343 30903154382632612361920641803529 49690704071861158690277389343 523347633027360537213511521 183 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3504 : Basin 14251155962892573871 150094635296999121 := by
  have cell0 := extend 49690704071861158690277389343 523347633027360537213511521 447216336720537404507334710551 4710128697246244834921603689 183 (by decide) (by decide) (by decide +kernel) block_3492
  have cell1 := extend 447216336720537404507334710551 4710128697246244834921603689 12074841092044805732056742836589 127173474825648610542883299603 162 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 12074841092044805732056742836589 127173474825648610542883299603 5521189343367544751554104551 58149737003040059690390169 138 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5521189343367544751554104551 58149737003040059690390169 6417065627973676786548492665269882525 67585198634817523235520443624317923 170 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6417065627973676786548492665269882525 67585198634817523235520443624317923 1341649011093172789244336488261 14130386091738734504764811067 157 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1341649011093172789244336488261 14130386091738734504764811067 16563568039326006291517089461 174449211009120179071170507 119 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 16563568039326006291517089461 174449211009120179071170507 22720943818844571069882685 239299329230617529590083 170 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 22720943818844571069882685 239299329230617529590083 5521189363255440706022214887 58149737003040059690390169 119 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 5521189363255440706022214887 58149737003040059690390169 68162831744764089361359799 717897987691852588770249 135 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 68162831744764089361359799 717897987691852588770249 93501827008064852451599 984770902183611232881 138 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 93501827008064852451599 984770902183611232881 4750384954460315365 50031545098999707 221 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 4750384954460315365 50031545098999707 14251155962892573871 150094635296999121 92 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3516 : Basin 31167339247582245243653 328256967394537077627 := by
  have cell0 := extend 14251155962892573871 150094635296999121 6516303846661357 68630377364883 83 (by decide) (by decide) (by decide +kernel) block_3504
  have cell1 := extend 6516303846661357 68630377364883 241344666449815 2541865828329 78 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 241344666449815 2541865828329 2172103071790159 22876792454961 81 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2172103071790159 22876792454961 58646791528268885 617673396283947 89 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 58646791528268885 617673396283947 1583464058458027255 16677181699666569 73 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1583464058458027255 16677181699666569 175940512023760127 1853020188851841 73 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 175940512023760127 1853020188851841 724035073091269 7625597484987 78 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 724035073091269 7625597484987 204488905390683847783459621 2153693963075557766310747 105 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 204488905390683847783459621 2153693963075557766310747 10389112798360925531735 109418989131512359209 104 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 10389112798360925531735 109418989131512359209 4750394550490996453 50031545098999707 138 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4750394550490996453 50031545098999707 19548949120947911 205891132094649 86 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 19548949120947911 205891132094649 31167339247582245243653 328256967394537077627 167 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3528 : Basin 384781982882105738869 4052555153018976267 := by
  have cell0 := extend 31167339247582245243653 328256967394537077627 613466740550497056038650223 6461081889226673298932241 170 (by decide) (by decide) (by decide +kernel) block_3516
  have cell1 := extend 613466740550497056038650223 6461081889226673298932241 841518165314220155791751 8862938119652501095929 119 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 841518165314220155791751 8862938119652501095929 93502018868646642573583 984770902183611232881 170 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 93502018868646642573583 984770902183611232881 128260658670052688423 1350851717672992089 167 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 128260658670052688423 1350851717672992089 280506061707673880601389 2954312706550833698643 119 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 280506061707673880601389 2954312706550833698643 527821643445462781 5559060566555523 119 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 527821643445462781 5559060566555523 613466759423197157028856175 6461081889226673298932241 119 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 613466759423197157028856175 6461081889226673298932241 7573663732166678006740415 79766443076872509863361 107 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 7573663732166678006740415 79766443076872509863361 3463037830545788860957 36472996377170786403 116 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3463037830545788860957 36472996377170786403 14251184510466448559 150094635296999121 119 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 14251184510466448559 150094635296999121 31167340551877913692933 328256967394537077627 119 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 31167340551877913692933 328256967394537077627 384781982882105738869 4052555153018976267 146 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3540 : Basin 963169140815681006337286048760709475807142169279978541 10144175740568179028790664417176723510595582355545683 := by
  have cell0 := extend 384781982882105738869 4052555153018976267 10389113546612947971671 109418989131512359209 119 (by decide) (by decide) (by decide +kernel) block_3528
  have cell1 := extend 10389113546612947971671 109418989131512359209 93502021989885275922703 984770902183611232881 200 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 93502021989885275922703 984770902183611232881 2524554594852802356755605 26588814358957503287787 107 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2524554594852802356755605 26588814358957503287787 2139026352138638882743207466346513631 22528399544939174411840147874772641 157 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2139026352138638882743207466346513631 22528399544939174411840147874772641 57753711510219129912637362141154116485 608266787713357709119683992618861307 157 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 57753711510219129912637362141154116485 608266787713357709119683992618861307 519783403611779209842302343668773035949 5474401089420219382077155933569751763 200 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 519783403611779209842302343668773035949 5474401089420219382077155933569751763 146802185753856418790575159566407726289602383851277 1546132562196033993109383389296863818106322566003 297 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 146802185753856418790575159566407726289602383851277 1546132562196033993109383389296863818106322566003 173261134550464430366478170821848337039 1824800363140073127359051977856583921 200 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 173261134550464430366478170821848337039 1824800363140073127359051977856583921 42102455695960926985339856353693005776317 443426488243037769948249630619149892803 200 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 42102455695960926985339856353693005776317 443426488243037769948249630619149892803 828702635470525368732091438059517419009421975 8727963568087712425891397479476727340041449 183 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 828702635470525368732091438059517419009421975 8727963568087712425891397479476727340041449 1812372663783675884386524615114717196560638357501 19088056323407827075424486287615602692670648963 295 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1812372663783675884386524615114717196560638357501 19088056323407827075424486287615602692670648963 963169140815681006337286048760709475807142169279978541 10144175740568179028790664417176723510595582355545683 276 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3552 : Basin 2934192528163993996064876895502967 30903154382632612361920641803529 := by
  have cell0 := extend 963169140815681006337286048760709475807142169279978541 10144175740568179028790664417176723510595582355545683 35672931141347329800916301138291943222339349280631127 375710212613636260325580163599137907799836383538729 276 (by decide) (by decide) (by decide +kernel) block_3540
  have cell1 := extend 35672931141347329800916301138291943222339349280631127 375710212613636260325580163599137907799836383538729 702150303656029431584514417984742228202623285567010503717 7395104114874202511988394360121831439224179537192802907 352 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 702150303656029431584514417984742228202623285567010503717 7395104114874202511988394360121831439224179537192802907 511867571365959079471463990651406227344437122746542030521693 5391030899743293631239539488528815119194426882613553319203 281 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 511867571365959079471463990651406227344437122746542030521693 5391030899743293631239539488528815119194426882613553319203 963169140819862396062010540599747422983263737062349869 10144175740568179028790664417176723510595582355545683 306 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 963169140819862396062010540599747422983263737062349869 10144175740568179028790664417176723510595582355545683 107018793424738887690202985388048820863038309138955269 1127130637840908780976740490797413723399509150616187 259 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 107018793424738887690202985388048820863038309138955269 1127130637840908780976740490797413723399509150616187 234050101220099078898961071996151208762350455250072501943 2465034704958067503996131453373943813074726512397600969 360 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 234050101220099078898961071996151208762350455250072501943 2465034704958067503996131453373943813074726512397600969 378922101273789547669884542395210677629861 3990838394187339929534246675572349035227 276 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 378922101273789547669884542395210677629861 3990838394187339929534246675572349035227 108673797316460743123637002241237 1144561273430837494885949696427 200 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 108673797316460743123637002241237 1144561273430837494885949696427 613466766720367758531690863 6461081889226673298932241 387 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 613466766720367758531690863 6461081889226673298932241 22720991362682420465541437 239299329230617529590083 107 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 22720991362682420465541437 239299329230617529590083 1559350211333859623570822404606439612167 16423203268260658146231467800709255289 183 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1559350211333859623570822404606439612167 16423203268260658146231467800709255289 2934192528163993996064876895502967 30903154382632612361920641803529 211 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3564 : Basin 57753711553613838172904458089363014533 608266787713357709119683992618861307 := by
  have cell0 := extend 2934192528163993996064876895502967 30903154382632612361920641803529 79223198260730069348655333472256653 834385168331080533771857328695283 241 (by decide) (by decide) (by decide +kernel) block_3552
  have cell1 := extend 79223198260730069348655333472256653 834385168331080533771857328695283 57753711532091563368283572168070398853 608266787713357709119683992618861307 219 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 57753711532091563368283572168070398853 608266787713357709119683992618861307 16563602703899887677645203125 174449211009120179071170507 227 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 16563602703899887677645203125 174449211009120179071170507 447217273097530687664968242455 4710128697246244834921603689 170 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 447217273097530687664968242455 4710128697246244834921603689 12074866373928476472133495372141 127173474825648610542883299603 153 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 12074866373928476472133495372141 127173474825648610542883299603 36224599124146612657835308723271 381520424476945831628649898809 153 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 36224599124146612657835308723271 381520424476945831628649898809 108673797377162204456375571383509 1144561273430837494885949696427 153 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 108673797377162204456375571383509 1144561273430837494885949696427 713008784594517424856556521750976245 7509466514979724803946715958257547 214 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 713008784594517424856556521750976245 7509466514979724803946715958257547 978064176403904573073119432878973 10301051460877537453973547267843 238 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 978064176403904573073119432878973 10301051460877537453973547267843 713008784611291270603709501550024437 7509466514979724803946715958257547 170 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 713008784611291270603709501550024437 7509466514979724803946715958257547 326021392140931346334866004577919 3433683820292512484657849089281 219 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 326021392140931346334866004577919 3433683820292512484657849089281 57753711553613838172904458089363014533 608266787713357709119683992618861307 276 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3576 : Basin 519783405176515653346644328747302789037 5474401089420219382077155933569751763 := by
  have cell0 := extend 57753711553613838172904458089363014533 608266787713357709119683992618861307 173261134660996257023624046802451434127 1824800363140073127359051977856583921 219 (by decide) (by decide) (by decide +kernel) block_3564
  have cell1 := extend 173261134660996257023624046802451434127 1824800363140073127359051977856583921 49690808130146407106645160991 523347633027360537213511521 276 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 49690808130146407106645160991 523347633027360537213511521 1341651819661526944469095759685 14130386091738734504764811067 153 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1341651819661526944469095759685 14130386091738734504764811067 613466767152713322759258479 6461081889226673298932241 170 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 613466767152713322759258479 6461081889226673298932241 31167340710207588092677 328256967394537077627 124 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 31167340710207588092677 328256967394537077627 841518199879292320278919 8862938119652501095929 200 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 841518199879292320278919 8862938119652501095929 22720991407999891715957053 239299329230617529590083 135 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 22720991407999891715957053 239299329230617529590083 93502022271360252633359 984770902183611232881 130 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 93502022271360252633359 984770902183611232881 2524554602452626727943317 26588814358957503287787 107 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2524554602452626727943317 26588814358957503287787 2139026358577883506217865841155278047 22528399544939174411840147874772641 157 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2139026358577883506217865841155278047 22528399544939174411840147874772641 57753711684078734746453138260990755717 608266787713357709119683992618861307 157 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 57753711684078734746453138260990755717 608266787713357709119683992618861307 519783405176515653346644328747302789037 5474401089420219382077155933569751763 200 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3588 : Basin 234050101924674716370084110445130505396656261808521608887 2465034704958067503996131453373943813074726512397600969 := by
  have cell0 := extend 519783405176515653346644328747302789037 5474401089420219382077155933569751763 146802186195784207244434909723044302839213602254605 1546132562196033993109383389296863818106322566003 297 (by decide) (by decide) (by decide +kernel) block_3576
  have cell1 := extend 146802186195784207244434909723044302839213602254605 1546132562196033993109383389296863818106322566003 173261135072043244867925499181358254735 1824800363140073127359051977856583921 200 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 173261135072043244867925499181358254735 1824800363140073127359051977856583921 42102455822704578909191557145053915776445 443426488243037769948249630619149892803 200 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 42102455822704578909191557145053915776445 443426488243037769948249630619149892803 828702637965220669549264464735874210541941399 8727963568087712425891397479476727340041449 183 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 828702637965220669549264464735874210541941399 8727963568087712425891397479476727340041449 1812372669239574507273682024455909499642258337789 19088056323407827075424486287615602692670648963 295 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1812372669239574507273682024455909499642258337789 19088056323407827075424486287615602692670648963 963169143715169226383059869538402054549141373224213549 10144175740568179028790664417176723510595582355545683 276 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 963169143715169226383059869538402054549141373224213549 10144175740568179028790664417176723510595582355545683 35672931248735782395204220426354631323894875352639831 375710212613636260325580163599137907799836383538729 276 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 35672931248735782395204220426354631323894875352639831 375710212613636260325580163599137907799836383538729 702150305769756343997883533331680118105540705242357824549 7395104114874202511988394360121831439224179537192802907 352 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 702150305769756343997883533331680118105540705242357824549 7395104114874202511988394360121831439224179537192802907 511867572906865998620810075739323949083663921689870227408221 5391030899743293631239539488528815119194426882613553319203 281 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 511867572906865998620810075739323949083663921689870227408221 5391030899743293631239539488528815119194426882613553319203 963169143719350616107784361377440001725262941006584877 10144175740568179028790664417176723510595582355545683 306 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 963169143719350616107784361377440001725262941006584877 10144175740568179028790664417176723510595582355545683 107018793746904245473066743252236885167704887354981381 1127130637840908780976740490797413723399509150616187 259 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 107018793746904245473066743252236885167704887354981381 1127130637840908780976740490797413723399509150616187 234050101924674716370084110445130505396656261808521608887 2465034704958067503996131453373943813074726512397600969 360 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3600 : Basin 36224599233195785776341267754055 381520424476945831628649898809 := by
  have cell0 := extend 234050101924674716370084110445130505396656261808521608887 2465034704958067503996131453373943813074726512397600969 378922102414482414984549849517458867631013 3990838394187339929534246675572349035227 276 (by decide) (by decide) (by decide +kernel) block_3588
  have cell1 := extend 378922102414482414984549849517458867631013 3990838394187339929534246675572349035227 108673797643608262479154879333589 1144561273430837494885949696427 200 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 108673797643608262479154879333589 1144561273430837494885949696427 613466768567125080730304879 6461081889226673298932241 387 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 613466768567125080730304879 6461081889226673298932241 22720991431080839806230845 239299329230617529590083 107 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 22720991431080839806230845 239299329230617529590083 1559350216028068954083848359842028871431 16423203268260658146231467800709255289 183 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1559350216028068954083848359842028871431 16423203268260658146231467800709255289 2934192536996977018663859576996471 30903154382632612361920641803529 211 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2934192536996977018663859576996471 30903154382632612361920641803529 79223198499220610958827865872581261 834385168331080533771857328695283 241 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 79223198499220610958827865872581261 834385168331080533771857328695283 57753711705951168202099348287907038085 608266787713357709119683992618861307 219 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 57753711705951168202099348287907038085 608266787713357709119683992618861307 16563602753762335377007781557 174449211009120179071170507 227 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 16563602753762335377007781557 174449211009120179071170507 447217274443816775547757860119 4710128697246244834921603689 170 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 447217274443816775547757860119 4710128697246244834921603689 12074866410278200844968815049069 127173474825648610542883299603 153 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 12074866410278200844968815049069 127173474825648610542883299603 36224599233195785776341267754055 381520424476945831628649898809 153 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3612 : Basin 16563602765291550423076251317 174449211009120179071170507 := by
  have cell0 := extend 36224599233195785776341267754055 381520424476945831628649898809 108673797704309723811893448475861 1144561273430837494885949696427 153 (by decide) (by decide) (by decide +kernel) block_3600
  have cell1 := extend 108673797704309723811893448475861 1144561273430837494885949696427 713008786740932299348109313353897717 7509466514979724803946715958257547 214 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 713008786740932299348109313353897717 7509466514979724803946715958257547 978064179348232247272780326710141 10301051460877537453973547267843 238 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 978064179348232247272780326710141 10301051460877537453973547267843 713008786757706145095262293152945909 7509466514979724803946715958257547 170 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 713008786757706145095262293152945909 7509466514979724803946715958257547 326021393122373904401419635854975 3433683820292512484657849089281 219 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 326021393122373904401419635854975 3433683820292512484657849089281 57753711727473443006720234209199653765 608266787713357709119683992618861307 276 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 57753711727473443006720234209199653765 608266787713357709119683992618861307 173261135182575071525071375161961351823 1824800363140073127359051977856583921 219 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 173261135182575071525071375161961351823 1824800363140073127359051977856583921 49690808279733750204732896287 523347633027360537213511521 276 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 49690808279733750204732896287 523347633027360537213511521 1341651823700385208117464612677 14130386091738734504764811067 153 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1341651823700385208117464612677 14130386091738734504764811067 613466768999470644957872495 6461081889226673298932241 170 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 613466768999470644957872495 6461081889226673298932241 1341651823914828607974338150213 14130386091738734504764811067 124 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1341651823914828607974338150213 14130386091738734504764811067 16563602765291550423076251317 174449211009120179071170507 124 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3624 : Basin 1559350218500738889498117175768594407175 16423203268260658146231467800709255289 := by
  have cell0 := extend 16563602765291550423076251317 174449211009120179071170507 7573663816365079438570943 79766443076872509863361 124 (by decide) (by decide) (by decide +kernel) block_3612
  have cell1 := extend 7573663816365079438570943 79766443076872509863361 1840400307394728702082221133 19383245667680019896796723 130 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1840400307394728702082221133 19383245667680019896796723 204488923059871543350897445 2153693963075557766310747 130 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 204488923059871543350897445 2153693963075557766310747 1840400307682959078233932877 19383245667680019896796723 151 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1840400307682959078233932877 19383245667680019896796723 613466769323729818128548207 6461081889226673298932241 130 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 613466769323729818128548207 6461081889226673298932241 57753711769353000812196551306238100357 608266787713357709119683992618861307 238 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 57753711769353000812196551306238100357 608266787713357709119683992618861307 67124913766870323371593775723529502115480797639 706965049015104706497203195837614914543357369 183 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 67124913766870323371593775723529502115480797639 706965049015104706497203195837614914543357369 237669595765022328647338587036469159 2503155504993241601315571986085849 227 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 237669595765022328647338587036469159 2503155504993241601315571986085849 1840400308259419830537356365 19383245667680019896796723 183 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1840400308259419830537356365 19383245667680019896796723 149072425001294808402517580893 1570042899082081611640534563 130 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 149072425001294808402517580893 1570042899082081611640534563 22720991467109636825194813 239299329230617529590083 124 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 22720991467109636825194813 239299329230617529590083 1559350218500738889498117175768594407175 16423203268260658146231467800709255289 183 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3636 : Basin 326021393639347762148410849037951 3433683820292512484657849089281 := by
  have cell0 := extend 1559350218500738889498117175768594407175 16423203268260658146231467800709255289 2934192541649741738386780495643255 30903154382632612361920641803529 211 (by decide) (by decide) (by decide +kernel) block_3624
  have cell1 := extend 2934192541649741738386780495643255 30903154382632612361920641803529 79223198624845258391346730676044429 834385168331080533771857328695283 241 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 79223198624845258391346730676044429 834385168331080533771857328695283 57753711797531536180405600729631687557 608266787713357709119683992618861307 219 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 57753711797531536180405600729631687557 608266787713357709119683992618861307 16563602780027328403832514229 174449211009120179071170507 227 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 16563602780027328403832514229 174449211009120179071170507 447217275152971587272025642263 4710128697246244834921603689 170 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 447217275152971587272025642263 4710128697246244834921603689 12074866429425380761524045166957 127173474825648610542883299603 153 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 12074866429425380761524045166957 127173474825648610542883299603 36224599290637325526006958107719 381520424476945831628649898809 153 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 36224599290637325526006958107719 381520424476945831628649898809 108673797876634343060890519536853 1144561273430837494885949696427 153 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 108673797876634343060890519536853 1144561273430837494885949696427 713008787871554126240779096585066229 7509466514979724803946715958257547 214 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 713008787871554126240779096585066229 7509466514979724803946715958257547 978064180899153820513753966259069 10301051460877537453973547267843 238 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 978064180899153820513753966259069 10301051460877537453973547267843 713008787888327971987932076384114421 7509466514979724803946715958257547 170 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 713008787888327971987932076384114421 7509466514979724803946715958257547 326021393639347762148410849037951 3433683820292512484657849089281 219 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3648 : Basin 7458323840558925933574276294463068073141389135 78551672112789411833022577315290546060373041 := by
  have cell0 := extend 326021393639347762148410849037951 3433683820292512484657849089281 57753711819053810985026486650924303237 608266787713357709119683992618861307 276 (by decide) (by decide) (by decide +kernel) block_3636
  have cell1 := extend 57753711819053810985026486650924303237 608266787713357709119683992618861307 173261135457316175459990132487135300239 1824800363140073127359051977856583921 219 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 173261135457316175459990132487135300239 1824800363140073127359051977856583921 49690808358528729285207094303 523347633027360537213511521 276 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 49690808358528729285207094303 523347633027360537213511521 1341651825827849643290267959109 14130386091738734504764811067 153 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1341651825827849643290267959109 14130386091738734504764811067 1154345957442410238815 12157665459056928801 170 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1154345957442410238815 12157665459056928801 1840400312890422069241513037 19383245667680019896796723 116 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1840400312890422069241513037 19383245667680019896796723 280506068115902525186861 2954312706550833698643 135 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 280506068115902525186861 2954312706550833698643 31167341026866936892165 328256967394537077627 119 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 31167341026866936892165 328256967394537077627 3463037907511602805277 36472996377170786403 146 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3463037907511602805277 36472996377170786403 1840400329528267205120033869 19383245667680019896796723 170 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1840400329528267205120033869 19383245667680019896796723 36224599693234549982866368343111 381520424476945831628649898809 151 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 36224599693234549982866368343111 381520424476945831628649898809 7458323840558925933574276294463068073141389135 78551672112789411833022577315290546060373041 208 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3660 : Basin 841518213495644318656903 8862938119652501095929 := by
  have cell0 := extend 7458323840558925933574276294463068073141389135 78551672112789411833022577315290546060373041 963169156485200187793864608465989278383781714618473517 10144175740568179028790664417176723510595582355545683 241 (by decide) (by decide) (by decide +kernel) block_3648
  have cell1 := extend 963169156485200187793864608465989278383781714618473517 10144175740568179028790664417176723510595582355545683 67124914567688789393738318395975226778833191367 706965049015104706497203195837614914543357369 241 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 67124914567688789393738318395975226778833191367 706965049015104706497203195837614914543357369 30692690704623621117147054448209759684286261 323257909929174534292273980721360271853387 216 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 30692690704623621117147054448209759684286261 323257909929174534292273980721360271853387 173261137421690345648903404704282839695 1824800363140073127359051977856583921 208 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 173261137421690345648903404704282839695 1824800363140073127359051977856583921 1341651841102327136033708392261 14130386091738734504764811067 183 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1341651841102327136033708392261 14130386091738734504764811067 326021397555509504198063544405631 3433683820292512484657849089281 151 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 326021397555509504198063544405631 3433683820292512484657849089281 8802577734603219523155030286305125 92709463147897837085761925410587 138 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 8802577734603219523155030286305125 92709463147897837085761925410587 4024955525668164649535947783631 42391158275216203514294433201 138 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4024955525668164649535947783631 42391158275216203514294433201 978064192997094166395065798175613 10301051460877537453973547267843 151 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 978064192997094166395065798175613 10301051460877537453973547267843 12074866581726860431477488564589 127173474825648610542883299603 151 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 12074866581726860431477488564589 127173474825648610542883299603 5521200997808173652214877415 58149737003040059690390169 124 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 5521200997808173652214877415 58149737003040059690390169 841518213495644318656903 8862938119652501095929 170 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3672 : Basin 1840400400979031979585373261 19383245667680019896796723 := by
  have cell0 := extend 841518213495644318656903 8862938119652501095929 5521201010706482985003977959 58149737003040059690390169 130 (by decide) (by decide) (by decide +kernel) block_3660
  have cell1 := extend 5521201010706482985003977959 58149737003040059690390169 42753554630910973453 450283905890997363 153 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 42753554630910973453 450283905890997363 1154345979432642794335 12157665459056928801 146 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1154345979432642794335 12157665459056928801 2524554659200620860718229 26588814358957503287787 116 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2524554659200620860718229 26588814358957503287787 237669601695049682158631234867447719 2503155504993241601315571986085849 140 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 237669601695049682158631234867447719 2503155504993241601315571986085849 68162976518992703618671543 717897987691852588770249 138 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 68162976518992703618671543 717897987691852588770249 613466790976777341781737839 6461081889226673298932241 119 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 613466790976777341781737839 6461081889226673298932241 7573664121717050658010559 79766443076872509863361 107 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 7573664121717050658010559 79766443076872509863361 3463038008666672560669 36472996377170786403 116 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3463038008666672560669 36472996377170786403 204488931932908389270661925 2153693963075557766310747 119 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 204488931932908389270661925 2153693963075557766310747 280506080531587826033453 2954312706550833698643 92 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 280506080531587826033453 2954312706550833698643 1840400400979031979585373261 19383245667680019896796723 116 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3684 : Basin 816082318534372560009124013763454524722277250058041682435825898151 8595044557171427132038716315969726107279416250769088168531684569 := by
  have cell0 := extend 1840400400979031979585373261 19383245667680019896796723 128260668290779431463 1350851717672992089 107 (by decide) (by decide) (by decide +kernel) block_3672
  have cell1 := extend 128260668290779431463 1350851717672992089 1154346032209200927583 12157665459056928801 83 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1154346032209200927583 12157665459056928801 1583465067775341815 16677181699666569 92 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1583465067775341815 16677181699666569 2524554781354713439190165 26588814358957503287787 92 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2524554781354713439190165 26588814358957503287787 10389114372895936245335 109418989131512359209 129 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 10389114372895936245335 109418989131512359209 280506088631140232045357 2954312706550833698643 135 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 280506088631140232045357 2954312706550833698643 613466817669268735822987631 6461081889226673298932241 107 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 613466817669268735822987631 6461081889226673298932241 42753557379690042893 450283905890997363 130 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 42753557379690042893 450283905890997363 93502030314837565628687 984770902183611232881 105 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 93502030314837565628687 984770902183611232881 149072438083300360833491557469 1570042899082081611640534563 138 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 149072438083300360833491557469 1570042899082081611640534563 841518277337137718028679 8862938119652501095929 138 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 841518277337137718028679 8862938119652501095929 816082318534372560009124013763454524722277250058041682435825898151 8595044557171427132038716315969726107279416250769088168531684569 303 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3696 : Basin 149072439914806242894015388765 1570042899082081611640534563 := by
  have cell0 := extend 816082318534372560009124013763454524722277250058041682435825898151 8595044557171427132038716315969726107279416250769088168531684569 41461277171067735654755133418076965078651986099889861242172013 436673502879206784130402698570834024654748577491697818855443 278 (by decide) (by decide) (by decide +kernel) block_3684
  have cell1 := extend 41461277171067735654755133418076965078651986099889861242172013 436673502879206784130402698570834024654748577491697818855443 16062948276936013120721004809175029135489342154784564857756348430261781 169176262018805200239918053247232118969580750063887962421209147371627 298 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 16062948276936013120721004809175029135489342154784564857756348430261781 169176262018805200239918053247232118969580750063887962421209147371627 948501032810013973533207813391936588297434261030865885609461129587586775517 9989689095948428268966921126195809393034773710522520293009978943147202723 298 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 948501032810013973533207813391936588297434261030865885609461129587586775517 9989689095948428268966921126195809393034773710522520293009978943147202723 35129667882096147843055282872613202408431987520399882558222053668184489319 369988485035126972924700782451696644186473100389722973815184405301748249 332 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 35129667882096147843055282872613202408431987520399882558222053668184489319 369988485035126972924700782451696644186473100389722973815184405301748249 25609527886515415071866523730107035803593206445786611370783813805297497676367 269721605590607563262106870407286853611938890184108047911269431464974473521 314 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 25609527886515415071866523730107035803593206445786611370783813805297497676367 269721605590607563262106870407286853611938890184108047911269431464974473521 272027439544470028112527360411620900450621993683134232735647062925 2865014852390475710679572105323242035759805416923029389510561523 329 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 272027439544470028112527360411620900450621993683134232735647062925 2865014852390475710679572105323242035759805416923029389510561523 2934192803193151265305193334276727 30903154382632612361920641803529 278 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2934192803193151265305193334276727 30903154382632612361920641803529 447217314978043070253736465687 4710128697246244834921603689 194 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 447217314978043070253736465687 4710128697246244834921603689 22720993524131515405738301 239299329230617529590083 221 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 22720993524131515405738301 239299329230617529590083 613466826304472420561781103 6461081889226673298932241 146 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 613466826304472420561781103 6461081889226673298932241 280506095448112324256557 2954312706550833698643 116 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 280506095448112324256557 2954312706550833698643 149072439914806242894015388765 1570042899082081611640534563 146 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3708 : Basin 16062948620795866502027124414613123582324196065617207413110114667044373 169176262018805200239918053247232118969580750063887962421209147371627 := by
  have cell0 := extend 149072439914806242894015388765 1570042899082081611640534563 7573664586106232009668031 79766443076872509863361 107 (by decide) (by decide) (by decide +kernel) block_3696
  have cell1 := extend 7573664586106232009668031 79766443076872509863361 204488943896925858298964773 2153693963075557766310747 162 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 204488943896925858298964773 2153693963075557766310747 149072440364877975254913277021 1570042899082081611640534563 124 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 149072440364877975254913277021 1570042899082081611640534563 613466832843699079503741295 6461081889226673298932241 138 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 613466832843699079503741295 6461081889226673298932241 22720993830376290066932029 239299329230617529590083 135 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 22720993830376290066932029 239299329230617529590083 204488944761616986754100005 2153693963075557766310747 138 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 204488944761616986754100005 2153693963075557766310747 149072440860345991859705764957 1570042899082081611640534563 146 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 149072440860345991859705764957 1570042899082081611640534563 68162981779359246352507831 717897987691852588770249 107 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 68162981779359246352507831 717897987691852588770249 841518295351536227510663 8862938119652501095929 138 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 841518295351536227510663 8862938119652501095929 816082336004262992428273513607893606510361074212522328442723537575 8595044557171427132038716315969726107279416250769088168531684569 303 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 816082336004262992428273513607893606510361074212522328442723537575 8595044557171427132038716315969726107279416250769088168531684569 41461278058630121084778478428717572800446622291246902648812141 436673502879206784130402698570834024654748577491697818855443 278 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 41461278058630121084778478428717572800446622291246902648812141 436673502879206784130402698570834024654748577491697818855443 16062948620795866502027124414613123582324196065617207413110114667044373 169176262018805200239918053247232118969580750063887962421209147371627 298 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3720 : Basin 841518311395609900018055 8862938119652501095929 := by
  have cell0 := extend 16062948620795866502027124414613123582324196065617207413110114667044373 169176262018805200239918053247232118969580750063887962421209147371627 948501053114594455845952869973450627288585549611622595860545672103362050525 9989689095948428268966921126195809393034773710522520293009978943147202723 298 (by decide) (by decide) (by decide +kernel) block_3708
  have cell1 := extend 948501053114594455845952869973450627288585549611622595860545672103362050525 9989689095948428268966921126195809393034773710522520293009978943147202723 35129668634117647187971766449706314963659813023390871826780740428028018023 369988485035126972924700782451696644186473100389722973815184405301748249 332 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 35129668634117647187971766449706314963659813023390871826780740428028018023 369988485035126972924700782451696644186473100389722973815184405301748249 25609528434739088094310640257807914856354291237467042547563096453223430101583 269721605590607563262106870407286853611938890184108047911269431464974473521 314 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 25609528434739088094310640257807914856354291237467042547563096453223430101583 269721605590607563262106870407286853611938890184108047911269431464974473521 272027445367766838918910527026433927713316601734627781404612942733 2865014852390475710679572105323242035759805416923029389510561523 329 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 272027445367766838918910527026433927713316601734627781404612942733 2865014852390475710679572105323242035759805416923029389510561523 2934192866005474981564625736008311 30903154382632612361920641803529 278 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2934192866005474981564625736008311 30903154382632612361920641803529 447217324551633028531351524631 4710128697246244834921603689 194 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 447217324551633028531351524631 4710128697246244834921603689 22720994010520275161751869 239299329230617529590083 221 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 22720994010520275161751869 239299329230617529590083 613466839436968933974147439 6461081889226673298932241 146 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 613466839436968933974147439 6461081889226673298932241 1154346093232096269151 12157665459056928801 116 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1154346093232096269151 12157665459056928801 31167344658004087622405 328256967394537077627 167 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 31167344658004087622405 328256967394537077627 613466847043830179579625839 6461081889226673298932241 170 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 613466847043830179579625839 6461081889226673298932241 841518311395609900018055 8862938119652501095929 119 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3732 : Basin 42753563976759809549 450283905890997363 := by
  have cell0 := extend 841518311395609900018055 8862938119652501095929 93502035099912169709839 984770902183611232881 170 (by decide) (by decide) (by decide +kernel) block_3720
  have cell1 := extend 93502035099912169709839 984770902183611232881 128260680935163150887 1350851717672992089 167 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 128260680935163150887 1350851717672992089 280506110401470462010157 2954312706550833698643 119 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 280506110401470462010157 2954312706550833698643 204488954788916741466598181 2153693963075557766310747 119 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 204488954788916741466598181 2153693963075557766310747 49690816073658686415939400735 523347633027360537213511521 135 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 49690816073658686415939400735 523347633027360537213511521 5521201802359182111735090407 58149737003040059690390169 162 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5521201802359182111735090407 58149737003040059690390169 2524555011627632667573397 26588814358957503287787 151 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2524555011627632667573397 26588814358957503287787 68162985602176458176193463 717897987691852588770249 138 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 68162985602176458176193463 717897987691852588770249 3463038455618149251613 36472996377170786403 138 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3463038455618149251613 36472996377170786403 93502039427589936636175 984770902183611232881 119 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 93502039427589936636175 984770902183611232881 4750395753081839333 50031545098999707 104 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 4750395753081839333 50031545098999707 42753563976759809549 450283905890997363 99 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3744 : Basin 80448736651229 847288609443 := by
  have cell0 := extend 42753563976759809549 450283905890997363 58646864542712917 617673396283947 105 (by decide) (by decide) (by decide +kernel) block_3732
  have cell1 := extend 58646864542712917 617673396283947 1154346240910251774815 12157665459056928801 127 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1154346240910251774815 12157665459056928801 31167349067526751341317 328256967394537077627 105 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 31167349067526751341317 328256967394537077627 1583465411372725495 16677181699666569 105 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1583465411372725495 16677181699666569 7573666077140000382924223 79766443076872509863361 137 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 7573666077140000382924223 79766443076872509863361 3463039053683755285021 36472996377170786403 99 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3463039053683755285021 36472996377170786403 42753571604621727245 450283905890997363 105 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 42753571604621727245 450283905890997363 204489025195683611767057189 2153693963075557766310747 105 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 204489025195683611767057189 2153693963075557766310747 10389118885085498207831 109418989131512359209 104 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 10389118885085498207831 109418989131512359209 4750397333629804261 50031545098999707 138 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4750397333629804261 50031545098999707 2979570411367 31381059609 86 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2979570411367 31381059609 80448736651229 847288609443 62 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3756 : Basin 193 2 := by
  have cell0 := extend 80448736651229 847288609443 8938778342965 94143178827 62 (by decide) (by decide) (by decide +kernel) block_3744
  have cell1 := extend 8938778342965 94143178827 175942535154683135 1853020188851841 64 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 175942535154683135 1853020188851841 110355702437 1162261467 67 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 110355702437 1162261467 2979612354407 31381059609 51 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2979612354407 31381059609 50460559 531441 45 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 50460559 531441 69223 729 35 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 69223 729 623263 6561 13 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 623263 6561 95 1 15 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 95 1 191 2 1 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 191 2 287 3 4 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 287 3 96 1 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 96 1 193 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3768 : Basin 634879 6561 := by
  have cell0 := extend 193 2 290 3 2 (by decide) (by decide) (by decide +kernel) block_3756
  have cell1 := extend 290 3 7831 81 10 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 7831 81 737255449308997 7625597484987 64 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 737255449308997 7625597484987 12485529917 129140163 48 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 12485529917 129140163 211445 2187 31 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 211445 2187 1903517 19683 16 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1903517 19683 1387692565 14348907 29 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1387692565 14348907 1011628404173 10460353203 51 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1011628404173 10460353203 23501 243 45 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 23501 243 70535 729 10 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 70535 729 1012186606637 10460353203 35 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1012186606637 10460353203 634879 6561 34 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3780 : Basin 4198217567 43046721 := by
  have cell0 := extend 634879 6561 154276621 1594323 45 (by decide) (by decide) (by decide +kernel) block_3768
  have cell1 := extend 154276621 1594323 17142757 177147 21 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 17142757 177147 154293005 1594323 24 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 154293005 1594323 871 9 23 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 871 9 23521 243 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 23521 243 2617 27 8 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2617 27 97 1 5 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 97 1 195 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 195 2 2633 27 8 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2633 27 3060291153287 31381059609 54 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3060291153287 31381059609 155484685 1594323 62 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 155484685 1594323 4198217567 43046721 26 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3792 : Basin 2669 27 := by
  have cell0 := extend 4198217567 43046721 37785006679 387420489 32 (by decide) (by decide) (by decide +kernel) block_3780
  have cell1 := extend 37785006679 387420489 1919741 19683 39 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1919741 19683 71111 729 16 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 71111 729 640127 6561 13 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 640127 6561 7903 81 21 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 7903 81 293 3 8 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 293 3 98 1 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 98 1 197 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 197 2 296 3 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 296 3 2665 27 7 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2665 27 889 9 5 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 889 9 2669 27 7 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3804 : Basin 476537795 4782969 := by
  have cell0 := extend 2669 27 99 1 5 (by decide) (by decide) (by decide +kernel) block_3792
  have cell1 := extend 99 1 199 2 1 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 199 2 2689 27 5 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2689 27 72611 729 13 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 72611 729 158802241 1594323 27 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 158802241 1594323 115767751193 1162261467 89 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 115767751193 1162261467 347320030795 3486784401 37 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 347320030795 3486784401 403684300088367940393 4052555153018976267 81 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 403684300088367940393 4052555153018976267 20510063897680259 205891132094649 89 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 20510063897680259 205891132094649 553789317423411409 5559060566555523 53 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 553789317423411409 5559060566555523 4288315867 43046721 59 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 4288315867 43046721 476537795 4782969 35 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3816 : Basin 203 2 := by
  have cell0 := extend 476537795 4782969 217897 2187 26 (by decide) (by decide) (by decide +kernel) block_3804
  have cell1 := extend 217897 2187 17651321 177147 24 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 17651321 177147 653819 6561 29 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 653819 6561 158896193 1594323 27 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 158896193 1594323 1961713 19683 26 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1961713 19683 299 3 26 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 299 3 100 1 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 100 1 201 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 201 2 302 3 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 302 3 907 9 5 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 907 9 101 1 4 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 101 1 203 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3828 : Basin 2777 27 := by
  have cell0 := extend 203 2 5993719 59049 16 (by decide) (by decide) (by decide +kernel) block_3816
  have cell1 := extend 5993719 59049 2741 27 18 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2741 27 24677 243 13 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 24677 243 8231 81 8 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 8231 81 222317 2187 13 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 222317 2187 305 3 32 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 305 3 102 1 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 102 1 205 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 205 2 308 3 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 308 3 925 9 4 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 925 9 8327 81 7 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 8327 81 2777 27 8 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3840 : Basin 500639783 4782969 := by
  have cell0 := extend 2777 27 74983 729 37 (by decide) (by decide) (by decide +kernel) block_3828
  have cell1 := extend 74983 729 8335 81 15 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 8335 81 25021 243 8 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 25021 243 103 1 10 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 103 1 207 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 207 2 311 3 4 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 311 3 104 1 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 104 1 209 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 209 2 314 3 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 314 3 6180599 59049 27 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 6180599 59049 166877197 1594323 29 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 166877197 1594323 500639783 4782969 29 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3852 : Basin 54780706795494245461733469503 523347633027360537213511521 := by
  have cell0 := extend 500639783 4782969 1501935733 14348907 78 (by decide) (by decide) (by decide +kernel) block_3840
  have cell1 := extend 1501935733 14348907 3284734070663 31381059609 86 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3284734070663 31381059609 2394574828500847 22876792454961 62 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2394574828500847 22876792454961 13517454365 129140163 54 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 13517454365 129140163 4505839967 43046721 43 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4505839967 43046721 1094919963949 10460353203 62 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1094919963949 10460353203 9854288064149 94143178827 62 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 9854288064149 94143178827 121658006789 1162261467 62 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 121658006789 1162261467 309238436283925982717069 2954312706550833698643 126 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 309238436283925982717069 2954312706550833698643 75144945781601536834482647 717897987691852588770249 115 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 75144945781601536834482647 717897987691852588770249 2028914716694862211942334893 19383245667680019896796723 143 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2028914716694862211942334893 19383245667680019896796723 54780706795494245461733469503 523347633027360537213511521 105 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3864 : Basin 105 1 := by
  have cell0 := extend 54780706795494245461733469503 523347633027360537213511521 493026512275175660984248063799 4710128697246244834921603689 124 (by decide) (by decide) (by decide +kernel) block_3852
  have cell1 := extend 493026512275175660984248063799 4710128697246244834921603689 29112724342770206125475771852062031 278128389443693511257285776231761 173 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 29112724342770206125475771852062031 278128389443693511257285776231761 927716461773282554998183 8862938119652501095929 135 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 927716461773282554998183 8862938119652501095929 266066484472247 2541865828329 102 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 266066484472247 2541865828329 13517585437 129140163 86 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 13517585437 129140163 18542821 177147 43 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 18542821 177147 8479 81 27 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 8479 81 228965 2187 18 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 228965 2187 687407 6561 13 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 687407 6561 943 9 18 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 943 9 2833 27 5 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2833 27 105 1 7 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3876 : Basin 18712069 177147 := by
  have cell0 := extend 105 1 211 2 1 (by decide) (by decide) (by decide +kernel) block_3864
  have cell1 := extend 211 2 2849 27 5 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2849 27 8551 81 8 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 8551 81 25661 243 8 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 25661 243 89475493196701 847288609443 45 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 89475493196701 847288609443 103995866547336256237135 984770902183611232881 89 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 103995866547336256237135 984770902183611232881 5283736227984171173 50031545098999707 97 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 5283736227984171173 50031545098999707 230965 2187 61 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 230965 2187 76999 729 24 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 76999 729 2079005 19683 29 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2079005 19683 40922664119 387420489 32 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 40922664119 387420489 18712069 177147 35 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3888 : Basin 2881 27 := by
  have cell0 := extend 18712069 177147 505234055 4782969 26 (by decide) (by decide) (by decide +kernel) block_3876
  have cell1 := extend 505234055 4782969 1515767701 14348907 37 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1515767701 14348907 231029 2187 26 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 231029 2187 56149135 531441 24 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 56149135 531441 122799796645 1162261467 59 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 122799796645 1162261467 693215 6561 45 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 693215 6561 505363207 4782969 24 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 505363207 4782969 317 3 27 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 317 3 106 1 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 106 1 213 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 213 2 320 3 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 320 3 2881 27 5 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3900 : Basin 25949 243 := by
  have cell0 := extend 2881 27 18903161 177147 32 (by decide) (by decide) (by decide +kernel) block_3888
  have cell1 := extend 18903161 177147 77795 729 24 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 77795 729 2101105 19683 15 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2101105 19683 18911993 177147 20 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 18911993 177147 233513 2187 20 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 233513 2187 961 9 16 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 961 9 1532191861 14348907 24 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1532191861 14348907 6305527 59049 26 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 6305527 59049 1780867965133934359 16677181699666569 64 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1780867965133934359 16677181699666569 197875195691884063 1853020188851841 54 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 197875195691884063 1853020188851841 1780885557319978775 16677181699666569 124 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1780885557319978775 16677181699666569 25949 243 89 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3912 : Basin 16028847566815025455 150094635296999121 := by
  have cell0 := extend 25949 243 700639 6561 23 (by decide) (by decide) (by decide +kernel) block_3900
  have cell1 := extend 700639 6561 18917381 177147 21 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 18917381 177147 56753167 531441 21 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 56753167 531441 814347262877765 7625597484987 73 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 814347262877765 7625597484987 124119460901 1162261467 80 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 124119460901 1162261467 510780551 4782969 99 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 510780551 4782969 30161087227679 282429536481 59 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 30161087227679 282429536481 271449919266839 2541865828329 86 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 271449919266839 2541865828329 10053701334965 94143178827 78 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 10053701334965 94143178827 7329148390629997 68630377364883 105 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 7329148390629997 68630377364883 11685029863563769837271 109418989131512359209 100 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 11685029863563769837271 109418989131512359209 16028847566815025455 150094635296999121 181 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3924 : Basin 118534996655259713705908891604652178213582299053620819078751781461991766453 1109965455105380918774102347355089932559419301169168921445553215905244747 := by
  have cell0 := extend 16028847566815025455 150094635296999121 689989329299459061178277359 6461081889226673298932241 115 (by decide) (by decide) (by decide +kernel) block_3912
  have cell1 := extend 689989329299459061178277359 6461081889226673298932241 18629711895120619917937453109 174449211009120179071170507 115 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 18629711895120619917937453109 174449211009120179071170507 2069967988474837935838255565 19383245667680019896796723 208 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2069967988474837935838255565 19383245667680019896796723 29701778159665428237470959535968943 278128389443693511257285776231761 218 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 29701778159665428237470959535968943 278128389443693511257285776231761 917878635906853462369250131743022298241218704261719615780340511527 8595044557171427132038716315969726107279416250769088168531684569 306 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 917878635906853462369250131743022298241218704261719615780340511527 8595044557171427132038716315969726107279416250769088168531684569 24782723169486575979510619445919960399540055324250048365191377413405 232066203043628532565045340531182604896544238770765380550355483363 305 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 24782723169486575979510619445919960399540055324250048365191377413405 232066203043628532565045340531182604896544238770765380550355483363 18066605190555922308456799336960387866460392773427257406745131104268181 169176262018805200239918053247232118969580750063887962421209147371627 351 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 18066605190555922308456799336960387866460392773427257406745131104268181 169176262018805200239918053247232118969580750063887962421209147371627 40122698044930351393724596076397944549701584512954839 375710212613636260325580163599137907799836383538729 427 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 40122698044930351393724596076397944549701584512954839 375710212613636260325580163599137907799836383538729 1727150588507375734811686518613073366462512625359045977782423 16173092699229880893718618465586445357583280647840659957609 311 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1727150588507375734811686518613073366462512625359045977782423 16173092699229880893718618465586445357583280647840659957609 101986515100783829929115086947744945767584259283927007941426283951 955004950796825236893190701774414011919935138974343129836853841 332 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 101986515100783829929115086947744945767584259283927007941426283951 955004950796825236893190701774414011919935138974343129836853841 1083312847213293712202427614556037750640947847174046125 10144175740568179028790664417176723510595582355545683 310 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1083312847213293712202427614556037750640947847174046125 10144175740568179028790664417176723510595582355545683 118534996655259713705908891604652178213582299053620819078751781461991766453 1109965455105380918774102347355089932559419301169168921445553215905244747 322 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3936 : Basin 101986515100879809661567166759941808492279165865552459500751553967 955004950796825236893190701774414011919935138974343129836853841 := by
  have cell0 := extend 118534996655259713705908891604652178213582299053620819078751781461991766453 1109965455105380918774102347355089932559419301169168921445553215905244747 5181451765523090415434081340697621417439205320026259051227589 48519278097689642681155855396759336072749841943521979872827 376 (by decide) (by decide) (by decide +kernel) block_3924
  have cell1 := extend 5181451765523090415434081340697621417439205320026259051227589 48519278097689642681155855396759336072749841943521979872827 191905620945303028121719056375185523990416669915369909148575 1797010299914431210413179829509605039731475627537851106401 332 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 191905620945303028121719056375185523990416669915369909148575 1797010299914431210413179829509605039731475627537851106401 1259092779022203228241338279036233612042792108131996730190079487 11790184577738583171520872861412518665678211592275841109096961 297 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1259092779022203228241338279036233612042792108131996730190079487 11790184577738583171520872861412518665678211592275841109096961 5181451765523638478548080429291947799251473926158630025931205 48519278097689642681155855396759336072749841943521979872827 297 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 5181451765523638478548080429291947799251473926158630025931205 48519278097689642681155855396759336072749841943521979872827 575716862836000428217490350557944302273294777434838223229661 5391030899743293631239539488528815119194426882613553319203 292 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 575716862836000428217490350557944302273294777434838223229661 5391030899743293631239539488528815119194426882613553319203 2753635907721932208150644401391886490105250834645939685985003411829 25785133671514281396116148947909178321838248752307264505595053707 446 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2753635907721932208150644401391886490105250834645939685985003411829 25785133671514281396116148947909178321838248752307264505595053707 9749815624922431002971664858897031720552611669754662677 91297581665113611259115979754590511595360241199911147 322 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 9749815624922431002971664858897031720552611669754662677 91297581665113611259115979754590511595360241199911147 33995505033619984868335956651428715841464044490036606465027736037 318334983598941745631063567258138003973311712991447709945617947 276 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 33995505033619984868335956651428715841464044490036606465027736037 318334983598941745631063567258138003973311712991447709945617947 3249938541642668729757099171560805216706924586710385927 30432527221704537086371993251530170531786747066637049 395 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3249938541642668729757099171560805216706924586710385927 30432527221704537086371993251530170531786747066637049 789735065619196377262473261968202587307623485022506255781 7395104114874202511988394360121831439224179537192802907 243 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 789735065619196377262473261968202587307623485022506255781 7395104114874202511988394360121831439224179537192802907 15544355296582692247326505923915968565984883788027764028669263 145557834293068928043467566190278008218249525830565939618481 471 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 15544355296582692247326505923915968565984883788027764028669263 145557834293068928043467566190278008218249525830565939618481 101986515100879809661567166759941808492279165865552459500751553967 955004950796825236893190701774414011919935138974343129836853841 298 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3948 : Basin 8260907723172233859241828186356056680877778870306083151958972812383 77355401014542844188348446843727534965514746256921793516785161121 := by
  have cell0 := extend 101986515100879809661567166759941808492279165865552459500751553967 955004950796825236893190701774414011919935138974343129836853841 419697593007738536684364983557403966020922727408828252504242005 3930061525912861057173624287137506221892737197425280369698987 303 (by decide) (by decide) (by decide +kernel) block_3936
  have cell1 := extend 419697593007738536684364983557403966020922727408828252504242005 3930061525912861057173624287137506221892737197425280369698987 11331835011209127562687432911623437154223501324264878776980035063 106111661199647248543687855752712667991103904330482569981872649 297 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 11331835011209127562687432911623437154223501324264878776980035063 106111661199647248543687855752712667991103904330482569981872649 566949214417738326292865306029453959027800208195238137555802626683622156893273485 5308930362839928667688049530226627139643793175493798707037516219525092562313843 471 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 566949214417738326292865306029453959027800208195238137555802626683622156893273485 5308930362839928667688049530226627139643793175493798707037516219525092562313843 33995505033628879265738925579458552035939205446606764005864112613 318334983598941745631063567258138003973311712991447709945617947 422 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 33995505033628879265738925579458552035939205446606764005864112613 318334983598941745631063567258138003973311712991447709945617947 2753635907723978131544445269895436969816061879494263204023017314677 25785133671514281396116148947909178321838248752307264505595053707 298 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2753635907723978131544445269895436969816061879494263204023017314677 25785133671514281396116148947909178321838248752307264505595053707 5181451765528051249654612275611390750272533357015806653737413 48519278097689642681155855396759336072749841943521979872827 371 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5181451765528051249654612275611390750272533357015806653737413 48519278097689642681155855396759336072749841943521979872827 139899197669258845242311862344425753942191116922446435583453127 1310020508637620352391208095712502073964245732475093456566329 297 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 139899197669258845242311862344425753942191116922446435583453127 1310020508637620352391208095712502073964245732475093456566329 305959545302669667453577876661203059716026397492334059746568835341 2865014852390475710679572105323242035759805416923029389510561523 310 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 305959545302669667453577876661203059716026397492334059746568835341 2865014852390475710679572105323242035759805416923029389510561523 3777278337070000513555518930522840985917821887170211008213578237 35370553733215749514562618584237555997034634776827523327290883 298 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3777278337070000513555518930522840985917821887170211008213578237 35370553733215749514562618584237555997034634776827523327290883 11331835011210188612876135147142053029412053345737148984006235639 106111661199647248543687855752712667991103904330482569981872649 306 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 11331835011210188612876135147142053029412053345737148984006235639 106111661199647248543687855752712667991103904330482569981872649 162599446715198980013932575733978792241540691915503643318992690750843965 1522586358169246802159262479225089070726226750574991661790882326344643 306 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 162599446715198980013932575733978792241540691915503643318992690750843965 1522586358169246802159262479225089070726226750574991661790882326344643 8260907723172233859241828186356056680877778870306083151958972812383 77355401014542844188348446843727534965514746256921793516785161121 306 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3960 : Basin 259236037685317313872114043087563242223858049615868169438439338194432423820615 2427494450315468069358961833665581682507450011656972431201424883184770261689 := by
  have cell0 := extend 8260907723172233859241828186356056680877778870306083151958972812383 77355401014542844188348446843727534965514746256921793516785161121 101986515100892071660304373035425537408025655480087372774787122607 955004950796825236893190701774414011919935138974343129836853841 306 (by decide) (by decide) (by decide +kernel) block_3948
  have cell1 := extend 101986515100892071660304373035425537408025655480087372774787122607 955004950796825236893190701774414011919935138974343129836853841 54199815571733212973721910098202241482725714241862583881065844347817663 507528786056415600719754159741696356908742250191663887263627442114881 311 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 54199815571733212973721910098202241482725714241862583881065844347817663 507528786056415600719754159741696356908742250191663887263627442114881 39511665551793513925198420923676511934788611221854215426485165465318243815 369988485035126972924700782451696644186473100389722973815184405301748249 306 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 39511665551793513925198420923676511934788611221854215426485165465318243815 369988485035126972924700782451696644186473100389722973815184405301748249 301300057459404107389759167693200900108919735763981304711321299819917187935524394193085 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 460 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 301300057459404107389759167693200900108919735763981304711321299819917187935524394193085 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 38909938532216812455750736976532101390121373228921129048259762538477753771215494561449051205879 364353894205589532700660249706144892769867561938812751679801044909591894240469386823572975369 505 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 38909938532216812455750736976532101390121373228921129048259762538477753771215494561449051205879 364353894205589532700660249706144892769867561938812751679801044909591894240469386823572975369 1239917931931704163388274215791371470187827776490214866227425544964645205399596848015 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 473 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1239917931931704163388274215791371470187827776490214866227425544964645205399596848015 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 2711700517134637026898113043656241241034391416799804451349095204870137049091806505981605 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 533 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2711700517134637026898113043656241241034391416799804451349095204870137049091806505981605 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 6999373017503565840094928722740263539998851009190834234254218846509860863129213 65542350158517637872691969508970705427701150314738255642438471845988797065603 433 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 6999373017503565840094928722740263539998851009190834234254218846509860863129213 65542350158517637872691969508970705427701150314738255642438471845988797065603 487798340145599014843211806300707108278741165796551006528896418880898231 4567759074507740406477787437675267212178680251724974985372646979033929 473 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 487798340145599014843211806300707108278741165796551006528896418880898231 4567759074507740406477787437675267212178680251724974985372646979033929 20998119052510701774438267609460551301179816713055630305543576905500720867713911 196627050475552913618075908526912116283103450944214766927315415537966391196809 471 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 20998119052510701774438267609460551301179816713055630305543576905500720867713911 196627050475552913618075908526912116283103450944214766927315415537966391196809 9601334729085826201643032075985264446518877046341398494430643076417077133893 89907201863535854420702290135762284537312963394702682637089810488324824507 471 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 9601334729085826201643032075985264446518877046341398494430643076417077133893 89907201863535854420702290135762284537312963394702682637089810488324824507 259236037685317313872114043087563242223858049615868169438439338194432423820615 2427494450315468069358961833665581682507450011656972431201424883184770261689 351 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3972 : Basin 137768659103528370543614956136783350251076110802771077054809868915180909873912802519 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 := by
  have cell0 := extend 259236037685317313872114043087563242223858049615868169438439338194432423820615 2427494450315468069358961833665581682507450011656972431201424883184770261689 188983071472596322686945433487724313476019896403560351292700706161580539369176879 1769643454279976222562683176742209046547931058497932902345838739841697520771281 471 (by decide) (by decide) (by decide +kernel) block_3960
  have cell1 := extend 188983071472596322686945433487724313476019896403560351292700706161580539369176879 1769643454279976222562683176742209046547931058497932902345838739841697520771281 13170555183931174970042152616789282882473367278423481201869064425792880461 123329495011708990974900260817232214728824366796574324605061468433916083 422 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13170555183931174970042152616789282882473367278423481201869064425792880461 123329495011708990974900260817232214728824366796574324605061468433916083 6022201730192581943738951550269330579586460960756613531210199920605831 56392087339601733413306017749077372989860250021295987473736382457209 471 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 6022201730192581943738951550269330579586460960756613531210199920605831 56392087339601733413306017749077372989860250021295987473736382457209 86412012561772473218884093206366903294653589347139727497730589429053287715949 809164816771822689786320611221860560835816670552324143733808294394923420563 427 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 86412012561772473218884093206366903294653589347139727497730589429053287715949 809164816771822689786320611221860560835816670552324143733808294394923420563 1463395020436798049846710226925212407911873307992477473479553409085722149 13703277223523221219433362313025801636536040755174924956117940937101787 386 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1463395020436798049846710226925212407911873307992477473479553409085722149 13703277223523221219433362313025801636536040755174924956117940937101787 2753635907724091921138924579334842472309767503857607575618948340085 25785133671514281396116148947909178321838248752307264505595053707 311 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2753635907724091921138924579334842472309767503857607575618948340085 25785133671514281396116148947909178321838248752307264505595053707 419697593007788227740034234256622891305235081031496554210703189 3930061525912861057173624287137506221892737197425280369698987 298 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 419697593007788227740034234256622891305235081031496554210703189 3930061525912861057173624287137506221892737197425280369698987 4390185061310419989877802086813234859883273581411777995519494279450946159 41109831670569663658300086939077404909608122265524774868353822811305361 371 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4390185061310419989877802086813234859883273581411777995519494279450946159 41109831670569663658300086939077404909608122265524774868353822811305361 3777278337070140817712702697202988539661762650340097977737703933 35370553733215749514562618584237555997034634776827523327290883 306 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3777278337070140817712702697202988539661762650340097977737703933 35370553733215749514562618584237555997034634776827523327290883 1259092779023411451272497291663251191830352164151118652473484799 11790184577738583171520872861412518665678211592275841109096961 297 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1259092779023411451272497291663251191830352164151118652473484799 11790184577738583171520872861412518665678211592275841109096961 777708113055983777959689332168086645302179241175645785833894536889788511614933 7282483350946404208076885500996745047522350034970917293604274649554310785067 387 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 777708113055983777959689332168086645302179241175645785833894536889788511614933 7282483350946404208076885500996745047522350034970917293604274649554310785067 137768659103528370543614956136783350251076110802771077054809868915180909873912802519 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 433 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3984 : Basin 480369611508869527237403472854684406046927850247812449606983925691591501529293266208365662919 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 := by
  have cell0 := extend 137768659103528370543614956136783350251076110802771077054809868915180909873912802519 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 15307628789280931558176476634678138620509294923620712652598008909496350047301991903 143341119796678074027577337316118932770382415738332565090012937927177499182473761 371 (by decide) (by decide) (by decide +kernel) block_3972
  have cell1 := extend 15307628789280931558176476634678138620509294923620712652598008909496350047301991903 143341119796678074027577337316118932770382415738332565090012937927177499182473761 2711700517134749446215847084466530935488098513277488957725591925779564779654988925228709 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 471 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2711700517134749446215847084466530935488098513277488957725591925779564779654988925228709 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 301300057459416617404865403679505726049354701078877355215926164500638851361708500668605 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 471 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 301300057459416617404865403679505726049354701078877355215926164500638851361708500668605 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 2711700517134749667071730181764572133400286106142303436161079035231934544855764086806181 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 376 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2711700517134749667071730181764572133400286106142303436161079035231934544855764086806181 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 160123203836289833214597890037503122975984319333601171709799428732703830007700447652301566189 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 422 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 160123203836289833214597890037503122975984319333601171709799428732703830007700447652301566189 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 53374401278763278944366892901211409987525866951699430708162149844657152080249982633195622479 499799580528929400138079903574958700644537122001114885706174272852663778107639762446602161 403 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 53374401278763278944366892901211409987525866951699430708162149844657152080249982633195622479 499799580528929400138079903574958700644537122001114885706174272852663778107639762446602161 1441108834526608535116408896998839176649791689217381749535065066607010732399799031343567108181 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 484 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1441108834526608535116408896998839176649791689217381749535065066607010732399799031343567108181 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 350189446789965877043881682140939000938744990705709369322040412492158272999048348822228177926319 3279185047850305794305942247355304034928808057449314765118209404186327048164224481412156778321 479 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 350189446789965877043881682140939000938744990705709369322040412492158272999048348822228177926319 3279185047850305794305942247355304034928808057449314765118209404186327048164224481412156778321 160123203836289840451603467369765336949170882376595412539173470335239082473799448146872168685 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 484 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 160123203836289840451603467369765336949170882376595412539173470335239082473799448146872168685 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 73215913962638244544630844464412106768402726351679224431316927702500148954318032929006439 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 403 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 73215913962638244544630844464412106768402726351679224431316927702500148954318032929006439 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 11159261387385801667105584845991143547717709266184413519272668636377224889326125772807 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 416 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 11159261387385801667105584845991143547717709266184413519272668636377224889326125772807 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 480369611508869527237403472854684406046927850247812449606983925691591501529293266208365662919 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 371 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_3996 : Basin 28804004187258769976354973093180111516264455130161589349714995771983772829391 269721605590607563262106870407286853611938890184108047911269431464974473521 := by
  have cell0 := extend 480369611508869527237403472854684406046927850247812449606983925691591501529293266208365662919 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 658943225663744250580447804378187102870997233835142226624934731004943764648711659268390559 6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681 371 (by decide) (by decide) (by decide +kernel) block_3984
  have cell1 := extend 658943225663744250580447804378187102870997233835142226624934731004943764648711659268390559 6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681 17791467092921095896454212176377022710827325789016690248462931737529614843343183627523201733 166599860176309800046026634524986233548179040667038295235391424284221259369213254148867387 371 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 17791467092921095896454212176377022710827325789016690248462931737529614843343183627523201733 166599860176309800046026634524986233548179040667038295235391424284221259369213254148867387 100433352486472228807442957195047866798971107949710626575671962068168134328983579553855 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 422 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 100433352486472228807442957195047866798971107949710626575671962068168134328983579553855 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 118534996655385494514445933385818331442390975315094817035960339865047284149 1109965455105380918774102347355089932559419301169168921445553215905244747 425 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 118534996655385494514445933385818331442390975315094817035960339865047284149 1109965455105380918774102347355089932559419301169168921445553215905244747 20998119052511576849805264833090504879804648559402558317626409061464502327714679 196627050475552913618075908526912116283103450944214766927315415537966391196809 425 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 20998119052511576849805264833090504879804648559402558317626409061464502327714679 196627050475552913618075908526912116283103450944214766927315415537966391196809 777708113055984449659791832426021821842333839781613640114745938097193667590101 7282483350946404208076885500996745047522350034970917293604274649554310785067 392 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 777708113055984449659791832426021821842333839781613640114745938097193667590101 7282483350946404208076885500996745047522350034970917293604274649554310785067 15307628789280947635845505656868765881375658807542454578437469779356348505546489311 143341119796678074027577337316118932770382415738332565090012937927177499182473761 371 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 15307628789280947635845505656868765881375658807542454578437469779356348505546489311 143341119796678074027577337316118932770382415738332565090012937927177499182473761 1066814969898471057568057659462640524943611118998455875526636841578260858717 9989689095948428268966921126195809393034773710522520293009978943147202723 471 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1066814969898471057568057659462640524943611118998455875526636841578260858717 9989689095948428268966921126195809393034773710522520293009978943147202723 1239917931931757899802435563401092134332292488026923628410913508707887854142968976271 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 539 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1239917931931757899802435563401092134332292488026923628410913508707887854142968976271 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 33477784162157470196412107002393275061727759453752390418203636905499527224384386158613 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 473 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 33477784162157470196412107002393275061727759453752390418203636905499527224384386158613 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 188983071472604556153217838853096725652587166965218480174987167291644938031152943 1769643454279976222562683176742209046547931058497932902345838739841697520771281 392 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 188983071472604556153217838853096725652587166965218480174987167291644938031152943 1769643454279976222562683176742209046547931058497932902345838739841697520771281 28804004187258769976354973093180111516264455130161589349714995771983772829391 269721605590607563262106870407286853611938890184108047911269431464974473521 425 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4008 : Basin 7107615590574194643054965317594881571738060860338939048653 66555937033867822607895549241096482953017615834735226163 := by
  have cell0 := extend 28804004187258769976354973093180111516264455130161589349714995771983772829391 269721605590607563262106870407286853611938890184108047911269431464974473521 13170555183931766249884110903709690770323784511749494176300976173695123277 123329495011708990974900260817232214728824366796574324605061468433916083 387 (by decide) (by decide) (by decide +kernel) block_3996
  have cell1 := extend 13170555183931766249884110903709690770323784511749494176300976173695123277 123329495011708990974900260817232214728824366796574324605061468433916083 160123203836290451283422323138329157659483458433369397625966482064803945181496577770522472685 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 425 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 160123203836290451283422323138329157659483458433369397625966482064803945181496577770522472685 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 9601334729086263220448671755270328968433362103134490082233889870398668423749 89907201863535854420702290135762284537312963394702682637089810488324824507 382 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 9601334729086263220448671755270328968433362103134490082233889870398668423749 89907201863535854420702290135762284537312963394702682637089810488324824507 259236037685329518328253467693809420889996416122257477904281434895729884593479 2427494450315468069358961833665581682507450011656972431201424883184770261689 387 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 259236037685329518328253467693809420889996416122257477904281434895729884593479 2427494450315468069358961833665581682507450011656972431201424883184770261689 11159261387385865799684738608007740309731768489645744976434174678985111838036798533639 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 425 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 11159261387385865799684738608007740309731768489645744976434174678985111838036798533639 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 2262602692452969910485100919512701012622357379814528710075127818006634598093556134383204883895492732479000146317901439391 21187083124088512843307390152364167522362269594349815270782628323431805003774795906264558627360098997380226419836747361 484 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2262602692452969910485100919512701012622357379814528710075127818006634598093556134383204883895492732479000146317901439391 21187083124088512843307390152364167522362269594349815270782628323431805003774795906264558627360098997380226419836747361 51761092203282549053149148792042054311204716928314505513681095506890286397334276454093686825256921487177378589838643334169483549102191 484692503355779623124105648282456899771991010299325636103104170778993493912772657112450724999952351524853984666615135529492328107921 560 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 51761092203282549053149148792042054311204716928314505513681095506890286397334276454093686825256921487177378589838643334169483549102191 484692503355779623124105648282456899771991010299325636103104170778993493912772657112450724999952351524853984666615135529492328107921 24782723169517969693466163836912237015888987875368744515425807852829 232066203043628532565045340531182604896544238770765380550355483363 666 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 24782723169517969693466163836912237015888987875368744515425807852829 232066203043628532565045340531182604896544238770765380550355483363 305959545302693940072770668296868586513728149520724505474242580749 2865014852390475710679572105323242035759805416923029389510561523 306 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 305959545302693940072770668296868586513728149520724505474242580749 2865014852390475710679572105323242035759805416923029389510561523 15544355296585615250601167729752375935650316354067075893755215 145557834293068928043467566190278008218249525830565939618481 306 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 15544355296585615250601167729752375935650316354067075893755215 145557834293068928043467566190278008218249525830565939618481 101986515100898987486052222868034477244654068931336384647580485039 955004950796825236893190701774414011919935138974343129836853841 298 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 101986515100898987486052222868034477244654068931336384647580485039 955004950796825236893190701774414011919935138974343129836853841 7107615590574194643054965317594881571738060860338939048653 66555937033867822607895549241096482953017615834735226163 303 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4020 : Basin 105165268957891393629583 984770902183611232881 := by
  have cell0 := extend 7107615590574194643054965317594881571738060860338939048653 66555937033867822607895549241096482953017615834735226163 118534996655390441329178314103055901854935892959961367575636354217327081909 1109965455105380918774102347355089932559419301169168921445553215905244747 322 (by decide) (by decide) (by decide +kernel) block_4008
  have cell1 := extend 118534996655390441329178314103055901854935892959961367575636354217327081909 1109965455105380918774102347355089932559419301169168921445553215905244747 5181451765528804836436361022428589525264402690447816743954885 48519278097689642681155855396759336072749841943521979872827 376 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 5181451765528804836436361022428589525264402690447816743954885 48519278097689642681155855396759336072749841943521979872827 191905620945514673344025711254110268724683239190242416286623 1797010299914431210413179829509605039731475627537851106401 332 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 191905620945514673344025711254110268724683239190242416286623 1797010299914431210413179829509605039731475627537851106401 1259092779023591832544892241696858862244315069144435249522812415 11790184577738583171520872861412518665678211592275841109096961 297 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1259092779023591832544892241696858862244315069144435249522812415 11790184577738583171520872861412518665678211592275841109096961 5181451765529352899550360111022915907076671296580187718658501 48519278097689642681155855396759336072749841943521979872827 297 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5181451765529352899550360111022915907076671296580187718658501 48519278097689642681155855396759336072749841943521979872827 801948010312175488231330536645867637 7509466514979724803946715958257547 292 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 801948010312175488231330536645867637 7509466514979724803946715958257547 89105334480205210532027507782613005 834385168331080533771857328695283 265 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 89105334480205210532027507782613005 834385168331080533771857328695283 4527019990871716306486923668047 42391158275216203514294433201 214 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4527019990871716306486923668047 42391158275216203514294433201 267316003443104318732554826375456807 2503155504993241601315571986085849 180 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 267316003443104318732554826375456807 2503155504993241601315571986085849 18629711897426462927151147061 174449211009120179071170507 192 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 18629711897426462927151147061 174449211009120179071170507 6209903966577435312121613671 58149737003040059690390169 126 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 6209903966577435312121613671 58149737003040059690390169 105165268957891393629583 984770902183611232881 221 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4032 : Basin 21987447319373639 205891132094649 := by
  have cell0 := extend 105165268957891393629583 984770902183611232881 25555160371404307440942781 239299329230617529590083 208 (by decide) (by decide) (by decide +kernel) block_4020
  have cell1 := extend 25555160371404307440942781 239299329230617529590083 432778884853761501173 4052555153018976267 126 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 432778884853761501173 4052555153018976267 11685029908643746576087 109418989131512359209 99 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 11685029908643746576087 109418989131512359209 35055089866668728083589 328256967394537077627 110 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 35055089866668728083589 328256967394537077627 315495809081493529462957 2954312706550833698643 162 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 315495809081493529462957 2954312706550833698643 9900592795339695253095808007860453 92709463147897837085761925410587 216 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 9900592795339695253095808007860453 92709463147897837085761925410587 1509006675333793572178433685701 14130386091738734504764811067 162 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1509006675333793572178433685701 14130386091738734504764811067 197887008694493567 1853020188851841 126 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 197887008694493567 1853020188851841 5342949269111064677 50031545098999707 108 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 5342949269111064677 50031545098999707 76665483054740959824952375 717897987691852588770249 100 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 76665483054740959824952375 717897987691852588770249 593661060443219069 5559060566555523 91 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 593661060443219069 5559060566555523 21987447319373639 205891132094649 78 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4044 : Basin 689989511573169102071635439 6461081889226673298932241 := by
  have cell0 := extend 21987447319373639 205891132094649 197887034464297343 1853020188851841 96 (by decide) (by decide) (by decide +kernel) block_4032
  have cell1 := extend 197887034464297343 1853020188851841 65962350548055509 617673396283947 105 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 65962350548055509 617673396283947 1780983481977367927 16677181699666569 78 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1780983481977367927 16677181699666569 144259663826873197223 1350851717672992089 108 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 144259663826873197223 1350851717672992089 5342950583371057253 50031545098999707 130 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5342950583371057253 50031545098999707 1298336993683312261087 12157665459056928801 214 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1298336993683312261087 12157665459056928801 9900595313871983866776942134882533 92709463147897837085761925410587 157 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 9900595313871983866776942134882533 92709463147897837085761925410587 55889150332654955536655251615 523347633027360537213511521 202 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 55889150332654955536655251615 523347633027360537213511521 76665501173818087282293815 717897987691852588770249 173 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 76665501173818087282293815 717897987691852588770249 1100066147386953066985126432450813 10301051460877537453973547267843 203 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1100066147386953066985126432450813 10301051460877537453973547267843 25555167081958560440073917 239299329230617529590083 162 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 25555167081958560440073917 239299329230617529590083 689989511573169102071635439 6461081889226673298932241 162 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4056 : Basin 1100066148355067163126206948288765 10301051460877537453973547267843 := by
  have cell0 := extend 689989511573169102071635439 6461081889226673298932241 142062721673780897109788968492978639808951 1330279464729113309844748891857449678409 240 (by decide) (by decide) (by decide +kernel) block_4044
  have cell1 := extend 142062721673780897109788968492978639808951 1330279464729113309844748891857449678409 13581063557451067705196667862765 127173474825648610542883299603 170 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13581063557451067705196667862765 127173474825648610542883299603 21652601994478726529131166583828509783 202755595904452569706561330872953769 184 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 21652601994478726529131166583828509783 202755595904452569706561330872953769 1100066148184231866259582790772989 10301051460877537453973547267843 219 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1100066148184231866259582790772989 10301051460877537453973547267843 40743190674714386357024826195143 381520424476945831628649898809 272 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 40743190674714386357024826195143 381520424476945831628649898809 9900595333988652450137120281915621 92709463147897837085761925410587 260 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 9900595333988652450137120281915621 92709463147897837085761925410587 267316074018298079063509562199074855 2503155504993241601315571986085849 214 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 267316074018298079063509562199074855 2503155504993241601315571986085849 3835693485734773071098282815657078384191053 35917545547686059365808220080151141317043 257 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3835693485734773071098282815657078384191053 35917545547686059365808220080151141317043 29701786002570420260218675433099951 278128389443693511257285776231761 208 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 29701786002570420260218675433099951 278128389443693511257285776231761 122229572028865525553944123799125 1144561273430837494885949696427 260 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 122229572028865525553944123799125 1144561273430837494885949696427 6209905605311443423251565927 58149737003040059690390169 181 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 6209905605311443423251565927 58149737003040059690390169 1100066148355067163126206948288765 10301051460877537453973547267843 157 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4068 : Basin 3895011016234308872093 36472996377170786403 := by
  have cell0 := extend 1100066148355067163126206948288765 10301051460877537453973547267843 267316074054210329553415833251964967 2503155504993241601315571986085849 214 (by decide) (by decide) (by decide +kernel) block_4056
  have cell1 := extend 267316074054210329553415833251964967 2503155504993241601315571986085849 29701786007097970678925874072179375 278128389443693511257285776231761 202 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 29701786007097970678925874072179375 278128389443693511257285776231761 122229572047847225205791252411989 1144561273430837494885949696427 292 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 122229572047847225205791252411989 1144561273430837494885949696427 64957805998696146593428254638291541253 608266787713357709119683992618861307 200 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 64957805998696146593428254638291541253 608266787713357709119683992618861307 3300198445442990808008192461961975 30903154382632612361920641803529 184 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 3300198445442990808008192461961975 30903154382632612361920641803529 7217534000221297597521970418726730781 67585198634817523235520443624317923 200 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 7217534000221297597521970418726730781 67585198634817523235520443624317923 76665501317933275358149687 717897987691852588770249 157 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 76665501317933275358149687 717897987691852588770249 11685032978334182438615 109418989131512359209 203 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 11685032978334182438615 109418989131512359209 6209905614034352951514795367 58149737003040059690390169 130 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6209905614034352951514795367 58149737003040059690390169 122229572749718124873082620474965 1144561273430837494885949696427 150 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 122229572749718124873082620474965 1144561273430837494885949696427 105165297367957595368847 984770902183611232881 162 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 105165297367957595368847 984770902183611232881 3895011016234308872093 36472996377170786403 100 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4080 : Basin 271450019930135 2541865828329 := by
  have cell0 := extend 3895011016234308872093 36472996377170786403 6209905649490489130360933735 58149737003040059690390169 162 (by decide) (by decide) (by decide +kernel) block_4068
  have cell1 := extend 6209905649490489130360933735 58149737003040059690390169 167667452573136694667164314077 1570042899082081611640534563 126 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 167667452573136694667164314077 1570042899082081611640534563 76665501895379190080060471 717897987691852588770249 208 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 76665501895379190080060471 717897987691852588770249 2839463035830992004369941 26588814358957503287787 126 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2839463035830992004369941 26588814358957503287787 25555167358507725058293437 239299329230617529590083 186 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 25555167358507725058293437 239299329230617529590083 105165297790170060434831 984770902183611232881 154 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 105165297790170060434831 984770902183611232881 946487682363330357598727 8862938119652501095929 130 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 946487682363330357598727 8862938119652501095929 11685033119071670793943 109418989131512359209 240 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 11685033119071670793943 109418989131512359209 6209905688828024500558663015 58149737003040059690390169 130 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6209905688828024500558663015 58149737003040059690390169 16028852024991078703 150094635296999121 150 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 16028852024991078703 150094635296999121 48086556624729049997 450283905890997363 108 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 48086556624729049997 450283905890997363 271450019930135 2541865828329 214 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4092 : Basin 801950103758838370075821156622284917 7509466514979724803946715958257547 := by
  have cell0 := extend 271450019930135 2541865828329 229996521438297067240502437 2153693963075557766310747 113 (by decide) (by decide) (by decide +kernel) block_4080
  have cell1 := extend 229996521438297067240502437 2153693963075557766310747 503002392422449174202397932951 4710128697246244834921603689 126 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 503002392422449174202397932951 4710128697246244834921603689 6209906115727508962912669031 58149737003040059690390169 164 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 6209906115727508962912669031 58149737003040059690390169 4527021566629495378985214847567 42391158275216203514294433201 164 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 4527021566629495378985214847567 42391158275216203514294433201 13581064851004213588784291380973 127173474825648610542883299603 108 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 13581064851004213588784291380973 127173474825648610542883299603 21652604243207287138857711212695909463 202755595904452569706561330872953769 164 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 21652604243207287138857711212695909463 202755595904452569706561330872953769 8518390024506263114639935 79766443076872509863361 164 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 8518390024506263114639935 79766443076872509863361 13791091261 129140163 105 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 13791091261 129140163 144259755528343757479 1350851717672992089 78 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 144259755528343757479 1350851717672992089 2443051747254479 22876792454961 75 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2443051747254479 22876792454961 16028888575598188847 150094635296999121 70 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 16028888575598188847 150094635296999121 801950103758838370075821156622284917 7509466514979724803946715958257547 170 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4104 : Basin 10053804431285 94143178827 := by
  have cell0 := extend 801950103758838370075821156622284917 7509466514979724803946715958257547 167667846033835360470797969885 1570042899082081611640534563 130 (by decide) (by decide) (by decide +kernel) block_4092
  have cell1 := extend 167667846033835360470797969885 1570042899082081611640534563 90483557119325 847288609443 135 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 90483557119325 847288609443 814354161557573 7625597484987 73 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 814354161557573 7625597484987 41373535927 387420489 54 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 41373535927 387420489 170261549 1594323 51 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 170261549 1594323 4597065919 43046721 51 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 4597065919 43046721 124120812581 1162261467 78 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 124120812581 1162261467 3351262201831 31381059609 77 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3351262201831 31381059609 372362699887 3486784401 67 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 372362699887 3486784401 65962936210855381 617673396283947 102 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 65962936210855381 617673396283947 1117089148237 10460353203 78 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1117089148237 10460353203 10053804431285 94143178827 59 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4116 : Basin 11685217270247560877783 109418989131512359209 := by
  have cell0 := extend 10053804431285 94143178827 13791230525 129140163 67 (by decide) (by decide) (by decide +kernel) block_4104
  have cell1 := extend 13791230525 129140163 2443075120234703 22876792454961 66 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2443075120234703 22876792454961 25555434136551442447163069 239299329230617529590083 102 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 25555434136551442447163069 239299329230617529590083 65963045426206165 617673396283947 102 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 65963045426206165 617673396283947 372363355247 3486784401 78 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 372363355247 3486784401 41373822647 387420489 51 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 41373822647 387420489 510788743 4782969 54 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 510788743 4782969 30161570957087 282429536481 59 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 30161570957087 282429536481 271454272831511 2541865828329 86 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 271454272831511 2541865828329 10053862578101 94143178827 78 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 10053862578101 94143178827 7329265936876141 68630377364883 105 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 7329265936876141 68630377364883 11685217270247560877783 109418989131512359209 100 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4128 : Basin 1083330221586338307415694489821778655865087664724746669 10144175740568179028790664417176723510595582355545683 := by
  have cell0 := extend 11685217270247560877783 109418989131512359209 16029104640455342383 150094635296999121 181 (by decide) (by decide) (by decide +kernel) block_4116
  have cell1 := extend 16029104640455342383 150094635296999121 690000395476730238329470447 6461081889226673298932241 115 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 690000395476730238329470447 6461081889226673298932241 18630010681906941701019666485 174449211009120179071170507 115 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 18630010681906941701019666485 174449211009120179071170507 2070001187006651467291834829 19383245667680019896796723 208 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2070001187006651467291834829 19383245667680019896796723 29702254522310957141639943212233391 278128389443693511257285776231761 218 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 29702254522310957141639943212233391 278128389443693511257285776231761 917893357015230361389725836512185640925704184510060405856604148519 8595044557171427132038716315969726107279416250769088168531684569 306 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 917893357015230361389725836512185640925704184510060405856604148519 8595044557171427132038716315969726107279416250769088168531684569 24783120639412752253063463474687370652021163290955249697250495612189 232066203043628532565045340531182604896544238770765380550355483363 305 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 24783120639412752253063463474687370652021163290955249697250495612189 232066203043628532565045340531182604896544238770765380550355483363 18066894946132104811876822633931829940519120481155349177816228271181717 169176262018805200239918053247232118969580750063887962421209147371627 351 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 18066894946132104811876822633931829940519120481155349177816228271181717 169176262018805200239918053247232118969580750063887962421209147371627 40123341540228299364586332197351311409854911088906711 375710212613636260325580163599137907799836383538729 427 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 40123341540228299364586332197351311409854911088906711 375710212613636260325580163599137907799836383538729 1727178288869931312985887802987375203702178891695931521194135 16173092699229880893718618465586445357583280647840659957609 311 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1727178288869931312985887802987375203702178891695931521194135 16173092699229880893718618465586445357583280647840659957609 101988150779492374264723498588763094954749312644853762394344465839 955004950796825236893190701774414011919935138974343129836853841 332 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 101988150779492374264723498588763094954749312644853762394344465839 955004950796825236893190701774414011919935138974343129836853841 1083330221586338307415694489821778655865087664724746669 10144175740568179028790664417176723510595582355545683 310 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4140 : Basin 15544604599845692450894317483284685101141880185059733919374671 145557834293068928043467566190278008218249525830565939618481 := by
  have cell0 := extend 1083330221586338307415694489821778655865087664724746669 10144175740568179028790664417176723510595582355545683 118536897741595047110847664456081809661481611544024829188749249974111476149 1109965455105380918774102347355089932559419301169168921445553215905244747 322 (by decide) (by decide) (by decide +kernel) block_4128
  have cell1 := extend 118536897741595047110847664456081809661481611544024829188749249974111476149 1109965455105380918774102347355089932559419301169168921445553215905244747 5181534866610757149956685193820526929158204119036915681462725 48519278097689642681155855396759336072749841943521979872827 376 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 5181534866610757149956685193820526929158204119036915681462725 48519278097689642681155855396759336072749841943521979872827 191908698763364759029963643527885728128157366175023858416543 1797010299914431210413179829509605039731475627537851106401 332 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 191908698763364759029963643527885728128157366175023858416543 1797010299914431210413179829509605039731475627537851106401 1259112972586506244730331015345099651390508816291586291337217535 11790184577738583171520872861412518665678211592275841109096961 297 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1259112972586506244730331015345099651390508816291586291337217535 11790184577738583171520872861412518665678211592275841109096961 5181534866611305213070684282414853310970472725169286656166341 48519278097689642681155855396759336072749841943521979872827 297 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 5181534866611305213070684282414853310970472725169286656166341 48519278097689642681155855396759336072749841943521979872827 575726096290185620942224112016044914686516866213800071033565 5391030899743293631239539488528815119194426882613553319203 292 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 575726096290185620942224112016044914686516866213800071033565 5391030899743293631239539488528815119194426882613553319203 2753680071047062905212071515699376518158707275390962056213794322805 25785133671514281396116148947909178321838248752307264505595053707 446 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2753680071047062905212071515699376518158707275390962056213794322805 25785133671514281396116148947909178321838248752307264505595053707 9749971994279832359891066736288699867569870027710967573 91297581665113611259115979754590511595360241199911147 322 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 9749971994279832359891066736288699867569870027710967573 91297581665113611259115979754590511595360241199911147 33996050259856166313538760531768098903852395610345524616000463333 318334983598941745631063567258138003973311712991447709945617947 276 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 33996050259856166313538760531768098903852395610345524616000463333 318334983598941745631063567258138003973311712991447709945617947 3249990664761802515396899797358027932379344039362487559 30432527221704537086371993251530170531786747066637049 395 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3249990664761802515396899797358027932379344039362487559 30432527221704537086371993251530170531786747066637049 789747731537145887172944814036927707216021412016966952357 7395104114874202511988394360121831439224179537192802907 243 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 789747731537145887172944814036927707216021412016966952357 7395104114874202511988394360121831439224179537192802907 15544604599845692450894317483284685101141880185059733919374671 145557834293068928043467566190278008218249525830565939618481 471 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4152 : Basin 162602054515384622544712785406721770908069241285056469258632565253065789 1522586358169246802159262479225089070726226750574991661790882326344643 := by
  have cell0 := extend 15544604599845692450894317483284685101141880185059733919374671 145557834293068928043467566190278008218249525830565939618481 101988150779588353997175578400959957679444219226479213953669735855 955004950796825236893190701774414011919935138974343129836853841 298 (by decide) (by decide) (by decide +kernel) block_4140
  have cell1 := extend 101988150779588353997175578400959957679444219226479213953669735855 955004950796825236893190701774414011919935138974343129836853841 419704324195839542180695895660359312470161630128691439553288021 3930061525912861057173624287137506221892737197425280369698987 303 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 419704324195839542180695895660359312470161630128691439553288021 3930061525912861057173624287137506221892737197425280369698987 11332016753287854711088367538403231508352951697701184827304277495 106111661199647248543687855752712667991103904330482569981872649 297 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 11332016753287854711088367538403231508352951697701184827304277495 106111661199647248543687855752712667991103904330482569981872649 566958307254746549573351903475883491924527734958153315387607108655566852658240909 5308930362839928667688049530226627139643793175493798707037516219525092562313843 471 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 566958307254746549573351903475883491924527734958153315387607108655566852658240909 5308930362839928667688049530226627139643793175493798707037516219525092562313843 33996050259865060710941729459797935098327556566915682156836839909 318334983598941745631063567258138003973311712991447709945617947 422 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 33996050259865060710941729459797935098327556566915682156836839909 318334983598941745631063567258138003973311712991447709945617947 2753680071049108828605872384202926997869518320239285574251808225653 25785133671514281396116148947909178321838248752307264505595053707 298 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2753680071049108828605872384202926997869518320239285574251808225653 25785133671514281396116148947909178321838248752307264505595053707 5181534866615717984177216128734296261991532156026463283972549 48519278097689642681155855396759336072749841943521979872827 371 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 5181534866615717984177216128734296261991532156026463283972549 48519278097689642681155855396759336072749841943521979872827 139901441398625847074422166378744202758604084495734164599801799 1310020508637620352391208095712502073964245732475093456566329 297 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 139901441398625847074422166378744202758604084495734164599801799 1310020508637620352391208095712502073964245732475093456566329 305964452338795300460403111584257507277521557575114323105323381005 2865014852390475710679572105323242035759805416923029389510561523 310 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 305964452338795300460403111584257507277521557575114323105323381005 2865014852390475710679572105323242035759805416923029389510561523 3777338917762909563022497139449439103960972011648979691654992381 35370553733215749514562618584237555997034634776827523327290883 298 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3777338917762909563022497139449439103960972011648979691654992381 35370553733215749514562618584237555997034634776827523327290883 11332016753288915761277069773921847383541503719173455034330478071 106111661199647248543687855752712667991103904330482569981872649 306 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 11332016753288915761277069773921847383541503719173455034330478071 106111661199647248543687855752712667991103904330482569981872649 162602054515384622544712785406721770908069241285056469258632565253065789 1522586358169246802159262479225089070726226750574991661790882326344643 306 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4164 : Basin 9601488717078988207443072676951064593798721358064123313340438025898773619269 89907201863535854420702290135762284537312963394702682637089810488324824507 := by
  have cell0 := extend 162602054515384622544712785406721770908069241285056469258632565253065789 1522586358169246802159262479225089070726226750574991661790882326344643 8261040213147625950426109529278526765038148192541150262645345545311 77355401014542844188348446843727534965514746256921793516785161121 306 (by decide) (by decide) (by decide +kernel) block_4152
  have cell1 := extend 8261040213147625950426109529278526765038148192541150262645345545311 77355401014542844188348446843727534965514746256921793516785161121 101988150779600615995912784676443686595190708841014127227705304495 955004950796825236893190701774414011919935138974343129836853841 306 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 101988150779600615995912784676443686595190708841014127227705304495 955004950796825236893190701774414011919935138974343129836853841 54200684838461760483981979989116567704901897365046859194279135848558271 507528786056415600719754159741696356908742250191663887263627442114881 311 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 54200684838461760483981979989116567704901897365046859194279135848558271 507528786056415600719754159741696356908742250191663887263627442114881 39512299247238625060178011874153055750755048718655552129817654969358147047 369988485035126972924700782451696644186473100389722973815184405301748249 306 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 39512299247238625060178011874153055750755048718655552129817654969358147047 369988485035126972924700782451696644186473100389722973815184405301748249 301304889765796594578164245526728857501089509314391709733433305523569448997554446971069 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 460 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 301304889765796594578164245526728857501089509314391709733433305523569448997554446971069 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 38910562577052004193236780437981588672803232708894217469711325559304336460084608688096507777271 364353894205589532700660249706144892769867561938812751679801044909591894240469386823572975369 505 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 38910562577052004193236780437981588672803232708894217469711325559304336460084608688096507777271 364353894205589532700660249706144892769867561938812751679801044909591894240469386823572975369 1239937817966241147702698404406712858632970877520710360145581947037288255037580604303 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 473 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1239937817966241147702698404406712858632970877520710360145581947037288255037580604303 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 2711744007892169411593758744157992857563919378753498096548103256203007398650076980983461 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 533 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2711744007892169411593758744157992857563919378753498096548103256203007398650076980983461 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 6999485274750580942323158320844331847365857512436700627239459364682017600968317 65542350158517637872691969508970705427701150314738255642438471845988797065603 433 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6999485274750580942323158320844331847365857512436700627239459364682017600968317 65542350158517637872691969508970705427701150314738255642438471845988797065603 487806163546155942435552435318936044278326813905209484347816042387563703 4567759074507740406477787437675267212178680251724974985372646979033929 473 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 487806163546155942435552435318936044278326813905209484347816042387563703 4567759074507740406477787437675267212178680251724974985372646979033929 20998455824251747081122956403772756223280836222793229484499298460017191081231223 196627050475552913618075908526912116283103450944214766927315415537966391196809 471 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 20998455824251747081122956403772756223280836222793229484499298460017191081231223 196627050475552913618075908526912116283103450944214766927315415537966391196809 9601488717078988207443072676951064593798721358064123313340438025898773619269 89907201863535854420702290135762284537312963394702682637089810488324824507 471 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4176 : Basin 777720586083429900429492620846316457231846630425186496165587927797805926930389 7282483350946404208076885500996745047522350034970917293604274649554310785067 := by
  have cell0 := extend 9601488717078988207443072676951064593798721358064123313340438025898773619269 89907201863535854420702290135762284537312963394702682637089810488324824507 259240195361132688028715139313639846200413846032381739549003801830438228925767 2427494450315468069358961833665581682507450011656972431201424883184770261689 351 (by decide) (by decide) (by decide +kernel) block_4164
  have cell1 := extend 259240195361132688028715139313639846200413846032381739549003801830438228925767 2427494450315468069358961833665581682507450011656972431201424883184770261689 188986102418265730447107632636534157774929071991198743903302200152228771290832687 1769643454279976222562683176742209046547931058497932902345838739841697520771281 471 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 188986102418265730447107632636534157774929071991198743903302200152228771290832687 1769643454279976222562683176742209046547931058497932902345838739841697520771281 13170766415746212015035349600281464154462179777357260102979894260472848205 123329495011708990974900260817232214728824366796574324605061468433916083 422 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13170766415746212015035349600281464154462179777357260102979894260472848205 123329495011708990974900260817232214728824366796574324605061468433916083 6022298315384642778212292649259811270939370196665977454900565642910343 56392087339601733413306017749077372989860250021295987473736382457209 471 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6022298315384642778212292649259811270939370196665977454900565642910343 56392087339601733413306017749077372989860250021295987473736382457209 86413398453710931271084458615059104620172188152644250867918743974388556084333 809164816771822689786320611221860560835816670552324143733808294394923420563 427 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 86413398453710931271084458615059104620172188152644250867918743974388556084333 809164816771822689786320611221860560835816670552324143733808294394923420563 1463418490638468832623732113979899215910630252318452906936312279605718565 13703277223523221219433362313025801636536040755174924956117940937101787 386 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1463418490638468832623732113979899215910630252318452906936312279605718565 13703277223523221219433362313025801636536040755174924956117940937101787 2753680071049222618200351693642332500363223944602629945847739251061 25785133671514281396116148947909178321838248752307264505595053707 311 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2753680071049222618200351693642332500363223944602629945847739251061 25785133671514281396116148947909178321838248752307264505595053707 419704324195889233236365146359578237754473983751359741259749205 3930061525912861057173624287137506221892737197425280369698987 298 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 419704324195889233236365146359578237754473983751359741259749205 3930061525912861057173624287137506221892737197425280369698987 4390255471915432338208867747977295283879544414389704295889770891010935407 41109831670569663658300086939077404909608122265524774868353822811305361 371 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4390255471915432338208867747977295283879544414389704295889770891010935407 41109831670569663658300086939077404909608122265524774868353822811305361 3777338917763049867179680906129586657704912774818866661179118077 35370553733215749514562618584237555997034634776827523327290883 306 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3777338917763049867179680906129586657704912774818866661179118077 35370553733215749514562618584237555997034634776827523327290883 1259112972587714467761490027972117231178068872310708213620622847 11790184577738583171520872861412518665678211592275841109096961 297 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1259112972587714467761490027972117231178068872310708213620622847 11790184577738583171520872861412518665678211592275841109096961 777720586083429900429492620846316457231846630425186496165587927797805926930389 7282483350946404208076885500996745047522350034970917293604274649554310785067 387 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4188 : Basin 11159440361696634525935402543529216043723997175458872964536076255031012336067979579399 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 := by
  have cell0 := extend 777720586083429900429492620846316457231846630425186496165587927797805926930389 7282483350946404208076885500996745047522350034970917293604274649554310785067 137770868662921368800773199316265726744980899806159465267938358034363470944799886551 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 433 (by decide) (by decide) (by decide +kernel) block_4176
  have cell1 := extend 137770868662921368800773199316265726744980899806159465267938358034363470944799886551 1290070078170102666248196035845070394933441741644993085810116441344597492642263849 15307874295880153586749614765731736008720938146219422454056729922738856832956112351 143341119796678074027577337316118932770382415738332565090012937927177499182473761 371 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 15307874295880153586749614765731736008720938146219422454056729922738856832956112351 143341119796678074027577337316118932770382415738332565090012937927177499182473761 2711744007892281830911492784968282552017626475231182602924599977112435129213259400230565 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 471 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2711744007892281830911492784968282552017626475231182602924599977112435129213259400230565 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 301304889765809104593270481513033683441524474629287760238038170204291112423738553446589 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 471 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 301304889765809104593270481513033683441524474629287760238038170204291112423738553446589 2821383260958014531084804730393168953719437088977599878666724657220634716408631037763 2711744007892282051767375882266323749929814068095997081360087086564804894414034561808037 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 376 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2711744007892282051767375882266323749929814068095997081360087086564804894414034561808037 25392449348622130779763242573538520583474933800798398908000521914985712447677679339867 160125771922031362998491073006431054180436415959004827765155655155858491278766760930686161133 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 422 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 160125771922031362998491073006431054180436415959004827765155655155858491278766760930686161133 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 53375257307343788872331287224187387055676565826833982726614225319042039170605420392657154127 499799580528929400138079903574958700644537122001114885706174272852663778107639762446602161 403 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 53375257307343788872331287224187387055676565826833982726614225319042039170605420392657154127 499799580528929400138079903574958700644537122001114885706174272852663778107639762446602161 1441131947298282303171447543719190557489860558846014654033271104415402683839395850849028462677 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 484 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1441131947298282303171447543719190557489860558846014654033271104415402683839395850849028462677 13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258347 350195063193482602681256073293984386482881726025467165115104479679597517198870375962055287068847 3279185047850305794305942247355304034928808057449314765118209404186327048164224481412156778321 479 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 350195063193482602681256073293984386482881726025467165115104479679597517198870375962055287068847 3279185047850305794305942247355304034928808057449314765118209404186327048164224481412156778321 160125771922031370235496650338693268153622979001999068594529696758393743744865761425256763629 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 484 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 160125771922031370235496650338693268153622979001999068594529696758393743744865761425256763629 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 73217088213091618931413278377959400414699981324428952851690145088487648392391335754056551 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 403 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 73217088213091618931413278377959400414699981324428952851690145088487648392391335754056551 685596132412797531053607549485540055753823212621556770516014091704614236087297342176409 11159440361696634525935402543529216043723997175458872964536076255031012336067979579399 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 416 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4200 : Basin 188986102418273963913380038001906569951496342552856872785588661282293169952808751 1769643454279976222562683176742209046547931058497932902345838739841697520771281 := by
  have cell0 := extend 11159440361696634525935402543529216043723997175458872964536076255031012336067979579399 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 480377315766094116589083021761468199660284140124023417773052604961055485342492206043519447751 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 371 (by decide) (by decide) (by decide +kernel) block_4188
  have cell1 := extend 480377315766094116589083021761468199660284140124023417773052604961055485342492206043519447751 4498196224760364601242719132174628305800834098010033971355568455673974002968757862019419449 658953793917824620061489709600112745687672528589889782408293687478831259591371384693841567 6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681 371 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 658953793917824620061489709600112745687672528589889782408293687478831259591371384693841567 6170365191715177779482467945369860501784408913594010934644126825341528124785676079587681 17791752435781265872442343617369015066877558747394874254613623562324577206794996214010378949 166599860176309800046026634524986233548179040667038295235391424284221259369213254148867387 371 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 17791752435781265872442343617369015066877558747394874254613623562324577206794996214010378949 166599860176309800046026634524986233548179040667038295235391424284221259369213254148867387 100434963255269724536911316472890519263027699133180761583042630636052221349660263813183 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 422 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 100434963255269724536911316472890519263027699133180761583042630636052221349660263813183 940461086986004843694934910131056317906479029659199959555574885740211572136210345921 118536897741720827919384706237247962890290287805498827145957808377166993845 1109965455105380918774102347355089932559419301169168921445553215905244747 425 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 118536897741720827919384706237247962890290287805498827145957808377166993845 1109965455105380918774102347355089932559419301169168921445553215905244747 20998455824252622156489953627402709801905668069140157496582130615980972541231991 196627050475552913618075908526912116283103450944214766927315415537966391196809 425 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 20998455824252622156489953627402709801905668069140157496582130615980972541231991 196627050475552913618075908526912116283103450944214766927315415537966391196809 777720586083430572129595121104251633772001229031154350446439329005211082905557 7282483350946404208076885500996745047522350034970917293604274649554310785067 392 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 777720586083430572129595121104251633772001229031154350446439329005211082905557 7282483350946404208076885500996745047522350034970917293604274649554310785067 15307874295880169664418643787922363269587302030141164379896190792598855291200609759 143341119796678074027577337316118932770382415738332565090012937927177499182473761 371 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 15307874295880169664418643787922363269587302030141164379896190792598855291200609759 143341119796678074027577337316118932770382415738332565090012937927177499182473761 1066832079675489058212506615125507207974704931412091966516614058187338245981 9989689095948428268966921126195809393034773710522520293009978943147202723 471 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1066832079675489058212506615125507207974704931412091966516614058187338245981 9989689095948428268966921126195809393034773710522520293009978943147202723 1239937817966294884116859752016433522777435589057419122329069910780530903780952732559 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 539 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1239937817966294884116859752016433522777435589057419122329069910780530903780952732559 11610630703530923996233764322605633554400975674804937772291047972101377433780374641 33478321085089968772901560095007492549746623181575768753993859761460889564609947578389 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 473 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 33478321085089968772901560095007492549746623181575768753993859761460889564609947578389 313487028995334947898311636710352105968826343219733319851858295246737190712070115307 188986102418273963913380038001906569951496342552856872785588661282293169952808751 1769643454279976222562683176742209046547931058497932902345838739841697520771281 392 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4212 : Basin 101988150779607531821660634509052626431819122292263139100498666927 955004950796825236893190701774414011919935138974343129836853841 := by
  have cell0 := extend 188986102418273963913380038001906569951496342552856872785588661282293169952808751 1769643454279976222562683176742209046547931058497932902345838739841697520771281 28804466151238255993755094896077511958103988065329763806444380620428862285519 269721605590607563262106870407286853611938890184108047911269431464974473521 425 (by decide) (by decide) (by decide +kernel) block_4200
  have cell1 := extend 28804466151238255993755094896077511958103988065329763806444380620428862285519 269721605590607563262106870407286853611938890184108047911269431464974473521 13170766415746803294877307887201872042312597010683273077411806008375091021 123329495011708990974900260817232214728824366796574324605061468433916083 387 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13170766415746803294877307887201872042312597010683273077411806008375091021 123329495011708990974900260817232214728824366796574324605061468433916083 160125771922031981067315506107257088863935555058773053681322708487958606452562891048907067629 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 425 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 160125771922031981067315506107257088863935555058773053681322708487958606452562891048907067629 1499398741586788200414239710724876101933611366003344657118522818557991334322919287339806483 9601488717079425226248712356236129115713206414857214901143684819880364909125 89907201863535854420702290135762284537312963394702682637089810488324824507 382 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 9601488717079425226248712356236129115713206414857214901143684819880364909125 89907201863535854420702290135762284537312963394702682637089810488324824507 259240195361144892484854563919886024866552212538771048014845898531735689698631 2427494450315468069358961833665581682507450011656972431201424883184770261689 387 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 259240195361144892484854563919886024866552212538771048014845898531735689698631 2427494450315468069358961833665581682507450011656972431201424883184770261689 11159440361696698658514556305545812805738056398920204421697582297638899284778652340231 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 425 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 11159440361696698658514556305545812805738056398920204421697582297638899284778652340231 104495676331778315966103878903450701989608781073244439950619431748912396904023371769 2262638980496014415498035850544060021484916010596479609963188612732928152023466807675894867724423117336394484189384884639 21187083124088512843307390152364167522362269594349815270782628323431805003774795906264558627360098997380226419836747361 484 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2262638980496014415498035850544060021484916010596479609963188612732928152023466807675894867724423117336394484189384884639 21187083124088512843307390152364167522362269594349815270782628323431805003774795906264558627360098997380226419836747361 51761922357311874885424589563970688991237753343636530823820248955170428190998867095096600537710253216833935344407278194899347698577519 484692503355779623124105648282456899771991010299325636103104170778993493912772657112450724999952351524853984666615135529492328107921 560 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 51761922357311874885424589563970688991237753343636530823820248955170428190998867095096600537710253216833935344407278194899347698577519 484692503355779623124105648282456899771991010299325636103104170778993493912772657112450724999952351524853984666615135529492328107921 24783120639444145967019007865679647268370095842073945847484926051613 232066203043628532565045340531182604896544238770765380550355483363 666 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 24783120639444145967019007865679647268370095842073945847484926051613 232066203043628532565045340531182604896544238770765380550355483363 305964452338819573079595903219923034075223309603504768832997126413 2865014852390475710679572105323242035759805416923029389510561523 306 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 305964452338819573079595903219923034075223309603504768832997126413 2865014852390475710679572105323242035759805416923029389510561523 15544604599848615454168979289121092470807312751099045784460623 145557834293068928043467566190278008218249525830565939618481 306 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 15544604599848615454168979289121092470807312751099045784460623 145557834293068928043467566190278008218249525830565939618481 101988150779607531821660634509052626431819122292263139100498666927 955004950796825236893190701774414011919935138974343129836853841 298 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4224 : Basin 6210003562172875906482351463 58149737003040059690390169 := by
  have cell0 := extend 101988150779607531821660634509052626431819122292263139100498666927 955004950796825236893190701774414011919935138974343129836853841 7107729583835740232249209286213407650913642203289085317837 66555937033867822607895549241096482953017615834735226163 303 (by decide) (by decide) (by decide +kernel) block_4212
  have cell1 := extend 7107729583835740232249209286213407650913642203289085317837 66555937033867822607895549241096482953017615834735226163 118536897741725774734117086954485533302835205450365377685633822729446791605 1109965455105380918774102347355089932559419301169168921445553215905244747 322 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 118536897741725774734117086954485533302835205450365377685633822729446791605 1109965455105380918774102347355089932559419301169168921445553215905244747 5181534866616471570958964875551495036983401489458473374190021 48519278097689642681155855396759336072749841943521979872827 376 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5181534866616471570958964875551495036983401489458473374190021 48519278097689642681155855396759336072749841943521979872827 191908698763576404252270298406810472862423935449896365554591 1797010299914431210413179829509605039731475627537851106401 332 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 191908698763576404252270298406810472862423935449896365554591 1797010299914431210413179829509605039731475627537851106401 1259112972587894849033884978005724901592031777304024810669950463 11790184577738583171520872861412518665678211592275841109096961 297 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1259112972587894849033884978005724901592031777304024810669950463 11790184577738583171520872861412518665678211592275841109096961 5181534866617019634072963964145821418795670095590844348893637 48519278097689642681155855396759336072749841943521979872827 297 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5181534866617019634072963964145821418795670095590844348893637 48519278097689642681155855396759336072749841943521979872827 801960872103604768643893095905007733 7509466514979724803946715958257547 292 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 801960872103604768643893095905007733 7509466514979724803946715958257547 89106763568141797244534458811406349 834385168331080533771857328695283 265 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 89106763568141797244534458811406349 834385168331080533771857328695283 4527092596060792499775901518415 42391158275216203514294433201 214 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4527092596060792499775901518415 42391158275216203514294433201 267320290706914078870075679461836839 2503155504993241601315571986085849 180 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 267320290706914078870075679461836839 2503155504993241601315571986085849 18630010684212784710233360437 174449211009120179071170507 192 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 18630010684212784710233360437 174449211009120179071170507 6210003562172875906482351463 58149737003040059690390169 126 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4236 : Basin 593670581689156733 5559060566555523 := by
  have cell0 := extend 6210003562172875906482351463 58149737003040059690390169 105166955618045512994191 984770902183611232881 221 (by decide) (by decide) (by decide +kernel) block_4224
  have cell1 := extend 105166955618045512994191 984770902183611232881 25555570229821758446542525 239299329230617529590083 208 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 25555570229821758446542525 239299329230617529590083 432785825842050058229 4052555153018976267 126 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 432785825842050058229 4052555153018976267 11685217315327537616599 109418989131512359209 99 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 11685217315327537616599 109418989131512359209 35055652086720101205125 328256967394537077627 110 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 35055652086720101205125 328256967394537077627 315500869061955887556781 2954312706550833698643 162 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 315500869061955887556781 2954312706550833698643 9900751582888204887818802566615269 92709463147897837085761925410587 216 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 9900751582888204887818802566615269 92709463147897837085761925410587 1509030877063485636608092969157 14130386091738734504764811067 162 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1509030877063485636608092969157 14130386091738734504764811067 197890182443139455 1853020188851841 126 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 197890182443139455 1853020188851841 5343034960324503653 50031545098999707 108 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 5343034960324503653 50031545098999707 76666712629993312841751607 717897987691852588770249 100 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 76666712629993312841751607 717897987691852588770249 593670581689156733 5559060566555523 91 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4248 : Basin 25555576940376011445673661 239299329230617529590083 := by
  have cell0 := extend 593670581689156733 5559060566555523 21987799958112071 205891132094649 78 (by decide) (by decide) (by decide +kernel) block_4236
  have cell1 := extend 21987799958112071 205891132094649 197890208212943231 1853020188851841 96 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 197890208212943231 1853020188851841 65963408464270805 617673396283947 105 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 65963408464270805 617673396283947 1781012045715180919 16677181699666569 78 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1781012045715180919 16677181699666569 144261977489636049575 1350851717672992089 108 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 144261977489636049575 1350851717672992089 5343036274584496229 50031545098999707 130 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5343036274584496229 50031545098999707 1298357816648177932255 12157665459056928801 214 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1298357816648177932255 12157665459056928801 9900754101420493501499936693637349 92709463147897837085761925410587 157 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 9900754101420493501499936693637349 92709463147897837085761925410587 55890046693013920885901891743 523347633027360537213511521 202 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 55890046693013920885901891743 523347633027360537213511521 76666730749070440299093047 717897987691852588770249 173 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 76666730749070440299093047 717897987691852588770249 1100083790447898581954348050090237 10301051460877537453973547267843 203 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1100083790447898581954348050090237 10301051460877537453973547267843 25555576940376011445673661 239299329230617529590083 162 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4260 : Basin 6210005200906884017612303719 58149737003040059690390169 := by
  have cell0 := extend 25555576940376011445673661 239299329230617529590083 690000577750440279222828527 6461081889226673298932241 162 (by decide) (by decide) (by decide +kernel) block_4248
  have cell1 := extend 690000577750440279222828527 6461081889226673298932241 142065000101547219847033188178057530395063 1330279464729113309844748891857449678409 240 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 142065000101547219847033188178057530395063 1330279464729113309844748891857449678409 13581281373018296285063601413869 127173474825648610542883299603 170 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 13581281373018296285063601413869 127173474825648610542883299603 21652949262847317100270355683825292375 202755595904452569706561330872953769 184 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 21652949262847317100270355683825292375 202755595904452569706561330872953769 1100083791245177381228804408412413 10301051460877537453973547267843 219 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1100083791245177381228804408412413 10301051460877537453973547267843 40743844121416072096625626848455 381520424476945831628649898809 272 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 40743844121416072096625626848455 381520424476945831628649898809 9900754121537162084860114840670437 92709463147897837085761925410587 260 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 9900754121537162084860114840670437 92709463147897837085761925410587 267320361282107839201030415285454887 2503155504993241601315571986085849 214 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 267320361282107839201030415285454887 2503155504993241601315571986085849 3835755003284463785003876747154208430016077 35917545547686059365808220080151141317043 257 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3835755003284463785003876747154208430016077 35917545547686059365808220080151141317043 29702262365215949164387659109364399 278128389443693511257285776231761 208 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 29702262365215949164387659109364399 278128389443693511257285776231761 122231532368970582772746525759061 1144561273430837494885949696427 260 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 122231532368970582772746525759061 1144561273430837494885949696427 6210005200906884017612303719 58149737003040059690390169 181 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4272 : Basin 105166984028111714733455 984770902183611232881 := by
  have cell0 := extend 6210005200906884017612303719 58149737003040059690390169 1100083791416012678095428565928189 10301051460877537453973547267843 157 (by decide) (by decide) (by decide +kernel) block_4260
  have cell1 := extend 1100083791416012678095428565928189 10301051460877537453973547267843 267320361318020089690936686338344999 2503155504993241601315571986085849 214 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 267320361318020089690936686338344999 2503155504993241601315571986085849 29702262369743499583094857748443823 278128389443693511257285776231761 202 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 29702262369743499583094857748443823 278128389443693511257285776231761 122231532387952282424593654371925 1144561273430837494885949696427 292 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 122231532387952282424593654371925 1144561273430837494885949696427 64958847803801918306845821938281889029 608266787713357709119683992618861307 200 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 64958847803801918306845821938281889029 608266787713357709119683992618861307 3300251374625827352915857314880247 30903154382632612361920641803529 184 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 3300251374625827352915857314880247 30903154382632612361920641803529 7217649756344161121235033452058991645 67585198634817523235520443624317923 200 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 7217649756344161121235033452058991645 67585198634817523235520443624317923 76666730893185628374948919 717897987691852588770249 157 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 76666730893185628374948919 717897987691852588770249 11685220385017973479127 109418989131512359209 203 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 11685220385017973479127 109418989131512359209 6210005209629793545875533159 58149737003040059690390169 130 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 6210005209629793545875533159 58149737003040059690390169 122231533089823182091885022434901 1144561273430837494885949696427 150 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 122231533089823182091885022434901 1144561273430837494885949696427 105166984028111714733455 984770902183611232881 162 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4284 : Basin 48087327845650000781 450283905890997363 := by
  have cell0 := extend 105166984028111714733455 984770902183611232881 3895073485128905885597 36472996377170786403 100 (by decide) (by decide) (by decide +kernel) block_4272
  have cell1 := extend 3895073485128905885597 36472996377170786403 6210005245085929724721671527 58149737003040059690390169 162 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 6210005245085929724721671527 58149737003040059690390169 167670141654213590714904234461 1570042899082081611640534563 126 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 167670141654213590714904234461 1570042899082081611640534563 76666731470631543096859703 717897987691852588770249 208 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 76666731470631543096859703 717897987691852588770249 2839508575655153227214357 26588814358957503287787 126 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2839508575655153227214357 26588814358957503287787 25555577216925176063893181 239299329230617529590083 186 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 25555577216925176063893181 239299329230617529590083 105166984450324179799439 984770902183611232881 154 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 105166984450324179799439 984770902183611232881 946502862304717431880199 8862938119652501095929 130 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 946502862304717431880199 8862938119652501095929 11685220525755461834455 109418989131512359209 240 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 11685220525755461834455 109418989131512359209 6210005284423465094919400807 58149737003040059690390169 130 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 6210005284423465094919400807 58149737003040059690390169 16029109098631395631 150094635296999121 150 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 16029109098631395631 150094635296999121 48087327845650000781 450283905890997363 108 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4296 : Basin 16029145649238505775 150094635296999121 := by
  have cell0 := extend 48087327845650000781 450283905890997363 271454373494807 2541865828329 214 (by decide) (by decide) (by decide +kernel) block_4284
  have cell1 := extend 271454373494807 2541865828329 230000210164054126290900133 2153693963075557766310747 113 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 230000210164054126290900133 2153693963075557766310747 503010459665679862345617694103 4710128697246244834921603689 126 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 503010459665679862345617694103 4710128697246244834921603689 6210005711322949557273406823 58149737003040059690390169 164 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 6210005711322949557273406823 58149737003040059690390169 4527094171818571572274192697935 42391158275216203514294433201 164 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 4527094171818571572274192697935 42391158275216203514294433201 13581282666571442168651224932077 127173474825648610542883299603 108 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 13581282666571442168651224932077 127173474825648610542883299603 21652951511575877709996900312692692055 202755595904452569706561330872953769 164 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 21652951511575877709996900312692692055 202755595904452569706561330872953769 8518526643978746783173183 79766443076872509863361 164 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 8518526643978746783173183 79766443076872509863361 13791312445 129140163 105 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 13791312445 129140163 144262069191106609831 1350851717672992089 78 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 144262069191106609831 1350851717672992089 2443090929336527 22876792454961 75 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2443090929336527 22876792454961 16029145649238505775 150094635296999121 70 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4308 : Basin 76678047983326388360040439 717897987691852588770249 := by
  have cell0 := extend 16029145649238505775 150094635296999121 801962965550267650488383715881425013 7509466514979724803946715958257547 170 (by decide) (by decide) (by decide +kernel) block_4296
  have cell1 := extend 801962965550267650488383715881425013 7509466514979724803946715958257547 167670535114912256518537890269 1570042899082081611640534563 130 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 167670535114912256518537890269 1570042899082081611640534563 90485008307549 847288609443 135 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 90485008307549 847288609443 814367222251589 7625597484987 73 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 814367222251589 7625597484987 41374199479 387420489 54 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 41374199479 387420489 1532382613 14348907 51 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1532382613 14348907 13791509053 129140163 51 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 13791509053 129140163 2102045 19683 80 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2102045 19683 6306647 59049 23 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6306647 59049 77863 729 32 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 77863 729 372418926127 3486784401 40 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 372418926127 3486784401 76678047983326388360040439 717897987691852588770249 113 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4320 : Basin 1781617614678537527 16677181699666569 := by
  have cell0 := extend 76678047983326388360040439 717897987691852588770249 2443461545839247 22876792454961 89 (by decide) (by decide) (by decide +kernel) block_4308
  have cell1 := extend 2443461545839247 22876792454961 3351803889575 31381059609 73 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3351803889575 31381059609 1532609749 14348907 46 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1532609749 14348907 41380725367 387420489 40 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 41380725367 387420489 2102365 19683 37 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2102365 19683 41382827639 387420489 31 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 41382827639 387420489 18922309 177147 29 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 18922309 177147 1532821717 14348907 24 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1532821717 14348907 6308119 59049 26 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6308119 59049 1781600022492493111 16677181699666569 64 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1781600022492493111 16677181699666569 197956535398390591 1853020188851841 54 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 197956535398390591 1853020188851841 1781617614678537527 16677181699666569 124 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4332 : Basin 271580753206487 2541865828329 := by
  have cell0 := extend 1781617614678537527 16677181699666569 10057362178805 94143178827 89 (by decide) (by decide) (by decide +kernel) block_4320
  have cell1 := extend 10057362178805 94143178827 2444015245119119 22876792454961 51 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2444015245119119 22876792454961 30173160278239 282429536481 45 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 30173160278239 282429536481 170329453 1594323 51 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 170329453 1594323 233653 2187 35 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 233653 2187 4598994815 43046721 32 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 4598994815 43046721 124173908581 1162261467 72 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 124173908581 1162261467 3352762640551 31381059609 53 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3352762640551 31381059609 5345403225242658469 50031545098999707 88 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 5345403225242658469 50031545098999707 1509709594407290715357963964165 14130386091738734504764811067 96 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1509709594407290715357963964165 14130386091738734504764811067 144327012981458621287 1350851717672992089 94 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 144327012981458621287 1350851717672992089 271580753206487 2541865828329 62 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4344 : Basin 233837 2187 := by
  have cell0 := extend 271580753206487 2541865828329 8522510946992619764160767 79766443076872509863361 99 (by decide) (by decide) (by decide +kernel) block_4332
  have cell1 := extend 8522510946992619764160767 79766443076872509863361 511028551 4782969 127 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 511028551 4782969 48111177132685401037 450283905890997363 80 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 48111177132685401037 450283905890997363 814769902442117 7625597484987 64 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 814769902442117 7625597484987 13798295165 129140163 46 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 13798295165 129140163 2103133 19683 32 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2103133 19683 2885 27 21 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2885 27 18929405 177147 32 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 18929405 177147 77903 729 24 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 77903 729 2104021 19683 15 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2104021 19683 18938237 177147 20 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 18938237 177147 233837 2187 20 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4356 : Basin 235177 2187 := by
  have cell0 := extend 233837 2187 8663 81 16 (by decide) (by decide) (by decide +kernel) block_4344
  have cell1 := extend 8663 81 107 1 8 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 107 1 215 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 215 2 2115953 19683 15 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2115953 19683 78371 729 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 78371 729 57132907 531441 78 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 57132907 531441 171406913 1594323 26 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 171406913 1594323 199223366748183707 1853020188851841 70 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 199223366748183707 1853020188851841 10121974871785 94143178827 78 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 10121974871785 94143178827 273301911472787 2541865828329 42 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 273301911472787 2541865828329 2116337 19683 48 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2116337 19683 235177 2187 24 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4368 : Basin 22379805561420623 205891132094649 := by
  have cell0 := extend 235177 2187 2117105 19683 15 (by decide) (by decide) (by decide +kernel) block_4356
  have cell1 := extend 2117105 19683 2905 27 16 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2905 27 323 3 5 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 323 3 108 1 2 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 108 1 217 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 217 2 326 3 2 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 326 3 237709 2187 13 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 237709 2187 173293445 1594323 26 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 173293445 1594323 126330986941 1162261467 46 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 126330986941 1162261467 3411003756271 31381059609 42 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3411003756271 31381059609 828876597128413 7625597484987 46 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 828876597128413 7625597484987 22379805561420623 205891132094649 70 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4380 : Basin 4680787751 43046721 := by
  have cell0 := extend 22379805561420623 205891132094649 146834572791550395311 1350851717672992089 94 (by decide) (by decide) (by decide +kernel) block_4368
  have cell1 := extend 146834572791550395311 1350851717672992089 1559706541 14348907 70 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1559706541 14348907 379035952439 3486784401 40 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 379035952439 3486784401 519945871 4782969 50 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 519945871 4782969 1559968685 14348907 40 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1559968685 14348907 379099653431 3486784401 40 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 379099653431 3486784401 8807 81 50 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 8807 81 19261181 177147 27 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 19261181 177147 520060079 4782969 32 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 520060079 4782969 4680671783 43046721 27 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 4680671783 43046721 237805 2187 32 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 237805 2187 4680787751 43046721 48 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4392 : Basin 146904670288568257231 1350851717672992089 := by
  have cell0 := extend 4680787751 43046721 276401250755263 2541865828329 46 (by decide) (by decide) (by decide +kernel) block_4380
  have cell1 := extend 276401250755263 2541865828329 440674623207863341165 4052555153018976267 97 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 440674623207863341165 4052555153018976267 6420991 59049 78 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 6420991 59049 173370853 1594323 24 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 173370853 1594323 1560370445 14348907 31 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1560370445 14348907 14043596149 129140163 62 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 14043596149 129140163 520145327 4782969 42 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 520145327 4782969 604544872653579701 5559060566555523 97 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 604544872653579701 5559060566555523 30714062134919 282429536481 143 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 30714062134919 282429536481 1813636994688266527 16677181699666569 62 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1813636994688266527 16677181699666569 829280751384637 7625597484987 97 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 829280751384637 7625597484987 146904670288568257231 1350851717672992089 105 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4404 : Basin 14044775797 129140163 := by
  have cell0 := extend 146904670288568257231 1350851717672992089 3412681027087 31381059609 105 (by decide) (by decide) (by decide +kernel) block_4392
  have cell1 := extend 3412681027087 31381059609 201515666780037607 1853020188851841 67 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 201515666780037607 1853020188851841 2487849434802359 22876792454961 78 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2487849434802359 22876792454961 14043989365 129140163 135 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 14043989365 129140163 67172249596627789 617673396283947 53 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 67172249596627789 617673396283947 379192955735 3486784401 64 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 379192955735 3486784401 42133016671 387420489 64 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 42133016671 387420489 1137599838725 10460353203 48 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1137599838725 10460353203 30715262754439 282429536481 70 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 30715262754439 282429536481 829312631240765 7625597484987 50 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 829312631240765 7625597484987 1560501517 14348907 61 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1560501517 14348907 14044775797 129140163 62 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4416 : Basin 440759201807520374893 4052555153018976267 := by
  have cell0 := extend 14044775797 129140163 4681766695 43046721 42 (by decide) (by decide) (by decide +kernel) block_4404
  have cell1 := extend 4681766695 43046721 126408225053 1162261467 48 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 126408225053 1162261467 48973139244873723461 450283905890997363 100 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 48973139244873723461 450283905890997363 22392843245727343 205891132094649 110 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 22392843245727343 205891132094649 8675450242437953009687719 79766443076872509863361 110 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 8675450242437953009687719 79766443076872509863361 16324399081370696215 150094635296999121 123 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 16324399081370696215 150094635296999121 604607454829405621 5559060566555523 77 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 604607454829405621 5559060566555523 124483317594183820312795522324429 1144561273430837494885949696427 135 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 124483317594183820312795522324429 1144561273430837494885949696427 440758849963799486573 4052555153018976267 121 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 440758849963799486573 4052555153018976267 11900493452622213507967 109418989131512359209 110 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 11900493452622213507967 109418989131512359209 16324412275510229527 150094635296999121 119 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 16324412275510229527 150094635296999121 440759201807520374893 4052555153018976267 88 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4428 : Basin 3361061434707831675712061721723551 30903154382632612361920641803529 := by
  have cell0 := extend 440759201807520374893 4052555153018976267 11900499011753003543423 109418989131512359209 105 (by decide) (by decide) (by decide +kernel) block_4416
  have cell1 := extend 11900499011753003543423 109418989131512359209 67178667176135501 617673396283947 135 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 67178667176135501 617673396283947 1813825113267286303 16677181699666569 105 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1813825113267286303 16677181699666569 2891825920089284945447309 26588814358957503287787 105 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 2891825920089284945447309 26588814358957503287787 48973339630867885637 450283905890997363 100 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 48973339630867885637 450283905890997363 5441484135894881117 50031545098999707 110 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5441484135894881117 50031545098999707 48973374815239974469 450283905890997363 77 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 48973374815239974469 450283905890997363 2108143248319941754764145285 19383245667680019896796723 118 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2108143248319941754764145285 19383245667680019896796723 78079382983468967530070495 717897987691852588770249 111 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 78079382983468967530070495 717897987691852588770249 512278833875915464441390953535 4710128697246244834921603689 170 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 512278833875915464441390953535 4710128697246244834921603689 13831528533539183471396136600229 127173474825648610542883299603 170 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 13831528533539183471396136600229 127173474825648610542883299603 3361061434707831675712061721723551 30903154382632612361920641803529 157 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4440 : Basin 41494587127417663906980577953775 381520424476945831628649898809 := by
  have cell0 := extend 3361061434707831675712061721723551 30903154382632612361920641803529 7350641357802741940351449319385900117 67585198634817523235520443624317923 157 (by decide) (by decide) (by decide +kernel) block_4428
  have cell1 := extend 7350641357802741940351449319385900117 67585198634817523235520443624317923 90748658833825520813396000463029957 834385168331080533771857328695283 162 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 90748658833825520813396000463029957 834385168331080533771857328695283 816737929813914697141909072892050669 7509466514979724803946715958257547 195 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 816737929813914697141909072892050669 7509466514979724803946715958257547 10083184323466308140970251960469469 92709463147897837085761925410587 162 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 10083184323466308140970251960469469 92709463147897837085761925410587 2108143359000406197021454981 19383245667680019896796723 157 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2108143359000406197021454981 19383245667680019896796723 4610509537054360844521976600119 42391158275216203514294433201 145 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 4610509537054360844521976600119 42391158275216203514294433201 41494585984604975052526436239343 381520424476945831628649898809 162 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 41494585984604975052526436239343 381520424476945831628649898809 13831528762278809985394576638629 127173474825648610542883299603 116 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 13831528762278809985394576638629 127173474825648610542883299603 41494586589067884859841023592431 381520424476945831628649898809 162 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 41494586589067884859841023592431 381520424476945831628649898809 56919872168750493216343413767 523347633027360537213511521 116 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 56919872168750493216343413767 523347633027360537213511521 1536836553278629799710917385405 14130386091738734504764811067 145 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1536836553278629799710917385405 14130386091738734504764811067 41494587127417663906980577953775 381520424476945831628649898809 238 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4452 : Basin 373451288831346526169513253570407 3433683820292512484657849089281 := by
  have cell0 := extend 41494587127417663906980577953775 381520424476945831628649898809 10083184679820510156891370078357469 92709463147897837085761925410587 197 (by decide) (by decide) (by decide +kernel) block_4440
  have cell1 := extend 10083184679820510156891370078357469 92709463147897837085761925410587 198467324102734187999329393316999812343 1824800363140073127359051977856583921 151 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 198467324102734187999329393316999812343 1824800363140073127359051977856583921 272245986664638784057412060840432719 2503155504993241601315571986085849 143 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 272245986664638784057412060840432719 2503155504993241601315571986085849 1786205918712193108722053656807333690543 16423203268260658146231467800709255289 161 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1786205918712193108722053656807333690543 16423203268260658146231467800709255289 3906432344479631750021233686539972828703493 35917545547686059365808220080151141317043 286 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 3906432344479631750021233686539972828703493 35917545547686059365808220080151141317043 7350641642421127248120886192489931861 67585198634817523235520443624317923 195 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 7350641642421127248120886192489931861 67585198634817523235520443624317923 1120353855462591474525048541517365 10301051460877537453973547267843 197 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1120353855462591474525048541517365 10301051460877537453973547267843 4610509697614821262089913865783 42391158275216203514294433201 135 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 4610509697614821262089913865783 42391158275216203514294433201 76890307961000711282296818882439075432257429871 706965049015104706497203195837614914543357369 197 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 76890307961000711282296818882439075432257429871 706965049015104706497203195837614914543357369 8543367555948445238601569646151211262358717367 78551672112789411833022577315290546060373041 197 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 8543367555948445238601569646151211262358717367 78551672112789411833022577315290546060373041 124483762137831628980084968052685 1144561273430837494885949696427 260 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 124483762137831628980084968052685 1144561273430837494885949696427 373451288831346526169513253570407 3433683820292512484657849089281 145 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4464 : Basin 4610509842827590610331504186935 42391158275216203514294433201 := by
  have cell0 := extend 373451288831346526169513253570407 3433683820292512484657849089281 816737968824061654364939503222045933 7509466514979724803946715958257547 169 (by decide) (by decide) (by decide +kernel) block_4452
  have cell1 := extend 816737968824061654364939503222045933 7509466514979724803946715958257547 6324430372149123770417190799 58149737003040059690390169 143 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 6324430372149123770417190799 58149737003040059690390169 2450213912203753039327466275634165447 22528399544939174411840147874772641 186 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2450213912203753039327466275634165447 22528399544939174411840147874772641 13831529264030248790294380593829 127173474825648610542883299603 181 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 13831529264030248790294380593829 127173474825648610542883299603 373451293151131266374521212798823 3433683820292512484657849089281 181 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 373451293151131266374521212798823 3433683820292512484657849089281 170759622409209583236086758421 1570042899082081611640534563 162 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 170759622409209583236086758421 1570042899082081611640534563 1302144147185997548213116827118044663156311 11972515182562019788602740026717047105681 219 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1302144147185997548213116827118044663156311 11972515182562019788602740026717047105681 105473675924337431280871450084043709859694983 969773729787523602876821942164080815560161 210 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 105473675924337431280871450084043709859694983 969773729787523602876821942164080815560161 48227561009893599504730500326438284011125 443426488243037769948249630619149892803 203 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 48227561009893599504730500326438284011125 443426488243037769948249630619149892803 373451294246720290400278902376295 3433683820292512484657849089281 224 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 373451294246720290400278902376295 3433683820292512484657849089281 10083185022032700296143797545355229 92709463147897837085761925410587 162 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 10083185022032700296143797545355229 92709463147897837085761925410587 4610509842827590610331504186935 42391158275216203514294433201 202 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4476 : Basin 512279569957834014356614411327 4710128697246244834921603689 := by
  have cell0 := extend 4610509842827590610331504186935 42391158275216203514294433201 234238167397150976299763101 2153693963075557766310747 195 (by decide) (by decide) (by decide +kernel) block_4464
  have cell1 := extend 234238167397150976299763101 2153693963075557766310747 2108143580361335081536074373 19383245667680019896796723 118 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2108143580361335081536074373 19383245667680019896796723 1536836762759855500756585536701 14130386091738734504764811067 111 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1536836762759855500756585536701 14130386091738734504764811067 702714575978429223737495767 6461081889226673298932241 121 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 702714575978429223737495767 6461081889226673298932241 1120354011398305578861411540637237 10301051460877537453973547267843 130 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1120354011398305578861411540637237 10301051460877537453973547267843 18973293698991541630588798637 174449211009120179071170507 186 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 18973293698991541630588798637 174449211009120179071170507 963943227533494336291631 8862938119652501095929 111 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 963943227533494336291631 8862938119652501095929 16324469999870687767 150094635296999121 135 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 16324469999870687767 150094635296999121 48973445183984152133 450283905890997363 77 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 48973445183984152133 450283905890997363 2108146277463639491040785029 19383245667680019896796723 118 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2108146277463639491040785029 19383245667680019896796723 78079495173976291095871967 717897987691852588770249 111 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 78079495173976291095871967 717897987691852588770249 512279569957834014356614411327 4710128697246244834921603689 170 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4488 : Basin 5441518738835772253 50031545098999707 := by
  have cell0 := extend 512279569957834014356614411327 4710128697246244834921603689 13831548407750984319107169960613 127173474825648610542883299603 170 (by decide) (by decide) (by decide +kernel) block_4476
  have cell1 := extend 13831548407750984319107169960613 127173474825648610542883299603 3361066264141299281705842828296863 30903154382632612361920641803529 157 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 3361066264141299281705842828296863 30903154382632612361920641803529 7350651919773735594659848599461733461 67585198634817523235520443624317923 157 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 7350651919773735594659848599461733461 67585198634817523235520443624317923 90748789228529146175228090340509381 834385168331080533771857328695283 162 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 90748789228529146175228090340509381 834385168331080533771857328695283 816739103366247325398397881789365485 7509466514979724803946715958257547 195 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 816739103366247325398397881789365485 7509466514979724803946715958257547 2488108964964535 22876792454961 162 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2488108964964535 22876792454961 67179010773519181 617673396283947 67 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 67179010773519181 617673396283947 16324505665279113751 150094635296999121 86 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 16324505665279113751 150094635296999121 604611646717486517 5559060566555523 97 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 604611646717486517 5559060566555523 35701716152876860981885 328256967394537077627 105 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 35701716152876860981885 328256967394537077627 3413055630863 31381059609 69 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3413055630863 31381059609 5441518738835772253 50031545098999707 69 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4500 : Basin 221 2 := by
  have cell0 := extend 5441518738835772253 50031545098999707 26026799165117393356543477 239299329230617529590083 86 (by decide) (by decide) (by decide +kernel) block_4488
  have cell1 := extend 26026799165117393356543477 239299329230617529590083 5358707810064571016584126189998774941197 49269609804781974438694403402127765867 159 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 5358707810064571016584126189998774941197 49269609804781974438694403402127765867 19267069 177147 135 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 19267069 177147 14046070133 129140163 31 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 14046070133 129140163 713671 6561 27 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 713671 6561 979 9 20 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 979 9 109 1 4 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 109 1 219 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 219 2 2957 27 13 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2957 27 329 3 5 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 329 3 110 1 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 110 1 221 2 1 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4512 : Basin 58941071 531441 := by
  have cell0 := extend 221 2 332 3 2 (by decide) (by decide) (by decide +kernel) block_4500
  have cell1 := extend 332 3 997 9 4 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 997 9 2993 27 5 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2993 27 26941 243 8 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 26941 243 242501 2187 15 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 242501 2187 8983 81 18 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 8983 81 530447495 4782969 27 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 530447495 4782969 845707983054917 7625597484987 78 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 845707983054917 7625597484987 242549 2187 59 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 242549 2187 22834383334913479 205891132094649 53 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 22834383334913479 205891132094649 26540022705258340719306301 239299329230617529590083 97 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 26540022705258340719306301 239299329230617529590083 58941071 531441 105 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4524 : Basin 335 3 := by
  have cell0 := extend 58941071 531441 530486023 4782969 26 (by decide) (by decide) (by decide +kernel) block_4512
  have cell1 := extend 530486023 4782969 4774505279 43046721 43 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 4774505279 43046721 6549463 59049 51 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 6549463 59049 727775 6561 23 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 727775 6561 26957 243 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 26957 243 242645 2187 15 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 242645 2187 19657573 177147 18 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 19657573 177147 80903 729 23 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 80903 729 2184445 19683 21 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2184445 19683 111 1 16 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 111 1 223 2 1 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 223 2 335 3 4 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4536 : Basin 59899375 531441 := by
  have cell0 := extend 335 3 112 1 2 (by decide) (by decide) (by decide +kernel) block_4524
  have cell1 := extend 112 1 225 2 1 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 225 2 338 3 2 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 338 3 9127 81 10 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 9127 81 19960997 177147 24 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 19960997 177147 14551681501 129140163 86 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 14551681501 129140163 43657141655 387420489 34 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 43657141655 387420489 50741964952227865901 450283905890997363 78 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 50741964952227865901 450283905890997363 2578055982494383 22876792454961 86 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 2578055982494383 22876792454961 69609710550603893 617673396283947 50 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 69609710550603893 617673396283947 539028839 4782969 56 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 539028839 4782969 59899375 531441 32 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4548 : Basin 1015 9 := by
  have cell0 := extend 59899375 531441 27389 243 23 (by decide) (by decide) (by decide +kernel) block_4536
  have cell1 := extend 27389 243 2218717 19683 21 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2218717 19683 82183 729 26 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 82183 729 19972741 177147 24 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 19972741 177147 246581 2187 23 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 246581 2187 59922703 531441 23 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 59922703 531441 739807 6561 24 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 739807 6561 2219549 19683 16 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2219549 19683 19976197 177147 21 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 19976197 177147 6658903 59049 23 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 6658903 59049 19977221 177147 21 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 19977221 177147 1015 9 23 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4560 : Basin 9199 81 := by
  have cell0 := extend 1015 9 3049 27 7 (by decide) (by decide) (by decide +kernel) block_4548
  have cell1 := extend 3049 27 113 1 5 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 113 1 227 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 227 2 3065 27 16 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3065 27 82759 729 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 82759 729 43983197111 387420489 34 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 43983197111 387420489 51120926644841779853 450283905890997363 78 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 51120926644841779853 450283905890997363 2597309231115727 22876792454961 86 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2597309231115727 22876792454961 70129548263380181 617673396283947 50 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 70129548263380181 617673396283947 248309 2187 56 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 248309 2187 2235293 19683 16 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 2235293 19683 9199 81 15 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4572 : Basin 1630952357 14348907 := by
  have cell0 := extend 9199 81 248389 2187 16 (by decide) (by decide) (by decide +kernel) block_4560
  have cell1 := extend 248389 2187 6707143 59049 31 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 6707143 59049 4889714095 43046721 53 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 4889714095 43046721 745295 6561 31 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 745295 6561 27613 243 16 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 27613 243 745615 6561 13 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 745615 6561 14676515021 129140163 29 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 14676515021 129140163 132092829493 1162261467 40 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 132092829493 1162261467 6711047 59049 32 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6711047 59049 14677326029 129140163 40 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 14677326029 129140163 181202365 1594323 40 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 181202365 1594323 1630952357 14348907 27 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4584 : Basin 3121 27 := by
  have cell0 := extend 1630952357 14348907 341 3 26 (by decide) (by decide) (by decide +kernel) block_4572
  have cell1 := extend 341 3 114 1 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 114 1 229 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 229 2 344 3 2 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 344 3 3097 27 10 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 3097 27 1033 9 5 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1033 9 27901 243 10 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 27901 243 44494698023 387420489 29 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 44494698023 387420489 3101 27 34 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 3101 27 115 1 5 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 115 1 231 2 1 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 231 2 3121 27 5 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4596 : Basin 9527 81 := by
  have cell0 := extend 3121 27 28097 243 13 (by decide) (by decide) (by decide +kernel) block_4584
  have cell1 := extend 28097 243 347 3 8 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 347 3 116 1 2 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 116 1 233 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 233 2 350 3 2 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 350 3 1051 9 5 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1051 9 117 1 4 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 117 1 235 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 235 2 187344685 1594323 27 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 187344685 1594323 5058568639 43046721 39 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 5058568639 43046721 3173 27 29 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3173 27 9527 81 8 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4608 : Basin 3727966276879 31381059609 := by
  have cell0 := extend 9527 81 353 3 7 (by decide) (by decide) (by decide +kernel) block_4596
  have cell1 := extend 353 3 118 1 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 118 1 237 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 237 2 356 3 2 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 356 3 1069 9 4 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1069 9 63123703 531441 23 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 63123703 531441 189379301 1594323 34 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 189379301 1594323 7014655 59049 23 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 7014655 59049 5113761319 43046721 29 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 5113761319 43046721 189399781 1594323 32 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 189399781 1594323 138072669725 1162261467 50 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 138072669725 1162261467 3727966276879 31381059609 96 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4620 : Basin 9623 81 := by
  have cell0 := extend 3727966276879 31381059609 100655123030165 847288609443 78 (by decide) (by decide) (by decide +kernel) block_4608
  have cell1 := extend 100655123030165 847288609443 116987596564772779642487 984770902183611232881 91 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 116987596564772779642487 984770902183611232881 2717689395556279 22876792454961 102 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 2717689395556279 22876792454961 11183932385069 94143178827 62 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 11183932385069 94143178827 33551931372935 282429536481 96 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 33551931372935 282429536481 414222203479 3486784401 62 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 414222203479 3486784401 11184016271149 94143178827 42 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 11184016271149 94143178827 1242683387653 10460353203 50 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 1242683387653 10460353203 5113957927 43046721 54 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 5113957927 43046721 24459920912526703 205891132094649 61 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 24459920912526703 205891132094649 3728133000463 31381059609 48 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 3728133000463 31381059609 9623 81 56 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4632 : Basin 264005 2187 := by
  have cell0 := extend 9623 81 3209 27 10 (by decide) (by decide) (by decide +kernel) block_4620
  have cell1 := extend 3209 27 86663 729 12 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 86663 729 9631 81 12 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 9631 81 119 1 10 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 119 1 239 2 1 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 239 2 359 3 4 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 359 3 120 1 2 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 120 1 241 2 1 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 241 2 362 3 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 362 3 2375197 19683 27 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2375197 19683 9775 81 21 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 9775 81 264005 2187 12 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4644 : Basin 7178519 59049 := by
  have cell0 := extend 264005 2187 2376301 19683 16 (by decide) (by decide) (by decide +kernel) block_4632
  have cell1 := extend 2376301 19683 29341 243 16 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 29341 243 1087 9 8 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1087 9 3265 27 5 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3265 27 88163 729 13 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 88163 729 121 1 10 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 121 1 243 2 1 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 243 2 3281 27 5 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 3281 27 29533 243 21 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 29533 243 265861 2187 12 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 265861 2187 9847 81 13 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 9847 81 7178519 59049 73 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4656 : Basin 3313 27 := by
  have cell0 := extend 7178519 59049 21536581 177147 23 (by decide) (by decide) (by decide +kernel) block_4644
  have cell1 := extend 21536581 177147 25031602801082119 205891132094649 67 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 25031602801082119 205891132094649 1271784579725 10460353203 73 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1271784579725 10460353203 34339257394399 282429536481 39 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 34339257394399 282429536481 265909 2187 45 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 265909 2187 29549 243 21 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 29549 243 266005 2187 12 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 266005 2187 365 3 13 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 365 3 122 1 2 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 122 1 245 2 1 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 245 2 368 3 2 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 368 3 3313 27 5 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4668 : Basin 47565024403 387420489 := by
  have cell0 := extend 3313 27 29825 243 8 (by decide) (by decide) (by decide +kernel) block_4656
  have cell1 := extend 29825 243 21742873 177147 23 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 21742873 177147 15850562609 129140163 43 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 15850562609 129140163 427973579051 3486784401 39 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 427973579051 3486784401 103997915253713 847288609443 43 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 103997915253713 847288609443 2807960891719435 22876792454961 67 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2807960891719435 22876792454961 18423114973454924011 150094635296999121 91 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 18423114973454924011 150094635296999121 195694049 1594323 67 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 195694049 1594323 47557061779 387420489 35 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 47557061779 387420489 65236811 531441 47 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 65236811 531441 195726817 1594323 37 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 195726817 1594323 47565024403 387420489 35 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4680 : Basin 1762026101 14348907 := by
  have cell0 := extend 47565024403 387420489 1105 9 47 (by decide) (by decide) (by decide +kernel) block_4668
  have cell1 := extend 1105 9 2416669 19683 24 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2416669 19683 65251087 531441 29 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 65251087 531441 587276167 4782969 24 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 587276167 4782969 29837 243 29 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 29837 243 587290663 4782969 45 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 587290663 4782969 34679603215295 282429536481 43 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 34679603215295 282429536481 55290708024516291437 450283905890997363 94 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 55290708024516291437 450283905890997363 805631 6561 73 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 805631 6561 21752549 177147 21 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 21752549 177147 195777037 1594323 27 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 195777037 1594323 1762026101 14348907 54 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4692 : Basin 47576687191 387420489 := by
  have cell0 := extend 1762026101 14348907 65261743 531441 39 (by decide) (by decide) (by decide +kernel) block_4680
  have cell1 := extend 65261743 531441 75851209388327605 617673396283947 94 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 75851209388327605 617673396283947 3853640752519 31381059609 140 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3853640752519 31381059609 227553925255923743 1853020188851841 59 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 227553925255923743 1853020188851841 104048434535741 847288609443 94 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 104048434535741 847288609443 18431877160582156751 150094635296999121 102 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 18431877160582156751 150094635296999121 428183237903 3486784401 100 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 428183237903 3486784401 25283825116381415 205891132094649 64 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 25283825116381415 205891132094649 312146201188279 2541865828329 73 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 312146201188279 2541865828329 1762075253 14348907 132 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1762075253 14348907 8427986789204045 68630377364883 50 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 8427986789204045 68630377364883 47576687191 387420489 61 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4704 : Basin 2048193593450350871 16677181699666569 := by
  have cell0 := extend 47576687191 387420489 5286356831 43046721 61 (by decide) (by decide) (by decide +kernel) block_4692
  have cell1 := extend 5286356831 43046721 142732683013 1162261467 45 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 142732683013 1162261467 3853790829959 31381059609 67 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 3853790829959 31381059609 104052419517757 847288609443 46 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 104052419517757 847288609443 195793421 1594323 58 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 195793421 1594323 1762173557 14348907 54 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 1762173557 14348907 587413031 4782969 39 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 587413031 4782969 15860217373 129140163 45 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 15860217373 129140163 6144573530446256965 50031545098999707 97 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 6144573530446256965 50031545098999707 2809590602257775 22876792454961 107 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2809590602257775 22876792454961 1088493460276251522546599 8862938119652501095929 107 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 1088493460276251522546599 8862938119652501095929 2048193593450350871 16677181699666569 119 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4716 : Basin 682733419746531421 5559060566555523 := by
  have cell0 := extend 2048193593450350871 16677181699666569 75859032160305845 617673396283947 73 (by decide) (by decide) (by decide +kernel) block_4704
  have cell1 := extend 75859032160305845 617673396283947 15618702541901399818931595136205 127173474825648610542883299603 132 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 15618702541901399818931595136205 127173474825648610542883299603 55301236369008309613 450283905890997363 118 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 55301236369008309613 450283905890997363 1493133944913177780863 12157665459056928801 107 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1493133944913177780863 12157665459056928801 2048195242717792535 16677181699666569 116 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2048195242717792535 16677181699666569 55301280349473420653 450283905890997363 85 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 55301280349473420653 450283905890997363 1493134639804526535295 12157665459056928801 100 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1493134639804526535295 12157665459056928801 8428788986642509 68630377364883 132 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 8428788986642509 68630377364883 227577440078301215 1853020188851841 102 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 227577440078301215 1853020188851841 362832300001663083626125 2954312706550833698643 102 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 362832300001663083626125 2954312706550833698643 6144598578695527237 50031545098999707 97 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 6144598578695527237 50031545098999707 682733419746531421 5559060566555523 107 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4728 : Basin 578472501118032967781252810039 4710128697246244834921603689 := by
  have cell0 := extend 682733419746531421 5559060566555523 6144602976742038341 50031545098999707 73 (by decide) (by decide) (by decide +kernel) block_4716
  have cell1 := extend 6144602976742038341 50031545098999707 264505015773069016655077253 2153693963075557766310747 115 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 264505015773069016655077253 2153693963075557766310747 9796482492677187508279519 79766443076872509863361 108 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 9796482492677187508279519 79766443076872509863361 64274721899626973301396728639 523347633027360537213511521 165 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 64274721899626973301396728639 523347633027360537213511521 1735417493651111520572534280101 14130386091738734504764811067 165 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1735417493651111520572534280101 14130386091738734504764811067 421706451089446361019475896048031 3433683820292512484657849089281 154 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 421706451089446361019475896048031 3433683820292512484657849089281 922272008544708449745740076404105557 7509466514979724803946715958257547 154 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 922272008544708449745740076404105557 7509466514979724803946715958257547 11386074191504309943672140940358597 92709463147897837085761925410587 159 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 11386074191504309943672140940358597 92709463147897837085761925410587 102474667762224415720717402053825005 834385168331080533771857328695283 192 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 102474667762224415720717402053825005 834385168331080533771857328695283 1265119355686190722287686037556445 10301051460877537453973547267843 159 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1265119355686190722287686037556445 10301051460877537453973547267843 264505029608127071937240965 2153693963075557766310747 154 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 264505029608127071937240965 2153693963075557766310747 578472501118032967781252810039 4710128697246244834921603689 142 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4740 : Basin 922272044122006613216919685542109525 7509466514979724803946715958257547 := by
  have cell0 := extend 578472501118032967781252810039 4710128697246244834921603689 5206252528951762641509856145135 42391158275216203514294433201 159 (by decide) (by decide) (by decide +kernel) block_4728
  have cell1 := extend 5206252528951762641509856145135 42391158275216203514294433201 1735417522243564834822339284901 14130386091738734504764811067 113 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 1735417522243564834822339284901 14130386091738734504764811067 5206252604509626367424179564271 42391158275216203514294433201 159 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 5206252604509626367424179564271 42391158275216203514294433201 7141635983886871679401022215 58149737003040059690390169 113 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 7141635983886871679401022215 58149737003040059690390169 192824172155241345702533251517 1570042899082081611640534563 142 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 192824172155241345702533251517 1570042899082081611640534563 5206252671803348748316623859439 42391158275216203514294433201 235 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 5206252671803348748316623859439 42391158275216203514294433201 1265119400230465974277825802292445 10301051460877537453973547267843 194 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1265119400230465974277825802292445 10301051460877537453973547267843 24901345160964647594365014774608413687 202755595904452569706561330872953769 148 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 24901345160964647594365014774608413687 202755595904452569706561330872953769 34158223844908207533169430252493647 278128389443693511257285776231761 140 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 34158223844908207533169430252493647 278128389443693511257285776231761 224112106672130005440296272590767645615 1824800363140073127359051977856583921 157 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 224112106672130005440296272590767645615 1824800363140073127359051977856583921 490133177323956499553690740543800596895749 3990838394187339929534246675572349035227 283 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 490133177323956499553690740543800596895749 3990838394187339929534246675572349035227 922272044122006613216919685542109525 7509466514979724803946715958257547 192 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4752 : Basin 21424908689530377986585131285 174449211009120179071170507 := by
  have cell0 := extend 922272044122006613216919685542109525 7509466514979724803946715958257547 140568822516479734834120461300533 1144561273430837494885949696427 194 (by decide) (by decide) (by decide +kernel) block_4740
  have cell1 := extend 140568822516479734834120461300533 1144561273430837494885949696427 578472521188090519977244968247 4710128697246244834921603689 132 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 578472521188090519977244968247 4710128697246244834921603689 9647291344843450724043904374907725929309849711 78551672112789411833022577315290546060373041 194 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 9647291344843450724043904374907725929309849711 78551672112789411833022577315290546060373041 1071921261128929189687063096280328241159025335 8727963568087712425891397479476727340041449 194 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 1071921261128929189687063096280328241159025335 8727963568087712425891397479476727340041449 15618758109857375902342775852237 127173474825648610542883299603 257 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 15618758109857375902342775852237 127173474825648610542883299603 46856274631803582610685621233255 381520424476945831628649898809 142 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 46856274631803582610685621233255 381520424476945831628649898809 102474672638492785373596205845074413 834385168331080533771857328695283 165 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 102474672638492785373596205845074413 834385168331080533771857328695283 793515125717869363230826127 6461081889226673298932241 140 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 793515125717869363230826127 6461081889226673298932241 307424018631924365649869588281226695 2503155504993241601315571986085849 183 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 307424018631924365649869588281226695 2503155504993241601315571986085849 1735417584962494685434814779301 14130386091738734504764811067 178 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 1735417584962494685434814779301 14130386091738734504764811067 46856275171776675136311616136807 381520424476945831628649898809 178 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 46856275171776675136311616136807 381520424476945831628649898809 21424908689530377986585131285 174449211009120179071170507 159 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4764 : Basin 2380545699971629379609631661 19383245667680019896796723 := by
  have cell0 := extend 21424908689530377986585131285 174449211009120179071170507 163377729819583870460318446631856913997143 1330279464729113309844748891857449678409 216 (by decide) (by decide) (by decide +kernel) block_4752
  have cell1 := extend 163377729819583870460318446631856913997143 1330279464729113309844748891857449678409 13233596115670247241736917563115671551772807 107752636643058178097424660240453423951129 207 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 13233596115670247241736917563115671551772807 107752636643058178097424660240453423951129 6051027030730558343042380809030760727413 49269609804781974438694403402127765867 200 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 6051027030730558343042380809030760727413 49269609804781974438694403402127765867 46856275308725303139531327333991 381520424476945831628649898809 221 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 46856275308725303139531327333991 381520424476945831628649898809 1265119443006989741684379235667165 10301051460877537453973547267843 159 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1265119443006989741684379235667165 10301051460877537453973547267843 578472539339686688507443758391 4710128697246244834921603689 199 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 578472539339686688507443758391 4710128697246244834921603689 29389449783874571738532509 239299329230617529590083 192 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 29389449783874571738532509 239299329230617529590083 264505057278243182501568389 2153693963075557766310747 115 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 264505057278243182501568389 2153693963075557766310747 192824198340394558333241770429 1570042899082081611640534563 108 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 192824198340394558333241770429 1570042899082081611640534563 88168358574995752070373335 717897987691852588770249 118 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 88168358574995752070373335 717897987691852588770249 140568842008443997876165836190517 1144561273430837494885949696427 127 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 140568842008443997876165836190517 1144561273430837494885949696427 2380545699971629379609631661 19383245667680019896796723 183 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4776 : Basin 312178642458551 2541865828329 := by
  have cell0 := extend 2380545699971629379609631661 19383245667680019896796723 120944256771854280518191 984770902183611232881 108 (by decide) (by decide) (by decide +kernel) block_4764
  have cell1 := extend 120944256771854280518191 984770902183611232881 2048202458262849815 16677181699666569 132 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2048202458262849815 16677181699666569 6144611772835060549 50031545098999707 73 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 6144611772835060549 50031545098999707 264505394416031233689657221 2153693963075557766310747 115 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 264505394416031233689657221 2153693963075557766310747 9796496516490602954004703 79766443076872509863361 108 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 9796496516490602954004703 79766443076872509863361 64274813909866792040799660863 523347633027360537213511521 165 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 64274813909866792040799660863 523347633027360537213511521 1735419977927586626536413450149 14130386091738734504764811067 165 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1735419977927586626536413450149 14130386091738734504764811067 421707054768629811768698534369695 3433683820292512484657849089281 154 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 421707054768629811768698534369695 3433683820292512484657849089281 922273328791082656534289986413584725 7509466514979724803946715958257547 154 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 922273328791082656534289986413584725 7509466514979724803946715958257547 11386090490842263113901152175043525 92709463147897837085761925410587 159 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 11386090490842263113901152175043525 92709463147897837085761925410587 102474814456265994252778503165989357 834385168331080533771857328695283 192 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 102474814456265994252778503165989357 834385168331080533771857328695283 312178642458551 2541865828329 159 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4788 : Basin 3317 27 := by
  have cell0 := extend 312178642458551 2541865828329 8428831936315469 68630377364883 64 (by decide) (by decide) (by decide +kernel) block_4776
  have cell1 := extend 8428831936315469 68630377364883 2048206916438903063 16677181699666569 83 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2048206916438903063 16677181699666569 75859556146315957 617673396283947 94 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 75859556146315957 617673396283947 4479431309115810899837 36472996377170786403 100 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 4479431309115810899837 36472996377170786403 428230063375 3486784401 66 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 428230063375 3486784401 682737745114142813 5559060566555523 66 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 682737745114142813 5559060566555523 3265536435554196358574837 26588814358957503287787 81 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 3265536435554196358574837 26588814358957503287787 2417405 19683 111 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2417405 19683 1762335349 14348907 27 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 1762335349 14348907 89543 729 24 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 89543 729 806015 6561 16 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 806015 6561 3317 27 20 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4800 : Basin 47622420031 387420489 := by
  have cell0 := extend 3317 27 29861 243 8 (by decide) (by decide) (by decide +kernel) block_4788
  have cell1 := extend 29861 243 21769117 177147 23 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 21769117 177147 15869694485 129140163 43 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 15869694485 129140163 428490139703 3486784401 39 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 428490139703 3486784401 104123439492149 847288609443 43 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 104123439492149 847288609443 2811350046157207 22876792454961 67 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2811350046157207 22876792454961 18445351215721146103 150094635296999121 91 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 18445351215721146103 150094635296999121 195930245 1594323 67 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 195930245 1594323 47614457407 387420489 35 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 47614457407 387420489 65315543 531441 47 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 65315543 531441 195963013 1594323 37 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 195963013 1594323 47622420031 387420489 35 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4812 : Basin 3337 27 := by
  have cell0 := extend 47622420031 387420489 1285872449701 10460353203 47 (by decide) (by decide) (by decide +kernel) block_4800
  have cell1 := extend 1285872449701 10460353203 806567 6561 37 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 806567 6561 9959 81 16 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 9959 81 268909 2187 13 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 268909 2187 2420309 19683 18 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 2420309 19683 806855 6561 16 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 806855 6561 2420821 19683 20 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 2420821 19683 123 1 16 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 123 1 247 2 1 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 247 2 21881113 177147 18 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 21881113 177147 30017 243 23 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 30017 243 3337 27 8 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4824 : Basin 126 1 := by
  have cell0 := extend 3337 27 371 3 5 (by decide) (by decide) (by decide +kernel) block_4812
  have cell1 := extend 371 3 124 1 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 124 1 249 2 1 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 249 2 374 3 2 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 374 3 90895 729 10 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 90895 729 10103 81 13 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 10103 81 1123 9 7 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 1123 9 125 1 4 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 125 1 251 2 1 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 251 2 3389 27 8 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 3389 27 377 3 5 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 377 3 126 1 2 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4836 : Basin 7497559 59049 := by
  have cell0 := extend 126 1 253 2 1 (by decide) (by decide) (by decide +kernel) block_4824
  have cell1 := extend 253 2 380 3 2 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 380 3 1141 9 4 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 1141 9 3425 27 5 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 3425 27 832303 6561 26 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 832303 6561 22474229 177147 21 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 22474229 177147 10279 81 18 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 10279 81 30845 243 10 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 30845 243 92551 729 10 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 92551 729 832991 6561 20 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 832991 6561 277685 2187 18 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 277685 2187 7497559 59049 26 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4848 : Basin 202443821 1594323 := by
  have cell0 := extend 7497559 59049 22493189 177147 23 (by decide) (by decide) (by decide +kernel) block_4836
  have cell1 := extend 22493189 177147 202439725 1594323 35 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 202439725 1594323 67480591 531441 29 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 67480591 531441 147580423205 1162261467 46 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 147580423205 1162261467 1821986197 14348907 40 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 1821986197 14348907 2117628484307029367 16677181699666569 64 (by decide) (by decide) (by decide +kernel) cell4
  have cell6 := extend 2117628484307029367 16677181699666569 7383720293060915729273302375 58149737003040059690390169 96 (by decide) (by decide) (by decide +kernel) cell5
  have cell7 := extend 7383720293060915729273302375 58149737003040059690390169 2085381759166877423978054049908805300103 16423203268260658146231467800709255289 134 (by decide) (by decide) (by decide +kernel) cell6
  have cell8 := extend 2085381759166877423978054049908805300103 16423203268260658146231467800709255289 4631261657953797834653 36472996377170786403 124 (by decide) (by decide) (by decide +kernel) cell7
  have cell9 := extend 4631261657953797834653 36472996377170786403 2904846203502799 22876792454961 81 (by decide) (by decide) (by decide +kernel) cell8
  have cell10 := extend 2904846203502799 22876792454961 442744480879 3486784401 64 (by decide) (by decide) (by decide +kernel) cell9
  have cell11 := extend 442744480879 3486784401 202443821 1594323 35 (by decide) (by decide) (by decide +kernel) cell10
  exact cell11

private theorem block_4860 : Basin 128 1 := by
  have cell0 := extend 202443821 1594323 833119 6561 29 (by decide) (by decide) (by decide +kernel) block_4848
  have cell1 := extend 833119 6561 2499613 19683 18 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 2499613 19683 127 1 20 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 127 1 255 2 1 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 255 2 383 3 4 (by decide) (by decide) (by decide +kernel) cell3
  have cell5 := extend 383 3 128 1 2 (by decide) (by decide) (by decide +kernel) cell4
  exact cell5

/-- Every nonnegative real seed below 128 returns to at most four. -/
theorem bounded_return (x : ℝ) (hx : 0 ≤ x) (hi : x < 128) : ∃ t : ℕ, step^[t] x ≤ 4 :=
  block_4860 x hx (by simpa only [Nat.cast_one,one_mul,Nat.cast_ofNat] using hi)

#print axioms bounded_return
/-- For the bounded range, prove the exact orbit alternative in the original statement. -/
theorem bounded_outcome (x : ℝ) (low : -5 ≤ x) (hi : x < 128) :
    Filter.Tendsto (fun n : ℕ => step^[n] x) Filter.atTop (nhds 0) ∨
    ∃ N : ℕ, ∀ m : ℕ, ⌊step^[N+m] x⌋ = floorCycle ⟨m%29,Nat.mod_lt _ (by decide)⟩ := by
  let P (y : ℝ) := Filter.Tendsto (fun n : ℕ => step^[n] y) Filter.atTop (nhds 0) ∨
    ∃ N : ℕ, ∀ m : ℕ, ⌊step^[N+m] y⌋ = floorCycle ⟨m%29,Nat.mod_lt _ (by decide)⟩
  have center (y : ℝ) (hy : -5 ≤ y) (hy' : y < 5) : P y := by
    by_cases h : y < 1/2
    · exact Or.inl (OMA.R_arxiv_2006_11634_R1.central_basins.1 y ⟨hy,h⟩)
    · exact Or.inr (OMA.R_arxiv_2006_11634_R1.central_basins.2 y ⟨le_of_not_gt h,hy'⟩)
  by_cases hx : 0 ≤ x
  · obtain ⟨n,hret⟩ := bounded_return x hx hi
    have pos (j : ℕ) : 0 ≤ step^[j] x := by
      induction j with
      | zero => exact hx
      | succ t ih => rw [Function.iterate_succ_apply',step]; split <;> positivity
    apply OMA.R_arxiv_2006_11634_R1.backward_iterate P OMA.R_arxiv_2006_11634_R1.outcome_back n x
    exact center _ (by linarith [pos n]) (by linarith)
  · exact center x low (by linarith)

#print axioms bounded_outcome

end FractionalBasinChecker
