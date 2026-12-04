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

private theorem block_1968 : Basin 52 1 := by
  have cell0 := extend 103 2 1393 27 5 (by decide) (by decide) (by decide +kernel) block_1956
  have cell1 := extend 1393 27 12545 243 8 (by decide) (by decide) (by decide +kernel) cell0
  have cell2 := extend 12545 243 112969 2187 16 (by decide) (by decide) (by decide +kernel) cell1
  have cell3 := extend 112969 2187 155 3 12 (by decide) (by decide) (by decide +kernel) cell2
  have cell4 := extend 155 3 52 1 2 (by decide) (by decide) (by decide +kernel) cell3
  exact cell4

/-- Every nonnegative real seed below 52 returns to at most four. -/
theorem bounded_return (x : ℝ) (hx : 0 ≤ x) (hi : x < 52) : ∃ t : ℕ, step^[t] x ≤ 4 :=
  block_1968 x hx (by simpa only [Nat.cast_one,one_mul,Nat.cast_ofNat] using hi)

#print axioms bounded_return
end FractionalBasinChecker
