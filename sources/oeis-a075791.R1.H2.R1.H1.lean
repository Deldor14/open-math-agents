import OMAReductions.R_oeis_a075791_R1_H2_R1
import Mathlib
/-!
Aligned norm factors for A075791. Credit @Deldor14.
Apply Mathlib's Real.exists_int_int_abs_mul_sub_le to c/d with
n = floor(sqrt(d)/2). The vector (a,b) satisfies a ≡ bc mod d,
a² < 4d and 10b² < 4d. Its norm is a nonzero multiple of d.
Reduction modulo 5 rules out ±2d and ±3d, and the norm -1 unit
3+√10 switches the sign without changing alignment.
-/
namespace Gap90Lattice

theorem short (d c : ℤ) (hd : 4 ≤ d) :
    ∃ a b : ℤ, 0 < b ∧ d ∣ a-c*b ∧ a^2 < 4*d ∧ 10*b^2 < 4*d := by
  let m := d.toNat.sqrt
  let n := m/2
  have large : 2 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hn : 0 < n := by dsimp [n];omega
  have low : (m:ℤ)^2 ≤ d := by
    have H : (m:ℤ)*m ≤ (d.toNat:ℤ) := by exact_mod_cast Nat.sqrt_le d.toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ d)] at H
    rwa [sq]
  have upp : d < ((m:ℤ)+1)^2 := by
    have H : (d.toNat:ℤ) < ((m:ℤ)+1)*(m+1) := by exact_mod_cast Nat.lt_succ_sqrt d.toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ d)] at H
    rwa [sq]
  have up : d < 4*((n:ℤ)+1)^2 := by
    have h : (m:ℤ)+1 ≤ 2*((n:ℤ)+1) := by dsimp [n];omega
    nlinarith
  obtain ⟨j,b,hb,le,approx⟩ := Real.exists_int_int_abs_mul_sub_le ((c:ℝ)/d) hn
  let a := b*c-j*d
  refine ⟨a,b,hb,⟨-j,by dsimp [a];ring⟩,?_,?_⟩
  · have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have rew : (b:ℝ)*((c:ℝ)/d)-j = (a:ℝ)/d := by
      dsimp [a];push_cast;field_simp
    rw [rew,abs_div,abs_of_pos dp] at approx
    have bound : |a| * ((n:ℤ)+1) ≤ d := by
      have hh := (div_le_div_iff₀ dp (by positivity : 0 < (n:ℝ)+1)).mp approx
      rw [one_mul] at hh
      exact_mod_cast hh
    by_contra! h
    have H := mul_le_mul_of_nonneg_right h (sq_nonneg ((n:ℤ)+1))
    have H2 := mul_lt_mul_of_pos_left up (by omega : 0<d)
    have H3 := pow_le_pow_left₀ (by positivity) bound 2
    rw [mul_pow,sq_abs] at H3
    nlinarith only [H,H2,H3]
  · have h : 2*b ≤ (m:ℤ) := by dsimp [n] at le;omega
    nlinarith


theorem sign (a b d : ℤ) (hd : 4 ≤ d) (h5 : d%5=1 ∨ d%5=4)
    (hb : 0 < b) (ha : a^2 < 4*d) (hb' : 10*b^2 < 4*d)
    (dv : d ∣ a^2-10*b^2) : a^2-10*b^2 = d ∨ a^2-10*b^2 = -d := by
  obtain ⟨k,e⟩ := dv
  have kl : -3 ≤ k := by by_contra! h; nlinarith
  have ku : k ≤ 3 := by by_contra! h; nlinarith
  have ne : a^2 - 10*b^2 ≠ 0 := by
    have ns : ∀ n : ℤ, 10 ≠ n*n := by
      intro n
      rcases le_or_gt n (-4) with h|h
      · nlinarith
      rcases le_or_gt 4 n with u|u <;> nlinarith
    intro h
    have zero : (⟨a,b⟩ : ℤ√10).norm = 0 := by rw [Zsqrtd.norm_def];dsimp;nlinarith
    have hh := congrArg Zsqrtd.im ((Zsqrtd.norm_eq_zero ns _).mp zero)
    change b = 0 at hh
    omega
  have sq5 : a^2%5=0 ∨ a^2%5=1 ∨ a^2%5=4 := by
    rw [sq,Int.mul_emod]
    have l := Int.emod_nonneg a (by decide : (5:ℤ) ≠ 0)
    have h := Int.emod_lt_of_pos a (by decide : (0:ℤ)<5)
    generalize a%5=t at *
    interval_cases t <;> decide
  interval_cases k <;> norm_num at e <;> omega
theorem liftNorm : OMA.R_oeis_a075791_R1_H2_R1.H1 := by
  intro d hd h5 c root
  obtain ⟨a,b,hb,ab,ha,hb'⟩ := short d c hd
  have div : d ∣ a^2-10*b^2 := by
    have h := (Int.modEq_iff_dvd.mpr ab).pow 2
    have hh := (Int.modEq_iff_dvd.mpr root).mul_right (b^2)
    rw [←mul_pow] at hh
    exact (hh.trans h).dvd
  rcases sign a b d hd h5 hb ha hb' div with h|h
  · refine ⟨3*a+10*b,a+3*b,?_,?_⟩
    · linear_combination -h
    · rw [show 3*a+10*b-c*(a+3*b) = (3-c)*(a-c*b)-(c^2-10)*b by ring]
      exact dvd_sub (dvd_mul_of_dvd_right ab _) (dvd_mul_of_dvd_left root _)
  · exact ⟨a,b,h,ab⟩
end Gap90Lattice

theorem OMA.solution : OMA.R_oeis_a075791_R1_H2_R1.H1 := Gap90Lattice.liftNorm
