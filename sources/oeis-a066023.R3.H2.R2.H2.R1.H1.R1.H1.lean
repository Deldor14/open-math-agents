import OMAReductions.R_oeis_a066023_R3_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
OEIS A066023, unit quotient. Credit @Deldor14.
The smaller root x is within 4L⁴ of nL². Write x = (n+1)A+d = nA+B.
Then B² ≡ L and x−nL² ≡ B modulo n. Their difference gives a
multiple of n in which the fourth powers of L cancel. Its sign
distinguishes the two roots and it has size less than 3L³.
-/
namespace SeventhFold

theorem shortRoot (n L x : ℤ) (hl : 15 ≤ L) (hn : 3*L^3 ≤ n)
    (hx : 2*x ≤ n^2) (he : x*(n^2-x)=n^3*L^2-L) :
    n*L^2 ≤ x ∧ x ≤ 2*n*L^2 ∧ x-n*L^2 ≤ 4*L^4 := by
  have hnL : L+1 ≤ n := by nlinarith [show 0 ≤ L*(L^2-1) by
                                         exact mul_nonneg (by omega) (by nlinarith)]
  have hn0 : 0 < n := by omega
  have hn2 : 0 < n^2 := by positivity
  have eq : n^2*(x-n*L^2)=x^2-L := by linear_combination he
  have lo : n*L^2 ≤ x := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (show x-n*L^2 ≤ -1 by omega) hn2.le
    nlinarith only [eq, hh, sq_nonneg x, show L < n^2 by nlinarith]
  have hi : x ≤ 2*n*L^2 := by
    apply le_of_mul_le_mul_left _ hn2
    have h := mul_le_mul_of_nonneg_right hx (show 0 ≤ x from
      le_trans (by positivity) lo)
    nlinarith only [he, hl, h]
  refine ⟨lo, hi, le_of_mul_le_mul_left ?_ hn2⟩
  have h := pow_le_pow_left₀ (show 0 ≤ x from le_trans (by positivity) lo) hi 2
  nlinarith only [eq, h, hl]

theorem lifted (n L x A d : ℤ) (hl : 15 ≤ L) (hn : 3*L^3 ≤ n)
    (hd : d=L+1 ∨ d= -L) (hx : 2*x ≤ n^2)
    (he : x*(n^2-x)=n^3*L^2-L) (ha : x=(n+1)*A+d) :
    L^2-1 ≤ A ∧ A ≤ L^2+2*L ∧
    0 ≤ x-n*L^2-A^2 ∧ x-n*L^2-A^2 < 3*L := by
  obtain ⟨lo,hi,hs⟩ := shortRoot n L x hl hn hx he
  have hL : 0 < L := by omega
  have hnL : L^2+L+1 ≤ n := by
    nlinarith [mul_nonneg (show 0 ≤ L-1 by omega) (sq_nonneg L)]
  have hn0 : 0 < n := by nlinarith
  have a1 : L^2-1 ≤ A := by
    apply le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
    nlinarith only [ha,lo,hnL,show d ≤ L+1 by omega]
  have a2 : A ≤ L^2+2*L := by
    apply le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
    nlinarith only [ha,hs,show -L ≤ d by omega,sq_nonneg L,hl,
      mul_le_mul_of_nonneg_right hn hL.le,show 0 ≤ L^4 by positivity]
  have b1 : 1 ≤ A+d := by nlinarith [show -L ≤ d by omega]
  have b2 : A+d ≤ 2*L^2 := by nlinarith [show d ≤ L+1 by omega]
  have u1 : L ≤ x+n*A := by
    have hna := mul_nonneg hn0.le (show 0 ≤ A by nlinarith)
    nlinarith only [lo,hna,mul_le_mul_of_nonneg_left (show 1 ≤ L^2 by nlinarith) hn0.le,
      hnL,sq_nonneg L]
  have u2 : x+n*A ≤ 4*n*L^2 := by nlinarith only [ha,hi,b1]
  have e : n^2*(x-n*L^2-A^2)=(A+d)*(x+n*A)-L := by
    linear_combination he + (x+n*A)*ha
  refine ⟨a1,a2,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    nlinarith only [e,mul_le_mul_of_nonneg_right b1 (show 0 ≤ x+n*A by omega),u1]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ n^2 by positivity)
    have h := mul_le_mul b2 u2 (show 0 ≤ x+n*A by omega) (by positivity)
    nlinarith only [e,h,hl,mul_le_mul_of_nonneg_left hn (show 0 ≤ n*L by positivity),
      show 0 ≤ n*L^4 by positivity]

theorem cubic (n L x d : ℤ) (hl : 15 ≤ L)
    (hd : d=L+1 ∨ d= -L) (hx : 2*x ≤ n^2)
    (he : x*(n^2-x)=n^3*L^2-L) (hdv : n+1 ∣ x-d) : n < 3*L^3 := by
  by_contra! hn
  obtain ⟨A,hA⟩ := hdv
  have ha : x=(n+1)*A+d := by omega
  obtain ⟨a1,a2,e1,e2⟩ := lifted n L x A d hl hn hd hx he ha
  let W := (A+d)^2+(A+d)-L-(x-n*L^2)
  have hw : n ∣ W := by
    refine ⟨n*(x-n*L^2)-A*(x+A+d)+L^2-A, ?_⟩
    dsimp only [W]
    linear_combination -he - (x+A+d+1)*ha
  have p := mul_le_mul_of_nonneg_right a1 (show 0 ≤ L by omega)
  have q := mul_le_mul_of_nonneg_right a2 (show 0 ≤ L by omega)
  have v := mul_le_mul_of_nonneg_right hl (sq_nonneg L)
  dsimp only [W] at hw
  rcases hd with hd|hd <;> subst d
  · have hpos : 0 < (A+(L+1))^2+(A+(L+1))-L-(x-n*L^2) := by
      nlinarith only [p, v, e2, a1, hl, show 15*L ≤ L^2 by nlinarith]
    have h := Int.le_of_dvd hpos hw
    nlinarith only [h,hn,v,q,e1,a2,hl,show 15*L ≤ L^2 by nlinarith]
  · have hneg : 0 < -((A+ -L)^2+(A+ -L)-L-(x-n*L^2)) := by
      nlinarith only [p, v, e1, a2, hl, show 15*L ≤ L^2 by nlinarith]
    have h := Int.le_of_dvd hneg (dvd_neg.mpr hw)
    nlinarith only [h,hn,v,q,e2,a1,hl,show 15*L ≤ L^2 by nlinarith]
end SeventhFold

theorem OMA.solution : OMA.R_oeis_a066023_R3_H2_R2_H2_R1_H1_R1.H1 := SeventhFold.cubic
