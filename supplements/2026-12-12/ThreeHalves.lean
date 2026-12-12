import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.ChineseRemainder
set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Copied from the first section of Smooth.lean by Deldor14, numeri v8, with reduced imports. -/
namespace SmoothWindow
open Finset Nat
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_sum)

noncomputable def H (n : ℕ) : ℝ := harmonic n
noncomputable def A (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, Λ d * (d:ℝ)⁻¹

theorem hs (n : ℕ) : H n = ∑ d ∈ Icc 1 n, (d:ℝ)⁻¹ := by
  simp only [H,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

theorem log_le_H {n : ℕ} (hn : 0 < n) : Real.log n ≤ H n :=
  (Real.log_le_log (by positivity) (show (n:ℝ) ≤ (↑(n+1 : ℕ):ℝ) by simp)).trans
    (log_add_one_le_harmonic n)

theorem Hpos {n : ℕ} (hn : 0 < n) : 0 < H n := by
  unfold H
  exact_mod_cast harmonic_pos hn.ne'

private theorem logfact (n : ℕ) :
    Real.log n.factorial = ∑ i ∈ range n, Real.log (↑(i+1 : ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by exact_mod_cast (factorial_pos n).ne'),
      ih,sum_range_succ,add_comm]

theorem firstMoment (n : ℕ) (hn : 0 < n) : H n - 2 ≤ A n := by
  have lower : (n:ℝ)*Real.log n - n ≤ Real.log n.factorial := by
    have l := Real.log_nonneg (show (1:ℝ) ≤ (n:ℝ) by exact_mod_cast hn)
    have r := Real.log_nonneg (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
    linarith [Stirling.le_log_factorial_stirling hn.ne']
  have upper : Real.log n.factorial ≤ (n:ℝ) * A n := by
    rw [logfact]
    have divs (i : ℕ) (hi : i ∈ range n) :
        (i+1).divisors = (Icc 1 n).filter (fun d => d ∣ i+1) := by
      ext d
      simp only [Nat.mem_divisors,mem_filter,mem_Icc]
      have h := mem_range.mp hi
      constructor
      · intro hd
        have := Nat.le_of_dvd (show 0 < i+1 by omega) hd.1
        have := Nat.pos_of_dvd_of_pos hd.1 (show 0 < i+1 by omega)
        exact ⟨⟨by omega,by omega⟩,hd.1⟩
      exact fun hd => ⟨hd.2,by omega⟩
    calc
      _ = ∑ i ∈ range n, ∑ d ∈ Icc 1 n, if d ∣ i+1 then Λ d else 0 := by
        apply sum_congr rfl
        intro i hi
        rw [← vonMangoldt_sum,divs i hi,sum_filter]
      _ ≤ _ := by
        rw [sum_comm,A,mul_sum]
        apply sum_le_sum
        intro d hd
        have dp : 0 < d := (mem_Icc.mp hd).1
        rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
        have le : (↑(n/d : ℕ):ℝ) ≤ (n:ℝ) / d := by
          apply (le_div_iff₀ (by positivity)).mpr
          exact_mod_cast Nat.div_mul_le_self n d
        apply (mul_le_mul_of_nonneg_right le (vonMangoldt_nonneg (n:=d))).trans
        rw [div_eq_mul_inv]
        exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by positivity)
  have lh : H n ≤ 1 + Real.log n := harmonic_le_one_add_log n
  nlinarith only [lower,upper,mul_le_mul_of_nonneg_left lh (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem logMoment (n : ℕ) :
    ∑ d ∈ Icc 1 n, Real.log d * (d:ℝ)⁻¹ ≤ ((H n)^2 + H n)/2 := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    have inc : H (n+1) = H n + (↑(n+1 : ℕ):ℝ)⁻¹ := by
      simp only [H,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
    rw [sum_Icc_succ_top (show 1 ≤ n+1 by omega)]
    have hi := log_le_H (show 0 < n+1 by omega)
    rw [inc] at hi ⊢
    have inv : (↑(n+1 : ℕ):ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    have pos : 0 ≤ (↑(n+1 : ℕ):ℝ)⁻¹ := by positivity
    nlinarith only [ih,mul_le_mul_of_nonneg_right hi pos,mul_le_mul_of_nonneg_left inv pos]

end SmoothWindow
#print axioms SmoothWindow.firstMoment
#print axioms SmoothWindow.logMoment



/-! A066868. A two-scale estimate improving the leading constant 65/48
in the lower bound for windows. The first moments are from Smooth.lean. -/
namespace SmoothWindow
open Finset Nat
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_sum)
open scoped Classical
noncomputable section

def W (q : ℕ) : ℝ := Λ q * (q:ℝ)⁻¹
def B (n : ℕ) : ℝ := ∑ q ∈ Icc 1 n, W q * (H n - H q)
def Good (n d : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ d → p ≤ n
def good (n : ℕ) := (Icc 1 (n^2)).filter (Good n)
def mass2 (n : ℕ) : ℝ := ∑ d ∈ good n, (d:ℝ)⁻¹
def U (n d : ℕ) : ℝ := ∑ q ∈ Icc 1 n, if q ∣ d then Λ q else 0
def moment2 (n : ℕ) : ℝ := ∑ q ∈ Icc 1 n, W q * H (n^2/q)

theorem weighted (n : ℕ) : (H n)^2/2 - 5/2 * H n ≤ B n := by
  induction n with
  | zero => simp [B,H,harmonic]
  | succ n ih =>
    let t := (↑(n+1 : ℕ):ℝ)⁻¹
    have inc : H (n+1) = H n + t := by
      simp only [H,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,t]
    have recu : B (n+1) = B n + A n*t := by
      rw [B,sum_Icc_succ_top (show 1 ≤ n+1 by omega),sub_self,mul_zero,add_zero,inc]
      unfold B A
      rw [sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro q _
      unfold W
      ring
    have h : H n - 2 ≤ A n := by
      by_cases hn : n=0
      · simp [hn,H,harmonic,A]
      exact firstMoment n (Nat.pos_of_ne_zero hn)
    have ht : 0 ≤ t := by unfold t; positivity
    have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    rw [inc,recu]
    nlinarith only [ih,mul_le_mul_of_nonneg_right h ht,mul_le_mul_of_nonneg_left ht' ht]

theorem quotient_log (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    2*H n - 2 - H q ≤ H (n^2/q) := by
  have rn : (0:ℝ)<n := by exact_mod_cast hn
  have rq : (0:ℝ)<q := by exact_mod_cast hq
  have h : (n:ℝ)^2/q ≤ ((↑(n^2/q+1 : ℕ)):ℝ) := by
    apply (div_le_iff₀ rq).mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (n^2/q))).le
  have hl := (Real.log_le_log (by positivity) h).trans (log_add_one_le_harmonic (n^2/q))
  rw [Real.log_div (by positivity) rq.ne',Real.log_pow,Nat.cast_ofNat] at hl
  have hh : H n ≤ 1+Real.log n := harmonic_le_one_add_log n
  change _ ≤ H (n^2/q) at hl
  linarith [log_le_H hq]

theorem low_moment (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ H n) :
    3/2*(H n)^2-13/2*H n+4 ≤ moment2 n := by
  have h : A n*(H n-2)+B n ≤ moment2 n := by
    unfold B A moment2
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    have nonneg : 0 ≤ W q := mul_nonneg vonMangoldt_nonneg (by positivity)
    change W q*(H n-2)+W q*(H n-H q) ≤ _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ nonneg
    linarith [quotient_log n q hn (mem_Icc.mp hq).1]
  linarith only [h,weighted n,mul_le_mul_of_nonneg_right (firstMoment n hn) (sub_nonneg.mpr h2)]

private theorem row (N q : ℕ) (hq : 0 < q) :
    (∑ d ∈ Icc 1 N, (if q ∣ d then Λ q else 0) * (d:ℝ)⁻¹) = W q * H (N/q) := by
  have e : (Icc 1 N).filter (fun d => q ∣ d) = (Icc 1 (N/q)).image (fun j => j*q) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hl,dv⟩ := mem_filter.mp hd
      obtain ⟨lo,hi⟩ := mem_Icc.mp hl
      obtain ⟨j,rfl⟩ := dv
      rw [Nat.mul_comm] at hi
      refine mem_image.mpr ⟨j,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hq).mpr hi⟩,Nat.mul_comm _ _⟩
      by_contra! h
      rw [show j=0 by omega,mul_zero] at lo
      omega
    · intro hd
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos lo hq,(Nat.le_div_iff_mul_le hq).mp hi⟩,
        dvd_mul_left _ _⟩
  simp only [ite_mul,zero_mul]
  rw [← sum_filter,e,sum_image,hs,mul_sum]
  · apply sum_congr rfl
    intro j _
    rw [Nat.cast_mul,mul_inv]
    unfold W
    ring
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_right hq he

theorem moment_swap (n : ℕ) :
    moment2 n = ∑ d ∈ Icc 1 (n^2), U n d * (d:ℝ)⁻¹ := by
  unfold U moment2
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun q hq => (row (n^2) q (mem_Icc.mp hq).1).symm)

end
end SmoothWindow
#print axioms SmoothWindow.low_moment
#print axioms SmoothWindow.moment_swap

namespace SmoothWindow
open Finset Nat
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_sum vonMangoldt_apply_prime)
open scoped Classical
noncomputable section

theorem bad_weight (n d : ℕ) (hn : 0<n) (hd : 0<d) :
    U n d + (if Good n d then 0 else Real.log n) ≤ Real.log d := by
  let s := (Icc 1 n).filter (fun q => q ∣ d)
  have sub : s ⊆ d.divisors := by
    intro q hq
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,hd.ne'⟩
  have e : U n d = ∑ q ∈ s, Λ q := by rw [U,← sum_filter]
  rw [e,← vonMangoldt_sum (n:=d)]
  by_cases hg : Good n d
  · rw [if_pos hg,add_zero]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
  rw [if_neg hg]
  unfold Good at hg
  push Not at hg
  obtain ⟨p,hp,pd,gt⟩ := hg
  have np : p ∉ s := fun h => gt.not_ge (mem_Icc.mp (mem_filter.mp h).1).2
  have inc : insert p s ⊆ d.divisors := insert_subset (Nat.mem_divisors.mpr ⟨pd,hd.ne'⟩) sub
  have hl := sum_le_sum_of_subset_of_nonneg (f:=fun i => Λ i) inc (fun _ _ _ => vonMangoldt_nonneg)
  rw [sum_insert np,vonMangoldt_apply_prime hp] at hl
  have hlog := Real.log_le_log (by exact_mod_cast hn : (0:ℝ)<n) (by exact_mod_cast gt.le : (n:ℝ) ≤ p)
  linarith

theorem missing_mass (n : ℕ) (hn : 0<n) :
    moment2 n + Real.log n*(H (n^2)-mass2 n) ≤ ((H (n^2))^2+H (n^2))/2 := by
  have e : H (n^2)-mass2 n = ∑ d ∈ Icc 1 (n^2), if Good n d then 0 else (d:ℝ)⁻¹ := by
    rw [hs,mass2,good,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp
  rw [moment_swap,e,mul_sum,← sum_add_distrib]
  apply le_trans _ (logMoment (n^2))
  apply sum_le_sum
  intro d hd
  have w := mul_le_mul_of_nonneg_right (bad_weight n d hn (mem_Icc.mp hd).1)
    (show (0:ℝ) ≤ (d:ℝ)⁻¹ by positivity)
  by_cases h : Good n d <;> simpa [h,add_mul] using w

theorem three_halves (n : ℕ) (hn : 0<n) :
    3/2*H n-14 ≤ mass2 n := by
  have hp := Hpos hn
  have hn' := pow_pos hn 2
  have h1 : H n ≤ 1 + Real.log n := harmonic_le_one_add_log n
  have h2 : H (n^2) ≤ 1 + 2*H n := by
    have hl : H (n^2) ≤ 1+Real.log (↑(n^2:ℕ):ℝ) := harmonic_le_one_add_log _
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl
    linarith [log_le_H hn]
  have h3 : 2*H n-2 ≤ H (n^2) := by
    have hl := log_le_H hn'
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl
    linarith
  have h4 : 0 ≤ mass2 n := sum_nonneg (fun _ _ => by positivity)
  have h5 : mass2 n ≤ H (n^2) := by
    rw [hs]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  by_cases big : 2 ≤ H n
  · have hh : H (n^2)^2 ≤ (1+2*H n)^2 := pow_le_pow_left₀ (Hpos hn').le h2 2
    have h6 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h5)
    apply le_of_mul_le_mul_left _ hp
    linarith only [hp,h2,h4,h6,hh,low_moment n hn big,missing_mass n hn,
      mul_le_mul_of_nonneg_left h3 hp.le]
  · linarith

def base (n : ℕ) := ∏ d ∈ good n, d
theorem base_pos (n : ℕ) : 0 < base n := by
  apply Finset.prod_pos
  intro d hd
  exact (mem_Icc.mp (mem_filter.mp hd).1).1

theorem support_base {n p : ℕ} (hp : p.Prime) (hd : p ∣ (base n)^2) : p ≤ n := by
  have h := hp.dvd_of_dvd_pow hd
  unfold base at h
  obtain ⟨d,hgood,pd⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
  exact (mem_filter.mp hgood).2 p hp pd
private theorem divide_square {d b : ℕ} (hd : 0 < d) (hb : d ∣ b) :
    (b^2).totient = d * (b^2/d).totient := by
  have sq : d*d ∣ b^2 := by rw [pow_two]; exact Nat.mul_dvd_mul hb hb
  have div : d ∣ b^2 := (dvd_mul_right d d).trans sq
  have rep : d ∣ b^2 / d := by
    obtain ⟨z,hz⟩ := sq
    rw [hz,mul_assoc,Nat.mul_div_cancel_left _ hd]
    exact dvd_mul_right d z
  have h := Nat.totient_gcd_mul_totient_mul d (b^2/d)
  rw [Nat.gcd_eq_left rep,Nat.mul_div_cancel' div,mul_assoc,mul_comm (b^2/d).totient] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hd) h


theorem density2 (n : ℕ) :
    (((base n)^2).totient:ℝ) * mass2 n ≤ (↑((base n)^2 : ℕ):ℝ) := by
  let M := (base n)^2
  have pos : 0 < M := pow_pos (base_pos n) _
  have sub : good n ⊆ M.divisors := by
    intro d hd
    have dN : d ∣ base n := Finset.dvd_prod_of_mem id hd
    exact Nat.mem_divisors.mpr ⟨dN.trans (dvd_pow_self _ (by decide : 2 ≠ 0)),pos.ne'⟩
  have sum : ∑ d ∈ good n, (M/d).totient ≤ M := by
    calc
      _ ≤ ∑ d ∈ M.divisors, (M/d).totient :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = M := by rw [Nat.sum_div_divisors M Nat.totient,Nat.sum_totient]
  calc
    _ = ∑ d ∈ good n, ((M/d).totient:ℝ) := by
      rw [mass2,mul_sum]
      apply sum_congr rfl
      intro d hd
      have posd := Nat.pos_of_mem_divisors (sub hd)
      have e : M.totient = d * (M/d).totient :=
        divide_square posd (Finset.dvd_prod_of_mem id hd)
      change (M.totient:ℝ) * (d:ℝ)⁻¹ = _
      rw [e,Nat.cast_mul,mul_comm (d:ℝ),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
    _ ≤ (M:ℝ) := by exact_mod_cast sum

/-- The arithmetic consequence of the averaging inequality, for any offsets. -/
theorem transfer {K n e : ℕ} (hn : 0 < n)
    (avg : ∀ M : ℕ, 0 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ n) →
      M * (e+1) ≤ K * M.totient) :
    (3/2*H n-14)*((e:ℝ)+1) ≤ K := by
  let M := (base n)^2
  have hm : 0 < M := pow_pos (base_pos n) _
  have size := avg M hm (fun _ hp h => support_base hp h)
  have pos : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc, mul_comm _ (K:ℝ)]
  calc
    _ ≤ (M:ℝ)*((e:ℝ)+1) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (three_halves n hn) pos.le).trans (density2 n))
        (by positivity)
    _ ≤ (K:ℝ)*M.totient := by exact_mod_cast size

end
end SmoothWindow
#print axioms SmoothWindow.three_halves
#print axioms SmoothWindow.density2
#print axioms SmoothWindow.transfer
/- The definitions of S and Window, the capacity argument and the form
of the final limiting step are from Deldor14's numeri v8 archive.
No finite window certificates are used. -/
namespace OMA.S_oeis_a066868

/- A prime `p` is a safe prime if `p = 2 * r + 1` for some prime `r`. -/
def IsSafePrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ r : ℕ, Nat.Prime r ∧ p = 2 * r + 1


end OMA.S_oeis_a066868
namespace SafeWindows
open OMA.S_oeis_a066868 Finset
noncomputable def S (k : ℕ) := ∑ i ∈ range k, Nat.nth IsSafePrime i

def Window (t K : ℕ) : Prop :=
  ∀ (n : ℕ) (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → P.card ≤ t →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ (n+S k).Coprime (210 * ∏ p ∈ P, p)


end SafeWindows
namespace SafeCapacity
open SafeWindows Finset

noncomputable def survivors (K m a : ℕ) :=
  (Icc 1 K).filter (fun k => (a+S k).Coprime m)

private theorem nonempty {t K m : ℕ} (win : Window t K) (_hm : 0 < m)
    (a : ℕ) (P : Finset ℕ) (primes : ∀ p ∈ P, Nat.Prime p) (size : P.card ≤ t)
    (support : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ 210 ∨ p ∈ P) :
    (survivors K m a).Nonempty := by
  obtain ⟨k,lk,uk,c⟩ := win a P primes size
  refine ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨lk,uk⟩,?_⟩⟩
  by_contra bad
  obtain ⟨p,hp,pd,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  obtain ⟨wheel,mult⟩ := Nat.coprime_mul_iff_right.mp c
  rcases support p hp pm with hw|hP
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pd,hw⟩) wheel
  exact hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mp mult p hP).symm pd

/-- Each unused prime can be assigned to eliminate a further surviving index
while preserving every earlier obstruction by the Chinese remainder theorem. -/
theorem capacity {t K : ℕ} (win : Window t K) (e m a : ℕ) (hm : 0 < m)
    (P : Finset ℕ) (primes : ∀ p ∈ P, Nat.Prime p) (size : P.card + e ≤ t)
    (support : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ 210 ∨ p ∈ P) :
    e < (survivors K m a).card := by
  have pos := nonempty win hm a P primes (by omega) support
  induction e generalizing m a P with
  | zero => exact card_pos.mpr pos
  | succ e ih =>
    obtain ⟨i,hi⟩ := pos
    obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (m+1)
    have cop : m.Coprime q :=
      (pq.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd hm f).not_gt (by omega))).symm
    obtain ⟨b,ba,bq⟩ := Nat.chineseRemainder cop a (q-S i%q)
    have elim : q ∣ b+S i := by
      have h : S i ≡ S i%q [MOD q] := by simp [Nat.ModEq]
      have e := bq.add h
      rw [Nat.sub_add_cancel (Nat.mod_lt _ pq.pos).le] at e
      exact Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
    have more : (insert q P).card + e ≤ t := by have := card_insert_le q P; omega
    have pr : ∀ p ∈ insert q P, Nat.Prime p := by
      intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact pq
      exact primes p h
    have sup : ∀ p : ℕ, Nat.Prime p → p ∣ m*q → p ∣ 210 ∨ p ∈ insert q P := by
      intro p hp pd
      rcases hp.dvd_mul.mp pd with h|h
      · exact (support p hp h).imp_right (fun hP => mem_insert_of_mem hP)
      exact Or.inr (mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp pq).mp h)))
    have big := ih (m*q) b (Nat.mul_pos hm pq.pos) (insert q P) pr more sup
      (nonempty win (Nat.mul_pos hm pq.pos) b (insert q P) pr (by omega) sup)
    have strict : survivors K (m*q) b ⊂ survivors K m a := by
      constructor
      · intro k hk
        obtain ⟨h,c⟩ := mem_filter.mp hk
        have cm := (Nat.coprime_mul_iff_right.mp c).1
        exact mem_filter.mpr ⟨h,(ba.symm.add_right _).gcd_eq.trans cm⟩
      · intro sub
        have cp := (Nat.coprime_mul_iff_right.mp (mem_filter.mp (sub hi)).2).2
        exact pq.coprime_iff_not_dvd.mp cp.symm elim
    exact lt_of_le_of_lt big (card_lt_card strict)

private theorem shift_le (m x : ℕ) (hm : 0 < m) :
    ((range m).filter fun a => (a+x).Coprime m).card ≤ m.totient := by
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_le_card_of_injOn (fun a => (a+x)%m)
  · intro a ha
    obtain ⟨_,c⟩ := mem_filter.mp ha
    have eq : (a+x)%m ≡ a+x [MOD m] := by simp [Nat.ModEq]
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), Nat.coprime_comm.mpr (eq.gcd_eq.trans c)⟩
  · intro a ha b hb eq
    have e : a+x ≡ b+x [MOD m] := eq
    exact (e.add_right_cancel' x).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)

/-- A quantitative obstruction to every proposed window length. -/
theorem average {t K : ℕ} (win : Window t K) (e m : ℕ) (hm : 0 < m)
    (P : Finset ℕ) (primes : ∀ p ∈ P, Nat.Prime p) (size : P.card + e ≤ t)
    (support : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ 210 ∨ p ∈ P) :
    m * (e+1) ≤ K * m.totient := by
  calc
    m*(e+1) = ∑ _a ∈ range m, (e+1) := by simp
    _ ≤ ∑ a ∈ range m, (survivors K m a).card :=
      sum_le_sum (fun a _ => capacity win e m a hm P primes size support)
    _ = ∑ k ∈ Icc 1 K, ((range m).filter fun a => (a+S k).Coprime m).card := by
      have count (f : ℕ → Prop) [DecidablePred f] (u : Finset ℕ) :
          (u.filter f).card = ∑ i ∈ u, if f i then 1 else 0 := by
        simpa only [Nat.cast_id] using Finset.natCast_card_filter (R:=ℕ) f u
      simp only [survivors,count]
      rw [sum_comm]
    _ ≤ ∑ _k ∈ Icc 1 K, m.totient := sum_le_sum (fun k _ => shift_le m (S k) hm)
    _ = K*m.totient := by simp



end SafeCapacity

namespace SmoothWindow
open SafeWindows SafeCapacity
theorem improvedBound {t K : ℕ} (win : Window t K) (N e : ℕ) (hn : 0 < N)
    (budget : N.primeCounting + e ≤ t) :
    (3/2*H N - 14) * ((e:ℝ)+1) ≤ (K:ℝ) := by
  apply transfer hn
  intro M hm support
  exact average win e M hm N.primesLE (fun _ hp => Nat.prime_of_mem_primesLE hp)
    (by rw [Nat.primesLE_card_eq_primeCounting]; exact budget)
    (fun p hp pd => Or.inr (Nat.mem_primesLE.mpr ⟨support p hp pd,hp⟩))

end SmoothWindow
#print axioms SmoothWindow.improvedBound
namespace SmoothWindow
open SafeWindows Filter

theorem improvedEventual {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ K : ℕ, Window t K →
      (t : ℝ) * (3/2*(Real.log t - Real.log 4 - ε) - 14) ≤ (K : ℝ) := by
  have limit := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le pos)
  filter_upwards [limit,eventually_ge_atTop 2] with t upper large
  rw [Nat.floor_natCast] at upper
  have size : t.primeCounting ≤ t := by
    rw [← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_Icc_one]
    simpa using Finset.card_filter_le (Finset.Icc 1 t) Nat.Prime
  have lp : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have top := (le_div_iff₀ lp).mp upper
  intro K win
  have lower := improvedBound win t (t-t.primeCounting) (by omega) (by omega)
  rw [Nat.cast_sub size] at lower
  have nonneg : 0 ≤ (t:ℝ)-t.primeCounting+1 := by
    have le : (t.primeCounting:ℝ) ≤ t := by exact_mod_cast size
    linarith
  have step : 3/2*Real.log t-14 ≤ 3/2*H t-14 := by
    linarith [log_le_H (show 0 < t by omega)]
  have useful := (mul_le_mul_of_nonneg_right step nonneg).trans lower
  have ct : (1:ℝ) ≤ t.primeCounting := by
    exact_mod_cast (show 1 ≤ t.primeCounting from
      (show 1 ≤ Nat.primeCounting 2 by decide).trans (Nat.monotone_primeCounting large))
  linarith only [top,useful,lp,ct]

end SmoothWindow
#print axioms SmoothWindow.improvedEventual
