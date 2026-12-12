import WindowTheory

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


namespace SmoothWindow
open Finset Nat
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_sum)

def layer (n k : ℕ) := ((n.factorial^k).divisors.filter (fun m => m ≤ n^k))

noncomputable def mass (n k : ℕ) := ∑ m ∈ layer n k, (m:ℝ)⁻¹
noncomputable def moment (n k : ℕ) := ∑ m ∈ layer n k, Real.log m * (m:ℝ)⁻¹

theorem layerOne (n : ℕ) : layer n 1 = Icc 1 n := by
  ext i
  simp only [layer,pow_one,mem_filter,mem_Icc]
  constructor
  · intro h
    exact ⟨Nat.pos_of_mem_divisors h.1,h.2⟩
  exact fun h => ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_factorial h.1 h.2,(factorial_pos n).ne'⟩,h.2⟩

private theorem fiber (n m k : ℕ) (hm : 0 < m) :
    ∑ x ∈ (Icc 1 n ×ˢ layer n k) with x.1*x.2=m, Λ x.1 ≤ Real.log m := by
  let F := (Icc 1 n ×ˢ layer n k).filter (fun x => x.1*x.2=m)
  have toD (x : ℕ × ℕ) (hx : x ∈ F) : x.1 ∈ m.divisors := by
    exact Nat.mem_divisors.mpr ⟨⟨x.2,(mem_filter.mp hx).2.symm⟩,hm.ne'⟩
  have inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    intro x hx y hy e
    have xp : 0 < x.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hx).1).1).1
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    change x.1=y.1 at e
    rw [← e] at he
    exact Prod.ext e (Nat.eq_of_mul_eq_mul_left xp he)
  calc
    _ = ∑ i ∈ F.image Prod.fst, Λ i := (sum_image inj).symm
    _ ≤ ∑ i ∈ m.divisors, Λ i := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact image_subset_iff.mpr toD
      exact fun _ _ _ => vonMangoldt_nonneg
    _ = _ := vonMangoldt_sum

private theorem liftLayer (n k a b : ℕ) (ha : a ∈ Icc 1 n) (hb : b ∈ layer n k) :
    a*b ∈ layer n (k+1) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
  have p := pow_pos (Nat.factorial_pos n) (k+1)
  apply mem_filter.mpr
  rw [Nat.mem_divisors]
  refine ⟨⟨?_,p.ne'⟩,?_⟩
  · rw [pow_succ']
    exact Nat.mul_dvd_mul (Nat.dvd_factorial h1 h2) (Nat.dvd_of_mem_divisors hb1)
  rw [pow_succ']
  exact Nat.mul_le_mul h2 hb2

theorem pairCount (n k : ℕ) : A n * mass n k ≤ moment n (k+1) := by
  let S := Icc 1 n ×ˢ layer n k
  let g : ℕ × ℕ → ℕ := fun x => x.1*x.2
  have map (x : ℕ × ℕ) (hx : x ∈ S) : g x ∈ layer n (k+1) :=
    liftLayer n k _ _ (mem_product.mp hx).1 (mem_product.mp hx).2
  calc
    _ = ∑ x ∈ S, Λ x.1 * (↑(g x):ℝ)⁻¹ := by
      rw [A,mass]
      simp only [S,g,sum_product,Nat.cast_mul,mul_inv,sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      rw [← sum_fiberwise_of_maps_to map,moment]
      apply sum_le_sum
      intro m hm
      have mp := Nat.pos_of_mem_divisors (mem_filter.mp hm).1
      apply le_trans _ (mul_le_mul_of_nonneg_right (fiber n m k mp) (by positivity : 0 ≤ (m:ℝ)⁻¹))
      rw [sum_mul]
      apply le_of_eq
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]

theorem layerStep (n k : ℕ) (hn : 0 < n) :
    moment n (k+1) ≤ moment n k + ((k:ℝ)+1) * H n * (mass n (k+1)-mass n k) := by
  have sub : layer n k ⊆ layer n (k+1) := by
    intro m hm
    simpa using liftLayer n k 1 m (mem_Icc.mpr ⟨le_rfl, hn⟩) hm
  have h : ∑ m ∈ layer n (k+1) \ layer n k, Real.log m * (m:ℝ)⁻¹ ≤
      ((k:ℝ)+1) * H n * ∑ m ∈ layer n (k+1) \ layer n k, (m:ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    obtain ⟨md,ml⟩ := mem_filter.mp (mem_sdiff.mp hm).1
    have mp := Nat.pos_of_mem_divisors md
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have le : Real.log m ≤ Real.log ((n:ℝ)^(k+1)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast ml)
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at le
    exact le.trans (mul_le_mul_of_nonneg_left (log_le_H hn) (by positivity))
  rw [sum_sdiff_eq_sub sub,sum_sdiff_eq_sub sub] at h
  exact (sub_le_iff_le_add'.mp h)

end SmoothWindow
#print axioms SmoothWindow.layerStep
#print axioms SmoothWindow.pairCount
