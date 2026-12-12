import HarmonicLower
import ClassGrowth

namespace SafeDensity
open Finset Filter Real Topology SafeWindows SafeDichotomy
open scoped Classical

noncomputable def solvedMass (a m T : ℕ) :=
  ∑ n ∈ solved a m T, (n:ℝ)⁻¹

noncomputable def mark (a m k B q : ℕ) : ℝ :=
  if B < q ∧ (q-S k) ≡ a [MOD m] ∧ First (q-S k) k then 1 else 0

private theorem residue_mark (a m k B : ℕ) (hm : 0 < m) (ok : Eligible a m k)
    (le : S k ≤ B) :
    Residue (fun q => mark a m k B q * Real.log q) (m.totient:ℝ)⁻¹ := by
  have res : Residue (firstWeight a m k) (m.totient:ℝ)⁻¹ := by
    cases k with
    | zero =>
      obtain ⟨_,_,_,lo,_⟩ := ok 0
      omega
    | succ j =>
      obtain ⟨cp,hj⟩ := (SafeWindows.first_iff a m j hm).mp ok
      exact first_residue _ _ _ hm cp hj
  apply (res.sub (finite_part (firstWeight a m k) B)).replace
  · intro q
    by_cases small : q ≤ B
    · simp [mark,small,not_lt.mpr small]
    have big := lt_of_not_ge small
    have low := le.trans big.le
    rw [if_neg small,sub_zero,firstWeight,mark]
    by_cases h : (q-S k) ≡ a [MOD m] ∧ First (q-S k) k
    · have p := h.2.2.1
      rw [Nat.sub_add_cancel low] at p
      rw [if_pos ⟨low,h⟩,if_pos ⟨big,h⟩,primeLog,if_pos p,one_mul]
    rw [if_neg (fun e => h e.2),if_neg (fun e => h e.2),zero_mul]
  simp

private theorem mark_bound (a m B T : ℕ) (I : Finset ℕ) (size : ∀ i ∈ I, S i ≤ B) :
    ∑ q ∈ range (T+1), (∑ k ∈ I, mark a m k B q)/(q:ℝ) ≤ solvedMass a m T := by
  let A := (range (T+1) ×ˢ I).filter (fun z =>
    B < z.1 ∧ (z.1-S z.2) ≡ a [MOD m] ∧ First (z.1-S z.2) z.2)
  let f (z : ℕ × ℕ) := z.1-S z.2
  have small (z : ℕ × ℕ) (hz : z ∈ A) : 0 < f z ∧ f z ≤ T := by
    obtain ⟨mem,lo,_⟩ := mem_filter.mp hz
    obtain ⟨le,k⟩ := mem_product.mp mem
    have := mem_range.mp le
    have := size z.2 k
    unfold f
    omega
  have incl : A.image f ⊆ solved a m T := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,mod,lk,p,_⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_Icc.mpr (small z hz),mod,fun bad => bad z.2 lk p⟩
  have inj : Set.InjOn f (A : Set (ℕ × ℕ)) := by
    intro x hx y hy e
    obtain ⟨xm,xl,_,xf⟩ := mem_filter.mp hx
    obtain ⟨ym,yl,_,yf⟩ := mem_filter.mp hy
    change x.1-S x.2=y.1-S y.2 at e
    rw [e] at xf
    have k : x.2=y.2 := by
      rcases lt_trichotomy x.2 y.2 with lt|eq|gt
      · exact (yf.2.2 _ xf.1 lt xf.2.1).elim
      · exact eq
      exact (xf.2.2 _ yf.1 gt yf.2.1).elim
    have := size y.2 (mem_product.mp ym).2
    rw [k] at e
    exact Prod.ext (by omega) k
  calc
    _ = ∑ z ∈ A, (z.1:ℝ)⁻¹ := by
      unfold A
      rw [sum_filter,sum_product]
      simp only [mark,sum_div,ite_div,zero_div,one_div]
    _ ≤ ∑ z ∈ A, (↑(f z):ℝ)⁻¹ := by
      apply sum_le_sum
      intro z hz
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast (small z hz).1)
        (by exact_mod_cast (Nat.sub_le z.1 (S z.2)))
    _ = ∑ n ∈ A.image f, (n:ℝ)⁻¹ := by rw [sum_image inj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)

theorem massLower (a m : ℕ) (hm : 0 < m) (I : Finset ℕ) (size : 0 < I.card)
    (ok : ∀ i ∈ I, Eligible a m i) :
    ∀ᶠ T : ℕ in atTop, ((I.card:ℝ)*(m.totient:ℝ)⁻¹)/16*Real.log (Real.log T) ≤ solvedMass a m T := by
  let B := I.sup S
  let g (q : ℕ) := ∑ k ∈ I, mark a m k B q
  have le (i : ℕ) (hi : i ∈ I) : S i ≤ B := le_sup (f:=S) hi
  have res : Residue (fun q => g q*Real.log q) ((I.card:ℝ)*(m.totient:ℝ)⁻¹) := by
    have h := residue_sum I (fun k q => mark a m k B q*Real.log q)
      (fun _ => (m.totient:ℝ)⁻¹) (fun k hk => residue_mark a m k B hm (ok k hk) (le k hk))
    simpa only [g,sum_mul,sum_const,nsmul_eq_mul] using h
  have non (q : ℕ) : 0 ≤ g q := sum_nonneg (fun _ _ => by unfold mark;split <;> norm_num)
  have := Nat.totient_pos.mpr hm
  filter_upwards [reciprocal g non _ (by positivity) res] with T est
  exact est.trans (mark_bound a m B T I le)

end SafeDensity
#print axioms SafeDensity.massLower
