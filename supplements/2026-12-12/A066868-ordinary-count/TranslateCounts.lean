import CountNorm
import FirstMeans
import ClassGrowth

namespace OrdinaryPrimeCounts
open Finset Filter Topology SafeDensity SafeWindows
open scoped Classical

noncomputable def input (P : ℕ → Prop) (N : ℕ) := (Icc 1 N).filter P
noncomputable def shifted (c : ℕ) (P : ℕ → Prop) (q : ℕ) : Prop := c≤q ∧ P (q-c)

private theorem compare (P : ℕ → Prop) (c N : ℕ) :
    (input P N).card ≤ tally (shifted c P) N + (c+1) ∧
    tally (shifted c P) N ≤ (input P N).card + 1 := by
  classical
  let A := (input P N).image (fun n => n+c)
  let B := (range N).filter (shifted c P)
  have size : A.card=(input P N).card := card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)
  have h : A ⊆ B ∪ Icc N (N+c) := by
    intro q hq
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
    obtain ⟨b,ok⟩ := mem_filter.mp hn
    obtain ⟨l,u⟩ := mem_Icc.mp b
    apply mem_union.mpr
    by_cases sm : n+c<N
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr sm,by simpa [shifted] using ok⟩)
    exact Or.inr (mem_Icc.mpr ⟨by omega,by omega⟩)
  have g : B ⊆ A ∪ {c} := by
    intro q hq
    obtain ⟨r,l,p⟩ := mem_filter.mp hq
    have u := mem_range.mp r
    apply mem_union.mpr
    by_cases eq : q=c
    · simp [eq]
    exact Or.inl (mem_image.mpr ⟨q-c,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,p⟩,by omega⟩)
  have up := (card_le_card h).trans (card_union_le _ _)
  have lo := (card_le_card g).trans (card_union_le _ _)
  rw [size,Nat.card_Icc] at up
  rw [size,card_singleton] at lo
  exact ⟨by change _ ≤ B.card + _; omega,lo⟩

noncomputable def norm (b : ℕ → ℕ) (N : ℕ) := (b N:ℝ)*Real.log N/N

theorem shift_limit (P : ℕ → Prop) (c : ℕ) {a : ℝ} (h : Tendsto (rate (shifted c P)) atTop (𝓝 a)) :
    Tendsto (norm (fun N => (input P N).card)) atTop (𝓝 a) := by
  have up := h.add (logOver.const_mul ((c:ℝ)+1))
  have lo := h.sub logOver
  rw [mul_zero,add_zero] at up
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
  all_goals
    filter_upwards [eventually_ge_atTop 1] with N hn
    obtain ⟨hc,hd⟩ := compare P c N
    have f : (0:ℝ) ≤ Real.log N/N :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg N)
    have hc' : ((input P N).card:ℝ) ≤ (tally (shifted c P) N:ℝ)+((c:ℝ)+1) := by exact_mod_cast hc
    have hd' : (tally (shifted c P) N:ℝ) ≤ ((input P N).card:ℝ)+1 := by exact_mod_cast hd
    simp only [Pi.sub_apply,Pi.add_apply,rate,norm,mul_div_assoc]
    first | linarith only [mul_le_mul_of_nonneg_right hd' f] | linarith only [mul_le_mul_of_nonneg_right hc' f]

def stratum (a m k n : ℕ) := n ≡ a [MOD m] ∧ First n k

theorem first_count (a m k : ℕ) (hm : 0 < m) (ok : Eligible a m k) :
    Tendsto (norm (fun N => (input (stratum a m k) N).card)) atTop (𝓝 (m.totient:ℝ)⁻¹) := by
  obtain ⟨n,_,_,first⟩ := ok 0
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 from Nat.ne_of_gt first.1)
  obtain ⟨cp,hj⟩ := (SafeWindows.first_iff a m j hm).mp ok
  have wt := first_mean a m j hm cp hj
  apply shift_limit (c:=SafeWindows.S (j+1))
  apply remove_log _ (by positivity)
  apply wt.replace _ rfl
  intro q
  unfold firstWeight weighted shifted stratum
  split_ifs with h
  · have pq := h.2.2.2.1
    rw [Nat.sub_add_cancel h.1] at pq
    simp [primeLog,pq]
  rfl

end OrdinaryPrimeCounts
