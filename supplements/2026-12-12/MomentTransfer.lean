import All337
/-! A337121. Transfer from the first two prime-pattern moments to a lower bound
for almost all prime inputs. Uses the family in Deldor14's All337, commit
b91a7fd2e59f55849e16c3df999a90493bf31641. The two analytic limits are
hypotheses here. Green and Tao, Linear Equations in Primes, Corollary 1.7,
provides these limits as described in the accompanying proof. -/
namespace A337121Moments
open Finset Filter OMA.S_oeis_a337121
open scoped Topology

def primes (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime
def witnesses (X p : ℕ) := (Icc 1 p).filter (fun t =>
  24*p < 64*t ∧ 64*t ≤ 24*p+X ∧ t.Prime ∧ (p-2*t).Prime ∧ (2*p-3*t).Prime)

def reps (p : ℕ) := (((range p) ×ˢ (range p)).filter (fun z : ℕ × ℕ =>
  z.1.Prime ∧ z.2.Prime ∧ z.1 ≠ 2 ∧ z.2 ≠ 2 ∧ z.2 < z.1 ∧
  z.2 < z.1 + M (z.1-z.2) ∧ z.1+z.2 = p+M (z.1-z.2))).card

theorem reps_pr (n : ℕ) : reps (pr n) = a n := rfl

theorem witnesses_le {X p : ℕ} (hX : 16 ≤ X) (hp : p ∈ primes X) :
    (witnesses X p).card ≤ reps p := by
  obtain ⟨le,_⟩ := mem_filter.mp hp
  obtain ⟨px,_⟩ := mem_Ioc.mp le
  apply card_le_card_of_injOn (fun t => (2*p-3*t,t))
  · intro t ht
    obtain ⟨_,low,high,tpr,mpr,xpr⟩ := mem_filter.mp ht
    have hg : PrimeFamily.Good p (p-2*t) t :=
      ⟨mpr,by omega,by omega,tpr,2,by omega,by omega,by omega,by
        rwa [show t+2*(p-2*t) = 2*p-3*t by omega]⟩
    obtain ⟨lx,ly,ax,ay,nx,ny,lr,sz,eq⟩ := PrimeFamily.pair hg
    have xe : p+(p-2*t)-t = 2*p-3*t := by omega
    rw [xe] at lx ax nx lr sz eq
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr lx,mem_range.mpr ly⟩,ax,ay,nx,ny,lr,sz,eq⟩
  · intro t _ u _ h
    exact congrArg Prod.snd h

noncomputable def avg (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ p ∈ s, f p)/(s.card:ℝ)

theorem variance_id (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℝ) :
    avg s (fun p => (f p-1)^2) = avg s (fun p => f p^2) - 2*avg s f + 1 := by
  have pos : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have split : (∑ p ∈ s, (f p-1)^2) = (∑ p ∈ s, f p^2) - 2*(∑ p ∈ s, f p) + (s.card:ℝ) := by
    simp_rw [show ∀ x:ℝ, (x-1)^2 = x^2-2*x+1 by intro x;ring]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum]
    simp
  unfold avg
  rw [split]
  field_simp

theorem small_le_variance (s : Finset ℕ) (f : ℕ → ℝ) :
    (((s.filter (fun p => f p ≤ 1/2)).card:ℝ)/(s.card:ℝ)) ≤
      4*avg s (fun p => (f p-1)^2) := by
  classical
  let B := s.filter (fun p => f p ≤ 1/2)
  have low : (B.card:ℝ) ≤ ∑ p ∈ B, 4*(f p-1)^2 := by
    calc
      _ = ∑ _p ∈ B, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have h : f p ≤ 1/2 := (mem_filter.mp hp).2
        nlinarith [mul_nonneg (show 0 ≤ 1/2-f p by linarith) (show 0 ≤ 3/2-f p by linarith)]
  have all := sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => f p ≤ 1/2) s)
      (f:=fun p => 4*(f p-1)^2) (fun _ _ _ => by positivity)
  have upper := div_le_div_of_nonneg_right (low.trans all) (Nat.cast_nonneg s.card)
  rw [← mul_sum] at upper
  simpa only [avg,mul_div_assoc] using upper

/-- If the normalized counts have first and second moments tending to one
over the prime inputs in (X,2X], the exceptional proportion tends to zero. -/
theorem density_one (H : ℕ → ℝ) (Hpos : ∀ᶠ X in atTop, 0 < H X)
    (pop : ∀ᶠ X : ℕ in atTop, (primes X).Nonempty)
    (first : Tendsto (fun X => avg (primes X) (fun p => ((witnesses X p).card:ℝ)/H X)) atTop (𝓝 1))
    (second : Tendsto (fun X => avg (primes X) (fun p => (((witnesses X p).card:ℝ)/H X)^2)) atTop (𝓝 1)) :
    Tendsto (fun X => (((primes X).filter (fun p => (reps p:ℝ) ≤ H X/2)).card:ℝ) /
       ((primes X).card:ℝ)) atTop (𝓝 0) := by
  let f := fun X p => ((witnesses X p).card:ℝ)/H X
  have v : Tendsto (fun X => avg (primes X) (fun p => (f X p-1)^2)) atTop (𝓝 0) := by
    have h := (second.sub (first.const_mul 2)).add_const 1
    norm_num at h
    apply h.congr'
    filter_upwards [pop] with X hx
    exact (variance_id _ hx _).symm
  have bound := v.const_mul 4
  simp only [mul_zero] at bound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
  · filter_upwards with X
    positivity
  filter_upwards [eventually_ge_atTop 16,Hpos] with X hx hh
  apply le_trans _ (small_le_variance (primes X) (f X))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨pm,low⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨pm,(div_le_iff₀ hh).mpr ?_⟩
  have le : ((witnesses X p).card:ℝ) ≤ reps p := by exact_mod_cast witnesses_le hx pm
  linarith

#print axioms witnesses_le
#print axioms density_one
end A337121Moments
