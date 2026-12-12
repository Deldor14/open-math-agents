import Smooth

namespace SmoothWindow
open Finset Nat SafeWindows SafeCapacity

set_option maxHeartbeats 1500000 in
theorem fourth (n : ℕ) (hn : 0 < n) :
    65/48 * H n - 97/48 ≤ mass n 4 := by
  have hp := Hpos hn
  have h1 : 1 ≤ H n := by
    rw [hs]
    have h := single_le_sum (f:=fun i : ℕ => (i:ℝ)⁻¹) (s:=Icc 1 n)
      (fun i _ => by positivity) (show (1:ℕ) ∈ Icc 1 n from mem_Icc.mpr ⟨le_rfl,hn⟩)
    simpa using h
  have h2 : mass n 1 = H n := by rw [mass,layerOne,hs]
  have h3 : moment n 1 ≤ ((H n)^2 + H n)/2 := by rw [moment,layerOne]; exact logMoment n
  have p (k : ℕ) : (H n-2) * mass n k ≤ moment n (k+1) := by
    have nonneg : 0 ≤ mass n k := sum_nonneg (fun _ _ => by positivity)
    exact (mul_le_mul_of_nonneg_right (firstMoment n hn) nonneg).trans (pairCount n k)
  have s1 := layerStep n 1 hn
  have s2 := layerStep n 2 hn
  have s3 := layerStep n 3 hn
  have r1 := p 1
  have r2 := p 2
  have r3 := p 3
  rw [h2] at s1 r1
  norm_num at s1 s2 s3 r1 r2 r3
  have pos : 0 ≤ 2*H n-2 := by linarith only [h1]
  have m2 : 5/4*(H n-1) ≤ mass n 2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h3,r1,s1]
  have m3 : 4/3*H n-11/6 ≤ mass n 3 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h3,r2,s1,s2,mul_le_mul_of_nonneg_left m2 pos]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h3,r3,s1,s2,s3,mul_le_mul_of_nonneg_left m2 hp.le,
    mul_le_mul_of_nonneg_left m3 pos]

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

theorem density (n : ℕ) :
    (((n.factorial^4)^2).totient:ℝ) * mass n 4 ≤ (↑((n.factorial^4)^2 : ℕ):ℝ) := by
  let M := (n.factorial^4)^2
  have pos : 0 < M := pow_pos (pow_pos (Nat.factorial_pos _) _) _
  have sub : layer n 4 ⊆ M.divisors := by
    intro d hd
    have dN := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    exact Nat.mem_divisors.mpr ⟨dN.trans (dvd_pow_self _ (by decide : 2 ≠ 0)),pos.ne'⟩
  have sum : ∑ d ∈ layer n 4, (M/d).totient ≤ M := by
    calc
      _ ≤ ∑ d ∈ M.divisors, (M/d).totient :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = M := by rw [Nat.sum_div_divisors M Nat.totient,Nat.sum_totient]
  calc
    _ = ∑ d ∈ layer n 4, ((M/d).totient:ℝ) := by
      rw [mass,mul_sum]
      apply sum_congr rfl
      intro d hd
      have posd := Nat.pos_of_mem_divisors (sub hd)
      have e : M.totient = d * (M/d).totient :=
        divide_square posd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
      change (M.totient:ℝ) * (d:ℝ)⁻¹ = _
      rw [e,Nat.cast_mul,mul_comm (d:ℝ),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
    _ ≤ (M:ℝ) := by exact_mod_cast sum

theorem finiteBound {t K : ℕ} (win : Window t K) (N e : ℕ) (hn : 0 < N)
    (budget : N.primeCounting + e ≤ t) :
    (65/48*H N - 97/48) * ((e:ℝ)+1) ≤ (K:ℝ) := by
  let M := (N.factorial^4)^2
  have hm : 0 < M := pow_pos (pow_pos (Nat.factorial_pos _) _) _
  have support (p : ℕ) (hp : Nat.Prime p) (dv : p ∣ M) : p ∣ 210 ∨ p ∈ N.primesLE := by
    have div : p ∣ N.factorial^4 := hp.dvd_of_dvd_pow dv
    exact Or.inr (Nat.mem_primesLE.mpr ⟨hp.dvd_factorial.mp (hp.dvd_of_dvd_pow div),hp⟩)
  have size := average win e M hm N.primesLE (fun _ hp => Nat.prime_of_mem_primesLE hp)
    (by rw [Nat.primesLE_card_eq_primeCounting]; exact budget) support
  have pos : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc, mul_comm _ (K:ℝ)]
  calc
    _ ≤ (M:ℝ)*((e:ℝ)+1) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (fourth N hn) pos.le).trans (density N))
        (by positivity)
    _ ≤ (K:ℝ)*M.totient := by exact_mod_cast size

end SmoothWindow
#print axioms SmoothWindow.finiteBound

namespace SmoothWindow
open SafeWindows Filter

theorem eventualBound {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ K : ℕ, Window t K →
      (t : ℝ) * (65/48*(Real.log t - Real.log 4 - ε) - 97/48) ≤ (K : ℝ) := by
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
  have lower := finiteBound win t (t-t.primeCounting) (by omega) (by omega)
  rw [Nat.cast_sub size] at lower
  have nonneg : 0 ≤ (t:ℝ)-t.primeCounting+1 := by
    have le : (t.primeCounting:ℝ) ≤ t := by exact_mod_cast size
    linarith
  have step : 65/48*Real.log t-97/48 ≤ 65/48*H t-97/48 := by
    linarith [log_le_H (show 0 < t by omega)]
  have useful := (mul_le_mul_of_nonneg_right step nonneg).trans lower
  have ct : (1:ℝ) ≤ t.primeCounting := by
    exact_mod_cast (show 1 ≤ t.primeCounting from
      (show 1 ≤ Nat.primeCounting 2 by decide).trans (Nat.monotone_primeCounting large))
  linarith only [top,useful,lp,ct]

end SmoothWindow
#print axioms SmoothWindow.eventualBound
