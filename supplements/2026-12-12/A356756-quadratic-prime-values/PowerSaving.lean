import Exceptions
namespace QuadraticHalf
open Finset Real

theorem grid_bound : ∃ d : ℕ, 1≤d ∧ ∃ C : ℝ, 0<C ∧ ∀ t : ℕ, 4≤t →
    ((exceptions (t^(d+1))).card:ℝ) ≤ C*(t:ℝ)^d := by
  obtain ⟨K,hK,D,hD,band⟩ := power_band
  let d := 48*K
  have hd : 1≤d := by dsimp [d]; omega
  refine ⟨d,hd,D+10,by linarith,?_⟩
  intro t ht
  have h := band t (by omega)
  have size : t≤t^K := by simpa using Nat.pow_le_pow_right (by omega : 0<t) hK
  have bound := finite_exception_bound (t^(d+1)) t (t^K) ht size h.1
  push_cast at bound
  have pos : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have main : (t:ℝ)^(d+1)*harmonic (primesBetween t (t^K))/t =
      (t:ℝ)^d*harmonic (primesBetween t (t^K)) := by rw [pow_succ];field_simp
  have eq : ((t:ℝ)^K)^48=(t:ℝ)^d := by rw [←pow_mul]; dsimp [d]; rw [Nat.mul_comm]
  have sq : ((t:ℝ)^K)^2 ≤ (t:ℝ)^d := by
    rw [←pow_mul]; apply pow_le_pow_right₀ (by exact_mod_cast (show 1≤t by omega))
    dsimp [d]; omega
  rw [main,eq] at bound
  nlinarith only [bound,sq,mul_le_mul_of_nonneg_left h.2 (show 0≤(t:ℝ)^d by positivity)]

/-- Interpolate a grid estimate at every natural cutoff. -/
theorem interpolate (d T : ℕ) (hd : 1≤d) (A : ℝ) (hA : 0<A)
    (grid : ∀ t : ℕ, T≤t → ((exceptions (t^(d+1))).card:ℝ) ≤ A*(t:ℝ)^d) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 1≤N →
    ((exceptions N).card:ℝ) ≤ C*(N:ℝ)^(1-((d:ℝ)+1)⁻¹) := by
  let e : ℝ := ((d:ℝ)+1)⁻¹
  have pos : (0:ℝ)<d+1 := by positivity
  have ep : 0<e := inv_pos.mpr pos
  let J : ℝ := T+2
  have jp : 0<J := by dsimp [J]; positivity
  refine ⟨A*J^d,mul_pos hA (pow_pos jp _),?_⟩
  intro N hN
  let r : ℝ := (N:ℝ)^e
  let t := max T ⌈r⌉₊
  have nr : (1:ℝ)≤N := by exact_mod_cast hN
  have one : 1≤r := Real.one_le_rpow nr ep.le
  have rt : r≤(t:ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast le_max_right T ⌈r⌉₊)
  have tr : (t:ℝ)≤J*r := by
    have big := mul_le_mul_of_nonneg_left one jp.le
    dsimp [t]; rw [Nat.cast_max]; apply max_le
    · dsimp [J] at *; linarith
    · have hceil := Nat.ceil_lt_add_one (by linarith : 0≤r)
      dsimp [J]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (by linarith : 0≤r)]
  have re : r^(d+1) = N := by
    dsimp [r,e]; rw [show (d:ℝ)+1=((d+1:ℕ):ℝ) by simp]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)
  have upper : N≤t^(d+1) := by
    have bound := pow_le_pow_left₀ (by linarith : 0≤r) rt (d+1)
    rw [re] at bound
    exact_mod_cast bound
  have sub : exceptions N ⊆ exceptions (t^(d+1)) := by
    intro m hm
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hm).trans_le upper),hc⟩
  have poweq : r^d=(N:ℝ)^(1-e) := by
    dsimp [r]
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1; dsimp [e]; field_simp; ring
  calc
    _ ≤ ((exceptions (t^(d+1))).card:ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ _ := grid t (le_max_left _ _)
    _ ≤ A*(J*r)^d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) tr _) hA.le
    _ = _ := by rw [mul_pow,poweq]; ring
theorem power_saving : ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∀ N : ℕ, 1≤N →
    ((exceptions N).card:ℝ) ≤ C*(N:ℝ)^(1-δ) := by
  obtain ⟨d,hd,A,hA,grid⟩ := grid_bound
  obtain ⟨C,hC,h⟩ := interpolate d 4 hd A hA grid
  have hpos : (1:ℝ)≤d := by exact_mod_cast hd
  refine ⟨_,C,inv_pos.mpr (by positivity), (inv_lt_one₀ (by positivity)).mpr ?_,hC,h⟩
  linarith
end QuadraticHalf
