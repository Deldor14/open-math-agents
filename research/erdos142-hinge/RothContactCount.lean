import RothContactRecords

open Finset
namespace Erdos142ContactCount

private theorem rank_pos (n : ℕ) (hn : 0 < n) : 0 < (rothNumberNat n : ℝ) := by
  have fr : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have h : 1 ≤ rothNumberNat n := by
    apply fr.le_rothNumberNat
    · intro a ha; simp only [mem_singleton] at ha; omega
    · simp
  exact_mod_cast h

noncomputable def height : ℕ → ℝ
  | 0 => 0
  | n+1 => max (height n) ((n+1 : ℕ) / (rothNumberNat (n+1) : ℝ))

def Contact (n : ℕ) : Prop := 0 < n ∧ height n=(n : ℝ)/rothNumberNat n

noncomputable def hits (a b : ℕ) : ℕ := by
  classical exact ((Ioc a b).filter Contact).card

private theorem height_lower (n : ℕ) : (n:ℝ)/rothNumberNat n ≤ height n := by
  cases n with
  | zero => simp [height]
  | succ n => exact le_max_right _ _

private theorem rank_cover (N m : ℕ) (hm : 0 < m) :
    rothNumberNat N*m ≤ (N+m)*rothNumberNat m := by
  have mult (k : ℕ) : rothNumberNat (k*m) ≤ k*rothNumberNat m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul]
      exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)
  have up : N ≤ (N/m+1)*m := by
    have rem := Nat.mod_add_div N m
    have lt := Nat.mod_lt N hm
    rw [Nat.add_mul,one_mul,Nat.mul_comm (N/m) m]; omega
  have low : (N/m+1)*m ≤ N+m := by
    rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self N m; omega
  calc
    rothNumberNat N*m ≤ ((N/m+1)*rothNumberNat m)*m :=
      Nat.mul_le_mul_right m ((rothNumberNat.mono up).trans (mult _))
    _ = ((N/m+1)*m)*rothNumberNat m := by ring
    _ ≤ (N+m)*rothNumberNat m := Nat.mul_le_mul_right _ low

private theorem coarse (N a : ℕ) : (rothNumberNat N : ℝ)*height a ≤ N+a := by
  induction a with
  | zero => simp [height]
  | succ a ih =>
    have h : (rothNumberNat N : ℝ)*(a+1) ≤ (N+(a+1))*(rothNumberNat (a+1) : ℝ) := by
      exact_mod_cast rank_cover N (a+1) (by omega)
    rw [height,mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
    apply max_le
    · push_cast; linarith
    · rw [← mul_div_assoc]; apply (div_le_iff₀ (rank_pos _ (by omega))).mpr
      push_cast; linarith

private theorem change (a b : ℕ) (ha : 0<a) (ab : a≤b) :
    (height b-height a)*(rothNumberNat a : ℝ) ≤ hits a b := by
  classical
  induction b,ab using Nat.le_induction with
  | base => simp [hits]
  | succ b ab ih =>
    have base : b ∈ Icc a b := mem_Icc.mpr ⟨ab,le_rfl⟩
    have interval : Ioc a (b+1) = insert (b+1) (Ioc a b) := by
      ext k; simp; omega
    have fresh : b+1 ∉ (Ioc a b).filter Contact := by simp
    have onestep : height (b+1) ≤ height b+1/(rothNumberNat (b+1):ℝ) := by
      rw [height]; apply max_le
      · exact le_add_of_nonneg_right (by positivity)
      · have hb := height_lower b
        have bp := rank_pos b (by omega)
        have cp := rank_pos (b+1) (by omega)
        have mon : (rothNumberNat b : ℝ) ≤ rothNumberNat (b+1) := by exact_mod_cast rothNumberNat.mono (Nat.le_succ b)
        have q := div_le_div_of_nonneg_left (Nat.cast_nonneg b (α:=ℝ)) bp mon
        push_cast
        rw [add_div]; linarith
    have one : (height (b+1)-height b)*(rothNumberNat a:ℝ) ≤ 1 := by
      have mono : (rothNumberNat a:ℝ) ≤ rothNumberNat (b+1) := by exact_mod_cast rothNumberNat.mono (show a≤b+1 by omega)
      have diff : 0 ≤ height (b+1)-height b := sub_nonneg.mpr (le_max_left _ _)
      have cp := rank_pos (b+1) (by omega)
      have q := mul_le_mul_of_nonneg_left mono diff
      have h : height (b+1)-height b ≤ 1/(rothNumberNat (b+1):ℝ) := by linarith
      exact q.trans ((le_div_iff₀ cp).mp h)
    by_cases hit : Contact (b+1)
    · have sizes : hits a (b+1)=hits a b+1 := by
        unfold hits; rw [interval,filter_insert]; simp [hit,fresh]
      rw [sizes]; push_cast; linarith
    · have same : height (b+1)=height b := by
        rw [height,max_eq_left]
        by_contra! h
        exact hit ⟨by omega,max_eq_right h.le⟩
      have sizes : hits a (b+1)=hits a b := by unfold hits; rw [interval,filter_insert]; simp [hit]
      rwa [same,sizes]

/-- A shortfall in dyadic growth of the genuine interval Roth number
    forces individual, unweighted record-density lengths in the window. -/
theorem dyadic_window (N a : ℕ) (ha : 0<a) (aN : a≤N) :
    (a:ℝ)*(1-(rothNumberNat (2*N):ℝ)/(2*rothNumberNat N)-(a:ℝ)/N) ≤ hits a (2*N) := by
  have hN : 0<N := by omega
  have ra := rank_pos a ha
  have ua := height_lower a
  have height_pos : 0 < height a := lt_of_lt_of_le (div_pos (by exact_mod_cast ha) ra) ua
  have endpoint := (div_le_iff₀ (rank_pos (2*N) (by omega))).mp (height_lower (2*N))
  push_cast at endpoint
  have step := change a (2*N) ha (by omega)
  have mulcomb := mul_le_mul_of_nonneg_left step height_pos.le
  have lower := (div_le_iff₀ ra).mp ua
  have mono : height a ≤ height (2*N) := by
    have incr : Monotone height := monotone_nat_of_le_succ (fun n => le_max_left _ _)
    exact incr (by omega)
  have tilt := mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr mono)
  exact Erdos142ContactRecords.dyadic_charge (by exact_mod_cast hN) (by exact_mod_cast ha)
    (Nat.cast_nonneg _) (rank_pos N hN) (rank_pos (2*N) (by omega)) height_pos (coarse N a)
    endpoint (by nlinarith only [mulcomb,tilt])

#print axioms dyadic_window
/-- A dyadic rank shortfall delta forces at least N*delta^2/4-1/N
    contacts by length 2N, with the integer rounding error included. -/
theorem square_cost {N : ℕ} (hN : 0<N) :
    ((N:ℝ)*(1-(rothNumberNat (2*N):ℝ)/(2*rothNumberNat N)))^2 ≤
      4*N*(hits 0 (2*N):ℝ)+4 := by
  classical
  let d := 1-(rothNumberNat (2*N):ℝ)/(2*rothNumberNat N)
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have rp := rank_pos N hN
  have sub : (rothNumberNat (2*N):ℝ) ≤ 2*rothNumberNat N := by
    exact_mod_cast (show rothNumberNat (2*N) ≤ 2*rothNumberNat N by
      simpa [two_mul] using rothNumberNat_add_le N N)
  have d0 : 0≤d := sub_nonneg.mpr ((div_le_one (by positivity)).mpr sub)
  have d1 : d≤1 := by
    have q : 0 ≤ (rothNumberNat (2*N):ℝ)/(2*rothNumberNat N) := by positivity
    dsimp [d]; linarith only [q]
  let a := ⌊d*N/2⌋₊
  have lo : (a:ℝ) ≤ d*N/2 := Nat.floor_le (by positivity)
  have hi : d*N/2 < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have aN : a ≤ N := by
    have : (a:ℝ) ≤ N := by nlinarith [mul_le_mul_of_nonneg_right d1 np.le]
    exact_mod_cast this
  let H : ℝ := hits 0 (2*N)
  have hw : (a:ℝ)*(d-a/N) ≤ H := by
    by_cases az : a=0
    · simp [az,H]
    have h := dyadic_window N a (by omega) aN
    have mono : hits a (2*N) ≤ hits 0 (2*N) := by
      apply card_le_card
      intro x hx
      obtain ⟨w,c⟩ := mem_filter.mp hx
      obtain ⟨g,e⟩ := mem_Ioc.mp w
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,e⟩,c⟩
    exact h.trans (by dsimp [H]; exact_mod_cast mono)
  have bound := mul_le_mul_of_nonneg_right hw np.le
  have cancel : (a:ℝ)*(d-a/N)*N = a*d*N-a^2 := by field_simp
  rw [cancel] at bound
  have rem : 0 ≤ d*N/2-a := by linarith only [lo]
  have rem' : d*N/2-a ≤ 1 := by linarith only [hi]
  change ((N:ℝ)*d)^2 ≤ 4*N*H+4
  nlinarith [mul_nonneg (sub_nonneg.mpr rem') (show 0 ≤ 1+(d*N/2-a) by linarith only [rem])]

/-- Natural density zero of contact lengths forces dyadic rank saturation
    for the actual interval Roth number. -/
theorem doubling_of_zero_density
    (sparse : ∀ e : ℝ, 0<e → ∃ B : ℕ, ∀ n : ℕ, B≤n → (hits 0 n:ℝ) ≤ e*n)
    (t : ℝ) (tp : 0<t) :
    ∃ L : ℕ, ∀ n : ℕ, L≤n →
      1-(rothNumberNat (2*n):ℝ)/(2*rothNumberNat n) < t := by
  obtain ⟨B,small⟩ := sparse (t^2/16) (by positivity)
  obtain ⟨J,jp⟩ := exists_nat_gt (4/t)
  refine ⟨B+J+1,?_⟩
  intro n hn
  have npos : 0<n := by omega
  have nr : (0:ℝ)<n := by exact_mod_cast npos
  have e := small (2*n) (by omega)
  push_cast at e
  have upper := mul_le_mul_of_nonneg_left e (show (0:ℝ)≤4*n by positivity)
  have cost := square_cost npos
  have jb := (div_lt_iff₀ tp).mp jp
  have jn : (J:ℝ)≤n := by exact_mod_cast (show J≤n by omega)
  have high : 4 < t*n := by nlinarith [mul_nonneg tp.le (sub_nonneg.mpr jn)]
  by_contra! bad
  have low := mul_le_mul_of_nonneg_left bad nr.le
  have sq := mul_nonneg (sub_nonneg.mpr low) (show 0 ≤
    (n:ℝ)*(1-(rothNumberNat (2*n):ℝ)/(2*rothNumberNat n)) + n*t by
      linarith only [low, mul_pos nr tp])
  nlinarith only [cost,upper,sq,mul_pos (sub_pos.mpr high)
    (show 0 < t*n+4 by linarith only [high])]

#print axioms square_cost
#print axioms doubling_of_zero_density

end Erdos142ContactCount
