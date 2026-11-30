import RothContactDyadic
import RothDefectFrequency

open Finset Erdos142ContactCount Erdos142DefectFrequency Erdos142AllDefectContraction

namespace Erdos142ContactFringe

private theorem positive_rank {k : ℕ} (hk : 0 < k) : 0 < rothNumberNat k := by
  have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have one : 1 ≤ rothNumberNat k := by
    apply f.le_rothNumberNat
    · intro x hx; simp only [mem_singleton] at hx; omega
    · simp
  omega

private theorem strict_anchor {b : ℕ} (hb : 0 < b) (notRec : ¬Contact b) :
    ∃ k, 0 < k ∧ k ≤ b ∧ b * rothNumberNat k < k * rothNumberNat b := by
  by_contra! none
  have bound (k : ℕ) (kb : k ≤ b) : height k ≤ (b:ℝ)/rothNumberNat b := by
    induction k with
    | zero => simp [height]; positivity
    | succ k ih =>
      rw [height]
      apply max_le (ih (by omega))
      apply (div_le_div_iff₀ _ _).mpr
      · exact_mod_cast none (k+1) (by omega) kb
      · exact_mod_cast positive_rank (by omega : 0 < k+1)
      · exact_mod_cast positive_rank hb
  apply notRec
  refine ⟨hb,(bound b le_rfl).antisymm ?_⟩
  cases b with
  | zero => omega
  | succ b => exact le_max_right _ _

/-- A nonrecord endpoint on the same rank plateau certifies all defects
through W+1 at every length at least W sites behind it. -/
theorem before_nonrecord {n b W : ℕ} (hn : 0 < n) (room : n+W ≤ b)
    (same : rothNumberNat n = rothNumberNat b) (nc : ¬Contact b) :
    AllDefects n (W+1) := by
  obtain ⟨k,kp,kb,strict⟩ := strict_anchor (by omega) nc
  have kn : k ≤ n := by
    by_contra! nk
    have lo := rothNumberNat.mono nk.le
    rw [same] at lo
    have wrong := Nat.mul_le_mul kb lo
    omega
  intro A fit free opt h hp lim
  apply forced_defect hn hp kp (by omega) A fit free
  rw [opt,same]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show n-1+h ≤ b by omega)) strict

/-- Actual exceptions away from records in the window (L,N]. -/
noncomputable def fringe (H : ℕ → ℕ) (L N : ℕ) : Finset ℕ := by
  classical exact (Ioc L N).filter (fun n => ¬Contact n ∧ ¬AllDefects n (H n))

/-- At most W failing nonrecords per represented rank. The injection
retains only the rank and the residue class of the length modulo W. -/
theorem fringe_window (H : ℕ → ℕ) (L N W : ℕ)
    (width : ∀ n ∈ Ioc L N, H n ≤ W+1) :
    (fringe H L N).card ≤ (rothNumberNat N+1-rothNumberNat (L+1))*W := by
  classical
  let F := fringe H L N
  have facts {n : ℕ} (mem : n ∈ F) :
      n ∈ Ioc L N ∧ ¬Contact n ∧ ¬AllDefects n (H n) := mem_filter.mp mem
  have gap {a b : ℕ} (ma : a ∈ F) (mb : b ∈ F) (eq : rothNumberNat a=rothNumberNat b) :
      ¬ a+W ≤ b := by
    intro room
    have aa := facts ma
    have bb := facts mb
    have ok := before_nonrecord (show 0 < a by have := (mem_Ioc.mp aa.1).1; omega) room eq bb.2.1
    exact aa.2.2 (fun A fit free opt h hp lim => ok A fit free opt h hp (lim.trans (width a aa.1)))
  let code (n : ℕ) := (rothNumberNat n,n%W)
  let target := Icc (rothNumberNat (L+1)) (rothNumberNat N) ×ˢ range W
  have maps : Set.MapsTo code (↑F) (↑target) := by
    intro n mem
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (facts mem).1
    have wp : 0 < W := by have := gap mem mem rfl; omega
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨rothNumberNat.mono (by omega),rothNumberNat.mono hi⟩,
      mem_range.mpr (Nat.mod_lt n wp)⟩
  have unique {a b : ℕ} (ma : a ∈ F) (mb : b ∈ F) (ab : a < b) : code a ≠ code b := by
    intro eq
    have rank := congrArg Prod.fst eq
    have res : a % W = b % W := congrArg Prod.snd eq
    have dvd : W ∣ b-a := (Nat.modEq_iff_dvd' ab.le).mp res
    have d := Nat.le_of_dvd (by omega : 0 < b-a) dvd
    exact gap ma mb rank (by omega)
  have inj : (↑F : Set ℕ).InjOn code := by
    intro a ma b mb eq
    rcases lt_trichotomy a b with h|h|h
    · exact False.elim (unique ma mb h eq)
    · exact h
    · exact False.elim (unique mb ma h eq.symm)
  simpa [target,card_product,Nat.card_Icc,card_range,F] using card_le_card_of_injOn code maps inj

/-- A uniform cutoff outside a prefix of L sites. -/
theorem defect_count (H : ℕ → ℕ) (L N W : ℕ)
    (width : ∀ n ∈ Ioc L N, H n ≤ W+1) :
    N ≤ countAll H N + hits 0 N + L + rothNumberNat N * W := by
  classical
  let good := (Ioc 0 N).filter (fun n => AllDefects n (H n))
  let records := (Ioc 0 N).filter Contact
  let start := Ioc 0 L
  let F := fringe H L N
  have incl : Ioc 0 N ⊆ ((good ∪ records) ∪ start) ∪ F := by
    intro n mem
    apply mem_union.mpr
    by_cases g : AllDefects n (H n)
    · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,g⟩)))
    by_cases r : Contact n
    · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,r⟩)))
    by_cases early : n ≤ L
    · exact Or.inl (mem_union_right _ (mem_Ioc.mpr ⟨(mem_Ioc.mp mem).1,early⟩))
    · exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(mem_Ioc.mp mem).2⟩,r,g⟩)
  have a := card_le_card incl
  have b := card_union_le ((good ∪ records) ∪ start) F
  have c := card_union_le (good ∪ records) start
  have d := card_union_le good records
  have cap := fringe_window H L N W width
  have pos := positive_rank (by omega : 0 < L+1)
  have bound := Nat.mul_le_mul_right W (show rothNumberNat N+1-rothNumberNat (L+1) ≤ rothNumberNat N by omega)
  change F.card ≤ _ at cap
  change N ≤ good.card + records.card + L + rothNumberNat N * W
  have sc : start.card = L := by simp [start]
  rw [Nat.card_Ioc,Nat.sub_zero] at a
  omega

/-- Up to a set of natural density zero, every nonrecord length has
all requested sub-mean-spacing defects in every maximizing set. -/
theorem all_but_records (H : ℕ → ℕ)
    (small : ∀ t : ℝ, 0 < t → ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      ((H n-1:ℕ):ℝ)*rothNumberNat n ≤ t*n)
    (e : ℝ) (ep : 0 < e) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      ((fringe H 0 N).card:ℝ) ≤ e*N ∧
      (N:ℝ) ≤ countAll H N + (hits 0 N:ℝ) + e*N := by
  classical
  obtain ⟨L,sub⟩ := small (e/8) (by positivity)
  obtain ⟨J,jp⟩ := exists_nat_gt (2*(L:ℝ)/e)
  refine ⟨J+1,?_⟩
  intro N hN
  have pN : (0:ℝ) < rothNumberNat N := by exact_mod_cast positive_rank (show 0 < N by omega)
  let W := ⌊(e/2)*N/rothNumberNat N⌋₊
  have cap : (W:ℝ)*rothNumberNat N ≤ (e/2)*N :=
    (le_div_iff₀ pN).mp (Nat.floor_le (by positivity))
  have width (n : ℕ) (mem : n ∈ Ioc L N) : H n ≤ W+1 := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
    have pn : (0:ℝ) < rothNumberNat n := by exact_mod_cast positive_rank (show 0 < n by omega)
    have loss := Erdos142ContactCount.prefix_rank_deficit N n (by omega)
    have le : (n:ℝ) ≤ N := by exact_mod_cast hi
    have rk : (rothNumberNat N:ℝ) ≤ N := by exact_mod_cast rothNumberNat_le N
    have scale : (n:ℝ)*rothNumberNat N / rothNumberNat n ≤ 4*N := by
      linarith [Nat.cast_nonneg (α:=ℝ) (hits 0 N)]
    have raw := sub n lo.le
    let h : ℝ := (H n-1:ℕ)
    have weight : h * rothNumberNat N ≤ (e/2)*N := calc
      h * rothNumberNat N = (h*rothNumberNat n)*(rothNumberNat N/rothNumberNat n) := by field_simp
      _ ≤ ((e/8)*n)*(rothNumberNat N/rothNumberNat n) :=
        mul_le_mul_of_nonneg_right raw (by positivity)
      _ = (e/8)*((n:ℝ)*rothNumberNat N/rothNumberNat n) := by ring
      _ ≤ (e/2)*N := by linarith only [mul_le_mul_of_nonneg_left scale ep.le]
    have nat : H n-1 ≤ W := Nat.le_floor ((le_div_iff₀ pN).mpr weight)
    omega
  have total : (N:ℝ) ≤ (countAll H N:ℝ)+hits 0 N+L+(rothNumberNat N:ℝ)*W := by
    exact_mod_cast defect_count H L N W width
  have le : (J:ℝ) ≤ N := by exact_mod_cast (show J ≤ N by omega)
  have early := (div_lt_iff₀ ep).mp jp
  have incl : fringe H 0 N ⊆ Ioc 0 L ∪ fringe H L N := by
    intro n mem
    obtain ⟨range,cond⟩ := mem_filter.mp mem
    obtain ⟨pos,hi⟩ := mem_Ioc.mp range
    by_cases pre : n ≤ L
    · exact mem_union_left _ (mem_Ioc.mpr ⟨pos,pre⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hi⟩,cond⟩)
  have split := (card_le_card incl).trans (card_union_le _ _)
  simp only [Nat.card_Ioc,Nat.sub_zero] at split
  have fringeCap := fringe_window H L N W width
  have lp := positive_rank (by omega : 0 < L+1)
  have bound := Nat.mul_le_mul_right W (show rothNumberNat N+1-rothNumberNat (L+1) ≤ rothNumberNat N by omega)
  have f : ((fringe H 0 N).card:ℝ) ≤ L+(rothNumberNat N:ℝ)*W := by
    exact_mod_cast (show (fringe H 0 N).card ≤ L+rothNumberNat N * W by omega)
  constructor <;> linarith only [f,total,cap,early,mul_le_mul_of_nonneg_right le ep.le]

/-- Dyadic rank saturation gives natural density one for the simultaneous
defect conclusion, with no exceptional defect at the good lengths. -/
theorem full_defects_of_dyadic (H : ℕ → ℕ)
    (small : ∀ t : ℝ, 0 < t → ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      ((H n-1:ℕ):ℝ)*rothNumberNat n ≤ t*n)
    (sat : Filter.Tendsto (fun j => dyadicDensity (j+1)/dyadicDensity j)
      Filter.atTop (nhds 1))
    (e : ℝ) (ep : 0 < e) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N → (1-e)*N ≤ countAll H N := by
  obtain ⟨L,good⟩ := all_but_records H small (e/2) (by positivity)
  obtain ⟨K,sparse⟩ := zero_density_of_dyadic_samples sat (e/2) (by positivity)
  refine ⟨max L K,?_⟩
  intro N late
  have a := (good N ((le_max_left _ _).trans late)).2
  have b := sparse N ((le_max_right _ _).trans late)
  linarith

end Erdos142ContactFringe

#print axioms Erdos142ContactFringe.before_nonrecord
#print axioms Erdos142ContactFringe.fringe_window

#print axioms Erdos142ContactFringe.defect_count
#print axioms Erdos142ContactFringe.all_but_records
#print axioms Erdos142ContactFringe.full_defects_of_dyadic
