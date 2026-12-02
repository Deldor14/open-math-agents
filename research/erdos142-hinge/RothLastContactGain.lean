import RothContactEndpoint

open Finset Erdos142DyadicContactGaps Erdos142ContactEndpoint

namespace Erdos142LastContactGain

/-- At a site meeting all the rank comparisons, the terminal gap is exactly zero. -/
theorem near_gain {a : ℝ} (ha : 0≤a ∧ a≤1) {X b : ℕ} (hx : 0<X) (xb : X≤b)
    (last : Near a b) :
    charge a X*((rothNumberNat b:ℝ)-rothNumberNat X) ≤ certified a X b := by
  obtain ⟨g,_,endpt,_,paid⟩ := tail_charge_endpoint ha hx xb
  simpa [endpt last] using paid

/-- Choose the left comparison scale after the last near-record is known. -/
theorem adaptive {a L : ℝ} (ha : 0≤a ∧ a≤1) {M B : ℕ} (mb : M≤B)
    (length : L ≤ ((B-M:ℕ):ℝ))
    (pay : ∀ b, M<b → b≤B → Near a b → ∃ X, 0<X ∧ X≤M ∧
      L+((M-X:ℕ):ℝ) ≤ ((B-b:ℕ):ℝ)+charge a X*((rothNumberNat b:ℝ)-rothNumberNat X)) :
    L ≤ certified a M B := by
  classical
  let S := (Ioc M B).filter (Near a)
  let A := insert M S
  have ne : A.Nonempty := ⟨M,mem_insert_self _ _⟩
  let b := A.max' ne
  have bm : M≤b := le_max' A M (mem_insert_self _ _)
  have last : b=M ∨ b∈S := mem_insert.mp (max'_mem A ne)
  have bb : b≤B := by
    rcases last with h|h
    · omega
    · exact (mem_Ioc.mp (mem_filter.mp h).1).2
  have full : certified a b B=B-b := by
    unfold certified
    rw [filter_eq_self.mpr, Nat.card_Ioc]
    intro n hn good
    have sn : n∈S := mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨bm.trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩,good⟩
    exact (not_lt_of_ge (le_max' A n (mem_insert_of_mem sn))) (mem_Ioc.mp hn).1
  rcases last with eq|hit
  · simpa [eq] using (show L≤(certified a b B:ℝ) by rw [full,eq]; exact length)
  have win := mem_Ioc.mp (mem_filter.mp hit).1
  obtain ⟨X,hx,xm,paid⟩ := pay b win.1 win.2 (mem_filter.mp hit).2
  have gain := near_gain ha hx (xm.trans bm) (mem_filter.mp hit).2
  have left : certified a X M≤M-X := by
    unfold certified
    exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ioc])
  rw [certified_split a xm bm, Nat.cast_add] at gain
  rw [certified_split a bm bb, full, Nat.cast_add]
  have low : (certified a X M:ℝ)≤((M-X:ℕ):ℝ) := by exact_mod_cast left
  linarith only [paid,gain,low]

/-- At a dyadic window the odd last endpoint costs at most one starting site. -/
theorem dyadic {M : ℕ} (big : 24≤M)
    (sizes : ∀ X, M/2≤X → X≤M → 1000≤rothNumberNat X ∧ 10000*rothNumberNat X≤X) :
    937*(M-1) ≤ 6000*certified (1/16) M (2*M) := by
  have main : (937:ℝ)*((M-1:ℕ):ℝ)/6000 ≤ certified (1/16) M (2*M) := by
    apply adaptive (by norm_num) (by omega)
    · rw [show 2*M-M=M by omega]
      have h : ((M-1:ℕ):ℝ)≤M := by exact_mod_cast Nat.sub_le M 1
      linarith [Nat.cast_nonneg (α:=ℝ) M]
    intro b mb bb _
    let X := b/2
    have xlo : M/2≤X := by dsimp [X]; omega
    have xhi : X≤M := by dsimp [X]; omega
    have hx : 12≤X := by omega
    obtain ⟨large,small⟩ := sizes X xlo xhi
    let P := charge (1/16) X
    have scale := Erdos142ShiftedContactGain.charge_milli large small
    change 937*(X:ℝ) ≤ 1000*P*rothNumberNat X at scale
    have pp : 0≤P := by
      by_contra! h
      have neg := mul_neg_of_neg_of_pos (show 1000*P<0 by linarith) (show (0:ℝ)<rothNumberNat X by exact_mod_cast (show 0<rothNumberNat X by omega))
      linarith [Nat.cast_nonneg X (α:=ℝ)]
    have growth := (Erdos142Growth.doubling X hx).trans
      (Nat.mul_le_mul_left 6 (rothNumberNat.mono (show 2*X≤b by dsimp [X]; omega)))
    have grow : 7*(rothNumberNat X:ℝ)≤6*rothNumberNat b := by exact_mod_cast growth
    have balance : 937*(M-1)+6000*(M-X) ≤ 6000*(2*M-b)+937*X := by dsimp [X]; omega
    have bal : (937:ℝ)*((M-1:ℕ):ℝ)+6000*((M-X:ℕ):ℝ) ≤ 6000*((2*M-b:ℕ):ℝ)+937*X := by exact_mod_cast balance
    refine ⟨X,by omega,xhi,?_⟩
    change _ ≤ _ + P*_
    nlinarith only [bal,scale,mul_le_mul_of_nonneg_left grow pp]
  have r : (937:ℝ)*((M-1:ℕ):ℝ)≤6000*certified (1/16) M (2*M) := by linarith
  exact_mod_cast r

open Asymptotics Filter in
theorem eventual_dyadic : ∃ t : ℕ, ∀ n ≥ t,
    937*(n-1) ≤ 6000*certified (1/16) n (2*n) := by
  have roth := rothNumberNat_isLittleO_id
  simp only [isLittleO_iff, eventually_atTop, RCLike.norm_natCast] at roth
  obtain ⟨t,ht⟩ := roth (show (0:ℝ)<1/10000 by norm_num)
  let T := max t (3^10)
  refine ⟨2*T+24,?_⟩
  intro n hn
  apply dyadic (by omega)
  intro x hx _
  have lower : T≤x := by omega
  have small := ht x ((le_max_left t (3^10)).trans lower)
  have sr : 10000*(rothNumberNat x:ℝ) ≤ x := by linarith only [small]
  have free : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have pos : 1 ≤ rothNumberNat 1 := free.le_rothNumberNat {0} (by decide) (by decide)
  have base := Erdos142ContactDilations.ternary 10 1
  have mono := rothNumberNat.mono ((le_max_right t (3^10)).trans lower)
  norm_num at base mono
  have bound : 1000 ≤ rothNumberNat x := calc
    1000 ≤ 1024*rothNumberNat 1 := (by calc
      1000 ≤ 1024*1 := by decide
      _ ≤ _ := Nat.mul_le_mul_left _ pos)
    _ ≤ _ := base.trans mono
  exact ⟨bound,by exact_mod_cast sr⟩

#print axioms eventual_dyadic
#print axioms near_gain
#print axioms adaptive
#print axioms dyadic
end Erdos142LastContactGain
