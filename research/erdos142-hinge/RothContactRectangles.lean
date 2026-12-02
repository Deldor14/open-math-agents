import RothDyadicContactGaps
import Mathlib.Combinatorics.Pigeonhole

open Finset Erdos142ContactCount Erdos142DyadicContactGaps
namespace Erdos142ContactRectangles

/-- A single shorter rank witness works throughout the length/defect triangle. -/
theorem witness {a : ℝ} {n d : ℕ} (outside : ¬Near a n)
    (width : (d:ℝ)*rothNumberNat n ≤ a*n) :
    ∃ m : ℕ, 0 < m ∧ m≤n ∧ (n+d)*rothNumberNat m < m*rothNumberNat n := by
  unfold Near at outside
  push Not at outside
  obtain ⟨m,hm,mn,strict⟩ := outside
  refine ⟨m,hm,mn,?_⟩
  by_contra! h
  have hc : (m:ℝ)*rothNumberNat n ≤ (n+d)*rothNumberNat m := by exact_mod_cast h
  nlinarith only [strict, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (rothNumberNat n) (α:=ℝ)),
    mul_le_mul_of_nonneg_right width (Nat.cast_nonneg (rothNumberNat m) (α:=ℝ))]

def Defect (A : Finset ℕ) (h : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ |(x:ℤ)+z-2*y| = (h:ℤ)

def Robust (n j H : ℕ) : Prop :=
  ¬Contact (n+j) ∧ ∀ A : Finset ℕ, A ⊆ range (n+j) → ThreeAPFree (↑A : Set ℕ) →
    rothNumberNat n ≤ A.card → ∀ h : ℕ, 0<h → h≤H → Defect A h

theorem triangle {m n d j H : ℕ} (hm : 0 < m) (mn : m≤n)
    (bench : (n+d)*rothNumberNat m < m*rothNumberNat n)
    (steps : j+(H-1)≤d) : Robust n j H := by
  constructor
  · intro hit
    have le := Erdos142JointContacts.actual_record hit m hm (by omega)
    have lifted := Nat.mul_le_mul_left m (rothNumberNat.mono (show n≤n+j by omega))
    have top := Nat.mul_le_mul_right (rothNumberNat m) (show n+j≤n+d by omega)
    omega
  · intro A fit free size h pos small
    apply Erdos142AllDefectContraction.forced_defect (by omega) pos hm (by omega) A fit free
    exact (Nat.mul_le_mul_right _ (show n+j-1+h≤n+d by omega)).trans_lt
      (bench.trans_le (Nat.mul_le_mul_left _ size))

theorem common_residue (S : Finset ℕ) (k : ℕ) (pos : 0<k) :
    ∃ b<k, S.card ≤ k*(S.filter (fun n => n%k=b)).card := by
  by_cases zero : S.card=0
  · exact ⟨0,pos,by rw [zero]; omega⟩
  let q := (S.card-1)/k
  have bound : k*q ≤ S.card-1 := by
    simpa [q,Nat.mul_comm] using Nat.div_mul_le_self (S.card-1) k
  obtain ⟨b,hb,count⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=S) (t:=range k) (f:=fun n => n%k) (n:=q)
    (fun n _ => mem_range.mpr (Nat.mod_lt n pos)) (by rw [card_range]; omega)
  refine ⟨b,mem_range.mp hb,?_⟩
  have rem := Nat.mod_lt (S.card-1) pos
  have eq := Nat.mod_add_div (S.card-1) k
  have enough := Nat.mul_le_mul_left k (show q+1 ≤ _ by exact count)
  rw [Nat.mul_add,Nat.mul_one] at enough
  dsimp [q] at enough
  omega

theorem separate {s t w : ℕ} (st : s<t) (eq : s%(w+1)=t%(w+1)) :
    s+w<t := by
  have congr : Nat.ModEq (w+1) s t := eq
  have sep := congr.add_le_of_lt st
  omega

/-- Pick whole equal-length intervals in one residue class. All their sites
are nonrecords, and at every site the original rank suffices for all defects. -/
theorem rectangles {M w : ℕ} (big : 12 ≤ M) (many : 100 ≤ rothNumberNat M)
    (sparse : 100*rothNumberNat M ≤ M) (width : 64*w*rothNumberNat M ≤ M) :
    ∃ T : Finset ℕ, ∃ b < w+1,
      M ≤ 26*((w+1)*T.card+w) ∧
      ∀ n ∈ T, M<n ∧ n+w≤2*M ∧ n%(w+1)=b ∧
        ∀ j ≤ w, Robust n j (w+1) := by
  classical
  let S := (Ioc M (2*M)).filter (fun n => ¬Near (1/16) n)
  let V := S.filter (fun n => n+w≤2*M)
  have size := sixteenth big many sparse
  change (M:ℝ)/26 ≤ S.card at size
  have sz : M ≤ 26*S.card := by exact_mod_cast (show (M:ℝ) ≤ 26*S.card by linarith only [size])
  have tail : S.filter (fun n => ¬(n+w≤2*M)) ⊆ Ioc (2*M-w) (2*M) := by
    intro n hn
    obtain ⟨hs,hi⟩ := mem_filter.mp hn
    have win := mem_Ioc.mp (mem_filter.mp hs).1
    exact mem_Ioc.mpr ⟨by omega,win.2⟩
  have cut := card_le_card tail
  rw [Nat.card_Ioc] at cut
  have total := card_filter_add_card_filter_not (s:=S) (p:=fun n => n+w≤2*M)
  change V.card + _ = S.card at total
  obtain ⟨b,hb,count⟩ := common_residue V (w+1) (by omega)
  let T := V.filter (fun n => n%(w+1)=b)
  change V.card ≤ (w+1)*T.card at count
  refine ⟨T,b,hb,by omega,?_⟩
  intro n hn
  obtain ⟨hv,modEq⟩ := mem_filter.mp hn
  obtain ⟨hs,edge⟩ := mem_filter.mp hv
  obtain ⟨win,test⟩ := mem_filter.mp hs
  obtain ⟨lo,hi⟩ := mem_Ioc.mp win
  have two : rothNumberNat n ≤ 2*rothNumberNat M :=
    (rothNumberNat.mono hi).trans (by simpa [two_mul] using rothNumberNat_add_le M M)
  have range' : 16*(2*w)*rothNumberNat n ≤ n := by
    have up := Nat.mul_le_mul_left (16*(2*w)) two
    nlinarith only [up,width,lo.le]
  have hcast : 16*((2*w:ℕ):ℝ)*rothNumberNat n ≤ n := by exact_mod_cast range'
  obtain ⟨m,hm,mn,bench⟩ := witness (d:=2*w) test (by linarith only [hcast])
  exact ⟨lo,edge,modEq,fun j hj => triangle hm mn bench (by omega)⟩

end Erdos142ContactRectangles

#print axioms Erdos142ContactRectangles.witness
#print axioms Erdos142ContactRectangles.triangle
#print axioms Erdos142ContactRectangles.common_residue
#print axioms Erdos142ContactRectangles.separate
#print axioms Erdos142ContactRectangles.rectangles
