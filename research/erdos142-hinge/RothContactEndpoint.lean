import RothShiftedContactGain
import RothNineteenUpper

open Finset Erdos142DyadicContactGaps

namespace Erdos142ContactEndpoint

theorem certified_split (a : ℝ) {X M B : ℕ} (xm : X ≤ M) (mb : M ≤ B) :
    certified a X B = certified a X M + certified a M B := by
  classical
  unfold certified
  rw [← Ioc_union_Ioc_eq_Ioc xm mb, filter_union, card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro n left right
  exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp left).1).2)
    (mem_Ioc.mp (mem_filter.mp right).1).1

/-- To rule out at most s certified sites through B, a rank witness at B-s
itself suffices. Deduct just the certified sites preceding the target window. -/
theorem of_endpoint_gain {a : ℝ} {X M Y B s l : ℕ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hx : 0 < X) (xm : X ≤ M) (mb : M ≤ B) (pos : 0 ≤ charge a X)
    (budget : certified a X M + l ≤ s+1)
    (space : Y+s ≤ B) (gain : (s:ℝ) < charge a X*((rothNumberNat Y:ℝ)-rothNumberNat X)) :
    l ≤ certified a M B := by
  by_contra! few
  obtain ⟨g,_,size,paid⟩ := tail_charge ha hx (xm.trans mb)
  have cut := certified_split a xm mb
  have cap : certified a X B ≤ s := by omega
  have monotone : (rothNumberNat Y:ℝ) ≤ rothNumberNat (B-g) := by
    exact_mod_cast rothNumberNat.mono (show Y ≤ B-g by omega)
  have real : (certified a X B:ℝ) ≤ s := by exact_mod_cast cap
  nlinarith only [gain,paid,real,Nat.cast_nonneg g (α:=ℝ),mul_le_mul_of_nonneg_left monotone pos]

/-- A common denominator and the residue of the right endpoint determine the
gap between both floors exactly, even when the numerators have different phases. -/
theorem floor_gap {x b v s : ℕ} (hv : 0 < v) :
    x/v+s ≤ b/v ↔ x+v*s+b%v < b+v := by
  have eq := Nat.mod_add_div b v
  constructor
  · intro step
    have r := Nat.mod_lt x hv
    have decomp := Nat.mod_add_div x v
    have scaled := Nat.mul_le_mul_left v step
    rw [Nat.mul_add] at scaled
    omega
  · intro step
    by_contra! bad
    have scaled := Nat.mul_le_mul_left v (show b/v+1 ≤ x/v+s by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at scaled
    have decomp := Nat.mod_add_div x v
    omega


private theorem count_from_growth {X h k q Y B : ℕ} (hq : 0 < q)
    (rank : 1 ≤ rothNumberNat X) (sparse : 4*rothNumberNat X ≤ X)
    (gain : (q+1)*rothNumberNat X ≤ q*rothNumberNat Y) (cost : 2*q*(h+k) < X)
    (mb : X+h ≤ B) (room : Y+(h+k) ≤ B) : k+1 ≤ certified (1/16) (X+h) B := by
  have hx : 0 < X := by omega
  have left_count : certified (1/16) X (X+h) ≤ h := by
    classical
    unfold certified
    exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
  have hp := Erdos142ContactDilations.charge_half rank sparse
  have rp : (0:ℝ) < rothNumberNat X := by exact_mod_cast (show 0<rothNumberNat X by omega)
  have pp : 0 ≤ charge (1/16) X := by
    by_contra! neg
    nlinarith only [hp,mul_neg_of_neg_of_pos neg rp,Nat.cast_nonneg X (α:=ℝ)]
  apply of_endpoint_gain (X:=X) (Y:=Y) (s:=h+k) (by norm_num) hx (by omega : X≤X+h) mb pp
    (by omega) room
  have growth : ((q:ℝ)+1)*rothNumberNat X ≤ q*rothNumberNat Y := by exact_mod_cast gain
  have strict : 2*(q:ℝ)*((h+k:ℕ):ℝ) < X := by exact_mod_cast cost
  apply lt_of_mul_lt_mul_left (a:=2*(q:ℝ)) _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left growth pp,hp,strict]

/-- Uniform local rank gain on an affine grid. The two budgets are integral.
The floor may represent either rounding convention via the common phase p. -/
theorem affine_gain {u v p q X h k : ℕ} (hv : 0 < v) (uv : v ≤ u) (hq : 0 < q)
    (rank : 1 ≤ rothNumberNat X) (sparse : 4*rothNumberNat X ≤ X)
    (gain : (q+1)*rothNumberNat X ≤ q*rothNumberNat ((u*X+p)/v))
    (cost : 2*q*(h+k) < X)
    (right : v*k+(u*(X+h)+p)%v < (u-v)*h+v) :
    k+1 ≤ certified (1/16) (X+h) ((u*(X+h)+p)/v) := by
  let M := X+h
  let B := (u*M+p)/v
  let Y := (u*X+p)/v
  have mul_bound : M*v ≤ u*M := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right M uv
  have mb : M ≤ B := (Nat.le_div_iff_mul_le hv).mpr (mul_bound.trans (Nat.le_add_right _ _))
  have room : Y+(h+k) ≤ B := by
    apply (floor_gap hv).mpr
    change u*X+p+v*(h+k)+(u*(X+h)+p)%v < u*(X+h)+p+v
    have split : (u-v)*h+v*h=u*h := by rw [← Nat.add_mul,Nat.sub_add_cancel uv]
    simp only [Nat.mul_add] at right ⊢
    omega
  exact count_from_growth hq rank sparse gain cost mb room

/-- Exact condition on the surplus when the right residue can take any
value below the denominator. The worst residue is v-1. -/
theorem all_residues {v z w : ℕ} (hv : 0 < v) :
    (∀ r < v, z+r < w+v) ↔ z ≤ w := by
  constructor
  · intro test
    have := test (v-1) (by omega)
    omega
  · omega

/-- No residue is needed in this version. Any ratio u/v at least one is
permitted, subject to the supplied rank gain at the earlier endpoint. -/
theorem phase_free_gain {u v p q X h k : ℕ} (hv : 0 < v) (uv : v ≤ u) (hq : 0 < q)
    (rank : 1 ≤ rothNumberNat X) (sparse : 4*rothNumberNat X ≤ X)
    (gain : (q+1)*rothNumberNat X ≤ q*rothNumberNat ((u*X+p)/v))
    (cost : 2*q*(h+k) < X) (width : v*k ≤ (u-v)*h) :
    k+1 ≤ certified (1/16) (X+h) ((u*(X+h)+p)/v) :=
  affine_gain hv uv hq rank sparse gain cost
    ((all_residues hv).mpr width _ (Nat.mod_lt _ hv))

/-- The phase-independent rule also applies to every real dilation. -/
theorem real_dilation {lam phase : ℝ} {q X h k : ℕ} (slope : 1 ≤ lam) (hp : 0 ≤ phase)
    (hq : 0 < q) (rank : 1 ≤ rothNumberNat X) (sparse : 4*rothNumberNat X ≤ X)
    (gain : (q+1)*rothNumberNat X ≤ q*rothNumberNat ⌊lam*X+phase⌋₊)
    (cost : 2*q*(h+k) < X) (width : (k:ℝ) ≤ (lam-1)*h) :
    k+1 ≤ certified (1/16) (X+h) ⌊lam*(X+h)+phase⌋₊ := by
  have nn : 0 ≤ lam*X+phase := by positivity
  apply count_from_growth hq rank sparse gain cost
  · apply Nat.le_floor
    rw [Nat.cast_add]
    nlinarith only [mul_le_mul_of_nonneg_right slope
      (show (0:ℝ) ≤ (X:ℝ)+h by positivity),hp]
  · apply Nat.le_floor
    push_cast
    nlinarith only [Nat.floor_le nn,width]

/-- Both lengths in the first two-site improvement found in the rank table
are certified. Only the previously verified rank at 19 and a lower bound at 20 enter. -/
theorem twenty_and_twenty_one : certified (1/16) 19 21 = 2 := by
  have lower : 9 ≤ rothNumberNat 20 := by
    let A : Finset ℕ := {0,1,5,6,8,13,14,17,19}
    have free : ThreeAPFree (↑A : Set ℕ) := threeAPFree_iff_eq_right.mpr (by decide)
    exact free.le_rothNumberNat A (by decide) (by decide)
  have price : 1 < charge (1/16) 19 := by
    rw [charge,Erdos142FutureRecords.at_nineteen]
    norm_num
  have amount : (1:ℝ) ≤ (rothNumberNat 20:ℝ)-rothNumberNat 19 := by
    rw [Erdos142FutureRecords.at_nineteen]
    have bound : (9:ℝ) ≤ rothNumberNat 20 := by exact_mod_cast lower
    change (1:ℝ) ≤ (rothNumberNat 20:ℝ)-8
    linarith only [bound]
  apply Nat.le_antisymm
  · classical
    unfold certified
    exact (card_le_card (filter_subset _ _)).trans (by decide)
  · apply of_endpoint_gain (X:=19) (Y:=20) (s:=1) (by norm_num) (by decide) le_rfl
      (by decide) (by linarith only [price]) (by simp [certified]) (by decide)
    rw [Nat.cast_one]
    exact price.trans_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left amount (by linarith only [price] : 0 ≤ charge (1/16) 19))


open Asymptotics Filter Erdos142TunedNumeric in
/-- The subgolden certificate rounds its site count upwards at every
sufficiently large starting length, including every nonzero residue. -/
theorem subgolden_count : ∃ t : ℕ, ∀ n ≥ t,
    n ≤ (6*D+2)*certified (1/16) n ((B+1)*n/A) := by
  have roth := rothNumberNat_isLittleO_id
  simp only [isLittleO_iff, eventually_atTop, RCLike.norm_natCast] at roth
  obtain ⟨t,ht⟩ := roth (show (0:ℝ) < 1/4 by norm_num)
  let d := 6*D+2
  have four : 4 ≤ d := by decide +kernel
  have den : 0 < A := by decide +kernel
  have slope : 3*A ≤ 2*(B+1) := by decide +kernel
  refine ⟨2*(t+A+1),?_⟩
  intro n hn
  let k := (n-1)/d
  let X := n-2*k
  have base : d*k ≤ n-1 := by simpa [k,Nat.mul_comm] using Nat.div_mul_le_self (n-1) d
  have half := (Nat.mul_le_mul_right k four).trans base
  have cut : X+2*k=n := by dsimp [X]; omega
  have big : A≤X := by omega
  have little := ht X (by omega)
  have sr : 4*rothNumberNat X ≤ X := by
    exact_mod_cast (show 4*(rothNumberNat X:ℝ) ≤ X by linarith only [little])
  have free : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have rank : 1 ≤ rothNumberNat X := free.le_rothNumberNat {0}
    (by intro i hi; simp only [mem_singleton] at hi; omega) (by decide)
  have cost : 2*D*(2*k+k) < X := by
    change (6*D+2)*k ≤ n-1 at base
    have top : (6*D+2)*k < n := by omega
    nlinarith only [top,cut]
  have width : A*k ≤ (B+1-A)*(2*k) :=
    (Nat.mul_le_mul_right k (by omega : A≤2*(B+1-A))).trans_eq (by ac_rfl)
  have gain := Erdos142TunedRoth.nearby_floor_growth X big
  have sites := phase_free_gain (u:=B+1) (v:=A) (p:=0) (h:=2*k) (k:=k)
    den (by omega) (by decide +kernel : 0<D) rank sr (by simpa only [Nat.add_zero] using gain) cost width
  rw [cut,Nat.add_zero] at sites
  have rem := Nat.mod_lt (n-1) (show 0<d by omega)
  have decomp := Nat.mod_add_div (n-1) d
  have up : n ≤ d*(k+1) := by rw [Nat.mul_add,Nat.mul_one]; dsimp [k]; omega
  exact up.trans (Nat.mul_le_mul_left d sites)

end Erdos142ContactEndpoint

#print axioms Erdos142ContactEndpoint.certified_split
#print axioms Erdos142ContactEndpoint.of_endpoint_gain
#print axioms Erdos142ContactEndpoint.floor_gap
#print axioms Erdos142ContactEndpoint.affine_gain
#print axioms Erdos142ContactEndpoint.twenty_and_twenty_one
#print axioms Erdos142ContactEndpoint.all_residues
#print axioms Erdos142ContactEndpoint.phase_free_gain
#print axioms Erdos142ContactEndpoint.real_dilation
#print axioms Erdos142ContactEndpoint.subgolden_count
