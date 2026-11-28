import Mathlib

open Finset
namespace Erdos142BalancedSplit

/-- No zero or unit midpoint defect on three distinct sites. -/
def Robust (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → b ≠ c → a ≠ c →
    1 < |(a : ℤ)+c-2*b|

/-- The positions at which the floored line crosses an integer. -/
noncomputable def height (u v : ℝ) (i : ℕ) : ℤ := ⌊u*i+v⌋
noncomputable def picks (u v : ℝ) (B : Finset ℕ) : Finset ℕ := by
  classical
  exact B.filter fun i => height u v i < height u v (i+1)

private theorem step_bounds {u v : ℝ} (hu : 0<u) (hu' : u<1) (i : ℕ) :
    height u v i ≤ height u v (i+1) ∧ height u v (i+1) ≤ height u v i + 1 := by
  have lo := Int.floor_le (u*(i:ℝ)+v)
  have hi := Int.lt_floor_add_one (u*(i:ℝ)+v)
  have lo' := Int.floor_le (u*((i+1:ℕ):ℝ)+v)
  have hi' := Int.lt_floor_add_one (u*((i+1:ℕ):ℝ)+v)
  push_cast at lo' hi'
  unfold height
  constructor
  · apply Int.floor_le_floor
    push_cast; linarith
  · rw [←Int.floor_add_one]
    apply Int.floor_le_floor
    push_cast; linarith

private theorem height_strict {u v : ℝ} (hu : 0<u) {B : Finset ℕ}
    {i j : ℕ} (hi : i ∈ picks u v B) (hij : i<j) :
    height u v i < height u v j := by
  classical
  have up := (mem_filter.mp hi).2
  exact up.trans_le (Int.floor_le_floor (by
    have t : ((i+1:ℕ):ℝ) ≤ j := by exact_mod_cast hij
    linarith [mul_le_mul_of_nonneg_left t hu.le]))

/-- Every Beatty sample has at most the genuine interval Roth number of its length. -/
theorem pick_bound (B : Finset ℕ) (n m : ℕ) (sub : B ⊆ range n) (rob : Robust B)
    {u v : ℝ} (hu : 0<u) (start : height u v 0=0)
    (finish : height u v n=(m:ℤ)) : (picks u v B).card ≤ rothNumberNat m := by
  classical
  let S := picks u v B
  let f := fun i => (height u v i).toNat
  have NN (i : ℕ) : 0 ≤ height u v i := by
    rw [←start]; apply Int.floor_le_floor; simp; positivity
  have castf (i : ℕ) : (f i : ℤ)=height u v i := by exact Int.toNat_of_nonneg (NN i)
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro i hi j hj eq
    have eqh := congrArg (fun a : ℕ => (a:ℤ)) eq
    simp only [castf] at eqh
    rcases lt_trichotomy i j with h|h|h
    · exact (ne_of_lt (height_strict hu hi h) eqh).elim
    · exact h
    · exact (ne_of_lt (height_strict hu hj h) eqh.symm).elim
  have bounds {i : ℕ} (hi : i ∈ S) :
      u*(i:ℝ)+v < (height u v i : ℝ)+1 ∧
      (height u v i : ℝ)+1 ≤ u*(i:ℝ)+v+u := by
    refine ⟨Int.lt_floor_add_one _,?_⟩
    have h : height u v i + 1 ≤ height u v (i+1) := (mem_filter.mp hi).2
    have a : (height u v i:ℝ)+1 ≤ (height u v (i+1):ℝ) := by exact_mod_cast h
    have b := Int.floor_le (u*((i+1:ℕ):ℝ)+v)
    change (height u v (i+1):ℝ) ≤ _ at b
    push_cast at b
    linarith
  have free : ThreeAPFree (↑(S.image f) : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    by_contra neq
    have hab : a ≠ b := by intro he; subst b; omega
    have hbc : b ≠ c := by intro he; subst c; omega
    have hac : a ≠ c := by intro he; subst c; omega
    have defect := rob a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1 hab hbc hac
    have eqℤ : (f a:ℤ)+(f c:ℤ)=(f b:ℤ)+(f b:ℤ) := by exact_mod_cast eq
    simp only [castf] at eqℤ
    have eqℝ : (height u v a:ℝ)+(height u v c:ℝ)=(height u v b:ℝ)+(height u v b:ℝ) := by exact_mod_cast eqℤ
    obtain ⟨ha₁,ha₂⟩ := bounds ha
    obtain ⟨hb₁,hb₂⟩ := bounds hb
    obtain ⟨hc₁,hc₂⟩ := bounds hc
    have lo : -2 < (a:ℝ)+c-2*b := by
      apply (lt_of_mul_lt_mul_left _ hu.le)
      linarith only [eqℝ,ha₂,hc₂,hb₁]
    have hi : (a:ℝ)+c-2*b < 2 := by
      apply (lt_of_mul_lt_mul_left _ hu.le)
      linarith only [eqℝ,ha₁,hc₁,hb₂]
    have i₁ : -2 < (a:ℤ)+c-2*b := by exact_mod_cast lo
    have i₂ : (a:ℤ)+c-2*b < 2 := by exact_mod_cast hi
    exact (not_lt_of_ge (abs_le.mpr ⟨by omega,by omega⟩)) defect
  have inside : ∀ j ∈ S.image f, j < m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have ilt := mem_range.mp (sub (mem_filter.mp hi).1)
    have t := height_strict hu hi ilt
    rw [finish,←castf] at t
    exact_mod_cast t
  exact free.le_rothNumberNat _ inside (card_image_of_injOn inj)

/-- The gap occupies the half-open interval [t,t+h). -/
def Outside (t h x : ℕ) : Prop := x < t ∨ t+h ≤ x

/-- Exactly the ordered triples turned into progressions by closing the given gap. -/
def Cross (t h a b c : ℕ) : Prop :=
  a < b ∧ b < c ∧ ((b < t ∧ t+h ≤ c ∧ a+c = 2*b+h) ∨
                      (a < t ∧ t+h ≤ b ∧ a+c+h = 2*b))

private def closeGap (t h i : ℕ) : ℕ := if i < t then i else i-h

private theorem close_strict {t h a b : ℕ} (ha : Outside t h a)
    (hb : Outside t h b) (lt : a < b) : closeGap t h a < closeGap t h b := by
  unfold Outside at ha hb
  unfold closeGap
  split_ifs <;> omega

/-- Any remaining set outside a cut with no crossing witness has size at most R(n-h). -/
theorem close_gap_bound {n t h : ℕ} (fit : t+h ≤ n) (A : Finset ℕ)
    (sub : A ⊆ range n) (free : ThreeAPFree (↑A : Set ℕ))
    (outside : ∀ a ∈ A, Outside t h a)
    (noCross : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ Cross t h a b c) :
    A.card ≤ rothNumberNat (n-h) := by
  classical
  let f := closeGap t h
  have strict {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) : f a < f b :=
    close_strict (outside _ ha) (outside _ hb) hab
  have inj : Set.InjOn f (↑A : Set ℕ) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact (ne_of_lt (strict ha hb lt) eq).elim
    · exact same
    · exact (ne_of_lt (strict hb ha gt) eq.symm).elim
  have ordered {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
      (hac : a < c) (eq : f a + f c = f b + f b) : False := by
    have sep := strict ha hc hac
    have ab : a < b := by
      by_contra! bad
      rcases lt_or_eq_of_le bad with lt|same
      · have := strict hb ha lt; omega
      · subst b; omega
    have bc : b < c := by
      by_contra! bad
      rcases lt_or_eq_of_le bad with lt|same
      · have := strict hc hb lt; omega
      · subst b; omega
    have orig : a+c ≠ b+b := by
      intro e
      exact (ne_of_lt hac) (threeAPFree_iff_eq_right.mp free ha hb hc e)
    apply noCross _ ha _ hb _ hc
    refine ⟨ab,bc,?_⟩
    have aa := outside _ ha
    have bb := outside _ hb
    have cc := outside _ hc
    unfold Outside at aa bb cc
    dsimp [f,closeGap] at eq
    split_ifs at eq <;> omega
  have imageFree : ThreeAPFree (↑(A.image f) : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    rcases lt_trichotomy a c with lt|same|gt
    · exact (ordered ha hb hc lt eq).elim
    · rw [same]
    · exact (ordered hc hb ha gt (by omega)).elim
  apply imageFree.le_rothNumberNat _ _ (card_image_of_injOn inj)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have bound := mem_range.mp (sub hi)
  have side := outside _ hi
  unfold Outside at side
  dsimp [f,closeGap]
  split_ifs <;> omega

/-- A cut outside a rank-exceeding set forces a triple of the exact cut length,
    with the cut in its longer gap. -/
theorem gap_witness {n t h : ℕ} (fit : t+h ≤ n) (A : Finset ℕ)
    (sub : A ⊆ range n) (free : ThreeAPFree (↑A : Set ℕ))
    (outside : ∀ a ∈ A, Outside t h a) (exceeds : rothNumberNat (n-h) < A.card) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, Cross t h a b c := by
  by_contra! none
  exact (Nat.not_le_of_lt exceeds) (close_gap_bound fit A sub free outside none)

private theorem complementary_height {u v : ℝ} {i : ℕ}
    (nonint : (height u v i : ℝ) < u*i+v) :
    height (1-u) (1-v) i = (i:ℤ) - height u v i := by
  have upper := Int.lt_floor_add_one (u*(i:ℝ)+v)
  change _ < (height u v i:ℝ)+1 at upper
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

/-- Bounds both color classes, with the exact sum of the two counts. -/
theorem split_counts {n m : ℕ} (hm : m ≤ n) (B : Finset ℕ)
    (sub : B ⊆ range n) (rob : Robust B) {u v : ℝ}
    (hu : 0 < u) (hu' : u < 1) (start : height u v 0 = 0)
    (finish : height u v n = (m:ℤ))
    (generic : ∀ i ≤ n, (height u v i:ℝ) < u*i+v) :
    (picks u v B).card ≤ rothNumberNat m ∧
    (picks (1-u) (1-v) B).card ≤ rothNumberNat (n-m) ∧
    (picks u v B).card + (picks (1-u) (1-v) B).card = B.card := by
  classical
  have comp (i : ℕ) (hi : i ≤ n) := complementary_height (generic i hi)
  refine ⟨pick_bound B n m sub rob hu start finish, ?_, ?_⟩
  · apply pick_bound B n (n-m) sub rob (by linarith)
    · rw [comp 0 (by omega),start]; norm_num
    · rw [comp n le_rfl,finish,Nat.cast_sub hm]
  · have opp : picks (1-u) (1-v) B =
        B.filter (fun i => ¬ height u v i < height u v (i+1)) := by
      ext i
      simp only [picks,mem_filter]
      by_cases hi : i ∈ B
      · have h := mem_range.mp (sub hi)
        simp only [hi,true_and]
        rw [comp i (by omega),comp (i+1) (by omega)]
        have h' := step_bounds (v:=v) hu hu' i
        push_cast
        omega
      · simp [hi]
    rw [opp]
    exact B.card_filter_add_card_filter_not _

/-- Every positive cut length up to a particular empty interval's length has a witness
    in every maximizer at a strict jump of the Roth number. -/
theorem all_gap_lengths_at_jump {n t H : ℕ} (fit : t+H ≤ n) (A : Finset ℕ)
    (sub : A ⊆ range n) (free : ThreeAPFree (↑A : Set ℕ))
    (outside : ∀ a ∈ A, Outside t H a) (size : A.card = rothNumberNat n)
    (jump : rothNumberNat (n-1) < rothNumberNat n) :
    ∀ h, 0 < h → h ≤ H → ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, Cross t h a b c := by
  intro h pos le
  apply gap_witness (by omega : t+h ≤ n) A sub free
  · intro a ha
    have := outside a ha
    unfold Outside at *
    omega
  · rw [size]
    exact (rothNumberNat.monotone (show n-h ≤ n-1 by omega)).trans_lt jump

private theorem floor_sum (n : ℕ) (hn : 0 < n) (k : ℕ) :
    (∑ r ∈ range n, ⌊((k:ℝ)+r)/n⌋) = (k:ℤ) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_add]
    apply Finset.sum_eq_zero
    intro r hr
    apply Int.floor_eq_iff.mpr
    constructor
    · push_cast; positivity
    · have small : (r:ℝ) < n := by exact_mod_cast mem_range.mp hr
      push_cast; simpa using (div_lt_one pos).mpr small
  | succ k ih =>
    let F := fun r : ℕ => ⌊((k:ℝ)+r)/n⌋
    have tel : (∑ r ∈ range n, F (r+1)) + F 0 = (∑ r ∈ range n, F r) + F n := by
      rw [←Finset.sum_range_succ',←Finset.sum_range_succ]
    have endp : F n = F 0 + 1 := by
      dsimp [F]
      rw [add_div,div_self (ne_of_gt pos),Int.floor_add_one]
      simp
    have shift (r : ℕ) : ⌊(((k+1:ℕ):ℝ)+r)/n⌋ = F (r+1) := by
      dsimp [F]; push_cast; ring_nf
    simp_rw [shift]
    change ∑ r ∈ range n, F r = _ at ih
    push_cast; omega

/-- Exact contraction at every shorter length, without removing adjacent pairs. -/
theorem rational_rank_bound {n m : ℕ} (pos : 0 < m) (short : m < n)
    (B : Finset ℕ) (sub : B ⊆ range n) (rob : Robust B) :
    m * B.card ≤ n * rothNumberNat m := by
  classical
  have hn : 0 < n := by omega
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  let u := (m:ℝ)/n
  let v := fun r : ℕ => (r:ℝ)/n
  have hu : 0 < u := div_pos (by exact_mod_cast pos) npos
  have hu' : u < 1 := (div_lt_one npos).mpr (by exact_mod_cast short)
  have asfloor (i r : ℕ) : height u (v r) i = ⌊(((m*i:ℕ):ℝ)+r)/n⌋ := by
    unfold height u v
    congr 1; push_cast; ring
  have total (i : ℕ) : (∑ r ∈ range n, height u (v r) i) = (m*i:ℕ) := by
    simp_rw [asfloor]; exact floor_sum n hn (m*i)
  have cap (r : ℕ) (hr : r ∈ range n) : (picks u (v r) B).card ≤ rothNumberNat m := by
    apply pick_bound B n m sub rob hu
    · unfold height u v
      simp only [Nat.cast_zero,mul_zero,zero_add]
      apply Int.floor_eq_iff.mpr
      have small : (r:ℝ) < n := by exact_mod_cast mem_range.mp hr
      constructor
      · push_cast; positivity
      · push_cast; simpa using (div_lt_one npos).mpr small
    · unfold height u v
      rw [div_mul_cancel₀ _ (ne_of_gt npos)]
      apply Int.floor_eq_iff.mpr
      have small : (r:ℝ) < n := by exact_mod_cast mem_range.mp hr
      have nonneg : 0 ≤ (r:ℝ)/n := by positivity
      have upper := (div_lt_one npos).mpr small
      push_cast; constructor <;> linarith
  have count (r : ℕ) :
      (∑ i ∈ B, (height u (v r) (i+1) - height u (v r) i)) = ((picks u (v r) B).card:ℤ) := by
    unfold picks
    rw [Finset.card_filter]
    push_cast
    apply sum_congr rfl
    intro i _
    have step := step_bounds (v:=v r) hu hu' i
    split_ifs <;> omega
  have zn : (m:ℤ)*B.card ≤ (n:ℤ)*rothNumberNat m := calc
    _ = ∑ i ∈ B, ∑ r ∈ range n, (height u (v r) (i+1) - height u (v r) i) := by
      have each (i : ℕ) : (∑ r ∈ range n, (height u (v r) (i+1) - height u (v r) i)) = (m:ℤ) := by
        rw [sum_sub_distrib,total,total]; push_cast; ring
      simp_rw [each]; simp [mul_comm]
    _ = ∑ r ∈ range n, ∑ i ∈ B, (height u (v r) (i+1) - height u (v r) i) := sum_comm
    _ ≤ ∑ _r ∈ range n, (rothNumberNat m:ℤ) := by
      apply sum_le_sum
      intro r hr; rw [count]; exact_mod_cast cap r hr
    _ = _ := by simp
  exact_mod_cast zn

end Erdos142BalancedSplit

#print axioms Erdos142BalancedSplit.pick_bound

#print axioms Erdos142BalancedSplit.close_gap_bound
#print axioms Erdos142BalancedSplit.gap_witness
#print axioms Erdos142BalancedSplit.split_counts
#print axioms Erdos142BalancedSplit.all_gap_lengths_at_jump
#print axioms Erdos142BalancedSplit.rational_rank_bound
