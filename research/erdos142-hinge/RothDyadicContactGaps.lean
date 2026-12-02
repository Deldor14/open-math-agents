import RothJointContacts
import RothHeight
import RothGrowth

open Finset Erdos142ContactCount Erdos142JointContacts Erdos142DefectDensity
  Erdos142DefectFrequency

namespace Erdos142DyadicContactGaps

def Near (a : ℝ) (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ n →
    (i:ℝ)*(rothNumberNat n:ℝ)^2 ≤ (n:ℝ)*(rothNumberNat n+a)*rothNumberNat i

noncomputable def certified (a : ℝ) (M B : ℕ) : ℕ := by
  classical exact ((Ioc M B).filter (fun n => ¬Near a n)).card

theorem near_of_contact {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hit : Contact n) : Near a n := by
  intro i hi le
  have h : (i:ℝ)*rothNumberNat n ≤ (n:ℝ)*rothNumberNat i := by
    exact_mod_cast actual_record hit i hi le
  nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (rothNumberNat n) (α:=ℝ)),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) ha) (Nat.cast_nonneg (rothNumberNat i) (α:=ℝ))]

theorem near_of_missing {a : ℝ} {n : ℕ} (h : Marked a n) : Near a n := by
  obtain ⟨k,hk,w,A,fit,size,no⟩ := h
  intro i hi le
  exact marked_comparison hi le hk A fit no size w

private theorem rank_pos (n : ℕ) (hn : 0 < n) : (0:ℝ) < rothNumberNat n := by
  have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have one : 1 ≤ rothNumberNat n := by
    apply f.le_rothNumberNat
    · intro x hx; simp only [mem_singleton] at hx; omega
    · simp
  exact_mod_cast (show 0 < rothNumberNat n by omega)

private theorem holes_size (m : ℕ) (xs : List ℕ) (ord : (m::xs).Pairwise (· < ·)) :
    holes m xs + xs.length + m = xs.getLastD m := by
  induction xs generalizing m with
  | nil => simp [holes]
  | cons n rest ih =>
    have mn := (List.pairwise_cons.mp ord).1 n (by simp)
    have rest_count := ih n (List.pairwise_cons.mp ord).2
    have last : (n::rest).getLastD m=rest.getLastD n := by cases rest <;> rfl
    rw [last]; simp only [holes,List.length_cons]; omega

noncomputable def charge (a : ℝ) (M : ℕ) : ℝ :=
  M*(1-a)*(rothNumberNat M:ℝ)/((rothNumberNat M:ℝ)+a)^2-1

private theorem le_last {a x : ℕ} {l : List ℕ} (ord : (a::l).Pairwise (· < ·))
    (hx : x ∈ a::l) : x ≤ l.getLastD a := by
  induction l generalizing a x with
  | nil => simpa using (List.mem_singleton.mp hx).le
  | cons y ys ih =>
    rw [show (y::ys).getLastD a=ys.getLastD y by cases ys <;> rfl]
    obtain ⟨step,rest⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hx with rfl|later
    · exact (step y (by simp)).le.trans (ih rest (by simp : y ∈ y::ys))
    · exact ih rest later

/-- Every suffix after the last near-record is certified in full; rank
increases before it are charged to the other certified sites. -/
theorem tail_charge_endpoint {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M B : ℕ} (pos : 0 < M) (mb : M ≤ B) :
    ∃ g ≤ B-M, (Near a B → g=0) ∧ g ≤ certified a M B ∧
      (g:ℝ) + charge a M * ((rothNumberNat (B-g):ℝ)-rothNumberNat M) ≤ certified a M B := by
  classical
  let S := (Ioc M B).filter (Near a)
  let xs := S.sort
  have read {x : ℕ} (h : x ∈ xs) : M<x ∧ x≤B ∧ Near a x := by
    have mem : x ∈ S := by simpa [xs] using h
    obtain ⟨win,test⟩ := mem_filter.mp mem
    exact ⟨(mem_Ioc.mp win).1,(mem_Ioc.mp win).2,test⟩
  have ord : (M::xs).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun _ h => (read h).1,S.sortedLT_sort.pairwise⟩
  let r : ℝ := rothNumberNat M
  let K := (M:ℝ)*(1-a)*r/(r+a)^2
  have rp : 0 < r := rank_pos _ pos
  have charged := chain_bound rothNumberNat K M xs (by
    intro x hx y hy xy
    refine ⟨rothNumberNat.mono xy.le,?_⟩
    intro inc
    have cases' := List.mem_cons.mp hx
    have mx : M≤x := by rcases cases' with rfl|e; exact le_rfl; exact (read e).1.le
    have up := rank_pos x (by omega)
    have ru : r ≤ rothNumberNat x := by dsimp [r]; exact_mod_cast rothNumberNat.mono mx
    have prev : (M:ℝ)*rothNumberNat x ≤ (x:ℝ)*(r+a) := by
      rcases cases' with rfl|e
      · rcases ha with ⟨h,_⟩
        nlinarith only [mul_nonneg (Nat.cast_nonneg x (α:=ℝ)) h]
      · have comp := (read e).2.2 M pos mx
        change (M:ℝ)*(rothNumberNat x:ℝ)^2 ≤ (x:ℝ)*(rothNumberNat x+a)*r at comp
        have err := mul_nonneg (mul_nonneg (Nat.cast_nonneg x (α:=ℝ)) ha.1)
          (sub_nonneg.mpr ru)
        exact le_of_mul_le_mul_right (show (M:ℝ)*rothNumberNat x*(rothNumberNat x:ℝ) ≤
          x*(r+a)*(rothNumberNat x:ℝ) by nlinarith only [comp,err]) up
    have delta : (rothNumberNat x:ℝ)+1 ≤ rothNumberNat y := by exact_mod_cast inc
    exact gap_charge (Nat.cast_nonneg _) rp ha ru (by linarith only [delta])
      (Nat.cast_nonneg _) prev ((read hy).2.2 x (by omega) xy.le)) ord
  let b := xs.getLastD M
  have incl : ∀ x ∈ M::xs, M≤x ∧ x≤B := by
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨le_rfl,mb⟩
    · exact ⟨(read h).1.le,(read h).2.1⟩
  obtain ⟨floor,ceil⟩ := incl b List.getLastD_mem_cons
  have counts := card_filter_add_card_filter_not (s:=Ioc M B) (p:=Near a)
  change S.card + certified a M B = _ at counts
  rw [Nat.card_Ioc] at counts
  have len : xs.length=S.card := by simp [xs]
  have tally := holes_size M xs ord
  change holes M xs+xs.length+M=b at tally
  have whole : (B-b)+holes M xs=certified a M B := by omega
  have endpoint : Near a B → B-b=0 := by
    intro goodB
    by_cases same : B=M
    · omega
    have inS : B ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,le_rfl⟩,goodB⟩
    have inList : B ∈ xs := by simpa [xs] using inS
    exact Nat.sub_eq_zero_of_le (le_last ord (List.mem_cons_of_mem _ inList))
  refine ⟨B-b,by omega,endpoint,by omega,?_⟩
  rw [show B-(B-b)=b by omega,← whole,Nat.cast_add]
  change charge a M * ((rothNumberNat b:ℝ)-rothNumberNat M) ≤ holes M xs at charged
  linarith only [charged]

theorem tail_charge {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M B : ℕ} (pos : 0 < M) (mb : M ≤ B) :
    ∃ g ≤ B-M, g ≤ certified a M B ∧
      (g:ℝ) + charge a M * ((rothNumberNat (B-g):ℝ)-rothNumberNat M) ≤ certified a M B := by
  obtain ⟨g,fg,_,small,paid⟩ := tail_charge_endpoint ha pos mb
  exact ⟨g,fg,small,paid⟩

private theorem charge_cap {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M : ℕ} (hm : 0 < M) :
    charge a M * rothNumberNat M ≤ M := by
  let r : ℝ := rothNumberNat M
  have rp : 0 < r := rank_pos M hm
  have denom : 0 < (r+a)^2 := sq_pos_of_pos (by linarith only [rp,ha.1])
  have sq : r*r ≤ (r+a)^2 := by nlinarith only [mul_nonneg rp.le ha.1,sq_nonneg a]
  have frac : (1-a)*(r*r) ≤ (r+a)^2 := by nlinarith only [sq,mul_nonneg ha.1 (mul_nonneg rp.le rp.le)]
  have scaled := mul_le_mul_of_nonneg_left frac (Nat.cast_nonneg M (α:=ℝ))
  change ((M:ℝ)*(1-a)*r/(r+a)^2-1)*r ≤ M
  rw [sub_mul,one_mul,div_mul_eq_mul_div]
  have bound : (M:ℝ)*(1-a)*r*r/(r+a)^2 ≤ M :=
    (div_le_iff₀ denom).mpr (by nlinarith only [scaled])
  linarith only [bound,rp]

private theorem seeds : 7 ≤ rothNumberNat 13 ∧ 8 ≤ rothNumberNat 14 := by
  let A : Finset ℕ := {0,1,3,4,9,10,12}
  let B : Finset ℕ := {0,1,3,4,9,10,12,13}
  have f : ThreeAPFree (↑A : Set ℕ) := threeAPFree_iff_eq_right.mpr (by decide)
  have g : ThreeAPFree (↑B : Set ℕ) := threeAPFree_iff_eq_right.mpr (by decide)
  exact ⟨f.le_rothNumberNat A (by decide) (by decide),g.le_rothNumberNat B (by decide) (by decide)⟩

/-- In every dyadic window this many sites fail the necessary local
rank-slope inequalities for both records and missing small defects. -/
theorem dyadic_floor {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M : ℕ} (big : 12 ≤ M) :
    min ((M:ℝ)/26) (charge a M * rothNumberNat M /24) ≤ certified a M (2*M) := by
  obtain ⟨g,fg,good,charged⟩ := tail_charge ha (by omega : 0 < M) (by omega : M ≤ 2*M)
  have cn := Nat.cast_nonneg (certified a M (2*M)) (α:=ℝ)
  by_cases pos : 0 ≤ charge a M
  · by_cases far : M ≤ 26*g
    · apply (min_le_left _ _).trans
      have v : (M:ℝ) ≤ 26*g := by exact_mod_cast far
      have w : (g:ℝ) ≤ certified a M (2*M) := by exact_mod_cast good
      linarith
    · have join : 2*M-g+g=2*M := by omega
      have sum := rothNumberNat_add_le (2*M-g) g
      rw [join] at sum
      have growth := Erdos142Growth.doubling M big
      have s : (rothNumberNat (2*M):ℝ) ≤ rothNumberNat (2*M-g)+rothNumberNat g := by exact_mod_cast sum
      have d : 7*(rothNumberNat M:ℝ) ≤ 6*rothNumberNat (2*M) := by exact_mod_cast growth
      apply (min_le_right _ _).trans
      by_cases small : 28*g ≤ M
      · have v := ((Nat.mul_le_mul_right (rothNumberNat g) seeds.2).trans
          (Erdos142Height.digit_product 14 g)).trans (rothNumberNat.mono small)
        have u : 8*(rothNumberNat g:ℝ) ≤ rothNumberNat M := by exact_mod_cast v
        have step : (rothNumberNat M:ℝ) ≤ 24*((rothNumberNat (2*M-g):ℝ)-rothNumberNat M) := by linarith only [s,d,u]
        nlinarith only [charged,mul_le_mul_of_nonneg_left step pos,Nat.cast_nonneg g (α:=ℝ)]
      · have close : 26*g ≤ M := by omega
        have v := ((Nat.mul_le_mul_right (rothNumberNat g) seeds.1).trans
          (Erdos142Height.digit_product 13 g)).trans (rothNumberNat.mono close)
        have u : 7*(rothNumberNat g:ℝ) ≤ rothNumberNat M := by exact_mod_cast v
        have step : (rothNumberNat M:ℝ) ≤ 42*((rothNumberNat (2*M-g):ℝ)-rothNumberNat M) := by linarith only [s,d,u]
        have head : (M:ℝ) ≤ 28*g := by exact_mod_cast (show M ≤ 28*g by omega)
        nlinarith only [charged,mul_le_mul_of_nonneg_left step pos,charge_cap ha (by omega : 0<M),head,Nat.cast_nonneg g (α:=ℝ)]
  · apply (min_le_right _ _).trans
    exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos)
      (Nat.cast_nonneg _)) (by norm_num)).trans cn

/-- This finite version needs only two ordinary rank comparisons at the
left endpoint. The same certified sites exclude contacts and missing
defects through one sixteenth of the mean spacing, plus one. -/
theorem sixteenth {M : ℕ} (big : 12 ≤ M) (many : 100 ≤ rothNumberNat M)
    (sparse : 100*rothNumberNat M ≤ M) :
    (M:ℝ)/26 ≤ certified (1/16) M (2*M) := by
  let r : ℝ := rothNumberNat M
  have hr : 100 ≤ r := by dsimp [r]; exact_mod_cast many
  have sr : 100*r ≤ M := by dsimp [r]; exact_mod_cast sparse
  have pos : 0 < (r+1/16)^2 := sq_pos_of_pos (by linarith)
  have ratio : (r+1/16)^2 ≤ (1001/1000:ℝ)^2*r^2 := by
    have h : r+1/16 ≤ (1001/1000:ℝ)*r := by linarith
    have z := mul_self_le_mul_self (show (0:ℝ) ≤ r+1/16 by linarith) h
    nlinarith only [z]
  have base : (charge (1/16) M)*r ≥ (12/13:ℝ)*M := by
    change (12/13:ℝ)*M ≤ ((M:ℝ)*(1-1/16)*r/(r+1/16)^2-1)*r
    rw [sub_mul,one_mul]
    apply le_sub_iff_add_le.mpr
    rw [div_mul_eq_mul_div (M*(1-1/16)*r) _ r]
    apply (le_div_iff₀ pos).mpr
    have replace := mul_le_mul_of_nonneg_right
      (show (12/13:ℝ)*M+r ≤ (12/13+1/100:ℝ)*M by linarith only [sr]) pos.le
    have scaled := mul_le_mul_of_nonneg_left ratio (show (0:ℝ) ≤ (12/13+1/100:ℝ)*M by positivity)
    nlinarith only [replace,scaled,mul_nonneg (Nat.cast_nonneg M (α:=ℝ)) (sq_nonneg r)]
  have bound := dyadic_floor (a:=1/16) (by norm_num) big
  rw [min_eq_left (by change (M:ℝ)/26 ≤ charge (1/16) M*r/24; linarith only [base])] at bound
  exact bound

open Filter Asymptotics in
/-- In every sufficiently large dyadic window a full 1/26 share consists
of noncontacts at which all maximizers realize the entire indicated range. -/
theorem eventual_dyadic_defects :
    ∃ B : ℕ, ∀ M : ℕ, B ≤ M → ∃ S : Finset ℕ, S ⊆ Ioc M (2*M) ∧ M ≤ 26*S.card ∧
      ∀ n ∈ S, ¬Contact n ∧ ∀ H : ℕ, 16*(H-1)*rothNumberNat n ≤ n →
        AllDefects n H := by
  classical
  have roth := rothNumberNat_isLittleO_id
  simp only [isLittleO_iff, eventually_atTop, RCLike.norm_natCast] at roth
  obtain ⟨B,hB⟩ := roth (show (0:ℝ) < 1/100 by norm_num)
  have s64 : 64 ≤ rothNumberNat 392 :=
    (Nat.mul_le_mul seeds.2 seeds.2).trans (Erdos142Height.digit_product 14 14)
  have s512 : 512 ≤ rothNumberNat 10976 :=
    (Nat.mul_le_mul seeds.2 s64).trans (Erdos142Height.digit_product 14 392)
  refine ⟨max B 10976,?_⟩
  intro M hm
  have large := (le_max_right B 10976).trans hm
  have little := hB M ((le_max_left B 10976).trans hm)
  have sr : 100*(rothNumberNat M:ℝ) ≤ M := by linarith only [little]
  have size := sixteenth (M:=M) (by omega) ((show 100 ≤ 512 by decide).trans
    (s512.trans (rothNumberNat.mono large))) (by exact_mod_cast sr)
  let S := (Ioc M (2*M)).filter (fun n => ¬Near (1/16) n)
  change (M:ℝ)/26 ≤ S.card at size
  refine ⟨S,filter_subset _ _,?_,?_⟩
  · have m : (M:ℝ) ≤ 26*S.card := by linarith only [size]
    exact_mod_cast m
  · intro n hn
    have outside := (mem_filter.mp hn).2
    refine ⟨fun hit => outside (near_of_contact (by norm_num) hit),?_⟩
    intro H hH A fit free sz h ph upto
    have bad : ¬Marked (1/16) n := fun m => outside (near_of_missing m)
    apply realizes bad A fit free sz ph
    have small : (h-1)*rothNumberNat n ≤ (H-1)*rothNumberNat n :=
      Nat.mul_le_mul_right _ (by omega)
    have hlim : 16*((h-1)*rothNumberNat n) ≤ n := by
      exact (Nat.mul_le_mul_left 16 small).trans (by simpa [Nat.mul_assoc] using hH)
    have hreal : 16*(((h-1:ℕ):ℝ)*rothNumberNat n) ≤ n := by exact_mod_cast hlim
    linarith only [hreal]

end Erdos142DyadicContactGaps
#print axioms Erdos142DyadicContactGaps.near_of_contact
#print axioms Erdos142DyadicContactGaps.near_of_missing
#print axioms Erdos142DyadicContactGaps.tail_charge
#print axioms Erdos142DyadicContactGaps.dyadic_floor
#print axioms Erdos142DyadicContactGaps.sixteenth
#print axioms Erdos142DyadicContactGaps.eventual_dyadic_defects
