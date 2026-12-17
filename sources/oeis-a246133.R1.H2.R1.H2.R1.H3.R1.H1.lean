import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1
import Mathlib
/-!
A246133. Credit: @Deldor14. Statement by @Pampasgras.
Enumerate nondecreasing partitions, then all possible moduli until
the cube exceeds the product minus two. The exception at weight 17
is local only. It is not a counterexample to the Jones conjecture.
-/
namespace SparseCB
open Nat

def cb : ℕ → ℕ
  | 0 => 1
  | n+1 => 2*(2*n+1)*cb n / (n+1)

def check (x : ℕ) (D : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1,q =>
    if x < q^3+2 then true else
    ((q%3 == 0) || (x%q^3 != 2) || D.all (fun d => d%q == 0)) &&
      check x D fuel (q+1)

def partitions : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, r, _, D => if r=0 then check (D.map cb).prod D 1025 5 else false
  | fuel+1, r, lo, D =>
    if r=0 then check (D.map cb).prod D 1025 5 else
      (List.range (r+1)).all fun d =>
        if d < lo then true else partitions fuel (r-d) d (d::D)

theorem cb_eq (k : ℕ) : cb k = centralBinom k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cb,ih,← succ_mul_centralBinom_succ,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]


theorem check_sound {p x : ℕ} (hp : p.Prime) (big : 5 ≤ p) (D : List ℕ)
    (hx : 2 < x) (eq : x ≡ 2 [MOD p^3]) (fuel q : ℕ) (lo : q ≤ p)
    (ok : check x D fuel q = true) : ∀ j ∈ D, p ∣ j := by
  have div : p^3 ∣ x-2 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
  have bound : p^3 ≤ x-2 := Nat.le_of_dvd (by omega) div
  induction fuel generalizing q with
  | zero => simp [check] at ok
  | succ fuel ih =>
    have hq := Nat.pow_le_pow_left lo 3
    rw [check, if_neg (by omega),Bool.and_eq_true] at ok
    by_cases c : q=p
    · subst q
      have three : p%3 ≠ 0 := fun h =>
        ((hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h)).elim (by omega) (by omega))
      have key : x % p^3=2 := Eq.trans eq (Nat.mod_eq_of_lt (by nlinarith [show 5^3 ≤ p^3 from Nat.pow_le_pow_left big 3]))
      have a := ok.1
      simp only [beq_iff_eq, Bool.or_eq_true, bne_iff_ne,List.all_eq_true] at a
      intro j hj
      exact Nat.dvd_of_mod_eq_zero ((a.resolve_left (by simp [three,key])) j hj)
    exact ih _ (by omega) ok.2

theorem parts_sound (fuel lo : ℕ) (D acc : List ℕ) (sorted : D.Pairwise (· ≤ ·))
    (start : ∀ d ∈ D, lo ≤ d) (len : D.length ≤ fuel)
    (ok : partitions fuel D.sum lo acc = true) (pos : 1 ≤ lo) :
    let T := D.reverse ++ acc
    check (T.map cb).prod T 1025 5 = true := by
  induction fuel generalizing lo D acc with
  | zero =>
    have z := List.length_eq_zero_iff.mp (by omega : D.length = 0)
    subst D
    simpa [partitions] using ok
  | succ fuel ih =>
    cases D with
    | nil => simpa [partitions] using ok
    | cons d ds =>
      have a := start d (by simp)
      rw [List.sum_cons,partitions,if_neg (by omega)] at ok
      have b := List.all_eq_true.mp ok d (List.mem_range.mpr (by omega))
      rw [if_neg (by omega),Nat.add_sub_cancel_left] at b
      rw [List.pairwise_cons] at sorted
      rw [List.length_cons] at len
      simpa using ih d ds (d::acc) sorted.2 sorted.1 (by omega) b (by omega)

theorem sorted_sound {p : ℕ} (hp : p.Prime) (big : 5 ≤ p) (D : List ℕ)
    (pos : ∀ j ∈ D, 0 < j) (gt : 2 < (D.map centralBinom).prod)
    (eq : (D.map centralBinom).prod ≡ 2 [MOD p^3])
    (ok : partitions D.sum D.sum 1 [] = true) : ∀ j ∈ D, p ∣ j := by
  let L := D.mergeSort (fun a b => decide (a ≤ b))
  have perm : L.Perm D := List.mergeSort_perm _ _
  have init (d) (hd : d ∈ L) : 1 ≤ d := pos d (perm.mem_iff.mp hd)
  have len : L.length ≤ L.sum := by
    suffices ∀ A : List ℕ, (∀ d ∈ A, 1 ≤ d) → A.length ≤ A.sum from this L init
    intro A h
    induction A with
    | nil => simp
    | cons a t ih =>
      have := h a (by simp)
      have := ih (fun i hi => h i (by simp [hi]))
      rw [List.length_cons,List.sum_cons];omega
  rw [← perm.sum_eq] at ok
  have r := parts_sound L.sum 1 L [] (List.pairwise_mergeSort' (· ≤ ·) D) init len ok (by decide)
  have q : L.reverse.Perm D := (List.reverse_perm L).trans perm
  have z : cb=centralBinom := funext cb_eq
  simp only [List.append_nil,z,(q.map centralBinom).prod_eq] at r
  intro j hj
  exact check_sound hp big L.reverse gt eq 1025 5 big r j (q.mem_iff.mpr hj)


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem part3 : partitions 3 3 1 [] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem part5 : partitions 5 5 1 [] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem part7 : partitions 7 7 1 [] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem part9 : partitions 9 9 1 [] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem part11 : partitions 11 11 1 [] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem part13 : partitions 13 13 1 [] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem part15 : partitions 15 15 1 [] = true := by decide +kernel

open OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1

theorem finite_test : H1 := by
  intro p hp big D pos lo hi oddD eq
  have large := (Nat.pow_le_pow_right (by decide : 0 < 2) lo).trans (prod_bound D).1
  apply sorted_sound hp big D pos (by omega) eq
  have alts : D.sum=3 ∨ D.sum=5 ∨ D.sum=7 ∨ D.sum=9 ∨ D.sum=11 ∨ D.sum=13 ∨ D.sum=15 := by omega
  rcases alts with h|h|h|h|h|h|h <;> rw [h]
  · exact part3
  · exact part5
  · exact part7
  · exact part9
  · exact part11
  · exact part13
  · exact part15

/-- At p=7 the bound 17 cannot be improved by the isolated block test alone. -/
theorem sharp :
    let D : List ℕ := [1,2,2,3,3,3,3]
    D.sum=17 ∧ (∀ j ∈ D, 0 < j ∧ 2*j < 7) ∧
    (D.map centralBinom).prod ≡ 2 [MOD 7^3] := by
  rw [← show cb = centralBinom from funext cb_eq]
  decide +kernel

end SparseCB

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1.H1 := SparseCB.finite_test
