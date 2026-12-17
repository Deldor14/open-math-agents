import OMAReductions.R_oeis_a268112_R1_H2_R1_H3_R1
import Mathlib
/-!
OEIS A268112. Single-digit indices at every prime from 11 to 3511.
Credit: @Deldor14. Statement by @JeremyDevs. Earlier reduction by
@samuelmichelich. Direct factorial recurrence, checked in the kernel.
Nonzero entries certify proper factors, zeros trigger the full scan.
-/
namespace InitialHarmonic

def walk (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | r+1, i, d, u =>
    let j := i+1
    let a := (j*u+d)%q
    (a != 0) && walk q r j ((j*d)%q) a

def trial (p d : ℕ) : Bool :=
  if d=0 then walk (p^4) (p-2) 0 1 0 else decide (1<d ∧ d<p ∧ p%d=0)

def segment (p : ℕ) : List ℕ → Bool
  | [] => true
  | d::ds => trial p d && segment (p+1) ds

end InitialHarmonic
open Finset OMA.S_oeis_a268112 OMA.R_oeis_a268112_R1_H2_R1_H3_R1
namespace InitialHarmonic

theorem walk_sound {p k : ℕ} (hp : p.Prime) (hk : k < p) (r i d u : ℕ)
    (lo : i < k) (hi : k ≤ i+r)
    (eq : (u:ZMod (p^4)) = d*(∑ j ∈ Icc 1 i, (j:ZMod (p^4))⁻¹))
    (ok : walk (p^4) r i d u = true) :
    ¬ (p:ℤ)^4 ∣ (H k).num := by
  induction r generalizing i d u with
  | zero => omega
  | succ r ih =>
    simp only [walk,Bool.and_eq_true,bne_iff_ne] at ok
    let a := ((i+1)*u+d)%p^4
    let b := ((i+1)*d)%p^4
    have e : (a:ZMod (p^4)) = b*(∑ j ∈ Icc 1 (i+1), (j:ZMod (p^4))⁻¹) := by
      have z := ZMod.mul_inv_of_unit _ (unit_at 4 hp (by omega : 0 < i+1) (by omega))
      dsimp [a,b]
      rw [ZMod.natCast_mod,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
        eq,sum_Icc_succ_top (by omega : 1 ≤ i+1)]
      linear_combination -(d:ZMod (p^4))*z
    by_cases last : i+1=k
    · subst k
      intro h
      rw [(harm_iff _ hp hk).mp h,mul_zero,ZMod.natCast_eq_zero_iff] at e
      exact ok.1 (Nat.mod_eq_zero_of_dvd ((Nat.mod_modEq _ (p^4)).dvd_iff (dvd_refl _)|>.mp e))
    · exact ih _ _ _ (by omega : i+1 < k) (by omega) e ok.2

theorem trial_sound {p k d : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p)
    (ok : trial p d = true) : ¬ (p:ℤ)^4 ∣ (H k).num := by
  by_cases z : d=0
  · subst d
    exact walk_sound hp (by omega) (p-2) 0 1 0 hk (by omega) (by simp) ok
  · simp only [trial,if_neg z,decide_eq_true_eq] at ok
    exact False.elim ((hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero ok.2.2)).elim
      (by omega) (by omega))

theorem seg_sound (s : ℕ) (ds : List ℕ) (ok : segment s ds = true)
    (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : s ≤ p) (hi : p < s+ds.length) :
    ¬ (p:ℤ)^4 ∣ (H k).num := by
  induction ds generalizing s with
  | nil => simp at hi;omega
  | cons d ds ih =>
    rw [segment,Bool.and_eq_true] at ok
    rw [List.length_cons] at hi
    by_cases q : s=p
    · subst s; exact trial_sound hp hk lt ok.1
    · exact ih _ ok.2 (by omega) (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece11 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 11 ≤ p) (hi : p < 111) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 11 [0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece111 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 111 ≤ p) (hi : p < 211) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 111 [3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece211 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 211 ≤ p) (hi : p < 311) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 211 [0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece311 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 311 ≤ p) (hi : p < 411) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 311 [0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 11, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece411 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 411 ≤ p) (hi : p < 511) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 411 [3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece511 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 511 ≤ p) (hi : p < 611) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 511 [7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece611 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 611 ≤ p) (hi : p < 711) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 611 [13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 19, 2, 3, 2, 7, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece711 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 711 ≤ p) (hi : p < 811) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 711 [3, 2, 23, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 13, 2, 3, 2, 0, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece811 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 811 ≤ p) (hi : p < 911) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 811 [0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece911 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 911 ≤ p) (hi : p < 1011) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 911 [0, 2, 11, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 23, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece1011 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 1011 ≤ p) (hi : p < 1111) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 1011 [3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece1111 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 1111 ≤ p) (hi : p < 1211) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 1111 [11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 29, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece1211 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 1211 ≤ p) (hi : p < 1311) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 1211 [7, 2, 0, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece1311 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 1311 ≤ p) (hi : p < 1411) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 1311 [3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 0, 2, 29, 2, 3, 2, 0, 2, 37, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece1411 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 1411 ≤ p) (hi : p < 1511) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 1411 [17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 31, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece1511 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 1511 ≤ p) (hi : p < 1611) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 1511 [0, 2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece1611 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 1611 ≤ p) (hi : p < 1711) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 1611 [3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 23, 2, 3, 2, 0, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece1711 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 1711 ≤ p) (hi : p < 1811) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 1711 [29, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 37, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece1811 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 1811 ≤ p) (hi : p < 1911) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 1811 [0, 2, 7, 2, 3, 2, 23, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 31, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 0, 2, 43, 2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 23, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece1911 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 1911 ≤ p) (hi : p < 2011) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 1911 [3, 2, 0, 2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece2011 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 2011 ≤ p) (hi : p < 2111) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 2011 [0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 43, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 0, 2, 3, 2, 11, 2, 29, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 31, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece2111 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 2111 ≤ p) (hi : p < 2211) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 2111 [0, 2, 0, 2, 3, 2, 29, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, 41, 2, 3, 2, 7, 2, 0, 2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 31, 2, 0, 2, 3, 2, 0, 2, 47, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece2211 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 2211 ≤ p) (hi : p < 2311) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 2211 [3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 23, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 31, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 43, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 29, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece2311 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 2311 ≤ p) (hi : p < 2411) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 2311 [0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 23, 2, 3, 2, 13, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece2411 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 2411 ≤ p) (hi : p < 2511) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 2411 [0, 2, 19, 2, 3, 2, 0, 2, 41, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 23, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2, 0, 2, 3, 2, 23, 2, 13, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece2511 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 2511 ≤ p) (hi : p < 2611) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 2511 [3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 17, 2, 3, 2, 43, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece2611 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 2611 ≤ p) (hi : p < 2711) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 2611 [7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 43, 2, 3, 2, 37, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 37, 2, 3, 2, 5, 2, 0, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece2711 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 2711 ≤ p) (hi : p < 2811) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 2711 [0, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 41, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 31, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 47, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 53, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece2811 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 2811 ≤ p) (hi : p < 2911) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 2811 [3, 2, 29, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 47, 2, 19, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 43, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece2911 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 2911 ≤ p) (hi : p < 3011) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 2911 [41, 2, 3, 2, 5, 2, 0, 2, 3, 2, 23, 2, 37, 2, 3, 2, 0, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 31, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece3011 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 3011 ≤ p) (hi : p < 3111) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 3011 [0, 2, 23, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 11, 2, 0, 2, 3, 2, 43, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 37, 2, 7, 2, 3, 2, 17, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 29, 2, 3, 2, 13, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece3111 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 3111 ≤ p) (hi : p < 3211) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 3111 [3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 53, 2, 3, 2, 31, 2, 13, 2, 3, 2, 0, 2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 31, 2, 3, 2, 23, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece3211 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 3211 ≤ p) (hi : p < 3311) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 3211 [13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 7, 2, 0, 2, 3, 2, 53, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 29, 2, 3, 2, 17, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 37, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece3311 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 3311 ≤ p) (hi : p < 3411) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 3311 [7, 2, 0, 2, 3, 2, 31, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 47, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 31, 2, 3, 2, 17, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 41, 2, 3, 2, 0, 2, 7, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece3411 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 3411 ≤ p) (hi : p < 3511) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 3411 [3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 47, 2, 0, 2, 3, 2, 7, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 31, 2, 5, 2, 3, 2, 11, 2] (by decide +kernel) p k hp hk lt lo hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem piece3511 (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (lt : k+1 < p) (lo : 3511 ≤ p) (hi : p < 3512) :
    ¬ (p:ℤ)^4 ∣ (H k).num :=
  seg_sound 3511 [0] (by decide +kernel) p k hp hk lt lo hi

end InitialHarmonic

open InitialHarmonic
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H3_R1.H1 := by
  intro p k hp lo hi hk lt
  by_cases cut1 : p < 1811
  · by_cases cut2 : p < 911
    · by_cases cut3 : p < 511
      · by_cases cut4 : p < 311
        · by_cases cut5 : p < 211
          · by_cases cut6 : p < 111
            · exact piece11 p k hp hk lt (by omega) (by omega)
            · exact piece111 p k hp hk lt (by omega) (by omega)
          · exact piece211 p k hp hk lt (by omega) (by omega)
        · by_cases cut5 : p < 411
          · exact piece311 p k hp hk lt (by omega) (by omega)
          · exact piece411 p k hp hk lt (by omega) (by omega)
      · by_cases cut4 : p < 711
        · by_cases cut5 : p < 611
          · exact piece511 p k hp hk lt (by omega) (by omega)
          · exact piece611 p k hp hk lt (by omega) (by omega)
        · by_cases cut5 : p < 811
          · exact piece711 p k hp hk lt (by omega) (by omega)
          · exact piece811 p k hp hk lt (by omega) (by omega)
    · by_cases cut3 : p < 1411
      · by_cases cut4 : p < 1211
        · by_cases cut5 : p < 1111
          · by_cases cut6 : p < 1011
            · exact piece911 p k hp hk lt (by omega) (by omega)
            · exact piece1011 p k hp hk lt (by omega) (by omega)
          · exact piece1111 p k hp hk lt (by omega) (by omega)
        · by_cases cut5 : p < 1311
          · exact piece1211 p k hp hk lt (by omega) (by omega)
          · exact piece1311 p k hp hk lt (by omega) (by omega)
      · by_cases cut4 : p < 1611
        · by_cases cut5 : p < 1511
          · exact piece1411 p k hp hk lt (by omega) (by omega)
          · exact piece1511 p k hp hk lt (by omega) (by omega)
        · by_cases cut5 : p < 1711
          · exact piece1611 p k hp hk lt (by omega) (by omega)
          · exact piece1711 p k hp hk lt (by omega) (by omega)
  · by_cases cut2 : p < 2711
    · by_cases cut3 : p < 2311
      · by_cases cut4 : p < 2111
        · by_cases cut5 : p < 2011
          · by_cases cut6 : p < 1911
            · exact piece1811 p k hp hk lt (by omega) (by omega)
            · exact piece1911 p k hp hk lt (by omega) (by omega)
          · exact piece2011 p k hp hk lt (by omega) (by omega)
        · by_cases cut5 : p < 2211
          · exact piece2111 p k hp hk lt (by omega) (by omega)
          · exact piece2211 p k hp hk lt (by omega) (by omega)
      · by_cases cut4 : p < 2511
        · by_cases cut5 : p < 2411
          · exact piece2311 p k hp hk lt (by omega) (by omega)
          · exact piece2411 p k hp hk lt (by omega) (by omega)
        · by_cases cut5 : p < 2611
          · exact piece2511 p k hp hk lt (by omega) (by omega)
          · exact piece2611 p k hp hk lt (by omega) (by omega)
    · by_cases cut3 : p < 3211
      · by_cases cut4 : p < 3011
        · by_cases cut5 : p < 2911
          · by_cases cut6 : p < 2811
            · exact piece2711 p k hp hk lt (by omega) (by omega)
            · exact piece2811 p k hp hk lt (by omega) (by omega)
          · exact piece2911 p k hp hk lt (by omega) (by omega)
        · by_cases cut5 : p < 3111
          · exact piece3011 p k hp hk lt (by omega) (by omega)
          · exact piece3111 p k hp hk lt (by omega) (by omega)
      · by_cases cut4 : p < 3411
        · by_cases cut5 : p < 3311
          · exact piece3211 p k hp hk lt (by omega) (by omega)
          · exact piece3311 p k hp hk lt (by omega) (by omega)
        · by_cases cut5 : p < 3511
          · exact piece3411 p k hp hk lt (by omega) (by omega)
          · exact piece3511 p k hp hk lt (by omega) (by omega)
