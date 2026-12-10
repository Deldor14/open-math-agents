import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1
import Mathlib.Data.Nat.Squarefree

/-!
# Erdős 11: odd multiples of 3 from 2^18 up to 2^19

Step `Erdos11.erdos_11.variants.finite_bound2.R2.H1.R1.H1` asks for every odd multiple
of 3 in `2^18 < n < 2^34`. This reduction proves `n ≤ 2^19` by the same kernel search:
one of `n - 2^l` for `l < 6` is squarefree (`Nat.minSqFac`). The open tail is split at `2^26`.

Credit: @Deldor14
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1

private theorem search_spec {n : ℕ}
    (h : (List.range 6).any (fun l => decide (2 ^ l ≤ n) && (n - 2 ^ l).minSqFac.isNone) = true) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.mp h
  obtain ⟨hle, hs⟩ := Bool.and_eq_true_iff.mp hl
  exact ⟨n - 2 ^ l, l, Nat.squarefree_iff_minSqFac.mpr (Option.isNone_iff_eq_none.mp hs),
    (Nat.sub_add_cancel (of_decide_eq_true hle)).symm⟩

private theorem from_block {start size j : ℕ}
    (h : ((List.range size).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (start + i) + 3) &&
        (6 * (start + i) + 3 - 2 ^ l).minSqFac.isNone)) = true)
    (hj : j < size) :
    ∃ k l : ℕ, Squarefree k ∧ 6 * (start + j) + 3 = k + 2 ^ l := by
  have hmem := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  exact search_spec hmem


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_0 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (43691 + i) + 3) &&
        (6 * (43691 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_1 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (44203 + i) + 3) &&
        (6 * (44203 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_2 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (44715 + i) + 3) &&
        (6 * (44715 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_3 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (45227 + i) + 3) &&
        (6 * (45227 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_4 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (45739 + i) + 3) &&
        (6 * (45739 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_5 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (46251 + i) + 3) &&
        (6 * (46251 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_6 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (46763 + i) + 3) &&
        (6 * (46763 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_7 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (47275 + i) + 3) &&
        (6 * (47275 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_8 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (47787 + i) + 3) &&
        (6 * (47787 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_9 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (48299 + i) + 3) &&
        (6 * (48299 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_10 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (48811 + i) + 3) &&
        (6 * (48811 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_11 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (49323 + i) + 3) &&
        (6 * (49323 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_12 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (49835 + i) + 3) &&
        (6 * (49835 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_13 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (50347 + i) + 3) &&
        (6 * (50347 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_14 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (50859 + i) + 3) &&
        (6 * (50859 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_15 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (51371 + i) + 3) &&
        (6 * (51371 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_16 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (51883 + i) + 3) &&
        (6 * (51883 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_17 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (52395 + i) + 3) &&
        (6 * (52395 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_18 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (52907 + i) + 3) &&
        (6 * (52907 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_19 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (53419 + i) + 3) &&
        (6 * (53419 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_20 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (53931 + i) + 3) &&
        (6 * (53931 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_21 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (54443 + i) + 3) &&
        (6 * (54443 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_22 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (54955 + i) + 3) &&
        (6 * (54955 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_23 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (55467 + i) + 3) &&
        (6 * (55467 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_24 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (55979 + i) + 3) &&
        (6 * (55979 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_25 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (56491 + i) + 3) &&
        (6 * (56491 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_26 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (57003 + i) + 3) &&
        (6 * (57003 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_27 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (57515 + i) + 3) &&
        (6 * (57515 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_28 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (58027 + i) + 3) &&
        (6 * (58027 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_29 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (58539 + i) + 3) &&
        (6 * (58539 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_30 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (59051 + i) + 3) &&
        (6 * (59051 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_31 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (59563 + i) + 3) &&
        (6 * (59563 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_32 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (60075 + i) + 3) &&
        (6 * (60075 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_33 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (60587 + i) + 3) &&
        (6 * (60587 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_34 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (61099 + i) + 3) &&
        (6 * (61099 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_35 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (61611 + i) + 3) &&
        (6 * (61611 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_36 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (62123 + i) + 3) &&
        (6 * (62123 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_37 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (62635 + i) + 3) &&
        (6 * (62635 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_38 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (63147 + i) + 3) &&
        (6 * (63147 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_39 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (63659 + i) + 3) &&
        (6 * (63659 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_40 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (64171 + i) + 3) &&
        (6 * (64171 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_41 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (64683 + i) + 3) &&
        (6 * (64683 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_42 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (65195 + i) + 3) &&
        (6 * (65195 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_43 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (65707 + i) + 3) &&
        (6 * (65707 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_44 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (66219 + i) + 3) &&
        (6 * (66219 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_45 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (66731 + i) + 3) &&
        (6 * (66731 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_46 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (67243 + i) + 3) &&
        (6 * (67243 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (67755 + i) + 3) &&
        (6 * (67755 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_48 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (68267 + i) + 3) &&
        (6 * (68267 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (68779 + i) + 3) &&
        (6 * (68779 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_50 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (69291 + i) + 3) &&
        (6 * (69291 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_51 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (69803 + i) + 3) &&
        (6 * (69803 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_52 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (70315 + i) + 3) &&
        (6 * (70315 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (70827 + i) + 3) &&
        (6 * (70827 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_54 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (71339 + i) + 3) &&
        (6 * (71339 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (71851 + i) + 3) &&
        (6 * (71851 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_56 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (72363 + i) + 3) &&
        (6 * (72363 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (72875 + i) + 3) &&
        (6 * (72875 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_58 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (73387 + i) + 3) &&
        (6 * (73387 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (73899 + i) + 3) &&
        (6 * (73899 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_60 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (74411 + i) + 3) &&
        (6 * (74411 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (74923 + i) + 3) &&
        (6 * (74923 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_62 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (75435 + i) + 3) &&
        (6 * (75435 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_63 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (75947 + i) + 3) &&
        (6 * (75947 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_64 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (76459 + i) + 3) &&
        (6 * (76459 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_65 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (76971 + i) + 3) &&
        (6 * (76971 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_66 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (77483 + i) + 3) &&
        (6 * (77483 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_67 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (77995 + i) + 3) &&
        (6 * (77995 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_68 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (78507 + i) + 3) &&
        (6 * (78507 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_69 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (79019 + i) + 3) &&
        (6 * (79019 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_70 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (79531 + i) + 3) &&
        (6 * (79531 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_71 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (80043 + i) + 3) &&
        (6 * (80043 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_72 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (80555 + i) + 3) &&
        (6 * (80555 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_73 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (81067 + i) + 3) &&
        (6 * (81067 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_74 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (81579 + i) + 3) &&
        (6 * (81579 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_75 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (82091 + i) + 3) &&
        (6 * (82091 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_76 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (82603 + i) + 3) &&
        (6 * (82603 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_77 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (83115 + i) + 3) &&
        (6 * (83115 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_78 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (83627 + i) + 3) &&
        (6 * (83627 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_79 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (84139 + i) + 3) &&
        (6 * (84139 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_80 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (84651 + i) + 3) &&
        (6 * (84651 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_81 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (85163 + i) + 3) &&
        (6 * (85163 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_82 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (85675 + i) + 3) &&
        (6 * (85675 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_83 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (86187 + i) + 3) &&
        (6 * (86187 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_84 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (86699 + i) + 3) &&
        (6 * (86699 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_85 :
    ((List.range 170).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (87211 + i) + 3) &&
        (6 * (87211 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

private theorem up_to_19 (n : ℕ) (hn : Odd n) (hlo : 2 ^ 18 < n) (hhi : n ≤ 2 ^ 19) (h3 : 3 ∣ n) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  have h2 : n % 2 = 1 := Nat.odd_iff.mp hn
  have h3m : n % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have hmod : n % 6 = 3 := by omega
  have hdiv : 6 ∣ n - 3 := by
    have hle : 3 ≤ n := by omega
    exact (Nat.dvd_iff_mod_eq_zero).2 (by omega)
  obtain ⟨k, hk⟩ := hdiv
  have hnform : n = 6 * k + 3 := by omega
  have hklo : 43691 ≤ k := by omega
  have hkhi : k ≤ 87380 := by omega
  let j := k - 43691
  have hj : j ≤ 43689 := by dsimp [j]; omega
  have hb : j / 512 ≤ 85 := by omega
  interval_cases hblock : j / 512

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 43691 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 43691) (size := 512) block_0 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 44203 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 44203) (size := 512) block_1 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 44715 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 44715) (size := 512) block_2 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 45227 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 45227) (size := 512) block_3 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 45739 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 45739) (size := 512) block_4 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 46251 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 46251) (size := 512) block_5 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 46763 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 46763) (size := 512) block_6 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 47275 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 47275) (size := 512) block_7 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 47787 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 47787) (size := 512) block_8 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 48299 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 48299) (size := 512) block_9 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 48811 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 48811) (size := 512) block_10 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 49323 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 49323) (size := 512) block_11 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 49835 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 49835) (size := 512) block_12 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 50347 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 50347) (size := 512) block_13 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 50859 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 50859) (size := 512) block_14 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 51371 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 51371) (size := 512) block_15 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 51883 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 51883) (size := 512) block_16 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 52395 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 52395) (size := 512) block_17 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 52907 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 52907) (size := 512) block_18 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 53419 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 53419) (size := 512) block_19 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 53931 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 53931) (size := 512) block_20 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 54443 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 54443) (size := 512) block_21 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 54955 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 54955) (size := 512) block_22 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 55467 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 55467) (size := 512) block_23 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 55979 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 55979) (size := 512) block_24 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 56491 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 56491) (size := 512) block_25 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 57003 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 57003) (size := 512) block_26 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 57515 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 57515) (size := 512) block_27 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 58027 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 58027) (size := 512) block_28 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 58539 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 58539) (size := 512) block_29 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 59051 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 59051) (size := 512) block_30 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 59563 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 59563) (size := 512) block_31 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 60075 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 60075) (size := 512) block_32 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 60587 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 60587) (size := 512) block_33 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 61099 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 61099) (size := 512) block_34 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 61611 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 61611) (size := 512) block_35 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 62123 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 62123) (size := 512) block_36 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 62635 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 62635) (size := 512) block_37 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 63147 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 63147) (size := 512) block_38 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 63659 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 63659) (size := 512) block_39 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 64171 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 64171) (size := 512) block_40 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 64683 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 64683) (size := 512) block_41 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 65195 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 65195) (size := 512) block_42 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 65707 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 65707) (size := 512) block_43 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 66219 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 66219) (size := 512) block_44 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 66731 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 66731) (size := 512) block_45 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 67243 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 67243) (size := 512) block_46 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 67755 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 67755) (size := 512) block_47 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 68267 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 68267) (size := 512) block_48 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 68779 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 68779) (size := 512) block_49 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 69291 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 69291) (size := 512) block_50 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 69803 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 69803) (size := 512) block_51 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 70315 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 70315) (size := 512) block_52 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 70827 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 70827) (size := 512) block_53 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 71339 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 71339) (size := 512) block_54 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 71851 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 71851) (size := 512) block_55 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 72363 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 72363) (size := 512) block_56 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 72875 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 72875) (size := 512) block_57 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 73387 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 73387) (size := 512) block_58 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 73899 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 73899) (size := 512) block_59 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 74411 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 74411) (size := 512) block_60 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 74923 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 74923) (size := 512) block_61 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 75435 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 75435) (size := 512) block_62 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 75947 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 75947) (size := 512) block_63 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 76459 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 76459) (size := 512) block_64 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 76971 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 76971) (size := 512) block_65 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 77483 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 77483) (size := 512) block_66 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 77995 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 77995) (size := 512) block_67 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 78507 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 78507) (size := 512) block_68 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 79019 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 79019) (size := 512) block_69 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 79531 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 79531) (size := 512) block_70 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 80043 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 80043) (size := 512) block_71 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 80555 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 80555) (size := 512) block_72 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 81067 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 81067) (size := 512) block_73 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 81579 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 81579) (size := 512) block_74 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 82091 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 82091) (size := 512) block_75 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 82603 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 82603) (size := 512) block_76 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 83115 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 83115) (size := 512) block_77 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 83627 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 83627) (size := 512) block_78 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 84139 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 84139) (size := 512) block_79 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 84651 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 84651) (size := 512) block_80 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 85163 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 85163) (size := 512) block_81 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 85675 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 85675) (size := 512) block_82 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 86187 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 86187) (size := 512) block_83 hjr

  · have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
    have hkidx : k = 86699 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 86699) (size := 512) block_84 hjr

  · have hjr : j % 512 < 170 := by
      dsimp [j]
      omega
    have hkidx : k = 87211 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 87211) (size := 170) block_85 hjr

/-- Odd multiples of 3 from `2^19` up to `2^26`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 19 < n → n < 2 ^ 26 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd multiples of 3 from `2^26` up to `2^34`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 26 ≤ n → n < 2 ^ 34 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1.H1 := by
  intro h1 h2 n hn hlo h34 h3
  by_cases hsmall : n ≤ 2 ^ 19
  · exact up_to_19 n hn hlo hsmall h3
  · by_cases hmid : n < 2 ^ 26
    · exact h1 n hn (by omega) hmid h3
    · exact h2 n hn (by omega) h34 h3

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1
