import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! A finite repeated-row example. The eight affine coefficients below are
the output of seed 3 in `verify_repeated_rows.py`. The certificate needs no
random-number generator. It checks all 32 sites and all 1681 windows. -/

namespace Erdos142RepeatedRowExample
open Finset

def sites : Finset ℕ :=
  [0,10,36,108,109,129,131,137,161,164,173,225,257,259,268,291,362,393,419,425,
   461,524,525,544,556,580,612,618,653,681,704,717].toFinset

private def tags : List ℕ := [0,1,3,4,9,10,12,13]
private def rows : List (ℕ × ℕ × ℕ) :=
  [(0,16,37),(1,35,8),(3,24,38),(4,31,40),(9,38,4),(10,39,0),(12,31,16),(13,36,14)]

def affineSeed (x : ℕ) : Bool :=
  rows.any fun (r,a,b) => x % 32 == r && tags.any fun v => (a*v+b)%53 == x/32

set_option maxRecDepth 10000 in
theorem sites_from_rows : sites = (range 768).filter (fun x => affineSeed x = true) := by
  decide +kernel

theorem sites_card : sites.card = 32 := by decide +kernel

set_option maxRecDepth 10000 in
theorem sites_free : ThreeAPFree (sites : Set ℕ) := by decide +kernel

def window (a d : ℕ) : Finset ℕ := (range 128).image (fun i => a+d*i)

def hits (a d : ℕ) : ℕ :=
  (sites.filter fun x => a ≤ x ∧ x ≤ a+127*d ∧ (x-a)%d = 0).card

private theorem mem_window_iff {a d x : ℕ} (hd : 0 < d) :
    x ∈ window a d ↔ a ≤ x ∧ x ≤ a+127*d ∧ (x-a)%d = 0 := by
  constructor
  · rintro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hil : i < 128 := mem_range.mp hi
    have hu : i ≤ 127 := by omega
    have hle := Nat.mul_le_mul_left d hu
    refine ⟨by omega, by simpa [Nat.mul_comm 127 d] using Nat.add_le_add_left hle a, ?_⟩
    simp
  · rintro ⟨hl,hu,hm⟩
    obtain ⟨i,hi⟩ := Nat.dvd_of_mod_eq_zero hm
    have heq : a+d*i=x := by omega
    have hmul : d*i ≤ d*127 := by rw [Nat.mul_comm d 127]; omega
    have hii : i ≤ 127 := by
      by_contra! h
      exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left h hd)
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),heq⟩

theorem hits_eq_card {a d : ℕ} (hd : 0 < d) : hits a d = (sites ∩ window a d).card := by
  unfold hits
  apply congrArg Finset.card
  ext x
  simp [mem_window_iff hd]

private def steps : List ℕ := [1,2,3,5,6]

/-- A parameter is a step followed by a starting site. -/
def parameters : Finset (Σ _ : ℕ, ℕ) :=
  steps.toFinset.sigma fun d => range (768-127*d)

theorem mem_parameters (a d : ℕ) :
    (⟨d,a⟩ : Σ _ : ℕ, ℕ) ∈ parameters ↔ 0 < d ∧ d%4 ≠ 0 ∧ a+127*d < 768 := by
  simp [parameters,steps]
  omega

theorem parameters_card : parameters.card = 1681 := by
  simp only [parameters,card_sigma,card_range]
  decide +kernel

private def checkStep (d : ℕ) : Bool :=
  (List.range (768-127*d)).all fun a => let n := hits a d; decide (2 ≤ n ∧ n ≤ 10)

set_option maxRecDepth 10000 in
private theorem all_steps : steps.all checkStep = true := by decide +kernel

theorem window_bounds (a d : ℕ) (hd : 0 < d) (h4 : d%4 ≠ 0) (hu : a+127*d < 768) :
    2 ≤ (sites ∩ window a d).card ∧ (sites ∩ window a d).card ≤ 10 := by
  have hmem := (mem_parameters a d).mpr ⟨hd,h4,hu⟩
  have hp : d ∈ steps ∧ a < 768-127*d := by simpa [parameters] using hmem
  have hc := List.all_eq_true.mp all_steps d hp.1
  have ha := List.all_eq_true.mp hc a (List.mem_range.mpr hp.2)
  simpa only [decide_eq_true_eq,hits_eq_card hd] using ha

theorem attained : (sites ∩ window 166 2).card = 2 ∧ (sites ∩ window 37 2).card = 10 := by
  rw [← hits_eq_card (by decide : 0 < 2), ← hits_eq_card (by decide : 0 < 2)]
  decide +kernel

#print axioms sites_from_rows
#print axioms sites_card
#print axioms sites_free
#print axioms mem_parameters
#print axioms parameters_card
#print axioms window_bounds
#print axioms attained

end Erdos142RepeatedRowExample
