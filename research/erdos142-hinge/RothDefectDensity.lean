import RothAllDefectContraction

open Finset
open Erdos142AllDefectContraction
namespace Erdos142DefectDensity

/-- A maximizing set missing a prescribed defect gives an approximate
    running minimum for the rank density. The step can depend on the set. -/
theorem marked_comparison {a b h : ℕ} (pa : 0 < a) (ab : a ≤ b) (ph : 0 < h)
    (A : Finset ℕ) (fit : A ⊆ range b) (no : Avoids A h)
    (opt : A.card = rothNumberNat b) {t : ℝ}
    (limit : ((h-1 : ℕ) : ℝ)*rothNumberNat b ≤ t*b) :
    (a : ℝ)*(rothNumberNat b : ℝ)^2 ≤
      (b : ℝ)*((rothNumberNat b : ℝ)+t)*rothNumberNat a := by
  have raw := contract (by omega) ph pa (by omega) A fit no
  rw [opt] at raw
  have eq : b-1+h = b+(h-1) := by omega
  rw [eq] at raw
  have hh : (a : ℝ)*rothNumberNat b ≤ ((b : ℝ)+((h-1 : ℕ):ℝ))*rothNumberNat a := by exact_mod_cast raw
  have hmul := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (rothNumberNat b) : (0:ℝ) ≤ _)
  have hlim := mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg (rothNumberNat a) : (0:ℝ) ≤ _)
  nlinarith

/-- A rank gain between successive marked lengths consumes unmarked lengths.
    M and r are the base length and its rank. -/
theorem gap_charge {M r u v x y t : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (ht : 0 ≤ t ∧ t ≤ 1) (hru : r ≤ u) (delta : 1 ≤ v-u)
    (xpos : 0 ≤ x) (prev : M*u ≤ x*(r+t))
    (next : x*v^2 ≤ y*(v+t)*u) :
    M*(1-t)*r/(r+t)^2*(v-u) ≤ y-x := by
  have hu : 0 < u := by linarith
  have hv : 0 < v := by linarith
  have rt : 0 < r+t := by linarith [ht.1]
  have vt : 0 < v+t := by linarith [ht.1]
  have td : t*u ≤ t*(v*(v-u)) := by
    apply mul_le_mul_of_nonneg_left _ ht.1
    nlinarith [mul_nonneg (le_of_lt hv) (sub_nonneg.mpr delta)]
  have h1 : x*((1-t)*v*(v-u)) ≤ (y-x)*u*(v+t) := by
    nlinarith [mul_nonneg xpos (sub_nonneg.mpr td)]
  have non : 0 ≤ (1-t)*(v-u) := mul_nonneg (by linarith [ht.2]) (by linarith)
  have comp : r*(v+t) ≤ v*(r+t) := by
    nlinarith [mul_nonneg ht.1 (show 0 ≤ v-r by linarith)]
  have b1 := mul_le_mul_of_nonneg_left comp (mul_nonneg (mul_nonneg hM hu.le) non)
  have b2 := mul_le_mul_of_nonneg_right prev (mul_nonneg (mul_nonneg non hv.le) rt.le)
  have b3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (r+t))
  have hfinal : (M*(1-t)*r*(v-u))*(u*(v+t)) ≤
      ((y-x)*(r+t)^2)*(u*(v+t)) := by linarith only [b1,b2,b3]
  have cancel := (le_of_mul_le_mul_right hfinal (mul_pos hu vt))
  calc
    M*(1-t)*r/(r+t)^2*(v-u) = (M*(1-t)*r*(v-u))/(r+t)^2 := by ring
    _ ≤ y-x := (div_le_iff₀ (sq_pos_of_pos rt)).mpr cancel

/-- Telescope the number of unmarked positions between a list of marked
    positions. A positive rank change costs one endpoint, even if many ranks
    are gained at that endpoint. -/
def holes (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::bs => b-a-1 + holes b bs

theorem chain_bound (R : ℕ → ℕ) (K : ℝ) (a : ℕ) (xs : List ℕ)
    (step : ∀ n ∈ (a :: xs), ∀ m ∈ xs, n < m →
      R n ≤ R m ∧ (R n < R m → K*((R m : ℝ)-R n) ≤ (m : ℝ)-n))
    (ord : List.Pairwise (· < ·) (a::xs)) :
    (K-1)*((R (xs.getLastD a) : ℝ)-R a) ≤ holes a xs := by
  induction xs generalizing a with
  | nil => simp [holes]
  | cons b bs ih =>
    have ab : a<b := (List.pairwise_cons.mp ord).1 b (by simp)
    have ⟨mono,cost⟩ := step a (by simp) b (by simp) ab
    have charge : (K-1)*((R b : ℝ)-R a) ≤ (b-a-1 : ℕ) := by
      have eq : ((b-a-1 : ℕ):ℝ) = (b:ℝ)-a-1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ b-a),Nat.cast_sub (by omega : a ≤ b)]; norm_num
      by_cases rank : R a < R b
      · have inc : (R a : ℝ)+1 ≤ R b := by exact_mod_cast rank
        rw [eq]; nlinarith [cost rank]
      · have e : R a = R b := by omega
        simp [e]
    have rest := ih b (fun n hn m hm nm => step n (List.mem_cons_of_mem _ hn)
      m (List.mem_cons_of_mem _ hm) nm) (List.pairwise_cons.mp ord).2
    have last : (b::bs).getLastD a = bs.getLastD b := by cases bs <;> rfl
    rw [last]; simp only [holes,Nat.cast_add]
    linarith

#print axioms marked_comparison
#print axioms gap_charge
#print axioms chain_bound
/-- The lower-density constant from a dichotomy at n and at floor(n/3).
    Any slope s strictly below c/2 works once the displayed size bound holds. -/
theorem lower_count (G : ℕ → ℕ) {s c : ℝ} (hs : 0 ≤ s ∧ s ≤ 1)
    (margin : 2*s ≤ c) (N : ℕ) (pos : 0 < N)
    (large : 2*s ≤ (c-2*s)*((N/3 : ℕ):ℝ))
    (step : ∀ n, N ≤ n →
      (G (n-1) : ℝ)+1 ≤ G n ∨ (G (n/3) : ℝ)+c*((n/3 : ℕ):ℝ) ≤ G n) :
    ∀ n : ℕ, s*n-N ≤ G n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < N
    · have hn : (n : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt small)
      nlinarith [Nat.cast_nonneg (G n) (α:=ℝ),mul_nonneg
        (show 0 ≤ 1-s by linarith [hs.2]) (Nat.cast_nonneg n (α:=ℝ))]
    · have nl : N ≤ n := by omega
      rcases step n nl with hn|hn
      · have prev := ih (n-1) (by omega)
        have e : ((n-1 : ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        rw [e] at prev
        linarith [hs.2]
      · have prev := ih (n/3) (by omega)
        have scale : ((N/3 : ℕ):ℝ) ≤ ((n/3 : ℕ):ℝ) := by exact_mod_cast (show N/3 ≤ n/3 by omega)
        have rem : (n : ℝ) ≤ 3*((n/3 : ℕ):ℝ)+2 := by exact_mod_cast (show n ≤ 3*(n/3)+2 by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr margin) (sub_nonneg.mpr scale),
          mul_nonneg hs.1 (sub_nonneg.mpr rem)]

#print axioms lower_count

end Erdos142DefectDensity
