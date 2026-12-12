import SquareBounds
namespace TruncatedSquare.SquareBounds
open OMA.S_oeis_a249565
open TruncatedSquare

def allowed (upper : Bool) (d : Dir) (s : Mask) : Prop :=
  if upper then s.card ≠ 1 else d.val < 2
instance (u d s) : Decidable (allowed u d s) := by unfold allowed; split <;> infer_instance

/-- Number of first exits after exactly k steps within the current small square. -/
def exits (u : Bool) : ℕ → Dir → Mask → ℕ
  | 0,d,s => if allowed u d s then 1 else 0
  | k+1,d,s =>
    (if d+1 ∈ s then 0 else exits u k (d+1) (insert (d+1) s)) +
    (if d+3 ∈ s then 0 else exits u k (d+3) (insert (d+3) s))

private theorem four : ∀ (u : Bool) (d : Dir) (s : Mask), d ∈ s → exits u 4 d s = 0 := by decide
private theorem small : ∀ (u : Bool) (d : Dir) (s : Mask),
    exits u 0 d s + exits u 1 d s + exits u 2 d s + exits u 3 d s ≤ 15 := by decide
private theorem nonemptyUpper : ∀ (d : Dir) (s : Mask), d ∈ s →
    1 ≤ exits true 0 d s + exits true 1 d s := by decide
private theorem enter : ∀ (u : Bool) (d : Dir), (u = true ∨ d.val ≥ 2) →
    exits u 0 d {d} = 0 ∧ exits u 1 d {d} = (if u then 2 else 1) ∧
    exits u 2 d {d} = 2 ∧ exits u 3 d {d} = (if u then 2 else 1) := by decide

def weight (r : ℝ) (u : Bool) (d : Dir) (s : Mask) : ℝ :=
  (exits u 0 d s : ℝ)*r^3 + (exits u 1 d s : ℝ)*r^2 +
  (exits u 2 d s : ℝ)*r + (exits u 3 d s : ℝ)
def entry (r : ℝ) (u : Bool) : ℝ := if u then 2*r^2 + 2*r + 2 else r^2+2*r+1

theorem entryWeight (r : ℝ) (u : Bool) (d : Dir) (h : u = true ∨ 2 ≤ d.val) :
    weight r u d {d} = entry r u := by
  obtain ⟨a,b,c,e⟩ := enter u d h
  cases u <;> simp_all [weight,entry]

def evalStep (d : Dir) (s : Mask) (f : Dir → Mask → ℝ) (crossValue : ℝ) : ℝ :=
  (if d+1 ∈ s then 0 else f (d+1) (insert (d+1) s)) +
  (if d+3 ∈ s then 0 else f (d+3) (insert (d+3) s)) + crossValue

theorem balance (r : ℝ) (u : Bool) (d : Dir) (s : Mask) (hd : d ∈ s) :
    r * weight r u d s = evalStep d s (weight r u) (if allowed u d s then r^4 else 0) := by
  have E (k : ℕ) : (exits u (k+1) d s : ℝ) =
      (if d+1 ∈ s then 0 else (exits u k (d+1) (insert (d+1) s) : ℝ)) +
      (if d+3 ∈ s then 0 else (exits u k (d+3) (insert (d+3) s) : ℝ)) := by
    rw [exits,Nat.cast_add]
    split_ifs <;> simp only [Nat.cast_zero]
  have E0 := E 0
  have E1 := E 1
  have E2 := E 2
  have E3 := E 3
  have E4 := four u d s hd
  norm_num only at E0 E1 E2 E3
  rw [E4,Nat.cast_zero] at E3
  unfold weight evalStep
  rw [E0,E1,E2,exits]
  by_cases h1 : d+1 ∈ s <;> by_cases h2 : d+3 ∈ s <;> by_cases hc : allowed u d s <;>
    simp only [h1,h2,hc,if_true,if_false,Nat.cast_one,Nat.cast_zero] at E3 ⊢ <;> linear_combination E3

theorem weightBound (r : ℝ) (hr : 1 ≤ r) (u : Bool) (d : Dir) (s : Mask) :
    weight r u d s ≤ 15*r^3 := by
  have h := small u d s
  have H : (exits u 0 d s : ℝ) + exits u 1 d s + exits u 2 d s + exits u 3 d s ≤ 15 := by exact_mod_cast h
  have h2 : r ≤ r^2 := by nlinarith
  have h3 : r^2 ≤ r^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg r)]
  unfold weight
  calc
    _ ≤ (exits u 0 d s : ℝ)*r^3 + (exits u 1 d s : ℝ)*r^3 +
        (exits u 2 d s : ℝ)*r^3 + (exits u 3 d s : ℝ)*r^3 := by
          nth_rw 1 [← mul_one (exits u 3 d s : ℝ)]
          gcongr <;> linarith
    _ = ((exits u 0 d s : ℝ) + exits u 1 d s + exits u 2 d s + exits u 3 d s) * r^3 := by ring
    _ ≤ _ := by gcongr

theorem one_le_weight (r : ℝ) (hr : 1 ≤ r) (d : Dir) (s : Mask) (hd : d ∈ s) :
    1 ≤ weight r true d s := by
  have H : (1:ℝ) ≤ (exits true 0 d s : ℝ) + exits true 1 d s := by exact_mod_cast nonemptyUpper d s hd
  have h2 : 1 ≤ r^2 := one_le_pow₀ hr
  have h3 : 1 ≤ r^3 := one_le_pow₀ hr
  unfold weight
  nlinarith only [H, mul_nonneg (Nat.cast_nonneg (exits true 0 d s)) (sub_nonneg.mpr h3),
    mul_nonneg (Nat.cast_nonneg (exits true 1 d s)) (sub_nonneg.mpr h2),
    mul_nonneg (Nat.cast_nonneg (exits true 2 d s)) (zero_le_one.trans hr),Nat.cast_nonneg (α:=ℝ) (exits true 3 d s)]

end TruncatedSquare.SquareBounds
