import RothJointContacts
import RothDoubling

open Erdos142JointContacts Finset

namespace Erdos142PaddedContacts

/-- Generator pairs encode an interval length and an upper rank cost. -/
inductive Lift (K : ℕ → ℕ → Prop) : ℕ → ℕ → Prop where
  | atom {n c} : K n c → Lift K n c
  | twice {n c} : Lift K n c → 0 < n → Lift K (2*n+1) (2*c)

inductive Mix (K : ℕ → ℕ → Prop) : ℕ → ℕ → Prop where
  | zero : Mix K 0 0
  | atom {n c} : K n c → Mix K n c
  | add {a b u v} : Mix K a u → Mix K b v → Mix K (a+b) (u+v)
  | weak {a b u v} : Mix K a u → b ≤ a → u ≤ v → Mix K b v

inductive Padded (K : ℕ → ℕ → Prop) : ℕ → ℕ → Prop where
  | zero : Padded K 0 0
  | atom {n c} : K n c → Padded K n c
  | add {a b u v} : Padded K a u → Padded K b v → Padded K (a+b) (u+v)
  | weak {a b u v} : Padded K a u → b ≤ a → u ≤ v → Padded K b v
  | twice {n c} : Padded K n c → 0 < n → Padded K (2*n+1) (2*c)

private theorem double_mix {K n c} (h : Mix (Lift K) n c) (hn : 0 < n) :
    Mix (Lift K) (2*n+1) (2*c) := by
  induction h with
  | zero => omega
  | atom h => exact .atom (.twice h hn)
  | @add a b u v x y ix iy =>
    by_cases pa : 0 < a
    · exact .weak (.add (ix pa) (.add y y)) (by omega) (by omega)
    · exact .weak (.add (.add x x) (iy (by omega))) (by omega) (by omega)
  | weak _ ab uv ih => exact .weak (ih (by omega)) (by omega) (by omega)

/-- Normal form: allowing padding anywhere in a derivation is equivalent
to padding the input pieces only, followed by ordinary covers. -/
theorem normal_form {K n c} : Padded K n c ↔ Mix (Lift K) n c := by
  constructor
  · intro h
    induction h with
    | zero => exact .zero
    | atom h => exact .atom (.atom h)
    | add _ _ h g => exact .add h g
    | weak _ le cost h => exact .weak h le cost
    | twice _ pos h => exact double_mix h pos
  · intro h
    induction h with
    | zero => exact .zero
    | atom h =>
      induction h with
      | atom h => exact .atom h
      | twice _ pos h => exact .twice h pos
    | add _ _ h g => exact .add h g
    | weak _ le cost h => exact .weak h le cost

theorem sound {K n c} (bounds : ∀ t u, K t u → rothNumberNat t ≤ u)
    (h : Padded K n c) : rothNumberNat n ≤ c := by
  induction h with
  | zero => simp
  | atom h => exact bounds _ _ h
  | add _ _ ih jh => exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add ih jh)
  | weak _ le cost ih => exact ((rothNumberNat.mono le).trans ih).trans cost
  | twice _ pos ih => exact (Erdos142Scale.odd_interval _ pos).trans (Nat.mul_le_mul_left 2 ih)

/-- At trial sites in the upper half, the ordinary cap update already
preserves every padded doubling inside the horizon. -/
theorem late_preserves_padding {P : ℕ → ℕ} (p : Profile P) {t N : ℕ} (late : N ≤ 2*t)
    (old : ∀ i, 0 < i → 2*i+1 ≤ N → P (2*i+1) ≤ 2*P i)
    (c i : ℕ) (hi : 0 < i) (fit : 2*i+1 ≤ N) :
    cut P t c (2*i+1) ≤ 2*cut P t c i := by
  rw [cut_prefix p (show i ≤ t by omega)]
  rcases le_total (P i) c with small|large
  · rw [min_eq_left small]
    exact (cut_le_base _ _ _ _).trans (old i hi fit)
  · rw [min_eq_right large]
    have h := cut_le_cost P t c (2*i+1) 2
    simpa [cost,Nat.sub_eq_zero_of_le (fit.trans late),p.zero] using h

end Erdos142PaddedContacts
#print axioms Erdos142PaddedContacts.normal_form
#print axioms Erdos142PaddedContacts.sound
#print axioms Erdos142PaddedContacts.late_preserves_padding
