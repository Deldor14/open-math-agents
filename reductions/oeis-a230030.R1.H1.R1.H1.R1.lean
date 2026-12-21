import OMAReductions.R_oeis_a230030_R1_H1_R1

-- Reduction oeis-a230030.R1.H1.R1.H1.R1 of step oeis-a230030.R1.H1.R1.H1
-- Credit: @Deldor14
-- The append argument reverses @Ajaypal260's good_append in R1.
-- Compare @tylerdegroff's middle block for the opposite sign in PR #218640.

namespace OMA.R_oeis_a230030_R1_H1_R1_H1_R1

lemma firstDigit {x : ℕ} (h : ∀ d ∈ Nat.digits 5 x, d ≤ 1) : x % 5 ≤ 1 := by
  by_cases z : x = 0
  · simp [z]
  apply h
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) z]
  exact List.mem_cons_self

/-- At every power-of-five scale there is a gap above its first quarter. -/
lemma quarter (e x : ℕ) (h : ∀ d ∈ Nat.digits 5 x, d ≤ 1) (lt : x < 5^e) :
    4*x < 5^e := by
  induction e generalizing x with
  | zero => simp only [pow_zero] at *; omega
  | succ e ih =>
    rw [pow_succ] at lt ⊢
    by_cases z : x = 0
    · rw [z,mul_zero]
      positivity
    have low := firstDigit h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) z] at h
    have high := ih (x/5) (fun d hd => h d (List.mem_cons_of_mem _ hd)) (by omega)
    omega

lemma separate {r h e : ℕ} (hr : r < 5^e) (hh : 0 < h)
    (ok : ∀ d ∈ Nat.digits 5 (r + 5^e*h), d ≤ 1) :
    (∀ d ∈ Nat.digits 5 r, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 h, d ≤ 1) := by
  have len := (Nat.digits_length_le_iff (by decide : 1 < 5) r).2 hr
  have eq := Nat.add_sub_of_le len
  rw [← eq, ← Nat.digits_append_zeroes_append_digits (by decide : 1 < 5) hh] at ok
  exact ⟨fun d hd => ok d (List.mem_append_left _ (List.mem_append_left _ hd)),
    fun d hd => ok d (List.mem_append_right _ hd)⟩

/-- The upper block rules out carry one. Its value would lie strictly
between a quarter of the square scale and that scale. -/
lemma carry_one {u e : ℕ} (he : 2 ≤ e) (lo : 5^e ≤ 2*u) (hi : 2*u < 2*5^e)
    (ok : ∀ d ∈ Nat.digits 5 (u^2+1), d ≤ 1) : False := by
  have big : 25 ≤ 5^e := Nat.pow_le_pow_right (by decide : 0 < 5) he
  have lt : u^2+1 < 5^(e+e) := by
    rw [pow_add]
    nlinarith [show u+1 ≤ 5^e by omega]
  have bad := quarter _ _ ok lt
  rw [pow_add] at bad
  nlinarith [Nat.mul_le_mul lo lo]

/-- If the high block ends in zero the carry is 1 mod 5 and at least 6. -/
def H1 : Prop :=
  ∀ e u c r : ℕ, 2 ≤ e → u % 5 = 3 → 3*5^e < u → 6 ≤ c → c % 5 = 1 →
    2*u = 5^e*c+r → r % 5 = 1 → 4*r < 5^e →
    (∀ d ∈ Nat.digits 5 r, d ≤ 1) → (∀ d ∈ Nat.digits 5 (u^2+c), d ≤ 1) → False

/-- If the high block ends in one the remaining classification is by
the exact valuation of the root minus one, with no free family index. -/
def H2 : Prop :=
  ∀ e u c r : ℕ, 2 ≤ e → u % 5 = 3 → 5^e < u → 2 ≤ c → c % 5 = 2 →
    2*u = 5^e*c+r → r % 5 = 1 → 4*r < 5^e →
    (∀ d ∈ Nat.digits 5 r, d ≤ 1) → (∀ d ∈ Nat.digits 5 (u^2+c), d ≤ 1) →
    (e = 3 ∧ u = 49062003) ∨
    (4 ≤ e ∧ u + 4*5^e = 25*(5^e)^3+15*(5^e)^2+3)

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1_H1_R1.H1 := by
  intro zeroCase oneCase k good
  by_cases hk : k = 0
  · exact Or.inl (by simp [hk])
  obtain ⟨t,u,unit,form⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk 5 (by decide)
  have up : 0 < u := Nat.pos_of_ne_zero (fun h => unit (by simp [h]))
  let e := t+2
  have he : 2 ≤ e := by dsimp [e]; omega
  have pos : 0 < 5^e := by positivity
  have scale : 5^e = 5^t * 25 := by rw [show e = t+2 from rfl, pow_add]; norm_num
  have root : 25*k+1 = 5^e*u+1 := by rw [scale,form]; ring
  have eq : 25*k^2+2*k = 5^t * (5^e*u^2+2*u) := by rw [scale,form]; ring
  rw [eq, Nat.digits_base_pow_mul (by decide : 1 < 5) (by positivity : 0 < 5^e*u^2+2*u)] at good
  have ok : ∀ d ∈ Nat.digits 5 (5^e*u^2+2*u), d ≤ 1 :=
    fun d hd => good d (List.mem_append_right _ hd)
  let c := 2*u / 5^e
  let r := 2*u % 5^e
  have split : 2*u = 5^e*c+r := (Nat.div_add_mod (2*u) (5^e)).symm
  have hr : r < 5^e := Nat.mod_lt _ pos
  have rep : 5^e*u^2+2*u = r + 5^e*(u^2+c) := by rw [split]; ring
  rw [rep] at ok
  obtain ⟨bottom,top⟩ := separate hr (by positivity) ok
  have bound := quarter e r bottom hr
  have lr := firstDigit bottom
  have dg : 5 ∣ 5^e*c := dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega : e ≠ 0)) _
  rw [Nat.dvd_iff_mod_eq_zero] at unit
  have link : (2*u)%5 = r%5 := by
    rw [split, Nat.add_mod, Nat.mod_eq_zero_of_dvd dg, zero_add, Nat.mod_mod]
  have hu : u % 5 = 3 := by
    rw [Nat.mul_mod] at link
    have vals : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
    rcases vals with v | v | v | v <;> rw [v] at link <;> norm_num at link <;> omega
  have rem : r % 5 = 1 := by omega
  have hc := firstDigit top
  rw [Nat.add_mod, Nat.pow_mod u 2 5, hu] at hc
  have cases : c%5 = 1 ∨ c%5 = 2 := by omega
  have ne : c ≠ 1 := by
    intro h
    rw [h] at top split
    rw [mul_one] at split
    exact carry_one he (by omega) (by omega) top
  rw [root]
  rcases cases with h | h
  · have six : 6 ≤ c := by
      by_contra! less
      have e5 : c ≠ 5 := by intro eq5; rw [eq5] at h; norm_num at h
      rw [Nat.mod_eq_of_lt (by omega : c < 5)] at h
      exact ne h
    have big : 3*5^e < u := by nlinarith [Nat.mul_le_mul_left (5^e) six, show 0 < r by omega]
    exact (zeroCase e u c r he hu big six h split rem bound bottom top).elim
  · have two : 2 ≤ c := by simpa only [h] using Nat.mod_le c 5
    have big : 5^e < u := by nlinarith [Nat.mul_le_mul_left (5^e) two, show 0 < r by omega]
    rcases oneCase e u c r he hu big two h split rem bound bottom top with ⟨ee,uu⟩ | ⟨le,poly⟩
    · exact Or.inr (Or.inl (by rw [ee,uu]; norm_num))
    · refine Or.inr (Or.inr ⟨e-4, ?_⟩)
      rw [Nat.sub_add_cancel le]
      have hp := congrArg (fun z : ℕ => 5^e*z) poly
      apply Nat.eq_sub_of_add_eq
      nlinarith only [hp]

end OMA.R_oeis_a230030_R1_H1_R1_H1_R1
