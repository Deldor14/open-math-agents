import OMAStatements.S_arxiv_2006_11634

/-! Dyadic translations and binary itineraries for the real fractional Collatz map. -/

namespace FractionalCollatzWords

open OMA.S_arxiv_2006_11634

noncomputable def digit (x : ℝ) : ℕ := if Int.fract x < 1/2 then 0 else 1
noncomputable def mult (x : ℝ) : ℕ := if Int.fract x < 1/2 then 1 else 3
noncomputable def gain : ℕ → ℝ → ℕ
  | 0, _ => 1
  | n+1, x => gain n x * mult (step^[n] x)

private theorem odd_mult (x : ℝ) : Odd (mult x) := by unfold mult; split <;> decide

theorem odd_gain (n : ℕ) (x : ℝ) : Odd (gain n x) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih => exact ih.mul (odd_mult _)

private theorem step_shift (x : ℝ) (q : ℕ) :
    step (x+q) = step x + (mult x : ℝ)*q/2 := by
  unfold step mult
  rw [Int.fract_add_natCast]
  split <;> push_cast <;> ring

theorem translate (n q : ℕ) (x : ℝ) :
    step^[n] (x+(2^n*q : ℕ)) = step^[n] x + (gain n x*q : ℕ) := by
  induction n generalizing q with
  | zero => simp [gain]
  | succ n ih =>
    rw [show 2^(n+1)*q = 2^n*(2*q) by ring, Function.iterate_succ_apply', ih,
      Function.iterate_succ_apply', step_shift]
    simp only [gain,Nat.cast_mul,Nat.cast_ofNat]
    ring

private theorem digit_range (x : ℝ) : digit x = 0 ∨ digit x = 1 := by
  unfold digit; split <;> simp

private theorem digit_half (x : ℝ) : digit (x+1/2) = 1-digit x := by
  have f0 := Int.fract_nonneg x
  have f1 := Int.fract_lt_one x
  have splitx := Int.fract_add_floor x
  unfold digit
  by_cases lo : Int.fract x < 1/2
  · have eq : x+1/2 = (Int.fract x+1/2)+(⌊x⌋ : ℝ) := by linarith
    rw [eq,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    rw [if_pos lo,if_neg (show ¬Int.fract x+1/2 < 1/2 by linarith)]
  · have eq : x+1/2 = (Int.fract x-1/2)+((⌊x⌋+1 : ℤ) : ℝ) := by push_cast; linarith
    rw [eq,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    rw [if_neg lo,if_pos (show Int.fract x-1/2 < 1/2 by linarith)]

private theorem digit_int_shift (x : ℝ) (q : ℕ) : digit (x+q) = digit x := by
  simp [digit]

theorem flip_next (n : ℕ) (x : ℝ) :
    digit (step^[n+1] (x+(2^n : ℕ))) = 1-digit (step^[n+1] x) := by
  have high := translate n 1 x
  simp only [mul_one] at high
  rw [Function.iterate_succ_apply',high,step_shift,Function.iterate_succ_apply']
  obtain ⟨q,hq⟩ := (odd_mult (step^[n] x)).mul (odd_gain n x)
  have eq : (mult (step^[n] x) : ℝ)*gain n x/2 = 1/2+q := by
    have hc := congrArg (fun a : ℕ => (a : ℝ)) hq
    push_cast at hc
    linarith
  rw [eq,← add_assoc,digit_int_shift,digit_half]


noncomputable def code : ℕ → ℝ → ℕ
  | 0,_ => 0
  | n+1,x => code n x + 2^n*digit (step^[n+1] x)

private theorem code_lt (n : ℕ) (x : ℝ) : code n x < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rcases digit_range (step^[n+1] x) with h | h <;> simp only [code,h,mul_zero,mul_one,pow_succ] <;> omega

theorem code_shift (n q : ℕ) (x : ℝ) : code n (x+(2^n*q : ℕ)) = code n x := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [code,translate,digit_int_shift]
    rw [show 2^(n+1)*q=2^n*(2*q) by ring,ih]

private theorem lift_code {n q w : ℕ} (hw : w≤1) (x : ℝ) :
    ∃ r : ℕ, r ≤ q+2^n ∧ code (n+1) (x+r) = code n (x+q)+2^n*w := by
  let u := x+(q : ℝ)
  by_cases hb : digit (step^[n+1] u) = w
  · exact ⟨q,Nat.le_add_right q _,by simpa only [code, u] using congrArg (fun a => code n u+2^n*a) hb⟩
  · have hflip := flip_next n u
    have hc := code_shift n 1 u
    simp only [mul_one] at hc
    have hd : digit (step^[n+1] (u+(2^n : ℕ)))=w := by
      rcases digit_range (step^[n+1] u) with h | h <;> omega
    refine ⟨q+2^n,le_rfl,?_⟩
    rw [Nat.cast_add,← add_assoc]
    change code n (u+(2^n : ℕ))+2^n*digit (step^[n+1] (u+(2^n : ℕ))) = _
    rw [hc,hd]

theorem realize (n : ℕ) (x : ℝ) : ∀ s : ℕ, s < 2^n → ∃ q : ℕ, q < 2^n ∧ code n (x+q)=s := by
  induction n with
  | zero => intro s hs; exact ⟨0,by decide,by change 0=s; norm_num at hs; omega⟩
  | succ n ih =>
    intro s hs
    rw [pow_succ] at hs ⊢
    by_cases small : s < 2^n
    · obtain ⟨q,hq,eq⟩ := ih s small
      obtain ⟨r,hr,hit⟩ := lift_code (n:=n) (q:=q) (w:=0) (by decide) x
      exact ⟨r,by omega,by simpa [eq] using hit⟩
    · obtain ⟨q,hq,eq⟩ := ih (s-2^n) (by omega)
      obtain ⟨r,hr,hit⟩ := lift_code (n:=n) (q:=q) (w:=1) (by decide) x
      refine ⟨r,by omega,?_⟩
      rw [eq,mul_one] at hit
      omega

/-- Among consecutive integer translates of any real seed, every word of the
next n branch choices (steps numbered 1,...,n) occurs exactly once per period. -/
theorem code_bijective (n : ℕ) (x : ℝ) : Function.Bijective
    (fun q : Fin (2^n) => (⟨code n (x+q.val),code_lt _ _⟩ : Fin (2^n))) := by
  apply Finite.surjective_iff_bijective.mp
  intro s
  obtain ⟨q,hq,h⟩ := realize n x s s.isLt
  exact ⟨⟨q,hq⟩,Fin.ext h⟩

#print axioms code_bijective

#print axioms translate
#print axioms flip_next

private theorem digits_of_max (n : ℕ) (x : ℝ) (eq : code n x + 1 = 2^n) :
    ∀ i : ℕ, 1 ≤ i → i ≤ n → digit (step^[i] x)=1 := by
  induction n with
  | zero => intro i h1 h0; omega
  | succ n ih =>
    have hlt := code_lt n x
    have pos : 0 < 2^n := by positivity
    simp only [code,pow_succ] at eq
    rcases digit_range (step^[n+1] x) with h | h
    · simp only [h,mul_zero,add_zero] at eq; omega
    · simp only [h,mul_one] at eq
      intro i lo hi
      by_cases last : i=n+1
      · simpa only [last] using h
      · exact ih (by omega) i lo (by omega)

/-- Every upper-half seed has a nearby integer translate with an arbitrarily
long strictly increasing initial orbit. This rules out any uniform time bound
for the one-unit descent problem, even arbitrarily far along the positive axis. -/
theorem long_increasing (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hi : 1/2 ≤ Int.fract x) :
    ∃ j : ℕ, j < 2^n ∧ ∀ i : ℕ, i ≤ n →
      step^[i] (x+j) < step^[i+1] (x+j) := by
  have pos : 0 < 2^n := by positivity
  obtain ⟨j,hj,word⟩ := realize n x (2^n-1) (by omega)
  let y := x+(j : ℝ)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have pre : code n y + 1 = 2^n := by change code n (x+j)+1=2^n; rw [word]; omega
  have first : 1/2 ≤ Int.fract y := by simpa only [y,Int.fract_add_natCast] using hi
  have nonneg (i : ℕ) : 0 ≤ step^[i] y := by
    induction i with
    | zero => exact hy
    | succ i ih => rw [Function.iterate_succ_apply',step]; split <;> positivity
  refine ⟨j,hj,?_⟩
  intro i h
  have upper : ¬Int.fract (step^[i] y) < 1/2 := by
    by_cases h0 : i=0
    · simpa only [h0,Function.iterate_zero, id_eq,not_lt] using first
    · have hbit := digits_of_max n y pre i (by omega) h
      intro lo
      simp only [digit,if_pos lo] at hbit
      contradiction
  change step^[i] y < step^[i+1] y
  rw [Function.iterate_succ_apply',step,if_neg upper]
  linarith [nonneg i]

#print axioms long_increasing

end FractionalCollatzWords
