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


def affine : ℕ → ℕ → ℕ × ℕ
  | 0,_ => (3,1)
  | n+1,s => if s<2^n then affine n s else
      let a := affine n (s-2^n)
      (3*a.1,3*a.2+2^(n+1))

private theorem affine_high (n s : ℕ) : affine (n+1) (s+2^n) =
    (3*(affine n s).1,3*(affine n s).2+2^(n+1)) := by
  simp [affine,show ¬s+2^n < 2^n by omega]

theorem replay (n : ℕ) (x : ℝ) (hi : 1/2 ≤ Int.fract x) :
    (2 : ℝ)^(n+1)*step^[n+1] x = (affine n (code n x)).1*x + (affine n (code n x)).2 := by
  induction n with
  | zero =>
    simp only [Function.iterate_one, Nat.zero_add, code, affine, Nat.cast_ofNat, Nat.cast_one, pow_one]
    rw [step,if_neg (not_lt.mpr hi)]
    ring
  | succ n ih =>
    let u := step^[n+1] x
    change (2 : ℝ)^(n+1)*u = _ at ih
    have hs := code_lt n x
    change (2 : ℝ)^((n+1)+1)*step^[(n+1)+1] x = _
    rw [Function.iterate_succ_apply',pow_succ]
    change (2 : ℝ)^(n+1)*2*step u = _
    by_cases lo : Int.fract u < 1/2
    · have eq : code (n+1) x=code n x := by
        change code n x + 2^n*digit u = _
        simp only [digit,if_pos lo,mul_zero,add_zero]
      rw [eq,show affine (n+1) (code n x) = affine n (code n x) by simp [affine,hs]]
      rw [step,if_pos lo]
      linear_combination ih
    · have eq : code (n+1) x=code n x+2^n := by
        change code n x + 2^n*digit u = _
        simp only [digit,if_neg lo,mul_one]
      rw [eq,affine_high,step,if_neg lo]
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow]
      linear_combination 3*ih

private theorem nonneg_iter (n : ℕ) (x : ℝ) (h : 0 ≤ x) : 0 ≤ step^[n] x := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply',step]; split <;> positivity

def passed (B n s : ℕ) : Bool :=
  let a := affine n s
  decide (a.1 ≤ 2^(n+1) ∧ a.1*B+a.2+2^(n+1) ≤ 2^(n+1)*B)

private theorem passed_sound (B n : ℕ) (x : ℝ) (hx : (B : ℝ) ≤ x)
    (hi : 1/2 ≤ Int.fract x) (h : passed B n (code n x) = true) :
    |step^[n+1] x|+1 ≤ |x| := by
  let a := affine n (code n x)
  change decide (a.1 ≤ 2^(n+1) ∧ a.1*B+a.2+2^(n+1) ≤ 2^(n+1)*B) = true at h
  obtain ⟨hl,hh⟩ := of_decide_eq_true h
  have hl' : (a.1 : ℝ) ≤ (2 : ℝ)^(n+1) := by exact_mod_cast hl
  have hh' : (a.1 : ℝ)*B+a.2+(2 : ℝ)^(n+1) ≤ (2 : ℝ)^(n+1)*B := by exact_mod_cast hh
  have rep := replay n x hi
  change (2 : ℝ)^(n+1)*step^[n+1] x = a.1*x+a.2 at rep
  have h0 := le_trans (Nat.cast_nonneg B) hx
  rw [abs_of_nonneg (nonneg_iter _ x h0),abs_of_nonneg h0]
  apply le_of_mul_le_mul_left (a := (2 : ℝ)^(n+1)) _ (by positivity)
  nlinarith only [rep,hh',mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hx)]

def somePass (B : ℕ) : ℕ → ℕ → Bool
  | 0,s => passed B 0 s
  | n+1,s => passed B (n+1) s || somePass B n (if s<2^n then s else s-2^n)

private theorem trim_code (n : ℕ) (x : ℝ) :
    (if code (n+1) x < 2^n then code (n+1) x else code (n+1) x-2^n) = code n x := by
  have h := code_lt n x
  rcases digit_range (step^[n+1] x) with b | b
  · simp only [code,b,mul_zero,add_zero,if_pos h]
  · simp only [code,b,mul_one,if_neg (show ¬(code n x+2^n < 2^n) by omega),Nat.add_sub_cancel]

theorem somePass_sound (B n : ℕ) (x : ℝ) (hx : (B : ℝ) ≤ x) (hi : 1/2 ≤ Int.fract x)
    (h : somePass B n (code n x) = true) : ∃ t : ℕ, t ≤ n+1 ∧ |step^[t] x|+1 ≤ |x| := by
  induction n with
  | zero => exact ⟨1,by decide,passed_sound B 0 x hx hi h⟩
  | succ n ih =>
    simp only [somePass,trim_code,Bool.or_eq_true] at h
    rcases h with yes | prev
    · exact ⟨_,le_rfl,passed_sound B _ x hx hi yes⟩
    · obtain ⟨t,ht,hit⟩ := ih prev
      exact ⟨t,by omega,hit⟩

#print axioms somePass_sound


private theorem code_mod_two (n : ℕ) (x : ℝ) :
    code (n+1) x % 2 = digit (step x) := by
  induction n with
  | zero =>
    rcases digit_range (step x) with h | h <;> simp [code,h]
  | succ n ih =>
    change (code (n+1) x+2^(n+1)*digit (step^[(n+1)+1] x))%2 = _
    rw [show 2^(n+1)*digit (step^[(n+1)+1] x)=2*(2^n*digit (step^[(n+1)+1] x)) by ring,
      Nat.add_mul_mod_self_left,ih]

private def chosen (B n : ℕ) : Finset (Fin (2^(n+1))) :=
  Finset.univ.filter fun q => q.val%2=1 ∧ somePass B (n+1) q.val = true

theorem selected_translates (B n : ℕ) (x : ℝ) (hx : (B : ℝ) ≤ x) (hi : 1/2 ≤ Int.fract x) :
    ∃ S : Finset (Fin (2^(n+1))), S.card = (chosen B n).card ∧
      ∀ j ∈ S, 1/2 ≤ Int.fract (step (x+j.val)) ∧ ∃ t : ℕ, t ≤ n+2 ∧
        |step^[t] (x+j.val)|+1 ≤ |x+j.val| := by
  let e := Equiv.ofBijective _ (code_bijective (n+1) x)
  refine ⟨(chosen B n).map e.symm.toEmbedding,Finset.card_map _,?_⟩
  intro j hj
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hj
  have eq : code (n+1) (x+(e.symm w).val) = w.val := congrArg Fin.val (e.apply_symm_apply w)
  obtain ⟨odd,hpass⟩ := (Finset.mem_filter.mp hw).2
  change 1/2 ≤ Int.fract (step (x+(e.symm w).val)) ∧ _
  have hd := code_mod_two n (x+(e.symm w).val)
  rw [eq,odd] at hd
  refine ⟨?_,somePass_sound B (n+1) _ (by have := Nat.cast_nonneg (α:=ℝ) (e.symm w).val; linarith)
    (by simpa only [Int.fract_add_natCast] using hi) (by change somePass B (n+1) (code (n+1) (x+(e.symm w).val)) = true; rw [eq]; exact hpass)⟩
  by_contra! hlow
  simp only [digit,if_pos hlow] at hd
  contradiction

theorem adjacent_opposite (x : ℝ) : digit (step (x+1)) = 1-digit (step x) := by
  simpa using flip_next 0 x

set_option maxRecDepth 10000 in
private theorem count_eight : (chosen 5 6).card=34 := by decide +kernel

set_option maxRecDepth 40000 in
private theorem count_twelve : (chosen 5 10).card=728 := by decide +kernel

/-- In every block of 2048 consecutive integer translates of an upper-half seed
at least five, at least 728 double-rise starts descend by one in at most 12 steps. -/
theorem twelve_step_coverage (x : ℝ) (hx : 5 ≤ x) (hi : 1/2 ≤ Int.fract x) :
    ∃ S : Finset (Fin 2048), S.card = 728 ∧ ∀ j ∈ S,
      1/2 ≤ Int.fract (step (x+j.val)) ∧ ∃ t : ℕ, t ≤ 12 ∧ |step^[t] (x+j.val)|+1 ≤ |x+j.val| := by
  obtain ⟨S,hc,h⟩ := selected_translates 5 10 x hx hi
  exact ⟨S,hc.trans count_twelve,h⟩

#print axioms twelve_step_coverage

end FractionalCollatzWords
