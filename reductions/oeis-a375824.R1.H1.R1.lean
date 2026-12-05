import OMAReductions.R_oeis_a375824_R1

namespace OMA.R_oeis_a375824_R1_H1_R1
open OMA.R_oeis_a375824_R1


private theorem finite_unshifted : ∀ c ∈ List.range 10, ∀ d ∈ List.range 10,
    0<c → 0<d → (fun n : ℕ => (Nat.digits 10 n).sum) (2*d^2+d)+(fun n : ℕ => (Nat.digits 10 n).sum) (c*(4*d+1))+(fun n : ℕ => (Nat.digits 10 n).sum) (2*c^2)=9 →
    c=1 ∧ d=3 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem finite_overlap : ∀ c ∈ List.range 10, ∀ d ∈ List.range 10,
    ∀ j ∈ List.range 3, 0<c → 0<d →
    (fun n : ℕ => (Nat.digits 10 n).sum) d+(fun n : ℕ => (Nat.digits 10 n).sum) (2*d^2+c*10^j)+(fun n : ℕ => (Nat.digits 10 n).sum) (4*c*d)+(fun n : ℕ => (Nat.digits 10 n).sum) (2*c^2) ≠ 9 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem finite_separated : ∀ c ∈ List.range 10, ∀ d ∈ List.range 10,
    0<c → 0<d →
    (fun n : ℕ => (Nat.digits 10 n).sum) d+((fun n : ℕ => (Nat.digits 10 n).sum) (2*d^2)+(fun n : ℕ => (Nat.digits 10 n).sum) c)+(fun n : ℕ => (Nat.digits 10 n).sum) (4*c*d)+(fun n : ℕ => (Nat.digits 10 n).sum) (2*c^2) ≠ 9 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem small_gaps : ∀ c ∈ List.range 10, ∀ d ∈ List.range 10,
    ∀ e ∈ List.range 4, ∀ k ∈ List.range (e+1), 0<c → 0<d →
    let a := c*10^e+d
    let v := 2*a^2*10^k+a
    210010000005 < 10^k*v → (fun n : ℕ => (Nat.digits 10 n).sum) v=9 → c=1 ∧ d=3 ∧ k=0 := by
  decide +kernel

/-- An even-index candidate with two nonzero decimal digits has the prescribed
form, for all digit positions including any run of trailing zeros. -/
theorem classify (c d e k : ℕ) (hc : 0<c) (hc9 : c<10) (hd : 0<d) (hd9 : d<10)
    (hk : k≤e)
    (hbig : 210010000005 < 10^k*(2*(c*10^e+d)^2*10^k+(c*10^e+d)))
    (hw : (fun n : ℕ => (Nat.digits 10 n).sum) (2*(c*10^e+d)^2*10^k+(c*10^e+d))=9) :
    c=1 ∧ d=3 ∧ k=0 := by
  have cm := List.mem_range.mpr hc9
  have dm := List.mem_range.mpr hd9
  by_cases es : e<4
  · exact small_gaps c cm d dm e (List.mem_range.mpr es) k (List.mem_range.mpr (by omega)) hc hd hbig hw
  have bigB : 10000 ≤ (10:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 4≤e)
  have low : 2*d^2 ≤ 162 := by nlinarith [Nat.mul_self_le_mul_self (show d≤9 by omega)]
  have cross : 4*c*d ≤ 324 := by nlinarith [Nat.mul_le_mul (show c≤9 by omega) (show d≤9 by omega)]
  by_cases kz : k=0
  · subst k
    simp only [pow_zero,mul_one] at hw
    have eq : 2*(c*10^e+d)^2+(c*10^e+d) =
        (2*d^2+d)+10^e*(c*(4*d+1)+10^e*(2*c^2)) := by ring
    try dsimp only at hw
    rw [eq, decimal_split _ _ e (by omega), decimal_split _ _ e (by nlinarith)] at hw
    obtain ⟨h1,h2⟩ := finite_unshifted c cm d dm hc hd (by simpa only [Nat.add_assoc] using hw)
    exact ⟨h1,h2,rfl⟩
  let j := e-k
  have esum : j+k=e := Nat.sub_add_cancel hk
  let S := (10:ℕ)^j
  let B := (10:ℕ)^e
  let T := (10:ℕ)^k
  have hBT : S*T=B := by dsimp [S,T,B]; rw [←pow_add,esum]
  have hT : 10≤T := Nat.pow_le_pow_right (by decide : 0<10) (show 1≤k by omega)
  have hS : 10*S ≤ B := by rw [← hBT]; nlinarith only [Nat.mul_le_mul_left S hT]
  have cb := Nat.mul_le_mul_right S (show c≤9 by omega)
  have lowB : 2*d^2+c*S < B := by
    change 10000≤B at bigB
    by_cases large : 163≤S <;> omega
  have cB : 4*c*d < B := by change 10000≤B at bigB; omega
  change (fun n : ℕ => (Nat.digits 10 n).sum) (2*(c*B+d)^2*T+(c*B+d))=9 at hw
  have eq : 2*(c*B+d)^2*T+(c*B+d) =
      d+T*((2*d^2+c*S)+B*(4*c*d+B*(2*c^2))) := by
    rw [←hBT]; ring
  try dsimp only at hw
  rw [eq, decimal_split _ _ k (show d<T by omega), decimal_split _ _ e lowB,
      decimal_split _ _ e cB] at hw
  by_cases js : j<3
  · exact False.elim (finite_overlap c cm d dm j (List.mem_range.mpr js) hc hd (by
      simpa only [Nat.add_assoc] using hw))
  · have sBig : 1000≤S := Nat.pow_le_pow_right (by decide : 0<10) (show 3≤j by omega)
    rw [Nat.mul_comm c S, decimal_split _ _ j (by change 2*d^2<S; omega)] at hw
    exact False.elim (finite_separated c cm d dm hc hd (by simpa only [Nat.add_assoc] using hw))

private theorem digits_all_zero (L : List ℕ) (h : L.filter (· != 0) = []) :
    Nat.ofDigits 10 L = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hz : x=0
    · subst x
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, if_false] at h
      simp [Nat.ofDigits_cons,ih h]
    · simp [List.filter_cons,hz] at h

private theorem single_digit (L : List ℕ) (bound : ∀ x∈L, x<10)
    (h : (L.filter (· != 0)).length ≤ 1) :
    Nat.ofDigits 10 L=0 ∨ ∃ c i : ℕ, 0<c ∧ c<10 ∧ Nat.ofDigits 10 L=c*10^i := by
  induction L with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    by_cases hz : x=0
    · subst x
      have hh : (xs.filter (· != 0)).length≤1 := by simpa using h
      rcases ih (fun y hy => bound y (by simp [hy])) hh with ht|⟨c,i,hc,hl,ht⟩
      · exact Or.inl (by simp [Nat.ofDigits_cons,ht])
      · exact Or.inr ⟨c,i+1,hc,hl,by rw [Nat.ofDigits_cons,ht,pow_succ]; ring⟩
    · have htail : xs.filter (· != 0) = [] := by
        apply List.length_eq_zero_iff.mp
        simpa [List.filter_cons,hz] using h
      exact Or.inr ⟨x,0,by omega,bound x (by simp),by simp [Nat.ofDigits_cons,digits_all_zero _ htail]⟩

private theorem cover_sparse (a : ℕ) (ha : ¬10∣a)
    (h : ((Nat.digits 10 a).filter (· != 0)).length ≤ 2) :
    a<10 ∨ ∃ c d i : ℕ, 0<c ∧ c<10 ∧ 0<d ∧ d<10 ∧ a=c*10^(i+1)+d := by
  have haz : a≠0 := by rintro rfl; simp at ha
  have du : a%10≠0 := fun h => ha (Nat.dvd_of_mod_eq_zero h)
  have hu : a%10<10 := Nat.mod_lt _ (by decide)
  rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) haz] at h
  have hcnt : ((Nat.digits 10 (a/10)).filter (· != 0)).length≤1 := by
    simpa [List.filter_cons,du] using h
  rcases single_digit (Nat.digits 10 (a/10)) (fun _ hx => Nat.digits_lt_base (by decide) hx) hcnt with z|⟨c,i,hc,hl,hci⟩
  · rw [Nat.ofDigits_digits] at z; exact Or.inl (by omega)
  · rw [Nat.ofDigits_digits] at hci
    refine Or.inr ⟨c,a%10,i,hc,hl,by omega,hu,?_⟩
    rw [pow_succ,←Nat.mul_assoc,←hci]
    omega

/-- For an unshifted even half-index only three-or-more nonzero digits remain. -/
def H1 : Prop := ∀ a : ℕ, ¬10∣a →
    3 ≤ ((Nat.digits 10 a).filter (· != 0)).length →
    (a%9=0 ∨ a%9=4) → 210010000005 < 2*a^2+a →
    (Nat.digits 10 (2*a^2+a)).sum=9 → ∃ e : ℕ, a=10^e+3

/-- At a positive shift the residual question is pure exclusion. -/
def H2 : Prop := ∀ a k : ℕ, 0<k → ¬10∣a → 10^k≤a →
    3 ≤ ((Nat.digits 10 a).filter (· != 0)).length →
    (a%9=0 ∨ a%9=4) → 210010000005 < 10^k*(2*a^2*10^k+a) →
    (Nat.digits 10 (2*a^2*10^k+a)).sum≠9

theorem main : H1 → H2 → OMA.R_oeis_a375824_R1.H1 := by
  intro unshifted shifted a k hu hk hr
  dsimp only
  intro hl hw
  change 210010000005 < 10^k*(2*a^2*10^k+a) at hl
  change (Nat.digits 10 (2*a^2*10^k+a)).sum=9 at hw
  change ∃ e : ℕ, a*10^k=10^e+3
  by_cases dense : 3≤((Nat.digits 10 a).filter (· != 0)).length
  · rcases Nat.eq_zero_or_pos k with rfl|hp
    · simpa using unshifted a hu dense hr (by simpa using hl) (by simpa using hw)
    · exact False.elim (shifted a k hp hu hk dense hr hl hw)
  rcases cover_sparse a hu (by omega) with small|⟨c,d,i,hc,hc9,hd,hd9,repr⟩
  · have kz : k=0 := by
      by_contra! h
      have bound : 10 ≤ (10:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 1 ≤ k)
      omega
    subst k
    simp only [pow_zero,mul_one,one_mul] at hl
    have := Nat.mul_self_le_mul_self (show a≤9 by omega)
    nlinarith
  · let e := i+1
    have base : 10≤(10:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<10) (show 1 ≤ (i+1) by omega)
    have ub : a<10^(e+1) := by
      have cb := Nat.mul_le_mul_right (10^e) (show c≤9 by omega)
      change a=c*10^e+d at repr
      rw [pow_succ]
      omega
    have ke : k≤e := by
      by_contra! bad
      have h := Nat.pow_le_pow_right (by decide : 0<10) (show e+1≤k by omega)
      omega
    change a=c*10^e+d at repr
    rw [repr] at hl hw ⊢
    obtain ⟨rfl,rfl,rfl⟩ := classify c d e k hc hc9 hd hd9 ke hl hw
    exact ⟨e,by simp⟩

end OMA.R_oeis_a375824_R1_H1_R1
