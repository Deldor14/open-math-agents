import OMAReductions.R_oeis_a391251_R3

namespace OMA.R_oeis_a391251_R3_H2_R1
open OMA.S_oeis_a391251

/-- Two base-B digits of every odd power, with an explicit quotient. -/
theorem odd_expansion (B t : ℕ) (hb : 4≤B) :
    ∃ q : ℕ, (B-1)^(2*t+1)+1=(2*t+1)*B+B^2*q := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  induction t with
  | zero => exact ⟨0,by simp; omega⟩
  | succ t ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q*(b+3)^2+2*t*(b+2)+b+1,?_⟩
    rw [show 2*(t+1)+1=(2*t+1)+2 by omega,pow_add]
    rw [show 4+b-1=b+3 by omega] at *
    nlinarith only [congrArg (fun z => z*(b+3)^2) hq]

theorem low_two_blocks (B t : ℕ) (hb : 4≤B) :
    (B-1)^(2*t+1) % B^2 = (2*t % B)*B+(B-1) := by
  obtain ⟨q,hq⟩ := odd_expansion B t hb
  have dv := Nat.mod_add_div (2*t) B
  have hr := Nat.mod_lt (2*t) (show 0<B by omega)
  have bd : (2*t%B)*B+(B-1)<B^2 := by
    have := Nat.mul_le_mul_right B (show 2*t%B+1≤B by omega)
    rw [Nat.add_mul,one_mul] at this
    nlinarith only [this,Nat.sub_add_cancel (show 1≤B by omega)]
  have poly : (B-1)^(2*t+1) = ((2*t%B)*B+(B-1)) + B^2*((2*t)/B+q) := by
    nlinarith only [hq,congrArg (fun z => z*B) dv,Nat.sub_add_cancel (show 1≤B by omega)]
  rw [poly, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bd]

/-- Reflection of a fixed-width residue into the leading binary block. -/
theorem leading_block (x s r : ℕ) (hr : r<2^s) (hx : 2^s≤x)
    (lo : x%2^s=r) (pal : Nat.digits 2 x=(Nat.digits 2 x).reverse) :
    x/2^((Nat.digits 2 (x/2^s)).length) =
      Nat.ofDigits 2 (Nat.digitsAppend 2 s r).reverse := by
  let q := x/2^s
  have pos : 0<q := Nat.div_pos hx (by positivity)
  have rep : r+2^s*q=x := by rw [←lo]; exact Nat.mod_add_div _ _
  have len := (Nat.digits_length_le_iff (by decide : 1<2) r).2 hr
  have dec := Nat.digits_append_zeroes_append_digits (b:=2) (n:=r) (m:=q)
    (k:=s-(Nat.digits 2 r).length) (by decide) pos
  rw [show (Nat.digits 2 r).length+(s-(Nat.digits 2 r).length)=s by omega,rep] at dec
  change Nat.digitsAppend 2 s r ++ Nat.digits 2 q = Nat.digits 2 x at dec
  have mir := congrArg (Nat.ofDigits 2) pal
  rw [Nat.ofDigits_digits,←dec,List.reverse_append,Nat.ofDigits_append,List.length_reverse] at mir
  let rem := Nat.ofDigits 2 (Nat.digits 2 q).reverse
  have bound : rem < 2^(Nat.digits 2 q).length := by
    simpa [rem] using Nat.ofDigits_lt_base_pow_length (l:=(Nat.digits 2 q).reverse) (by decide : 1<2)
      (fun a ha => Nat.digits_lt_base (by decide) (by simpa using ha))
  change x/2^(Nat.digits 2 q).length=_
  nth_rw 1 [mir]
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt bound,zero_add]

/-- The leading 2n-bit prefix of any proper odd palindromic Mersenne power
is determined by its exponent modulo 2^n. -/
theorem mersenne_prefix (n t : ℕ) (hn : 2≤n) (ht : 1≤t)
    (pal : let x := (2^n-1)^(2*t+1); Nat.digits 2 x=(Nat.digits 2 x).reverse) :
    let B := 2^n
    let x := (B-1)^(2*t+1)
    x/2^((Nat.digits 2 (x/B^2)).length) =
      Nat.ofDigits 2 (Nat.digitsAppend 2 (2*n) ((2*t%B)*B+(B-1))).reverse := by
  let B := (2:ℕ)^n
  have b4 : 4≤B := Nat.pow_le_pow_right (by decide : 0<2) hn
  have power : (2:ℕ)^(2*n)=B^2 := by dsimp [B]; rw [Nat.mul_comm 2 n,pow_mul]
  have low := low_two_blocks B t b4
  have hbase : B^2 ≤ (B-1)^3 := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le b4
    rw [hb,show 4+b-1=b+3 by omega]
    nlinarith only [Nat.zero_le (b^3),Nat.zero_le (b^2),Nat.zero_le b]
  have large := hbase.trans (Nat.pow_le_pow_right (by omega : 0<B-1) (by omega : 3≤2*t+1))
  have h := leading_block ((B-1)^(2*t+1)) (2*n) ((2*t%B)*B+(B-1))
    (by rw [power,←low]; exact Nat.mod_lt _ (by positivity))
    (power ▸ large) (power ▸ low) pal
  simpa only [power] using h

open OMA.S_oeis_a391251

private theorem reversal (L : List ℕ) :
    ((Nat.ofDigits (2:ℕ) L.reverse : ℕ) : ZMod 3)+(-1:ZMod 3)^L.length*((Nat.ofDigits (2:ℕ) L : ℕ) : ZMod 3)=0 := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons a t ih =>
    rw [List.reverse_cons,Nat.ofDigits_append,Nat.ofDigits_singleton,Nat.ofDigits_cons,
        List.length_reverse,List.length_cons,pow_succ]
    push_cast at ih ⊢
    rw [show (2:ZMod 3) = -1 by decide] at ih ⊢
    linear_combination ih

theorem three_dvd_even_length {x : ℕ} (pal : IsBinPal x) (len : Even (Nat.digits 2 x).length) :
    3∣x := by
  have eq := reversal (Nat.digits 2 x)
  change Nat.digits 2 x=(Nat.digits 2 x).reverse at pal
  rw [←pal,Nat.ofDigits_digits,len.neg_one_pow,one_mul] at eq
  have zz : (x:ZMod 3)=0 := by
    have hu : (2:ZMod 3)≠0 := by decide
    apply (mul_eq_zero.mp (show (2:ZMod 3)*(x:ZMod 3)=0 by linear_combination eq)).resolve_left hu
  exact (ZMod.natCast_eq_zero_iff x 3).mp zz

theorem odd_width_for_odd_index (n m : ℕ) (hn : Odd n) (pal : IsBinPal ((2^n-1)^m)) :
    Odd (Nat.digits 2 ((2^n-1)^m)).length := by
  by_contra h
  have even := Nat.not_odd_iff_even.mp h
  have dvd := three_dvd_even_length pal even
  have z := (ZMod.natCast_eq_zero_iff ((2^n-1)^m) 3).mpr dvd
  have hp : (1:ℕ)≤2^n := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_pow,Nat.cast_sub hp,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      show (2:ZMod 3)=-1 by decide,hn.neg_one_pow] at z
  have one : (-1:ZMod 3)-1=1 := by decide
  simp [one] at z

open OMA.S_oeis_a391251

private theorem matching_bits (x i : ℕ) (hx : x≠0) (h : IsBinPal x) (hi : i<x.log2+1) :
    x.testBit i = x.testBit (x.log2-i) := by
  let l := Nat.digits 2 x
  have len : l.length=x.log2+1 := by
    simpa only [l,Nat.log2_eq_log_two] using Nat.length_digits 2 x (by decide) hx
  have ii : i<l.length := by omega
  have jj : l.length-1-i<l.length := by omega
  have mir : l=l.reverse := h
  have eq : l.getD i 0 = l.getD (l.length-1-i) 0 := by
    have hh := congrArg (fun z : List ℕ => z.getD i 0) mir
    change l.getD i 0 = l.reverse.getD i 0 at hh
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,ii,jj,List.getElem_reverse] using hh
  change (Nat.digits 2 x).getD i 0=(Nat.digits 2 x).getD (l.length-1-i) 0 at eq
  rw [Nat.getD_digits _ _ (by decide),Nat.getD_digits _ _ (by decide),len] at eq
  simpa only [Nat.testBit_eq_decide_div_mod_eq, Nat.add_sub_cancel, eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table : ∀ t ∈ List.range 32, ∀ n ∈ List.range 7, 0<t → 2≤n → 2^n<2*(2*t+1) →
    let x := (2^n-1)^(2*t+1)
    (∀ i ∈ List.range (min 25 (x.log2+1)), x.testBit i=x.testBit (x.log2-i)) →
    n=2 ∧ t=1 := by decide +kernel

/-- All candidates within the official power-size bound up to odd exponent 63. -/
theorem classify (n t : ℕ) (hn : 2≤n) (ht : 0<t) (small : t<32)
    (size : 2^n<2*(2*t+1)) (h : IsBinPal ((2^n-1)^(2*t+1))) : n=2 ∧ t=1 := by
  have nb : n<7 := by
    by_contra! contra
    have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) contra
    norm_num1 at p
    omega
  apply table t (List.mem_range.mpr small) n (List.mem_range.mpr nb) ht hn size
  intro i hi
  have bound := List.mem_range.mp hi
  have base : 4≤(2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<2) hn
  apply matching_bits _ i (pow_ne_zero _ (by omega)) h
  omega

/-- For powers of three the leading four binary digits must be 1100 or
1101, selected by the parity of the half-exponent. -/
def H1 : Prop := ∀ t : ℕ, 32≤t →
    let x := 3^(2*t+1)
    x/2^((Nat.digits 2 (x/16)).length)=(if t%2=0 then 12 else 13) →
    ¬ IsBinPal x

/-- Larger Mersenne bases need only be tested in their predicted leading
2n-bit window, and odd n also requires odd total binary length. -/
def H2 : Prop := ∀ n t : ℕ, 3≤n → 32≤t → 2^n<2*(2*t+1) →
    let B := 2^n
    let x := (B-1)^(2*t+1)
    x/2^((Nat.digits 2 (x/B^2)).length) =
      Nat.ofDigits 2 (Nat.digitsAppend 2 (2*n) ((2*t%B)*B+(B-1))).reverse →
    (Odd n → Odd (Nat.digits 2 x).length) → ¬ IsBinPal x

theorem main : H1 → H2 → OMA.R_oeis_a391251_R3.H2 := by
  intro three bigger n e hn he size pal
  let t := e-1
  have ht : 1≤t := by dsimp [t]; omega
  have ex : 2*e-1=2*t+1 := by dsimp [t]; omega
  rw [ex] at size pal ⊢
  by_cases sm : t<32
  · obtain ⟨rfl,ot⟩ := classify n t hn ht sm size pal
    left; rw [ot]; decide
  have pref := mersenne_prefix n t hn ht pal
  by_cases base : n=2
  · subst n
    apply False.elim
    apply three t (by omega) _ pal
    change 3^(2*t+1)/2^((Nat.digits 2 (3^(2*t+1)/16)).length) =
      Nat.ofDigits 2 (Nat.digitsAppend 2 4 (2*t%4*4+3)).reverse at pref
    rw [pref]
    by_cases hz : t%2=0
    · rw [if_pos hz,show 2*t%4=0 by omega]; decide
    · rw [if_neg hz,show 2*t%4=2 by omega]; decide
  · exact False.elim (bigger n t (by omega) (by omega) size pref
        (fun odd => odd_width_for_odd_index n (2*t+1) odd pal) pal)

end OMA.R_oeis_a391251_R3_H2_R1
