import OMAReductions.R_oeis_a127081_R1_H2_R1
import Mathlib

/-!
# Explicit Leech hemisphere certificate
Classical Leech lattice via the extended binary Golay code (Conway and Sloane,
Sphere Packings, Lattices and Groups). Musin gives the hemisphere count in
https://arxiv.org/abs/math/0511071, section 4. Desk note 1326660 and PR 194183
identify the construction and the required integral certificate.
The kernel checks the binary code weights and the three disjoint families,
counting 1015 + 72160 + 71680 vectors of squared norm 32.
-/

namespace LeechHemisphere
abbrev Msg := BitVec 12
abbrev Word := BitVec 24
abbrev Coord := Fin 24

/-- Cyclic binary Golay generator extended by its parity coordinate. -/
def encode (m : Msg) : Word :=
  (if m.getLsbD 0 then 0x800ae3 else 0) ^^^
  (if m.getLsbD 1 then 0x8015c6 else 0) ^^^
  (if m.getLsbD 2 then 0x802b8c else 0) ^^^
  (if m.getLsbD 3 then 0x805718 else 0) ^^^
  (if m.getLsbD 4 then 0x80ae30 else 0) ^^^
  (if m.getLsbD 5 then 0x815c60 else 0) ^^^
  (if m.getLsbD 6 then 0x82b8c0 else 0) ^^^
  (if m.getLsbD 7 then 0x857180 else 0) ^^^
  (if m.getLsbD 8 then 0x8ae300 else 0) ^^^
  (if m.getLsbD 9 then 0x95c600 else 0) ^^^
  (if m.getLsbD 10 then 0xab8c00 else 0) ^^^
  (if m.getLsbD 11 then 0xd71800 else 0)

theorem encode_xor (u v : Msg) : encode (u ^^^ v) = encode u ^^^ encode v := by
  have row (x y : Bool) (r : Word) : (if x ^^ y then r else 0) =
      (if x then r else 0) ^^^ (if y then r else 0) := by cases x <;> cases y <;> simp
  simp only [encode,BitVec.getLsbD_xor,row]
  ac_rfl
theorem encode_zero : encode 0 = 0 := by decide +kernel
theorem encode_ones : encode 3189 = (-1 : Word) := by decide +kernel

def bit (m : Msg) (i : Coord) := (encode m).getLsbD i.val
theorem bit_zero (i : Coord) : bit 0 i = false := by
  unfold bit
  rw [encode_zero]
  simp
theorem bit_ones (i : Coord) : bit 3189 i = true := by
  unfold bit
  rw [encode_ones]
  exact (show ∀ j : Coord, (-1 : Word).getLsbD j.val = true by decide +kernel) i
theorem bit_xor (u v : Msg) (i : Coord) : bit (u ^^^ v) i = (bit u i ^^ bit v i) := by
  unfold bit
  rw [encode_xor,BitVec.getLsbD_xor]
def wt (m : Msg) : ℕ := ∑ i : Coord, (bit m i).toNat
def pop (x : Word) : ℕ := ((List.range 24).map (fun i => (x.getLsbD i).toNat)).sum
theorem wt_eq (m : Msg) : wt m = pop (encode m) := by
  unfold wt pop bit
  rw [← List.toFinset_finRange 24,List.sum_toFinset _ (List.nodup_finRange _)]
  congr 1

end LeechHemisphere

namespace LeechHemisphere
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem code_checks : ∀ t : Fin 4096,
    let m : Msg := BitVec.ofNat 12 t.val
    pop (encode m)%4 = 0 ∧ (m≠0 → 8 ≤ pop (encode m)) := by decide +kernel
end LeechHemisphere

namespace LeechHemisphere
theorem weights (m : Msg) : wt m % 4=0 ∧ (m≠0 → 8 ≤ wt m) := by
  rw [wt_eq]
  have h : BitVec.ofNat 12 m.toFin.val = m := by
    apply BitVec.eq_of_toNat_eq
    exact Nat.mod_eq_of_lt m.toFin.isLt
  have H := code_checks m.toFin
  dsimp only at H
  rwa [h] at H

theorem encode_injective : Function.Injective encode := by
  intro u v h
  by_contra ne
  have nz : u ^^^ v ≠ 0 := fun H => ne (BitVec.xor_eq_zero_iff.mp H)
  have small : wt (u ^^^ v)=0 := by
    rw [wt_eq,encode_xor,h]
    simp [pop]
  have H := (weights _).2 nz
  omega
end LeechHemisphere

namespace LeechHemisphere
abbrev ZVec := Coord → ℤ
def normSq (v : ZVec) : ℤ := ∑ i, v i^2
def Valid (p : Bool) (m : Msg) (v : ZVec) : Prop :=
  (∀ i, v i % 4 = (p.toNat : ℤ) + 2*((bit m i).toNat : ℤ)) ∧
  (∑ i, v i) % 8 = 4*(p.toNat : ℤ)
def InL (v : ZVec) : Prop := ∃ p m, Valid p m v

set_option maxHeartbeats 600000 in
private theorem residue_sub (a b : ℤ) (p q c d : Bool)
    (A : a%4=(p.toNat:ℤ)+2*(c.toNat:ℤ)) (B : b%4=(q.toNat:ℤ)+2*(d.toNat:ℤ)) :
    (a-b)%4 = ((p ^^ q).toNat : ℤ)+2*(((c ^^ d) ^^ (!p && q)).toNat : ℤ) := by
  cases p <;> cases q <;> cases c <;> cases d <;> simp_all <;> omega

set_option maxHeartbeats 600000 in
private theorem carryBit (p q : Bool) (m n : Msg) (i : Coord) :
    bit ((m ^^^ n) ^^^ (if !p && q then 3189 else 0)) i =
      ((bit m i ^^ bit n i) ^^ (!p && q)) := by
  rw [bit_xor,bit_xor]
  cases H : (!p && q) <;> simp only [Bool.false_eq_true,if_false,if_true,bit_ones,bit_zero]

set_option maxHeartbeats 600000 in
theorem sub_valid {v w : ZVec} (hv : InL v) (hw : InL w) : InL (v-w) := by
  obtain ⟨p,m,P,S⟩ := hv
  obtain ⟨q,n,Q,T⟩ := hw
  refine ⟨p ^^ q,(m ^^^ n) ^^^ (if !p && q then 3189 else 0),?_,?_⟩
  · intro i
    rw [carryBit]
    exact residue_sub _ _ _ _ _ _ (P i) (Q i)
  · simp only [Pi.sub_apply,Finset.sum_sub_distrib]
    cases p <;> cases q <;> simp_all <;> omega

set_option maxHeartbeats 600000 in
private theorem sq_four {x : ℤ} (h : x%4=2) : 4 ≤ x^2 := by
  obtain H|H : x ≤ -2 ∨ 2 ≤ x := by omega
  · nlinarith [sq_nonneg (x+2)]
  · nlinarith [sq_nonneg (x-2)]

set_option maxHeartbeats 600000 in
private theorem sq_nine {x : ℤ} (odd : x%2=1) (h : x≠1 ∧ x≠ -1) : 9 ≤ x^2 := by
  obtain H|H : x ≤ -3 ∨ 3 ≤ x := by omega
  · nlinarith [sq_nonneg (x+3)]
  · nlinarith [sq_nonneg (x-3)]

set_option maxHeartbeats 600000 in
private theorem multiple {x : ℤ} (h : x%4=0) : 32 ∣ x^2-4*x := by
  have H := Int.emod_add_mul_ediv x 4
  let k := x/4
  have hx : x=4*k := by dsimp [k]; omega
  rw [hx]
  rcases Int.even_or_odd k with ⟨t,ht⟩|⟨t,ht⟩
  · rw [ht]; exact ⟨2*t^2-t,by ring⟩
  · rw [ht]; exact ⟨2*t^2+t,by ring⟩

set_option maxHeartbeats 600000 in
private theorem wt_int (m : Msg) : ∑ i : Coord, ((bit m i).toNat : ℤ) = (wt m : ℤ) := by
  simp only [wt,Nat.cast_sum]

set_option maxHeartbeats 600000 in
theorem minimum {v : ZVec} (hv : InL v) (nz : v ≠ 0) : 32 ≤ normSq v := by
  obtain ⟨p,m,C,S⟩ := hv
  cases p with
  | false =>
    by_cases hm : m=0
    · subst m
      have all4 (i : Coord) : v i%4=0 := by simpa only [bit_zero,Bool.toNat_false,Nat.cast_zero,mul_zero,add_zero] using C i
      have sum8 : (∑ i, v i)%8=0 := by simpa using S
      have D := Finset.dvd_sum (s:=Finset.univ) (fun i (_ : i ∈ (Finset.univ:Finset Coord)) => multiple (all4 i))
      rw [Finset.sum_sub_distrib,← Finset.mul_sum] at D
      have pos : 0 < normSq v := by
        obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
          by_contra! h
          exact nz (funext h)
        have lower := Finset.single_le_sum (f:=fun i => (v i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
        exact (sq_pos_of_ne_zero hi).trans_le lower
      change 32 ≤ ∑ i, v i^2
      unfold normSq at pos
      omega
    · have h (i : Coord) : 4*((bit m i).toNat : ℤ) ≤ v i^2 := by
        cases B : bit m i with
        | false => simpa using sq_nonneg (v i)
        | true => simpa using sq_four (by simpa [B] using C i : v i%4=2)
      have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
      rw [← Finset.mul_sum,wt_int] at bound
      have lower := (weights m).2 hm
      unfold normSq
      omega
  | true =>
    have odd (i : Coord) : v i%2=1 := by
      have H := C i
      cases B : bit m i <;> simp [B] at H <;> omega
    by_cases small : ∀ i, v i=1 ∨ v i= -1
    · have val (i : Coord) : v i = 1 - 2*((bit m i).toNat : ℤ) := by
        have h := C i
        cases B : bit m i <;> simp [B] at h ⊢ <;> rcases small i with T|T <;> omega
      have total : ∑ i, v i = 24-2*(wt m:ℤ) := by
        simp_rw [val]
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,wt_int]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
        rfl
      rw [total] at S
      have D := (weights m).1
      simp only [Bool.toNat_true,Nat.cast_one,mul_one] at S
      omega
    · obtain ⟨j,hj⟩ := Classical.not_forall.mp small
      have main := sq_nine (odd j) (not_or.mp hj)
      have lb (i : Coord) : (1:ℤ)+(if i=j then 8 else 0) ≤ v i^2 := by
        by_cases H : i=j
        · subst i; simpa using main
        · have ne : v i ≠ 0 := by have := odd i; omega
          have H' := sq_pos_of_ne_zero ne
          simpa only [if_neg H,add_zero] using (show (1:ℤ) ≤ v i^2 by omega)
      have B := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => lb i)
      simpa [normSq,Finset.sum_add_distrib,Coord] using B
end LeechHemisphere

namespace LeechHemisphere
def sg (b : Bool) : ℤ := if b then -1 else 1
theorem sg_square (b : Bool) : sg b^2=1 := by cases b <;> decide
theorem sg_eq (b : Bool) : sg b=1-2*(b.toNat:ℤ) := by cases b <;> decide
theorem sg_inj : Function.Injective sg := by intro a b; cases a <;> cases b <;> decide
def hemi (v : ZVec) : Prop := 0 ≤ v 0 + v 1
instance (v : ZVec) : Decidable (hemi v) := inferInstanceAs (Decidable (0 ≤ v 0 + v 1))

abbrev AIndex := Fin 2304
def ai (a : AIndex) := a.val/96
def aj (a : AIndex) := a.val/4%24
def aVec (a : AIndex) (i : Coord) : ℤ :=
  if i.val=ai a then 4*sg (a.val.testBit 0)
  else if i.val=aj a then 4*sg (a.val.testBit 1) else 0
def aGood (a : AIndex) := ai a < aj a ∧ hemi (aVec a)
instance (a : AIndex) : Decidable (aGood a) := inferInstanceAs (Decidable (_ ∧ _))
def decodeA (v : ZVec) : ℕ :=
  match (List.finRange 24).filter (fun i => v i ≠ 0) with
  | [i,j] => 96*i.val+4*j.val+(decide (v i<0)).toNat+2*(decide (v j<0)).toNat
  | _ => 2304

def supp (m : Msg) : Finset Coord := Finset.univ.filter (fun i => bit m i=true)
theorem card_supp (m : Msg) : (supp m).card=wt m := by
  rw [supp,Finset.card_filter,wt]
  apply Finset.sum_congr rfl
  intro i _
  cases H : bit m i <;> simp
abbrev Oct := {m : Msg // wt m=8}
noncomputable def octOrder (m : Oct) : Fin 8 ≃ (supp m.val) :=
  ((supp m.val).orderIsoOfFin ((card_supp _).trans m.property)).toEquiv
def signWt (s : BitVec 8) := ∑ j : Fin 8, (s.getLsbD j.val).toNat
noncomputable def bVec (m : Oct) (s : BitVec 8) (i : Coord) : ℤ :=
  if hi : i ∈ supp m.val then 2*sg (s.getLsbD (((octOrder m).symm ⟨i,hi⟩).val)) else 0

def cVec (m : Msg) (j i : Coord) : ℤ :=
  sg (bit m i) - (if i=j then 4*sg (bit m j) else 0)

theorem c_valid (m : Msg) (j : Coord) : Valid true m (cVec m j) := by
  constructor
  · intro i
    by_cases H : i=j
    · subst i; cases B : bit m j <;> simp [cVec,sg,B]
    · cases B : bit m i <;> simp [cVec,H,sg,B]
  · have S : ∑ i : Coord, sg (bit m i) = 24-2*(wt m:ℤ) := by
      simp_rw [sg_eq]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      simp only [wt,Nat.cast_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      rfl
    simp only [cVec,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,S]
    have div := (weights m).1
    cases B : bit m j <;> simp only [sg,Bool.false_eq_true,if_false,if_true,Bool.toNat_true,Nat.cast_one,mul_one] <;> omega

theorem c_norm (m : Msg) (j : Coord) : normSq (cVec m j)=32 := by
  have E (i : Coord) : cVec m j i^2 = 1+(if i=j then 8 else 0) := by
    by_cases H : i=j
    · subst i; cases B : bit m j <;> simp [cVec,sg,B]
    · simp [cVec,H,sg_square]
  simp only [normSq,E,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  decide

theorem valid_unique {v : ZVec} {p q : Bool} {m n : Msg} (A : Valid p m v) (B : Valid q n v) :
    p=q ∧ m=n := by
  have digits : ∀ p q a b : Bool, (p.toNat:ℤ)+2*(a.toNat:ℤ)=(q.toNat:ℤ)+2*(b.toNat:ℤ) →
      p=q ∧ a=b := by decide +kernel
  have E (i : Coord) := digits p q _ _ ((A.1 i).symm.trans (B.1 i))
  refine ⟨(E 0).1,encode_injective (BitVec.eq_of_getLsbD_eq_iff.mpr ?_)⟩
  intro i hi
  exact (E ⟨i,hi⟩).2

theorem c_inj {m n : Msg} {j k : Coord} (H : cVec m j=cVec n k) : m=n ∧ j=k := by
  have M := (valid_unique (c_valid m j) (H ▸ c_valid n k)).2
  subst n
  refine ⟨rfl,?_⟩
  by_contra ne
  have V := congrFun H j
  cases B : bit m j <;> simp [cVec,sg,B,ne] at V

theorem b_at (m : Oct) (s : BitVec 8) (j : Fin 8) :
    bVec m s ((octOrder m j).val) = 2*sg (s.getLsbD j.val) := by
  simp [bVec,(octOrder m j).property]

theorem b_sum (m : Oct) (s : BitVec 8) (f : ℤ → ℤ) (hf : f 0=0) :
    (∑ i : Coord, f (bVec m s i)) = ∑ j : Fin 8, f (2*sg (s.getLsbD j.val)) := by
  classical
  calc _ = ∑ i ∈ supp m.val, f (bVec m s i) := by
             symm
             apply Finset.sum_subset (Finset.subset_univ _)
             intro i _ h
             simp [bVec,h,hf]
       _ = ∑ i : supp m.val, f (bVec m s i.val) := (Finset.sum_attach ..).symm
       _ = _ := Fintype.sum_equiv (octOrder m).symm _ _ (by intro i; simpa using congrArg f (b_at m s ((octOrder m).symm i)))

theorem b_norm (m : Oct) (s : BitVec 8) : normSq (bVec m s)=32 := by
  rw [normSq,b_sum m s (fun x => x^2) (by norm_num)]
  simp [mul_pow,sg_square]

theorem b_valid (m : Oct) (s : BitVec 8) (even : signWt s%2=0) : Valid false m.val (bVec m s) := by
  constructor
  · intro i
    by_cases H : i∈supp m.val
    · have C := (Finset.mem_filter.mp H).2
      simp only [bVec,dif_pos H,C]
      cases s.getLsbD (((octOrder m).symm ⟨i,H⟩).val) <;> decide
    · have C : bit m.val i=false := by
        cases B : bit m.val i <;> simp_all [supp]
      simp [bVec,H,C]
  · have V := b_sum m s id rfl
    simp only [id_eq] at V
    rw [V,← Finset.mul_sum]
    simp_rw [sg_eq]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    have W : ∑ j : Fin 8, ((s.getLsbD j.val).toNat:ℤ) = (signWt s:ℤ) := by simp only [signWt,Nat.cast_sum]
    rw [W]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Bool.toNat_false,Nat.cast_zero,mul_zero]
    omega

theorem b_inj {m n : Oct} {s t : BitVec 8} (es : signWt s%2=0) (et : signWt t%2=0)
    (H : bVec m s=bVec n t) : m=n ∧ s=t := by
  have M : m=n := Subtype.ext (valid_unique (b_valid m s es) (H ▸ b_valid n t et)).2
  subst n
  refine ⟨rfl,BitVec.eq_of_getLsbD_eq_iff.mpr ?_⟩
  intro i hi
  have V := congrFun H (octOrder m ⟨i,hi⟩).val
  rw [b_at,b_at] at V
  change 2*sg (s.getLsbD i) = 2*sg (t.getLsbD i) at V
  apply sg_inj
  omega

end LeechHemisphere

namespace LeechHemisphere
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem a_checks : ∀ a : AIndex, ai a < aj a →
    Valid false 0 (aVec a) ∧ normSq (aVec a)=32 ∧ decodeA (aVec a)=a.val := by
  unfold Valid normSq
  decide +kernel

theorem a_count : Fintype.card {a : AIndex // aGood a}=1015 := by
  rw [Fintype.card_subtype]
  set_option maxRecDepth 8192 in
  decide +kernel

theorem a_inj {a b : AIndex} (A : aGood a) (B : aGood b) (H : aVec a = aVec b) : a=b :=
  Fin.ext ((a_checks a A.1).2.2.symm.trans ((congrArg decodeA H).trans (a_checks b B.1).2.2))
end LeechHemisphere

namespace LeechHemisphere
def bNumber (a b : Bool) : ℕ := if a && b then 96 else if a || b then 64 else 128
def cNumber (a b : Bool) : ℕ := if a && b then 2 else if a || b then 23 else 22
def part (s : BitVec 8) : Option (Fin 8) → ℤ
  | none => 0
  | some i => 2 * sg (s.getLsbD i.val)
def bFiber (a b : Option (Fin 8)) :=
  (Finset.univ.filter (fun s : BitVec 8 => signWt s%2=0 ∧ 0 ≤ part s a + part s b)).card
def cEntry (a b : Bool) (j : Coord) :=
  sg a - (if (0:Coord)=j then 4*sg a else 0) +
  (sg b - (if (1:Coord)=j then 4*sg b else 0))
def cFiber (a b : Bool) := (Finset.univ.filter (fun j : Coord => 0 ≤ cEntry a b j)).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem b_table : ∀ a b : Option (Fin 8), (a=b → a=none) →
    bFiber a b=bNumber a.isSome b.isSome := by decide +kernel
theorem c_table : ∀ a b : Bool, cFiber a b=cNumber a b := by decide +kernel

noncomputable def pos (m : Oct) (i : Coord) : Option (Fin 8) :=
  if hi : i∈supp m.val then some ((octOrder m).symm ⟨i,hi⟩) else none
theorem b_part (m : Oct) (s : BitVec 8) (i : Coord) :
    bVec m s i=part s (pos m i) := by
  by_cases H : i∈supp m.val <;> simp [bVec,pos,H,part]
theorem pos_some (m : Oct) (i : Coord) : (pos m i).isSome=bit m.val i := by
  cases B : bit m.val i <;> simp [pos,supp,B]
theorem pos_diff (m : Oct) (eq : pos m 0 = pos m 1) : pos m 0=none := by
  by_cases h : (0:Coord)∈supp m.val
  · by_cases k : (1:Coord)∈supp m.val
    · have E := (octOrder m).symm.injective (Option.some.inj (by simpa only [pos,dif_pos h,dif_pos k] using eq))
      have bad : (0:Coord)=1 := congrArg Subtype.val E
      exact False.elim ((by decide : (0:Coord) ≠ 1) bad)
    · simp [pos,h,k] at eq
  · simp [pos,h]

abbrev BSign (m : Oct) := {s : BitVec 8 // signWt s%2=0 ∧ hemi (bVec m s)}
abbrev CPos (m : Msg) := {j : Coord // hemi (cVec m j)}
theorem card_bsign (m : Oct) : Fintype.card (BSign m)=bNumber (bit m.val 0) (bit m.val 1) := by
  classical
  calc Fintype.card (BSign m) = bFiber (pos m 0) (pos m 1) := by
         rw [Fintype.card_subtype]
         unfold bFiber
         congr 1
         ext s
         simp only [Finset.mem_filter,Finset.mem_univ,true_and,hemi,b_part]
       _ = _ := by rw [b_table _ _ (pos_diff m),pos_some,pos_some]

theorem card_cpos (m : Msg) : Fintype.card (CPos m)=cNumber (bit m 0) (bit m 1) := by
  classical
  calc Fintype.card (CPos m) = cFiber (bit m 0) (bit m 1) := by
         rw [Fintype.card_subtype]
         unfold cFiber
         congr 1
       _ = _ := c_table ..
end LeechHemisphere

namespace LeechHemisphere
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem b_computation :
    ((List.range 4096).map (fun n =>
      let m := BitVec.ofNat 12 n
      if pop (encode m)=8 then bNumber (bit m 0) (bit m 1) else 0)).sum=72160 := by decide +kernel

set_option maxRecDepth 8192 in
theorem c_computation :
    ((List.range 4096).map (fun n =>
      let m := BitVec.ofNat 12 n
      cNumber (bit m 0) (bit m 1))).sum=71680 := by decide +kernel

end LeechHemisphere

namespace LeechHemisphere
abbrev APart := {q : AIndex // aGood q}
abbrev BPart := (m : Oct) × BSign m
abbrev CPart := (m : Msg) × CPos m
abbrev Pick := APart ⊕ BPart ⊕ CPart

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem bitSum (k : ℕ) (f : BitVec k → ℕ) : ∑ m, f m =
    ((List.range (2^k)).map (fun n => f (BitVec.ofNat k n))).sum := by
  let e : BitVec k ≃ Fin (2^k) := BitVec.equivFin.toEquiv
  have inv (m : BitVec k) : BitVec.ofNat k (e m).val = m := by
    apply BitVec.eq_of_toNat_eq
    exact Nat.mod_eq_of_lt m.isLt
  calc _ = ∑ t : Fin (2^k), f (BitVec.ofNat k t.val) :=
          Fintype.sum_equiv e f (fun t => f (BitVec.ofNat k t.val)) (fun m => congrArg f (inv m).symm)
       _ = ∑ t ∈ Finset.range (2^k), f (BitVec.ofNat k t) := Fin.sum_univ_eq_sum_range (fun n : ℕ => f (BitVec.ofNat k n)) (2^k)
       _ = _ := by rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem b_count : Fintype.card BPart=72160 := by
  classical
  rw [Fintype.card_sigma]
  simp_rw [card_bsign]
  let f (m : Msg) := bNumber (bit m 0) (bit m 1)
  calc (∑ m : Oct, f m.val) = ∑ m ∈ Finset.univ.filter (fun m => wt m=8), f m :=
         (Finset.sum_subtype _ (by simp) _).symm
       _ = _ := by
         rw [Finset.sum_filter,bitSum]
         simp only [wt_eq]
         exact b_computation

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem c_count : Fintype.card CPart=71680 := by
  rw [Fintype.card_sigma]
  simp_rw [card_cpos]
  rw [bitSum]
  exact c_computation

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick_count : Fintype.card Pick=144855 := by
  rw [Fintype.card_sum,Fintype.card_sum,a_count,b_count,c_count]

end LeechHemisphere

namespace LeechHemisphere
open OMA.S_oeis_a127081
noncomputable def point : Pick → ZVec
  | .inl a => aVec a.val
  | .inr (.inl b) => bVec b.1 b.2.val
  | .inr (.inr c) => cVec c.1 c.2.val

theorem point_spec (p : Pick) : hemi (point p) ∧ normSq (point p)=32 ∧ InL (point p) := by
  rcases p with a|b|c
  · have H := a_checks a.val a.property.1
    exact ⟨a.property.2,H.2.1,_,_,H.1⟩
  · exact ⟨b.2.property.2,b_norm ..,_,_,b_valid _ _ b.2.property.1⟩
  · exact ⟨c.2.property,c_norm ..,_,_,c_valid ..⟩

private theorem ab_ne (a : APart) (b : BPart) : aVec a.val ≠ bVec b.1 b.2.val := by
  intro eq
  have H := (valid_unique (a_checks a.val a.property.1).1 (eq ▸ b_valid b.1 b.2.val b.2.property.1)).2
  have oct := b.1.property
  rw [← H] at oct
  have zero : wt 0=0 := by rw [wt_eq,encode_zero]; decide +kernel
  omega

private theorem ac_ne (a : APart) (c : CPart) : aVec a.val ≠ cVec c.1 c.2.val := by
  intro eq
  exact Bool.noConfusion (valid_unique (a_checks a.val a.property.1).1 (eq ▸ c_valid c.1 c.2.val)).1
private theorem bc_ne (b : BPart) (c : CPart) : bVec b.1 b.2.val ≠ cVec c.1 c.2.val := by
  intro eq
  exact Bool.noConfusion (valid_unique (b_valid b.1 b.2.val b.2.property.1) (eq ▸ c_valid c.1 c.2.val)).1

theorem point_inj : Function.Injective point := by
  rintro (a|b|c) (d|e|f) H
  · exact congrArg Sum.inl (Subtype.ext (a_inj a.property d.property H))
  · exact False.elim (ab_ne a e H)
  · exact False.elim (ac_ne a f H)
  · exact False.elim (ab_ne d b H.symm)
  · obtain ⟨m,s⟩ := b
    obtain ⟨n,t⟩ := e
    obtain ⟨M,S⟩ := b_inj s.property.1 t.property.1 H
    change m=n at M
    subst n
    have eq : s=t := Subtype.ext S
    subst t
    rfl
  · exact False.elim (bc_ne b f H)
  · exact False.elim (ac_ne d c H.symm)
  · exact False.elim (bc_ne e c H.symm)
  · obtain ⟨m,j⟩ := c
    obtain ⟨n,k⟩ := f
    obtain ⟨M,J⟩ := c_inj H
    change m=n at M
    subst n
    have eq : j=k := Subtype.ext J
    subst k
    rfl

theorem integer_witness : ∃ x : Fin 144855 → Fin 24 → ℤ,
    (∀ i, 0 ≤ x i 0 + x i 1 ∧ ∑ j, x i j^2 = 32) ∧
    ∀ i j, i ≠ j → 32 ≤ ∑ l, (x i l - x j l)^2 := by
  let e := (Fintype.equivFinOfCardEq pick_count).symm
  refine ⟨fun i => point (e i),?_,?_⟩
  · intro i
    exact ⟨(point_spec _).1,(point_spec _).2.1⟩
  · intro i j ij
    have N : point (e i) - point (e j) ≠ 0 :=
      sub_ne_zero.mpr (fun H => ij (e.injective (point_inj H)))
    exact minimum (sub_valid (point_spec _).2.2 (point_spec _).2.2) N

end LeechHemisphere

theorem OMA.solution : OMA.R_oeis_a127081_R1_H2_R1.H1 := LeechHemisphere.integer_witness
