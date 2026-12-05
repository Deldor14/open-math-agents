import OMAReductions.R_oeis_a223732_R1_H2_R3
import Mathlib

/-!
# Primitive representations by two squares

A square root of -1 modulo n determines a lattice of index n. Pigeonholing a
square grid gives a short vector. Its norm and common divisor show that this
vector is primitive and has norm exactly n. In the positive quadrant both
the vector and its modular slope are unique. The Chinese remainder theorem
then counts the possible slopes on every representable circle.

The classical count is given in S. Cooper and M. D. Hirschhorn, On the number
of primitive representations of integers as sums of squares, Theorem 1.
-/
namespace PrimitiveTwoSquares
open Finset
private def Root (n : ℕ) := {x : ZMod n // x^2 = -1}

private def crt {a b : ℕ} (h : a.Coprime b) : Root (a*b) ≃ Root a × Root b where
  toFun x := by
    let y := ZMod.chineseRemainder h x.val
    have e : y^2=-1 := by simpa [y,← map_pow] using congrArg (ZMod.chineseRemainder h) x.property
    exact (⟨y.1, congrArg Prod.fst e⟩,⟨y.2, congrArg Prod.snd e⟩)
  invFun v := by
    refine ⟨(ZMod.chineseRemainder h).symm (v.1.val,v.2.val),?_⟩
    rw [← map_pow]
    have eq : ((v.1.val,v.2.val) : ZMod a × ZMod b)^2 = -1 := Prod.ext v.1.property v.2.property
    simp [eq]
  left_inv x := by apply Subtype.ext; exact (ZMod.chineseRemainder h).symm_apply_apply _
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst ((ZMod.chineseRemainder h).apply_symm_apply _)
    · exact congrArg Prod.snd ((ZMod.chineseRemainder h).apply_symm_apply _)

private theorem local_count {p k : ℕ} (hp : p.Prime) (odd : p≠2) (hk : 0<k)
    (v : Root (p^k)) : Nat.card (Root (p^k))=2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let F : ZMod (p^k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') _
  have unit_of {z : ZMod (p^k)} (nz : F z ≠ 0) : IsUnit z := by
    rw [←ZMod.natCast_zmod_val z]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr
    intro h
    apply nz
    conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h
  have two : (2 : ZMod p)≠0 := by
    intro h
    have hd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have nonzero : F v.val ≠ 0 := by
    intro h
    have c := congrArg F v.property
    simp [map_pow,h] at c
  have twice : F v.val+F v.val≠0 := by rw [←two_mul]; exact mul_ne_zero two nonzero
  have distinct : v.val ≠ -v.val := by
    intro eq
    apply twice
    have e := congrArg F eq
    rw [map_neg] at e
    linear_combination e
  have choices (w : Root (p^k)) : w.val=v.val ∨ w.val= -v.val := by
    have zero : (w.val-v.val)*(w.val+v.val)=0 := by linear_combination w.property - v.property
    by_cases h : F (w.val-v.val)=0
    · have eq : F w.val=F v.val := sub_eq_zero.mp (by simpa using h)
      have good : F (w.val+v.val)≠0 := by simpa [eq] using twice
      left
      exact sub_eq_zero.mp ((unit_of good).mul_left_eq_zero.mp zero)
    · right
      exact eq_neg_of_add_eq_zero_left ((unit_of h).mul_right_eq_zero.mp zero)
  let f : Bool → Root (p^k) := fun b => if b then v else ⟨-v.val,by simpa using v.property⟩
  have inj : Function.Injective f := by
    intro a b eq
    have e := congrArg Subtype.val eq
    cases a <;> cases b
    · rfl
    · exact False.elim (distinct e.symm)
    · exact False.elim (distinct e)
    · rfl
  have sur : Function.Surjective f := by
    intro w
    rcases choices w with pos | neg
    · exact ⟨true,Subtype.ext (by simpa [f] using pos.symm)⟩
    · exact ⟨false,Subtype.ext (by simpa [f] using neg.symm)⟩
  have count := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  simpa using count.symm

/-- At odd moduli and moduli twice an odd number, each odd prime-power
component gives two choices as soon as one square root of -1 exists. -/
private theorem count_of_witness (n : ℕ) : ¬4∣n → Root n → Nat.card (Root n)=2^(n.primeFactors.erase 2).card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro h r
    rw [Nat.primeFactors_prime_pow hk.ne' hp]
    by_cases two : p=2
    · subst p
      have ke : k=1 := by
        by_contra! h'
        apply h
        exact pow_dvd_pow 2 (show 2≤k by omega)
      subst k
      simp only [pow_one] at r ⊢
      have sz : Nat.card (Root 2)=1 := by unfold Root; rw [Nat.card_eq_fintype_card]; decide +kernel
      simp [sz]
    · simpa [two,Ne.symm two] using local_count hp two hk r
  | zero => simp
  | one =>
    intro h r
    have : Nat.card (Root 1)=1 := by unfold Root; rw [Nat.card_eq_fintype_card]; decide +kernel
    simp [this]
  | coprime a b ha hb cop ia ib =>
    intro h r
    have ea := crt cop r
    have ca := ia (fun d => h (dvd_mul_of_dvd_left d _)) ea.1
    have cb := ib (fun d => h (dvd_mul_of_dvd_right d _)) ea.2
    have union : (a.primeFactors∪b.primeFactors).erase 2 = a.primeFactors.erase 2 ∪ b.primeFactors.erase 2 := by
      ext t; simp; tauto
    have dis := cop.disjoint_primeFactors.mono (Finset.erase_subset 2 _) (Finset.erase_subset 2 _)
    rw [Nat.card_congr (crt cop), Nat.card_prod,ca,cb,←pow_add,Nat.primeFactors_mul (by omega) (by omega),
      union,Finset.card_union_of_disjoint dis]

/-- On the lattice b = r a (mod n), the norm is divisible by n times any
common divisor of a and b. This controls primitivity at the same time as size. -/
private theorem norm_divisibility {N g r a b : ℤ} (root : N ∣ r^2+1)
    (line : N ∣ b-r*a) (x : g ∣ a) (y : g ∣ b) : N*g ∣ a^2+b^2 := by
  rw [show a^2+b^2 = (r^2+1)*(a*a)+(b-r*a)*(b+r*a) by ring]
  exact dvd_add (mul_dvd_mul root (dvd_mul_of_dvd_left x a))
    (mul_dvd_mul line (dvd_add y (dvd_mul_of_dvd_right x r)))

private theorem small_vector {n : ℕ} (hn : 0<n) (r : ZMod n) :
    ∃ a b : ℤ, (a≠0 ∨ b≠0) ∧ a.natAbs≤n.sqrt ∧ b.natAbs≤n.sqrt ∧
      (b : ZMod n)=r*a := by
  letI : NeZero n := ⟨hn.ne'⟩
  let F : Fin (n.sqrt+1) × Fin (n.sqrt+1) → ZMod n := fun t => (t.2.val : ZMod n)-r*t.1.val
  have large : Fintype.card (ZMod n) <
      Fintype.card (Fin (n.sqrt+1) × Fin (n.sqrt+1)) := by
    simpa [pow_two] using Nat.lt_succ_sqrt' n
  obtain ⟨⟨a,b⟩,⟨c,d⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F large
  let x : ℤ := (a.val:ℤ)-c.val
  let y : ℤ := (b.val:ℤ)-d.val
  refine ⟨x,y,?_,?_,?_,?_⟩
  · by_contra! h
    apply ne
    obtain ⟨hx,hy⟩ := h
    dsimp [x,y] at hx hy
    have ac : a.val = c.val := by omega
    have bd : b.val = d.val := by omega
    exact Prod.ext (Fin.ext ac) (Fin.ext bd)
  · have ha := a.isLt
    have hc := c.isLt
    have bound : |x|≤(n.sqrt:ℤ) := abs_le.mpr (by dsimp [x]; constructor <;> omega)
    exact_mod_cast (show (x.natAbs:ℤ)≤(n.sqrt:ℤ) by simpa only [Int.natCast_natAbs] using bound)
  · have hb := b.isLt
    have hd := d.isLt
    have bound : |y|≤(n.sqrt:ℤ) := abs_le.mpr (by dsimp [y]; constructor <;> omega)
    exact_mod_cast (show (y.natAbs:ℤ)≤(n.sqrt:ℤ) by simpa only [Int.natCast_natAbs] using bound)
  · dsimp [x,y]
    push_cast
    change (b.val:ZMod n)-r*a.val=(d.val:ZMod n)-r*c.val at eq
    linear_combination eq

private theorem abs_dvd {g : ℕ} {a : ℤ} (h : g∣a.natAbs) : (g:ℤ)∣a := by
  cases a with
  | ofNat a =>
    change g ∣ a at h
    change (g:ℤ) ∣ (a:ℤ)
    exact_mod_cast h
  | negSucc a =>
    have H : (g:ℤ) ∣ (a:ℤ)+1 := by exact_mod_cast h
    exact (show (g:ℤ) ∣ -((a:ℤ)+1) from dvd_neg.mpr H)

private theorem represents_root {n : ℕ} (hn : 4<n) (r : ZMod n) (hr : r^2= -1) :
    ∃ a b : ℤ, a.natAbs.gcd b.natAbs=1 ∧ a^2+b^2=(n:ℤ) ∧ (b:ZMod n)=r*a := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨a,b,nonzero,ha,hb,line⟩ := small_vector (by omega : 0<n) r
  let g := a.natAbs.gcd b.natAbs
  have gx : g∣a.natAbs := Nat.gcd_dvd_left _ _
  have gy : g∣b.natAbs := Nat.gcd_dvd_right _ _
  have nz : 0<g := by
    dsimp [g]; apply Nat.pos_of_ne_zero
    intro h
    have := Nat.gcd_eq_zero_iff.mp h
    simp_all
  let k := (r.val : ℤ)
  have rt : (n:ℤ)∣k^2+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [k]; push_cast; simp [hr]
  have ln : (n:ℤ)∣b-k*a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [k]; push_cast; simp [line]
  have dv := norm_divisibility rt ln (abs_dvd gx) (abs_dvd gy)
  let A := a.natAbs
  let B := b.natAbs
  have norm : (n*g)∣(A^2+B^2) := by
    exact_mod_cast (show ((n:ℤ)*(g:ℤ))∣((A:ℤ)^2+(B:ℤ)^2) by
      simpa only [A,B,Int.natCast_natAbs,sq_abs] using dv)
  have ordinary : n∣(A^2+B^2) := (dvd_mul_right n g).trans norm
  have a2 : A^2≤n := (Nat.pow_le_pow_left ha 2).trans (Nat.sqrt_le' _)
  have b2 : B^2≤n := (Nat.pow_le_pow_left hb 2).trans (Nat.sqrt_le' _)
  have pos : 0<A^2+B^2 := by
    rcases nonzero with l|l
    · have h : 0<A := Int.natAbs_pos.mpr l
      positivity
    · have h : 0<B := Int.natAbs_pos.mpr l
      positivity
  obtain ⟨t,wt⟩ := ordinary
  have atmost : t≤2 := by
    apply Nat.le_of_mul_le_mul_left (c:=n) _ (by omega)
    omega
  have choose : t=1 ∨ t=2 := by
    have : t≠0 := by rintro rfl; simp_all
    omega
  have divisor : g∣t := by
    rw [wt] at norm
    exact (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<n) norm)
  rcases choose with eq|eq
  · subst t
    have gg := Nat.dvd_one.mp divisor
    refine ⟨a,b,gg,?_,line⟩
    rw [Nat.mul_one] at wt
    have h : (A:ℤ)^2+(B:ℤ)^2=(n:ℤ) := by exact_mod_cast wt
    simpa only [A,B,Int.natCast_natAbs,sq_abs] using h
  · subst t
    have ea : A^2=n := by omega
    have eb : B^2=n := by omega
    have e : A=B := (sq_eq_sq₀ (Nat.zero_le A) (Nat.zero_le B)).mp (ea.trans eb.symm)
    have gg : g=A := by change A.gcd B=A; rw [←e,Nat.gcd_self]
    have le := Nat.le_of_dvd (by decide : 0<2) divisor
    have lo : A^2≤2^2 := Nat.pow_le_pow_left (by omega) _
    omega

private def Good (n x y : ℕ) := 0<x ∧ 0<y ∧ x^2+y^2=n ∧ x.Coprime y
private structure Pair (n : ℕ) where
  x : ℕ
  y : ℕ
  good : Good n x y

private theorem abs_cast {n : ℕ} (a : ℤ) (h : 0≤a) : (a.natAbs : ZMod n)=(a:ZMod n) := by
  have E : (a.natAbs:ℤ)=a := by rw [Int.natCast_natAbs,abs_of_nonneg h]
  simpa using congrArg (fun z : ℤ => (z:ZMod n)) E
private theorem abs_cast_neg {n : ℕ} (a : ℤ) (h : a<0) : (a.natAbs : ZMod n)= -(a:ZMod n) := by
  have E : (a.natAbs:ℤ)= -a := by rw [Int.natCast_natAbs,abs_of_neg h]
  simpa using congrArg (fun z : ℤ => (z:ZMod n)) E

private theorem orient {n : ℕ} (hn : 3<n) (r : ZMod n) (hr : r^2= -1) (a b : ℤ)
    (cop : a.natAbs.gcd b.natAbs=1) (norm : a^2+b^2=(n:ℤ)) (line : (b:ZMod n)=r*a) :
    ∃ v : Pair n, (v.y:ZMod n)=r*v.x := by
  have total : a.natAbs^2+b.natAbs^2=n := by
    exact_mod_cast (show (a.natAbs:ℤ)^2+(b.natAbs:ℤ)^2=(n:ℤ) by simpa [Int.natCast_natAbs,sq_abs] using norm)
  have nx : a≠0 := by
    rintro rfl; simp at cop total; simp [cop] at total; omega
  have ny : b≠0 := by
    rintro rfl; simp at cop total; simp [cop] at total; omega
  have good : Good n a.natAbs b.natAbs := ⟨Int.natAbs_pos.mpr nx,Int.natAbs_pos.mpr ny,total,cop⟩
  have other : Good n b.natAbs a.natAbs := ⟨good.2.1,good.1,by simpa [add_comm] using total,good.2.2.2.symm⟩
  have rotate : -(a:ZMod n)=r*(b:ZMod n) := by rw [line,←mul_assoc,←sq,hr]; ring
  by_cases ha : 0≤a <;> by_cases hb : 0≤b
  · exact ⟨⟨_,_,good⟩,by simpa only [abs_cast _ ha,abs_cast _ hb] using line⟩
  · refine ⟨⟨_,_,other⟩,?_⟩
    change (a.natAbs:ZMod n)=r*b.natAbs
    rw [abs_cast _ ha,abs_cast_neg _ (lt_of_not_ge hb),mul_neg,←rotate,neg_neg]
  · refine ⟨⟨_,_,other⟩,?_⟩
    change (a.natAbs:ZMod n)=r*b.natAbs
    rw [abs_cast_neg _ (lt_of_not_ge ha),abs_cast _ hb,rotate]
  · refine ⟨⟨_,_,good⟩,?_⟩
    change (b.natAbs:ZMod n)=r*a.natAbs
    rw [abs_cast_neg _ (lt_of_not_ge ha),abs_cast_neg _ (lt_of_not_ge hb),mul_neg,line]

/-- At fixed norm, two strictly positive vectors on the same modular line coincide. -/
private theorem one_in_quadrant {n : ℕ} (r : ZMod n) (v w : Pair n)
    (hv : (v.y:ZMod n)=r*v.x) (hw : (w.y:ZMod n)=r*w.x) : v=w := by
  obtain ⟨a,b,ha,hb,ab,co⟩ := v
  obtain ⟨c,d,hc,hd,cd,co'⟩ := w
  change (b:ZMod n)=r*a at hv
  change (d:ZMod n)=r*c at hw
  have det : (n:ℤ) ∣ (a:ℤ)*d-b*c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [hv,hw]; ring
  have ab' : (a:ℤ)^2+(b:ℤ)^2=n := by exact_mod_cast ab
  have cd' : (c:ℤ)^2+(d:ℤ)^2=n := by exact_mod_cast cd
  have a0 : (0:ℤ)<a := by exact_mod_cast ha
  have b0 : (0:ℤ)<b := by exact_mod_cast hb
  have c0 : (0:ℤ)<c := by exact_mod_cast hc
  have d0 : (0:ℤ)<d := by exact_mod_cast hd
  have ad : (a:ℤ)*d<n := by nlinarith only [ab',cd',sq_pos_of_pos b0,sq_pos_of_pos c0,sq_nonneg ((a:ℤ)-d)]
  have bc : (b:ℤ)*c<n := by nlinarith only [ab',cd',sq_pos_of_pos a0,sq_pos_of_pos d0,sq_nonneg ((b:ℤ)-c)]
  have absbound : |(a:ℤ)*d-b*c|<(n:ℤ) := abs_lt.mpr ⟨by nlinarith [mul_pos a0 d0],by nlinarith [mul_pos b0 c0]⟩
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs det (by
    simp only [Int.natAbs_natCast]
    exact_mod_cast (show (((a:ℤ)*d-b*c).natAbs:ℤ)<n by simpa only [Int.natCast_natAbs] using absbound))
  have pyth : ((a:ℤ)*c+b*d)^2 = (n:ℤ)^2 := by
    calc _ = ((a:ℤ)^2+b^2)*(c^2+d^2)-((a:ℤ)*d-b*c)^2 := by ring
         _ = _ := by rw [ab',cd',zero]; ring
  have dot : (a:ℤ)*c+b*d=n := (sq_eq_sq₀ (by positivity) (by positivity)).mp pyth
  have z : ((a:ℤ)-c)^2+((b:ℤ)-d)^2=0 := by nlinarith only [dot,ab',cd']
  have ds : ((a:ℤ)-c)^2=0 := by linarith only [z,sq_nonneg ((b:ℤ)-d),sq_nonneg ((a:ℤ)-c)]
  have acZ : (a:ℤ)=c := sub_eq_zero.mp (sq_eq_zero_iff.mp ds)
  have ac : a=c := by exact_mod_cast acZ
  have bd : b=d := by
    subst c
    exact (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by omega)
  subst c d
  rfl

/-- Each primitive positive pair has exactly one associated slope modulo n. -/
private theorem unique_slope {n : ℕ} (v : Pair n) :
    ∃! r : ZMod n, r^2= -1 ∧ (v.y:ZMod n)=r*v.x := by
  obtain ⟨a,b,ha,hb,ab,co⟩ := v
  have cop : a.Coprime n := by
    rw [←ab,Nat.coprime_add_iff_right (dvd_pow_self a (by decide : (2:ℕ)≠0))]
    exact co.pow_right 2
  let u := ZMod.unitOfCoprime a cop
  have au : (u:ZMod n)=a := rfl
  let r : ZMod n := b*↑u⁻¹
  have line : (b:ZMod n)=r*a := by simp [r,←au,mul_assoc]
  have eq : (a:ZMod n)^2+(b:ZMod n)^2=0 := by
    have e := congrArg (fun j : ℕ => (j:ZMod n)) ab
    simpa using e
  have square : r^2= -1 := by
    have z : (a:ZMod n)^2*(r^2+1)=0 := by rw [line] at eq; linear_combination eq
    have z' := ((ZMod.isUnit_iff_coprime _ _).mpr cop).pow 2
    exact eq_neg_of_add_eq_zero_left (z'.mul_right_eq_zero.mp z)
  refine ⟨r,⟨square,line⟩,?_⟩
  rintro s ⟨_,hs⟩
  change (b:ZMod n)=s*a at hs
  have eq : (s-r)*(a:ZMod n)=0 := by rw [sub_mul,←hs,←line,sub_self]
  exact sub_eq_zero.mp (((ZMod.isUnit_iff_coprime _ _).mpr cop).mul_left_eq_zero.mp eq)

private def scan (n : ℕ) := (Finset.range (n.sqrt+1)).filter fun x =>
  let y := (n-x^2).sqrt
  0<x ∧ 0<y ∧ x^2+y^2=n ∧ x.gcd y=1

private theorem pair_equal {n : ℕ} {v w : Pair n} (hx : v.x=w.x) (hy : v.y=w.y) : v=w := by
  obtain ⟨a,b,h⟩ := v
  obtain ⟨c,d,k⟩ := w
  change a=c at hx
  change b=d at hy
  subst c d
  rfl

private def scanEquiv (n : ℕ) : Pair n ≃ ↥(scan n) where
  toFun v := ⟨v.x,by
    obtain ⟨hx,hy,s,cop⟩ := v.good
    have ry : (n-v.x^2).sqrt=v.y := by rw [show n-v.x^2=v.y^2 by omega,Nat.sqrt_eq']
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega))),?_⟩
    change 0<v.x ∧ 0<(n-v.x^2).sqrt ∧ _
    rw [ry]; exact ⟨hx,hy,s,cop⟩⟩
  invFun v := ⟨v.val,(n-v.val^2).sqrt,(Finset.mem_filter.mp v.property).2⟩
  left_inv v := by
    apply pair_equal
    · rfl
    · have total := v.good.2.2.1
      change (n-v.x^2).sqrt=v.y
      rw [show n-v.x^2=v.y^2 by omega,Nat.sqrt_eq']
  right_inv v := Subtype.ext rfl

private noncomputable def slope {n : ℕ} (v : Pair n) : Root n :=
  ⟨Classical.choose (unique_slope v).exists,(Classical.choose_spec (unique_slope v).exists).1⟩

private theorem matched {n : ℕ} (v : Pair n) : (v.y:ZMod n)=(slope v).val*v.x :=
  (Classical.choose_spec (unique_slope v).exists).2

private theorem slope_bijective (n : ℕ) (hn : 4<n) : Function.Bijective (fun v : Pair n => slope v) := by
  constructor
  · intro v w eq
    have same : (slope v).val=(slope w).val := congrArg (fun r : Root n => r.val) eq
    exact one_in_quadrant (slope v).val v w (matched v) ((matched w).trans (congrArg (fun r : ZMod n => r*(w.x:ZMod n)) same.symm))
  · intro r
    obtain ⟨a,b,cop,norm,line⟩ := represents_root hn r.val r.property
    obtain ⟨v,good⟩ := orient (by omega) r.val r.property a b cop norm line
    refine ⟨v,Subtype.ext ?_⟩
    exact (unique_slope v).unique ⟨(slope v).property,matched v⟩ ⟨r.property,good⟩

private theorem plane_formula (n : ℕ) (hn : 3<n) (hm : n%4=1 ∨ n%4=2) :
    4*(scan n).card=0 ∨ 4*(scan n).card=4*2^(n.primeFactors.erase 2).card := by
  have large : 4<n := by omega
  have eq : (scan n).card=Nat.card (Root n) := by
    calc (scan n).card = Nat.card ↥(scan n) := by simp
         _ = Nat.card (Pair n) := Nat.card_congr (scanEquiv n).symm
         _ = Nat.card (Root n) := Nat.card_congr (Equiv.ofBijective _ (slope_bijective n large))
  rw [eq]
  by_cases e : Nonempty (Root n)
  · right
    obtain ⟨r⟩ := e
    rw [count_of_witness n (by omega) r]
  · left
    letI : IsEmpty (Root n) := not_nonempty_iff.mp e
    simp

end PrimitiveTwoSquares

theorem OMA.solution : OMA.R_oeis_a223732_R1_H2_R3.H2 :=
  PrimitiveTwoSquares.plane_formula
