import OMAReductions.R_oeis_a069137_R1_H2_R1
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ComputeDegree
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Zify
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Construct a sieved bounded residual in the six-cubes descent

Complete proof of the local seed hypothesis oeis-a069137.R1.H2.R1.H1
by @Deldor14 (Codex). This proof supplies the first hypothesis of the
obstruction-rank reduction. The rank-limited exchange is a separate step.

For each eligible T we construct a seed whose residual is coprime to every
prime in T. A scaled Stepanov estimate and a second moment on arbitrary
affine progressions put a quartic square in the required CRT class. Chebyshev
bounds supply four primes between 2x and 5x, one of which does not divide n.

Proof of the sieved seed hypothesis by @Deldor14. The simple-root auxiliary polynomial and second moment
adapt our proof of the sibling quartic step (PR 272659), using Stepanov's
method as presented in S. Kopparty, The Weil bounds, section 2 (2013).
https://sites.math.rutgers.edu/~sk1233/courses/finitefields-F13/weil.pdf
The two-cube parity lift and interval construction adapt @pankovpv's reduction.
Source: https://github.com/lefttosolve2/open-math-agents/blob/0b2c94433ee22a5e4bc8c0b4dacca1d0ff0c03de/reductions/oeis-a069137.R1.H1.R1.lean
-/

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial

variable {F : Type*} [Field F] {A B p : ℕ}

/-- Exponents occupy the first A residue classes in each block of length p. -/
noncomputable def pack (p : ℕ) (u : Fin A → Fin B → F) : F[X] :=
  ∑ i, ∑ j, monomial (i.val+p*j.val) (u i j)

private theorem eq_digits {a b i j : ℕ} (ha : a<p) (hb : b<p) (h : a+p*i=b+p*j) :
    a=b ∧ i=j := by
  have ab := congrArg (·%p) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at ab
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel h)⟩

theorem pack_coeff (hp : A ≤ p) (u : Fin A → Fin B → F) (a : Fin A) (b : Fin B) :
    (pack p u).coeff (a.val+p*b.val) = u a b := by
  classical
  simp only [pack,finsetSum_coeff,coeff_monomial]
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp
    · intro j _ hj
      exact if_neg (fun e => hj (Fin.ext (eq_digits (a.isLt.trans_le hp) (a.isLt.trans_le hp) e).2))
    · simp
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    exact if_neg (fun e => hi (Fin.ext (eq_digits (i.isLt.trans_le hp) (a.isLt.trans_le hp) e).1))
  · simp

theorem pack_inj (hp : A ≤ p) : Function.Injective (pack (F:=F) (A:=A) (B:=B) p) := by
  intro u v eq
  funext i j
  simpa only [pack_coeff hp] using congrArg (fun h : F[X] => h.coeff (i.val+p*j.val)) eq

theorem pack_remainder {u : Fin A → Fin B → F} (hp : A ≤ p) (hu : pack p u ≠ 0) :
    (pack p u).natTrailingDegree % p < A := by
  classical
  let n := (pack p u).natTrailingDegree
  have non : (pack p u).coeff n ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hu
  by_contra! h
  apply non
  simp only [pack,finsetSum_coeff,coeff_monomial]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  apply if_neg
  intro e
  have hn := congrArg (·%p) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (i.isLt.trans_le hp)] at hn
  change A ≤ n%p at h
  omega

theorem pack_sub (u v : Fin A → Fin B → F) :
    pack p (u-v) = pack p u-pack p v := by
  classical
  simp only [pack,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]

noncomputable def aux (p e : ℕ) (g : F[X])
    (u : (Fin A → Fin B → F) × (Fin A → Fin B → F)) : F[X] :=
  pack p u.1 + g^e * pack p u.2

private theorem trailing_pow (g : F[X]) (ng : g≠0) (e : ℕ) :
    (g^e).natTrailingDegree=e*g.natTrailingDegree := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ,natTrailingDegree_mul (pow_ne_zero _ ng) ng,ih,Nat.succ_mul]

theorem aux_inj (hp : A ≤ p) {e : ℕ} (ae : A ≤ e) (ep : e+A ≤ p)
    {g : F[X]} (ng : g≠0) (ord : g.natTrailingDegree=1) :
    Function.Injective (aux (F:=F) (A:=A) (B:=B) p e g) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ eq
  change pack p u+g^e*pack p v=pack p u'+g^e*pack p v' at eq
  have bal : pack p (u-u') = g^e * pack p (v'-v) := by
    rw [pack_sub,pack_sub,mul_sub]; linear_combination eq
  have zero : pack p (v'-v) = 0 := by
    by_contra hn
    have right := mul_ne_zero (pow_ne_zero e ng) hn
    have left := bal.symm ▸ right
    have r := pack_remainder hp hn
    have l := pack_remainder hp left
    rw [bal,natTrailingDegree_mul (pow_ne_zero e ng) hn,trailing_pow g ng e,ord,mul_one] at l
    have ep' : e < p := by omega
    rw [Nat.add_mod,Nat.mod_eq_of_lt ep',Nat.mod_eq_of_lt (by omega : e+(pack p (v'-v)).natTrailingDegree%p < p)] at l
    omega
  rw [zero,mul_zero,pack_sub,sub_eq_zero] at bal
  rw [pack_sub,sub_eq_zero] at zero
  exact Prod.ext (pack_inj hp bal) (pack_inj hp zero).symm

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial

variable {F : Type*} [Field F]

noncomputable def lower (g : F[X]) (e : ℕ) (u : F[X]) : ℕ → F[X]
  | 0 => u
  | r+1 => g * (lower g e u r).derivative +
      (C (e:F)-C (r:F)) * g.derivative * lower g e u r

private theorem product_rule (g v : F[X]) (r : ℕ) :
    g*(g^r*v).derivative = C (r:F)*g.derivative*(g^r*v) + g^(r+1)*v.derivative := by
  cases r with
  | zero => simp
  | succ r =>
    rw [derivative_mul,derivative_pow]
    simp only [Nat.succ_sub_one,Nat.cast_succ,map_add,map_one]
    rw [pow_succ g (r+1),pow_succ g r]
    push_cast
    ring

theorem lower_identity (g u : F[X]) (e r : ℕ) :
    g^r * (derivative^[r] (g^e*u)) = g^e * lower g e u r := by
  induction r with
  | zero => simp [lower]
  | succ r ih =>
    have h := congrArg (fun z : F[X] => g*z.derivative) ih
    change g*(g^r*derivative^[r] (g^e*u)).derivative =
      g*(g^e*lower g e u r).derivative at h
    rw [product_rule,product_rule] at h
    rw [Function.iterate_succ_apply',lower]
    linear_combination h - (C (r:F)*g.derivative)*ih

theorem lower_degree {g u : F[X]} (D A e r : ℕ) (hg : g.natDegree ≤ D) (hu : u.natDegree ≤ A) :
    (lower g e u r).natDegree ≤ A+D*r := by
  induction r with
  | zero => simpa [lower] using hu
  | succ r ih =>
    rw [lower,Nat.mul_succ]
    apply natDegree_add_le_of_degree_le
    · have h := natDegree_mul_le (p:=g) (q:=(lower g e u r).derivative)
      have hd := natDegree_derivative_le (lower g e u r)
      omega
    · have h1 := natDegree_mul_le (p:=(C (e:F)-C (r:F))*g.derivative) (q:=lower g e u r)
      have h2 := natDegree_mul_le (p:=C (e:F)-C (r:F)) (q:=g.derivative)
      have h3 := natDegree_derivative_le g
      have h0 := natDegree_sub_le (C (e:F)) (C (r:F))
      simp only [natDegree_C,max_self] at h0
      omega

section Prime
variable {p : ℕ} [hp : Fact p.Prime]

theorem frobenius_mul (j r : ℕ) (v : (ZMod p)[X]) :
    derivative^[r] ((X:(ZMod p)[X])^(p*j)*v) =
      X^(p*j)*derivative^[r] v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih,derivative_mul,derivative_X_pow,
      Function.iterate_succ_apply']
    simp

end Prime
end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial

variable {F : Type*} [Field F] {A B : ℕ}

noncomputable def row (u : Fin A → Fin B → F) (j : Fin B) : F[X] :=
  ∑ i, monomial i.val (u i j)

theorem row_degree (u : Fin A → Fin B → F) (j : Fin B) : (row u j).natDegree ≤ A := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le (u i j)).trans i.isLt.le

theorem pack_rows (p : ℕ) (u : Fin A → Fin B → F) :
    pack p u = ∑ j : Fin B, X^(p*j.val) * row u j := by
  rw [pack,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [row,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,pow_add]
  ring

theorem pack_degree (p : ℕ) (u : Fin A → Fin B → F) :
    (pack p u).natDegree ≤ A+B*p := by
  classical
  unfold pack
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine (natDegree_monomial_le (u i j)).trans ?_
  simpa only [mul_comm B p] using Nat.add_le_add i.isLt.le (Nat.mul_le_mul_left p j.isLt.le)

noncomputable def reduced (g : F[X]) (e r : ℕ) (u : Fin A → Fin B → F) : F[X] :=
  ∑ j : Fin B, X^j.val * lower g e (row u j) r

theorem reduced_degree {g : F[X]} (D e r : ℕ) (hg : g.natDegree ≤ D) (u : Fin A → Fin B → F) :
    (reduced g e r u).natDegree ≤ A+B+D*r := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  have bound := lower_degree D A e r hg (row_degree u j)
  have prod := natDegree_mul_le (p:=(X:F[X])^j.val) (q:=lower g e (row u j) r)
  rw [natDegree_X_pow] at prod
  have := j.isLt
  omega

variable {p : ℕ} [hp : Fact p.Prime]

theorem reduced_eval (g : (ZMod p)[X]) (e r : ℕ) (u : Fin A → Fin B → ZMod p) (x : ZMod p) :
    g.eval x ^ r * (derivative^[r] (g^e * pack p u)).eval x =
      g.eval x ^ e * (reduced g e r u).eval x := by
  classical
  rw [pack_rows,mul_sum,iterate_derivative_sum,reduced,eval_finsetSum,eval_finsetSum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show g^e*(X^(p*j.val)*row u j)=X^(p*j.val)*(g^e*row u j) by ring,
    frobenius_mul,eval_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_X,pow_mul,ZMod.pow_card]
  have h := congrArg (fun q : (ZMod p)[X] => q.eval x) (lower_identity g (row u j) e r)
  simp only [eval_mul,eval_pow] at h
  linear_combination x^j.val * h

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial
abbrev PairWeights (p A B : ℕ) := (Fin A → Fin B → ZMod p) × (Fin A → Fin B → ZMod p)
variable {p A B : ℕ} [hp : Fact p.Prime]

noncomputable def targetPoly (g : (ZMod p)[X]) (e r : ℕ) (u : PairWeights p A B) :=
  reduced g 0 r u.1 + reduced g e r u.2

private theorem target_deg (g : (ZMod p)[X]) (e r D : ℕ) (hg : g.natDegree ≤ D) (u : PairWeights p A B) :
    (targetPoly g e r u).natDegree ≤ A+B+D*r :=
  natDegree_add_le_of_degree_le (reduced_degree D 0 r hg u.1) (reduced_degree D e r hg u.2)

theorem abstract_collision {K C D : ℕ} (size : C*K < B*A+B*A) (bound : A+B+D*K < C)
    (g : (ZMod p)[X]) (hg : g.natDegree ≤ D) (e : ℕ) :
    ∃ u v : PairWeights p A B, u≠v ∧ ∀ r < K, targetPoly g e r u = targetPoly g e r v := by
  classical
  let f (u : PairWeights p A B) (r : Fin K) (n : Fin C) := (targetPoly g e r.val u).coeff n.val
  have count : Fintype.card (Fin K → Fin C → ZMod p) < Fintype.card (PairWeights p A B) := by
    simp only [PairWeights,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card,←pow_mul,←pow_add]
    exact Nat.pow_lt_pow_right hp.out.one_lt size
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f count
  refine ⟨u,v,ne,?_⟩
  intro r hr
  ext n
  by_cases hn : n < C
  · exact congrFun (congrFun eq ⟨r,hr⟩) ⟨n,hn⟩
  · have small : A+B+D*r < n+1 := by
      have := Nat.mul_le_mul_left D hr.le
      omega
    have low : A+B+D*r < n := by
      have := Nat.mul_le_mul_left D hr.le
      omega
    rw [coeff_eq_zero_of_natDegree_lt ((target_deg g e r D hg u).trans_lt low),
        coeff_eq_zero_of_natDegree_lt ((target_deg g e r D hg v).trans_lt low)]

theorem abstract_degree (g : (ZMod p)[X]) (e D : ℕ) (hg : g.natDegree ≤ D)
    (u : PairWeights p A B) : (aux p e g u).natDegree ≤ A+B*p+D*e := by
  apply natDegree_add_le_of_degree_le
  · exact (pack_degree p u.1).trans (Nat.le_add_right _ _)
  · apply (natDegree_mul_le (p:=g^e) (q:=pack p u.2)).trans
    have f : (g^e).natDegree ≤ D*e := by rw [natDegree_pow]; simpa [mul_comm] using Nat.mul_le_mul_right e hg
    have h := add_le_add f (pack_degree p u.2)
    rwa [add_comm (D*e)] at h

theorem abstract_eval (g : (ZMod p)[X]) (x : ZMod p) (e r : ℕ)
    (he : (g.eval x)^e=1) (u : PairWeights p A B) :
    (g.eval x)^r * (derivative^[r] (aux p e g u)).eval x = (targetPoly g e r u).eval x := by
  have a := reduced_eval g 0 r u.1 x
  simp only [pow_zero,one_mul] at a
  have b := reduced_eval g e r u.2 x
  rw [he,one_mul] at b
  have addD (v w : (ZMod p)[X]) (j : ℕ) :
      derivative^[j] (v+w) = derivative^[j] v + derivative^[j] w := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply',ih,derivative_add]
  rw [aux,addD,eval_add,mul_add,a,b,targetPoly,eval_add]

theorem abstract_aux {K C D e : ℕ} (size : C*K < B*A+B*A) (bound : A+B+D*K < C)
    (ap : A ≤ p) (ae : A ≤ e) (ep : e+A ≤ p) {g : (ZMod p)[X]} (ng : g≠0)
    (ord : g.natTrailingDegree=1) (hg : g.natDegree ≤ D) :
    ∃ P : (ZMod p)[X], P ≠ 0 ∧ P.natDegree ≤ A+B*p+D*e ∧
      ∀ x : ZMod p, g.eval x ≠ 0 → (g.eval x)^e=1 →
      ∀ r < K, (derivative^[r] P).eval x=0 := by
  obtain ⟨u,v,ne,eq⟩ := abstract_collision size bound g hg e
  have inj := aux_inj (B:=B) ap ae ep ng ord
  refine ⟨aux p e g u - aux p e g v,sub_ne_zero.mpr (fun h => ne (inj h)),?_,?_⟩
  · exact (natDegree_sub_le ..).trans (max_le (abstract_degree g e D hg u) (abstract_degree g e D hg v))
  · intro x nx sx r hr
    have a := abstract_eval g x e r sx u
    have b := abstract_eval g x e r sx v
    rw [eq r hr,← b] at a
    have z := mul_left_cancel₀ (pow_ne_zero r nx) a
    rw [iterate_derivative_sub,eval_sub,z,sub_self]

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem multiplicity_sum (P : (ZMod p)[X]) (S : Finset (ZMod p)) (k : ℕ)
    (bounds : ∀ x ∈ S, k ≤ P.rootMultiplicity x) : k*S.card ≤ P.natDegree := by
  classical
  have sub : k • S.val ≤ P.roots := by
    apply Multiset.le_iff_count.mpr
    intro x
    rw [Multiset.count_nsmul,Polynomial.count_roots]
    by_cases h : x ∈ S
    · simpa only [Multiset.count_eq_one_of_mem S.nodup h,mul_one] using bounds x h
    · simp [h]
  simpa only [Multiset.card_nsmul,Finset.card_def] using (Multiset.card_le_card sub).trans (card_roots' P)

end QuarticWindow

namespace QuarticWindow
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem shifted_sum (f : ZMod p → ℤ) (a : ZMod p) :
    (∑ x : ZMod p, f (x+a)) = ∑ x : ZMod p, f x := Equiv.sum_comp (Equiv.addRight a) f

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def form (m x : ZMod p) := 3*x*(4*m-x^3)
noncomputable def sign (m x : ZMod p) := quadraticChar (ZMod p) (form m x)

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem weighted_all {P : (ZMod p)[X]} (nz : P≠0) {k : ℕ} (kp : k ≤ p)
    (S : Finset (ZMod p)) (h : ∀ x ∈ S, ∀ r < k, (derivative^[r] P).eval x=0) :
    k*S.card ≤ P.natDegree := by
  cases k with
  | zero => simp
  | succ k =>
    apply multiplicity_sum
    intro x hx
    apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' (n:=k) nz
    · intro j hj
      exact h x hx j (by omega)
    · intro j hj nj
      apply mem_nonZeroDivisors_of_ne_zero
      intro z
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff j p).mp z)

/-- The auxiliary dimension and derivative order scale with the square root of the field size. -/
theorem scaled_sum {t : ℕ} (ht : 1 ≤ t) (lo : 64*t^2 ≤ p) (hi : p < 256*t^2)
    {g : (ZMod p)[X]} (ng : g≠0) (ord : g.natTrailingDegree=1) (hg : g.natDegree ≤ 8) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (g.eval x)) ≤ 1792*(t:ℤ) := by
  classical
  have ts : t ≤ t^2 := by nlinarith [Nat.mul_le_mul_right t ht]
  have big : 64 ≤ p := by nlinarith
  let S := univ.filter (fun x : ZMod p => quadraticChar (ZMod p) (g.eval x)=1)
  let Z := univ.filter (fun x : ZMod p => g.eval x=0)
  have charOdd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have odd := hp.out.odd_of_ne_two (by omega)
  have half : p/2=(p-1)/2 := by obtain ⟨y,hy⟩ := odd; omega
  have dim : (20*t^2+17*t+2)*(2*t) < (t+1)*(20*t^2)+(t+1)*(20*t^2) := by
    have h : 0 < t*(3*t-2) := Nat.mul_pos (by omega) (by omega)
    have h2 : (3*t-2)+2=3*t := by omega
    nlinarith [congrArg (fun z : ℕ => t*z) h2]
  obtain ⟨P,non,deg,vanish⟩ := abstract_aux (A:=20*t^2) (B:=t+1) (K:=2*t)
    (C:=20*t^2+17*t+2) (D:=8) (e:=(p-1)/2) dim (by omega) (by omega)
    (by omega) (by omega) ng ord hg
  have rootS : (2*t)*S.card ≤ P.natDegree := by
    apply weighted_all non (by omega)
    intro x h
    have one := (mem_filter.mp h).2
    have nx : g.eval x ≠ 0 := by
      intro hx
      simp only [hx,quadraticChar_zero] at one
      contradiction
    apply vanish x nx
    have sq := (quadraticChar_one_iff_isSquare nx).mp one
    simpa only [ZMod.card,half] using (FiniteField.isSquare_iff charOdd nx).mp sq
  have rootZ : Z.card ≤ g.natDegree := by
    have v := multiplicity_sum g Z 1 (fun x hx =>
      (rootMultiplicity_pos ng).mpr ((mem_filter.mp hx).2))
    simpa using v
  have count : (∑ x : ZMod p, quadraticChar (ZMod p) (g.eval x)) =
      2*S.card+Z.card-(p:ℤ) := by
    have v (x : ZMod p) : quadraticChar (ZMod p) (g.eval x) =
        2*(if quadraticChar (ZMod p) (g.eval x)=1 then (1:ℤ) else 0)+
        (if g.eval x=0 then (1:ℤ) else 0)-1 := by
      by_cases nx : g.eval x=0
      · simp [nx,quadraticChar_zero]
      rcases quadraticChar_dichotomy nx with pos|neg
      · simp [pos,nx]
      · simp [neg,nx]
    rw [sum_congr rfl (fun x _ => v x)]
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_boole,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,mul_one]
    rfl
  have total := rootS.trans deg
  have zeros := rootZ.trans hg
  have hN : (2*t)*S.card ≤ 20*t^2+(t+5)*p := by
    have hhalf : 8*((p-1)/2) ≤ 4*p := by omega
    nlinarith
  have iz : (Z.card:ℤ) ≤ 8 := by exact_mod_cast zeros
  have it : (0:ℤ) < t := by exact_mod_cast (show 0<t by omega)
  have ih : (p:ℤ)<256*(t:ℤ)^2 := by exact_mod_cast hi
  have il : 64*(t:ℤ)^2 ≤ p := by exact_mod_cast lo
  have its : (t:ℤ) ≤ (t:ℤ)^2 := by exact_mod_cast ts
  have ic : (2*(t:ℤ))*(S.card:ℤ) ≤ 20*(t:ℤ)^2+((t:ℤ)+5)*p := by exact_mod_cast hN
  rw [count]
  apply le_of_mul_le_mul_left (a := (t:ℤ))
  · nlinarith [mul_le_mul_of_nonneg_left iz it.le]
  · exact it

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem scaled_abs {t : ℕ} (ht : 1 ≤ t) (lo : 64*t^2 ≤ p) (hi : p < 256*t^2)
    {g : (ZMod p)[X]} (ng : g≠0) (ord : g.natTrailingDegree=1) (hg : g.natDegree ≤ 8) :
    |∑ x : ZMod p, quadraticChar (ZMod p) (g.eval x)| ≤ 1792*(t:ℤ) := by
  apply abs_le.mpr
  refine ⟨?_,scaled_sum ht lo hi ng ord hg⟩
  have large : 2 < p := by nlinarith [Nat.mul_le_mul_right t ht]
  obtain ⟨c,hc⟩ := quadraticChar_exists_neg_one' (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  have nz : C (c:ZMod p) ≠ 0 := C_ne_zero.mpr c.ne_zero
  have ord' : (C (c:ZMod p)*g).natTrailingDegree=1 := by
    rw [natTrailingDegree_mul nz ng,natTrailingDegree_C,zero_add,ord]
  have deg : (C (c:ZMod p)*g).natDegree ≤ 8 := by simpa [natDegree_C_mul c.ne_zero] using hg
  have h := scaled_sum ht lo hi (mul_ne_zero nz ng) ord' deg
  simp only [eval_mul,eval_C,map_mul,hc,neg_one_mul,sum_neg_distrib] at h
  omega

private theorem scaled_good_corr {t : ℕ} (ht : 1 ≤ t) (lo : 64*t^2 ≤ p) (hi : p < 256*t^2) {m h : ZMod p} (nm : m≠0)
    (fh : form m h ≠ 0) : (∑ x : ZMod p, sign m x * sign m (x+h)) ≤ 1792*(t:ℤ) := by
  have large : 9 ≤ p := by nlinarith [Nat.mul_le_mul_right t ht]
  let X' := (X : (ZMod p)[X])
  let rest := C 3*(C (4*m)-X'^3) * (C 3*(X'+C h)*(C (4*m)-(X'+C h)^3))
  let G := X'*rest
  have three : (3:ZMod p)≠0 := by
    intro z
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p) ((ZMod.natCast_eq_zero_iff 3 p).mp z)
  have four : (4:ZMod p)≠0 := by
    intro z
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega : 4 < p)
      ((ZMod.natCast_eq_zero_iff 4 p).mp z)
  have rv : rest.eval 0 ≠ 0 := by
    have := mul_ne_zero (mul_ne_zero three (mul_ne_zero four nm)) fh
    simpa [rest,X',form] using this
  have rn : rest≠0 := fun h => rv (by simp [h])
  have nz : G≠0 := mul_ne_zero X_ne_zero rn
  have ord : G.natTrailingDegree=1 := by
    rw [show G=X*rest by rfl,natTrailingDegree_mul X_ne_zero rn,natTrailingDegree_X,
        natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_zero_eq_eval_zero])),add_zero]
  have deg : G.natDegree ≤ 8 := by
    dsimp [G,rest,X']
    compute_degree
  have b := scaled_sum ht lo hi nz ord deg
  apply le_trans _ b
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [sign,sign,←map_mul]
  congr 1
  simp [G,rest,X',form]
  ring

theorem scaled_corr {t : ℕ} (ht : 1 ≤ t) (lo : 64*t^2 ≤ p) (hi : p < 256*t^2) {m h : ZMod p} (nm : m≠0) (nh : h≠0) :
    (∑ x : ZMod p, sign m x * sign m (x+h)) ≤ 1792*(t:ℤ) := by
  have large : 9 ≤ p := by nlinarith [Nat.mul_le_mul_right t ht]
  by_cases fh : form m h ≠ 0
  · exact scaled_good_corr ht lo hi nm fh
  have three : (3:ZMod p)≠0 := fun z => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3)
    (by omega : 3 < p) ((ZMod.natCast_eq_zero_iff 3 p).mp z)
  have eight : (8:ZMod p)≠0 := fun z => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 8)
    (by omega : 8 < p) ((ZMod.natCast_eq_zero_iff 8 p).mp z)
  have a : 4*m-h^3=0 := (mul_eq_zero.mp (not_ne_iff.mp fh)).resolve_left (mul_ne_zero three nh)
  have gn : form m (-h) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero three (neg_ne_zero.mpr nh))
    intro z
    apply mul_ne_zero eight nm
    linear_combination a + z
  have b := scaled_good_corr ht lo hi nm gn
  rw [←shifted_sum (fun y : ZMod p => sign m y*sign m (y+ -h)) h] at b
  simpa only [add_neg_cancel_right,mul_comm (sign m (_+h))] using b

end QuarticWindow

namespace QuarticWindow
open Finset
variable {p : ℕ} [Fact p.Prime]

def block (w : ZMod p → ℤ) (d : ZMod p) (R : ℕ) (x : ZMod p) : ℤ :=
  ∑ i ∈ range R, w (x+d*(i:ZMod p))

theorem affine_inj {a d : ZMod p} (hd : d≠0) {i j : ℕ} (hi : i<p) (hj : j<p)
    (h : a+d*(i:ZMod p)=a+d*(j:ZMod p)) : i=j := by
  have eq := mul_left_cancel₀ hd (add_left_cancel h)
  simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using congrArg ZMod.val eq

private theorem shifted_pair (w : ZMod p → ℤ) (d : ZMod p) (i j : ℕ) :
    (∑ x : ZMod p, w (x+d*(i:ZMod p))*w (x+d*(j:ZMod p))) =
    ∑ y : ZMod p, w y * w (y+(d*j-d*i)) := by
  rw [←shifted_sum (fun y : ZMod p => w y * w (y+(d*j-d*i))) (d*i)]
  apply sum_congr rfl
  intro x _
  congr 2
  ring

theorem affine_upper (w : ZMod p → ℤ) {d : ZMod p} (hd : d≠0) {k : ℕ} (hk : k+1 ≤ p)
    (C : ℤ) (unit : ∀ x, w x ^ 2 ≤ 1) (corr : ∀ h : ZMod p, h≠0 →
    (∑ y : ZMod p, w y*w (y+h)) ≤ C) :
    (∑ x : ZMod p, (block w d (k+1) x)^2) ≤ ((k:ℤ)+1)*(p+k*C) := by
  classical
  let T (i j : ℕ) := ∑ x : ZMod p, w (x+d*(i:ZMod p))*w (x+d*(j:ZMod p))
  have exp : (∑ x : ZMod p, (block w d (k+1) x)^2) = ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), T i j := by
    simp only [block,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro x _
    exact mul_comm _ _
  have diag (i : ℕ) : T i i ≤ p := by
    unfold T
    calc _ ≤ ∑ _x : ZMod p, (1:ℤ) := sum_le_sum (fun x _ => by simpa [pow_two] using unit (x+d*(i:ZMod p)))
         _ = _ := by simp
  have row (i : ℕ) (hi : i ∈ range (k+1)) : (∑ j ∈ range (k+1), T i j) ≤ p+k*C := by
    rw [←add_sum_erase (range (k+1)) (fun j => T i j) hi]
    have off : ∑ j ∈ (range (k+1)).erase i, T i j ≤ ∑ _j ∈ (range (k+1)).erase i, C := by
      apply sum_le_sum
      intro j hj
      dsimp only [T]
      rw [shifted_pair]
      apply corr
      intro h
      have jlt := (mem_range.mp (mem_of_mem_erase hj)).trans_le hk
      have ilt := (mem_range.mp hi).trans_le hk
      exact ne_of_mem_erase hj (affine_inj (a:=0) hd jlt ilt (by simpa using sub_eq_zero.mp h))
    simp only [sum_const,card_erase_of_mem hi,card_range,Nat.add_sub_cancel,nsmul_eq_mul] at off
    exact add_le_add (diag i) off
  have b := sum_le_sum row
  simpa only [exp,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using b

end QuarticWindow

namespace QuarticWindow
open Finset
variable {p : ℕ} [Fact p.Prime]

private theorem failed_block (w : ZMod p → ℤ) {d : ZMod p} (hd : d≠0) {k : ℕ} (hk : k+1 ≤ p)
    (x : ZMod p) (zero : w 0=0)
    (bad : ∀ i ∈ range (k+1), x+d*(i:ZMod p)≠0 → w (x+d*(i:ZMod p)) = -1) :
    (k:ℤ)^2 ≤ (block w d (k+1) x)^2 := by
  by_cases hit : ∃ i ∈ range (k+1), x+d*(i:ZMod p)=0
  · obtain ⟨i,hi,z⟩ := hit
    have vals : ∀ j ∈ (range (k+1)).erase i, w (x+d*(j:ZMod p)) = -1 := by
      intro j hj
      apply bad j (mem_of_mem_erase hj)
      intro h
      exact (ne_of_mem_erase hj) (affine_inj hd ((mem_range.mp (mem_of_mem_erase hj)).trans_le hk)
        ((mem_range.mp hi).trans_le hk) (h.trans z.symm))
    rw [block,←add_sum_erase (range (k+1)) (fun j => w (x+d*(j:ZMod p))) hi,z,zero,
      sum_congr rfl vals,sum_const,card_erase_of_mem hi,card_range]
    simp
  · have vals : ∀ j ∈ range (k+1), w (x+d*(j:ZMod p)) = -1 := fun j hj =>
      bad j hj (fun h => hit ⟨j,hj,h⟩)
    rw [block,sum_congr rfl vals,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    nlinarith [Int.natCast_nonneg k]

theorem affine_lower (w : ZMod p → ℤ) {d : ZMod p} (hd : d≠0) {k L : ℕ}
    (hk : k+1 ≤ p) (hl : L ≤ p) (zero : w 0=0) (a : ZMod p)
    (bad : ∀ j : ℕ, j < L → ∀ i : ℕ, i < k+1 →
      a+d*j+d*i ≠ 0 → w (a+d*j+d*i) = -1) :
    (L:ℤ)*(k:ℤ)^2 ≤ ∑ x : ZMod p, (block w d (k+1) x)^2 := by
  classical
  let S := (range L).image (fun j : ℕ => a+d*(j:ZMod p))
  have inj : Set.InjOn (fun j : ℕ => a+d*(j:ZMod p)) ↑(range L) := by
    intro i hi j hj eq
    exact affine_inj hd ((mem_range.mp hi).trans_le hl) ((mem_range.mp hj).trans_le hl) eq
  have card : S.card=L := (card_image_of_injOn inj).trans (card_range _)
  have b : ∀ x ∈ S, (k:ℤ)^2 ≤ (block w d (k+1) x)^2 := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact failed_block w hd hk _ zero (fun i hi => bad j (mem_range.mp hj) i (mem_range.mp hi))
  have sub := sum_le_sum_of_subset_of_nonneg (s:=S) (t:=univ) (f:=fun x =>(block w d (k+1) x)^2)
    (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have low := sum_le_sum b
  rw [sum_const,card,nsmul_eq_mul] at low
  exact low.trans sub

end QuarticWindow

namespace QuarticWindow
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- Every nonconstant progression encounters a nonzero argument with a square value. -/
theorem affine_hit {m d : ZMod p} (nm : m≠0) (hd : d≠0) (a : ZMod p)
    {t : ℕ} (ht : 100 ≤ t) (lo : 64*t^2 ≤ p) (hi : p < 256*t^2) :
    ∃ n : ℕ, n < 5001*t ∧ a+d*n ≠ 0 ∧ IsSquare (form m (a+d*n)) := by
  let w := sign m
  have ts : 100*t ≤ t^2 := by nlinarith [Nat.mul_le_mul_right t ht]
  have hk : t+1 ≤ p := by omega
  have hl : 5000*t ≤ p := by omega
  have zero : w 0=0 := by simp [w,sign,form]
  have unit (x : ZMod p) : w x ^ 2 ≤ 1 := by
    by_cases z : form m x=0
    · simp [w,sign,z]
    · exact (quadraticChar_sq_one z).le
  have up := affine_upper w hd hk (1792*(t:ℤ)) unit
    (fun h hn => scaled_corr (by omega) lo hi nm hn)
  by_contra fail
  have low := affine_lower w hd hk hl zero a (by
    intro j hj i hi' nz
    have e : a+d*(j+i:ℕ) = a+d*j+d*i := by push_cast;ring
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    intro yes
    exact fail ⟨j+i,by omega,e ▸ nz,e ▸ yes⟩)
  have ih : (p:ℤ)<256*(t:ℤ)^2 := by exact_mod_cast hi
  have it : (100:ℤ) ≤ t := by exact_mod_cast ht
  have pos : 0 < (t:ℤ)^2 := sq_pos_of_pos (by omega)
  have upper := low.trans up
  push_cast at upper
  have hp := mul_lt_mul_of_pos_left ih (show (0:ℤ)< t+1 by omega)
  nlinarith [mul_le_mul_of_nonneg_right it pos.le]

/-- Convenient integer parameters for the explicit square-root estimate. -/
theorem sqrt_parameters (p t : ℕ) (def_t : t=p.sqrt/8) (ht : 1 ≤ t) :
    64*t^2 ≤ p ∧ p < 256*t^2 := by
  have lower : 8*t ≤ p.sqrt := by omega
  have upper : p.sqrt+1 ≤ 16*t := by omega
  have lo : p.sqrt^2 ≤ p := Nat.le_sqrt'.mp (le_refl _)
  have hi : p < (p.sqrt+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  constructor
  · have := Nat.pow_le_pow_left lower 2
    nlinarith
  · have := Nat.pow_le_pow_left upper 2
    nlinarith

end QuarticWindow

namespace QuarticWindow
open Finset
def maskResidue (M q : ℕ) := if q ∣ M then 1 else 0

/-- Select a common residue class for the root-sum and the divisibility exclusions. -/
theorem mask_crt (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ q%12=11) (M : ℕ) :
    ∃ b < 6*(∏ q ∈ T,q), b ≡ M [MOD 6] ∧ ∀ q ∈ T, b ≡ maskResidue M q [MOD q] := by
  classical
  let Q := ∏ q ∈ T,q
  have n0 : ∀ q ∈ T, q≠0 := fun q h => (hT q h).1.ne_zero
  have pos : 0 < Q := Finset.prod_pos (fun q h => (hT q h).1.pos)
  have pair : Set.Pairwise (↑T : Set ℕ) (fun i j => Nat.Coprime i j) := by
    intro i hi j hj ne
    apply (hT i hi).1.coprime_iff_not_dvd.mpr
    intro d
    exact ne (((hT j hj).1.eq_one_or_self_of_dvd i d).resolve_left (hT i hi).1.ne_one)
  let c := Nat.chineseRemainderOfFinset (maskResidue M) id T n0 pair
  have c6 : Nat.Coprime 6 Q := by
    apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.symm
    apply (hT q hq).1.coprime_iff_not_dvd.mpr
    intro d
    have := Nat.le_of_dvd (by decide : 0 < 6) d
    have := (hT q hq).2
    omega
  let b := Nat.chineseRemainder c6 M c.val
  refine ⟨b.val,Nat.chineseRemainder_lt_mul c6 _ _ (by decide) pos.ne',b.property.1,?_⟩
  intro q hq
  have dvdQ : q ∣ Q := dvd_prod_of_mem id hq
  exact (b.property.2.of_dvd dvdQ).trans (c.property q hq)

-- Cubing is injective for primes congruent to five modulo six; the modular
-- exponent identity follows the parent reduction by @pankovpv.
private lemma zmod_cube_inj_of_mod_six_eq_five {p : ℕ} [hp : Fact p.Prime] (hp6 : p % 6 = 5)
    {x y : ZMod p} (h : x ^ 3 = y ^ 3) : x = y := by
  have hpow : ∀ z : ZMod p, z ^ (2 * p - 1) = z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have hne : 2 * p - 1 ≠ 0 := by have := hp.out.two_le; omega
      exact zero_pow hne
    · have hflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz
      have hexp : 2 * p - 1 = (p - 1) * 2 + 1 := by have := hp.out.two_le; omega
      rw [hexp, pow_succ, pow_mul, hflt, one_pow, one_mul]
  have hdvd : 3 * ((2 * p - 1) / 3) = 2 * p - 1 := by omega
  calc x = x ^ (2 * p - 1) := (hpow x).symm
    _ = x ^ (3 * ((2 * p - 1) / 3)) := by rw [hdvd]
    _ = (x ^ 3) ^ ((2 * p - 1) / 3) := pow_mul x 3 _
    _ = (y ^ 3) ^ ((2 * p - 1) / 3) := by rw [h]
    _ = y ^ (3 * ((2 * p - 1) / 3)) := (pow_mul y 3 _).symm
    _ = y ^ (2 * p - 1) := by rw [hdvd]
    _ = y := hpow y

theorem avoids_prime {M s a v p m q : ℕ} (prime : Nat.Prime q) (q11 : q%12=11)
    (cls : s ≡ maskResidue M q [MOD q]) (sum : v+a=s)
    (eq : M=v^3+a^3+6*p*m) : ¬ q ∣ m := by
  letI : Fact q.Prime := ⟨prime⟩
  intro d
  have mz : (m:ZMod q)=0 := (ZMod.natCast_eq_zero_iff m q).mpr d
  have cubes : (M:ZMod q)=(v:ZMod q)^3+(a:ZMod q)^3 := by
    have h := congrArg (fun x : ℕ => (x:ZMod q)) eq
    simpa [mz] using h
  have ab : (v:ZMod q)+(a:ZMod q) = (s:ZMod q) := by rw [← Nat.cast_add,sum]
  have rc : (s:ZMod q) = (maskResidue M q:ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr cls
  by_cases z : q ∣ M
  · have zero := (ZMod.natCast_eq_zero_iff M q).mpr z
    have opposite : (v:ZMod q)^3=(-(a:ZMod q))^3 := by rw [zero] at cubes; linear_combination -cubes
    have same := zmod_cube_inj_of_mod_six_eq_five (p:=q) (by omega) opposite
    simp [maskResidue,z] at rc
    rw [same,neg_add_cancel] at ab
    exact zero_ne_one (ab.trans rc)
  · have mn : (M:ZMod q)≠0 := fun h => z ((ZMod.natCast_eq_zero_iff M q).mp h)
    apply mn
    simp [maskResidue,z] at rc
    have same : (v:ZMod q) = -(a:ZMod q) := eq_neg_of_add_eq_zero_left (ab.trans rc)
    rw [cubes,same]
    ring

end QuarticWindow

namespace QuarticWindow
open Finset

/-- The extra congruences cost a factor equal to their joint modulus. -/
theorem short_sieved_interval (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ q%12=11)
    {p : ℕ} (prime : Nat.Prime p) (large : (8000000*(6*(∏ q ∈ T,q))+800)^2 ≤ p)
    (M L : ℕ) (nd : ¬ p ∣ M) :
    ∃ s : ℕ, L ≤ s ∧ s < L+p/1000 ∧ s%6=M%6 ∧ ¬ p ∣ s ∧
      (∀ q ∈ T, s ≡ maskResidue M q [MOD q]) ∧
      ∃ z : ZMod p, z^2=3*(s:ZMod p)*(4*(M:ZMod p)-(s:ZMod p)^3) := by
  letI : Fact p.Prime := ⟨prime⟩
  let D := 6*(∏ q ∈ T,q)
  have pd : 0 < D := Nat.mul_pos (by decide) (prod_pos (fun q hq => (hT q hq).1.pos))
  let t := p.sqrt/8
  have cmp : 1000000*D+100 ≤ t := by
    have h : 8000000*D+800 ≤ p.sqrt := Nat.le_sqrt'.mpr large
    dsimp [t]; omega
  have ht : 100 ≤ t := by omega
  obtain ⟨lo,hi⟩ := sqrt_parameters p t rfl (by omega)
  have ts : t ≤ t^2 := by nlinarith [Nat.mul_le_mul_right t ht]
  have dp : D < p := by omega
  have width : 1000*(2*D+D*(5001*t)) < p := by
    have h := Nat.mul_le_mul_right t (show 1000000*D ≤ t by omega)
    nlinarith
  obtain ⟨b,hb,bs,bq⟩ := mask_crt T hT M
  change b < D at hb
  let a := b+D*(L/D+1)
  have rem := Nat.div_add_mod L D
  have remLt := Nat.mod_lt L pd
  have aLow : L ≤ a := by dsimp [a];rw [Nat.mul_add,Nat.mul_one];omega
  have aHigh : a < L+2*D := by dsimp [a];rw [Nat.mul_add,Nat.mul_one];omega
  have mn : (M:ZMod p)≠0 := fun h => nd ((ZMod.natCast_eq_zero_iff M p).mp h)
  have dn : (D:ZMod p)≠0 := fun h => Nat.not_dvd_of_pos_of_lt pd dp ((ZMod.natCast_eq_zero_iff D p).mp h)
  obtain ⟨j,hj,nz,sq⟩ := affine_hit mn dn (a:ZMod p) ht lo hi
  let s := a+D*j
  have cast : (s:ZMod p)=(a:ZMod p)+(D:ZMod p)*(j:ZMod p) := by simp [s]
  have lift : s ≡ b [MOD D] := by
    change (b+D*(L/D+1)+D*j)%D=b%D
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  refine ⟨s,by dsimp [s];omega,?_,(lift.of_dvd (dvd_mul_right 6 _)).trans bs,?_,?_,?_⟩
  · have := Nat.mul_le_mul_left D hj.le
    dsimp [s];omega
  · intro h
    exact nz (cast ▸ (ZMod.natCast_eq_zero_iff s p).mpr h)
  · intro q hq
    have dq : q ∣ D := dvd_mul_of_dvd_right (dvd_prod_of_mem id hq) 6
    exact (lift.of_dvd dq).trans (bq q hq)
  · obtain ⟨z,hz⟩ := sq
    refine ⟨z,?_⟩
    simpa only [cast,form,pow_two] using hz.symm

end QuarticWindow

namespace QuarticWindow
open Finset

-- The parity lift and the two-cube identity follow @pankovpv.
private lemma wide_upper_bound {p M L s : ℕ}
    (hM_lo : 2 * p ^ 3 ≤ M) (hM_hi : M ≤ 100 * p ^ 3)
    (hL_ge : p ≤ L) (hL_min : ∀ k : ℕ, p ≤ k → 4 * M ≤ k ^ 3 + 24 * p ^ 3 → L ≤ k)
    (hs_ge : L ≤ s) (hs_lt : s < L + p / 1000) :
    s ^ 3 + 3 * s * p ^ 2 ≤ 4 * M := by
  by_cases hLp : L = p
  · rw [hLp] at hs_lt
    have hs2 : 2 * s ≤ 3 * p := by omega
    have h1 : 8 * (s ^ 3 + 3 * s * p ^ 2) = (2 * s) ^ 3 + 12 * (2 * s) * p ^ 2 := by ring
    have h2 : (2 * s) ^ 3 ≤ (3 * p) ^ 3 := Nat.pow_le_pow_left hs2 3
    have h3 : (3 * p) ^ 3 + 12 * (3 * p) * p ^ 2 = 63 * p ^ 3 := by ring
    have h4 : 12 * (2 * s) * p ^ 2 ≤ 12 * (3 * p) * p ^ 2 :=
      Nat.mul_le_mul_right (p ^ 2) (Nat.mul_le_mul_left 12 hs2)
    have h5 : 8 * (s ^ 3 + 3 * s * p ^ 2) ≤ 63 * p ^ 3 := by linarith
    omega
  · have hL_gt : p < L := lt_of_le_of_ne hL_ge (Ne.symm hLp)
    set u := L - 1
    have hu_ge : p ≤ u := by omega
    have hu_lt : u ^ 3 + 24 * p ^ 3 < 4 * M := by
      by_contra hge
      have := hL_min u hu_ge (not_lt.mp hge)
      omega

    have hulin : 2*u ≤ 15*p := by
      by_contra! h
      have hh := Nat.pow_le_pow_left h.le 3
      nlinarith only [hh,hu_lt,hM_hi]
    let δ := s-u
    have e : s=u+δ := by dsimp [δ,u]; omega
    have width : 500*δ ≤ p := by dsimp [δ,u]; omega
    have su : u ≤ s := by omega
    have lin : 3*s ≤ 23*p := by omega
    have sp : s ≤ 8*p := by omega
    have sq := Nat.pow_le_pow_left sp 2
    have sqU := Nat.pow_le_pow_left su 2
    have cross := Nat.mul_le_mul_left s su
    have quad : s^2+s*u+u^2 ≤ 192*p^2 := by nlinarith only [sq,sqU,cross]
    have q1 := Nat.mul_le_mul_left δ quad
    have q2 := Nat.mul_le_mul_right (p^2) width
    have diff : s^3 = u^3+δ*(s^2+s*u+u^2) := by
      conv_lhs => rw [e]
      conv_rhs => rw [e]
      ring
    have last := Nat.mul_le_mul_right (p^2) lin
    nlinarith only [q1,q2,diff,last,hu_lt]

theorem local_seed (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ q%12=11)
    {p M : ℕ} (hp_prime : p.Prime) (large : (8000000*(6*(∏ q ∈ T,q))+800)^2 ≤ p)
    (hp_ndvd_M : ¬ p ∣ M) (hM_lo : 2*p^3 ≤ M) (hM_hi : M ≤ 100*p^3) :
    ∃ a v m : ℕ, M=v^3+a^3+6*p*m ∧ m ≤ p^2 ∧ ∀ q ∈ T, ¬ q ∣ m := by
  classical
  have large' : 800^2 ≤ p :=
    le_trans (Nat.pow_le_pow_left (by omega) 2) large
  have oddp := hp_prime.eq_two_or_odd
  have hex_L : ∃ k : ℕ, p ≤ k ∧ 4 * M ≤ k ^ 3 + 24 * p ^ 3 :=
    ⟨4 * M + p, by omega, by
      have h1 : 4 * M + p ≤ (4 * M + p) ^ 3 := Nat.le_self_pow (by decide) (4 * M + p)
      omega⟩
  set L := Nat.find hex_L
  have hL_spec := Nat.find_spec hex_L
  have hL_ge : p ≤ L := hL_spec.1
  have hL_lb : 4 * M ≤ L ^ 3 + 24 * p ^ 3 := hL_spec.2
  have hL_min : ∀ k : ℕ, p ≤ k → 4 * M ≤ k ^ 3 + 24 * p ^ 3 → L ≤ k :=
    fun k hk1 hk2 => Nat.find_min' hex_L ⟨hk1, hk2⟩
  obtain ⟨s,hs_ge,hs_lt,hs_mod6,hp_ndvd_s,mask,z,hz⟩ :=
    short_sieved_interval T hT hp_prime large M L hp_ndvd_M
  have hs_ub : s ^ 3 + 3 * s * p ^ 2 ≤ 4 * M := wide_upper_bound hM_lo hM_hi hL_ge hL_min hs_ge hs_lt
  have hs_lb : 4 * M ≤ s ^ 3 + 24 * p ^ 3 :=
    le_trans hL_lb (Nat.add_le_add_right (Nat.pow_le_pow_left hs_ge 3) _)
  have hs_ge_p : p ≤ s := le_trans hL_ge hs_ge
  have : Fact p.Prime := ⟨hp_prime⟩
  have h3s_ne : (3 * (s : ZMod p)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h30
      have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h30)
      have := Nat.le_of_dvd (by decide) hd
      omega
    · exact fun hs0 => hp_ndvd_s ((ZMod.natCast_eq_zero_iff s p).mp hs0)
  let y : ZMod p := z * (3 * (s : ZMod p))⁻¹
  have hy_sq : 3 * (s : ZMod p) * y ^ 2 = 4 * (M : ZMod p) - (s : ZMod p) ^ 3 := by
    have hcalc : 3 * (s : ZMod p) * y ^ 2 = z ^ 2 * (3 * (s : ZMod p))⁻¹ := by
      calc 3 * (s : ZMod p) * y ^ 2
          = z ^ 2 * ((3 * (s : ZMod p)) * (3 * (s : ZMod p))⁻¹) * (3 * (s : ZMod p))⁻¹ := by
            dsimp only [y]; ring
        _ = z ^ 2 * (3 * (s : ZMod p))⁻¹ := by rw [mul_inv_cancel₀ h3s_ne, mul_one]
    rw [hcalc, hz, mul_comm (3 * (s : ZMod p)), mul_assoc, mul_inv_cancel₀ h3s_ne, mul_one]
  set d0 := y.val
  have hd0_lt : d0 < p := ZMod.val_lt y
  set d := if d0 % 2 = s % 2 then d0 else p - d0
  have hd_le_p : d ≤ p := by
    dsimp only [d]; split_ifs <;> omega
  have hd_parity : d % 2 = s % 2 := by
    dsimp only [d]
    split_ifs with hpar
    · exact hpar
    · have hp_odd : p % 2 = 1 := by omega
      omega
  have hd_sq_mod : ((d : ZMod p) ^ 2) = y ^ 2 := by
    dsimp only [d]
    split_ifs with hpar
    · simp [d0]
    · have hcast : ((p - d0 : ℕ) : ZMod p) = -y := by
        rw [Nat.cast_sub hd0_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hcast, neg_sq]
  have hd_le_s : d ≤ s := le_trans hd_le_p hs_ge_p
  set v := (s + d) / 2
  set a := (s - d) / 2
  have hva_sum : v + a = s := by omega
  have hpoly : 4 * (v ^ 3 + a ^ 3) = s ^ 3 + 3 * s * d ^ 2 := by
    have h2v : 2 * v = s + d := by omega
    have h2a : 2 * a = s - d := by omega
    have h1 : 8 * (v ^ 3 + a ^ 3) = (2 * v) ^ 3 + (2 * a) ^ 3 := by ring
    have h2 : (2 * v) ^ 3 + (2 * a) ^ 3 = (s + d) ^ 3 + (s - d) ^ 3 := by rw [h2v, h2a]
    have h3 : (s + d) ^ 3 + (s - d) ^ 3 = 2 * (s ^ 3 + 3 * s * d ^ 2) := by
      zify [hd_le_s]
      ring
    linarith
  have hva_le_M : v ^ 3 + a ^ 3 ≤ M := by
    have h1 : s ^ 3 + 3 * s * d ^ 2 ≤ s ^ 3 + 3 * s * p ^ 2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (3 * s) (Nat.pow_le_pow_left hd_le_p 2)) _
    omega
  have hM_le_va : M ≤ v ^ 3 + a ^ 3 + 6 * p ^ 3 := by
    have h1 : s ^ 3 ≤ 4 * (v ^ 3 + a ^ 3) := by omega
    omega
  have hva_mod_p : v ^ 3 + a ^ 3 ≡ M [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hcast : (4 : ZMod p) * ((v ^ 3 + a ^ 3 : ℕ) : ZMod p) =
        (s : ZMod p) ^ 3 + 3 * (s : ZMod p) * (d : ZMod p) ^ 2 := by
      have h1 : ((4 * (v ^ 3 + a ^ 3) : ℕ) : ZMod p) = ((s ^ 3 + 3 * s * d ^ 2 : ℕ) : ZMod p) :=
        congrArg Nat.cast hpoly
      push_cast at h1
      simpa [mul_assoc] using h1
    have h4 : (4 : ZMod p) * ((v ^ 3 + a ^ 3 : ℕ) : ZMod p) = (4 : ZMod p) * (M : ZMod p) := by
      rw [hcast, hd_sq_mod, hy_sq]
      ring
    have h4ne : (4 : ZMod p) ≠ 0 := by
      intro h40
      have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h40)
      have := Nat.le_of_dvd (by decide) hd
      omega
    exact mul_left_cancel₀ h4ne h4
  have hva_mod_6 : v ^ 3 + a ^ 3 ≡ M [MOD 6] := by
    have h1 : v ^ 3 + a ^ 3 ≡ v + a [MOD 6] := (OMA.R_oeis_a069137_R1.cube_mod_six v).add (OMA.R_oeis_a069137_R1.cube_mod_six a)
    rw [hva_sum] at h1
    exact h1.trans hs_mod6
  have hcop6p : Nat.Coprime 6 p := by
    rw [Nat.coprime_comm]
    refine hp_prime.coprime_iff_not_dvd.mpr ?_
    intro hd
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd
    omega
  have hva_mod_6p : v ^ 3 + a ^ 3 ≡ M [MOD 6 * p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop6p).mp ⟨hva_mod_6, hva_mod_p⟩
  obtain ⟨m,hm⟩ := hva_mod_6p.dvd'
  have eq : M=v^3+a^3+6*p*m := by omega
  refine ⟨a,v,m,eq,?_,fun q hq => avoids_prime (hT q hq).1 (hT q hq).2 (mask q hq) hva_sum eq⟩
  by_contra! lt
  have h := Nat.mul_lt_mul_of_pos_left lt (show 0<6*p by omega)
  nlinarith only [h,hM_le_va,eq]

end QuarticWindow

namespace QuarticWindow
open Finset Real Chebyshev

private theorem theta_gap {x : ℕ} (hx : 10^12 ≤ x) :
    theta (2*x) + 3*log (5*x) < theta (5*x) := by
  have xx : (10:ℝ)^12 ≤ (x:ℝ) := by exact_mod_cast hx
  let z := √(√(5*(x:ℝ)))
  have hz : (1000:ℝ) ≤ z := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    norm_num
    have realbound : (1000000000000:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
    linarith only [realbound]
  have sq : z^2=√(5*(x:ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have fourth : z^4=5*(x:ℝ) := by
    calc z^4 = (z^2)^2 := by ring
         _ = _ := by rw [sq, Real.sq_sqrt (by positivity)]
  have lz : log z ≤ z := by linarith [Real.log_le_sub_one_of_pos (show 0<z by linarith)]
  have log5 : log (5*(x:ℝ)) ≤ 4*z := by
    rw [← fourth, Real.log_pow]; norm_num; linarith
  have log2upper := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have lognext : log (5*(x:ℝ)+1) ≤ 1+4*z := by
    have h := Real.log_le_log (show (0:ℝ)<5*x+1 by positivity)
      (show 5*(x:ℝ)+1 ≤ 2*(5*x) by linarith)
    rw [Real.log_mul (by norm_num) (by linarith : 5*(x:ℝ) ≠ 0)] at h
    linarith
  have err := mul_le_mul_of_nonneg_left log5 (show 0 ≤ 2*z^2 by positivity)
  have lo := Chebyshev.theta_ge (5*x)
  push_cast at lo
  rw [← sq] at lo
  have hi := Chebyshev.theta_le_log4_mul_x (show 0 ≤ 2*(x:ℝ) by positivity)
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at hi
  have log2low : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have main := mul_le_mul_of_nonneg_right log2low (Nat.cast_nonneg x : 0 ≤ (x:ℝ))
  have z3 : z ≤ z^3 := by nlinarith [mul_nonneg (show 0≤z-1 by linarith) (sq_nonneg z),sq_nonneg (z-1)]
  have z4 : 1000*z^3 ≤ z^4 := by nlinarith only [mul_nonneg (show 0≤z-1000 by linarith) (show 0≤z^3 by positivity)]
  norm_num at hi
  nlinarith only [main,lo,hi,err,lognext,log5,z3,z4,fourth,hz]

theorem four_primes {x : ℕ} (hx : 10^12 ≤ x) :
    4 ≤ (Nat.primesLE (5*x) \ Nat.primesLE (2*x)).card := by
  let S := Nat.primesLE (5*x) \ Nat.primesLE (2*x)
  have sub : Nat.primesLE (2*x) ⊆ Nat.primesLE (5*x) := by
    intro q hq
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨by omega,prime⟩
  have id := Finset.sum_sdiff sub (f:=fun q : ℕ => Real.log (q:ℝ))
  have cmp : (∑ q ∈ S, log (q:ℝ)) ≤ ∑ _q ∈ S, log (5*(x:ℝ)) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have h := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1
    apply Real.log_le_log (by exact_mod_cast h.2.pos)
    exact_mod_cast h.1
  simp only [Finset.sum_const,nsmul_eq_mul] at cmp
  change 4 ≤ S.card
  by_contra! h
  have card : (S.card:ℝ) ≤ 3 := by exact_mod_cast (show S.card ≤ 3 by omega)
  have poslog : 0 ≤ log (5*(x:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 5*x by omega))
  have gap := theta_gap hx
  have lo := theta_eq_sum_primesLE_log (2*x)
  have hi := theta_eq_sum_primesLE_log (5*x)
  push_cast at lo hi
  change (∑ q ∈ S, _) + _ = _ at id
  linarith [mul_le_mul_of_nonneg_right card poslog]

end QuarticWindow

namespace QuarticWindow
open Finset

def sieveThreshold (T : Finset ℕ) : ℕ :=
  800*(max (10^12) ((8000000*(6*∏ q ∈ T,q)+800)^2))^3

theorem global_seed (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ q%12=11)
    {n : ℕ} (hn : sieveThreshold T < n) :
    ∃ p a v m : ℕ, n=4*p^3+a^3+v^3+6*p*m ∧ m ≤ p^2 ∧ ∀ q ∈ T, ¬ q ∣ m := by
  classical
  let X := max (10^12) ((8000000*(6*∏ q ∈ T,q)+800)^2)
  change 800*X^3 < n at hn
  have hex : ∃ x : ℕ, n ≤ 800*x^3 := ⟨n,by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) n
    omega⟩
  let x := Nat.find hex
  have upper : n ≤ 800*x^3 := Nat.find_spec hex
  have xlarge : X < x := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have minx : 800*(x-1)^3 < n := by
    exact not_le.mp (Nat.find_min hex (show x-1<x by omega))
  have x12 : 10^12 ≤ x := le_trans (le_max_left ..) xlarge.le
  let S := Nat.primesLE (5*x) \ Nat.primesLE (2*x)
  have size : 4 ≤ S.card := four_primes x12
  have mem : ∀ q ∈ S, q.Prime ∧ 2*x<q ∧ q≤5*x := by
    intro q hq
    obtain ⟨h,nq⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hi,pr⟩ := Nat.mem_primesLE.mp h
    exact ⟨pr,lt_of_not_ge (fun le => nq (Nat.mem_primesLE.mpr ⟨le,pr⟩)),hi⟩
  obtain ⟨p,hp,nd⟩ : ∃ p ∈ S, ¬ p ∣ n := by
    by_contra! hall
    obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq size
    have divides := Finset.prod_primes_dvd n (fun q hq => (mem q (sub hq)).1.prime)
      (fun q hq => hall q (sub hq))
    have low : x^4 ≤ ∏ q ∈ U,q := by
      calc x^4 = ∏ _q ∈ U,x := by rw [Finset.prod_const,card]
           _ ≤ _ := Finset.prod_le_prod' fun q hq => by have := (mem q (sub hq)).2.1; omega
    have top := Nat.le_of_dvd (show 0<n by omega) divides
    have gt := Nat.mul_lt_mul_of_pos_right (show 800 < x by omega) (pow_pos (show 0<x by omega) 3)
    nlinarith only [gt,low,top,upper]
  obtain ⟨prime,pl,pu⟩ := mem p hp
  have near : 99*x ≤ 100*(x-1) := by omega
  have lower : 6*p^3 ≤ n := by
    have u := Nat.pow_le_pow_left pu 3
    have v := Nat.pow_le_pow_left near 3
    nlinarith only [minx,u,v]
  have high : n ≤ 100*p^3 := by
    have u := Nat.pow_le_pow_left pl.le 3
    nlinarith only [upper,u]
  let M := n-4*p^3
  have remEq : n=M+4*p^3 := by dsimp [M]; omega
  have ndM : ¬ p ∣ M := fun d => nd (remEq ▸ dvd_add d
    (dvd_mul_of_dvd_right (dvd_pow_self p (by decide)) 4))
  have pbig : (8000000*(6*∏ q ∈ T,q)+800)^2 ≤ p := le_trans
    (le_max_right (10^12) _) (show X ≤ p by omega)
  obtain ⟨a,v,m,eq,bound,clean⟩ := local_seed T hT prime pbig ndM (by omega) (by omega)
  exact ⟨p,a,v,m,by omega,bound,clean⟩

end QuarticWindow

theorem OMA.solution : OMA.R_oeis_a069137_R1_H2_R1.H1 := by
  intro T primes n large
  exact QuarticWindow.global_seed T primes large
