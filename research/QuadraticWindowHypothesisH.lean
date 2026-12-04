import OMAStatements.S_mo_388795
import FormalConjecturesForMathlib.Algebra.Polynomial.Basic

-- The first exceptional width of MathOverflow 388795 has an admissible 15-tuple.
namespace QuadraticWindowLocal
open Polynomial

def offsets : Finset ℕ := {0,1,4,9,13,16,21,24,25,28,33,36,40,45,49}

def value (n : ℕ) := (n^2-n+4)/2

def Q (j t : ℕ) := 520200*t^2 + (372810+1020*j)*t + value (366+j)

theorem progression (j t : ℕ) : value (366+j+1020*t)=Q j t := by
  have sub (n : ℕ) (h : 0<n) : n^2-n+n=n^2 := Nat.sub_add_cancel (by nlinarith [Nat.mul_le_mul_left n h])
  have big := sub (366+j+1020*t) (by omega)
  have small := sub (366+j) (by omega)
  have e : (366+j+1020*t)^2-(366+j+1020*t)+4 =
      (366+j)^2-(366+j)+4+(520200*t^2+(372810+1020*j)*t)*2 := by nlinarith only [big,small]
  unfold Q value
  rw [e,Nat.add_mul_div_right _ _ (by decide : 0<2)]
  omega

private noncomputable def poly (p j : ℕ) : (ZMod p)[X] :=
  C (520200 : ZMod p)*X^2 + C ((372810+1020*j:ℕ):ZMod p)*X + C ((value (366+j):ℕ):ZMod p)

private theorem evaluate (p j t : ℕ) : (poly p j).eval (t:ZMod p) = (Q j t:ZMod p) := by
  simp [poly,Q]

/-- No prime is a fixed divisor of the product of the fifteen quadratics. -/
theorem each_prime (p : ℕ) (hp : p.Prime) : ∃ t : ℕ, ∀ j ∈ offsets, ¬p ∣ Q j t := by
  by_cases small : p≤30
  · have cert : ∀ a : Fin 31, a.val.Prime → ∀ j∈offsets, ¬a.val ∣ Q j 26 := by decide +kernel
    exact ⟨26,cert ⟨p,by omega⟩ hp⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have coeff : (520200 : ZMod p) ≠ 0 := by
    change ((520200:ℕ):ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro dvd
    have mem := (Nat.mem_primeFactors_of_ne_zero (by decide : 520200 ≠ 0)).mpr ⟨hp,dvd⟩
    rw [show (520200:ℕ).primeFactors = {2,3,5,17} by decide +kernel] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have nz (j : ℕ) : poly p j ≠ 0 := by
    intro eq
    have h := congrArg (fun f : (ZMod p)[X] => f.coeff 2) eq
    apply coeff
    simpa [poly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C] using h
  let w := ∏ j∈offsets, poly p j
  have wn : w ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => nz j)
  have wd : w.natDegree ≤ 30 := by
    calc w.natDegree ≤ ∑ j∈offsets, (poly p j).natDegree := Polynomial.natDegree_prod_le offsets (poly p)
         _ ≤ ∑ _j∈offsets, 2 := by
           apply Finset.sum_le_sum
           intro j _
           unfold poly
           compute_degree
         _ = 30 := by decide +kernel
  obtain ⟨r,rr⟩ : ∃ r : ZMod p, w.eval r ≠ 0 := by
    by_contra! h
    apply wn
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero w Function.injective_id
    · exact h
    · simpa only [ZMod.card] using (show w.natDegree < p by omega)
  refine ⟨r.val,?_⟩
  intro j hj dvd
  apply rr
  change (∏ i∈offsets,poly p i).eval r=0
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero hj
  have h := evaluate p j r.val
  rw [ZMod.natCast_zmod_val] at h
  exact h.trans ((ZMod.natCast_eq_zero_iff _ _).mpr dvd)

/-- Every finite sieve admits arbitrarily large translates on which all fifteen
values are coprime to its modulus at the same time. -/
theorem escapes (M bound : ℕ) (hM : 0<M) : ∃ t : ℕ, bound≤t ∧
    ∀ j∈offsets, (value (366+j+1020*t)).Coprime M := by
  classical
  let a (p : ℕ) := if hp:p.Prime then Classical.choose (each_prime p hp) else 0
  let s := M.primeFactors
  have prime {p : ℕ} (h : p∈s) : p.Prime := Nat.prime_of_mem_primeFactors h
  let K := Nat.chineseRemainderOfFinset a id s (fun p h => (prime h).ne_zero)
    (by intro i hi j hj neq;exact (Nat.coprime_primes (prime hi) (prime hj)).mpr neq)
  let t := K.val+M*bound
  refine ⟨t,by dsimp [t]; nlinarith [Nat.mul_le_mul_right bound hM],?_⟩
  intro j hj
  apply Nat.coprime_of_dvd
  intro p hp div dm
  have pm : p∈s := (Nat.mem_primeFactors_of_ne_zero hM.ne').mpr ⟨hp,dm⟩
  have cm : t ≡ a p [MOD p] := by
    have H := K.property p pm
    have z : M*bound ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dm _)
    simpa [t] using H.add z
  have cq : Q j t ≡ Q j (a p) [MOD p] :=
    (((cm.pow 2).mul_left 520200).add (cm.mul_left (372810+1020*j))).add_right _
  have avoid : ¬p ∣ Q j (a p) := by simpa [a,hp] using (Classical.choose_spec (each_prime p hp) j hj)
  rw [progression] at div
  exact avoid ((cq.dvd_iff (dvd_refl _)).mp div)

/-- A single simultaneous prime specialization of the fifteen forms suffices to refute H1. -/
theorem prime_specialization_refutes (t : ℕ) (pr : ∀ j∈offsets, (Q j t).Prime) :
    OMA.S_mo_388795.C 1 50 < OMA.S_mo_388795.C (366+1020*t) (415+1020*t) := by
  let b := 365+1020*t
  have cnt : OMA.S_mo_388795.C 1 50=14 := by decide +kernel
  let emb : ℕ ↪ ℕ := ⟨fun j => 366+j+1020*t,by intro i j eq;dsimp at eq;omega⟩
  have sub : offsets.map emb ⊆ (Finset.Icc (b+1) (b+50)).filter
      (fun x => ((x^2-x+4)/2).Prime) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have jmax : j<50 := (show ∀ j∈offsets, j<50 by decide +kernel) j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · change b+1≤366+j+1020*t;dsimp [b];omega
    · change 366+j+1020*t≤b+50;dsimp [b];omega
    · change (value (366+j+1020*t)).Prime
      rw [progression];exact pr j hj
  have cnt2 := Finset.card_le_card sub
  rw [Finset.card_map,show offsets.card=15 by decide] at cnt2
  rw [cnt]
  rw [show 366+1020*t=b+1 by dsimp [b];omega,show 415+1020*t=b+50 by dsimp [b];omega]
  unfold OMA.S_mo_388795.C
  omega

/-- The project integer values have these rational quadratic polynomials. -/
noncomputable def rationalForm (j : ℕ) : ℚ[X] :=
  C (520200:ℚ)*X^2 + C ((372810+1020*j:ℕ):ℚ)*X + C ((value (366+j):ℕ):ℚ)

theorem rational_values (j t : ℕ) : (rationalForm j).eval (t:ℚ) = (Q j t:ℚ) := by
  simp [rationalForm,Q]

theorem irreducible_forms (j : ℕ) (hj : j∈offsets) : Irreducible (rationalForm j) := by
  let f := rationalForm j
  have deg : f.natDegree=2 := by dsimp [f,rationalForm];compute_degree!
  have nz : f≠0 := by intro h;simp [h] at deg
  have deg' : f.degree=2 := by rw [Polynomial.degree_eq_natDegree nz,deg];rfl
  have no_unit : ¬IsUnit f := by rw [Polynomial.isUnit_iff_degree_eq_zero,deg'];decide
  have discr (x : ℚ) : 0 < f.eval x := by
    have check : ∀ i∈offsets, (731+2*i)^2+15 = 8*value (366+i) := by decide +kernel
    have exactc : (731+2*(j:ℚ))^2+15=8*(value (366+j):ℚ) := by exact_mod_cast check j hj
    simp [f,rationalForm]
    nlinarith only [exactc,sq_nonneg (731+2*(j:ℚ)+2040*x)]
  apply (Polynomial.irreducible_iff_degree_lt f nz no_unit).mpr
  intro g bound dvd
  have gn : g≠0 := by rintro rfl;exact nz (zero_dvd_iff.mp dvd)
  have gle : g.natDegree≤1 := by
    rw [Polynomial.degree_eq_natDegree gn,deg] at bound
    exact_mod_cast bound
  by_cases zero : g.natDegree=0
  · rw [Polynomial.isUnit_iff_degree_eq_zero,Polynomial.degree_eq_natDegree gn,zero];rfl
  have one : g.degree=1 := by rw [Polynomial.degree_eq_natDegree gn,show g.natDegree=1 by omega];rfl
  obtain ⟨x,root⟩ := Polynomial.exists_root_of_degree_eq_one one
  obtain ⟨b,e⟩ := dvd
  have h : f.eval x=0 := by rw [e,Polynomial.eval_mul,root,zero_mul]
  exact False.elim ((discr x).ne' h)



noncomputable def intForm (j : ℕ) : ℤ[X] := C (520200:ℤ)*X^2 + C ((372810+1020*j:ℕ):ℤ)*X + C ((value (366+j):ℕ):ℤ)

private theorem int_values (j t : ℕ) : (intForm j).eval (t:ℤ)=(Q j t:ℤ) := by simp [intForm,Q]

private theorem primitive (j : ℕ) (hj : j∈offsets) : (intForm j).IsPrimitive := by
  intro d hd
  have K := (Polynomial.C_dvd_iff_dvd_coeff d (intForm j)).mp hd
  have da : d ∣ (520200:ℤ) := by simpa [intForm,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C] using K 2
  have dc : d ∣ ((value (366+j):ℕ):ℤ) := by simpa [intForm,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C] using K 0
  have gcd1 := (show ∀ j∈offsets, Nat.gcd 520200 (value (366+j))=1 by decide +kernel) j hj
  have bez := Nat.gcd_eq_gcd_ab 520200 (value (366+j))
  rw [gcd1,Nat.cast_one] at bez
  apply isUnit_of_dvd_one
  rw [bez]
  exact dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left dc _)

private theorem int_irr (j : ℕ) (hj : j∈offsets) : Irreducible (intForm j) := by
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (primitive j hj)).mpr
  have eq : (intForm j).map (Int.castRingHom ℚ) = rationalForm j := by
    simp only [intForm,rationalForm,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat]
  rw [eq]
  exact irreducible_forms j hj

/-- The proposition in FormalConjectures/Wikipedia/Schinzel. -/
def HypothesisH : Prop := ∀ fs : Finset ℤ[X], (∀ f∈fs, BunyakovskyCondition f) →
  SchinzelCondition fs → Infinite {n : ℕ | ∀ f∈fs, (f.eval (n:ℤ)).natAbs.Prime}

/-- Under Hypothesis H, infinitely many distinct width-50 windows exceed the initial count. -/
theorem infinitely_many_counterexamples (H : HypothesisH) :
    {t : ℕ | OMA.S_mo_388795.C 1 50 < OMA.S_mo_388795.C (366+1020*t) (415+1020*t)}.Infinite := by
  classical
  let s := offsets.image intForm
  have infinitude := H s (by
    intro f hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
    have deg : (intForm j).natDegree=2 := by unfold intForm; compute_degree!
    have lc : (intForm j).leadingCoeff=520200 := by
      rw [Polynomial.leadingCoeff,deg]
      simp [intForm,Polynomial.coeff_add,Polynomial.coeff_X_pow]
    have irr := int_irr j hj
    refine ⟨?_,irr,by omega⟩
    rw [Polynomial.degree_eq_natDegree irr.ne_zero,deg]
    decide) (by
    intro p hp
    obtain ⟨t,all⟩ := each_prime p hp
    refine ⟨t,?_⟩
    intro f hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
    rw [int_values]
    exact_mod_cast all j hj)
  apply (Set.infinite_coe_iff.mp infinitude).mono
  intro t ht
  apply prime_specialization_refutes t
  intro j hj
  have h := ht (intForm j) (Finset.mem_image_of_mem intForm hj)
  simpa [int_values] using h

/-- The project's original conjecture and Schinzel's Hypothesis H cannot both hold. -/
theorem incompatible (H : HypothesisH) : ¬ (∀ a b : ℕ, 1≤a → a<b →
    OMA.S_mo_388795.C a b ≤ OMA.S_mo_388795.C 1 (b-a+1)) := by
  obtain ⟨t,ht⟩ := (infinitely_many_counterexamples H).nonempty
  intro compare
  have ub := compare (366+1020*t) (415+1020*t) (by omega) (by omega)
  rw [show 415+1020*t-(366+1020*t)+1=50 by omega] at ub
  exact (show OMA.S_mo_388795.C 1 50 < OMA.S_mo_388795.C (366+1020*t) (415+1020*t) from ht).not_ge ub

#print axioms infinitely_many_counterexamples
#print axioms incompatible
end QuadraticWindowLocal
