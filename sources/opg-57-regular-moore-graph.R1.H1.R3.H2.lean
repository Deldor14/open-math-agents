import OMAReductions.R_opg_57_regular_moore_graph_R1_H1_R3

/-!
The defect of a reciprocal lift. We implement the spectral argument in
the parent reduction (PR #289899). No short-cycle assumptions are used.
The kernel contains two eigenspaces and the zero-sum fibre constants.
The identity block then gives a concrete formula for the row coefficients.
-/
namespace MooreCompression
open Finset Matrix Module
open scoped Classical
noncomputable section

abbrev I := Fin 56
abbrev V := I × I
abbrev Family := I → I → I → I

variable (p : Family)
def Inv : Prop := ∀ i j a, i ≠ j → p j i (p i j a) = a
abbrev R (x y : V) := x.1 ≠ y.1 ∧ p x.1 y.1 x.2 = y.2
def A : Matrix V V ℚ := Matrix.of fun x y => if R p x y then 1 else 0
def K : Matrix V V ℚ := Matrix.of fun x y => if x.1 = y.1 then 0 else 1
def D : Matrix V V ℚ := Matrix.of fun x y =>
  if x.1 = y.1 then (if x.2 = y.2 then 1 else 0)
  else 1 - A p x y - ((univ.filter fun z => R p x z ∧ R p y z).card : ℚ)

def sumF (f : V → ℚ) (i : I) := ∑ a, f (i,a)
def liftF : (I → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun g x := g x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def total : (I → ℚ) →ₗ[ℚ] ℚ where
  toFun g := ∑ i, g i
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

lemma act (f : V → ℚ) (i a : I) :
    (A p *ᵥ f) (i,a) = ∑ j, if i = j then 0 else f (j,p i j a) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, A, Matrix.of_apply, R]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp [h, ite_mul]

lemma actK (f : V → ℚ) (x : V) :
    (K *ᵥ f) x = (∑ i, sumF f i) - sumF f x.1 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, K, Matrix.of_apply]
  conv_rhs => rw [← sum_erase_add _ _ (mem_univ x.1), add_sub_cancel_right]
  rw [← sum_erase_add _ _ (mem_univ x.1)]
  simp only [if_true, zero_mul, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro i hi
  simp [Ne.symm (mem_erase.mp hi).1, sumF]

variable {p} (hp : Inv p)
include hp
lemma swap {x y : V} (h : R p x y) : R p y x :=
  ⟨h.1.symm, by rw [← h.2, hp _ _ _ h.1]⟩

lemma actSum (f : V → ℚ) (i : I) :
    sumF (A p *ᵥ f) i = (∑ j, sumF f j) - sumF f i := by
  unfold sumF
  simp_rw [act]
  rw [sum_comm]
  conv_rhs => rw [← sum_erase_add _ _ (mem_univ i), add_sub_cancel_right]
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [if_true, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro j hj
  have h := Ne.symm (mem_erase.mp hj).1
  let e : I ≃ I := ⟨p i j, p j i, fun a => hp i j a h, fun a => hp j i a h.symm⟩
  simp only [if_neg h]
  exact Equiv.sum_comp e (fun b => f (j,b))

lemma square (x y : V) : (A p * A p) x y =
    ((univ.filter fun z => R p x z ∧ R p y z).card : ℚ) := by
  rw [Matrix.mul_apply, ← sum_boole]
  apply sum_congr rfl
  intro z _
  have s : R p z y ↔ R p y z := ⟨swap hp, swap hp⟩
  simp only [A, Matrix.of_apply, s]
  split_ifs <;> simp_all

set_option maxRecDepth 8192 in
lemma same (i a b : I) : (A p * A p) (i,a) (i,b) =
    if a = b then 55 else 0 := by
  rw [square hp]
  by_cases h : a = b
  · subst b
    simp only [if_true, and_self]
    have e : univ.filter (R p (i,a)) =
        (univ.erase i).image (fun j => (j,p i j a)) := by
      ext ⟨j,c⟩
      simp [R, ne_comm]
    rw [e, card_image_of_injective _ (fun j k he => congrArg Prod.fst he)]
    simp
  · rw [if_neg h]
    have e : (univ.filter fun z => R p (i,a) z ∧ R p (i,b) z) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨⟨ne,ha⟩,_,hb⟩ := (mem_filter.mp hz).2
      exact h ((hp i z.1 a ne).symm.trans ((congrArg (p z.1 i) (ha.trans hb.symm)).trans (hp i z.1 b ne)))
    simp [e]

set_option maxRecDepth 8192 in
lemma formula : D p = (56 : ℚ) • (1 : Matrix V V ℚ) + K - A p - A p * A p := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j
  · subst j
    simp only [D, Matrix.of_apply, if_true, Matrix.sub_apply, Matrix.add_apply, same hp,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq, K]
    by_cases h : a = b <;> norm_num [h, A, R]
  · simp only [D, Matrix.of_apply, if_neg h, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq, K, square hp]
    simp only [h, false_and, if_false, mul_zero, zero_add]

lemma coord (f : V → ℚ) (x : V) :
    (D p *ᵥ f) x = 56 * f x + ((∑ i, sumF f i) - sumF f x.1) -
      (A p *ᵥ f) x - (A p *ᵥ A p *ᵥ f) x := by
  rw [formula hp, sub_mulVec, sub_mulVec, add_mulVec, Matrix.smul_mulVec,
    one_mulVec, ← mulVec_mulVec]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, actK]

set_option maxRecDepth 8192 in
lemma vanish {r : ℚ} (r1 : r ≠ -1) (r2 : r ≠ 55) (poly : r^2 + r = 56)
    {f : V → ℚ} (hf : f ∈ End.eigenspace (A p).mulVecLin r) :
    sumF f = 0 ∧ f ∈ LinearMap.ker (D p).mulVecLin := by
  have E : A p *ᵥ f = r • f := End.mem_eigenspace_iff.mp hf
  have L (i : I) := actSum hp f i
  have G (i : I) : (r+1) * sumF f i = ∑ j, sumF f j := by
    have k := L i
    rw [E, show sumF (r • f) i = r * sumF f i by simp [sumF, mul_sum]] at k
    linarith
  have U := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => G i)
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at U
  have zero : ∑ i, sumF f i = 0 := by
    norm_num at U
    exact U.resolve_left (by intro h; apply r2; linarith)
  have S : sumF f = 0 := by
    ext i
    exact (mul_eq_zero.mp ((G i).trans zero)).resolve_left (by intro h; apply r1; linarith)
  refine ⟨S, LinearMap.mem_ker.mpr ?_⟩
  ext x
  rw [mulVecLin_apply, coord hp, zero, S, E, Matrix.mulVec_smul, E]
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination - f x * poly

omit hp in
lemma liftAction (g : I → ℚ) (hg : total g = 0) :
    A p *ᵥ liftF g = -liftF g := by
  ext ⟨i,a⟩
  rw [act]
  change (∑ j, if i = j then 0 else g j) = -g i
  change (∑ j, g j) = 0 at hg
  rw [← sum_erase_add _ _ (mem_univ i)] at hg ⊢
  simp only [if_true, add_zero]
  rw [← eq_neg_of_add_eq_zero_left hg]
  apply sum_congr rfl
  intro j hj
  rw [if_neg (Ne.symm (mem_erase.mp hj).1)]

omit hp in
lemma liftSum (g : I → ℚ) (i : I) : sumF (liftF g) i = 56*g i := by
  change (∑ _a : I, g i) = _
  simp

lemma liftKer (g : I → ℚ) (hg : total g = 0) :
    liftF g ∈ LinearMap.ker (D p).mulVecLin := by
  apply LinearMap.mem_ker.mpr
  ext x
  rw [mulVecLin_apply, coord hp, liftAction (p := p) g hg,
      Matrix.mulVec_neg, liftAction (p := p) g hg, neg_neg]
  simp only [liftSum, ← mul_sum, Pi.neg_apply, Pi.zero_apply]
  change (∑ j, g j) = 0 at hg
  rw [hg]
  change 56 * g x.1 + (56*0 - 56*g x.1) - -g x.1 - g x.1 = 0
  ring

omit hp in
lemma addDim {E : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    {U W : Submodule ℚ E} (h : Disjoint U W) :
    finrank ℚ ↥(U ⊔ W) = finrank ℚ U + finrank ℚ W := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [show U ⊓ W = ⊥ from disjoint_iff.mp h, finrank_bot, add_zero] at e
  exact e

lemma smallRank (spec : 3025 ≤ finrank ℚ (End.eigenspace (A p).mulVecLin 7) +
    finrank ℚ (End.eigenspace (A p).mulVecLin (-8))) :
    finrank ℚ (LinearMap.range (D p).mulVecLin) ≤ 56 := by
  let T : Module.End ℚ (V → ℚ) := (A p).mulVecLin
  let U := T.eigenspace 7
  let W := T.eigenspace (-8)
  let L : (↥(LinearMap.ker total)) →ₗ[ℚ] (V → ℚ) :=
    liftF.comp (LinearMap.ker total).subtype
  have Li : Function.Injective L := by
    intro g h e
    apply Subtype.ext
    ext i
    exact congrFun e (i,0)
  have Ldim : 55 ≤ finrank ℚ (LinearMap.range L) := by
    rw [LinearMap.finrank_range_of_inj Li]
    have eq := LinearMap.finrank_range_add_finrank_ker total
    have le := Submodule.finrank_le (LinearMap.range total)
    rw [Module.finrank_pi, Fintype.card_fin] at eq
    rw [Module.finrank_self] at le
    omega
  have dis : Disjoint U W := T.eigenspaces_iSupIndep.pairwiseDisjoint (by norm_num : (7:ℚ) ≠ -8)
  have good (f : V → ℚ) (hf : f ∈ U ⊔ W) :
      sumF f = 0 ∧ f ∈ LinearMap.ker (D p).mulVecLin := by
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨u1,u2⟩ := vanish hp (r := 7) (by norm_num) (by norm_num) (by norm_num) hu
    obtain ⟨w1,w2⟩ := vanish hp (r := -8) (by norm_num) (by norm_num) (by norm_num) hw
    refine ⟨?_, Submodule.add_mem _ u2 w2⟩
    ext i
    change (∑ a, (u (i,a) + w (i,a))) = 0
    rw [sum_add_distrib]
    change sumF u i + sumF w i = 0
    rw [u1,w1]; simp
  have dis' : Disjoint (U ⊔ W) (LinearMap.range L) := by
    rw [Submodule.disjoint_def]
    rintro f hf ⟨g,rfl⟩
    have z := (good _ hf).1
    ext ⟨i,a⟩
    have h : sumF (liftF g.val) i = 0 := congrFun z i
    rw [liftSum] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have sub : (U ⊔ W) ⊔ LinearMap.range L ≤ LinearMap.ker (D p).mulVecLin := by
    apply sup_le (fun f hf => (good f hf).2)
    rintro f ⟨g,rfl⟩
    exact liftKer hp g.val (LinearMap.mem_ker.mp g.property)
  have bound := Submodule.finrank_mono sub
  rw [addDim dis', addDim dis] at bound
  change 3025 ≤ finrank ℚ U + finrank ℚ W at spec
  have eq := LinearMap.finrank_range_add_finrank_ker (D p).mulVecLin
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at eq
  omega

def put : (I → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun g x := if x.1 = 0 then g x.2 else 0
  map_add' g h := by ext x; by_cases q : x.1 = 0 <;> simp [q]
  map_smul' a g := by ext x; by_cases q : x.1 = 0 <;> simp [q]

omit hp in
lemma slice (g : I → ℚ) (x : V) :
    (D p *ᵥ put g) x = ∑ c, D p x (0,c) * g c := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [sum_eq_single (0 : I)]
  · simp [put]
  · intro j _ hj
    simp [put, hj]
  · simp

omit hp in
set_option maxRecDepth 8192 in
lemma retract (g : I → ℚ) (i : I) : (D p *ᵥ put g) (0,i) = g i := by
  rw [slice]
  simp [D, ite_mul]

set_option maxRecDepth 8192 in
lemma reconstruct (spec : 3025 ≤ finrank ℚ (End.eigenspace (A p).mulVecLin 7) +
    finrank ℚ (End.eigenspace (A p).mulVecLin (-8))) (x : V) :
    ∃ w : I → ℚ, ∀ y, D p x y = ∑ c, w c * D p (0,c) y := by
  let L := (D p).mulVecLin.comp put
  have Li : Function.Injective L := by
    intro g h e
    ext i
    exact (retract (p := p) g i).symm.trans ((congrFun e (0,i)).trans (retract (p := p) h i))
  have sub : LinearMap.range L ≤ LinearMap.range (D p).mulVecLin := by
    rintro z ⟨g,rfl⟩
    exact ⟨put g,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    rw [LinearMap.finrank_range_of_inj Li, Module.finrank_pi, Fintype.card_fin]
    exact smallRank hp spec)
  refine ⟨fun c => D p x (0,c), fun y => ?_⟩
  have hy : (D p).col y ∈ LinearMap.range L := by
    rw [eq]
    exact ⟨Pi.single y 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  obtain ⟨g,hg⟩ := hy
  have eg (i : I) : D p (0,i) y = g i :=
    (congrFun hg (0,i)).symm.trans (retract (p := p) g i)
  simp_rw [eg]
  exact (congrFun hg x).symm.trans (slice (p := p) g x)

end
end MooreCompression

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_opg_57_regular_moore_graph_R1_H1_R3.H2 := by
  intro p hp R A m D h x
  exact MooreCompression.reconstruct (p := p) hp h x
