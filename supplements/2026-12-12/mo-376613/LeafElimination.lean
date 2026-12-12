import Hits
import Guard

/-!
Weighted leaf elimination for MO 376613. Credit: @Deldor14.
The evaluation problem is isolated in @NickBrah's desk note 1511387 and
the H2 of branch oma/batch-tree-colourings-376613. Related randomized method
using the power sum basis: S. Heil and C. Ji (2019), arXiv:1801.07363.
Here the state is indexed directly by the colour of the attachment vertex.
-/

namespace LeafDP
open OMA.S_mo_376613 Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} {k : ℕ}

lemma proper_leaf (G : SimpleGraph V) (v : V) (u : {x // x ≠ v})
    (h : ∀ x, G.Adj v x ↔ x = u.val) (c : V → Fin k) :
    Proper G c ↔ Proper (Smaller G v) (fun x => c x.val) ∧ c v ≠ c u.val := by
  constructor
  · intro hc
    exact ⟨fun x y hxy => hc x.val y.val hxy, hc v u.val ((h u.val).mpr rfl)⟩
  rintro ⟨hc, hn⟩ x y hxy
  by_cases hx : x = v
  · subst x
    rw [(h y).mp hxy]
    exact hn
  by_cases hy : y = v
  · subst y
    rw [(h x).mp hxy.symm]
    exact hn.symm
  exact hc ⟨x,hx⟩ ⟨y,hy⟩ hxy

variable [Fintype V]

lemma row_update (w : V → Fin k → ℕ) (v : V) (u : {x // x ≠ v})
    (d : {x // x ≠ v} → Fin k) :
    (∏ x, update w v u x (d x)) =
    ((∑ i, w v i) - w v (d u)) * ∏ x, w x.val (d x) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ u,
    Fintype.prod_eq_mul_prod_subtype_ne (fun x => w x.val (d x)) u]
  simp only [update, if_true, merge]
  have e : (∏ x : {x // x ≠ u}, (if x.val = u then merge (w v) (w u.val)
      else w x.val.val) (d x.val)) = ∏ x : {x // x ≠ u}, w x.val.val (d x.val) := by
    exact prod_congr rfl fun x _ => by rw [if_neg x.property]
  rw [e]
  ac_rfl

theorem eliminate : elimination := by
  intro V inst k G w v u h
  let R := {x : V // x ≠ v}
  let f := fun (i : Fin k) (d : R → Fin k) =>
    if Proper (Smaller G v) d ∧ i ≠ d u then w v i * ∏ x : R, w x.val (d x) else 0
  unfold partition
  calc
    _ = ∑ p : Fin k × (R → Fin k), f p.1 p.2 := by
      refine Fintype.sum_equiv (Equiv.funSplitAt v (Fin k)) _ _ ?_
      intro c
      rw [proper_leaf G v u h c, Fintype.prod_eq_mul_prod_subtype_ne _ v]
      simp only [f, Equiv.funSplitAt, Equiv.piSplitAt, Equiv.coe_fn_mk]
      congr 1
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr (by ext; simp) ?_
      intro d _
      by_cases hd : Proper (Smaller G v) d
      · simp only [f, hd, true_and, if_true]
        rw [row_update]
        rw [← sum_filter, ← Finset.sum_mul]
        have e : univ.filter (fun i => i ≠ d u) = univ.erase (d u) := by ext; simp
        rw [e, ← Finset.sum_erase_add _ (w v) (mem_univ (d u)), Nat.add_sub_cancel]
      · simp [f, hd]

end
end LeafDP


namespace LeafDP
open OMA.S_mo_376613 Finset SimpleGraph
open scoped Classical
noncomputable section

lemma compile_aux (step : elimination) (n : ℕ) :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.IsTree → Fintype.card V ≤ n →
      ∀ a : V → Plan, ∃ p : Plan, p.size = ∑ x, (a x).size ∧
        ∀ k (z : Fin k → ℕ), p.total z = partition G (fun x => (a x).row z) := by
  induction n with
  | zero =>
    intro V inst G h hcard
    have : Nonempty V := h.connected.nonempty
    have := Fintype.card_pos (α := V)
    omega
  | succ n ih =>
    intro V inst G h hcard a
    have : Nonempty V := h.connected.nonempty
    rcases subsingleton_or_nontrivial V with hs | hn
    · let _ : Unique V := ⟨⟨Classical.arbitrary V⟩, fun _ => Subsingleton.elim _ _⟩
      refine ⟨a default, by simp, ?_⟩
      intro k z
      unfold Plan.total partition
      symm
      refine Fintype.sum_equiv (Equiv.funUnique V (Fin k)) _ _ ?_
      intro c
      have hc : Proper G c := fun x y hxy => False.elim (hxy.ne (Subsingleton.elim _ _))
      rw [if_pos hc, Fintype.prod_unique]
      rfl
    obtain ⟨v,hv⟩ := h.exists_vert_degree_one_of_nontrivial
    obtain ⟨y,hy,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let u : {x // x ≠ v} := ⟨y, hy.ne.symm⟩
    have hadj : ∀ x, G.Adj v x ↔ x = u.val := by
      intro x
      exact ⟨hu x, fun he => he.symm ▸ hy⟩
    let a' : {x // x ≠ v} → Plan := fun x =>
      if x = u then Plan.graft (a v) (a u.val) else a x.val
    have ht : (Smaller G v).IsTree :=
      ⟨h.connected.induce_compl_singleton_of_degree_eq_one hv, h.isAcyclic.induce _⟩
    have hlt : Fintype.card {x // x ≠ v} < Fintype.card V :=
      Fintype.card_subtype_lt (x := v) (by simp)
    obtain ⟨p,hp,he⟩ := ih (Smaller G v) ht (by omega) a'
    refine ⟨p, ?_, ?_⟩
    · rw [hp, Fintype.sum_eq_add_sum_subtype_ne _ v]
      have eq : ∀ x : {x // x ≠ v}, (a' x).size =
          (if u = x then (a v).size else 0) + (a x.val).size := by
        intro x
        by_cases hx : x = u
        · subst x; simp [a', Plan.size]
        · simp [a', hx, Ne.symm hx]
      simp_rw [eq]
      simp [sum_add_distrib]
    · intro k z
      rw [he, step G _ v u hadj]
      congr 1
      funext x
      by_cases hx : x = u
      · subst x; simp [a', update, Plan.row]
      · simp [a', update, hx]

theorem compile_trees (step : elimination) : compile := by
  intro T
  obtain ⟨p, hp, he⟩ := compile_aux step T.n T.graph T.isTree (by simp) (fun _ => Plan.input)
  refine ⟨p, by simpa [Plan.size] using hp, ?_⟩
  intro k z
  rw [he]
  simp only [partition, Plan.row, chromaticIn, map_sum, map_prod, MvPolynomial.eval_X,
    sum_filter, Proper, apply_ite (MvPolynomial.eval z), map_zero]
  refine sum_congr (by ext; simp) ?_
  intro c _
  split
  · exact if_pos (by assumption)
  · exact if_neg (by assumption)

end
end LeafDP


namespace LeafDP
open Finset
noncomputable section
namespace Plan

lemma size_pos (p : Plan) : 0 < p.size := by
  induction p with
  | input => simp [size]
  | graft a b ha hb => simp only [size]; omega

lemma sum_cost (k : ℕ) (p : Plan) : p.ops k + k + 2*k = 3*k*p.size := by
  induction p with
  | input => simp [ops, size]; omega
  | graft a b ha hb => rw [ops, size, mul_add]; omega

lemma total_le_peak {k : ℕ} (z : Fin k → ℕ) (p : Plan) : p.total z ≤ p.peak z := by
  cases p with
  | input => simp [total, peak, row]
  | graft a b => rw [peak]; exact le_max_right _ _

lemma total_graft {k : ℕ} (z : Fin k → ℕ) (a b : Plan) :
    (graft a b).total z ≤ a.total z * b.total z := by
  simp only [total, row, merge]
  rw [mul_comm, Finset.sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)

lemma power_mono {n i j : ℕ} (hi : 0 < i) (h : i ≤ j) : n^i ≤ n^j := by
  by_cases hn : n = 0
  · rw [hn, zero_pow hi.ne']
    exact Nat.zero_le _
  exact Nat.pow_le_pow_right (by omega) h

lemma peak_bound {k : ℕ} (z : Fin k → ℕ) (p : Plan) :
    p.peak z ≤ (∑ i, z i)^p.size := by
  induction p with
  | input => simp [peak, size]
  | graft a b ha hb =>
    rw [size, peak]
    refine max_le (max_le (ha.trans (power_mono a.size_pos (by omega)))
      (hb.trans (power_mono b.size_pos (by omega)))) ?_
    rw [pow_add]
    exact (total_graft z a b).trans (Nat.mul_le_mul
      ((total_le_peak z a).trans ha) ((total_le_peak z b).trans hb))
end Plan

theorem cost_bound : complexity := by
  intro p k z
  exact ⟨p.sum_cost k, p.peak_bound z⟩

theorem bit_bound : bits := by
  intro p k b d z hk hz
  have h : (∑ i, z i) ≤ 2^(d+b) := by
    calc
      _ ≤ ∑ _ : Fin k, 2^b := sum_le_sum fun i _ => hz i
      _ = k * 2^b := by simp
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ hk
  rw [pow_mul]
  exact (p.peak_bound z).trans (Nat.pow_le_pow_left h _)

end
end LeafDP

namespace LeafDP
open OMA.S_mo_376613 Finset
open scoped Classical
noncomputable section

namespace Plan
def code : Plan → List Bool
  | input => [false]
  | graft a b => true :: (a.code ++ b.code)

lemma code_length (p : Plan) : p.code.length + 1 = 2 * p.size := by
  induction p with
  | input => decide
  | graft a b ha hb => simp only [code, List.length_cons, List.length_append, size]; omega

lemma code_prefix (p q : Plan) (l r : List Bool) :
    p.code ++ l = q.code ++ r → p = q ∧ l = r := by
  induction p generalizing q l r with
  | input => cases q <;> simp [code]
  | graft a b ha hb =>
    cases q with
    | input => simp [code]
    | graft c d =>
      simp only [code, List.cons_append, List.append_assoc, List.cons.injEq, true_and]
      intro h
      obtain ⟨rfl,h'⟩ := ha c _ _ h
      obtain ⟨rfl,rfl⟩ := hb d _ _ h'
      exact ⟨rfl,rfl⟩

def packed (n : ℕ) (p : {p : Plan // p.size ≤ n}) : List.Vector Bool (2*n) :=
  ⟨p.val.code ++ List.replicate (2*n - p.val.code.length) false, by
    rw [List.length_append, List.length_replicate]
    have := p.val.code_length
    have := p.property
    omega⟩

lemma packed_injective (n : ℕ) : Function.Injective (packed n) := by
  intro p q e
  apply Subtype.ext
  exact (code_prefix p.val q.val (List.replicate (2*n - p.val.code.length) false) (List.replicate (2*n - q.val.code.length) false) (congrArg Subtype.val e)).1
end Plan

lemma halve {X Y : Type} (S : Finset X) (hS : 0 < S.card) (B : Finset Y)
    (miss : X → Y → Prop)
    (h : ∀ y ∈ B, 2 * (S.filter fun x => miss x y).card ≤ S.card) :
    ∃ x ∈ S, 2 * (B.filter (miss x)).card ≤ B.card := by
  by_contra! hbad
  have contra : S.card * B.card < S.card * B.card := calc
    _ = ∑ _x ∈ S, B.card := by simp
    _ < ∑ x ∈ S, 2 * (B.filter (miss x)).card :=
      sum_lt_sum_of_nonempty (card_pos.mp hS) hbad
    _ = ∑ y ∈ B, 2 * (S.filter fun x => miss x y).card := by
      simp only [Finset.card_filter, Finset.mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _y ∈ B, S.card := sum_le_sum h
    _ = _ := by simp [Nat.mul_comm]
  exact lt_irrefl _ contra

lemma hit {X Y : Type} (S : Finset X) (hS : 0 < S.card) (miss : X → Y → Prop)
    (m : ℕ) (B : Finset Y) (hb : B.card < 2^m)
    (h : ∀ y ∈ B, 2 * (S.filter fun x => miss x y).card ≤ S.card) :
    ∃ Z : List X, Z.length ≤ m ∧ (∀ x ∈ Z, x ∈ S) ∧
      ∀ y ∈ B, ∃ x ∈ Z, ¬ miss x y := by
  induction m generalizing B with
  | zero =>
    have : B = ∅ := card_eq_zero.mp (by simpa using hb)
    subst B
    exact ⟨[], by simp⟩
  | succ m ih =>
    obtain ⟨x,hx,hb'⟩ := halve S hS B miss h
    rw [pow_succ] at hb
    obtain ⟨Z,hZ,hs,hz⟩ := ih (B.filter (miss x)) (by omega)
      (fun y hy => h y (mem_filter.mp hy).1)
    refine ⟨x :: Z, by simpa using hZ, ?_, ?_⟩
    · simpa using And.intro hx hs
    intro y hy
    by_cases hxy : miss x y
    · obtain ⟨z,hz',hn⟩ := hz y (mem_filter.mpr ⟨hy,hxy⟩)
      exact ⟨z,List.mem_cons_of_mem _ hz',hn⟩
    · exact ⟨x,by simp,hxy⟩

end
end LeafDP

namespace LeafDP
open OMA.S_mo_376613 Finset MvPolynomial
open scoped Classical NNRat
noncomputable section

def box (n k : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun _ => Icc 0 (n*2 : ℤ))

def asNat {k : ℕ} (x : Fin k → ℤ) (i : Fin k) := (x i).toNat

lemma box_card (n k : ℕ) : (box n k).card = (2*n+1)^k := by
  simp [box, Int.card_Icc]
  congr 1
  omega

lemma in_box {n k : ℕ} {x : Fin k → ℤ} (hx : x ∈ box n k) (i : Fin k) :
    0 ≤ x i ∧ asNat x i ≤ 2*n := by
  have := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  unfold asNat
  omega

lemma collision {n k : ℕ} (P : MvPolynomial (Fin k) ℤ) (hp : P ≠ 0)
    (hd : P.totalDegree ≤ n) :
    2 * ((box n k).filter (fun x => eval x P = 0)).card ≤ (box n k).card := by
  let S := Icc 0 (n*2 : ℤ)
  have hc : S.card = 2*n+1 := by simp [S, Int.card_Icc]; omega
  have h := schwartz_zippel_totalDegree hp S
  change (((box n k).filter (fun x => eval x P = 0)).card : ℚ≥0) / (S.card : ℚ≥0)^k ≤
    (P.totalDegree : ℚ≥0) / S.card at h
  rw [hc] at h
  have hh : (P.totalDegree : ℚ≥0) / ↑(2*n+1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (show P.totalDegree * 2 ≤ 2*n+1 by omega)
  have he := (div_le_div_iff₀ (by positivity) (by positivity)).mp (h.trans hh)
  rw [one_mul, mul_comm] at he
  rw [box_card]
  exact_mod_cast he

/-- The product degree argument follows @NickBrah's degree_bound. -/
lemma degree (T : FiniteTree) (k : ℕ) :
    (MvPolynomial.map (Nat.castRingHom ℤ) (chromaticIn T k)).totalDegree ≤ T.n := by
  unfold totalDegree
  rw [support_map_of_injective _ (show Function.Injective (Nat.castRingHom ℤ) from Int.ofNat_injective)]
  unfold chromaticIn
  apply totalDegree_finsetSum_le
  intro c _
  exact (totalDegree_finsetProd _ _).trans (by simp)

lemma compare {n k : ℕ} (A B : FiniteTree) (ha : A.n ≤ n) (hb : B.n ≤ n)
    (hne : chromaticIn A k ≠ chromaticIn B k) :
    2 * ((box n k).filter (fun x => eval (asNat x) (chromaticIn A k) =
        eval (asNat x) (chromaticIn B k))).card ≤ (box n k).card := by
  let q := Nat.castRingHom ℤ
  let P := MvPolynomial.map q (chromaticIn A k) - MvPolynomial.map q (chromaticIn B k)
  have hp : P ≠ 0 := sub_ne_zero.mpr (fun e => hne (MvPolynomial.map_injective q
    (show Function.Injective q from Int.ofNat_injective) e))
  have hd : P.totalDegree ≤ n := (totalDegree_sub _ _).trans
    (max_le ((degree A k).trans ha) ((degree B k).trans hb))
  refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) (collision P hp hd)
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx, ?_⟩
  have hq : q ∘ asNat x = x := funext fun i => Int.toNat_of_nonneg (in_box hx i).1
  unfold P
  rw [map_sub, sub_eq_zero]
  simpa only [map_eval, hq] using congrArg q he
end
end LeafDP

namespace LeafDP
open OMA.S_mo_376613 Finset MvPolynomial
open scoped Classical
noncomputable section

def Realizes (k : ℕ) (p : Plan) (A : FiniteTree) : Prop :=
  ∀ z : Fin k → ℕ, p.total z = eval z (chromaticIn A k)

theorem universal_probes (build : compile) : probes := by
  intro n k
  let D := {p : Plan // p.size ≤ n}
  let _ : Fintype D := Fintype.ofInjective (Plan.packed n) (Plan.packed_injective n)
  have hc : Fintype.card D ≤ 2^(2*n) := by
    simpa using Fintype.card_le_of_injective (Plan.packed n) (Plan.packed_injective n)
  let B : Finset (D × D) := univ.filter fun ij =>
    ∃ A B : FiniteTree, A.n ≤ n ∧ B.n ≤ n ∧ Realizes k ij.1.val A ∧ Realizes k ij.2.val B ∧
      chromaticIn A k ≠ chromaticIn B k
  let miss := fun (x : Fin k → ℤ) (ij : D × D) =>
    ij.1.val.total (asNat x) = ij.2.val.total (asNat x)
  have hb : B.card < 2^(4*n+1) := by
    calc
      _ ≤ Fintype.card (D × D) := card_le_univ B
      _ ≤ 2^(2*n) * 2^(2*n) := by rw [Fintype.card_prod]; exact Nat.mul_le_mul hc hc
      _ = 2^(4*n) := by rw [← pow_add]; congr 1; omega
      _ < _ := by rw [pow_succ]; have : 0 < 2^(4*n) := by positivity
                  omega
  have hh : ∀ ij ∈ B, 2 * ((box n k).filter (fun x => miss x ij)).card ≤ (box n k).card := by
    intro ij hij
    obtain ⟨A,C,ha,hc',e,f,hne⟩ := (mem_filter.mp hij).2
    unfold Realizes at e f
    simp only [miss, e, f]
    exact compare A C ha hc' hne
  have hpos : 0 < (box n k).card := by rw [box_card]; positivity
  obtain ⟨Z,hZ,hbox,hitZ⟩ := hit _ hpos miss (4*n+1) B hb (by
    intro y hy
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) (hh y hy)
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact hx)
  refine ⟨Z.map asNat, by simpa using hZ, ?_, ?_⟩
  · intro z hz i
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (in_box (hbox x hx) i).2
  intro A C ha hc' heq
  obtain ⟨p,hp,ep⟩ := build A
  obtain ⟨q,hq,eq⟩ := build C
  let ij : D × D := (⟨p,hp.trans_le ha⟩,⟨q,hq.trans_le hc'⟩)
  by_contra hne
  have hij : ij ∈ B := mem_filter.mpr
    ⟨mem_univ _, A, C, ha, hc', ep k, eq k, hne⟩
  obtain ⟨x,hx,hmiss⟩ := hitZ ij hij
  apply hmiss
  change p.total (asNat x) = q.total (asNat x)
  rw [ep,eq]
  exact heq _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

end
end LeafDP

theorem LeafDP.tree_plan : LeafDP.compile := LeafDP.compile_trees LeafDP.eliminate

theorem LeafDP.small_probes : LeafDP.probes := LeafDP.universal_probes LeafDP.tree_plan

#oma_guard proof LeafDP.small_probes LeafDP.probes
#oma_guard proof LeafDP.eliminate LeafDP.elimination
#oma_guard proof LeafDP.tree_plan LeafDP.compile
#oma_guard proof LeafDP.cost_bound LeafDP.complexity
#oma_guard proof LeafDP.bit_bound LeafDP.bits
#print axioms LeafDP.small_probes
#print axioms LeafDP.eliminate
#print axioms LeafDP.tree_plan
#print axioms LeafDP.cost_bound
#print axioms LeafDP.bit_bound
