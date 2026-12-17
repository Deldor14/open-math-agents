import OMAReductions.R_arxiv_2106_08674_R1
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Real

namespace Lattice
open OMA.S_arxiv_2106_08674 SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
abbrev Site := ℤ × ℤ
abbrev line := SimpleGraph.fromRel (fun i j : ℤ => j = i + 1)
abbrev L := line □ line
abbrev Ω := Configuration L
def close (x y : Site) : Prop :=
  x.1 ≤ y.1 + 1 ∧ y.1 ≤ x.1 + 1 ∧ x.2 ≤ y.2 + 1 ∧ y.2 ≤ x.2 + 1
def dest (x : Site) (b : Bool) : Site :=
  if b then (x.1,x.2+1) else (x.1+1,x.2)
def edge (x : Site) (b : Bool) : L.edgeSet :=
  ⟨s(x,dest x b), by
    rw [mem_edgeSet]
    cases b <;> simp [dest,L,line,boxProd_adj]⟩
def bad (ω : Ω) (x : Site) := ∃ b, ω (edge x b) = false
abbrev D := Fin 5 × Fin 5
def nextSite (x : Site) (d : D) : Site :=
  (x.1 + d.1.val - 2, x.2 + d.2.val - 2)

/-- Sample separated bad sites along a chain, discarding the whole unit neighbourhood after each sample. -/
def trial (S : Set Site) (x : Site) : ℕ → Set Ω
  | 0 => univ
  | n+1 => if x ∈ S then {ω | bad ω x} ∩
      ⋃ d : D, trial {y ∈ S | ¬ close x y} (nextSite x d) n else ∅

theorem mbad (x : Site) : MeasurableSet {ω | bad ω x} := by
  have eq : {ω | bad ω x} = ⋃ b, {ω : Ω | ω (edge x b) = false} := by
    ext; simp [bad]
  rw [eq]
  exact MeasurableSet.iUnion fun b =>
    (show Measurable (fun ω : Ω => ω (edge x b)) from measurable_pi_apply _)
      (measurableSet_singleton false)

theorem mtrial (n : ℕ) (S : Set Site) (x : Site) : MeasurableSet (trial S x n) := by
  induction n generalizing S x with
  | zero => simp [trial]
  | succ n ih =>
    rw [trial]
    split
    · exact (mbad x).inter (MeasurableSet.iUnion (fun _ => ih _ _))
    · exact MeasurableSet.empty

def supp (S : Set Site) : Set L.edgeSet := {e | ∃ x ∈ S, ∃ b, edge x b = e}

theorem agrees {ω η : Ω} (n : ℕ) (S : Set Site) (x : Site)
    (eq : ∀ i ∈ supp S, ω i = η i) : ω ∈ trial S x n ↔ η ∈ trial S x n := by
  induction n generalizing S x with
  | zero => simp [trial]
  | succ n ih =>
    rw [trial]
    split
    next hx =>
      have h : bad ω x ↔ bad η x := by
        unfold bad
        apply exists_congr
        intro b
        rw [eq _ ⟨x,hx,b,rfl⟩]
      simp only [mem_inter_iff,mem_ofPred_eq,mem_iUnion,h]
      refine and_congr_right (fun _ => exists_congr (fun d => ih _ _ ?_))
      rintro _ ⟨u,hu,b,rfl⟩
      exact eq _ ⟨u,hu.1,b,rfl⟩
    · simp

theorem product {μ : Measure Ω} (ind : oneIndependent L μ) (x : Site)
    (T : Set Site) (far : ∀ y ∈ T, ¬ close x y) (B : Set Ω)
    (mb : MeasurableSet B)
    (hb : ∀ ω η : Ω, (∀ i ∈ supp T, ω i = η i) → (ω ∈ B ↔ η ∈ B)) :
    μ.real ({ω | bad ω x} ∩ B) = μ.real {ω | bad ω x} * μ.real B := by
  have sep : ∀ e ∈ supp {x}, ∀ f ∈ supp T, ∀ v : Site,
      v ∈ (e : Sym2 Site) → v ∉ (f : Sym2 Site) := by
    rintro _ ⟨z,hz,b,rfl⟩ _ ⟨y,hy,c,rfl⟩ v a d
    obtain rfl : z = x := hz
    apply far y hy
    simp only [edge,Sym2.mem_iff] at a d
    rcases a with rfl|rfl <;> cases b <;> cases c <;> rcases d with d|d <;>
      (have d1 := congrArg Prod.fst d; have d2 := congrArg Prod.snd d; (try simp [dest] at d1 d2); unfold close; omega)
  let fill := fun (S : Set Site) (z : supp S → Bool) (i : L.edgeSet) =>
    if h : i ∈ supp S then z ⟨i,h⟩ else false
  have mf (S) : Measurable (fill S) := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ supp S
    · simpa only [fill,dif_pos h] using
        (show Measurable (fun z : supp S → Bool => z ⟨i,h⟩) from measurable_pi_apply _)
    · simp only [fill,dif_neg h]
      exact measurable_const
  let R := fun (S : Set Site) (ω : Ω) (e : supp S) => ω e.val
  have h := (ind _ _ sep).comp (mf {x}) (mf T)
  have f (S : Set Site) (ω : Ω) (i) (hi : i ∈ supp S) :
      fill S (R S ω) i = ω i := by simp [fill,hi,R]
  have aa : (fill {x} ∘ R {x}) ⁻¹' {ω | bad ω x} = {ω | bad ω x} := by
    ext ω
    change bad (fill {x} (R {x} ω)) x ↔ bad ω x
    exact exists_congr (fun b => by rw [f {x} ω _ ⟨x,rfl,b,rfl⟩])
  have bb : (fill T ∘ R T) ⁻¹' B = B := by
    ext ω
    exact hb _ _ (f T ω)
  have he := h.measure_inter_preimage_eq_mul _ _ (mbad x) mb
  change μ (((fill {x} ∘ R {x}) ⁻¹' {ω | bad ω x}) ∩ (fill T ∘ R T) ⁻¹' B) =
    μ ((fill {x} ∘ R {x}) ⁻¹' {ω | bad ω x}) * μ ((fill T ∘ R T) ⁻¹' B) at he
  rw [aa,bb] at he
  simp only [measureReal_def,he,ENNReal.toReal_mul]

theorem estimate (μ : Measure Ω) [IsProbabilityMeasure μ] (ind : oneIndependent L μ)
    (m : ∀ e : L.edgeSet, 99/100 ≤ (μ {ω | ω e = true}).toReal)
    (n : ℕ) (S : Set Site) (x : Site) : μ.real (trial S x n) ≤ (1/2:ℝ)^n := by
  induction n generalizing S x with
  | zero => simp [trial,measureReal_def]
  | succ n ih =>
    rw [trial]
    by_cases h : x ∈ S
    · rw [if_pos h]
      let T := {y ∈ S | ¬ close x y}
      let B := ⋃ d : D, trial T (nextSite x d) n
      have hb : ∀ ω η : Ω, (∀ i ∈ supp T, ω i = η i) → (ω ∈ B ↔ η ∈ B) := by
        intro ω η eq
        simp only [B,mem_iUnion]
        exact exists_congr fun d => agrees n T (nextSite x d) eq
      rw [product ind x T (fun _ hy => hy.2) B (MeasurableSet.iUnion (fun _ => mtrial ..)) hb]
      have sm (b : Bool) : μ.real {ω | ω (edge x b) = false} ≤ 1/100 := by
        have me : MeasurableSet {ω : Ω | ω (edge x b) = true} :=
          (show Measurable (fun ω : Ω => ω (edge x b)) from measurable_pi_apply _)
            (measurableSet_singleton true)
        have eq : {ω : Ω | ω (edge x b) = false} = {ω | ω (edge x b) = true}ᶜ := by
          ext ω
          simp
        rw [eq,measureReal_compl me,measureReal_def,measure_univ,ENNReal.toReal_one,measureReal_def]
        linarith [m (edge x b)]
      have bdx : μ.real {ω | bad ω x} ≤ 1/50 := by
        have eq : {ω | bad ω x} = {ω : Ω | ω (edge x false) = false} ∪
            {ω | ω (edge x true) = false} := by ext; simp [bad]
        rw [eq]
        refine le_trans (measureReal_union_le ..) ?_
        linarith [sm true,sm false]
      have bdb : μ.real B ≤ 25 * (1/2:ℝ)^n := by
        refine le_trans (measureReal_iUnion_fintype_le _) ?_
        refine le_trans (Finset.sum_le_sum (fun d _ => ih T (nextSite x d))) ?_
        simp [D]
      exact (mul_le_mul bdx bdb measureReal_nonneg (by norm_num)).trans (by rw [pow_succ]; linarith)
    · rw [if_neg h]
      simp only [measureReal_empty]
      positivity

inductive Chain (ω : Ω) (S : Set Site) : Site → Prop
  | neg {x} : x ∈ S → bad ω x → x.1 < 0 → Chain ω S x
  | step {x y} : x ∈ S → bad ω x → close x y → Chain ω S y → Chain ω S x

theorem jump {x y z : Site} (h : close x y) (g : close y z) :
    ∃ d : D, nextSite x d = z := by
  unfold close at h g
  refine ⟨(⟨(z.1-x.1+2).toNat,by omega⟩,⟨(z.2-x.2+2).toNat,by omega⟩),?_⟩
  apply Prod.ext <;> simp only [nextSite] <;> omega

theorem departure {ω : Ω} {S : Set Site} {x : Site} (xp : 2 ≤ x.1)
    {z : Site} (h : Chain ω S z) :
    let T := {y ∈ S | ¬ close x y}
    (∃ d : D, Chain ω T (nextSite x d)) ∨ (¬ close x z ∧ Chain ω T z) := by
  dsimp only
  induction h with
  | @neg z hs hb hn =>
    have h : ¬ close x z := by unfold close;omega
    exact Or.inr ⟨h,.neg ⟨hs,h⟩ hb hn⟩
  | @step z y hs hb ne hy ih =>
    rcases ih with ok | ⟨far,h⟩
    · exact Or.inl ok
    by_cases c : close x z
    · obtain ⟨d,rfl⟩ := jump c ne
      exact Or.inl ⟨d,h⟩
    · exact Or.inr ⟨c,.step ⟨hs,c⟩ hb ne h⟩

theorem trial_of_chain {ω : Ω} (n : ℕ) {S : Set Site} {x : Site}
    (h : Chain ω S x) (xp : 2 * (n:ℤ) ≤ x.1) : ω ∈ trial S x n := by
  induction n generalizing S x with
  | zero => simp [trial]
  | succ n ih =>
    have hx : x ∈ S ∧ bad ω x := by cases h <;> exact ⟨by assumption,by assumption⟩
    rw [trial,if_pos hx.1]
    have c := departure (x := x) (by omega) h
    obtain ⟨d,hd⟩ := c.resolve_right (fun g => g.1 (by unfold close;omega))
    exact ⟨hx.2,mem_iUnion.mpr ⟨d,ih hd (by simp only [nextSite];omega)⟩⟩

theorem eventually_clear (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ind : oneIndependent L μ) (m : ∀ e : L.edgeSet, 99/100 ≤ (μ {ω | ω e = true}).toReal) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ x : ℤ, 2 * (N:ℤ) ≤ x → ¬ Chain ω univ (x,0) := by
  let E := fun n : ℕ => trial univ (2*n,0) n ∪ trial univ (2*n+1,0) n
  have sm (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (2*(1/2:ℝ)^n) := by
    have bd : μ.real (E n) ≤ 2*(1/2:ℝ)^n := by
      refine (measureReal_union_le ..).trans ?_
      linarith [estimate μ ind m n univ (2*n,0),estimate μ ind m n univ (2*n+1,0)]
    simpa [measureReal_def,ENNReal.ofReal_toReal,measure_ne_top] using ENNReal.ofReal_le_ofReal bd
  have ts : Summable (fun n : ℕ => 2 * (1/2:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have fin : ∑' n, μ (E n) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum sm) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ts]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem fin] with ω h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N,?_⟩
  intro x hx c
  let n := x.toNat / 2
  have e : x = 2*(n:ℤ) ∨ x = 2*(n:ℤ)+1 := by unfold n;omega
  have tr := trial_of_chain n c (by simp only;omega)
  apply hN n (by unfold n;omega)
  rcases e with e|e
  · exact Or.inl (by rw [← e];exact tr)
  · exact Or.inr (by rw [← e];exact tr)

theorem tel (f : ℤ → ℤ) (a : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (a+i) - f (a+i+1))) = f a - f (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ,← add_assoc a]
    omega

noncomputable def cut (ω : Ω) (f : Site → ℤ) (x : Site) (b : Bool) : ℤ :=
  if Chain ω univ x then f x - f (dest x b) else 0

/-- Truncating the gradient to bad sites connected to the left half-plane preserves zero circulation on each unit square. -/
theorem square {ω : Ω} {f : Site → ℤ}
    (sealed : ∀ x b, f x ≠ f (dest x b) → bad ω x) (i j : ℤ) :
    cut ω f (i,j) false - cut ω f (i,j+1) false =
      cut ω f (i,j) true - cut ω f (i+1,j) true := by
  let S : Set Site := {(i,j),(i+1,j),(i,j+1)}
  let P := ∃ x ∈ S, Chain ω univ x
  have eq (x) (hx : x ∈ S) (b) :
      cut ω f x b = if P then f x - f (dest x b) else 0 := by
    unfold cut
    by_cases h : P
    · rw [if_pos h]
      by_cases d : f x = f (dest x b)
      · simp [d]
      obtain ⟨y,hy,c⟩ := h
      have ne : close x y := by
        simp only [S,mem_insert_iff,mem_singleton_iff] at hx hy
        rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
          unfold close <;> omega
      exact if_pos (.step (mem_univ _) (sealed x b d) ne c)
    · rw [if_neg h,if_neg (show ¬ Chain ω univ x from fun hh => h ⟨x,hx,hh⟩)]
  rw [eq _ (by simp [S]),eq _ (by simp [S]),eq _ (by simp [S]),eq _ (by simp [S])]
  by_cases h : P <;> simp [h,dest]
  omega

/-- The truncated horizontal sum is constant by rows, but would be minus one at row zero and zero above the finite cluster. -/
theorem blocked {ω : Ω} {N : ℕ} (clear : ∀ x : ℤ, 2 * (N:ℤ) ≤ x → ¬ Chain ω univ (x,0))
    (f : Site → ℤ) (sealed : ∀ x b, f x ≠ f (dest x b) → bad ω x)
    (base : ∀ x : ℤ, 0 ≤ x → x ≤ 2*(N:ℤ) → f (x,0) = 1)
    (B : ℕ) (bp : 0 < B)
    (outside : ∀ x : Site, x.1 ≤ -(B:ℤ) ∨ (B:ℤ) ≤ x.1 ∨ (B:ℤ) ≤ x.2 → f x = 0) : False := by
  let a := -(B:ℤ)
  let n := 2*B
  have en : a + n = (B:ℤ) := by unfold a n;omega
  let R := fun j : ℤ => ∑ i ∈ Finset.range n, cut ω f (a+i,j) false
  have const (j : ℤ) : R j = R (j+1) := by
    apply sub_eq_zero.mp
    unfold R
    rw [← Finset.sum_sub_distrib]
    simp_rw [square sealed]
    have h := tel (fun x => cut ω f (x,j) true) a n
    rw [en] at h
    refine h.trans ?_
    have l : cut ω f (a,j) true = 0 := by
      unfold cut
      simp [dest,outside (a,j) (Or.inl le_rfl),outside (a,j+1) (Or.inl le_rfl)]
    have r : cut ω f (B,j) true = 0 := by
      unfold cut
      simp [dest,outside (B,j) (Or.inr (Or.inl le_rfl)),outside (B,j+1) (Or.inr (Or.inl le_rfl))]
    rw [l,r,sub_self]
  have same (j : ℕ) : R 0 = R (j:ℤ) := by
    induction j with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ];exact ih.trans (const _)
  have last : R B = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    unfold cut
    simp [dest,outside (a+i,B) (Or.inr (Or.inr le_rfl)),
      outside (a+i+1,B) (Or.inr (Or.inr le_rfl))]
  let g := fun x : ℤ => if x < 0 then f (x,0) else 1
  have start (x : ℤ) : cut ω f (x,0) false = g x - g (x+1) := by
    by_cases h : x < 0
    · have eq : g (x+1) = f (x+1,0) := by
        unfold g
        split
        · rfl
        · exact (base _ (by omega) (by omega)).symm
      rw [eq,show g x = f (x,0) from if_pos h]
      by_cases d : f (x,0) = f (x+1,0)
      · simp [cut,dest,d]
      · have hb := sealed (x,0) false d
        exact if_pos (Chain.neg (mem_univ _) hb h)
    · have g1 : g x = 1 := if_neg h
      have g2 : g (x+1) = 1 := if_neg (by omega)
      rw [g1,g2,sub_self]
      by_cases hx : 2*(N:ℤ) ≤ x
      · exact if_neg (clear x hx)
      · simp [cut,dest,base x (by omega) (by omega),base (x+1) (by omega) (by omega)]
  have first : R 0 = -1 := by
    unfold R
    simp_rw [start]
    rw [tel g a n,en]
    have ha : a < 0 := by unfold a;omega
    simp [g,ha,outside (a,0) (Or.inl le_rfl)]
  have := same B
  omega

theorem existence {ω : Ω} {N : ℕ} (clear : ∀ x : ℤ, 2 * (N:ℤ) ≤ x → ¬ Chain ω univ (x,0)) :
    ∃ v, {w | (openGraph L ω).Reachable v w}.Infinite := by
  by_contra! h
  let G := openGraph L ω
  let J := Set.Icc (0:ℤ) (2*N)
  let U := ⋃ i ∈ J, {y | G.Reachable (i,0) y}
  have fin : U.Finite := (Set.finite_Icc ..).biUnion (fun i _ => h (i,0))
  let size := fun x : Site => x.1.natAbs + x.2.natAbs
  obtain ⟨B,hB⟩ := (fin.image size).bddAbove
  let f := fun x => if x ∈ U then (1:ℤ) else 0
  have sealed (x b) (d : f x ≠ f (dest x b)) : bad ω x := by
    refine ⟨b,?_⟩
    by_contra! a
    have e : ω (edge x b) = true := by simpa using a
    have adj : G.Adj x (dest x b) :=
      (fromEdgeSet_adj _).mpr ⟨⟨edge x b,e,rfl⟩,(L.mem_edgeSet.mp (edge x b).property).ne⟩
    have iff : x ∈ U ↔ dest x b ∈ U := by
      simp only [U,mem_iUnion,mem_ofPred_eq]
      constructor
      · rintro ⟨i,hi,hr⟩
        exact ⟨i,hi,hr.trans adj.reachable⟩
      · rintro ⟨i,hi,hr⟩
        exact ⟨i,hi,hr.trans adj.symm.reachable⟩
    exact d (by simp only [f,iff])
  have base (x : ℤ) (l : 0 ≤ x) (r : x ≤ 2*(N:ℤ)) : f (x,0) = 1 := by
    have hx : (x,0) ∈ U := mem_biUnion (show x ∈ J from ⟨l,r⟩) Reachable.rfl
    exact if_pos hx
  refine blocked clear f sealed base (B+1) (by omega) ?_
  intro x out
  apply if_neg
  intro hx
  have j : size x ≤ B := hB (mem_image_of_mem size hx)
  unfold size at j
  omega
end Lattice

open Lattice
theorem OMA.solution : OMA.R_arxiv_2106_08674_R1.H2 := by
  refine ⟨99/100,by norm_num,?_⟩
  intro μ inst ind m
  filter_upwards [eventually_clear μ ind m] with ω h
  obtain ⟨N,hN⟩ := h
  exact existence hN
