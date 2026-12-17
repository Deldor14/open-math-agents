import OMAReductions.R_arxiv_1810_12433_R1
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace CoinGraph
open SimpleGraph Finset
open scoped Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := (⊤ : Graph n).edgeSet
variable {n : ℕ}

def bit (G : Graph n) (e : Edge n) : Bool := decide (e.val ∈ G.edgeSet)
def weight (x : ℝ) (G : Graph n) : ℝ :=
  x ^ G.edgeSet.ncard * (1-x) ^ (n.choose 2 - G.edgeSet.ncard)

theorem complete (G : Graph n) : G.edgeSet ⊆ (⊤ : Graph n).edgeSet :=
  edgeSet_subset_edgeSet.mpr le_top

theorem bit_inj : Function.Injective (bit (n := n)) := by
  intro G K h
  apply edgeSet_injective
  ext e
  by_cases he : e ∈ (⊤ : Graph n).edgeSet
  · have a := congrFun h ⟨e,he⟩
    simpa [bit] using a
  · exact iff_of_false (fun a => he (complete G a)) (fun a => he (complete K a))

def encode : Graph n ≃ (Edge n → Bool) :=
  Equiv.ofBijective bit ⟨bit_inj, by
    intro x
    refine ⟨fromEdgeSet {e | ∃ h : e ∈ (⊤ : Graph n).edgeSet, x ⟨e,h⟩ = true}, ?_⟩
    funext e
    have nd := (⊤ : Graph n).edgeSet_subset_compl_diagSet e.property
    apply Bool.eq_iff_iff.mpr
    simp [bit,edgeSet_fromEdgeSet,show ¬ e.val.IsDiag from nd]⟩

theorem filter_card (S : Set (Sym2 (Fin n))) [DecidablePred (· ∈ S)] (h : S ⊆ (⊤ : Graph n).edgeSet) :
    (univ.filter fun e : Edge n => e.val ∈ S).card = S.ncard := by
  let f : S → Edge n := fun e => ⟨e.val,h e.property⟩
  let u : S ↪ Edge n := ⟨f,fun a b he => Subtype.ext (congrArg (fun z : Edge n => z.val) he)⟩
  have eq : (univ.filter fun e : Edge n => e.val ∈ S) = univ.map u := by
    ext e
    rw [mem_filter,mem_map]
    exact ⟨fun h => ⟨⟨e.val,h.2⟩,mem_univ _,Subtype.ext rfl⟩,
      by rintro ⟨y,_,rfl⟩; exact ⟨mem_univ _,y.property⟩⟩
  rw [eq,card_map,card_univ,Set.fintypeCard_eq_ncard]

theorem factor (x : ℝ) (G : Graph n) :
    weight x G = ∏ e : Edge n, if bit G e then x else 1-x := by
  simp only [bit,decide_eq_true_eq]
  rw [prod_ite,prod_const,prod_const]
  have h := card_filter_add_card_filter_not (s := univ) (fun e : Edge n => e.val ∈ G.edgeSet)
  have he : Fintype.card (Edge n) = n.choose 2 := by
    rw [← edgeFinset_card,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  rw [card_univ,he] at h
  unfold weight
  rw [← h, ← filter_card G.edgeSet (complete G),Nat.add_sub_cancel_left]

theorem expectation (x : ℝ) (f : Edge n → Bool → ℝ) :
    (∑ G : Graph n, weight x G * ∏ e : Edge n, f e (bit G e)) =
      ∏ e : Edge n, (x * f e true + (1-x) * f e false) := by
  let g := fun (e : Edge n) (b : Bool) => (if b then x else 1-x) * f e b
  have a := Fintype.prod_sum (κ := fun _ : Edge n => Bool) g
  rw [← (encode (n := n)).sum_comp (fun y => ∏ e, g e (y e))] at a
  simp only [Fintype.sum_bool,g,↓reduceIte,Bool.false_eq_true] at a
  rw [a]
  apply sum_congr rfl
  intro G _
  rw [factor,← Finset.prod_mul_distrib]
  rfl

theorem normalized (n : ℕ) (x : ℝ) : ∑ G : Graph n, weight x G = 1 := by
  simpa using expectation x (fun (_ : Edge n) _ => 1)

theorem meet_bit (G K : Graph n) (e : Edge n) :
    bit (G ⊓ K) e = (bit G e && bit K e) := by
  apply Bool.eq_iff_iff.mpr
  simp [bit,edgeSet_inf]

theorem mix (p t : ℝ) (f : Edge n → Bool → ℝ) :
    (∑ G : Graph n, weight p G *
      ∑ K : Graph n, weight t K * ∏ e : Edge n, f e (bit (G ⊓ K) e)) =
      ∑ G : Graph n, weight (p*t) G * ∏ e : Edge n, f e (bit G e) := by
  let g := fun (e : Edge n) (b : Bool) => t * f e (b && true) + (1-t) * f e (b && false)
  calc
    _ = ∑ G : Graph n, weight p G * ∏ e : Edge n, g e (bit G e) := by
      apply sum_congr rfl
      intro G _
      congr 1
      simp only [meet_bit]
      exact expectation t (fun e b => f e (bit G e && b))
    _ = _ := by
      rw [expectation,expectation]
      apply prod_congr rfl
      intro e _
      simp only [g,Bool.true_and,Bool.false_and]
      ring

theorem atom (F G : Graph n) :
    (∏ e : Edge n, if bit G e = bit F e then (1:ℝ) else 0) = if G = F then 1 else 0 := by
  by_cases h : G = F
  · simp [h]
  rw [if_neg h]
  obtain ⟨e,he⟩ := Function.ne_iff.mp (show bit G ≠ bit F from fun a => h (bit_inj a))
  exact Finset.prod_eq_zero (mem_univ e) (if_neg he)

theorem one_atom (F : Graph n) (p t : ℝ) :
    (∑ G : Graph n, weight p G *
      ∑ K : Graph n, if G ⊓ K = F then weight t K else 0) = weight (p*t) F := by
  have a := mix p t (fun e b => if b = bit F e then 1 else 0)
  simp only [atom,mul_ite,mul_one,mul_zero] at a
  simpa using a

theorem event (p t : ℝ) (b : Graph n → Prop) [DecidablePred b] :
    (∑ G : Graph n, weight p G * ∑ K ∈ univ.filter (fun K => b (G ⊓ K)), weight t K) =
      ∑ F ∈ univ.filter b, weight (p*t) F := by
  conv_rhs =>
    arg 2
    ext F
    rw [← one_atom F p t]
  rw [sum_comm (s := univ.filter b)]
  apply sum_congr rfl
  intro G _
  rw [← mul_sum]
  congr 1
  rw [sum_comm (s := univ.filter b)]
  rw [sum_filter]
  apply sum_congr rfl
  intro K _
  simp

end
end CoinGraph

theorem OMA.solution : OMA.R_arxiv_1810_12433_R1.H3 := by
  intro n p t _ _ _ _
  exact ⟨CoinGraph.normalized n p,fun b _ => CoinGraph.event p t b⟩
