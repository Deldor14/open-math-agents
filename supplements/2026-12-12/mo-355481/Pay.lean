import Select
open OMA.S_mo_355481 Finset Real
namespace ReverseBall

lemma log_budget {b d L : ℝ} (h : 0 < L) (hb : L ≤ b) (hd : L ≤ d) :
    b * (log b - log L) + d * (log d - log L) +
      min d b * (log (b+d) - log (min d b)) ≤
      (b+d) * (log (b+d) - log L) := by
  have B := h.trans_le hb
  have D := h.trans_le hd
  rcases le_total d b with e|e
  · rw [min_eq_left e]
    linarith [mul_le_mul_of_nonneg_left (log_le_log B (by linarith : b ≤ b+d)) B.le]
  · rw [min_eq_right e]
    linarith [mul_le_mul_of_nonneg_left (log_le_log D (by linarith : d ≤ b+d)) D.le]

lemma finite_log {n L : ℕ} (hL : 0 < L) {z a : ℝ} (hz : 1 ≤ z) (ha : 0 < a)
    (small : a*z ≤ 1) (cost : (L:ℝ)*a = 8*(1+log z)) (A : ArcSet n)
    (long : ∀ l, HasCycleOfLength A l → 4*L < l)
    (bound : log A.card - log L ≤ z) :
    ∃ X : ArcSet n, X ⊆ A ∧ (∀ l, ¬ HasCycleOfLength (A \ X) l) ∧
      (X.card : ℝ) ≤ a * ((A.card : ℝ) * (log (max (L:ℝ) A.card) - log L)) := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases cy : ∃ l, HasCycleOfLength A l
    · obtain ⟨x,hx⟩ := many cy long
      obtain ⟨i,hin,hout,charge⟩ := select hL (fun i => (inside A x i).card)
        (fun i => (cross A x i).card) (inc A x) hx (fun _ => card_le_card (filter_subset _ _))
        hz bound ha small cost
      let S := ball A x i
      let B := A.filter (fun e => e.1 ∉ S)
      let D := A.filter (fun e => e.1 ∈ S)
      let U := cross A x i
      have part : D.card + B.card = A.card :=
        card_filter_add_card_filter_not (s := A) (fun e => e.1 ∈ S)
      change L ≤ D.card at hin
      change D.card + L ≤ A.card at hout
      have sb : B ⊆ A := filter_subset _ _
      have sd : D ⊆ A := filter_subset _ _
      have smallerB : B ⊂ A := ⟨sb,fun h => by have := card_le_card h; omega⟩
      have smallerD : D ⊂ A := ⟨sd,fun h => by have := card_le_card h; omega⟩
      have inherit : ∀ F : ArcSet n, F ⊆ A → ∀ l, HasCycleOfLength F l → 4*L < l := by
        rintro F sub l ⟨t,rfl,v,hv⟩
        exact long _ ⟨t,rfl,v,fun j => sub (hv j)⟩
      have bound' : ∀ F : ArcSet n, F ⊆ A → L ≤ F.card → log F.card - log L ≤ z := by
        intro F sub ge
        have h : (0:ℝ) < F.card := by exact_mod_cast hL.trans_le ge
        linarith [log_le_log h (show (F.card : ℝ) ≤ A.card by exact_mod_cast card_le_card sub)]
      obtain ⟨X,hX,nX,cX⟩ := ih B smallerB (inherit B sb) (bound' B sb (by omega))
      obtain ⟨Y,hY,nY,cY⟩ := ih D smallerD (inherit D sd) (bound' D sd hin)
      refine ⟨X ∪ Y ∪ U,union_subset (union_subset (hX.trans sb) (hY.trans sd))
        (filter_subset _ _),?_,?_⟩
      · have result := localize (A := A) (X := X) (Y := Y) (Sᶜ)
        simp only [mem_compl,not_not] at result
        exact result nX nY
      have card : ((X ∪ Y ∪ U).card : ℝ) ≤ (X.card : ℝ) + Y.card + U.card := by
        exact_mod_cast (card_union_le (X ∪ Y) U).trans (Nat.add_le_add_right (card_union_le X Y) _)
      have hb : (L:ℝ) ≤ B.card := by exact_mod_cast (show L ≤ B.card by omega)
      have hd : (L:ℝ) ≤ D.card := by exact_mod_cast hin
      have eq : (A.card : ℝ) = B.card + D.card := by exact_mod_cast (show A.card = B.card + D.card by omega)
      have sub : (A.card : ℝ) - D.card = B.card := by linarith
      change (U.card : ℝ) ≤ a * (min (D.card : ℝ) ((A.card:ℝ) - D.card) *
        (log A.card - log (min (D.card : ℝ) ((A.card:ℝ) - D.card)))) at charge
      rw [sub,eq] at charge
      rw [max_eq_right hb] at cX
      rw [max_eq_right hd] at cY
      rw [max_eq_right (by linarith : (L:ℝ) ≤ A.card),eq]
      have pay := mul_le_mul_of_nonneg_left (log_budget hL' hb hd) ha.le
      linarith only [pay,charge,cX,cY,card]
    · refine ⟨∅,empty_subset _,?_,?_⟩
      · intro l hl
        exact cy ⟨l,by simpa using hl⟩
      rw [card_empty,Nat.cast_zero]
      exact mul_nonneg ha.le (mul_nonneg (by positivity)
        (sub_nonneg.mpr (log_le_log hL' (le_max_left _ _))))
end ReverseBall
