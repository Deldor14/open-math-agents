import Layers
import Guard

open OMA.S_mo_355481 Finset
namespace ReverseBall

lemma pay {x y u b d L : ℕ} (a : L^2*x ≤ b^2) (c : L^2*y ≤ d^2)
    (lo : L ≤ b) (hi : L ≤ d) (cost : L*u ≤ b+d) :
    L^2*(x+y+u) ≤ (b+d)^2 := by
  have H := Nat.mul_le_mul_left L cost
  have I := Nat.mul_le_mul_right d lo
  have J := Nat.mul_le_mul_left b hi
  nlinarith

theorem finite_bound {n : ℕ} (L : ℕ) (hL : 0 < L) (A : ArcSet n)
    (long : ∀ l, HasCycleOfLength A l → 3*L < l) :
    ∃ X : ArcSet n, X ⊆ A ∧ (∀ l, ¬ HasCycleOfLength (A \ X) l) ∧
      L^2 * X.card ≤ A.card^2 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases cy : ∃ l, HasCycleOfLength A l
    · obtain ⟨x,hx⟩ := many cy long
      obtain ⟨i,hin,hout,charge⟩ := middle L A.card hL (fun i => (inside A x i).card)
        (fun i => (cross A x i).card) (inc A x) hx (fun _ => card_le_card (filter_subset _ _))
      let S := ball A x i
      let B := A.filter (fun e => e.1 ∉ S)
      let D := A.filter (fun e => e.1 ∈ S)
      let U := cross A x i
      have part : D.card + B.card = A.card :=
        card_filter_add_card_filter_not (s := A) (fun e => e.1 ∈ S)
      change L ≤ D.card at hin
      change D.card + L ≤ A.card at hout
      change L * U.card ≤ A.card at charge
      have sb : B ⊆ A := filter_subset _ _
      have sd : D ⊆ A := filter_subset _ _
      have smallerB : B ⊂ A := ⟨sb,fun h => by have := card_le_card h; omega⟩
      have smallerD : D ⊂ A := ⟨sd,fun h => by have := card_le_card h; omega⟩
      have inherit : ∀ F : ArcSet n, F ⊆ A → ∀ l, HasCycleOfLength F l → 3*L < l := by
        rintro F sub l ⟨t,rfl,v,hv⟩
        exact long _ ⟨t,rfl,v,fun j => sub (hv j)⟩
      obtain ⟨X,hX,nX,cX⟩ := ih B smallerB (inherit B sb)
      obtain ⟨Y,hY,nY,cY⟩ := ih D smallerD (inherit D sd)
      refine ⟨X ∪ Y ∪ U,union_subset (union_subset (hX.trans sb) (hY.trans sd))
        (filter_subset _ _),?_,?_⟩
      · have result := localize (A := A) (X := X) (Y := Y) (Sᶜ)
        simp only [mem_compl,not_not] at result
        exact result nX nY
      have card := (card_union_le (X ∪ Y) U).trans (Nat.add_le_add_right (card_union_le X Y) _)
      refine (Nat.mul_le_mul_left _ card).trans ?_
      rw [← part, Nat.add_comm D.card B.card]
      exact pay cX cY (by omega) hin (by omega)
    · refine ⟨∅,empty_subset _,?_,by simp⟩
      intro l hl
      exact cy ⟨l,by simpa using hl⟩

theorem quadratic : QuadraticFeedback := by
  intro n A k hk girth
  have hk0 : 0 < k := by linarith
  by_cases sm : (A.card : ℝ) ≤ 4*k
  · refine ⟨A,Subset.rfl,?_,by nlinarith⟩
    rintro l ⟨t,rfl,v,hv⟩
    simpa using hv 0
  let L := ⌊(A.card : ℝ) / (4*k)⌋₊
  have hL : 0 < L := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr (by linarith))
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have lo : (L:ℝ) * (4*k) ≤ A.card :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hi : (A.card : ℝ) < ((L:ℝ)+1) * (4*k) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have long : ∀ l, HasCycleOfLength A l → 3*L < l := by
    intro l hl
    have := girth l hl
    have h : (3:ℝ) * L < l := by
      apply lt_of_mul_lt_mul_left _ hk0.le
      nlinarith
    exact_mod_cast h
  obtain ⟨X,hX,nX,cX⟩ := finite_bound L hL A long
  refine ⟨X,hX,nX,?_⟩
  have hm : (A.card : ℝ) ≤ (L:ℝ) * (8*k) := by nlinarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ)^2)
  calc
    _ ≤ (A.card : ℝ)^2 := by exact_mod_cast cX
    _ ≤ ((L:ℝ) * (8*k))^2 := pow_le_pow_left₀ (by positivity) hm _
    _ = _ := by ring

end ReverseBall

#oma_guard proof ReverseBall.quadratic QuadraticFeedback
#print axioms ReverseBall.finite_bound
#print axioms ReverseBall.quadratic
