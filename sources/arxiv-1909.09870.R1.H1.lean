import OMAReductions.R_arxiv_1909_09870_R1
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace CubicFlow
open OMA.S_arxiv_1909_09870 Finset
open scoped Classical

variable {v e : ℕ} (s t : Fin e → Fin v)

theorem allocate (w : Fin e → ℕ) (d : Fin v → ℕ)
    (ht : ∑ i, w i = ∑ x, d x)
    (hc : ∀ S : Finset (Fin v),
      (∑ i, if s i ∈ S ∧ t i ∈ S then w i else 0) ≤ ∑ x ∈ S, d x) :
    ∃ a b : Fin e → ℕ, (∀ i, a i + b i = w i) ∧
      ∀ x, (∑ i, ((if s i = x then a i else 0) + (if t i = x then b i else 0))) = d x := by
  let E := Σ i, Fin (w i)
  let V := Σ x, Fin (d x)
  let N := fun j : E => (univ : Finset V).filter fun z => s j.1 = z.1 ∨ t j.1 = z.1
  have hall (U : Finset E) : U.card ≤ (U.biUnion N).card := by
    let S := U.image (fun i => s i.1) ∪ U.image (fun i => t i.1)
    let I := univ.filter (fun i => s i ∈ S ∧ t i ∈ S)
    have sub : U ⊆ I.sigma (fun i => (univ : Finset (Fin (w i)))) := by
      intro i hi
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_union_left _ (mem_image_of_mem _ hi),
        mem_union_right _ (mem_image_of_mem _ hi)⟩,mem_univ _⟩
    have sup : S.sigma (fun x => (univ : Finset (Fin (d x)))) ⊆ U.biUnion N := by
      intro z hz
      rcases mem_union.mp (mem_sigma.mp hz).1 with l|r
      · obtain ⟨j,hj,h⟩ := mem_image.mp l
        exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,Or.inl h⟩⟩
      · obtain ⟨j,hj,h⟩ := mem_image.mp r
        exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,Or.inr h⟩⟩
    refine le_trans (card_le_card sub) (le_trans ?_ (card_le_card sup))
    dsimp only [E,V]
    simp only [card_sigma, card_univ,Fintype.card_fin,I,sum_filter]
    exact hc S
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simpa [E,V,Fintype.card_sigma] using ht⟩
  let a := fun i => ∑ j : Fin (w i), if s i = (f ⟨i,j⟩).1 then 1 else 0
  let b := fun i => ∑ j : Fin (w i), if s i = (f ⟨i,j⟩).1 then 0 else 1
  refine ⟨a,b,?_,?_⟩
  · intro i
    unfold a b
    rw [← sum_add_distrib]
    calc
      _ = ∑ _j : Fin (w i), (1 : ℕ) := by
        apply sum_congr rfl
        intro j _
        split <;> rfl
      _ = _ := by simp
  intro x
  have val := Fintype.sum_equiv (Equiv.ofBijective f bij)
    (fun j => if (f j).1 = x then 1 else 0 : E → ℕ)
    (fun z => if z.1 = x then 1 else 0 : V → ℕ) (fun _ => rfl)
  unfold E V at val
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at val
  have q : (∑ z, ∑ _ : Fin (d z), if z = x then 1 else 0 : ℕ) = d x := by
    rw [sum_eq_single x]
    · simp
    · intro z _ h
      simp [h]
    · simp
  refine Eq.trans ?_ (val.trans q)
  apply sum_congr rfl
  intro i _
  unfold a b
  have aux (p : Prop) [Decidable p] (g : Fin (w i) → ℕ) : (if p then ∑ j, g j else 0) = ∑ j, if p then g j else 0 := by by_cases h : p <;> simp [h]
  rw [aux,aux,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have mem : s i = (f ⟨i,j⟩).1 ∨ t i = (f ⟨i,j⟩).1 := (mem_filter.mp (hf ⟨i,j⟩)).2
  by_cases z : s i = (f ⟨i,j⟩).1
  · simp [← z]
  · simp [z,mem.resolve_left z]

abbrev star (x : Fin v) := univ.filter (fun i => s i = x ∨ t i = x)

theorem star_sum (loop : ∀ i, s i ≠ t i) (x : Fin v) (a b : Fin e → ℕ) :
    (∑ i ∈ star s t x, if s i = x then a i else b i) =
    ∑ i, ((if s i = x then a i else 0) + (if t i = x then b i else 0)) := by
  unfold star
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases z : s i = x
  · have zn : t i ≠ x := fun h => loop i (z.trans h.symm)
    simp [z,zn]
  · simp [z]

theorem star_card (loop : ∀ i, s i ≠ t i)
    (cub : ∀ x, #{i | s i = x} + #{i | t i = x} = 3)
    (x : Fin v) : (star s t x).card = 3 := by
  simpa [sum_add_distrib,sum_boole,cub] using
    (star_sum s t loop x (fun _ => 1) (fun _ => 1))

theorem endpoint_count (S : Finset (Fin v)) :
    (∑ x ∈ S, #{i | s i = x}) = #{i | s i ∈ S ∧ t i ∉ S} + #{i | s i ∈ S ∧ t i ∈ S} := by
  simp only [← show ∀ (p : Fin e → Prop) [DecidablePred p], (∑ i, if p i then 1 else 0 : ℕ) = #{i | p i} from fun p _ => by simp [sum_boole]]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]
  by_cases z : t i ∈ S <;> simp [z]

theorem first (loop : ∀ i, s i ≠ t i)
    (cub : ∀ x, #{i | s i = x} + #{i | t i = x} = 3)
    (cut : ∀ S : Finset (Fin v), #{i | s i ∈ S ∧ t i ∉ S} ≤ 3 * #{i | t i ∈ S ∧ s i ∉ S}) :
    ∃ a b : Fin e → ℕ, (∀ i, a i + b i = 2) ∧ ∀ x,
      (∑ i ∈ star s t x, if s i = x then a i else b i) ∈ ({1,5} : Finset ℕ) := by
  let d := fun x => 3 * #{i | t i = x} - #{i | s i = x}
  have localcut (x : Fin v) : #{i | s i = x} ≤ 3 * #{i | t i = x} := by
    have e1 (i) : (s i = x ∧ t i ≠ x) ↔ s i = x :=
      ⟨And.left,fun h => ⟨h,fun g => loop i (h.trans g.symm)⟩⟩
    have e2 (i) : (t i = x ∧ s i ≠ x) ↔ t i = x :=
      ⟨And.left,fun h => ⟨h,fun g => loop i (g.trans h.symm)⟩⟩
    simpa only [mem_singleton,e1,e2] using cut {x}
  have count (S : Finset (Fin v)) :
      (∑ x ∈ S, d x) + #{i | s i ∈ S ∧ t i ∉ S} =
       2 * #{i | s i ∈ S ∧ t i ∈ S} + 3 * #{i | t i ∈ S ∧ s i ∉ S} := by
    have h : (∑ x ∈ S, d x) + (∑ x ∈ S, #{i | s i = x}) = 3 * ∑ x ∈ S, #{i | t i = x} := by
      rw [← sum_add_distrib,mul_sum]
      exact sum_congr rfl (fun x _ => Nat.sub_add_cancel (localcut x))
    rw [endpoint_count s t S,endpoint_count t s S] at h
    have eq : #{i | t i ∈ S ∧ s i ∈ S} = #{i | s i ∈ S ∧ t i ∈ S} := by simp [and_comm]
    rw [eq] at h
    omega
  have ht : (∑ _i : Fin e, (2:ℕ)) = ∑ x, d x := by
    simpa [Nat.mul_comm] using (count univ).symm
  have hc (S : Finset (Fin v)) :
      (∑ i, if s i ∈ S ∧ t i ∈ S then 2 else 0) ≤ ∑ x ∈ S, d x := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    have := count S
    have := cut S
    omega
  obtain ⟨a,b,h,h'⟩ := allocate s t (fun _ => 2) d ht hc
  refine ⟨a,b,h,fun x => ?_⟩
  rw [star_sum s t loop,h']
  have pos := localcut x
  have c := cub x
  have rev := cut ({x}ᶜ)
  simp only [mem_compl,mem_singleton,not_not] at rev
  have e1 (i) : (s i ≠ x ∧ t i = x) ↔ t i = x :=
    ⟨And.right,fun h => ⟨fun g => loop i (g.trans h.symm),h⟩⟩
  have e2 (i) : (t i ≠ x ∧ s i = x) ↔ s i = x :=
    ⟨And.right,fun h => ⟨fun g => loop i (h.trans g.symm),h⟩⟩
  simp only [e1,e2] at rev
  simp only [mem_insert,mem_singleton,d]
  omega

theorem second (loop : ∀ i, s i ≠ t i)
    (w : Fin e → ℕ) (hw : ∀ x, ∑ i ∈ star s t x, w i = 2) :
    ∃ p q : Fin e → ℕ, (∀ i, p i + q i = w i) ∧
      ∀ x, (∑ i ∈ star s t x, if s i = x then p i else q i) = 1 := by
  have count (S : Finset (Fin v)) :
      (∑ i, ((if s i ∈ S then w i else 0) + (if t i ∈ S then w i else 0))) = S.card * 2 := by
    have h := sum_const_nat (s := S) (m := 2) (f := fun x => ∑ i, ((if s i = x then w i else 0) +
      (if t i = x then w i else 0))) (fun x _ => by
        rw [← star_sum s t loop]
        simpa using hw x)
    rw [sum_comm] at h
    simpa only [sum_add_distrib,sum_ite_eq] using h
  have ht : (∑ i, w i) = ∑ _x : Fin v, (1:ℕ) := by
    have h := count univ
    simp [sum_add_distrib] at h ⊢
    omega
  have hc (S : Finset (Fin v)) :
      (∑ i, if s i ∈ S ∧ t i ∈ S then w i else 0) ≤ ∑ _x ∈ S, (1:ℕ) := by
    have h : (∑ i, if s i ∈ S ∧ t i ∈ S then w i else 0) * 2 ≤ S.card * 2 := by
      rw [← count S,sum_mul]
      apply sum_le_sum
      intro i _
      by_cases a : s i ∈ S <;> by_cases b : t i ∈ S <;> simp [a,b,mul_two]
    simp
    omega
  obtain ⟨p,q,pq,h⟩ := allocate s t w (fun _ => 1) ht hc
  exact ⟨p,q,pq,fun x => (star_sum s t loop x p q).trans (h x)⟩

theorem triple {E : Finset (Fin e)} (n : E.card = 3) {i j : Fin e}
    (hi : i ∈ E) (hj : j ∈ E) (ne : i ≠ j) :
    ∃ k, k ∈ E ∧ ∀ g : Fin e → ℕ, (∑ l ∈ E, g l) = g i + g j + g k := by
  have hj' := mem_erase.mpr ⟨ne.symm,hj⟩
  have h : ((E.erase i).erase j).card = 1 := by
    rw [card_erase_of_mem hj',card_erase_of_mem hi,n]
  obtain ⟨k,eq⟩ := card_eq_one.mp h
  have hk : k ∈ (E.erase i).erase j := eq.symm ▸ mem_singleton_self _
  refine ⟨k,(mem_erase.mp (mem_erase.mp hk).2).2,fun g => ?_⟩
  rw [← add_sum_erase _ g hi,← add_sum_erase _ g hj',eq,sum_singleton,add_assoc]

def col (a p : ℕ) : ℕ := if a = 1 then 2 else if a = 0 then p else 1-p

theorem flip (a b p q : ℕ) (ab : a+b = 2)
    (pq : p+q = if a = 1 then 0 else 1) : col a p = col b q := by
  unfold col
  split_ifs at * <;> omega

theorem distinct (a b c p q r : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2)
    (sum : a+b+c = 1 ∨ a+b+c = 5)
    (hp : p ≤ if a = 1 then 0 else 1) (hq : q ≤ if b = 1 then 0 else 1)
    (hr : r ≤ if c = 1 then 0 else 1) (one : p+q+r = 1) :
    col a p ≠ col b q := by
  unfold col
  split_ifs at * <;> omega

end CubicFlow
open CubicFlow OMA.S_arxiv_1909_09870 Finset
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_arxiv_1909_09870_R1.H1 := by
  intro v e s t loop cub cut
  obtain ⟨a,b,ab,hs⟩ := first s t loop cub cut
  let A := fun x i => if s i = x then a i else b i
  let w := fun i => if a i = 1 then 0 else 1
  have ha (x i) : A x i ≤ 2 := by
    have := ab i
    unfold A
    split <;> omega
  have hw (x i) : w i = if A x i = 1 then 0 else 1 := by
    have := ab i
    unfold A w
    split_ifs <;> omega
  have sumA (x) : (∑ i ∈ star s t x, A x i) = 1 ∨ (∑ i ∈ star s t x, A x i) = 5 := by
    simpa only [mem_insert,mem_singleton] using hs x
  have count (x) : ∑ i ∈ star s t x, w i = 2 := by
    obtain ⟨i,j,k,hij,hik,hjk,eq⟩ := card_eq_three.mp (star_card s t loop cub x)
    have h := sumA x
    simp only [eq,sum_insert,mem_insert,mem_singleton,hij,hik,hjk,not_false_eq_true,
      or_self,sum_singleton] at h ⊢
    rw [hw x i,hw x j,hw x k]
    have := ha x i
    have := ha x j
    have := ha x k
    split_ifs <;> omega
  obtain ⟨p,q,pq,one⟩ := second s t loop w count
  let P := fun x i => if s i = x then p i else q i
  have hp (x i) : P x i ≤ if A x i = 1 then 0 else 1 := by
    rw [← hw x i,← pq i]
    unfold P
    split <;> omega
  let C : Fin e → Fin 3 := fun i => ⟨col (a i) (p i),by
    have h := pq i
    unfold w at h
    unfold col
    split_ifs at * <;> omega⟩
  have same (x i) : (C i).val = col (A x i) (P x i) := by
    dsimp only [C,A,P]
    split
    · rfl
    · exact flip _ _ _ _ (ab i) (pq i)
  refine ⟨C,?_⟩
  intro x i j ne hi hj eq
  have hi' : i ∈ star s t x := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hj' : j ∈ star s t x := mem_filter.mpr ⟨mem_univ _,hj⟩
  obtain ⟨k,_,tri⟩ := triple (star_card s t loop cub x) hi' hj' ne
  have h := sumA x
  rw [tri (A x)] at h
  have u : (∑ l ∈ star s t x, P x l) = 1 := one x
  rw [tri (P x)] at u
  exact distinct _ _ _ _ _ _ (ha x i) (ha x j) (ha x k) h (hp x i) (hp x j) (hp x k) u
    ((same x i).symm.trans ((congrArg Fin.val eq).trans (same x j)))
