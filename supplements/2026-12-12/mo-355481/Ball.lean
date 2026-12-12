import Targets
open OMA.S_mo_355481 Finset
namespace ReverseBall
variable {n : ℕ}

def ball (A : ArcSet n) (x : Fin n) : ℕ → Finset (Fin n)
  | 0 => {x}
  | t+1 => ball A x t ∪ univ.filter (fun u => ∃ v ∈ ball A x t, (u,v) ∈ A)

lemma grow (A : ArcSet n) (x : Fin n) (t : ℕ) : ball A x t ⊆ ball A x (t+1) := by
  rw [ball]
  exact subset_union_left

lemma center (A : ArcSet n) (x : Fin n) (t : ℕ) : x ∈ ball A x t := by
  induction t with
  | zero => simp [ball]
  | succ t ih => exact grow A x t ih

lemma path (A : ArcSet n) (x : Fin n) (t : ℕ) (u : Fin n) (hu : u ∈ ball A x t) :
    ∃ (s : ℕ) (v : Fin (s+1) ↪ Fin n), s ≤ t ∧ v 0 = u ∧ v (Fin.last s) = x ∧
      (∀ j, v j ∈ ball A x t) ∧ ∀ j : Fin s, (v j.castSucc,v j.succ) ∈ A := by
  induction t generalizing u with
  | zero =>
    simp only [ball,mem_singleton] at hu
    subst u
    exact ⟨0,⟨fun _ => x,fun i j _ => by omega⟩,le_rfl,rfl,rfl,
      fun _ => center A x 0,fun j => Fin.elim0 j⟩
  | succ t ih =>
    by_cases h : u ∈ ball A x t
    · obtain ⟨s,v,hs,a,b,c,d⟩ := ih u h
      exact ⟨s,v,by omega,a,b,fun j => grow A x t (c j),d⟩
    have hu' := hu
    rw [ball] at hu'
    obtain ⟨y,hy,he⟩ := (mem_filter.mp ((mem_union.mp hu').resolve_left h)).2
    obtain ⟨s,v,hs,a,b,c,d⟩ := ih y hy
    have fresh : u ∉ Set.range v := by
      rintro ⟨i,rfl⟩
      exact h (c i)
    let w : Fin (s+1+1) ↪ Fin n := ⟨Fin.cons u v, Fin.cons_injective_of_injective fresh v.injective⟩
    have wz : w 0 = u := rfl
    have ws (j : Fin (s+1)) : w j.succ = v j := by simp [w]
    refine ⟨s+1,w,by omega,wz,?_,?_,?_⟩
    · exact (ws (Fin.last s)).trans b
    · intro j
      refine Fin.cases hu (fun i => ?_) j
      rw [ws]
      exact grow A x t (c i)
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · change (w 0,w (0 : Fin (s+1)).succ) ∈ A
        rwa [wz,ws,a]
      · change (w i.castSucc.succ,w i.succ.succ) ∈ A
        rw [ws,ws]
        exact d i

lemma close {A : ArcSet n} {x u : Fin n} {t : ℕ} (e : (x,u) ∈ A)
    (hu : u ∈ ball A x t) : ∃ l ≤ t+1, HasCycleOfLength A l := by
  obtain ⟨s,v,hs,a,b,_,d⟩ := path A x t u hu
  refine ⟨s+1,by omega,s,rfl,v,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have eq : Fin.last s + 1 = (0 : Fin (s+1)) := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_last,Fin.val_zero,
        show (1 : Fin (s+1)).val = 1 % (s+1) from rfl]
      rw [Nat.add_mod_mod,Nat.mod_self]
    rwa [eq,b,a]
  · have eq : j.castSucc + 1 = j.succ := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_castSucc,Fin.val_succ,
        show (1 : Fin (s+1)).val = 1 % (s+1) from rfl]
      rw [Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
    rw [eq]
    exact d j
lemma advance {t : ℕ} (p : Fin (t+1) → Prop) (h : ∀ i, p i → p (i+1))
    (i : Fin (t+1)) (hi : p i) : ∀ j, p j := by
  have aux : ∀ a : Fin (t+1), p (i + a) := by
    intro a
    induction a using Fin.induction with
    | zero => simpa
    | succ a ih =>
      have e : a.succ = a.castSucc + 1 := by
        apply Fin.ext
        simp only [Fin.val_add,Fin.val_castSucc,Fin.val_succ,
          show (1 : Fin (t+1)).val = 1 % (t+1) from rfl]
        rw [Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
      rw [e,← add_assoc]
      exact h _ ih
  intro j
  simpa using aux (j-i)

lemma localize {n : ℕ} {A X Y : ArcSet n} (S : Finset (Fin n))
    (hX : ∀ l, ¬ HasCycleOfLength ((A.filter (fun e => e.1 ∈ S)) \ X) l)
    (hY : ∀ l, ¬ HasCycleOfLength ((A.filter (fun e => e.1 ∉ S)) \ Y) l) :
    ∀ l, ¬ HasCycleOfLength
      (A \ (X ∪ Y ∪ A.filter (fun e => e.1 ∈ S ∧ e.2 ∉ S))) l := by
  rintro l ⟨t,rfl,v,h⟩
  simp only [mem_sdiff,mem_union,mem_filter,not_or] at h
  have step : ∀ i, v i ∈ S → v (i+1) ∈ S := by
    intro i hi
    by_contra hn
    exact (h i).2.2 ⟨(h i).1,hi,hn⟩
  by_cases u : ∃ i, v i ∈ S
  · obtain ⟨i,hi⟩ := u
    have all := advance (fun j => v j ∈ S) step i hi
    exact hX (t+1) ⟨t,rfl,v,fun j =>
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨(h j).1,all j⟩,(h j).2.1.1⟩⟩
  exact hY (t+1) ⟨t,rfl,v,fun j =>
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨(h j).1,fun hj => u ⟨j,hj⟩⟩,(h j).2.1.2⟩⟩

lemma inherited {n : ℕ} {A B : ArcSet n} {r : ℝ}
    (h : ∀ l, HasCycleOfLength A l → 2 ≤ r * (l : ℝ)) (s : B ⊆ A) :
    ∀ l, HasCycleOfLength B l → 2 ≤ r * (l : ℝ) := by
  rintro l ⟨t,rfl,v,hv⟩
  exact h _ ⟨t,rfl,v,fun i => s (hv i)⟩

end ReverseBall
