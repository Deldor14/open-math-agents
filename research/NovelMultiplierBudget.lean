import OMAStatements.S_oeis_a362855

/-! Prefix restrictions on the least unused multiple in OEIS A362855. -/
namespace NovelMultiplierBudget
open OMA.S_oeis_a362855

abbrev controller (L : List ℕ) :=
  kOf (L.getD (L.length-2) 0) (L.getD (L.length-1) 0)

private theorem positive (x y : ℕ) : 0 < kOf x y := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private theorem next_mem (L : List ℕ) :
    0 < next L ∧ next L ∉ L ∧ controller L ∣ next L := by
  have pos := positive (L.getD (L.length-2) 0) (L.getD (L.length-1) 0)
  change 0 < controller L at pos
  let w := controller L * (L.sum+1)
  have bound : L.sum < w := by
    have := Nat.le_mul_of_pos_left (L.sum+1) pos
    dsimp [w]; omega
  have hw : w ∉ L := by
    intro hm
    have := List.le_sum_of_mem hm
    omega
  apply Nat.sInf_mem (s := {v : ℕ | 0<v ∧ v ∉ L ∧ controller L ∣ v})
  exact ⟨w,by omega,hw,dvd_mul_right _ _⟩

/-- If m is missing, any admissible next term uses a smaller slot, or equals m. -/
theorem smaller_slot (L : List ℕ) (m : ℕ) (pos : 0 < m) (miss : m ∉ L)
    (eligible : controller L ∣ m) : next L ≤ m ∧ controller L ∣ next L ∧ next L ∉ L := by
  exact ⟨Nat.sInf_le (show m ∈ {v : ℕ | 0<v ∧ v ∉ L ∧ controller L ∣ v}
    from ⟨pos,miss,eligible⟩),(next_mem L).2.2,(next_mem L).2.1⟩

/-- The selected terms consume different multiples of d below m, disjoint
from the older occupied slots. I is any finite collection of eligible steps. -/
theorem finite_budget (I : Finset ℕ) (prior : Finset ℕ) (history : ℕ → List ℕ)
    (m d : ℕ) (dm : 0 < d) (mp : 0 < m)
    (eligible : ∀ t ∈ I, controller (history t) ∣ m)
    (common : ∀ t ∈ I, d ∣ controller (history t))
    (missing : ∀ t ∈ I, m ∉ history t ∧ next (history t) ≠ m)
    (inj : Set.InjOn (fun t => next (history t)) I)
    (used : ∀ x ∈ prior, 0 < x ∧ x < m ∧ d ∣ x)
    (stored : ∀ t ∈ I, ∀ x ∈ prior, x ∈ history t) :
    I.card + prior.card ≤ (m-1)/d := by
  classical
  let values := I.image (fun t => next (history t))
  have card : values.card = I.card := Finset.card_image_of_injOn inj
  have serve (t) (ht : t ∈ I) :
      0 < next (history t) ∧ next (history t) < m ∧ d ∣ next (history t) := by
    obtain ⟨le,k,_⟩ := smaller_slot (history t) m mp (missing t ht).1 (eligible t ht)
    exact ⟨(next_mem _).1,lt_of_le_of_ne le (missing t ht).2,(common t ht).trans k⟩
  have dis : Disjoint values prior := by
    rw [Finset.disjoint_left]
    intro x hx old
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact (next_mem _).2.1 (stored t ht _ old)
  have props : ∀ x ∈ values ∪ prior, 0 < x ∧ x < m ∧ d ∣ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      exact serve t ht
    · exact used x hx
  have bound : (values ∪ prior).card ≤ (Finset.Icc 1 ((m-1)/d)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x/d)
    · intro x hx
      have ⟨pos,lt,dv⟩ := props x hx
      have le := Nat.le_of_dvd pos dv
      exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le dm).mpr (by simpa using le),
        Nat.div_le_div_right (by omega)⟩
    · intro x hx y hy eq
      have ex := Nat.div_mul_cancel (props x hx).2.2
      have ey := Nat.div_mul_cancel (props y hy).2.2
      change x/d=y/d at eq
      rw [eq] at ex
      omega
  simpa [Finset.card_union_of_disjoint dis,card] using bound

private theorem persist {x i j : ℕ} (h : x ∈ tab i) (ij : i ≤ j) : x ∈ tab j := by
  induction j,ij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact List.mem_append_left _ ih

private theorem created (i : ℕ) : next (tab i) ∈ tab (i+1) := by
  simp [tab]

private theorem distinct (i j : ℕ) (lt : i < j) : next (tab i) ≠ next (tab j) := by
  intro eq
  have earlier := persist (created i) lt
  exact (next_mem (tab j)).2.1 (eq ▸ earlier)

/-- Exact prefix bound. The available slots below m must accommodate both
the old multiples of d and every eligible step of the interval. -/
theorem prefix_budget (lo hi m d : ℕ) (mp : 0 < m) (dp : 0 < d) (miss : m ∉ tab hi) :
    ((Finset.Ico lo hi).filter (fun t => d ∣ controller (tab t) ∧ controller (tab t) ∣ m)).card +
      ((tab lo).toFinset.filter (fun x => 0 < x ∧ x < m ∧ d ∣ x)).card ≤ (m-1)/d := by
  apply finite_budget _ _ tab m d dp mp
  · intro t ht
    exact (Finset.mem_filter.mp ht).2.2
  · intro t ht
    exact (Finset.mem_filter.mp ht).2.1
  · intro t ht
    have lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2
    exact ⟨fun h => miss (persist h lt.le),
      fun eq => miss (persist (eq ▸ created t) lt)⟩
  · intro i _ j _ eq
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct i j h eq).elim
    · exact h
    · exact (distinct j i h eq.symm).elim
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro t ht x hx
    have h := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
    exact persist (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1) h


/-- If the omission persists, all steps eligible for m with controllers in C
are injected into the still unused multiples of C strictly below m. -/
theorem union_budget (lo hi m : ℕ) (C : Finset ℕ) (mp : 0 < m) (miss : m ∉ tab hi) :
    ((Finset.Ico lo hi).filter (fun t => controller (tab t) ∈ C ∧ controller (tab t) ∣ m)).card ≤
    ((Finset.Ico 1 m).filter (fun x => x ∉ tab lo ∧ ∃ c ∈ C, c ∣ x)).card := by
  apply Finset.card_le_card_of_injOn (fun t => next (tab t))
  · intro t ht
    obtain ⟨index,hC,hm⟩ := Finset.mem_filter.mp ht
    obtain ⟨lower,upper⟩ := Finset.mem_Ico.mp index
    have old : m ∉ tab t := fun h => miss (persist h upper.le)
    have ne : next (tab t) ≠ m := fun e => miss (persist (e ▸ created t) upper)
    have ⟨ls,c,unused⟩ := smaller_slot (tab t) m mp old hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(next_mem _).1,lt_of_le_of_ne ls ne⟩,
      fun h => unused (persist h lower),controller (tab t),hC,c⟩
  · intro i _ j _ eq
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct i j h eq).elim
    · exact h
    · exact (distinct j i h eq.symm).elim


private theorem obstruction {x y m : ℕ} (hm : 0 < m) (fails : ¬ kOf x y ∣ m) :
    ∃ p ∈ x.primeFactors, ¬ p ∣ y ∧ ¬ p ∣ m := by
  by_contra! h
  apply fails
  let s := x.primeFactors.filter (fun p => ¬ p ∣ y)
  have incl : s ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨px,py⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors px,h p px py,hm.ne'⟩
  have dvd : s.prod id ∣ m.primeFactors.prod id :=
    Finset.prod_dvd_prod_of_subset _ _ _ incl
  exact dvd.trans (Nat.prod_primeFactors_dvd m)

/-- Two consecutive failed divisibility tests need different prime
obstructions. The first is absent from the shared middle term and the second
divides it. -/
theorem distinct_obstructions {x y z m : ℕ} (hm : 0 < m)
    (first : ¬ kOf x y ∣ m) (second : ¬ kOf y z ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x ∧ ¬ p ∣ y ∧ q ∣ y ∧ ¬ q ∣ z ∧
      ¬ p ∣ m ∧ ¬ q ∣ m := by
  obtain ⟨p,hp,py,pm⟩ := obstruction hm first
  obtain ⟨q,hq,qz,qm⟩ := obstruction hm second
  obtain ⟨pp,px,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨qp,qy,_⟩ := Nat.mem_primeFactors.mp hq
  exact ⟨p,q,pp,qp,fun e => py (e ▸ qy),px,py,qy,qz,pm,qm⟩

private theorem tab_len (t : ℕ) : (tab t).length=t+3 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [tab,ih,Nat.add_assoc]

noncomputable abbrev old (t : ℕ) := (tab t).getD ((tab t).length-2) 0
noncomputable abbrev recent (t : ℕ) := (tab t).getD ((tab t).length-1) 0

private theorem advance (t : ℕ) : controller (tab (t+1)) = kOf (recent t) (next (tab t)) := by
  unfold controller recent
  rw [tab]
  simp only [List.length_append,List.length_singleton]
  have h := tab_len t
  rw [show (tab t).length+1-2 = (tab t).length-1 by omega,
      show (tab t).length+1-1 = (tab t).length by omega,
      List.getD_append _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega)]
  simp

/-- If the two overlapping factor differences contain at most one prime
outside m, one of these two actual steps must be eligible. -/
theorem two_step {t m : ℕ} (hm : 0 < m)
    (few : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ old t → ¬ p ∣ recent t →
      q ∣ recent t → ¬ q ∣ next (tab t) → ¬ p ∣ m → ¬ q ∣ m → p=q) :
    controller (tab t) ∣ m ∨ controller (tab (t+1)) ∣ m := by
  by_contra! both
  rw [advance] at both
  obtain ⟨p,q,pp,pq,ne,px,py,qy,qz,pm,qm⟩ :=
    distinct_obstructions (x:=old t) (y:=recent t) hm both.1 both.2
  exact ne (few p q pp pq px py qy qz pm qm)


end NovelMultiplierBudget
#print axioms NovelMultiplierBudget.prefix_budget
#print axioms NovelMultiplierBudget.union_budget
#print axioms NovelMultiplierBudget.two_step
