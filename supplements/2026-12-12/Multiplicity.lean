import DicksonProgressions

namespace SafeMaxima
open Finset SafeWindows SafeTuple

/-- Zero-based positions in the first K tests. -/
noncomputable def hits (n K : ℕ) :=
  (range K).filter (fun i => (n+S (i+1)).Prime)

def envelope (K B : ℕ) : Prop :=
  (∀ n, (hits n K).card ≤ B) ∧
  (Dickson → ∃ I : Finset ℕ, I ⊆ range K ∧ I.card = B ∧
    ∀ J ⊆ I, ∀ T : ℕ, ∃ n > T, hits n K = J)

private def screen (K W p a : ℕ) :=
  Nat.count (fun i => (a+offsets[i+1]!).Coprime W ∨ a+offsets[i+1]! ≤ p) K

private theorem one (K W p B : ℕ) (uk : K ≤ 97)
    (div : W ∣ p.factorial) (n : ℕ) (bound : screen K W p (n%W) ≤ B) :
    (hits n K).card ≤ B := by
  let a := n%W
  have row : screen K W p a ≤ B := bound
  rw [screen,Nat.count_eq_card_filter_range] at row
  apply le_trans _ row
  apply card_le_card
  intro i hi
  obtain ⟨mem,prime⟩ := mem_filter.mp hi
  have le := mem_range.mp mem
  rw [sum_eq_offset _ (by omega)] at prime
  refine mem_filter.mpr ⟨mem,?_⟩
  by_cases f : n+offsets[i+1]! ∣ W
  · have := prime.dvd_factorial.mp (f.trans div)
    exact Or.inr ((Nat.add_le_add_right (Nat.mod_le n W) _).trans this)
  have cp := prime.coprime_iff_not_dvd.mpr f
  have e : a ≡ n [MOD W] := by simp [Nat.ModEq,a]
  exact Or.inl ((e.add_right _).gcd_eq.trans cp)

private theorem upper (K W p B : ℕ) (uk : K ≤ 97) (pos : 0 < W)
    (div : W ∣ p.factorial) (tbl : ((List.range W).all fun a => decide (screen K W p a ≤ B))=true) :
    ∀ n : ℕ, (hits n K).card ≤ B := by
  intro n
  let a := n%W
  have row := List.all_eq_true.mp tbl a (List.mem_range.mpr (Nat.mod_lt _ pos))
  exact one _ _ _ _ uk div n (of_decide_eq_true row)

private theorem two (K B : ℕ) (uk : K ≤ 97)
    (base : ((List.range 30).all fun u => decide (u=14 ∨ screen K 30 5 u ≤ B))=true)
    (lift : ((List.range 7).all fun j => decide (screen K 210 7 (14+30*j) ≤ B))=true) :
    ∀ n : ℕ, (hits n K).card ≤ B := by
  intro n
  have row := List.all_eq_true.mp base (n%30) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rcases of_decide_eq_true row with e|h
  · have j : n%210/30 < 7 := by omega
    have small := List.all_eq_true.mp lift (n%210/30) (List.mem_range.mpr j)
    have m : n%210%30 = 14 := (Nat.mod_mod_of_dvd _ (by decide : 30 ∣ 210)).trans e
    rw [show 14+30*(n%210/30)=n%210 by omega] at small
    exact one K 210 7 B uk (by decide) n (of_decide_eq_true small)
  exact one K 30 5 B uk (by decide) n h

set_option maxHeartbeats 3000000 in
private theorem distinct {i j : ℕ} (hi : i < 97) (hj : j < 97)
    (eq : S (i+1)=S (j+1)) : i=j := by
  have tab : ((List.range 97).all fun x => (List.range x).all fun y =>
    decide (offsets[y+1]! < offsets[x+1]!))=true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tab
  rw [sum_eq_offset _ (by omega),sum_eq_offset _ (by omega)] at eq
  rcases lt_trichotomy i j with l|e|g
  · exact ((tab j hj i l).ne eq).elim
  · exact e
  exact ((tab i hi j g).ne eq.symm).elim

private theorem certify (K B a : ℕ) (uk : K ≤ 97)
    (bound : ∀ n : ℕ, (hits n K).card ≤ B)
    (count : Nat.count (fun i => (a+offsets[i+1]!).Coprime B.factorial) K = B) :
    envelope K B := by
  refine ⟨bound,?_⟩
  intro hd
  let I := (range K).filter fun i => (a+offsets[i+1]!).Coprime B.factorial
  have card : I.card = B := by rwa [Nat.count_eq_card_filter_range] at count
  have sub : I ⊆ range K := filter_subset _ _
  refine ⟨I,sub,card,?_⟩
  intro J ji T
  have jm : J ⊆ range K := ji.trans sub
  let P := J.image fun i => S (i+1)
  have sz : P.card ≤ B := card_image_le.trans ((card_le_card ji).trans card.le)
  have reduced (u : ℕ) (hu : u ∈ P) : (a+u).Coprime B.factorial := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have le := mem_range.mp (jm hi)
    rw [sum_eq_offset _ (by omega)]
    exact (mem_filter.mp (ji hi)).2
  obtain ⟨n,hn,_,ok⟩ := finite_pattern hd a B.factorial (S K) T P (Nat.factorial_pos _) reduced
    (Nat.factorial_dvd_factorial sz)
  refine ⟨n,hn,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨mem,pr⟩ := mem_filter.mp hi
    have le := mem_range.mp mem
    have hit := (ok _ (monoS (show i+1 ≤ K by omega))).mp pr
    obtain ⟨j,hj,e⟩ := mem_image.mp hit
    have lj := mem_range.mp (jm hj)
    exact (distinct (by omega) (by omega) e) ▸ hj
  · intro hi
    have le := mem_range.mp (jm hi)
    exact mem_filter.mpr ⟨jm hi,(ok _ (monoS (show i+1 ≤ K by omega))).mpr
      (mem_image.mpr ⟨i,hi,rfl⟩)⟩

set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

theorem first17 : envelope 17 7 :=
  certify 17 7 74 (by decide) (upper _ 6 3 _ (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem first25 : envelope 25 9 :=
  certify 25 9 74 (by decide) (upper _ 6 3 _ (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem first40 : envelope 40 14 :=
  certify 40 14 2335 (by decide) (upper _ 6 3 _ (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem first55 : envelope 55 19 :=
  certify 55 19 3944084 (by decide) (upper _ 6 3 _ (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem first79 : envelope 79 25 :=
  certify 79 25 45724244 (by decide) (two _ _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem first97 : envelope 97 30 :=
  certify 97 30 284416545 (by decide) (two _ _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)


private theorem actual (K B n : ℕ) (uk : K ≤ 97)
    (ok : Nat.count (fun i => (n+offsets[i+1]!).Prime) K = B) :
    (hits n K).card = B := by
  rw [Nat.count_eq_card_filter_range] at ok
  rw [← ok,hits]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have le := mem_range.mp hi
  rw [sum_eq_offset _ (by omega)]

theorem exact17 : (∀ n, (hits n 17).card ≤ 7) ∧ (hits 704 17).card = 7 :=
  ⟨first17.1,actual _ _ _ (by decide) (by decide +kernel)⟩

end SafeMaxima
#print axioms SafeMaxima.exact17
#print axioms SafeMaxima.first25
#print axioms SafeMaxima.first40
#print axioms SafeMaxima.first55
#print axioms SafeMaxima.first79
#print axioms SafeMaxima.first97
