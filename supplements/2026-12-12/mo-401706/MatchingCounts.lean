import OMAStatements.S_mo_401706
import Targets
import Guard

/-! Compact matching-count realization and the sharp one-column bound.
Hessenberg cofactors: D. D. Olesky, B. Shader, P. van den Driessche (2005), Lemma 5.1.
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r70
The LTS board note 1601111 records a logarithmic-size DAG construction and the unique-minor
path interpretation. Note 637572 gives a verified unary-size realization.
-/

/-! Compact realization of perfect-matching counts by binary Hessenberg matrices.
We orient the matrix with the variable bits in column zero (the transpose has them in row zero).
The only available columns in row zero are zero and one. Choosing one deletes the leading bit,
while choosing zero leaves the free Hessenberg matrix of one smaller order.
-/
namespace MatchingBits
open OMA.S_mo_401706
open scoped BigOperators

def entry {n : ℕ} (b : Fin n → Bool) (i j : Fin n) : Bool :=
  if j.val = 0 then b i else decide (j.val ≤ i.val+1)

def board {n : ℕ} (b : Fin n → Bool) : BipartiteGraph := ⟨n,n,entry b⟩

abbrev allowed {n : ℕ} (b : Fin n → Bool) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, entry b i (p i) = true

noncomputable def count {n : ℕ} (b : Fin n → Bool) : ℕ := matchingCount (board b)

lemma as_sum {n : ℕ} (b : Fin n → Bool) :
    count b = ∑ p : Equiv.Perm (Fin n), if allowed b p then 1 else 0 := by
  classical
  change Nat.card {p : Equiv.Perm (Fin n) // allowed b p} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma head_zero {n : ℕ} (b : Fin (n+2) → Bool) (p : Equiv.Perm (Fin (n+1))) :
    allowed b (Equiv.Perm.decomposeFin.symm (0,p)) ↔ b 0 = true ∧ allowed (fun _ => true) p := by
  change (∀ i, entry b i ((Equiv.Perm.decomposeFin.symm (0,p)) i) = true) ↔ _
  rw [Fin.forall_fin_succ]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply]
  have h (i : Fin (n+1)) :
      entry b i.succ (p i).succ = entry (fun _ => true) i (p i) := by
    simp [entry]
    rintro hh; simp [hh]
  simp_rw [h]
  rfl

lemma head_one {n : ℕ} (b : Fin (n+2) → Bool) (p : Equiv.Perm (Fin (n+1))) :
    allowed b (Equiv.Perm.decomposeFin.symm (1,p)) ↔ allowed (fun i => b i.succ) p := by
  change (∀ i, entry b i ((Equiv.Perm.decomposeFin.symm (1,p)) i) = _) ↔ _
  rw [Fin.forall_fin_succ]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  have h0 : entry b 0 1 = true := by simp [entry]
  simp only [h0, eq_self, true_and]
  apply forall_congr'
  intro i
  by_cases hz : p i = 0
  · simp [hz, entry]
  · have hs : (p i).succ ≠ (1 : Fin (n+2)) := by
      intro he; exact hz (Fin.succ_injective _ he)
    have hval : (p i).val ≠ 0 := fun h => hz (Fin.ext h)
    simp [entry, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hs, hval]

lemma other_head {n : ℕ} (b : Fin (n+2) → Bool) (j : Fin n) (p : Equiv.Perm (Fin (n+1))) :
    ¬allowed b (Equiv.Perm.decomposeFin.symm (j.succ.succ,p)) := by
  intro h; have h0 := h 0
  simp [entry] at h0

theorem recurrence {n : ℕ} (b : Fin (n+2) → Bool) : count b =
    (if b 0 then count (fun _ : Fin (n+1) => true) else 0) +
    count (fun i => b i.succ) := by
  classical
  rw [as_sum, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [head_zero, other_head, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have hi : (0 : Fin (n+1)).succ = (1 : Fin (n+2)) := rfl
  simp only [hi, head_one]
  rw [as_sum (fun _ : Fin (n+1) => true), as_sum (fun i => b i.succ)]
  cases b 0 <;> simp

end MatchingBits

namespace MatchingBits
open OMA.S_mo_401706
open scoped BigOperators

lemma count_one (b : Fin 1 → Bool) : count b = if b 0 then 1 else 0 := by
  rw [as_sum, Fintype.sum_unique]
  have ha (p : Equiv.Perm (Fin 1)) : allowed b p ↔ b 0 = true := by
    constructor
    · intro h
      simpa [entry, Subsingleton.elim (p 0) 0] using h 0
    · intro h i
      simpa [entry, Subsingleton.elim i 0, Subsingleton.elim (p 0) 0] using h
  simp [ha]

lemma count_full (t : ℕ) : count (fun _ : Fin (t+1) => true) = 2^t := by
  induction t with
  | zero => rw [count_one]; rfl
  | succ t ih => rw [recurrence]; simp [ih, pow_succ, Nat.mul_two]

/-- At the largest bit use the lower half for an exact tie, which makes the encoding deterministic.
The final bit distinguishes 0 and 1. -/
def bits : (t k : ℕ) → Fin (t+1) → Bool
  | 0, k => fun _ => decide (k ≠ 0)
  | t+1, k => if k ≤ 2^t then Fin.cases false (bits t k)
              else Fin.cases true (bits t (k-2^t))

theorem count_bits (t k : ℕ) (hk : k ≤ 2^t) : count (bits t k) = k := by
  induction t generalizing k with
  | zero =>
    rw [count_one]; have hk' : k ≤ 1 := hk
    interval_cases k <;> decide
  | succ t ih =>
    rw [recurrence]
    by_cases h : k ≤ 2^t
    · simpa only [bits, if_pos h, Fin.cases_zero, Fin.cases_succ, Bool.false_eq_true,
        if_false, zero_add] using ih k h
    · have htail : k-2^t ≤ 2^t := by rw [pow_succ] at hk; omega
      simp only [bits, if_neg h, Fin.cases_zero, Fin.cases_succ, if_true, count_full,
        ih _ htail]
      omega

/-- The family contains a matrix realizing each integer in the interval, without increasing its
dimension. No first-column choice on this fixed support realizes a larger count. -/
theorem range_fixed (t k : ℕ) :
    (∃ b : Fin (t+1) → Bool, count b = k) ↔ k ≤ 2^t := by
  constructor
  · rintro ⟨b,rfl⟩
    induction t with
    | zero => rw [count_one]; split <;> decide
    | succ t ih =>
      rw [recurrence, count_full, pow_succ]
      have h := ih (fun i => b i.succ)
      split <;> omega
  · exact fun h => ⟨bits t k, count_bits t k h⟩

end MatchingBits

namespace MatchingBits
open OMA.S_mo_401706

theorem matching_bound (G : BipartiteGraph) : matchingCount G ≤ 2^(G.leftSize * G.rightSize) := by
  classical
  let S := {p : Fin G.leftSize ≃ Fin G.rightSize // ∀ i, G.adj i (p i) = true}
  let graph (x : S) (ij : Fin G.leftSize × Fin G.rightSize) := decide (x.val ij.1 = ij.2)
  have hi : Function.Injective graph := by
    intro x y he
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hh := congrFun he (i,x.val i)
    symm; simpa [graph] using hh
  have hc := Fintype.card_le_of_injective graph hi
  simpa [matchingCount, S, Nat.card_eq_fintype_card, Fintype.card_fun] using hc

lemma encoded_length (G : BipartiteGraph) :
    (encodeGraph G).length = G.leftSize + G.rightSize + 2 + G.leftSize*G.rightSize := by
  have hf {l r : ℕ} (a : Fin l → Fin r → Bool) :
      (List.ofFn (fun i => List.ofFn (a i))).flatten.length = l*r := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih]
      ring
  simp [encodeGraph, hf]; omega

/-- Every pair admits an explicit graph of polynomial encoded length with exactly the sum of
its matching counts. The index used by this construction is the numerical sum of the counts. -/
theorem short_addition (G H : BipartiteGraph) :
    ∃ B : BipartiteGraph, matchingCount B = matchingCount G + matchingCount H ∧
      (encodeGraph B).length ≤ (encodePair (G,H)).length^2 := by
  let a := G.leftSize*G.rightSize
  let b := H.leftSize*H.rightSize
  let t := a+b+1
  let k := matchingCount G + matchingCount H
  have h1 : matchingCount G ≤ 2^(a+b) :=
    (matching_bound G).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a b))
  have h2 : matchingCount H ≤ 2^(a+b) :=
    (matching_bound H).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left b a))
  have hk : k ≤ 2^t := by dsimp [t,k]; rw [pow_succ]; omega
  refine ⟨board (bits t k),count_bits t k hk,?_⟩
  rw [encoded_length]
  change (t+1)+(t+1)+2+(t+1)*(t+1) ≤ (encodePair (G,H)).length^2
  have hlen : t+3 ≤ (encodePair (G,H)).length := by
    simp [encodePair, encoded_length, t,a,b]; omega
  calc
    _ ≤ (t+3)^2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_left hlen 2

end MatchingBits

/-! A sharp upper bound for bordering a binary matrix which has a unique transversal.
We work with permutations fixing the distinguished label rather than a choice of ordering.
-/
namespace MatchingBits
open OMA.S_mo_401706

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Every endofunction of a finite nonempty set has a periodic point. -/
private lemma some_periodic {δ : Type} [Finite δ] [Nonempty δ] (f : δ → δ) :
    ∃ x, x ∈ Function.periodicPts f := by
  obtain ⟨x⟩ := ‹Nonempty δ›
  obtain ⟨i,j,hij,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => f^[i] x) (fun _ => Set.mem_univ _)
  refine ⟨f^[i] x, Function.mk_mem_periodicPts (n := j-i) (by omega) ?_⟩
  change f^[j-i] (f^[i] x) = _
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  exact he.symm

/-- If every vertex of a finite nonempty set has a nonloop successor inside it, its relation
supports a nonidentity permutation, extended by fixed points elsewhere. -/
private lemma cycle_perm {S : Finset α} (hne : S.Nonempty) (E : α → α → Prop)
    (diag : ∀ i, E i i) (next : ∀ i ∈ S, ∃ j ∈ S, E i j ∧ j ≠ i) :
    ∃ p : Equiv.Perm α, p ≠ 1 ∧ (∀ i ∉ S, p i = i) ∧ ∀ i, E i (p i) := by
  classical
  have : Nonempty S := hne.to_subtype
  have hn (i : S) : ∃ j : S, E i j ∧ j ≠ i := by
    obtain ⟨j,hj,he,hne⟩ := next i i.2
    exact ⟨⟨j,hj⟩,he,fun h => hne (congrArg Subtype.val h)⟩
  choose f hf hneF using hn
  let T := Function.periodicPts f
  let perm : Equiv.Perm T := (Function.bijOn_periodicPts f).equiv f
  let q : Equiv.Perm S := Equiv.Perm.ofSubtype perm
  let p : Equiv.Perm α := Equiv.Perm.ofSubtype q
  have hq (i : S) (hi : i ∈ T) : q i = f i := by
    exact Equiv.Perm.ofSubtype_apply_of_mem perm hi
  refine ⟨p,?_,fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem q hi,?_⟩
  · intro he
    obtain ⟨i,hi⟩ := some_periodic f
    have hp : p i = q i := Equiv.Perm.ofSubtype_apply_of_mem q i.2
    rw [hq i hi, he] at hp
    exact hneF i (Subtype.ext hp.symm)
  · intro i
    by_cases hi : i ∈ S
    · have hp : p i = ↑(q ⟨i,hi⟩) := Equiv.Perm.ofSubtype_apply_of_mem q hi
      rw [hp]
      by_cases ht : (⟨i,hi⟩ : S) ∈ T
      · rw [hq _ ht]; exact hf ⟨i,hi⟩
      · rw [show q ⟨i,hi⟩ = ⟨i,hi⟩ from Equiv.Perm.ofSubtype_apply_of_not_mem perm ht]
        exact diag i
    · rw [show p i = i from Equiv.Perm.ofSubtype_apply_of_not_mem q hi]
      exact diag i

/-- A rooted relation with identity as its unique matching fixing the root has a sink in
every induced nonempty set off the root. -/
lemma unique_minor_sink (E : α → α → Prop) (r : α) (diag : ∀ i, E i i)
    (unique : ∀ p : Equiv.Perm α, p r = r → (∀ i, E i (p i)) → p = 1)
    (S : Finset α) (hr : r ∉ S) (hs : S.Nonempty) :
    ∃ x ∈ S, ∀ j ∈ S, E x j → j = x := by
  by_contra! h
  obtain ⟨p,hp,hfix,he⟩ := cycle_perm hs E diag h
  exact hp (unique p (hfix r hr) he)

def family (E : α → α → Prop) (r : α) (S : Finset α) (p : Equiv.Perm α) : Prop :=
  (∀ i, i ∉ S → i ≠ r → p i = i) ∧ ∀ i, i ≠ r → p i ≠ r → E i (p i)

theorem border_bound (E : α → α → Prop) (r : α) (diag : ∀ i, E i i)
    (unique : ∀ p : Equiv.Perm α, p r = r → (∀ i, E i (p i)) → p = 1)
    (S : Finset α) (hr : r ∉ S) :
    Nat.card {p : Equiv.Perm α // family E r S p} ≤ 2^S.card := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,sink⟩ := unique_minor_sink E r diag unique S hr hn
    have hxr : x ≠ r := fun h => hr (h ▸ hx)
    have her : r ∉ S.erase x := fun h => hr (Finset.mem_of_mem_erase h)
    have hind := ih (S.erase x) (Finset.erase_ssubset hx) her
    let F := {p : Equiv.Perm α // family E r S p}
    let T := {p : Equiv.Perm α // family E r (S.erase x) p}
    have dich (p : F) : p.val x = x ∨ p.val x = r := by
      by_cases h : p.val x = r
      · exact Or.inr h
      left
      apply sink _ _ (p.2.2 x hxr h)
      by_contra ho
      have hf := p.2.1 (p.val x) ho h
      have he := p.val.injective hf
      exact ho (he.symm ▸ hx)
    let swap := Equiv.swap x r
    let strip (p : F) : Equiv.Perm α := if p.val x = r then p.val.trans swap else p.val
    have strip_ok (p : F) : family E r (S.erase x) (strip p) := by
      rcases dich p with h | h
      · rw [show strip p = p.val from if_neg (fun e => hxr (h.symm.trans e))]
        refine ⟨?_, p.2.2⟩
        intro i hi hir
        by_cases hix : i = x
        · simpa [hix] using h
        · exact p.2.1 i (fun his => hi (Finset.mem_erase.mpr ⟨hix,his⟩)) hir
      · rw [show strip p = p.val.trans swap from if_pos h]
        constructor
        · intro i hi hir
          by_cases hix : i = x
          · subst i; simp [h,swap]
          · have hf := p.2.1 i (fun his => hi (Finset.mem_erase.mpr ⟨hix,his⟩)) hir
            simp [swap,hf,Equiv.swap_apply_of_ne_of_ne hix hir]
        · intro i hir hnot
          change swap (p.val i) ≠ r at hnot
          change E i (swap (p.val i))
          by_cases hix : i=x
          · subst i; simpa [swap,h] using diag x
          · have hnx : p.val i ≠ x := by intro he; exact hnot (by simp [swap,he])
            have hnr : p.val i ≠ r := fun he => hix (p.val.injective (he.trans h.symm))
            rw [show swap (p.val i) = p.val i from Equiv.swap_apply_of_ne_of_ne hnx hnr]
            exact p.2.2 i hir hnr
    let encode (p : F) : Bool × T := (decide (p.val x = r),⟨strip p,strip_ok p⟩)
    have hin : Function.Injective encode := by
      intro p q eq
      have hd := congrArg Prod.fst eq
      have ht := congrArg (fun z : Bool × T => z.2.val) eq
      change decide (p.val x = r) = decide (q.val x = r) at hd
      change strip p = strip q at ht
      by_cases hp : p.val x = r
      · have hq : q.val x = r := by simpa [hp] using hd.symm
        simp only [strip,hp,hq,if_true] at ht
        exact Subtype.ext (Equiv.ext (fun i => swap.injective (Equiv.congr_fun ht i)))
      · have hq : q.val x ≠ r := by simpa [hp] using hd.symm
        apply Subtype.ext
        simpa only [strip, if_neg hp, if_neg hq] using ht
    have hc := Nat.card_le_card_of_injective encode hin
    change Nat.card F ≤ _
    calc
      Nat.card F ≤ Nat.card (Bool × T) := hc
      _ = 2*Nat.card T := by simp
      _ ≤ 2*(2^(S.erase x).card) := Nat.mul_le_mul_left 2 hind
      _ = _ := by rw [← pow_succ']; congr 1; exact Finset.card_erase_add_one hx
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst S
    have hp (p : Equiv.Perm α) (h : family E r ∅ p) : p = 1 := by
      apply unique
      · by_contra hpr
        have hh := h.1 (p r) (by simp) hpr
        exact hpr (p.injective hh)
      · intro i
        by_cases hi : i = r
        · subst i
          by_cases hp : p r = r
          · simpa [hp] using diag r
          · exact (hp (p.injective (h.1 _ (by simp) hp))).elim
        · rw [h.1 _ (by simp) hi]; exact diag i
    have : Subsingleton {p : Equiv.Perm α // family E r ∅ p} :=
      ⟨fun p q => Subtype.ext ((hp p p.2).trans (hp q q.2).symm)⟩
    have hi : Function.Injective (fun _ : {p : Equiv.Perm α // family E r ∅ p} => ()) :=
      fun _ _ _ => Subsingleton.elim _ _
    simpa using Nat.card_le_card_of_injective _ hi

end MatchingBits

namespace MatchingBits
open OMA.S_mo_401706

def square {n : ℕ} (a : Fin n → Fin n → Bool) : BipartiteGraph := ⟨n,n,a⟩

/-- In a square binary graph, vary one entire column with all other entries fixed.
If one setting admits a unique perfect matching, every setting admits at most 2^(n−1).
The Hessenberg construction attains every count up to that bound. -/
theorem one_column_bound {n : ℕ} (a b : Fin n → Fin n → Bool) (c : Fin n)
    (hu : matchingCount (square a) = 1)
    (same : ∀ i j, j ≠ c → b i j = a i j) :
    matchingCount (square b) ≤ 2^(n-1) := by
  classical
  let A := {p : Equiv.Perm (Fin n) // ∀ i, a i (p i) = true}
  let B := {p : Equiv.Perm (Fin n) // ∀ i, b i (p i) = true}
  change Nat.card A = 1 at hu
  obtain ⟨z,hz⟩ := Nat.card_eq_one_iff_exists.mp hu
  let e := z.val
  let r := e.symm c
  let E (i j : Fin n) := a i (e j) = true
  have diag (i : Fin n) : E i i := z.2 i
  have uniq (p : Equiv.Perm (Fin n)) (_ : p r = r) (h : ∀ i, E i (p i)) : p = 1 := by
    have hh := congrArg Subtype.val (hz (⟨p.trans e,h⟩ : A))
    apply Equiv.ext
    intro i
    exact e.injective (Equiv.congr_fun hh i)
  let S := (Finset.univ : Finset (Fin n)).erase r
  let F := {p : Equiv.Perm (Fin n) // family E r S p}
  have bound := border_bound E r diag uniq S (Finset.notMem_erase _ _)
  let normalize (p : B) : F := ⟨p.val.trans e.symm, by
    constructor
    · intro i hi hir
      exact False.elim (hi (Finset.mem_erase.mpr ⟨hir,Finset.mem_univ _⟩))
    · intro i _ hnr
      change e.symm (p.val i) ≠ e.symm c at hnr
      have hnc : p.val i ≠ c := fun he => hnr (congrArg e.symm he)
      change a i (e (e.symm (p.val i))) = true
      rw [e.apply_symm_apply, ← same i (p.val i) hnc]
      exact p.2 i⟩
  have hin : Function.Injective normalize := by
    intro p q hh
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact e.symm.injective (Equiv.congr_fun (congrArg Subtype.val hh) i)
  have hc : S.card = n-1 := by simp [S]
  exact (Nat.card_le_card_of_injective normalize hin).trans (hc ▸ bound)

end MatchingBits

namespace MatchingBits
open OMA.S_mo_401706

/-- All Boolean completions of one prescribed column, leaving the other columns fixed. -/
def ColumnUniversal (n K : ℕ) : Prop :=
  ∃ (c : Fin n) (background : Fin n → Fin n → Bool), ∀ k ≤ K,
    ∃ b : Fin n → Fin n → Bool,
      (∀ i j, j ≠ c → b i j = background i j) ∧ matchingCount (square b) = k

/-- The longest initial interval realized by varying a single column of any fixed (t+1)×(t+1)
binary matrix is exactly [0,2^t]. -/
theorem column_universal_iff (t K : ℕ) : ColumnUniversal (t+1) K ↔ K ≤ 2^t := by
  constructor
  · rintro ⟨c,base,h⟩
    by_cases hz : K = 0
    · simp [hz]
    obtain ⟨a,ha,h1⟩ := h 1 (by omega)
    obtain ⟨b,hb,hK⟩ := h K le_rfl
    have hu := one_column_bound a b c h1 fun i j hj =>
      (hb i j hj).trans (ha i j hj).symm
    simpa [hK] using hu
  · intro h
    refine ⟨0, entry (fun _ => false),fun k hk =>
      ⟨entry (bits t k), ?_,count_bits t k (hk.trans h)⟩⟩
    intro i j hj
    have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [entry,hv]

end MatchingBits

namespace MatchingBits
open OMA.S_mo_401706

lemma matching_function_bound (G : BipartiteGraph) :
    matchingCount G ≤ G.rightSize ^ G.leftSize := by
  classical
  let S := {p : Fin G.leftSize ≃ Fin G.rightSize // ∀ i, G.adj i (p i) = true}
  let toFun (p : S) (i : Fin G.leftSize) := p.val i
  have hi : Function.Injective toFun := by
    intro p q hh
    exact Subtype.ext (Equiv.ext (fun i => congrFun hh i))
  have hc := Fintype.card_le_of_injective toFun hi
  simpa [S,matchingCount,Nat.card_eq_fintype_card,Fintype.card_fun] using hc

lemma matching_small {G : BipartiteGraph} {L : ℕ} (h : (encodeGraph G).length ≤ L) :
    matchingCount G ≤ 2^(Nat.sqrt L * Nat.clog 2 (Nat.sqrt L)) := by
  by_cases hn : G.leftSize = G.rightSize
  · have hs : G.leftSize ≤ Nat.sqrt L := by
      rw [Nat.le_sqrt]
      rw [encoded_length, ← hn] at h
      omega
    have hb := (Nat.le_pow_clog (b := 2) (by decide) (Nat.sqrt L))
    calc
      matchingCount G ≤ _ := matching_function_bound G
      _ ≤ (2^Nat.clog 2 (Nat.sqrt L))^G.leftSize :=
        Nat.pow_le_pow_left (hn ▸ hs.trans hb) _
      _ = 2^(Nat.clog 2 (Nat.sqrt L)*G.leftSize) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (Nat.clog 2 (Nat.sqrt L)) hs)
  · have he : IsEmpty {p : Fin G.leftSize ≃ Fin G.rightSize // ∀ i, G.adj i (p i) = true} :=
      ⟨fun p => hn (by simpa using Fintype.card_congr p.val)⟩
    simp [matchingCount]

/-- At input length L, both sides of the output need at most sqrt(L)*ceil(log₂(sqrt L))+2
vertices. The row-major output has at most (sqrt(L)*ceil(log₂(sqrt L))+4)^2 bits. -/
theorem compact_sum (G H : BipartiteGraph) :
    let L := (encodePair (G,H)).length
    let m := Nat.sqrt L * Nat.clog 2 (Nat.sqrt L)
    ∃ B : BipartiteGraph, matchingCount B = matchingCount G + matchingCount H ∧
      B.leftSize = m+2 ∧ B.rightSize = m+2 ∧ (encodeGraph B).length ≤ (m+4)^2 := by
  let L := (encodePair (G,H)).length
  let m := Nat.sqrt L * Nat.clog 2 (Nat.sqrt L)
  have hg : (encodeGraph G).length ≤ L := by simp [L,encodePair]
  have hh : (encodeGraph H).length ≤ L := by simp [L,encodePair]
  have h1 := matching_small hg
  have h2 := matching_small hh
  change matchingCount G ≤ 2^m at h1
  change matchingCount H ≤ 2^m at h2
  have hk : matchingCount G + matchingCount H ≤ 2^(m+1) := by rw [pow_succ]; omega
  refine ⟨board (bits (m+1) (matchingCount G + matchingCount H)),count_bits _ _ hk,rfl,rfl,?_⟩
  rw [encoded_length]
  change m+2+(m+2)+2+(m+2)*(m+2) ≤ (m+4)^2
  nlinarith
end MatchingBits

#oma_guard proof MatchingBits.range_fixed MatchingTargets.fixedRange
#oma_guard proof MatchingBits.one_column_bound MatchingTargets.compareColumns
#oma_guard proof MatchingBits.column_universal_iff MatchingTargets.optimal
#oma_guard proof MatchingBits.short_addition MatchingTargets.quadratic
#oma_guard proof MatchingBits.compact_sum MatchingTargets.compact
#print axioms MatchingBits.range_fixed
#print axioms MatchingBits.one_column_bound
#print axioms MatchingBits.column_universal_iff
#print axioms MatchingBits.short_addition
#print axioms MatchingBits.compact_sum
