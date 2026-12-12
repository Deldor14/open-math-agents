import OMAStatements.S_arxiv_1809_10938
import Guard
import Targets

/-! Character orthogonality, convolution, minimum weight, and the change of measure.
Adapted from @dynamicwebpaige, https://github.com/lefttosolve2/open-math-agents/pull/195074
(source file proofs/arxiv-1809.10938.R1.H1.lean).
-/
namespace TensorClosure
open OMA.S_arxiv_1809_10938
open scoped BigOperators
lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have h : x.val = 0 ∨ x.val = 1 := by omega
  rcases h with h0 | h1
  · exact Or.inl ((ZMod.val_eq_zero x).mp h0)
  · right
    have hx : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
    rw [← hx, h1, Nat.cast_one]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact add_zero 0
  · decide

lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ y = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

lemma zmod2_sign_add (x y : ZMod 2) :
    (if x + y = 0 then (1 : ℝ) else -1) =
      (if x = 0 then 1 else -1) * (if y = 0 then 1 else -1) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl
  · rw [add_zero, if_pos rfl]
    norm_num
  · rw [zero_add, if_neg one_ne_zero, if_pos rfl]
    norm_num
  · rw [add_zero, if_neg one_ne_zero, if_pos rfl]
    norm_num
  · rw [zmod2_add_self, if_pos rfl, if_neg one_ne_zero]
    norm_num

lemma tensor_add_eq_zero_iff {d : ℕ} {n : Fin d → ℕ} (a b : Tensor n) :
    a + b = 0 ↔ b = a := by
  constructor
  · intro h
    funext j
    exact (zmod2_add_eq_zero_iff (a j) (b j)).mp (congr_fun h j)
  · rintro rfl
    funext j
    exact zmod2_add_self _

def dot {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) : ZMod 2 :=
  ∑ j : (∀ i : Fin d, Fin (n i)), R j * T j

def chi {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) : ℝ :=
  if dot R T = 0 then 1 else -1

lemma dot_symm {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) :
    dot R T = dot T R := by
  unfold dot
  refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)

lemma dot_zero_left {d : ℕ} {n : Fin d → ℕ} (T : Tensor n) :
    dot 0 T = 0 := by
  simp [dot]

lemma dot_add_right {d : ℕ} {n : Fin d → ℕ} (R T₁ T₂ : Tensor n) :
    dot R (T₁ + T₂) = dot R T₁ + dot R T₂ := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma chi_symm {d : ℕ} {n : Fin d → ℕ} (R T : Tensor n) :
    chi R T = chi T R := by
  simp [chi, dot_symm]

lemma chi_zero_left {d : ℕ} {n : Fin d → ℕ} (T : Tensor n) :
    chi 0 T = 1 := by
  simp [chi, dot_zero_left]

lemma chi_add_right {d : ℕ} {n : Fin d → ℕ} (R T₁ T₂ : Tensor n) :
    chi R (T₁ + T₂) = chi R T₁ * chi R T₂ := by
  simp only [chi, dot_add_right]
  exact zmod2_sign_add _ _

lemma sum_chi_right {d : ℕ} {n : Fin d → ℕ} (R : Tensor n) :
    ∑ T : Tensor n, chi R T = if R = 0 then (Fintype.card (Tensor n) : ℝ) else 0 := by
  split_ifs with hR
  · subst hR
    simp [chi_zero_left]
  · have hex : ∃ j₀ : (∀ i : Fin d, Fin (n i)), R j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hR (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hRj₀ : R j₀ = 1 := (zmod2_eq_zero_or_one (R j₀)).resolve_left hj₀
    let e₀ : Tensor n := fun j => if j = j₀ then 1 else 0
    have hdot : dot R e₀ = 1 := by
      unfold dot
      rw [Finset.sum_eq_single j₀]
      · simp [e₀, hRj₀]
      · intro j _ hj
        simp [e₀, hj]
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    have hchi_e₀ : chi R e₀ = -1 := by
      unfold chi
      rw [hdot, if_neg one_ne_zero]
    have hshift : ∑ T : Tensor n, chi R (T + e₀) = ∑ T : Tensor n, chi R T :=
      Equiv.sum_comp (Equiv.addRight e₀) (fun T => chi R T)
    have hneg : ∑ T : Tensor n, chi R (T + e₀) = -(∑ T : Tensor n, chi R T) := by
      simp_rw [chi_add_right, hchi_e₀, mul_neg_one, Finset.sum_neg_distrib]
    linarith

lemma sum_chi_left {d : ℕ} {n : Fin d → ℕ} (T : Tensor n) :
    ∑ R : Tensor n, chi R T = if T = 0 then (Fintype.card (Tensor n) : ℝ) else 0 := by
  simp_rw [chi_symm]
  exact sum_chi_right T

lemma parseval {d : ℕ} {n : Fin d → ℕ} (A_fin : Finset (Tensor n)) :
    ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2 =
      (Fintype.card (Tensor n) : ℝ) * (A_fin.card : ℝ) := by
  calc
    ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2
        = ∑ R : Tensor n, ∑ a ∈ A_fin, ∑ b ∈ A_fin, chi R (a + b) := by
          refine Finset.sum_congr rfl (fun R _ => ?_)
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => (chi_add_right R a b).symm)
    _ = ∑ a ∈ A_fin, ∑ b ∈ A_fin, ∑ R : Tensor n, chi R (a + b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
    _ = ∑ a ∈ A_fin, ∑ b ∈ A_fin,
          (if b = a then (Fintype.card (Tensor n) : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [sum_chi_left]
          simp only [tensor_add_eq_zero_iff]
    _ = ∑ a ∈ A_fin, (Fintype.card (Tensor n) : ℝ) := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          simp [ha]
    _ = (Fintype.card (Tensor n) : ℝ) * (A_fin.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma convolution_identity {d : ℕ} {n : Fin d → ℕ} (A_fin : Finset (Tensor n)) :
    ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2 * (∑ u : Factors n, chi R (pureTensor u)) =
      (Fintype.card (Tensor n) : ℝ) *
        (((A_fin ×ˢ (Finset.univ : Finset (Factors n))).filter
          (fun p => p.1 + pureTensor p.2 ∈ A_fin)).card : ℝ) := by
  calc
    ∑ R : Tensor n, (∑ a ∈ A_fin, chi R a) ^ 2 * (∑ u : Factors n, chi R (pureTensor u))
        = ∑ R : Tensor n, ∑ a ∈ A_fin, ∑ b ∈ A_fin, ∑ u : Factors n,
            chi R (a + pureTensor u + b) := by
          refine Finset.sum_congr rfl (fun R _ => ?_)
          rw [sq, mul_assoc, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [chi_add_right, chi_add_right]
          ring
    _ = ∑ a ∈ A_fin, ∑ b ∈ A_fin, ∑ u : Factors n, ∑ R : Tensor n,
          chi R (a + pureTensor u + b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_comm]
    _ = ∑ a ∈ A_fin, ∑ u : Factors n, ∑ b ∈ A_fin, ∑ R : Tensor n,
          chi R (a + pureTensor u + b) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
    _ = ∑ a ∈ A_fin, ∑ u : Factors n, ∑ b ∈ A_fin,
          (if b = a + pureTensor u then (Fintype.card (Tensor n) : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun u _ =>
            Finset.sum_congr rfl (fun b _ => ?_)))
          rw [sum_chi_left]
          simp only [tensor_add_eq_zero_iff]
    _ = ∑ a ∈ A_fin, ∑ u : Factors n,
          (if a + pureTensor u ∈ A_fin then (Fintype.card (Tensor n) : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun u _ => ?_))
          simp
    _ = ∑ p ∈ A_fin ×ˢ (Finset.univ : Finset (Factors n)),
          (if p.1 + pureTensor p.2 ∈ A_fin then (Fintype.card (Tensor n) : ℝ) else 0) := by
          exact (Finset.sum_product (s := A_fin) (t := (Finset.univ : Finset (Factors n)))
            (f := fun p =>
              if p.1 + pureTensor p.2 ∈ A_fin then (Fintype.card (Tensor n) : ℝ) else 0)).symm
    _ = (Fintype.card (Tensor n) : ℝ) *
          (((A_fin ×ˢ (Finset.univ : Finset (Factors n))).filter
            (fun p => p.1 + pureTensor p.2 ∈ A_fin)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]

lemma card_linear_eq_one {m : ℕ} (c : Fin m → ZMod 2) (hc : c ≠ 0) :
    Fintype.card (Fin m → ZMod 2) =
      2 * ((Finset.univ : Finset (Fin m → ZMod 2)).filter
        (fun v => ∑ k, v k * c k = 1)).card := by
  have hex : ∃ k₀ : Fin m, c k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc (funext hall)
  obtain ⟨k₀, hk₀⟩ := hex
  have hc₀ : c k₀ = 1 := (zmod2_eq_zero_or_one (c k₀)).resolve_left hk₀
  let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) :=
    fun v k => if k = k₀ then v k + 1 else v k
  have hflip_inv : ∀ v, flip (flip v) = v := by
    intro v
    funext k
    by_cases hk : k = k₀
    · subst hk
      simp only [flip, ↓reduceIte, add_assoc]
      rw [zmod2_add_self (1 : ZMod 2), add_zero]
    · simp [flip, hk]
  have hflip_sum : ∀ v, ∑ k, flip v k * c k = (∑ k, v k * c k) + 1 := by
    intro v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
      ← Finset.add_sum_erase _ (fun k => v k * c k) (Finset.mem_univ k₀)]
    have hrest :
        ∑ k ∈ Finset.univ.erase k₀, flip v k * c k =
          ∑ k ∈ Finset.univ.erase k₀, v k * c k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp [flip, (Finset.mem_erase.mp hk).1]
    rw [hrest]
    simp only [flip, ↓reduceIte, hc₀, mul_one]
    ring
  set S₀ : Finset (Fin m → ZMod 2) := Finset.univ.filter (fun v => ∑ k, v k * c k = 0)
  set S₁ : Finset (Fin m → ZMod 2) := Finset.univ.filter (fun v => ∑ k, v k * c k = 1)
  have hcard_eq : S₀.card = S₁.card := by
    refine Finset.card_bij (fun v _ => flip v) ?_ ?_ ?_
    · intro v hv
      have hv0 : ∑ k, v k * c k = 0 := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_sum, hv0, zero_add]
    · intro v₁ _ v₂ _ hEq
      have := congr_arg flip hEq
      rwa [hflip_inv, hflip_inv] at this
    · intro w hw
      have hw1 : ∑ k, w k * c k = 1 := (Finset.mem_filter.mp hw).2
      refine ⟨flip w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv w⟩
      rw [hflip_sum, hw1]
      exact zmod2_add_self 1
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    have h0 : ∑ k, v k * c k = 0 := (Finset.mem_filter.mp hv0).2
    have h1 : ∑ k, v k * c k = 1 := (Finset.mem_filter.mp hv1).2
    exact zero_ne_one (h0.symm.trans h1)
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext v
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one _
  calc
    Fintype.card (Fin m → ZMod 2)
        = (Finset.univ : Finset (Fin m → ZMod 2)).card := rfl
    _ = (S₀ ∪ S₁).card := by rw [hunion]
    _ = S₀.card + S₁.card := Finset.card_union_of_disjoint hdisj
    _ = 2 * S₁.card := by rw [hcard_eq, two_mul]

lemma card_dot_pureTensor_eq_one_ge :
    ∀ {d : ℕ} {n : Fin d → ℕ} (R : Tensor n), R ≠ 0 →
      Fintype.card (Factors n) ≤
        2 ^ d * ((Finset.univ : Finset (Factors n)).filter
          (fun u => dot R (pureTensor u) = 1)).card := by
  intro d
  induction d with
  | zero =>
    intro n R hR
    let j₀ : ∀ i : Fin 0, Fin (n i) := fun i => Fin.elim0 i
    have hj_uniq : ∀ j : (∀ i : Fin 0, Fin (n i)), j = j₀ := by
      intro j
      funext i
      exact Fin.elim0 i
    have hRj₀_ne : R j₀ ≠ 0 := by
      intro h0
      apply hR
      funext j
      rw [hj_uniq j, h0]
      rfl
    have hRj₀ : R j₀ = 1 := (zmod2_eq_zero_or_one (R j₀)).resolve_left hRj₀_ne
    have hfilter :
        (Finset.univ : Finset (Factors n)).filter (fun u => dot R (pureTensor u) = 1) =
          Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      unfold dot
      rw [Finset.sum_eq_single j₀]
      · simp [pureTensor, hRj₀]
      · intro j _ hj
        exact (hj (hj_uniq j)).elim
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    rw [hfilter, Finset.card_univ, pow_zero, one_mul]
  | succ d ih =>
    intro n R hR
    let n' : Fin d → ℕ := fun i => n i.succ
    let idxEquiv : Fin (n 0) × (∀ i : Fin d, Fin (n' i)) ≃ (∀ i : Fin (d + 1), Fin (n i)) :=
      { toFun := fun p => Fin.cases (motive := fun i => Fin (n i)) p.1 p.2
        invFun := fun j => (j 0, fun i => j i.succ)
        left_inv := fun p => by rcases p with ⟨k, j'⟩; rfl
        right_inv := fun j => by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i }
    let facEquiv : (Fin (n 0) → ZMod 2) × Factors n' ≃ Factors n :=
      { toFun := fun p => Fin.cases (motive := fun i => Fin (n i) → ZMod 2) p.1 p.2
        invFun := fun u => (u 0, fun i => u i.succ)
        left_inv := fun p => by rcases p with ⟨v, u'⟩; rfl
        right_inv := fun u => by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i }
    let Rslice : Fin (n 0) → Tensor n' := fun k j' => R (idxEquiv (k, j'))
    have hdot_split : ∀ (v : Fin (n 0) → ZMod 2) (u' : Factors n'),
        dot R (pureTensor (facEquiv (v, u'))) =
          ∑ k : Fin (n 0), v k * dot (Rslice k) (pureTensor u') := by
      intro v u'
      unfold dot
      rw [← Equiv.sum_comp idxEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j' _ => ?_)
      have hpure : pureTensor (facEquiv (v, u')) (idxEquiv (k, j')) = v k * pureTensor u' j' := by
        unfold pureTensor
        rw [Fin.prod_univ_succ]
        rfl
      rw [hpure]
      simp only [Rslice]
      ring
    have hex : ∃ j : (∀ i : Fin (d + 1), Fin (n i)), R j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hR (funext hall)
    obtain ⟨j, hj⟩ := hex
    let k₀ : Fin (n 0) := j 0
    have hRk₀ : Rslice k₀ ≠ 0 := by
      intro h0
      have hval := congr_fun h0 (fun i => j i.succ)
      have hidx : idxEquiv (k₀, fun i => j i.succ) = j := idxEquiv.right_inv j
      simp only [Rslice, hidx] at hval
      exact hj hval
    set goodU' : Finset (Factors n') :=
      Finset.univ.filter (fun u' => dot (Rslice k₀) (pureTensor u') = 1)
    have hIH : Fintype.card (Factors n') ≤ 2 ^ d * goodU'.card := ih (Rslice k₀) hRk₀
    let c : Factors n' → Fin (n 0) → ZMod 2 := fun u' k => dot (Rslice k) (pureTensor u')
    set S : Finset (Factors n) :=
      Finset.univ.filter (fun u => dot R (pureTensor u) = 1)
    set T_sigma : Finset (Σ _u' : Factors n', Fin (n 0) → ZMod 2) :=
      goodU'.sigma (fun u' =>
        (Finset.univ : Finset (Fin (n 0) → ZMod 2)).filter (fun v => ∑ k, v k * c u' k = 1))
    have hT_le_S : T_sigma.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun x => facEquiv (x.2, x.1)) ?_ ?_
      · intro x hx
        have hx' := Finset.mem_sigma.mp hx
        have hsum1 : ∑ k, x.2 k * c x.1 k = 1 := (Finset.mem_filter.mp hx'.2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hdot_split]
        exact hsum1
      · intro x _ y _ hEq
        have hpair : (x.2, x.1) = (y.2, y.1) := facEquiv.injective hEq
        have h1 : x.1 = y.1 := (Prod.mk.inj hpair).2
        have h2 : x.2 = y.2 := (Prod.mk.inj hpair).1
        rcases x with ⟨x1, x2⟩
        rcases y with ⟨y1, y2⟩
        simp only at h1 h2
        subst h1
        subst h2
        rfl
    have h2T : 2 * T_sigma.card = goodU'.card * Fintype.card (Fin (n 0) → ZMod 2) := by
      rw [Finset.card_sigma, Finset.mul_sum]
      calc
        ∑ u' ∈ goodU',
            2 * ((Finset.univ : Finset (Fin (n 0) → ZMod 2)).filter
              (fun v => ∑ k, v k * c u' k = 1)).card
            = ∑ _u' ∈ goodU', Fintype.card (Fin (n 0) → ZMod 2) := by
              refine Finset.sum_congr rfl (fun u' hu' => ?_)
              have hcu' : c u' ≠ 0 := by
                intro h0
                have hval := congr_fun h0 k₀
                have h1 : c u' k₀ = 1 := (Finset.mem_filter.mp hu').2
                exact one_ne_zero (h1.symm.trans hval)
              exact (card_linear_eq_one (c u') hcu').symm
        _ = goodU'.card * Fintype.card (Fin (n 0) → ZMod 2) := by
              rw [Finset.sum_const, smul_eq_mul]
    have hcard_fac :
        Fintype.card (Factors n) =
          Fintype.card (Fin (n 0) → ZMod 2) * Fintype.card (Factors n') := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr facEquiv.symm
    calc
      Fintype.card (Factors n)
          = Fintype.card (Factors n') * Fintype.card (Fin (n 0) → ZMod 2) := by
            rw [hcard_fac, mul_comm]
      _ ≤ (2 ^ d * goodU'.card) * Fintype.card (Fin (n 0) → ZMod 2) :=
            Nat.mul_le_mul_right _ hIH
      _ = 2 ^ d * (goodU'.card * Fintype.card (Fin (n 0) → ZMod 2)) := by ring
      _ = 2 ^ d * (2 * T_sigma.card) := by rw [h2T]
      _ = 2 ^ (d + 1) * T_sigma.card := by rw [pow_succ]; ring
      _ ≤ 2 ^ (d + 1) * S.card := Nat.mul_le_mul_left _ hT_le_S

lemma closed_exact {d : ℕ} {n : Fin d → ℕ} {η : ℝ} 
    (A : Set (Tensor n)) (hA : ClosedAt A η) :
    let a := (Set.toFinite A).toFinset
    ((Fintype.card (Factors n) : ℝ) - (1-η)*
      ({u : Factors n | ∀ i, u i ≠ 0}.ncard : ℝ)) * a.card ≤
      (((a ×ˢ (Finset.univ : Finset (Factors n))).filter
        (fun p => p.1 + pureTensor p.2 ∈ a)).card : ℝ) := by
  classical
  rcases hA with ⟨hAne, hineq⟩
  have hAfin := Set.toFinite A
  set A_fin : Finset (Tensor n) := hAfin.toFinset
  have hAcard : A.ncard = A_fin.card := Set.ncard_eq_toFinset_card A hAfin
  set U : Set (Factors n) := {u | ∀ i, u i ≠ 0}
  have hUfin := Set.toFinite U
  set U_fin : Finset (Factors n) := hUfin.toFinset
  have hUcard : U.ncard = U_fin.card := Set.ncard_eq_toFinset_card U hUfin
  set S_U : Set (Tensor n × Factors n) :=
    {p | p.1 ∈ A ∧ p.2 ∈ U ∧ p.1 + pureTensor p.2 ∈ A}
  have hSUfin := Set.toFinite S_U
  set S_U_fin : Finset (Tensor n × Factors n) := hSUfin.toFinset
  have hSUcard : S_U.ncard = S_U_fin.card := Set.ncard_eq_toFinset_card S_U hSUfin
  set S_all : Finset (Tensor n × Factors n) :=
    (A_fin ×ˢ (Finset.univ : Finset (Factors n))).filter (fun p => p.1 + pureTensor p.2 ∈ A_fin)
  have hS_union : S_all = S_U_fin ∪ (A_fin ×ˢ (Finset.univ \ U_fin)) := by
    ext p
    simp only [S_all, S_U_fin, A_fin, U_fin, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff, true_and,
      Set.Finite.mem_toFinset, S_U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp1, hp2⟩
      by_cases hu : p.2 ∈ U
      · exact Or.inl ⟨hp1, hu, hp2⟩
      · exact Or.inr ⟨hp1, hu⟩
    · rintro (⟨hp1, _, hp2⟩ | ⟨hp1, hnu⟩)
      · exact ⟨hp1, hp2⟩
      · refine ⟨hp1, ?_⟩
        have hex : ∃ i : Fin d, p.2 i = 0 := by
          by_contra hall
          push Not at hall
          exact hnu hall
        obtain ⟨i, hi⟩ := hex
        have hpure0 : pureTensor p.2 = 0 := by
          funext j
          unfold pureTensor
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simpa [hpure0] using hp1
  have hS_disj : Disjoint S_U_fin (A_fin ×ˢ (Finset.univ \ U_fin)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hmemU : p.2 ∈ U := (hSUfin.mem_toFinset.mp hp1).2.1
    have hnotU : p.2 ∉ U_fin := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp2).2).2
    exact hnotU (hUfin.mem_toFinset.mpr hmemU)
  have hS_all_card :
      S_all.card = S_U_fin.card + A_fin.card * (Finset.univ \ U_fin).card := by
    rw [hS_union, Finset.card_union_of_disjoint hS_disj, Finset.card_product]
  have hU_split : U_fin.card + (Finset.univ \ U_fin).card = Fintype.card (Factors n) := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ U_fin), Finset.card_univ]
  have hU_splitR :
      (U_fin.card : ℝ) + ((Finset.univ \ U_fin).card : ℝ) = (Fintype.card (Factors n) : ℝ) := by
    exact_mod_cast hU_split
  have hS_all_cardR :
      (S_all.card : ℝ) =
        (S_U_fin.card : ℝ) + (A_fin.card : ℝ) * ((Finset.univ \ U_fin).card : ℝ) := by
    exact_mod_cast hS_all_card
  have hineq_fin : η * (A_fin.card : ℝ) * (U_fin.card : ℝ) ≤ (S_U_fin.card : ℝ) := by
    rw [← hAcard, ← hUcard, ← hSUcard]
    exact hineq
  change ((Fintype.card (Factors n) : ℝ) - (1-η)*(U.ncard : ℝ))*(A_fin.card : ℝ) ≤ S_all.card
  rw [hUcard, ← hU_splitR, hS_all_cardR]
  linarith
end TensorClosure

/-! A rank-sensitive weight bound for a binary multilinear evaluation.
The binary tensor-product code inequality is due to Gopalan, Guruswami and Raghavendra,
https://eccc.weizmann.ac.il/report/2008/105/. Here the codewords and their weights
are expressed using the evaluation on pure tensors in the Gowers–Janzer catalogue.
-/
namespace TensorClosure
open OMA.S_arxiv_1809_10938
open scoped BigOperators

variable {d : ℕ} {n : Fin (d+1) → ℕ}
abbrev tailDims (n : Fin (d+1) → ℕ) : Fin d → ℕ := fun i => n i.succ
abbrev First (n : Fin (d+1) → ℕ) := Fin (n 0) → ZMod 2

def factorsEquiv (n : Fin (d+1) → ℕ) :
    First n × Factors (tailDims n) ≃ Factors n where
  toFun p := Fin.cases p.1 p.2
  invFun u := (u 0, fun i => u i.succ)
  left_inv _ := rfl
  right_inv u := by funext i; exact Fin.cases rfl (fun _ => rfl) i

def indicesEquiv (n : Fin (d+1) → ℕ) :
    Fin (n 0) × (∀ i, Fin (tailDims n i)) ≃ (∀ i, Fin (n i)) where
  toFun p := Fin.cases p.1 p.2
  invFun u := (u 0, fun i => u i.succ)
  left_inv _ := rfl
  right_inv u := by funext i; exact Fin.cases rfl (fun _ => rfl) i

def contraction (R : Tensor n) : First n →+ Tensor (tailDims n) where
  toFun v j := ∑ k, v k * R (indicesEquiv n (k,j))
  map_zero' := by ext j; simp
  map_add' v w := by ext j; simp [add_mul, Finset.sum_add_distrib]

lemma evaluation_split (R : Tensor n) (v : First n) (u : Factors (tailDims n)) :
    dot R (pureTensor (factorsEquiv n (v,u))) =
      dot (contraction R v) (pureTensor u) := by
  unfold dot
  rw [← Equiv.sum_comp (indicesEquiv n), Fintype.sum_prod_type]
  change _ = ∑ j, (∑ k, v k * R (indicesEquiv n (k,j))) * pureTensor u j
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  have h : pureTensor (factorsEquiv n (v,u)) (indicesEquiv n (k,j)) =
      v k * pureTensor u j := by unfold pureTensor; rw [Fin.prod_univ_succ]; rfl
  rw [h]; ring

def weight {e : ℕ} {m : Fin e → ℕ} (R : Tensor m) : ℕ :=
  (Finset.univ.filter (fun u : Factors m => dot R (pureTensor u) = 1)).card

lemma weight_split (R : Tensor n) : weight R = ∑ v : First n, weight (contraction R v) := by
  classical
  have hw {e : ℕ} {m : Fin e → ℕ} (S : Tensor m) : weight S =
      ∑ u : Factors m, if dot S (pureTensor u) = 1 then 1 else 0 := by
    unfold weight
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [hw]
  rw [← Equiv.sum_comp (factorsEquiv n), Fintype.sum_prod_type]
  simp_rw [evaluation_split]

noncomputable def imageSize (R : Tensor n) : ℕ := Nat.card (contraction R).range

lemma kernel_count (R : Tensor n) :
    (Finset.univ.filter (fun v : First n => contraction R v = 0)).card * imageSize R =
    Fintype.card (First n) := by
  classical
  have h := (contraction R).ker.card_mul_index
  rw [AddSubgroup.index_ker] at h
  have hk : Nat.card (contraction R).ker =
      (Finset.univ.filter (fun v : First n => contraction R v = 0)).card := by
    change Nat.card {v : First n // contraction R v = 0} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [hk, Nat.card_eq_fintype_card (α := First n), imageSize] using h

/-- Kernel-independent form. For an image of size s, the fraction of inputs with nonzero contraction is (s-1)/s. -/
theorem rank_weight (R : Tensor n) :
    (imageSize R - 1) * Fintype.card (Factors n) ≤
    imageSize R * 2^d * weight R := by
  classical
  let G := Finset.univ.filter (fun v : First n => contraction R v ≠ 0)
  let K := Finset.univ.filter (fun v : First n => contraction R v = 0)
  have hk : K.card * imageSize R = Fintype.card (First n) := kernel_count R
  have hsum : K.card + G.card = Fintype.card (First n) := by
    simpa [K, G] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (First n))) (fun v => contraction R v = 0)
  have hlocal : G.card * Fintype.card (Factors (tailDims n)) ≤ 2^d * weight R := by
    rw [weight_split, Finset.mul_sum]
    calc
      _ = ∑ _v ∈ G, Fintype.card (Factors (tailDims n)) := by simp
      _ ≤ ∑ v ∈ G, 2^d * weight (contraction R v) := by
        apply Finset.sum_le_sum
        intro v hv
        exact card_dot_pureTensor_eq_one_ge _ (Finset.mem_filter.mp hv).2
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hs : 0 < imageSize R := Nat.card_pos
  have hcnt : (imageSize R - 1) * Fintype.card (First n) = imageSize R * G.card := by
    have hm := congrArg (fun z : ℕ => imageSize R * z) hsum
    simp only [Nat.mul_add] at hm
    rw [Nat.mul_comm (imageSize R) K.card, hk] at hm
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hfac : Fintype.card (Factors n) =
      Fintype.card (First n) * Fintype.card (Factors (tailDims n)) :=
    (Fintype.card_congr (factorsEquiv n).symm).trans (Fintype.card_prod _ _)
  rw [hfac, ← Nat.mul_assoc, hcnt, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hlocal

end TensorClosure

namespace TensorClosure
open OMA.S_arxiv_1809_10938
open scoped BigOperators

variable {d : ℕ} {n : Fin (d+1) → ℕ}

def basisFirst (n : Fin (d+1) → ℕ) (k : Fin (n 0)) : First n :=
  fun i => if i = k then 1 else 0

lemma basis_slice (R : Tensor n) (k : Fin (n 0)) (j : ∀ i, Fin (tailDims n i)) :
    contraction R (basisFirst n k) j = R (indicesEquiv n (k,j)) := by
  simp [contraction, basisFirst, ite_mul]

lemma contraction_ne_some (R : Tensor n) (h : R ≠ 0) : ∃ v, contraction R v ≠ 0 := by
  by_contra! hall
  apply h
  funext j
  have he := congrFun (hall (basisFirst n (j 0))) (fun i => j i.succ)
  rwa [basis_slice, show indicesEquiv n (j 0, fun i => j i.succ) = j from
    (indicesEquiv n).right_inv j] at he

lemma four_outputs (R : Tensor n) {v w : First n}
    (hv : contraction R v ≠ 0) (hw : contraction R w ≠ 0)
    (hne : contraction R v ≠ contraction R w) : 4 ≤ imageSize R := by
  classical
  let f := contraction R
  let x : f.range := ⟨f v, v, rfl⟩
  let y : f.range := ⟨f w, w, rfl⟩
  have hx : x ≠ 0 := fun h => hv (congrArg Subtype.val h)
  have hy : y ≠ 0 := fun h => hw (congrArg Subtype.val h)
  have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
  have hz : x+y ≠ 0 := by
    intro h
    exact hne ((tensor_add_eq_zero_iff _ _).mp (congrArg Subtype.val h)).symm
  have hxz : x+y ≠ x := by simpa using hy
  have hyz : x+y ≠ y := by simpa using hx
  let S : Finset f.range := {x+y,x,y,0}
  have hc : S.card = 4 := by simp [S,hx,hy,hxy,hz,hxz,hyz]
  rw [← hc]
  simpa [imageSize, f, Nat.card_eq_fintype_card] using Finset.card_le_univ S

lemma decompose_from_tail (R : Tensor n) {v : First n} {u : Factors (tailDims n)}
    (hu : contraction R v = pureTensor u)
    (hall : ∀ w, contraction R w ≠ 0 → contraction R w = contraction R v) :
    ∃ z, R = pureTensor z := by
  classical
  let c : First n := fun k => if contraction R (basisFirst n k) = 0 then 0 else 1
  refine ⟨factorsEquiv n (c,u), ?_⟩
  funext j
  let k := j 0
  let j' := fun i : Fin d => j i.succ
  have hid : indicesEquiv n (k,j') = j := (indicesEquiv n).right_inv j
  rw [← hid, ← basis_slice R k j']
  have hs : pureTensor (factorsEquiv n (c,u)) (indicesEquiv n (k,j')) =
      c k * pureTensor u j' := by unfold pureTensor; rw [Fin.prod_univ_succ]; rfl
  rw [hs]
  by_cases h : contraction R (basisFirst n k) = 0
  · simp [c, h]
  · rw [show c k = 1 from if_neg h, one_mul, hall _ h, hu]

lemma half_contractions (R : Tensor n) {v : First n} (hv : contraction R v ≠ 0) :
    Fintype.card (First n) ≤ 2 * (Finset.univ.filter (fun w : First n => contraction R w ≠ 0)).card := by
  classical
  let s := Finset.univ.filter (fun w : First n => contraction R w = 0)
  let t := Finset.univ.filter (fun w : First n => contraction R w ≠ 0)
  have hst : s.card ≤ t.card := by
    apply Finset.card_le_card_of_injOn (fun w => w+v)
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_add, (Finset.mem_filter.mp hw).2, zero_add]; exact hv⟩
    · intro x _ y _ h
      exact add_right_cancel h
  have he : s.card+t.card = Fintype.card (First n) := by
    simpa [s,t] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (First n))) (fun w => contraction R w = 0)
  change _ ≤ 2*t.card
  omega

end TensorClosure

namespace TensorClosure
open OMA.S_arxiv_1809_10938
open scoped BigOperators

lemma weight_rank_two {d : ℕ} {n : Fin (d+1) → ℕ} (R : Tensor n)
    (h : 4 ≤ imageSize R) :
    3 * Fintype.card (Factors n) ≤ 2 * 2^(d+1) * weight R := by
  let s := imageSize R
  have hh : 3*s ≤ 4*(s-1) := by dsimp [s]; omega
  have h1 := Nat.mul_le_mul_right (Fintype.card (Factors n)) hh
  have h2 := Nat.mul_le_mul_left 4 (rank_weight R)
  have he : s * (3 * Fintype.card (Factors n)) ≤ s * (2 * 2^(d+1) * weight R) := by
    calc
      _ = 3*s*Fintype.card (Factors n) := by ring
      _ ≤ _ := h1
      _ = 4*((imageSize R-1)*Fintype.card (Factors n)) := by dsimp [s]; ring
      _ ≤ _ := h2
      _ = _ := by dsimp [s]; rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_left he (by dsimp [s]; omega)

lemma character_weight {e : ℕ} {m : Fin e → ℕ} (R : Tensor m) :
    ∑ u : Factors m, chi R (pureTensor u) =
      Fintype.card (Factors m) - 2 * (weight R : ℝ) := by
  classical
  have hi (u : Factors m) : chi R (pureTensor u) =
      1 - 2*(if dot R (pureTensor u) = 1 then 1 else 0 : ℝ) := by
    unfold chi
    rcases zmod2_eq_zero_or_one (dot R (pureTensor u)) with h | h <;> norm_num [h]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [weight, Finset.sum_boole]

/-- Squared unnormalised Walsh coefficient. -/
noncomputable def energy {e : ℕ} {m : Fin e → ℕ} (a : Finset (Tensor m)) (R : Tensor m) : ℝ :=
  (∑ x ∈ a, chi R x)^2

/-- Two-band Fourier estimate. The zero character is excluded from the low-weight mass. -/
theorem spectral_localization {e : ℕ} {m : Fin e → ℕ} {η : ℝ}
    (A : Set (Tensor m)) (hA : ClosedAt A η)
    (low : Tensor m → Prop) [DecidablePred low]
    (gap : ∀ R : Tensor m, R ≠ 0 → ¬low R →
      3 * Fintype.card (Factors m) ≤ 2 * 2^e * weight R) :
    let a := (Set.toFinite A).toFinset
    let M : ℝ := Fintype.card (Factors m)
    let U : ℝ := ({u : Factors m | ∀ i, u i ≠ 0}.ncard : ℝ)
    (3*M - (2:ℝ)^e*(1-η)*U) * Fintype.card (Tensor m) * a.card ≤
      M*(3 * (a.card : ℝ)^2 +
        ∑ R ∈ Finset.univ.filter (fun R : Tensor m => R ≠ 0 ∧ low R), energy a R) := by
  classical
  let a := (Set.toFinite A).toFinset
  let N : ℝ := Fintype.card (Tensor m)
  let M : ℝ := Fintype.card (Factors m)
  let q : ℝ := (2:ℝ)^e
  let L (R : Tensor m) := R ≠ 0 ∧ low R
  let ev (R : Tensor m) := ∑ u : Factors m, chi R (pureTensor u)
  let U : ℝ := ({u : Factors m | ∀ i, u i ≠ 0}.ncard : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have he (R : Tensor m) : q * ev R ≤ (q-3)*M +
      (if L R then M else 0) + (if R=0 then 3*M else 0) := by
    by_cases hz : R=0
    · subst R
      have hv : ev 0 = M := by simp [ev, M, chi_zero_left]
      simp [hv, L]
      ring_nf
      rfl
    · rw [if_neg hz]
      have hv : ev R = M - 2*(weight R : ℝ) := character_weight R
      rw [hv]
      by_cases hl : low R
      · rw [if_pos (show L R from ⟨hz,hl⟩)]
        have h : M ≤ q*(weight R : ℝ) := by
          dsimp [M,q,weight]
          exact_mod_cast card_dot_pureTensor_eq_one_ge R hz
        linarith
      · rw [if_neg (show ¬L R from fun h => hl h.2)]
        have h : 3*M ≤ 2*q*(weight R : ℝ) := by
          dsimp [M,q]
          exact_mod_cast gap R hz hl
        linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Tensor m)))
    (fun R _ => mul_le_mul_of_nonneg_left (he R) (sq_nonneg (∑ x ∈ a, chi R x)))
  have he0 : energy a 0 = (a.card : ℝ)^2 := by simp [energy, chi_zero_left]
  have htotal : ∑ R : Tensor m, energy a R = N*(a.card : ℝ) := parseval a
  let Lmass := ∑ R ∈ Finset.univ.filter L, energy a R
  have hmass : ∑ R : Tensor m, energy a R * (if L R then M else 0) = Lmass*M := by
    dsimp only [Lmass]
    rw [Finset.sum_mul, Finset.sum_filter]; simp [mul_ite, L]
  have hzero : ∑ R : Tensor m, energy a R * (if R=0 then 3*M else 0) =
      (a.card : ℝ)^2*(3*M) := by simp [mul_ite, he0]
  have hend : (∑ R : Tensor m, energy a R * ((q-3)*M +
      (if L R then M else 0) + (if R=0 then 3*M else 0))) =
      N*a.card*((q-3)*M) + Lmass*M + (a.card : ℝ)^2*(3*M) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, htotal, hmass, hzero]
  change (∑ R : Tensor m, energy a R * (q * ev R)) ≤ ∑ R : Tensor m, energy a R * ((q-3)*M +
      (if L R then M else 0) + (if R=0 then 3*M else 0)) at hsum
  rw [show (∑ R : Tensor m, energy a R * (q * ev R)) =
        q * ∑ R : Tensor m, energy a R * ev R by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring,
      hend] at hsum
  have hc := convolution_identity a
  change (∑ R : Tensor m, energy a R * ev R) = N * _ at hc
  rw [hc] at hsum
  have hclosed := closed_exact A hA
  change (M-(1-η)*U)*(a.card : ℝ) ≤ _ at hclosed
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hclosed hN) hq
  have hf := hmul.trans hsum
  change (3*M-q*(1-η)*U)*N*a.card ≤ M*(3*(a.card : ℝ)^2 + Lmass)
  linarith

end TensorClosure

namespace TensorClosure
open OMA.S_arxiv_1809_10938
open scoped BigOperators

/-- Every nonzero frequency outside the Segre cone has at least three halves the minimum weight. -/
theorem nonpure_weight : ∀ {e : ℕ} {m : Fin e → ℕ} (R : Tensor m), R ≠ 0 →
    (¬ ∃ z, R = pureTensor z) →
    3 * Fintype.card (Factors m) ≤ 2 * 2^e * weight R := by
  intro e
  induction e with
  | zero =>
    intro m R hR hnon
    exfalso
    apply hnon
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    funext j
    have hu : ∀ j' : (∀ i, Fin (m i)), j' = j := by
      intro j'; funext i; exact Fin.elim0 i
    have hne : R j ≠ 0 := by
      intro h; apply hR; funext j'; rw [hu j',h]; rfl
    simpa [pureTensor] using (zmod2_eq_zero_or_one (R j)).resolve_left hne
  | succ d ih =>
    intro n R hR hnon
    by_cases h4 : 4 ≤ imageSize R
    · exact weight_rank_two R h4
    obtain ⟨v,hv⟩ := contraction_ne_some R hR
    have hall : ∀ w, contraction R w ≠ 0 → contraction R w = contraction R v := by
      intro w hw
      by_contra hne
      exact h4 (four_outputs R hw hv hne)
    have ht : ¬∃ z, contraction R v = pureTensor z := by
      rintro ⟨u,hu⟩
      exact hnon (decompose_from_tail R hu hall)
    let G := Finset.univ.filter (fun w : First n => contraction R w ≠ 0)
    have hg : Fintype.card (First n) ≤ 2*G.card := half_contractions R hv
    have htail := ih (contraction R v) hv ht
    have hsum : G.card * (3*Fintype.card (Factors (tailDims n))) ≤
        (2*2^d)*weight R := by
      rw [weight_split, Finset.mul_sum]
      calc
        _ = ∑ _w ∈ G, 3 * Fintype.card (Factors (tailDims n)) := by simp
        _ ≤ ∑ w ∈ G, 2 * 2^d * weight (contraction R w) := by
          apply Finset.sum_le_sum
          intro w hw
          rw [hall w (Finset.mem_filter.mp hw).2]
          exact htail
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hfac := (Fintype.card_congr (factorsEquiv n).symm).trans (Fintype.card_prod _ _)
    rw [hfac, pow_succ]
    calc
      _ = Fintype.card (First n) * (3*Fintype.card (Factors (tailDims n))) := by ring
      _ ≤ (2*G.card) * (3*Fintype.card (Factors (tailDims n))) := Nat.mul_le_mul_right _ hg
      _ = 2 * (G.card*(3*Fintype.card (Factors (tailDims n)))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 hsum
      _ = _ := by ring

/-- Walsh mass on all nonzero *pure* frequencies. -/
noncomputable def pureMass {e : ℕ} {m : Fin e → ℕ} (a : Finset (Tensor m)) : ℝ := by
  classical
  exact ∑ R ∈ Finset.univ.filter (fun R : Tensor m => R ≠ 0 ∧ ∃ z, R = pureTensor z),
    energy a R

theorem pure_localization {e : ℕ} {m : Fin e → ℕ} {η : ℝ}
    (A : Set (Tensor m)) (hA : ClosedAt A η) :
    let a := (Set.toFinite A).toFinset
    let M : ℝ := Fintype.card (Factors m)
    let U : ℝ := ({u : Factors m | ∀ i, u i ≠ 0}.ncard : ℝ)
    (3*M - (2:ℝ)^e*(1-η)*U) * Fintype.card (Tensor m) * a.card ≤
      M*(3 * (a.card : ℝ)^2 + pureMass a) := by
  classical
  exact spectral_localization A hA (fun R => ∃ z, R = pureTensor z) nonpure_weight

end TensorClosure

namespace TensorClosure
open OMA.S_arxiv_1809_10938
open scoped BigOperators

lemma pure_pairing {d : ℕ} {n : Fin d → ℕ} (x u : Factors n) :
    dot (pureTensor x) (pureTensor u) = ∏ i, ∑ k, u i k * x i k := by
  rw [Fintype.prod_sum]
  unfold dot pureTensor
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact mul_comm _ _

theorem pure_weight {d : ℕ} {n : Fin d → ℕ} (x : Factors n)
    (hx : pureTensor x ≠ 0) : 2^d * weight (pureTensor x) = Fintype.card (Factors n) := by
  classical
  have hn (i : Fin d) : x i ≠ 0 := by
    intro hi
    apply hx
    funext j
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  let good (i : Fin d) := Finset.univ.filter (fun v : Fin (n i) → ZMod 2 =>
    ∑ k, v k*x i k = 1)
  have he : Finset.univ.filter (fun u : Factors n =>
      dot (pureTensor x) (pureTensor u) = 1) = Fintype.piFinset good := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, good,
      pure_pairing]
    constructor
    · intro h i
      apply (zmod2_eq_zero_or_one _).resolve_left
      intro hi
      have hz := Finset.prod_eq_zero (s := (Finset.univ : Finset (Fin d)))
        (f := fun i => ∑ k, u i k*x i k) (Finset.mem_univ i) hi
      exact zero_ne_one (hz.symm.trans h)
    · intro h; simp [h]
  unfold weight
  rw [he, Fintype.card_piFinset]
  calc
    _ = ∏ i, 2 * (good i).card := by simp [Finset.prod_mul_distrib]
    _ = ∏ i, Fintype.card (Fin (n i) → ZMod 2) := by
      exact Finset.prod_congr rfl (fun i _ => (card_linear_eq_one (x i) (hn i)).symm)
    _ = _ := (Fintype.card_pi).symm

end TensorClosure

namespace TensorClosure
open OMA.S_arxiv_1809_10938
open scoped BigOperators

/-- A nonzero frequency has minimum weight exactly on the cone of decomposable tensors. -/
theorem minimum_iff_pure {e : ℕ} {m : Fin e → ℕ} (R : Tensor m) (hR : R ≠ 0) :
    2^e * weight R = Fintype.card (Factors m) ↔ ∃ z, R = pureTensor z := by
  constructor
  · intro hm
    by_contra hn
    have hg := nonpure_weight R hR hn
    rw [Nat.mul_assoc, hm] at hg
    have : Nonempty (Factors m) := ⟨0⟩
    have := Fintype.card_pos (α := Factors m)
    omega
  · rintro ⟨z,rfl⟩; exact pure_weight z hR

/-- Conditional density bound for sets unbiased by every nonzero pure linear probe. -/
theorem balanced_density {e : ℕ} {m : Fin e → ℕ} {η : ℝ} (A : Set (Tensor m))
    (hA : ClosedAt A η)
    (balanced : ∀ z : Factors m, pureTensor z ≠ 0 →
      (∑ x ∈ (Set.toFinite A).toFinset, chi (pureTensor z) x) = 0) :
    let M : ℝ := Fintype.card (Factors m)
    let U : ℝ := ({u : Factors m | ∀ i, u i ≠ 0}.ncard : ℝ)
    (3*M - (2:ℝ)^e*(1-η)*U) * Fintype.card (Tensor m) ≤ 3*M*A.ncard := by
  classical
  let a := (Set.toFinite A).toFinset
  have ha : A.ncard = a.card := Set.ncard_eq_toFinset_card _ _
  have hpos : (0 : ℝ) < (a.card : ℝ) := by
    rw [← ha]; exact_mod_cast (Set.ncard_pos (Set.toFinite A)).mpr hA.1
  have hmass : pureMass a = 0 := by
    apply Finset.sum_eq_zero
    intro R hR
    obtain ⟨hne,z,rfl⟩ := (Finset.mem_filter.mp hR).2
    unfold energy
    rw [balanced z hne]; norm_num
  have h := pure_localization A hA
  dsimp only at h ⊢
  change _ ≤ (Fintype.card (Factors m) : ℝ)*(3*(a.card : ℝ)^2 + pureMass a) at h
  rw [hmass,add_zero] at h
  rw [ha]
  apply (mul_le_mul_iff_left₀ hpos).mp
  linarith

end TensorClosure

namespace TensorClosure
open OMA.S_arxiv_1809_10938
open scoped BigOperators

/-- Add a binary two-dimensional axis and a single coordinate form in that axis. -/
def extendBinary {e : ℕ} (R : Tensor (fun _ : Fin e => 2)) :
    Tensor (fun _ : Fin (e+1) => 2) :=
  fun j => if j 0 = 0 then R (fun i => j i.succ) else 0

lemma extend_contraction {e : ℕ} (R : Tensor (fun _ : Fin e => 2))
    (v : Fin 2 → ZMod 2) :
    contraction (extendBinary R) v = if v 0 = 0 then 0 else R := by
  funext j
  change (∑ k : Fin 2, v k * (if k = 0 then R j else 0)) = _
  rcases zmod2_eq_zero_or_one (v 0) with h | h <;> simp [h, mul_ite]

lemma weight_zero {e : ℕ} {n : Fin e → ℕ} : weight (0 : Tensor n) = 0 := by
  simp [weight, dot_zero_left]

lemma extend_weight {e : ℕ} (R : Tensor (fun _ : Fin e => 2)) :
    weight (extendBinary R) = 2*weight R := by
  rw [weight_split]
  simp_rw [extend_contraction]
  have h (v : Fin 2 → ZMod 2) : weight (if v 0 = 0 then (0 : Tensor (fun _ : Fin e => 2)) else R) =
      if v 0 ≠ 0 then weight R else 0 := by
    by_cases hz : v 0 = 0 <;> simp [hz, weight_zero]
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun v : Fin 2 → ZMod 2 => v 0 ≠ 0)).card = 2 := by decide
  rw [hc]; norm_num

def diagonalBinary : Tensor (fun _ : Fin 2 => 2) := fun j => if j 0 = j 1 then 1 else 0

/-- The factor 3/2 is attained in every order at least two, with every axis of dimension two.
The witness is the binary identity matrix times one coordinate form in each additional axis. -/
theorem sharp_gap (k : ℕ) :
    ∃ R : Tensor (fun _ : Fin (k+2) => 2),
      weight R = 6*2^k ∧ Fintype.card (Factors (fun _ : Fin (k+2) => 2)) = 16*4^k := by
  induction k with
  | zero =>
    refine ⟨diagonalBinary, ?_, ?_⟩ <;> decide
  | succ k ih =>
    obtain ⟨R,hw,hm⟩ := ih
    refine ⟨extendBinary R, ?_, ?_⟩
    · rw [extend_weight, hw, pow_succ]; ring
    · have hfac := (Fintype.card_congr (factorsEquiv (fun _ : Fin ((k+2)+1) => 2)).symm).trans
          (Fintype.card_prod _ _)
      change Fintype.card (Factors (fun _ : Fin ((k+2)+1) => 2)) = _
      rw [hfac]
      change Fintype.card (Fin 2 → ZMod 2) * Fintype.card (Factors (fun _ : Fin (k+2) => 2)) = _
      rw [hm, show Fintype.card (Fin 2 → ZMod 2) = 4 by decide, pow_succ]; ring
end TensorClosure

#oma_guard proof TensorClosure.rank_weight TensorBounds.contractionBound
#oma_guard proof TensorClosure.nonpure_weight TensorBounds.secondWeight
#oma_guard proof TensorClosure.minimum_iff_pure TensorBounds.minimizers
#oma_guard proof TensorClosure.pure_localization TensorBounds.localization
#oma_guard proof TensorClosure.balanced_density TensorBounds.density
#oma_guard proof TensorClosure.sharp_gap TensorBounds.sharp
#print axioms TensorClosure.sharp_gap
#print axioms TensorClosure.rank_weight
#print axioms TensorClosure.nonpure_weight
#print axioms TensorClosure.minimum_iff_pure
#print axioms TensorClosure.pure_localization
#print axioms TensorClosure.balanced_density
