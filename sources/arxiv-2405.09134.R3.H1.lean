import OMAReductions.R_arxiv_2405_09134_R3

/-!
Credit: @Deldor14. A parity refinement of the centroid step in
Zaremsky's Helly argument (arXiv:2410.11993). For odd t>1 give each
point weight t-1 plus the number of opposite-parity points. The
guaranteed savings in the two classes then have identical numerators.
-/
open OMA.S_arxiv_2405_09134 Finset
namespace ParityCenter
variable {n : ℕ}

private theorem parity (x y : Lattice n) :
    (l1Distance x y : ℤ) % 2 = ((∑ i, x i) - ∑ i, y i) % 2 := by
  unfold l1Distance
  suffices ∀ I : Finset (Fin n), ((∑ i ∈ I, (x i - y i).natAbs : ℕ) : ℤ) % 2 =
      ((∑ i ∈ I, x i) - ∑ i ∈ I, y i) % 2 from this univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi,Nat.cast_add,Int.natCast_natAbs]
    rcases le_total (x i) (y i) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      omega
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    omega

private theorem average (A : Finset (Lattice n)) (w : Lattice n → ℝ)
    (hn : ∀ y, 0 ≤ w y) {W : ℝ} (mass : ∑ y ∈ A, w y = W) (hw : 0 < W)
    (x : Lattice n) :
    ∑ i, |(∑ y ∈ A, w y * (y i : ℝ)) / W - x i| ≤
      (∑ y ∈ A, w y * (l1Distance y x : ℝ)) / W := by
  have term (i : Fin n) : |(∑ y ∈ A, w y * (y i : ℝ)) / W - x i| ≤
      (∑ y ∈ A, w y * |(y i : ℝ) - x i|) / W := by
    have e : (∑ y ∈ A, w y * (y i : ℝ)) / W - x i =
        (∑ y ∈ A, w y * ((y i : ℝ) - x i)) / W := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,mass]
      field_simp
    rw [e,abs_div,abs_of_pos hw]
    apply div_le_div_of_nonneg_right _ hw.le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul,abs_of_nonneg (hn y)]
  refine (sum_le_sum (s := univ) (fun i _ => term i)).trans ?_
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,l1Distance,Nat.cast_sum]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem savings {L δ a b k : ℝ} (hL : 0 < L) (hd : δ = 0 ∨ δ = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) (hk : a+b ≤ k) :
    (L/k + δ/2) * (a*(L+δ*b) + b*(L+δ*a)) ≤ (L+δ*a)*(L+δ*b) := by
  have hp := h.trans_le hk
  have hδ : 0 ≤ δ := by rcases hd with rfl|rfl <;> norm_num
  have hm : 0 ≤ a*(L+δ*b) + b*(L+δ*a) := by positivity
  calc
    _ ≤ (L/(a+b) + δ/2) * (a*(L+δ*b) + b*(L+δ*a)) := by gcongr
    _ ≤ _ := by
      rw [← mul_le_mul_iff_right₀ h]
      field_simp
      rcases hd with rfl|rfl
      · exact le_of_eq (by ring)
      · nlinarith [mul_nonneg hL.le (sq_nonneg (a-b))]

end ParityCenter
open ParityCenter

theorem OMA.solution : OMA.R_arxiv_2405_09134_R3.H1 := by
  classical
  intro n t k ht hk S hs A sub size
  by_cases ne : A.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne]
    by_cases sn : S.Nonempty
    · obtain ⟨y,hy⟩ := sn
      refine ⟨fun i => (y i : ℝ),fun x hx => ?_,by simp⟩
      have h := hs y hy x hx
      unfold l1Distance at h
      rw [Nat.cast_sum] at h
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
      rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [not_nonempty_iff_eq_empty.mp sn]
    exact ⟨0,by simp⟩
  let δ : ℝ := if Odd t ∧ 1 < t then 1 else 0
  let L : ℝ := t - δ
  have hd : δ = 0 ∨ δ = 1 := by unfold δ; split <;> simp
  have hδ : 0 ≤ δ := by unfold δ; split <;> norm_num
  have hL : 0 < L := by
    unfold L δ
    split
    · rename_i h
      exact sub_pos.mpr (by exact_mod_cast h.2)
    simpa using (show (0 : ℝ) < t by exact_mod_cast ht)
  let P (x : Lattice n) := (∑ i, x i) % 2 = 0
  let a := ((A.filter P).card : ℝ)
  let b := ((A.filter (fun x => ¬ P x)).card : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have tot : a + b = A.card := by
    unfold a b
    exact_mod_cast card_filter_add_card_filter_not (s := A) P
  have pos : 0 < a+b := by rw [tot];exact_mod_cast ne.card_pos
  have lim : a+b ≤ k := by rw [tot];exact_mod_cast size
  let w (x : Lattice n) := if P x then L + δ*b else L + δ*a
  let W := a*(L+δ*b) + b*(L+δ*a)
  have wn (x : Lattice n) : 0 ≤ w x := by unfold w; split <;> positivity
  have mass : ∑ y ∈ A, w y = W := by
    unfold w
    rw [sum_ite]
    simp only [sum_const,nsmul_eq_mul]
    rfl
  have wp : 0 < W := by
    rw [← mass]
    exact sum_pos (fun i _ => by unfold w; split <;> positivity) ne
  let z (i : Fin n) := (∑ y ∈ A, w y * (y i : ℝ)) / W
  refine ⟨z,fun x hx => (average A w wn mass wp x).trans ?_,
    fun x hx => (average A w wn mass wp x).trans ?_⟩
  · rw [div_le_iff₀ wp,mul_comm (t:ℝ),← mass,sum_mul]
    exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hs y (sub hy) x hx) (wn y)
  have dist (y : Lattice n) (hy : y ∈ A) :
      (l1Distance y x : ℝ) ≤ t - (if P y ↔ P x then δ else 0) - (if y = x then L else 0) := by
    by_cases e : y = x
    · subst y
      simp [l1Distance,L]
    rw [if_neg e,sub_zero]
    have h := hs y (sub hy) x (sub hx)
    split
    · rename_i same
      unfold δ
      split
      · rename_i odd
        have h1 := Nat.odd_iff.mp odd.1
        have h2 := parity y x
        unfold P at same
        have h3 : l1Distance y x ≤ t := by exact_mod_cast h
        have strict : l1Distance y x + 1 ≤ t := by omega
        apply le_sub_iff_add_le.mpr
        exact_mod_cast strict
      simpa using h
    simpa using h
  have penalty : ∑ y ∈ A, w y * (if P y ↔ P x then δ else 0) =
      if P x then a*((L+δ*b)*δ) else b*((L+δ*a)*δ) := by
    by_cases px : P x
    · simp only [px,iff_true,if_true,mul_ite,mul_zero]
      rw [← sum_filter P (fun y => w y * δ),sum_congr (s₁ := A.filter P) rfl (fun y hy => show w y * δ = (L+δ*b)*δ by
        unfold w; rw [if_pos (mem_filter.mp hy).2]),sum_const,nsmul_eq_mul]
    simp only [px,iff_false,if_false,mul_ite,mul_zero]
    rw [← sum_filter (fun y => ¬ P y) (fun y => w y * δ),sum_congr (s₁ := A.filter fun y => ¬ P y) rfl (fun y hy => show w y * δ = (L+δ*a)*δ by
      unfold w; rw [if_neg (mem_filter.mp hy).2]),sum_const,nsmul_eq_mul]
  have saving : (if P x then a*((L+δ*b)*δ) else b*((L+δ*a)*δ)) + w x * L =
      (L+δ*a)*(L+δ*b) := by unfold w; split <;> ring
  have gain : (if Odd t ∧ 1 < t then ((t:ℝ)-1)/k + 1/2 else (t:ℝ)/k) =
      L/k + δ/2 := by unfold L δ; split <;> ring
  rw [gain,div_le_iff₀ wp]
  have h := sum_le_sum (s := A) fun y hy => mul_le_mul_of_nonneg_left (dist y hy) (wn y)
  simp only [mul_sub,sum_sub_distrib] at h
  rw [← sum_mul,mass,penalty,show (∑ y ∈ A, w y * (if y = x then L else 0)) = w x * L by
    simp [mul_ite,hx]] at h
  have est : (L/k+δ/2) * W ≤ (L+δ*a)*(L+δ*b) := savings hL hd ha hb pos lim
  linarith
