import OMAStatements.S_mo_362954

/-!
# A local block obstruction for MathOverflow 362954

Credit: @Deldor14. Motivated by the classical imprimitivity theorem
for distance-transitive graphs (Smith, see *Prospective classification
of distance-transitive graphs*, Theorem 1.3). Only transitivity up to K
is used here. When the diameter exceeds K, a block meeting a sphere
of radius 1 through K forces one of three alternatives: the universal
relation, the bipartition, or valency at most two. The argument shifts
a geodesic by one edge, without assuming transitivity on paths.
-/
namespace OMA.R_mo_362954_R2
open OMA.S_mo_362954 SimpleGraph

/-- At most two neighbors at one vertex suffice in the arc-transitive case. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → KDistTrans G 1 →
    (∃ v a b, ∀ z, G.Adj v z → z = a ∨ z = b) → DistTrans G

/-- A proper block relation containing distance two gives the two color classes. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → KDistTrans G 1 →
    (∃ a b, G.dist a b = 3) →
    ∀ R : Fin n → Fin n → Prop, Equivalence R →
      (∀ a b, G.Adj a b → ¬ R a b) → (∀ a b, G.dist a b = 2 → R a b) →
      ∃ c : Fin n → Bool, (∀ a b, R a b ↔ c a = c b) ∧
        ∀ a b, G.Adj a b → c a ≠ c b

/-- Remaining case. Apart from the bipartition, each proper system of
blocks has minimum within-block distance strictly greater than K. -/
def H3 : Prop :=
  ∃ K : ℕ, 2 ≤ K ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    KDistTrans G K → (∃ x y, K < G.dist x y) →
    (∀ R : Fin n → Fin n → Prop, Equivalence R →
      (∀ (σ : G ≃g G) a b, R a b → R (σ a) (σ b)) → (∃ a b, ¬ R a b) →
      (∀ a b, R a b → a ≠ b → K < G.dist a b) ∨
      ∃ c : Fin n → Bool, (∀ a b, R a b ↔ c a = c b) ∧
        ∀ a b, G.Adj a b → c a ≠ c b) → DistTrans G

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem before (hc : G.Connected) {a b : Fin n} {i : ℕ}
    (h : G.dist a b = i+1) : ∃ p, G.Adj b p ∧ G.dist a p = i := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist b a
  rw [dist_comm, h] at hw
  cases w with
  | nil => simp at hw
  | @cons _ p _ e w =>
    have hpa := G.dist_le w
    rw [dist_comm] at hpa
    have ht := hc.dist_triangle (u := a) (v := p) (w := b)
    rw [dist_eq_one_iff_adj.mpr e.symm] at ht
    simp only [Walk.length_cons] at hw
    exact ⟨p, e, by omega⟩

private theorem truncate (hc : G.Connected) {a b : Fin n} {t : ℕ}
    (h : t ≤ G.dist a b) : ∃ y, G.dist a y = t := by
  generalize he : G.dist a b = m at h
  induction m generalizing b with
  | zero => exact ⟨a, by rw [dist_self]; omega⟩
  | succ m ih =>
    by_cases eq : t = m+1
    · exact ⟨b, he.trans eq.symm⟩
    obtain ⟨p, _, hp⟩ := before hc he
    exact ih (b := p) hp (by omega)

theorem preserve (hc : G.Connected) (σ : G ≃g G) (a b : Fin n) :
    G.dist (σ a) (σ b) = G.dist a b := by
  have one (τ : G ≃g G) (x y : Fin n) : G.dist (τ x) (τ y) ≤ G.dist x y := by
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x y
    exact (G.dist_le (w.map τ.toHom)).trans_eq ((Walk.length_map τ.toHom w).trans hw)
  exact le_antisymm (one σ a b) (by simpa using one σ.symm (σ a) (σ b))

private theorem propagate {R : Fin n → Fin n → Prop} (er : Equivalence R)
    (edges : ∀ a b, G.Adj a b → R a b) {a b : Fin n} (w : G.Walk a b) :
    R a b := by
  induction w with
  | nil => exact er.refl _
  | cons h _ ih => exact er.trans (edges _ _ h) ih

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_362954.main := by
  intro thin bip core
  obtain ⟨K, hk, goal⟩ := core
  refine ⟨K, fun n G hc tr => ?_⟩
  have arc : KDistTrans G 1 := fun a b c d h eq => tr a b c d (by omega) eq
  by_cases far : ∃ x y, K < G.dist x y
  case neg => exact fun a b c d eq => tr a b c d (le_of_not_gt fun h => far ⟨a,b,h⟩) eq
  by_cases low : ∃ v a b, ∀ z, G.Adj v z → z = a ∨ z = b
  · exact thin n G hc arc low
  apply goal n G hc tr far
  intro R er inv proper
  have orbit {a b : Fin n} (hr : R a b) (h : G.dist a b ≤ K) (x y : Fin n)
      (e : G.dist x y = G.dist a b) : R x y := by
    obtain ⟨σ, rfl, rfl⟩ := tr a b x y h e.symm
    exact inv σ _ _ hr
  have sep (a b : Fin n) (ha : G.Adj a b) (hr : R a b) : False := by
    have he := dist_eq_one_iff_adj.mpr ha
    obtain ⟨x,y,hxy⟩ := proper
    exact hxy (propagate er (G := G) (fun u v huv =>
      orbit hr (by omega) u v ((dist_eq_one_iff_adj.mpr huv).trans he.symm))
      (hc x y).some)
  obtain ⟨s,t,ht⟩ := far
  by_cases two : ∃ x y, G.dist x y = 2 ∧ R x y
  · obtain ⟨x,y,hd,hr⟩ := two
    obtain ⟨z,hz⟩ := truncate hc (a := s) (b := t) (t := 3) (by omega)
    exact Or.inr (bip n G hc arc ⟨s,z,hz⟩ R er sep fun a b hab =>
      orbit hr (by omega) a b (hab.trans hd.symm))
  have unique {v a b : Fin n} (ha : G.Adj v a) (hb : G.Adj v b) (hr : R a b) :
      a = b := by
    have h := hc.dist_triangle (u := a) (v := v) (w := b)
    rw [dist_eq_one_iff_adj.mpr ha.symm, dist_eq_one_iff_adj.mpr hb] at h
    have h1 : G.dist a b ≠ 1 := fun e => sep a b (dist_eq_one_iff_adj.mp e) hr
    have h2 : G.dist a b ≠ 2 := fun e => two ⟨a,b,e,hr⟩
    exact hc.dist_eq_zero_iff.mp (by omega)
  left
  intro a b hr hab
  by_contra! h
  apply low
  let i := G.dist a b
  have pos : 0 < i := hc.pos_dist_of_ne hab
  have same (x y : Fin n) (e : G.dist x y = i) := orbit hr h x y e
  change i ≤ K at h
  obtain ⟨w,hw⟩ := truncate hc (a := s) (b := t) (t := i+1) (by omega)
  obtain ⟨v,wv,hv⟩ := before hc hw
  obtain ⟨u,su,hu⟩ := before hc (a := v) (b := s) (i := i-1)
    (by rw [dist_comm,hv]; omega)
  rw [dist_comm] at hu
  have near (x y z : Fin n) (e : G.Adj x y) : G.dist x z ≤ 1 + G.dist y z := by
    simpa only [dist_eq_one_iff_adj.mpr e] using
      hc.dist_triangle (u := x) (v := y) (w := z)
  have last : G.dist u w = i := by
    have h₀ := near s u w su
    have h₁ := hc.dist_triangle (u := u) (v := v) (w := w)
    rw [dist_eq_one_iff_adj.mpr wv.symm] at h₁
    omega
  obtain ⟨σ,hs,hm⟩ := tr s v u w (by omega) (hv.trans last.symm)
  refine ⟨v, σ.symm v, w, fun z vz => ?_⟩
  rcases vz.diff_dist_adj (u := s) with e|e|e
  · exact (sep v z vz (er.trans (er.symm (same s v hv)) (same s z (e.trans hv)))).elim
  · right
    have h₀ := near s u z su
    have h₁ := hc.dist_triangle (u := u) (v := v) (w := z)
    rw [dist_eq_one_iff_adj.mpr vz] at h₁
    exact unique vz wv.symm (er.trans (er.symm (same u z (by omega))) (same u w last))
  · left
    have mapped := σ.map_adj_iff.mpr vz
    rw [hm] at mapped
    have h₀ := preserve hc σ s z
    rw [hs] at h₀
    have h₁ := near s u (σ z) su
    have h₂ := hc.dist_triangle (u := s) (v := σ z) (w := w)
    rw [dist_eq_one_iff_adj.mpr mapped.symm] at h₂
    have eq := unique mapped wv (er.trans (er.symm (same s (σ z) (by omega))) (same s v hv))
    simpa using congrArg σ.symm eq

end OMA.R_mo_362954_R2
