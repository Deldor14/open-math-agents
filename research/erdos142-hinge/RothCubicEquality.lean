import RothCubicRank

open Finset Erdos142CubicRank
open scoped Classical
namespace Erdos142CubicEquality

def LocalMinAt (F : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : Prop :=
  ∀ a b c, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=x+y+z → F x y z ≤ F a b c

/-- Strict equality case in the occupied-edge argument. -/
theorem occupied_equal {D A B C AB AC BC H x y z : ℝ} (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z)
    (hab : 0 ≤ AB) (hac : 0 ≤ AC) (hbc : 0 ≤ BC) (hH : 15/4 ≤ H)
    (opt : LocalMinAt (localCost D A B C AB AC BC H) x y z) : x=y ∧ y=z := by
  let F := localCost D A B C AB AC BC H
  have hy := hx.trans_le xy
  have hz := hy.trans_le yz
  by_cases big : x+y ≤ z
  · have h₁ : F x y z ≤ F (x+y) 0 z := opt _ _ _ (by linarith) le_rfl hz.le (by ring)
    have h₂ : F x y z ≤ F 0 (x+y) z := opt _ _ _ le_rfl (by linarith) hz.le (by ring)
    have drop : 0 < H*z-3*(x+y)+AB := by nlinarith [mul_nonneg (sub_nonneg.mpr hH) hz.le]
    have iden : (x+y)*F x y z - (x*F (x+y) 0 z+y*F 0 (x+y) z) =
        (x+y)*x*y*(H*z-3*(x+y)+AB) := by dsimp [F,localCost]; ring
    have pos := mul_pos (mul_pos (mul_pos (add_pos hx hy) hx) hy) drop
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h₁),mul_nonneg hy.le (sub_nonneg.mpr h₂)]
  · let t := (x+y+z)/2
    have ht : 0<t := by dsimp [t]; linarith
    have tx : 0<t-x := by dsimp [t]; linarith
    have ty : 0<t-y := by dsimp [t]; linarith
    have tz : 0<t-z := by dsimp [t]; linarith
    have eq : t+t=x+y+z := by dsimp [t]; ring
    have f₁ : F x y z ≤ F 0 t t := opt _ _ _ le_rfl ht.le ht.le (by linarith)
    have f₂ : F x y z ≤ F t 0 t := opt _ _ _ ht.le le_rfl ht.le (by linarith)
    have f₃ : F x y z ≤ F t t 0 := opt _ _ _ ht.le ht.le le_rfl (by linarith)
    have h₁ := mul_nonneg tx.le (sub_nonneg.mpr f₁)
    have h₂ := mul_nonneg ty.le (sub_nonneg.mpr f₂)
    have h₃ := mul_nonneg tz.le (sub_nonneg.mpr f₃)
    have pair : 0 ≤ AB*(t-x)*(t-y)+AC*(t-x)*(t-z)+BC*(t-y)*(t-z) := by positivity
    have he : 0 ≤ (H-15/4)*x*y*z := by positivity [sub_nonneg.mpr hH]
    have slack : x^3+y^3+z^3+15/4*x*y*z ≤ 2*t^3 := by
      by_contra! h
      have hpos := mul_pos ht (show 0 < x^3+y^3+z^3+H*x*y*z-2*t^3+
          (AB*(t-x)*(t-y)+AC*(t-x)*(t-z)+BC*(t-y)*(t-z)) by linarith)
      dsimp [F,localCost,t] at h₁ h₂ h₃ hpos
      linarith only [h₁,h₂,h₃,hpos]
    have p := mul_nonneg (sq_nonneg (z-y)) (show 0 ≤ z+y-x by linarith)
    have q := mul_nonneg (mul_nonneg hx.le (sub_nonneg.mpr xy)) (sub_nonneg.mpr (xy.trans yz))
    dsimp [t] at slack
    have yze : y=z := by
      by_contra! h
      have j := mul_pos (sq_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne yz h))) (show 0<z+y-x by linarith)
      nlinarith
    subst z
    refine ⟨?_,rfl⟩
    by_contra! h
    have j := mul_pos hx (sq_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne xy h)))
    nlinarith

/-- Deleting any of the three equally weighted sites keeps the same global price. -/
theorem equal_reset {D A B C AB AC BC H x : ℝ} (hx : 0 < x)
    (hab : 0 ≤ AB) (hac : 0 ≤ AC) (hbc : 0 ≤ BC) (hH : 15/4 ≤ H)
    (opt : LocalMinAt (localCost D A B C AB AC BC H) x x x) :
    localCost D A B C AB AC BC H 0 (3*x/2) (3*x/2) = localCost D A B C AB AC BC H x x x := by
  let F := localCost D A B C AB AC BC H
  let t := 3*x/2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h₁ : F x x x ≤ F 0 t t := opt _ _ _ le_rfl ht ht (by dsimp [t]; ring)
  have h₂ : F x x x ≤ F t 0 t := opt _ _ _ ht le_rfl ht (by dsimp [t]; ring)
  have h₃ : F x x x ≤ F t t 0 := opt _ _ _ ht ht le_rfl (by dsimp [t]; ring)
  have hH' := mul_nonneg (sub_nonneg.mpr hH) (pow_nonneg hx.le 3)
  have pairs := mul_nonneg (add_nonneg (add_nonneg hab hac) hbc) (sq_nonneg x)
  apply le_antisymm _ h₁
  change F 0 t t ≤ F x x x
  dsimp [F,localCost,t] at *
  linarith only [h₂,h₃,hH',pairs]

variable {α : Type*} [DecidableEq α]

def Minimum (V : Finset α) (E : Finset (Finset α)) (w : α → ℝ) : Prop :=
  ∀ v : α → ℝ, (∀ i, 0 ≤ v i) → (∑ i ∈ V, v i)=(∑ i ∈ V, w i) → cost V E w ≤ cost V E v

private theorem lift_local (V : Finset α) (E : Finset (Finset α)) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (opt : Minimum V E w)
    (a b c : α) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z = w a+w b+w c →
      (∀ i, 0 ≤ update3 a b c w x y z i) ∧
      (∑ i ∈ V, update3 a b c w x y z i) = (∑ i ∈ V, w i) ∧
      cost V E w ≤ cost V E (update3 a b c w x y z) := by
  intro x y z hx hy hz hm
  have original : update3 a b c w (w a) (w b) (w c) = w := by simp [update3]
  have hnn : ∀ i, 0 ≤ update3 a b c w x y z i := by
    intro i
    simp only [update3,Function.update_apply]
    split_ifs <;> first | assumption | exact hw _
  have mass : (∑ i ∈ V, update3 a b c w x y z i) = ∑ i ∈ V, w i := by
    have eq₁ := sum_three V a b c ha hb hc ab ac bc w id x y z
    have eq₂ := sum_three V a b c ha hb hc ab ac bc w id (w a) (w b) (w c)
    rw [original] at eq₂
    dsimp at eq₁ eq₂
    linarith
  exact ⟨hnn,mass,opt _ hnn mass⟩

/-- All positive vertices on one occupied edge of any global minimum have equal weight. -/
theorem edge_constant (V : Finset α) (E : Finset (Finset α)) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (opt : Minimum V E w) {e : Finset α}
    (he : e ∈ E) (size : e.card=3) (inside : e ⊆ V.filter (fun i => 0<w i)) :
    ∀ i ∈ e, ∀ j ∈ e, w i = w j := by
  obtain ⟨a,b,c,ab,ac,bc,xy,yz,rfl⟩ := sort_three e w size
  have ha := mem_filter.mp (inside (show a ∈ ({a,b,c}:Finset α) by simp))
  have hb := mem_filter.mp (inside (show b ∈ ({a,b,c}:Finset α) by simp))
  have hc := mem_filter.mp (inside (show c ∈ ({a,b,c}:Finset α) by simp))
  obtain ⟨D,A,B,C,AB,AC,BC,H,hab,hac,hbc,hH,eqn⟩ :=
    triple_representation V E w hw a b c ha.1 hb.1 hc.1 ab ac bc he
  have base := eqn (w a) (w b) (w c)
  simp only [update3, Function.update_eq_self] at base
  have loc : LocalMinAt (localCost D A B C AB AC BC H) (w a) (w b) (w c) := by
    intro x y z hx hy hz hm
    rw [← base, ← eqn]
    exact (lift_local V E w hw opt a b c ha.1 hb.1 hc.1 ab ac bc x y z hx hy hz hm).2.2
  obtain ⟨h₁,h₂⟩ := occupied_equal ha.2 xy yz hab hac hbc hH loc
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | rfl | grind

private theorem reset_edge (V : Finset α) (E : Finset (Finset α)) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (opt : Minimum V E w)
    (a b c : α) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (edge : {a,b,c} ∈ E)
    (pos : 0<w a) (h₁ : w a=w b) (h₂ : w a=w c) :
    let u := update3 a b c w 0 (3*w a/2) (3*w a/2)
    (∀ i, 0 ≤ u i) ∧ Minimum V E u := by
  obtain ⟨D,A,B,C,AB,AC,BC,H,hab,hac,hbc,hH,eqn⟩ :=
    triple_representation V E w hw a b c ha hb hc ab ac bc edge
  have base := eqn (w a) (w b) (w c)
  simp only [update3, Function.update_eq_self] at base
  rw [← h₁, ← h₂] at base
  have loc : LocalMinAt (localCost D A B C AB AC BC H) (w a) (w a) (w a) := by
    intro x y z hx hy hz hm
    rw [← base, ← eqn]
    exact (lift_local V E w hw opt a b c ha hb hc ab ac bc x y z hx hy hz (by linarith)).2.2
  have eqCost := (eqn 0 (3*w a/2) (3*w a/2)).trans ((equal_reset pos hab hac hbc hH loc).trans base.symm)
  obtain ⟨nn,mass,_⟩ := lift_local V E w hw opt a b c ha hb hc ab ac bc
    0 (3*w a/2) (3*w a/2) le_rfl (by positivity) (by positivity) (by linarith)
  exact ⟨nn, fun v hv hm => eqCost.le.trans (opt v hv (hm.trans mass))⟩

/-- The positive support of every exact minimum induces a matching for the actual
global sharp cubic, on any finite triple system. -/
theorem disjoint_at_minimum (V : Finset α) (E : Finset (Finset α)) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (opt : Minimum V E w) {e f : Finset α} (he : e ∈ E) (hf : f ∈ E)
    (es : e.card=3) (fs : f.card=3) (ep : e ⊆ V.filter (fun i => 0<w i))
    (fp : f ⊆ V.filter (fun i => 0<w i)) (neq : e ≠ f) : Disjoint e f := by
  classical
  have ens : ¬e ⊆ f := fun sub => neq (eq_of_subset_of_card_le sub (by omega))
  have fns : ¬f ⊆ e := fun sub => neq (eq_of_subset_of_card_le sub (by omega)).symm
  obtain ⟨a,ha,haf⟩ := not_subset.mp ens
  obtain ⟨j,hj,hje⟩ := not_subset.mp fns
  have sz : (e.erase a).card=2 := by rw [card_erase_of_mem ha,es]
  obtain ⟨b,c,bc,rest⟩ := card_eq_two.mp sz
  have ee : e={a,b,c} := by rw [←insert_erase ha,rest]
  have ab : a≠b := by
    have hb : b ∈ e.erase a := by simp [rest]
    exact (mem_erase.mp hb).1.symm
  have ac : a≠c := by
    have hc : c ∈ e.erase a := by simp [rest]
    exact (mem_erase.mp hc).1.symm
  have eb : b ∈ e := by simp [ee]
  have ec : c ∈ e := by simp [ee]
  have abase := mem_filter.mp (ep ha)
  have const := edge_constant V E w hw opt he es ep
  have h₁ := const a ha b eb
  have h₂ := const a ha c ec
  let u := update3 a b c w 0 (3*w a/2) (3*w a/2)
  obtain ⟨hu,umin⟩ := reset_edge V E w hw opt a b c abase.1 (mem_filter.mp (ep eb)).1
    (mem_filter.mp (ep ec)).1 ab ac bc (ee ▸ he) abase.2 h₁ h₂
  have unchanged (i : α) (notin : i ∉ e) : u i=w i := by
    rw [ee] at notin
    simp only [mem_insert,mem_singleton,not_or] at notin
    simp [u,update3,notin.1,notin.2.1,notin.2.2]
  have changed (i : α) (hi : i ∈ e) (n : i≠a) : u i=3*w a/2 := by
    rw [ee] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with h|rfl|rfl
    · exact (n h).elim
    · simp [u,update3,ab.symm]
    · simp [u,update3,ac.symm,bc.symm]
  have still : f ⊆ V.filter (fun i => 0<u i) := by
    intro i hi
    obtain ⟨hiV,wi⟩ := mem_filter.mp (fp hi)
    apply mem_filter.mpr
    refine ⟨hiV,?_⟩
    by_cases mem : i ∈ e
    · rw [changed i mem (fun eq => haf (eq ▸ hi))]
      linarith [abase.2]
    · rwa [unchanged i mem]
  apply Finset.disjoint_left.mpr
  intro i hi hif
  have eqBefore := edge_constant V E w hw opt hf fs fp i hif j hj
  have eqAfter := edge_constant V E u hu umin hf fs still i hif j hj
  rw [changed i hi (fun eq => haf (eq ▸ hif)),unchanged j hje] at eqAfter
  linarith [const a ha i hi,abase.2]


noncomputable def edgeSlope (E : Finset (Finset α)) (w : α → ℝ) (i : α) : ℝ :=
  ∑ e ∈ E, if i ∈ e then ∏ j ∈ e.erase i, w j else 0

/-- Coordinate derivative at an extremizer of a calibrated homogeneous cubic. -/
theorem site_stationary (V : Finset α) (E : Finset (Finset α)) (w : α → ℝ) (K : ℝ)
    (hw : ∀ i, 0≤w i) (mass : (∑ i ∈ V, w i)=1) (att : cost V E w=K)
    (low : ∀ v : α → ℝ, (∀ i, 0≤v i) → K*(∑ i ∈ V, v i)^3 ≤ cost V E v)
    {i : α} (hi : i ∈ V) (pos : 0<w i) :
    3*w i^2+(15/4)*edgeSlope E w i=3*K := by
  classical
  let F := fun t : ℝ => (w i+t)^3-w i^3+(15/4)*t*edgeSlope E w i + K-K*(1+t)^3
  have hmin : IsLocalMin F 0 := by
    filter_upwards [lt_mem_nhds (show -w i<0 by linarith)] with t ht
    let v := Function.update w i (w i+t)
    have nn : ∀ j, 0≤v j := by
      intro j
      by_cases hj : j=i
      · simp [v,hj]; linarith
      · simpa [v,hj] using hw j
    have sm : (∑ j ∈ V, v j)=1+t := by
      have hh := sum_update V w i (w i+t) id hi
      change (∑ j ∈ V, v j) = w i+t+∑ j ∈ V.erase i, w j at hh
      rw [← add_sum_erase V w hi] at mass
      linarith
    have vj := sum_update V w i (w i+t) (fun x => x^3) hi
    have wj := add_sum_erase V (fun j => w j^3) hi
    have ep : (∑ e ∈ E, ∏ j ∈ e, v j) =
        (∑ e ∈ E, ∏ j ∈ e, w j)+t*edgeSlope E w i := by
      rw [edgeSlope, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      rw [show (∏ j ∈ e, v j) = _ from prod_update e w i (w i+t)]
      by_cases mem : i ∈ e
      · rw [if_pos mem,if_pos mem,← mul_prod_erase e w mem]; ring
      · simp [mem]
    have bnd := low v nn
    rw [sm,cost,ep] at bnd
    change (∑ j ∈ V, v j^3) = (w i+t)^3+∑ j ∈ V.erase i, w j^3 at vj
    unfold cost at att
    change F 0 ≤ F t
    dsimp [F]
    linarith
  have der : HasDerivAt F (3*w i^2+(15/4)*edgeSlope E w i-3*K) 0 := by
    have d := hasDerivAt_id (0:ℝ)
    have lhs := (((((d.const_add (w i)).pow 3).sub_const (w i^3)).add
      ((d.const_mul (15/4)).mul_const (edgeSlope E w i))).add_const K)
    have rhs := ((d.const_add 1).pow 3).const_mul K
    convert! lhs.sub rhs using 1
    simp
    ring
  linarith [hmin.deriv_eq_zero, der.deriv]

def Occupied (V : Finset α) (w : α → ℝ) (e : Finset α) : Prop := e ⊆ V.filter (fun i => 0<w i)

private theorem slope_at (V : Finset α) (E : Finset (Finset α)) (w : α → ℝ)
    (hw : ∀ i, 0≤w i) (hV : ∀ e ∈ E, e ⊆ V) (h₃ : ∀ e ∈ E, e.card=3)
    (matchg : ∀ e ∈ E, ∀ f ∈ E, Occupied V w e → Occupied V w f → e≠f → Disjoint e f)
    (eqw : ∀ e ∈ E, Occupied V w e → ∀ a ∈ e, ∀ b ∈ e, w a=w b)
    (i : α) (pos : 0<w i) :
    edgeSlope E w i = if ∃ e ∈ E, i ∈ e ∧ Occupied V w e then w i^2 else 0 := by
  classical
  have vanish (e : Finset α) (he : e ∈ E) (hn : ¬Occupied V w e) :
      (if i ∈ e then ∏ j ∈ e.erase i, w j else 0)=0 := by
    split_ifs with hi
    · obtain ⟨j,hj,hneg⟩ := Finset.not_subset.mp hn
      have hjw : ¬0<w j := fun hp => hneg (mem_filter.mpr ⟨hV e he hj,hp⟩)
      exact prod_eq_zero (mem_erase.mpr ⟨fun (h : j=i) => hjw (h.symm ▸ pos),hj⟩)
        (le_antisymm (le_of_not_gt hjw) (hw j))
    · rfl
  unfold edgeSlope
  split_ifs with existsEdge
  · obtain ⟨e,he,hi,occ⟩ := existsEdge
    rw [sum_eq_single e,if_pos hi]
    · calc
        _ = ∏ _j ∈ e.erase i, w i := prod_congr rfl
          (fun j hj => eqw e he occ j (mem_of_mem_erase hj) i hi)
        _ = _ := by simp [card_erase_of_mem hi,h₃ e he]
    · intro f hf ne
      by_cases h : Occupied V w f
      · have notmem := (Finset.disjoint_left.mp (matchg e he f hf occ h ne.symm)) hi
        simp [notmem]
      · exact vanish f hf h
    · simp [he]
  · apply sum_eq_zero
    intro e he
    by_cases h : Occupied V w e
    · have notmem : i ∉ e := fun hi => existsEdge ⟨e,he,hi,h⟩
      simp [notmem]
    · exact vanish e he h

private theorem euler_sum (V : Finset α) (E : Finset (Finset α)) (w : α → ℝ)
    (hV : ∀ e ∈ E, e ⊆ V) (h₃ : ∀ e ∈ E, e.card=3) :
    (∑ i ∈ V, w i*(3*w i^2+(15/4)*edgeSlope E w i)) = 3*cost V E w := by
  classical
  have incidence : (∑ i ∈ V, w i*edgeSlope E w i) = 3*∑ e ∈ E, ∏ j ∈ e, w j := by
    simp only [edgeSlope, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    calc
      _ = ∑ i ∈ V, (if i ∈ e then ∏ j ∈ e, w j else 0) := by
        apply sum_congr rfl
        intro i _
        split_ifs with hi
        · exact mul_prod_erase e w hi
        · ring
      _ = _ := by simp [sum_ite_mem,inter_eq_right.mpr (hV e he),h₃ e he]
  calc
    _ = (3*∑ i ∈ V, w i^3)+(15/4)*∑ i ∈ V, w i*edgeSlope E w i := by
      simp only [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _; ring
    _ = _ := by rw [incidence,cost]; ring

/-- Complete cubic equality criterion with any valid homogeneous lower certificate K.
For the interval the sharp certificate is the inverse square of the Roth number. -/
theorem sharp_iff (V : Finset α) (E : Finset (Finset α)) (w : α → ℝ) (K : ℝ)
    (hV : ∀ e ∈ E, e ⊆ V) (h₃ : ∀ e ∈ E, e.card=3)
    (hw : ∀ i, 0≤w i) (mass : (∑ i ∈ V, w i)=1)
    (low : ∀ v : α → ℝ, (∀ i, 0≤v i) → K*(∑ i ∈ V, v i)^3 ≤ cost V E v) :
    cost V E w=K ↔
    (∀ e ∈ E, ∀ f ∈ E, Occupied V w e → Occupied V w f → e≠f → Disjoint e f) ∧
    ∀ i ∈ V, 0<w i →
      w i^2 = if ∃ e ∈ E, i ∈ e ∧ Occupied V w e then 4*K/9 else K := by
  classical
  constructor
  · intro att
    have opt : Minimum V E w := by
      intro v hv hm
      have b := low v hv
      rwa [hm,mass,one_pow,mul_one,←att] at b
    have matchg := fun e he f hf => disjoint_at_minimum V E w hw opt he hf (h₃ e he) (h₃ f hf)
    have eqw := fun e he => edge_constant V E w hw opt he (h₃ e he)
    refine ⟨matchg,?_⟩
    intro i hi pos
    have st := site_stationary V E w K hw mass att low hi pos
    rw [slope_at V E w hw hV h₃ matchg eqw i pos] at st
    split_ifs at st ⊢ <;> linarith
  · rintro ⟨matchg,levels⟩
    have eqw : ∀ e ∈ E, Occupied V w e → ∀ a ∈ e, ∀ b ∈ e, w a=w b := by
      intro e he occ a ha b hb
      have wa := levels a (hV e he ha) (mem_filter.mp (occ ha)).2
      have wb := levels b (hV e he hb) (mem_filter.mp (occ hb)).2
      rw [if_pos ⟨e,he,ha,occ⟩] at wa
      rw [if_pos ⟨e,he,hb,occ⟩] at wb
      nlinarith [hw a,hw b]
    have eqsum := euler_sum V E w hV h₃
    have rewriteSum : (∑ i ∈ V, w i*(3*w i^2+(15/4)*edgeSlope E w i)) =
        ∑ i ∈ V, w i*(3*K) := by
      apply sum_congr rfl
      intro i hi
      by_cases pos : 0<w i
      · have h := levels i hi pos
        rw [slope_at V E w hw hV h₃ matchg eqw i pos]
        congr 1
        split_ifs at h ⊢ <;> linarith
      · simp [le_antisymm (le_of_not_gt pos) (hw i)]
    rw [rewriteSum,←sum_mul,mass,one_mul] at eqsum
    linarith

/-- An iff for the genuine Mathlib Roth number and the progression polynomial
at every positive interval length, with both possible positive weight levels. -/
theorem interval_equality (n : ℕ) (hn : 0<n) (w : ℕ → ℝ) (hw : ∀ i, 0≤w i)
    (mass : (∑ i ∈ range n, w i)=1) :
    let V := range n
    let E := intervalEdges n
    let K := 1/(rothNumberNat n : ℝ)^2
    cost V E w=K ↔
      (∀ e ∈ E, ∀ f ∈ E, Occupied V w e → Occupied V w f → e≠f → Disjoint e f) ∧
      ∀ i ∈ V, 0<w i →
        w i^2 = if ∃ e ∈ E, i ∈ e ∧ Occupied V w e then 4*K/9 else K := by
  classical
  let r := rothNumberNat n
  have hrNat : 0<r := by
    have sf : ThreeAPFree (↑({0}:Finset ℕ) : Set ℕ) := by simp
    exact sf.le_rothNumberNat _ (by simpa using hn) (by simp)
  have hr : (0:ℝ)<r := by exact_mod_cast hrNat
  apply sharp_iff _ _ _ _ (fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).1)
    (fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2) hw mass
  intro v hv
  have b := rank_inequality (range n) (intervalEdges n)
    (fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2) r (fun S sub hfree =>
      ((interval_free n S sub).mp hfree).le_rothNumberNat _ (fun i hi => mem_range.mp (sub hi)) rfl) v hv
  change 1/(r:ℝ)^2 * _ ≤ _
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr (b.trans_eq (mul_comm _ _))

end Erdos142CubicEquality

#print axioms Erdos142CubicEquality.occupied_equal
#print axioms Erdos142CubicEquality.equal_reset
#print axioms Erdos142CubicEquality.edge_constant
#print axioms Erdos142CubicEquality.disjoint_at_minimum
#print axioms Erdos142CubicEquality.site_stationary
#print axioms Erdos142CubicEquality.sharp_iff
#print axioms Erdos142CubicEquality.interval_equality
