import Targets
import Guard

/-! MO 457553. A weighted obstruction to criticality under vertex deletions.
Credit: @Deldor14. The partition is Zhu's, as stated in Lemma 1 of
Ágnes Tóth, "On the ultimate categorical independence ratio", https://www.cs.bme.hu/~tothagi/research/ucir.pdf .
See also desk note 1664967 on the transitive case. We track both expansion
surpluses via repeated colours on complete fibres. -/
namespace TensorGap
open OMA.S_mo_457553 Finset SimpleGraph
open scoped Classical ENat
noncomputable section
variable {X Y : Type} {q : ℕ}

def free (G : SimpleGraph X) (H : SimpleGraph Y) (C : X → Y → Prop) :=
  ∀ x x' y y', G.Adj x x' → H.Adj y y' → C x y → ¬ C x' y'

def A (G : SimpleGraph X) (C : X → Y → Prop) (x : X) (y : Y) :=
  C x y ∧ ¬ ∃ x', G.Adj x x' ∧ C x' y

def B (G : SimpleGraph X) (C : X → Y → Prop) (x : X) (y : Y) :=
  C x y ∧ ∃ x', G.Adj x x' ∧ C x' y

variable {G : SimpleGraph X} {H : SimpleGraph Y} {C : X → Y → Prop}

lemma A_safe (G : SimpleGraph X) (C : X → Y → Prop) (y : Y) :
    safe G (fun x => A G C x y) :=
  fun _ x' h e f => e.2 ⟨x',h,f.1⟩

lemma B_safe (h : free G H C) (x : X) : safe H (B G C x) := by
  rintro y y' e ⟨_,u,f,huy⟩ ⟨hxy',_⟩
  exact h u x y y' f.symm e huy hxy'

lemma two_closed (h : free G H C) (x : X) (y : Y) :
    ind (closed G (fun u => A G C u y) x) + ind (closed H (B G C x) y) ≤ 1 := by
  have dis : closed G (fun u => A G C u y) x → ¬ closed H (B G C x) y := by
    rintro (ha|⟨u,hu,ha⟩) (hb|⟨v,hv,hb⟩)
    · exact ha.2 hb.2
    · obtain ⟨u,hu,huv⟩ := hb.2
      exact h x u y v hu hv ha.1 huv
    · exact ha.2 ⟨x,hu.symm,hb.1⟩
    · exact h u x y v hu.symm hv ha.1 hb.1
  unfold ind
  split_ifs <;> norm_num
  exact (dis (by assumption) (by assumption)).elim

lemma split_class (G : SimpleGraph X) (C : X → Y → Prop) (x : X) (y : Y) :
    ind (A G C x y) + ind (B G C x y) = ind (C x y) := by
  by_cases h : ∃ u, G.Adj x u ∧ C u y <;> simp [A,B,ind,h]

variable [Fintype X] [Fintype Y]

def vol (w : X → ℚ) (u : Y → ℚ) (C : X → Y → Prop) :=
  ∑ x, ∑ y, w x * u y * ind (C x y)

lemma vol_swap (w : X → ℚ) (u : Y → ℚ) (C : X → Y → Prop) :
    vol w u C = vol u w (fun y x => C x y) := by
  unfold vol
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [mul_comm (w x)]

lemma along (w : X → ℚ) (u : Y → ℚ) (s : X → Y → Prop) (r : ℚ)
    (hw : ∀ x, 1 ≤ w x) (ex : expands H u r) (hs : ∀ x, safe H (s x)) :
    r * vol w u s ≤ vol w u (fun x => closed H (s x)) := by
  unfold vol
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := mul_le_mul_of_nonneg_left (ex _ (hs x)) (show 0 ≤ w x by linarith [hw x])
  simpa only [mass, mul_sum, mul_assoc, mul_left_comm, mul_comm] using h

lemma one_class (w : X → ℚ) (u : Y → ℚ) (p r : ℚ) (hw : ∀ x, 1 ≤ w x)
    (hu : ∀ y, 1 ≤ u y) (eg : expands G w (q+p)) (eh : expands H u (q+r))
    (h : free G H C) :
    q * vol w u C + p * vol w u (A G C) + r * vol w u (B G C) ≤
      (∑ x, w x) * ∑ y, u y := by
  have ha := along u w (fun y x => A G C x y) _ hu eg (A_safe G C)
  rw [vol_swap u w, vol_swap u w] at ha
  have hb := along w u (B G C) _ hw eh (B_safe h)
  have he : vol w u (A G C) + vol w u (B G C) = vol w u C := by
    simp only [vol, ← sum_add_distrib, ← mul_add, split_class]
  rw [← he]
  calc
    _ = ((q:ℚ)+p)*vol w u (A G C) + ((q:ℚ)+r)*vol w u (B G C) := by ring
    _ ≤ _ := by
      refine le_trans (add_le_add ha hb) ?_
      rw [sum_mul]
      simp only [vol, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [← mul_add]
      exact mul_le_of_le_one_right (mul_nonneg (by linarith [hw x]) (by linarith [hu y]))
        (two_closed h x y)
end
end TensorGap

namespace TensorGap
open OMA.S_mo_457553 Finset SimpleGraph
open scoped Classical ENat
noncomputable section
variable {X Y : Type} {q : ℕ} [Fintype X] [Fintype Y]

lemma nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

lemma row_estimate (u : Y → ℚ) (hu : ∀ y, 1 ≤ u y)
    (D : Y → Prop) (s : Fin q → Y → Prop)
    (h : (∃ y, D y) ∨ ∃ i y z, y ≠ z ∧ s i y ∧ s i z) :
    2 ≤ 2 * mass u D + ∑ i, mass u (s i) := by
  have hn : ∀ t : Y → Prop, ∀ y, 0 ≤ u y * ind (t y) :=
    fun t y => mul_nonneg (by linarith [hu y]) (nonneg _)
  have hm : ∀ t : Y → Prop, 0 ≤ mass u t := fun t => sum_nonneg fun y _ => hn t y
  rcases h with ⟨y,hy⟩|⟨i,y,z,hyz,hy,hz⟩
  · have h1 : 1 ≤ mass u D := by
      refine le_trans ?_ (single_le_sum (f := fun a => u a * ind (D a))
        (fun a _ => hn D a) (mem_univ y))
      simpa [ind,hy] using hu y
    linarith [show 0 ≤ ∑ i, mass u (s i) from sum_nonneg fun i _ => hm _]
  · have h2 : 2 ≤ mass u (s i) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (f := fun a => u a * ind (s i a)) (subset_univ ({y,z} : Finset Y))
        (fun a _ _ => hn _ a))
      rw [sum_pair hyz]
      simp only [ind, hy, hz, if_true, mul_one]
      linarith [hu y,hu z]
    exact le_trans (h2.trans (single_le_sum (f := fun j => mass u (s j))
      (fun j _ => hm _) (mem_univ i))) (le_add_of_nonneg_left (by linarith [hm D]))

lemma cover (w : X → ℚ) (u : Y → ℚ) (hw : ∀ x, 1 ≤ w x) (hu : ∀ y, 1 ≤ u y)
    (D : X → Y → Prop) (s : Fin q → X → Y → Prop)
    (h : ∀ x, (∃ y, D x y) ∨ ∃ i y z, y ≠ z ∧ s i x y ∧ s i x z) :
    2 * ((∑ x, w x) - vol w u D) ≤ ∑ i, vol w u (s i) := by
  have hh := sum_le_sum (s := univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (row_estimate u hu (D x) (fun i => s i x) (h x))
      (show 0 ≤ w x by linarith [hw x]))
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hh
  have hv : ∀ C : X → Y → Prop, vol w u C = ∑ x, w x * mass u (C x) := by
    intro C
    simp only [vol,mass,mul_sum,mul_assoc]
  simp_rw [hv]
  rw [sum_comm]
  simp only [mul_sum, mul_sub]
  simp only [mass, mul_sum, mul_comm, mul_left_comm, sum_mul] at hh ⊢
  linarith

lemma repetition {G : SimpleGraph X} (ng : ¬ G.Colorable q)
    (c : X → Fin q) : ∃ x y, G.Adj x y ∧ c x = c y := by
  by_contra! h
  exact ng ⟨Coloring.mk c (fun {x y} hxy => h x y hxy)⟩

omit [Fintype X] in
lemma cover_A {G : SimpleGraph X} {H : SimpleGraph Y} (nh : ¬ H.Colorable q)
    (D : X → Y → Prop) (C : Fin q → X → Y → Prop) (h : ∀ i, free G H (C i))
    (hf : ∀ x y, ¬ D x y → ∃ i, C i x y) (x : X) :
    (∃ y, D x y) ∨ ∃ i y z, y ≠ z ∧ A G (C i) x y ∧ A G (C i) x z := by
  by_cases hx : ∃ y, D x y
  · exact Or.inl hx
  right
  push Not at hx
  choose c hc using fun y => hf x y (hx y)
  obtain ⟨y,z,hyz,he⟩ := repetition nh c
  have cz : C (c y) x z := he.symm ▸ hc z
  refine ⟨c y,y,z,hyz.ne,⟨hc y,?_⟩,⟨cz,?_⟩⟩
  · rintro ⟨a,ha,e⟩
    exact h _ x a z y ha hyz.symm cz e
  · rintro ⟨a,ha,e⟩
    exact h _ x a y z ha hyz (hc y) e

omit [Fintype Y] in
lemma cover_B {G : SimpleGraph X} (ng : ¬ G.Colorable q)
    (D : X → Y → Prop) (C : Fin q → X → Y → Prop)
    (hf : ∀ x y, ¬ D x y → ∃ i, C i x y) (y : Y) :
    (∃ x, D x y) ∨ ∃ i x z, x ≠ z ∧ B G (C i) x y ∧ B G (C i) z y := by
  by_cases hy : ∃ x, D x y
  · exact Or.inl hy
  right
  push Not at hy
  choose c hc using fun x => hf x y (hy x)
  obtain ⟨x,z,hxz,he⟩ := repetition ng c
  have cz : C (c x) z y := he.symm ▸ hc z
  exact ⟨c x,x,z,hxz.ne,⟨hc x,z,hxz,cz⟩,⟨cz,x,hxz.symm,hc x⟩⟩

end
end TensorGap

namespace TensorGap
open OMA.S_mo_457553 Finset SimpleGraph
open scoped Classical ENat
noncomputable section

theorem deletion_bound : deletion := by
  intro X Y _ _ G H q w u p r hw hu hp hr ng nh eg eh D hc
  obtain ⟨c⟩ := hc
  let d := fun x y => (x,y) ∈ D
  let C := fun (i : Fin q) (x : X) (y : Y) => ∃ h : (x,y) ∈ Dᶜ, c ⟨(x,y),h⟩ = i
  have hf : ∀ x y, ¬ d x y → ∃ i, C i x y :=
    fun x y h => ⟨_,h,rfl⟩
  have h : ∀ i, free G H (C i) := by
    rintro i x a y b hx hy ⟨j,hj⟩ ⟨l,hl⟩
    exact c.valid (v := ⟨(x,y),j⟩) (w := ⟨(a,b),l⟩) ⟨hx,hy⟩ (hj.trans hl.symm)
  have ha := cover w u hw hu d (fun i => A G (C i)) (cover_A nh d C h hf)
  have hb := cover u w hu hw (fun y x => d x y) (fun i y x => B G (C i) x y)
    (cover_B ng d C hf)
  simp_rw [vol_swap u w] at hb
  have sumC : ∑ i, vol w u (C i) = (∑ x, w x)*(∑ y, u y) - vol w u d := by
    rw [eq_sub_iff_add_eq]
    unfold vol
    rw [sum_comm]
    simp only [← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, ← mul_add]
    by_cases hxy : (x,y) ∈ D
    · simp [ind,d,C,hxy]
    · have hmem : (x,y) ∈ Dᶜ := hxy
      have ei : ∀ i, C i x y ↔ c ⟨(x,y),hmem⟩ = i :=
        fun _ => ⟨fun ⟨_,e⟩ => e,fun e => ⟨hmem,e⟩⟩
      simp [ind,d,ei,hxy]
  have budget := sum_le_sum (s := univ) fun i _ => one_class w u p r hw hu eg eh (h i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sumC] at budget
  change 2*p*((∑ x, w x) - vol w u d) + 2*r*((∑ y, u y) - vol w u d) ≤ q * vol w u d
  linarith only [budget, mul_le_mul_of_nonneg_left ha hp, mul_le_mul_of_nonneg_left hb hr]

theorem critical_bound : critical := by
  intro X Y _ _ G H q hq hcrit w u p r hw hu hp hr eg eh a b
  have bad : ¬ (tensorProd G H).Colorable q := by
    intro hc
    have hle := hc.chromaticNumber_le
    rw [hq] at hle
    exact (show (q : ℕ∞) < q+1 by exact_mod_cast Nat.lt_succ_self q).not_ge hle
  have ng : ¬ G.Colorable q := fun c =>
    bad (c.of_hom ⟨Prod.fst, fun {_ _} e => e.1⟩)
  have nh : ¬ H.Colorable q := fun c =>
    bad (c.of_hom ⟨Prod.snd, fun {_ _} e => e.2⟩)
  have dc := hcrit (a,b)
  rw [hq] at dc
  have hc := chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one dc)
  have e : lost w u {(a,b)} = w a * u b := by
    simp [lost,ind,Prod.mk.injEq, ite_and, mul_ite]
  have h := deletion_bound G H q w u p r hw hu hp hr ng nh eg eh {(a,b)} hc
  rwa [e] at h
end
end TensorGap

namespace TensorGap
open OMA.S_mo_457553 Finset SimpleGraph
open scoped Classical ENat
noncomputable section

lemma unit_card {X : Type} [Fintype X] (s : X → Prop) :
    mass (fun _ => 1) s = ((univ.filter s).card : ℚ) := by
  unfold mass
  rw [Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : s x <;> simp [ind,hx]

lemma integral_gap {X : Type} [Fintype X] (G : SimpleGraph X) (q : ℕ)
    (hm : 1 < Fintype.card X)
    (h : ∀ s, safe G s → (∃ x, s x) →
      (q : ℚ) * mass (fun _ => 1) s < mass (fun _ => 1) (closed G s)) :
    expands G (fun _ => 1) (q + (q : ℚ) / (Fintype.card X - 1 : ℚ)) := by
  intro s hs
  by_cases hn : ∃ x, s x
  · have hi := h s hs hn
    rw [unit_card, unit_card] at hi ⊢
    let a := (univ.filter s).card
    let b := (univ.filter (closed G s)).card
    have hab : q*a < b := by exact_mod_cast hi
    have h1 : (q : ℚ)*a + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hab
    have h2 : (b : ℚ) ≤ Fintype.card X := by exact_mod_cast card_le_univ (univ.filter (closed G s))
    have hm' : (1:ℚ) < Fintype.card X := by exact_mod_cast hm
    change ((q:ℚ) + (q:ℚ) / (Fintype.card X - 1 : ℚ)) * a ≤ b
    rw [add_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (show (0:ℚ) ≤ Fintype.card X by positivity)]
  · push Not at hn
    have h0 : mass (fun _ => 1) s = 0 := by simp [mass,ind,hn]
    rw [h0,mul_zero,unit_card]
    positivity

theorem strict_bound : obstruction := by
  intro X Y _ _ G H q hq hm he hg hh hc
  have hn : Nonempty (X × Y) := by
    by_contra! h
    have hz := (chromaticNumber_eq_zero_iff (G := tensorProd G H)).mpr h
    rw [he] at hz
    simp at hz
  obtain ⟨a,b⟩ := hn
  have hpos : (0:ℚ) < Fintype.card X - 1 := sub_pos.mpr (by exact_mod_cast hm)
  have hc' := critical_bound G H q he hc (fun _ => 1) (fun _ => 1)
    ((q:ℚ) / (Fintype.card X - 1 : ℚ)) 0 (fun _ => le_rfl) (fun _ => le_rfl)
    (by positivity) (by norm_num) (integral_gap G q hm hg) (by simpa using hh) a b
  simp only [sum_const,card_univ,nsmul_eq_mul, mul_one, mul_zero, zero_mul, add_zero] at hc'
  rw [mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hc'
  have : (0:ℚ) < q := by exact_mod_cast hq
  linarith
end
end TensorGap

#oma_guard proof TensorGap.deletion_bound TensorGap.deletion
#print axioms TensorGap.deletion_bound

#oma_guard proof TensorGap.critical_bound TensorGap.critical
#print axioms TensorGap.critical_bound

#oma_guard proof TensorGap.strict_bound TensorGap.obstruction
#print axioms TensorGap.strict_bound
