import Targets
import Guard

/-! Greedy cap lemmas by para1lel, copied with credit from Left to Solve PR #251940, reductions/oeis-a284486.R1.lean. -/

namespace A284486.Cap

open OMA.S_oeis_a284486

private theorem different_coordinates {P Q : ℕ × ℕ} (hne : P ≠ Q) :
    P.1 ≠ Q.1 ∨ P.2 ≠ Q.2 := by
  by_contra! h
  exact hne (Prod.ext h.1 h.2)

private theorem precedes_total {P Q : ℕ × ℕ} (hne : P ≠ Q) :
    Precedes P Q ∨ Precedes Q P := by
  have h := different_coordinates hne
  unfold Precedes
  omega

private theorem precedes_trans {P Q R : ℕ × ℕ} (hP : Precedes P Q)
    (hQ : Precedes Q R) : Precedes P R := by
  unfold Precedes at *
  omega

private theorem precedes_ne {P Q : ℕ × ℕ} (h : Precedes P Q) : P ≠ Q := by
  rintro rfl
  simp [Precedes] at h

private theorem line_rebase {P Q A B R : ℕ × ℕ} (hPQ : P ≠ Q) (hAB : A ≠ B)
    (hA : Collinear3 P Q A) (hB : Collinear3 P Q B) :
    Collinear3 A B R ↔ Collinear3 P Q R := by
  have coordinates {X Y : ℕ × ℕ} (h : X ≠ Y) :
      (Y.1 : ℤ) - X.1 ≠ 0 ∨ (Y.2 : ℤ) - X.2 ≠ 0 := by
    have h' := different_coordinates h
    omega
  unfold Collinear3 at *
  constructor
  · intro h
    rcases coordinates hAB with hx | hy
    · apply (mul_eq_zero.mp ?_).resolve_left hx
      linear_combination ((Q.1 : ℤ) - P.1) * h + ((R.1 : ℤ) - A.1) * hB +
        ((B.1 : ℤ) - R.1) * hA
    · apply (mul_eq_zero.mp ?_).resolve_left hy
      linear_combination ((Q.2 : ℤ) - P.2) * h + ((R.2 : ℤ) - A.2) * hB +
        ((B.2 : ℤ) - R.2) * hA
  · intro h
    rcases coordinates hPQ with hx | hy
    · apply (mul_eq_zero.mp ?_).resolve_left hx
      linear_combination ((B.1 : ℤ) - A.1) * h - ((R.1 : ℤ) - A.1) * hB -
        ((B.1 : ℤ) - R.1) * hA
    · apply (mul_eq_zero.mp ?_).resolve_left hy
      linear_combination ((B.2 : ℤ) - A.2) * h - ((R.2 : ℤ) - A.2) * hB -
        ((B.2 : ℤ) - R.2) * hA

theorem chosen_available {T : ℕ → ℕ → ℕ} (hT : IsTable T)
    {P : ℕ × ℕ} (hP : IsCell P) :
    1 ≤ T P.1 P.2 ∧ ¬ ∃ A B : ℕ × ℕ, A ≠ B ∧ IsCell A ∧ IsCell B ∧
      Precedes A P ∧ Precedes B P ∧ T A.1 A.2 = T P.1 P.2 ∧
      T B.1 B.2 = T P.1 P.2 ∧ Collinear3 P A B := by
  let candidates : Set ℕ := {v | 1 ≤ v ∧ ¬ ∃ A B : ℕ × ℕ,
    A ≠ B ∧ IsCell A ∧ IsCell B ∧ Precedes A P ∧ Precedes B P ∧
      T A.1 A.2 = v ∧ T B.1 B.2 = v ∧ Collinear3 P A B}
  let indices := (Finset.range (P.1 + P.2 + 1)).product (Finset.range (P.1 + P.2 + 1))
  let top := indices.sup (fun A => T A.1 A.2)
  have hne : candidates.Nonempty := by
    refine ⟨top + 1, by omega, ?_⟩
    rintro ⟨A, B, _, _, _, hAP, _, hA, _, _⟩
    have hmem : A ∈ indices := by
      apply Finset.mem_product.mpr
      unfold Precedes at hAP
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hle : T A.1 A.2 ≤ top := Finset.le_sup (f := fun X => T X.1 X.2) hmem
    omega
  have hchosen : T P.1 P.2 = sInf candidates := hT P hP
  exact hchosen ▸ Nat.sInf_mem hne

private theorem no_three {T : ℕ → ℕ → ℕ} (hT : IsTable T)
    {P Q A B C : ℕ × ℕ} (hPQ : P ≠ Q)
    (hA : A ∈ lineCells P Q) (hB : B ∈ lineCells P Q) (hC : C ∈ lineCells P Q)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (v : ℕ)
    (hvA : T A.1 A.2 = v) (hvB : T B.1 B.2 = v) (hvC : T C.1 C.2 = v) : False := by
  have forbidden {X Y Z : ℕ × ℕ} (hX : X ∈ lineCells P Q) (hY : Y ∈ lineCells P Q)
      (hZ : Z ∈ lineCells P Q) (hYZ : Y ≠ Z) (hYX : Precedes Y X) (hZX : Precedes Z X)
      (hvX : T X.1 X.2 = v) (hvY : T Y.1 Y.2 = v) (hvZ : T Z.1 Z.2 = v) : False :=
    (chosen_available hT hX.1).2 ⟨Y, Z, hYZ, hY.1, hZ.1, hYX, hZX,
      hvY.trans hvX.symm, hvZ.trans hvX.symm,
      (line_rebase hPQ (precedes_ne hYX).symm hX.2 hY.2).mpr hZ.2⟩
  rcases precedes_total hAB with hAB' | hBA'
  · rcases precedes_total hBC with hBC' | hCB'
    · exact forbidden hC hA hB hAB (precedes_trans hAB' hBC') hBC' hvC hvA hvB
    · exact forbidden hB hA hC hAC hAB' hCB' hvB hvA hvC
  · rcases precedes_total hAC with hAC' | hCA'
    · exact forbidden hC hA hB hAB hAC' (precedes_trans hBA' hAC') hvC hvA hvB
    · exact forbidden hA hB hC hBC hBA' hCA' hvA hvB hvC

/-- Every color class on a lattice line is finite and has size at most two. -/
theorem line_color_bound {T : ℕ → ℕ → ℕ} (hT : IsTable T) {P Q : ℕ × ℕ}
    (hPQ : P ≠ Q) (v : ℕ) :
    let S := {R | R ∈ lineCells P Q ∧ T R.1 R.2 = v}
    S.Finite ∧ S.ncard ≤ 2 := by
  classical
  intro S
  by_cases h : ∃ A ∈ S, ∃ B ∈ S, A ≠ B
  · obtain ⟨A, hA, B, hB, hAB⟩ := h
    have hS : S = {A, B} := by
      ext C
      constructor
      · intro hC
        by_contra hnot
        have hCA : C ≠ A := fun he => hnot (by simp [he])
        have hCB : C ≠ B := fun he => hnot (by simp [he])
        exact no_three hT hPQ hA.1 hB.1 hC.1 hAB hCA.symm hCB.symm v hA.2 hB.2 hC.2
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact hA
        · exact hB
    rw [hS, Set.ncard_pair hAB]
    exact ⟨Set.Finite.insert A (Set.finite_singleton B), le_rfl⟩
  · have hs : S.Subsingleton := fun A hA B hB => by
      by_contra hAB
      exact h ⟨A, hA, B, hB, hAB⟩
    exact ⟨hs.finite, ((Set.ncard_le_one hs.finite).mpr hs).trans (by decide)⟩


end A284486.Cap


/-! Primitive directions of lattice secants and a count of the lattice cells they cover.
The short/long direction argument adapts the geometric domination estimate of
Aichholzer, Eppstein, and Hainzl, EuroCG 2021. -/

namespace A284486
open OMA.S_oeis_a284486 Finset

abbrev Cell := ℕ × ℕ
abbrev Direction := ℤ × ℤ
def height (d : Direction) := max d.1.natAbs d.2.natAbs
def step (A : Cell) (d : Direction) (m : ℤ) : Cell :=
  (((A.1 : ℤ) + m * d.1).toNat, ((A.2 : ℤ) + m * d.2).toNat)

theorem primitive_line (A B : Cell) (hne : A ≠ B) :
    ∃ d : Direction, 0 < height d ∧ ∀ R : Cell, Collinear3 R A B →
      ∃ m : ℤ, (R.1 : ℤ) - A.1 = m * d.1 ∧ (R.2 : ℤ) - A.2 = m * d.2 := by
  let x : ℤ := (B.1 : ℤ) - A.1
  let y : ℤ := (B.2 : ℤ) - A.2
  have hg : 0 < Int.gcd x y := by
    by_contra! h
    have hz : Int.gcd x y = 0 := by omega
    obtain ⟨hx,hy⟩ := Int.gcd_eq_zero_iff.mp hz
    apply hne
    exact Prod.ext (by dsimp [x] at hx; omega) (by dsimp [y] at hy; omega)
  obtain ⟨a,b,hab,ha,hb⟩ := Int.exists_gcd_one hg
  refine ⟨(a,b), ?_, ?_⟩
  · have hn := Int.ne_zero_of_gcd (x := a) (y := b) (by omega)
    simp only [height, lt_max_iff]
    omega
  · intro R hR
    let u : ℤ := (R.1 : ℤ) - A.1
    let v : ℤ := (R.2 : ℤ) - A.2
    have hxy : x*v = y*u := by
      dsimp [x,y,u,v]
      unfold Collinear3 at hR
      linear_combination hR
    have hz : (x.gcd y : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    have h : a*v = b*u := by
      apply mul_right_cancel₀ hz
      linear_combination hxy - v * ha + u * hb
    have hbez := Int.gcd_eq_gcd_ab a b
    rw [hab] at hbez
    norm_num at hbez
    refine ⟨u * Int.gcdA a b + v * Int.gcdB a b, ?_, ?_⟩
    · change u = _ * a
      linear_combination u * hbez - Int.gcdB a b * h
    · change v = _ * b
      linear_combination v * hbez + Int.gcdA a b * h

noncomputable def segment (N : ℕ) : Finset ℤ := Icc (-(N : ℤ)) N

@[simp] theorem card_segment (N : ℕ) : (segment N).card = 2*N+1 := by
  simp only [segment, Int.card_Icc]
  omega

theorem mem_segment {N : ℕ} {a : ℤ} : a ∈ segment N ↔ a.natAbs ≤ N := by
  simp only [segment, mem_Icc]
  omega

/-- All four signed choices of a dominant coordinate of absolute value s. -/
def sides (s : ℕ) (b : ℤ) : Finset Direction :=
  {((s : ℤ),b), (-(s : ℤ),b), (b,(s : ℤ)), (b,-(s : ℤ))}

theorem mem_sides (d : Direction) :
    ∃ b ∈ segment (height d), d ∈ sides (height d) b := by
  rcases d with ⟨x,y⟩
  by_cases h : y.natAbs ≤ x.natAbs
  · refine ⟨y, mem_segment.mpr (le_max_right ..), ?_⟩
    simp only [height, max_eq_left h, sides, mem_insert, mem_singleton, Prod.mk.injEq,
      and_true]
    cases x <;> simp <;> omega
  · refine ⟨x, mem_segment.mpr (le_max_left ..), ?_⟩
    simp only [height, max_eq_right (by omega : x.natAbs ≤ y.natAbs), sides, mem_insert,
      mem_singleton, Prod.mk.injEq, true_and]
    cases y <;> simp <;> omega

noncomputable def nearShell (A : Cell) (N s : ℕ) : Finset Cell :=
  ((segment s).product (segment (N/s))).biUnion fun bm =>
    (sides s bm.1).image (fun d => step A d bm.2)

theorem card_nearShell {A : Cell} {N s : ℕ} (hs : 0 < s) (hN : s ≤ N) :
    (nearShell A N s).card ≤ 36*N := by
  calc
    _ ≤ ((segment s).product (segment (N/s))).card * 4 := by
      apply card_biUnion_le_card_mul
      intro bm _
      apply le_trans card_image_le
      unfold sides
      exact card_le_four
    _ = (2*s+1)*(2*(N/s)+1)*4 := by simp
    _ ≤ (3*s)*(3*(N/s))*4 := by
      have hh : 0 < N/s := Nat.div_pos hN hs
      gcongr <;> omega
    _ ≤ 36*N := by
      have hh := Nat.div_mul_le_self N s
      nlinarith

end A284486


namespace A284486
open OMA.S_oeis_a284486 Finset

noncomputable def direction (A B : Cell) : Direction :=
  if h : A ≠ B then (primitive_line A B h).choose else (0,0)

private theorem direction_spec {A B : Cell} (hne : A ≠ B) :
    0 < height (direction A B) ∧ ∀ R : Cell, Collinear3 R A B →
      ∃ m : ℤ, (R.1 : ℤ) - A.1 = m * (direction A B).1 ∧
        (R.2 : ℤ) - A.2 = m * (direction A B).2 := by
  simpa only [direction, dif_pos hne] using (primitive_line A B hne).choose_spec

noncomputable def near (A : Cell) (N H : ℕ) : Finset Cell :=
  (range H).biUnion fun i => nearShell A N (i+1)

noncomputable def far (A B : Cell) (N H : ℕ) : Finset Cell :=
  (segment (N/H)).image (step A (direction A B))

theorem card_near (A : Cell) {H N : ℕ} (hHN : H ≤ N) :
    (near A N H).card ≤ H*(36*N) := by
  simpa only [near, card_range] using
    (card_biUnion_le_card_mul (range H) (fun i => nearShell A N (i+1)) (36*N)
      (fun i hi => card_nearShell (by omega) (by have := mem_range.mp hi; omega)))

theorem card_far (A B : Cell) (N H : ℕ) :
    (far A B N H).card ≤ 2*(N/H)+1 := by
  exact card_image_le.trans (card_segment _).le

theorem mem_near_or_far {A B R : Cell} {N H : ℕ} (hH : 0 < H)
    (hAx : A.1 ≤ N) (hAy : A.2 ≤ N) (hRx : R.1 ≤ N) (hRy : R.2 ≤ N)
    (hAB : A ≠ B) (hcol : Collinear3 R A B) :
    R ∈ near A N H ∨ R ∈ far A B N H := by
  let d := direction A B
  obtain ⟨hs,hn⟩ := direction_spec hAB
  obtain ⟨m,hx,hy⟩ := hn R hcol
  change _ = m * d.1 at hx
  change _ = m * d.2 at hy
  change 0 < height d at hs
  have heq : step A d m = R := by
    unfold step
    congr 1 <;> omega
  have hx' : (m*d.1).natAbs ≤ N := by rw [← hx]; omega
  have hy' : (m*d.2).natAbs ≤ N := by rw [← hy]; omega
  rw [Int.natAbs_mul] at hx' hy'
  have hb : m.natAbs * height d ≤ N := by
    unfold height
    rcases le_total d.1.natAbs d.2.natAbs with h | h
    · simpa [max_eq_right h] using hy'
    · simpa [max_eq_left h] using hx'
  by_cases hh : height d ≤ H
  · left
    obtain ⟨b,hb',hd⟩ := mem_sides d
    unfold near
    refine mem_biUnion.mpr ⟨height d - 1, mem_range.mpr (by omega), ?_⟩
    rw [show height d - 1 + 1 = height d by omega]
    unfold nearShell
    refine mem_biUnion.mpr ⟨(b,m),mem_product.mpr ⟨hb', mem_segment.mpr
      ((Nat.le_div_iff_mul_le hs).mpr hb)⟩, ?_⟩
    exact mem_image.mpr ⟨d,hd,heq⟩
  · right
    apply mem_image.mpr
    refine ⟨m,mem_segment.mpr ((Nat.le_div_iff_mul_le hH).mpr ?_),heq⟩
    exact (Nat.mul_le_mul_left _ (by omega : H ≤ height d)).trans hb

noncomputable def secants (S : Finset Cell) (N H : ℕ) : Finset Cell :=
  (S.biUnion (fun A => near A N H)) ∪
    ((S.product S).biUnion (fun p => far p.1 p.2 N H))

theorem card_secants (S : Finset Cell) {N H : ℕ} (hh : H ≤ N) :
    (secants S N H).card ≤ S.card*(H*(36*N)) + (S.card*S.card)*(2*(N/H)+1) := by
  unfold secants
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_biUnion_le_card_mul _ _ _ (fun A _ => card_near A hh))
  rw [← card_product S S]
  exact card_biUnion_le_card_mul (S.product S)
    (fun p => far p.1 p.2 N H) _ (fun p _ => card_far p.1 p.2 N H)

theorem mem_secants {S : Finset Cell} {A B R : Cell} {H N : ℕ}
    (hH : 0 < H) (hA : A ∈ S) (hB : B ∈ S)
    (hAx : A.1 ≤ N) (hAy : A.2 ≤ N) (hRx : R.1 ≤ N) (hRy : R.2 ≤ N)
    (hAB : A ≠ B) (hcol : Collinear3 R A B) : R ∈ secants S N H := by
  rcases mem_near_or_far hH hAx hAy hRx hRy hAB hcol with h | h
  · exact mem_union_left _ (mem_biUnion.mpr ⟨A,hA,h⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,h⟩)
end A284486


/-! A colour population lower bound in the greedy lattice table, uniform in the colour.
Square grids of side n are tested against all previously marked points up to
antidiagonal 2n. Lower colours can mask at most two sites per row each. -/

namespace A284486
open OMA.S_oeis_a284486 Finset

def square (n : ℕ) : Finset Cell := (Icc 1 n).product (Icc 1 n)

def colourPrefix (T : ℕ → ℕ → ℕ) (v n : ℕ) : Finset Cell :=
  (square n).filter (fun A => A.1 + A.2 ≤ n ∧ T A.1 A.2 = v)

def rowColour (T : ℕ → ℕ → ℕ) (i c n : ℕ) : Finset Cell :=
  (square n).filter (fun R => R.1 = i ∧ T R.1 R.2 = c)

theorem rowColour_le {T : ℕ → ℕ → ℕ} (ht : IsTable T) (i c n : ℕ) :
    (rowColour T i c n).card ≤ 2 := by
  let L := {R | R ∈ lineCells (i,1) (i,2) ∧ T R.1 R.2 = c}
  obtain ⟨hf,hc⟩ := Cap.line_color_bound ht (P := (i,1)) (Q := (i,2)) (by simp) c
  apply le_trans _ hc
  change _ ≤ L.ncard
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ hf
  intro R hR
  obtain ⟨hs,hi,hv⟩ := mem_filter.mp hR
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  refine ⟨⟨⟨(mem_Icc.mp hx).1,(mem_Icc.mp hy).1⟩,?_⟩,hv⟩
  simp [Collinear3,hi]

def lowColours (T : ℕ → ℕ → ℕ) (v n : ℕ) : Finset Cell :=
  ((Icc 1 n).product (Icc 1 v)).biUnion fun ic => rowColour T ic.1 ic.2 n

private theorem card_low {T : ℕ → ℕ → ℕ} (ht : IsTable T) (v n : ℕ) :
    (lowColours T v n).card ≤ n*v*2 := by
  simpa [lowColours] using card_biUnion_le_card_mul ((Icc 1 n).product (Icc 1 v))
    (fun ic => rowColour T ic.1 ic.2 n) 2 (fun p _ => rowColour_le ht p.1 p.2 n)

theorem prefix_incidence {T : ℕ → ℕ → ℕ} (ht : IsTable T) {n v H : ℕ}
    (hv : 0 < v) (hh : 0 < H) (hH : H ≤ 2*n) :
    let t := (colourPrefix T v (2*n)).card
    n*n ≤ n*v*2 + t*(H*(36*(2*n))) + (t*t)*(2*(2*n/H)+1) := by
  intro t
  let S := colourPrefix T v (2*n)
  have incl : square n ⊆ lowColours T v n ∪ secants S (2*n) H := by
    intro R hR
    obtain ⟨hx,hy⟩ := mem_product.mp hR
    obtain ⟨hx1,hxn⟩ := mem_Icc.mp hx
    obtain ⟨hy1,hyn⟩ := mem_Icc.mp hy
    have hr : IsCell R := ⟨hx1,hy1⟩
    by_cases h : T R.1 R.2 ≤ v
    · have hpos := (Cap.chosen_available ht hr).1
      apply mem_union_left
      refine mem_biUnion.mpr ⟨(R.1,T R.1 R.2),mem_product.mpr ⟨hx,mem_Icc.mpr ⟨hpos,h⟩⟩,?_⟩
      exact mem_filter.mpr ⟨hR,rfl,rfl⟩
    · have blocked : ∃ A B : Cell, A ≠ B ∧ IsCell A ∧ IsCell B ∧ Precedes A R ∧
          Precedes B R ∧ T A.1 A.2 = v ∧ T B.1 B.2 = v ∧ Collinear3 R A B := by
        by_contra hb
        apply h
        rw [ht R hr]
        exact csInf_le' ⟨hv,hb⟩
      obtain ⟨A,B,hab,ha,hb,har,hbr,ha',hb',hc⟩ := blocked
      have earlier {C : Cell} (hp : IsCell C) (hpr : Precedes C R)
          (hval : T C.1 C.2 = v) : C ∈ S := by
        obtain ⟨h1,h2⟩ := hp
        unfold Precedes at hpr
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,
          mem_Icc.mpr ⟨h2,by omega⟩⟩,by omega,hval⟩
      have hAs := earlier ha har ha'
      obtain ⟨hAx,hAy⟩ := mem_product.mp (mem_filter.mp hAs).1
      exact mem_union_right _ (mem_secants hh hAs (earlier hb hbr hb') (mem_Icc.mp hAx).2
        (mem_Icc.mp hAy).2 (by omega) (by omega) hab hc)
  have hcov := (card_le_card incl).trans (card_union_le _ _)
  have hc := (Nat.add_le_add (card_low ht v n) (card_secants S hH))
  have hs : (square n).card = n*n := by simp [square]
  rw [hs] at hcov
  simpa only [Nat.add_assoc] using hcov.trans hc

/-- On every prefix beyond this explicit threshold, the number of occurrences
of v exceeds k squared. For fixed v this gives order at least n^(2/3). -/
theorem population_exceeds_square {T : ℕ → ℕ → ℕ} (ht : IsTable T) {n v k : ℕ}
    (hv : 0 < v) (hk : 0 < k) (hn : 2*v + 77*k^3 < n) :
    k^2 < (colourPrefix T v (2*n)).card := by
  let t := (colourPrefix T v (2*n)).card
  change k^2 < t
  have hk3 : k ≤ k^3 := by
    calc
      k = k*1*1 := by simp
      _ ≤ k*k*k := by gcongr <;> omega
      _ = k^3 := by ring
  have hkn : k ≤ n := by omega
  by_contra! hsmall
  have hcover := prefix_incidence ht (n := n) hv hk (by omega : k ≤ 2*n)
  change n*n ≤ n*v*2 + t*(k*(36*(2*n))) + t*t*(2*(2*n/k)+1) at hcover
  have nearBound : t*(k*(36*(2*n))) ≤ n*(72*k^3) := by
    calc
      _ ≤ k^2*(k*(36*(2*n))) := by gcongr
      _ = _ := by ring
  have hm : k*(2*n/k) ≤ 2*n := by simpa [Nat.mul_comm] using Nat.div_mul_le_self (2*n) k
  have hm' : k*(2*(2*n/k)+1) ≤ 5*n := by nlinarith
  have farBound : t*t*(2*(2*n/k)+1) ≤ n*(5*k^3) := by
    calc
      _ ≤ k^2*k^2*(2*(2*n/k)+1) := by gcongr
      _ = k^3*(k*(2*(2*n/k)+1)) := by ring
      _ ≤ k^3*(5*n) := Nat.mul_le_mul_left _ hm'
      _ = _ := by ring
  have hbad : n*n ≤ n*(2*v+77*k^3) := by nlinarith only [hcover,nearBound,farBound]
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hn (by omega))) hbad

private theorem prefix_subset (T : ℕ → ℕ → ℕ) (v D : ℕ) :
    (colourPrefix T v D : Set Cell) ⊆ {A | IsCell A ∧ T A.1 A.2 = v} := by
  intro A hA
  change A ∈ (square D).filter (fun C => C.1+C.2 ≤ D ∧ T C.1 C.2 = v) at hA
  rw [mem_filter] at hA
  obtain ⟨hb,_,ha⟩ := hA
  obtain ⟨hx,hy⟩ := mem_product.mp hb
  exact ⟨⟨(mem_Icc.mp hx).1,(mem_Icc.mp hy).1⟩,ha⟩

/-- The assertion also applies to every positive integer before any occurrence
has been assumed. In particular every positive colour occurs infinitely often. -/
theorem infinite_colour {T : ℕ → ℕ → ℕ} (ht : IsTable T) {v : ℕ} (hv : 0 < v) :
    {A : Cell | IsCell A ∧ T A.1 A.2 = v}.Infinite := by
  intro hf
  let c := {A : Cell | IsCell A ∧ T A.1 A.2 = v}.ncard
  let k := c+1
  let n := 2*v+77*k^3+1
  have h := population_exceeds_square ht (k := k) (n := n) hv (by dsimp [k]; omega)
    (by dsimp [n]; omega)
  have hbound : (colourPrefix T v (2*n)).card ≤ c := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard (prefix_subset T v (2*n)) hf
  dsimp [k] at h
  nlinarith

end A284486

#oma_guard proof A284486.prefix_incidence A284486Targets.incidence
#oma_guard proof A284486.population_exceeds_square A284486Targets.growth
#oma_guard proof A284486.infinite_colour A284486Targets.allInfinite
#print axioms A284486.prefix_incidence
#print axioms A284486.population_exceeds_square
#print axioms A284486.infinite_colour
