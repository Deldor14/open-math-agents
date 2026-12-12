import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-! Finite equal-discrepancy doubling and the first gap in a possible
counterexample. The arithmetic statements use the two integral offsets
arising from addition of unit cells. Based on Franchi, Gowers and Yip,
arXiv:2607.06073, Theorem 3.12 and Lemmas 4.5–4.9. -/
namespace OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

open Finset
open scoped Pointwise

open Finset

private theorem image_card {A : Finset ℕ} {M : ℕ} (bound : ∀ x ∈ A,x ≤ M) :
    (A.image (M-·)).card=A.card := by
  apply card_image_of_injOn
  intro x hx y hy e
  have xl := bound x hx; have yl := bound y hy
  change M-x=M-y at e
  omega

private theorem reflected_window {A : Finset ℕ} {M p n : ℕ} (bound : ∀ x ∈ A,x ≤ M) (inside : p+n ≤ M+1) :
    ((A.image (M-·)).filter (fun x => p ≤ x ∧ x<p+n)).card =
      (A.filter (fun x => M+1-(p+n) ≤ x ∧ x<M+1-(p+n)+n)).card := by
  let U := A.filter (fun x => M+1-(p+n) ≤ x ∧ x<M+1-(p+n)+n)
  have eq : (A.image (M-·)).filter (fun x => p ≤ x ∧ x<p+n) = U.image (M-·) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hit,lo,hi⟩ := mem_filter.mp hz
      obtain ⟨x,hx,e⟩ := mem_image.mp hit
      have lim := bound x hx
      change M-x=z at e
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by omega,by omega⟩,e⟩
    · intro hz
      obtain ⟨x,hx,e⟩ := mem_image.mp hz
      obtain ⟨hit,lo,hi⟩ := mem_filter.mp hx
      have lim := bound x hit
      change M-x=z at e
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x,hit,e⟩,by omega,by omega⟩
  rw [eq,image_card (fun x hx => bound x (mem_filter.mp hx).1)]

private theorem clip {A : Finset ℕ} {M : ℕ} (bound : ∀ x ∈ A,x ≤ M) (p n : ℕ) :
    A.filter (fun x => p ≤ x ∧ x<p+n) = A.filter (fun x => p ≤ x ∧ x<p+min n (M+1-p)) := by
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨hit,lo,hi⟩
    have lim := bound x hit
    exact ⟨hit,lo,by omega⟩
  · rintro ⟨hit,lo,hi⟩
    exact ⟨hit,lo,by omega⟩

private theorem mirrored {A : Finset ℕ} {M D : ℕ} (bound : ∀ x ∈ A,x ≤ M) (dpos : 0<D)
    (cap : ∀p n : ℕ,2*(A.filter (fun x => p ≤ x ∧ x<p+n)).card ≤ n+D)
    (point : ∃p n : ℕ,n+D ≤ 2*(A.filter (fun x => p ≤ x ∧ x<p+n)).card) :
    (∀p n : ℕ,2*((A.image (M-·)).filter (fun x => p ≤ x ∧ x<p+n)).card ≤ n+D) ∧
    ∃p n : ℕ,n+D ≤ 2*((A.image (M-·)).filter (fun x => p ≤ x ∧ x<p+n)).card := by
  have bound' (x : ℕ) (hx : x ∈ A.image (M-·)) : x ≤ M := by
    obtain ⟨y,_,eq⟩ := mem_image.mp hx
    change M-y=x at eq
    omega
  constructor
  · intro p n
    rw [clip bound' p n]
    by_cases hi : M+1 < p
    · have never (x : ℕ) : ¬ (p ≤ x ∧ x<p) := by omega
      simp [show M+1-p=0 by omega,never]
    rw [reflected_window bound (by omega)]
    have z := cap (M+1-(p+min n (M+1-p))) (min n (M+1-p))
    omega
  · obtain ⟨p,n,rise⟩ := point
    let w := min n (M+1-p)
    have ep := clip bound p n
    rw [ep] at rise
    change n+D ≤ 2*(A.filter (fun x => p ≤ x ∧ x<p+w)).card at rise
    have pos : 0<w := by
      by_contra! nz
      have e : w=0 := by omega
      have never (x : ℕ) : ¬ (p ≤ x ∧ x<p) := by omega
      simp [e,never] at rise
      omega
    have hi : p+w ≤ M+1 := by dsimp [w] at *; omega
    refine ⟨M+1-(p+w),w,?_⟩
    rw [reflected_window bound (by omega),show M+1-(M+1-(p+w)+w)=p by omega]
    have le : w ≤ n := min_le_left _ _
    omega

private theorem maximum_prefix {T : Finset ℕ} {a u L w : ℕ} (al : 0<a) (left : L ∈ T) (loc : L+w<u+a)
    (best : ∀p n : ℕ,p+n≤u+2*a → 2*(T.filter (fun x => p ≤ x ∧ x<p+n)).card+w ≤
      2*(T.filter (fun x => L ≤ x ∧ x<L+w)).card+n) :
    let P := T.filter (· < u+a)
    ∃D : ℕ, 0<D ∧ w+D=2*(T.filter (fun x => L ≤ x ∧ x<L+w)).card ∧
      (∀p n : ℕ,2*(P.filter (fun x => p ≤ x ∧ x<p+n)).card ≤ n+D) ∧
      ∃p n : ℕ,n+D ≤ 2*(P.filter (fun x => p ≤ x ∧ x<p+n)).card := by
  let P := T.filter (· < u+a)
  let q := (T.filter (fun x => L ≤ x ∧ x<L+w)).card
  have one : T.filter (fun x => L ≤ x ∧ x<L+1)={L} := by
    ext x
    simp only [mem_filter,mem_singleton]
    exact ⟨fun ⟨_,lo,hi⟩ => by omega,fun e => ⟨e ▸ left,by omega,by omega⟩⟩
  have single := best L 1 (by omega)
  rw [one,card_singleton] at single
  change 2*1+w ≤ 2*q+1 at single
  let D := 2*q-w
  have disc : w+D=2*q := by dsimp [D]; omega
  have eq (p n : ℕ) (inside : p+n ≤ u+a) :
      P.filter (fun x => p ≤ x ∧ x<p+n)=T.filter (fun x => p ≤ x ∧ x<p+n) := by
    ext x
    simp only [P,mem_filter]
    exact ⟨fun ⟨⟨h,_⟩,lo,hi⟩ => ⟨h,lo,hi⟩,fun ⟨h,lo,hi⟩ => ⟨⟨h,by omega⟩,lo,hi⟩⟩
  have bounds (x : ℕ) (hx : x ∈ P) : x ≤ u+a-1 := by have hi := (mem_filter.mp hx).2; omega
  refine ⟨D,by omega,disc,?_,L,w,?_⟩
  · intro p n
    change 2*(P.filter (fun x => p ≤ x ∧ x<p+n)).card ≤ n+D
    rw [clip bounds p n]
    let r := min n (u+a-1+1-p)
    change 2*(P.filter (fun x => p ≤ x ∧ x<p+r)).card ≤ n+D
    by_cases high : u+a<p
    · have e : r=0 := by dsimp [r]; omega
      have never (x : ℕ) : ¬ (p ≤ x ∧ x<p) := by omega
      simp [e,never]
    have inside : p+r ≤ u+a := by dsimp [r]; omega
    rw [eq p r inside]
    have c := best p r (by omega)
    change 2*(T.filter (fun x => p ≤ x ∧ x<p+r)).card+w ≤ 2*q+r at c
    have rn : r ≤ n := min_le_left _ _
    omega
  · change w+D ≤ 2*(P.filter (fun x => L ≤ x ∧ x<L+w)).card
    rw [eq L w loc.le]
    exact disc.le


/-- The discrete equal-discrepancy sumset theorem. -/
def H1 : Prop := ∀ (A B : Finset ℕ) (D : ℕ), 0 < D →
    (∀ p n : ℕ, 2*(A.filter (fun x => p ≤ x ∧ x<p+n)).card ≤ n+D) →
    (∀ p n : ℕ, 2*(B.filter (fun x => p ≤ x ∧ x<p+n)).card ≤ n+D) →
    (∃ p n : ℕ, n+D ≤ 2*(A.filter (fun x => p ≤ x ∧ x<p+n)).card) →
    (∃ p n : ℕ, n+D ≤ 2*(B.filter (fun x => p ≤ x ∧ x<p+n)).card) →
    2*A.card+2*B.card ≤ ((A+B)+Finset.range 2).card+2*D

/-- Packing positive and negative differences forces a gap of width at
least the minimum around the reflected discrepancy interval. -/
def H2 : Prop := ∀ (T : Finset ℕ) (a u L w D : ℕ), 0 < a → (∀ x ∈ T, a ≤ x) →
    (∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) → 0 < w → w < a → L ∈ T → L+w-1 ∈ T →
    w+D=2*(T.filter (fun x => L ≤ x ∧ x<L+w)).card →
    (let P := T.filter (· < u+a)
     4*P.card ≤ ((P+P.image (fun x => u+a-x))+Finset.range 2).card+2*D) →
    u+a ≤ (T.filter (· < u)).card+(T.filter (· < u+a)).card+(T.filter (· < u+2*a)).card →
    ((T.filter (· < u)).card+2*(T.filter (· < u+a)).card ≤ u+D) ∧ (∀ t ∈ T, t+L < u+a ∨ u+2*a < t+L+w) ∧ (∀ t ∈ T, ∀ v ∈ T, t+L < u+a → u+a ≤ v+L → t+a ≤ v)

/-- The remaining configuration has its discrepancy interval starting
strictly before the lower outer prefix, with an explicit wide gap. -/
def H3 : Prop := ∀ (T : Finset ℕ) (a u L w D : ℕ), a ∈ T → u ∈ T → u+2*a ∈ T →
    (∀ i ∈ T, a ≤ i ∧ i ≤ u+2*a) → (∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) →
    7 ≤ a → u+a+1 < 3*T.card → (∀ x ∈ T, x+4 < 2*a ∨ 2*a+2 < x) →
    (∀ d e : ℕ, e ≤ a → d+e < 2*a → (∀ x ∈ T, x ≤ u → x+d ∉ T) →
      (∀ x ∈ T, x < u+a → x+e ∉ T) → ∃ x ∈ T, x ≤ u ∧ x+(d+e) ∈ T) →
    2*a < u → (T.filter (· < (2*a))).card+3 ≤ (T.filter (· < u)).card →
    (∀ v : ℕ, a ≤ v → (T.filter (· < u)).card ≤ (T.filter (· < (v+1))).card+1 → ¬ (∀ d : ℕ, a < d → d ≤ v+2 → ∃ z ∈ T, z ≤ d+1 ∧ d ≤ z+2)) →
    (∀ h : ℕ, 0 < h → h ≤ a → ∃ t : ℕ, a ≤ t ∧ t+3*h ≤ u+2*a+1 ∧
      h < (T.filter (fun x => t ≤ x ∧ x < t+3*h)).card) →
    (∀ z ∈ T, ∀ d : ℕ, d < 2*a → u+2*a ≤ z+d+2 → z+d ≤ u+2*a+3 →
      ∃ x ∈ T, x ≤ u ∧ x+d ∈ T) →
    2*a < L → L < u → L+w < u+a → 0 < w → w < a → L ∈ T → L+w-1 ∈ T →
    (∀ s n : ℕ, s+n ≤ u+2*a → 2*(T.filter (fun x => s ≤ x ∧ x<s+n)).card+w ≤
      2*(T.filter (fun x => L ≤ x ∧ x<L+w)).card+n) →
    (∀ z : ℕ, z ≤ u+2*a → L+z ∈ T → 2*(T.filter (· < z)).card+
      (T.filter (· < L+z)).card ≤ z+(T.filter (· < L)).card) →
    3*(T.filter (· < L+w-a)).card ≤ L+w-2*a →
    0 < D → w+D=2*(T.filter (fun x => L ≤ x ∧ x<L+w)).card → (T.filter (· < u)).card+2*(T.filter (· < u+a)).card ≤ u+D →
    (∀ t ∈ T, t+L < u+a ∨ u+2*a < t+L+w) → (∀ t ∈ T, ∀ v ∈ T, t+L < u+a → u+a ≤ v+L → t+a ≤ v) →
    (T.filter (· < u)).card+(T.filter (· < u+a)).card+
      (T.filter (· < u+2*a)).card < u+a

theorem main : H1 → H2 → H3 → OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro doubling extract remaining T a u ha hu hu2 bounds separate ha7 dense initial offsets
    wide0 many gaps crowded forced L w hl hr hw haW hL hR best anchor reflected
  by_contra! failed
  let P := T.filter (· < u+a)
  have bounded (x : ℕ) (hx : x ∈ P) : x ≤ u+a := (mem_filter.mp hx).2.le
  obtain ⟨D,pos,eq,cap,point⟩ := maximum_prefix (by omega : 0<a) hL hr best
  obtain ⟨cb,pb⟩ := mirrored (M:=u+a) bounded pos cap point
  have sd := doubling P (P.image (fun x => u+a-x)) D pos cap cb point pb
  rw [image_card bounded] at sd
  have bd : 4*P.card ≤ ((P+P.image (fun x => u+a-x))+range 2).card+2*D := by omega
  obtain ⟨hm,gap,wide⟩ := extract T a u L w D (by omega) (fun x hx => (bounds x hx).1)
    separate hw haW hL hR eq bd failed
  have before : L<u := by
    have g := gap a ha
    omega
  have solved := remaining T a u L w D ha hu hu2 bounds separate ha7 dense initial offsets
    wide0 many gaps crowded forced hl before hr hw haW hL hR best anchor reflected pos eq hm gap wide
  omega

end OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
