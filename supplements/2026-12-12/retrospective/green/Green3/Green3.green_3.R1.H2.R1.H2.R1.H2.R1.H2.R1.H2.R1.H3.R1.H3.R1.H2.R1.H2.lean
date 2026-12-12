import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Original integer-cell proof by @Deldor14, based on the mathematical
arguments of Franchi, Gowers and Yip, arXiv:2607.06073. -/

namespace GreenFGY

open Finset
open scoped Pointwise
def count (T : Finset ℕ) (n : ℕ) := (T.filter (· < n)).card
def tail (A : Finset ℕ) (p : ℕ) := (A.filter (p ≤ ·)).image (·-p)

theorem mem_tail {A : Finset ℕ} {p x : ℕ} : x ∈ tail A p ↔ p+x ∈ A := by
  constructor
  · intro hit
    obtain ⟨y,hy,e⟩ := mem_image.mp hit
    obtain ⟨hy,lo⟩ := mem_filter.mp hy
    have eq : p+x=y := by change y-p=x at e; omega
    rwa [eq]
  · intro hit
    exact mem_image.mpr ⟨p+x,mem_filter.mpr ⟨hit,by omega⟩,by omega⟩

theorem tail_count (A : Finset ℕ) (p n : ℕ) :
    count (tail A p) n = (A.filter (fun x => p ≤ x ∧ x < p+n)).card := by
  let U := A.filter (fun x => p ≤ x ∧ x < p+n)
  have eq : (tail A p).filter (· < n) = U.image (·-p) := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,lt⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨p+x,mem_filter.mpr ⟨mem_tail.mp hx,by omega,by omega⟩,by omega⟩
    · intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      obtain ⟨hit,lo,hi⟩ := mem_filter.mp hy
      change y-p=x at e
      exact mem_filter.mpr ⟨mem_tail.mpr (by rwa [show p+x=y by omega]),by omega⟩
  unfold count
  rw [eq]
  apply card_image_of_injOn
  intro x hx y hy he
  have xl := (mem_filter.mp hx).2.1
  have yl := (mem_filter.mp hy).2.1
  change x-p=y-p at he
  omega

theorem count_split (A : Finset ℕ) (p n : ℕ) :
    count A (p+n)=count A p+count (tail A p) n := by
  rw [tail_count]
  have split : A.filter (· < p+n) =
      A.filter (· < p) ∪ A.filter (fun x => p ≤ x ∧ x < p+n) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hit,hi⟩
      by_cases lo : x < p
      · exact Or.inl ⟨hit,lo⟩
      · exact Or.inr ⟨hit,by omega,hi⟩
    · rintro (⟨hit,lo⟩|⟨hit,lo,hi⟩) <;> exact ⟨hit,by omega⟩
  have dis : Disjoint (A.filter (· < p)) (A.filter (fun x => p ≤ x ∧ x < p+n)) := by
    apply disjoint_left.mpr
    intro x hl hr
    exact (not_lt_of_ge (mem_filter.mp hr).2.1) (mem_filter.mp hl).2
  unfold count
  rw [split,card_union_of_disjoint dis]


def sums (A B : Finset ℕ) := (A+B)+range 2
def reverse (A : Finset ℕ) (M : ℕ) := A.image (M-·)
theorem mem_sums {A B : Finset ℕ} {t : ℕ} :
    t ∈ sums A B ↔ ∃ x ∈ A, ∃ y ∈ B, ∃ e ≤ 1,x+y+e=t := by
  constructor
  · intro hit
    obtain ⟨s,hs,e,he,rfl⟩ := mem_add.mp hit
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
    exact ⟨x,hx,y,hy,e,by have z := mem_range.mp he; omega,rfl⟩
  · rintro ⟨x,hx,y,hy,e,he,rfl⟩
    exact mem_add.mpr ⟨x+y,mem_add.mpr ⟨x,hx,y,hy,rfl⟩,e,mem_range.mpr (by omega),rfl⟩

theorem difference_packing {T : Finset ℕ} {a u : ℕ} (apos : 0<a) (amin : ∀ x ∈ T,a ≤ x)
    (sep : ∀ i ∈ T,∀ j ∈ T,∀ l ∈ T,l+1 < i+j ∨ i+j+2 < l) :
    let P := T.filter (· < u+a)
    (sums P (reverse P (u+a))).card+2*count T u ≤ 2*u := by
  classical
  let M := u+a
  let P := T.filter (· < M)
  let R := T.filter (· < u)
  let S := sums P (reverse P M)
  let X := R.image (fun x => M+x)
  let Y := R.image (fun x => M+1-x)
  have bnd (x : ℕ) (hx : x ∈ P) : x ≤ M := (mem_filter.mp hx).2.le
  have cx : X.card=R.card := card_image_of_injective _ (add_right_injective M)
  have cy : Y.card=R.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    have xl := (mem_filter.mp hx).2
    have yl := (mem_filter.mp hy).2
    change M+1-x=M+1-y at e
    dsimp [M] at *
    omega
  have xy : Disjoint X Y := by
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨i,hi,e⟩ := mem_image.mp hx
    obtain ⟨j,hj,g⟩ := mem_image.mp hy
    have il := amin i (mem_filter.mp hi).1
    have jl := amin j (mem_filter.mp hj).1
    change M+i=z at e
    change M+1-j=z at g
    omega
  have pieces {z : ℕ} (h : z ∈ S) :
      ∃ i ∈ P, ∃ j ∈ P, ∃ e ≤ 1,z+j=M+i+e := by
    obtain ⟨i,hi,k,hk,e,he,eq⟩ := mem_sums.mp h
    obtain ⟨j,hj,hrev⟩ := mem_image.mp hk
    have jl := bnd j hj
    change M-j=k at hrev
    exact ⟨i,hi,j,hj,e,he,by omega⟩
  have free : Disjoint S (X ∪ Y) := by
    apply disjoint_left.mpr
    intro z hs bad
    obtain ⟨i,hi,j,hj,e,he,eq⟩ := pieces hs
    rcases mem_union.mp bad with x|y
    · obtain ⟨d,hd,ev⟩ := mem_image.mp x
      have v := sep j (mem_filter.mp hj).1 d (mem_filter.mp hd).1 i (mem_filter.mp hi).1
      change M+d=z at ev
      omega
    · obtain ⟨d,hd,ev⟩ := mem_image.mp y
      have v := sep i (mem_filter.mp hi).1 d (mem_filter.mp hd).1 j (mem_filter.mp hj).1
      have lim := (mem_filter.mp hd).2
      change M+1-d=z at ev
      dsimp [M] at *
      omega
  have sub : S ∪ (X ∪ Y) ⊆ Ico (a+1) (a+1+2*u) := by
    intro z hz
    rcases mem_union.mp hz with hs|rest
    · obtain ⟨i,hi,j,hj,e,he,eq⟩ := pieces hs
      have il := amin i (mem_filter.mp hi).1; have jl := amin j (mem_filter.mp hj).1
      have upper_i := (mem_filter.mp hi).2; have upper_j := (mem_filter.mp hj).2
      dsimp [M] at *
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    rcases mem_union.mp rest with h|h
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have il := amin i (mem_filter.mp hi).1
      have iu := (mem_filter.mp hi).2
      change M+i=z at eq
      dsimp [M] at eq
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have il := amin i (mem_filter.mp hi).1
      have iu := (mem_filter.mp hi).2
      change M+1-i=z at eq
      dsimp [M] at eq
      exact mem_Ico.mpr ⟨by omega,by omega⟩
  have card := card_le_card sub
  rw [card_union_of_disjoint free,card_union_of_disjoint xy,cx,cy,Nat.card_Ico] at card
  change S.card+2*R.card ≤ 2*u
  omega

def block (T : Finset ℕ) (L w : ℕ) := T.filter (fun x => L ≤ x ∧ x<L+w)

theorem block_card_le (T : Finset ℕ) (L w : ℕ) : (block T L w).card ≤ w := by
  have sub : block T L w ⊆ Ico L (L+w) := fun _ hx => mem_Ico.mpr (mem_filter.mp hx).2
  simpa using card_le_card sub

theorem forced_gap {T : Finset ℕ} {a u L w D : ℕ} (wpos : 0<w) (short : w<a)
    (left : L ∈ T) (right : L+w-1 ∈ T)
    (sep : ∀ i ∈ T,∀ j ∈ T,∀ l ∈ T,l+1 < i+j ∨ i+j+2 < l)
    (disc : w+D=2*(block T L w).card)
    (mass : count T u+2*count T (u+a) ≤ u+D)
    (failed : u+a ≤ count T u+count T (u+a)+count T (u+2*a)) :
    ∀ t ∈ T, t+L < u+a ∨ u+2*a < t+L+w := by
  intro t ht
  by_contra! cut
  obtain ⟨lo,hi⟩ := cut
  let C := block T L w
  let X := C.image (t+·)
  let R := block T (u+a) a
  let z := if u+a<t+L then t+L-1 else t+L+w
  have near : z+1=t+L ∨ z=t+(L+w-1)+1 := by
    dsimp [z]
    split <;> omega
  have zbound : z ∈ Ico (u+a) (u+2*a) := by
    dsimp [z]
    split <;> exact mem_Ico.mpr ⟨by omega,by omega⟩
  have znot : z ∉ T := by
    intro hit
    rcases near with e|e
    · have h := sep t ht L left z hit
      omega
    · have h := sep t ht (L+w-1) right z hit
      omega
  have zfree : z ∉ X := by
    intro hit
    obtain ⟨x,hx,e⟩ := mem_image.mp hit
    obtain ⟨_,xl,xr⟩ := mem_filter.mp hx
    change t+x=z at e
    omega
  have dis : Disjoint (insert z X) R := by
    apply disjoint_left.mpr
    intro x hx hr
    have hit := (mem_filter.mp hr).1
    rcases mem_insert.mp hx with e|inX
    · exact znot (e ▸ hit)
    obtain ⟨i,hi,eq⟩ := mem_image.mp inX
    have h := sep t ht i (mem_filter.mp hi).1 x hit
    change t+i=x at eq
    omega
  have sub : insert z X ∪ R ⊆ Ico (u+a) (u+2*a) := by
    intro x hx
    rcases mem_union.mp hx with inX|hr
    · rcases mem_insert.mp inX with rfl|inX
      · exact zbound
      obtain ⟨i,hi,eq⟩ := mem_image.mp inX
      obtain ⟨_,il,iu⟩ := mem_filter.mp hi
      change t+i=x at eq
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · obtain ⟨_,l,r⟩ := mem_filter.mp hr
      exact mem_Ico.mpr ⟨l,by omega⟩
  have room := card_le_card sub
  have cx : X.card=C.card := card_image_of_injective C (add_right_injective t)
  rw [card_union_of_disjoint dis,card_insert_of_notMem zfree,cx,Nat.card_Ico] at room
  have split := count_split T (u+a) a
  rw [tail_count] at split
  change count T (u+a+a)=count T (u+a)+R.card at split
  rw [show u+a+a=u+2*a by omega] at split
  change count T (u+2*a)=count T (u+a)+R.card at split
  have cq := block_card_le T L w
  change w+D=2*C.card at disc
  change C.card ≤ w at cq
  omega


open Finset

theorem first_gap_width {T : Finset ℕ} {a u L w D : ℕ} (wpos : 0<w) (short : w<a)
    (left : L ∈ T) (right : L+w-1 ∈ T)
    (sep : ∀ i ∈ T,∀ j ∈ T,∀ l ∈ T,l+1 < i+j ∨ i+j+2 < l)
    (disc : w+D=2*(block T L w).card) (mass : count T u+2*count T (u+a) ≤ u+D)
    (failed : u+a ≤ count T u+count T (u+a)+count T (u+2*a))
    {t v : ℕ} (ht : t ∈ T) (hv : v ∈ T) (before : t+L < u+a) (after : u+a ≤ v+L) :
    t+a ≤ v := by
  have cut := forced_gap wpos short left right sep disc mass failed v hv
  have reaches : u+2*a<v+L+w := by omega
  by_contra! narrow
  let R := block T (u+a) a
  let C := block T L w
  let H := Ico L (L+w) \ C
  let X := H.image (t+·)
  let Y := H.image (v+·)
  let J := Ico (t+L+w) (v+L)
  have ci : C ⊆ Ico L (L+w) := fun _ hi => mem_Ico.mpr (mem_filter.mp hi).2
  have ch : H.card=w-C.card := by rw [card_sdiff_of_subset ci]; simp
  have cx : X.card=H.card := card_image_of_injective _ (add_right_injective t)
  have cy : Y.card=H.card := card_image_of_injective _ (add_right_injective v)
  have hole {k x : ℕ} (hk : k ∈ T) (hit : x ∈ T) (lo : k+L ≤ x) (hi : x < k+L+w) :
      x ∈ H.image (k+·) := by
    apply mem_image.mpr
    refine ⟨x-k,mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    intro hc
    have bad := sep k hk (x-k) (mem_filter.mp hc).1 x hit
    omega
  have sub : R ⊆ (X ∪ Y) ∪ J := by
    intro x hx
    obtain ⟨hit,lo,hi⟩ := mem_filter.mp hx
    by_cases loc : x<t+L+w
    · exact mem_union_left _ (mem_union_left _ (hole ht hit (by omega) loc))
    by_cases loc' : v+L ≤ x
    · exact mem_union_left _ (mem_union_right _ (hole hv hit loc' (by omega)))
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,by omega⟩)
  have upper := card_le_card sub
  have upper' := card_union_le (X ∪ Y) J
  have upper'' := card_union_le X Y
  have cj : J.card=(v+L)-(t+L+w) := Nat.card_Ico _ _
  have s := count_split T (u+a) a
  rw [tail_count] at s
  change count T (u+a+a)=count T (u+a)+R.card at s
  rw [show u+a+a=u+2*a by omega] at s
  change count T (u+2*a)=count T (u+a)+R.card at s
  have cw : C.card ≤ w := block_card_le T L w
  change w+D=2*C.card at disc
  omega


end GreenFGY
open GreenFGY Finset

theorem OMA.solution : OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro T a u L w D apos amin sep hw short hL hR disc dbl failed
  let P := T.filter (· < u+a)
  have pack := difference_packing (u:=u) apos amin sep
  change (sums P (reverse P (u+a))).card+2*count T u ≤ 2*u at pack
  change 4*P.card ≤ (sums P (reverse P (u+a))).card+2*D at dbl
  have mass : count T u+2*count T (u+a) ≤ u+D := by
    change count T u+2*P.card ≤ u+D
    omega
  exact ⟨mass,forced_gap hw short hL hR sep disc mass failed,
    fun _ ht _ hv => first_gap_width hw short hL hR sep disc mass failed ht hv⟩
