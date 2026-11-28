import RothBoundaryGuards

open Finset
open Erdos142BoundaryGuards
namespace Erdos142InteriorPairs

/-- Coordinates are translated so the root under discussion is zero. -/
def Outer (C : Finset ℤ) (x : ℤ) : Prop :=
  ∃ a ∈ C, a ≠ 0 ∧ ∃ i : ℤ, (0 ≤ i ∧ i ≤ 1) ∧ x=a+i

def Piece (C : Finset ℤ) (e x : ℤ) : Prop :=
  Outer C x ∨ x = -1 ∨ x=e ∨ x=2

def Tight (C : Finset ℤ) : Prop :=
  ∃ a ∈ C, a= -5 ∨ a= -4 ∨ a=4 ∨ a=5

def Centered (C : Finset ℤ) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, a < 0 ∧ 0 < b ∧ (a+b= -4 ∨ a+b=4)

def Good (P : ℤ → Prop) : Prop :=
  ∀ a b c, P a → P b → P c → a<b → b<c → a+c ≠ 2*b

private theorem gap {C : Finset ℤ} (hc : Separated C) (h0 : 0 ∈ C)
    {a : ℤ} (ha : a ∈ C) (ne : a ≠ 0) : a ≤ -4 ∨ 4 ≤ a := by
  by_contra! h
  have := hc a ha 0 h0 0 h0 (by omega) (by omega)
  omega

theorem repair_iff {C : Finset ℤ} (hc : Separated C) (h0 : 0 ∈ C)
    {e : ℤ} (he : e=0 ∨ e=1) :
    Good (Piece C e) ↔ ¬ Tight C ∧ ¬ Centered C := by
  constructor
  · intro free
    have l : Piece C e (-1) := Or.inr (Or.inl rfl)
    have r : Piece C e 2 := Or.inr (Or.inr (Or.inr rfl))
    have pt {a i : ℤ} (ha : a ∈ C) (h : a ≠ 0) (bit : 0 ≤ i ∧ i ≤ 1) :
        Piece C e (a+i) := Or.inl ⟨a,ha,h,i,bit,rfl⟩
    constructor
    · rintro ⟨a,ha,ha'⟩
      rcases ha' with rfl|rfl|rfl|rfl
      · exact free _ _ _ (pt ha (by decide) (i:=1) (by decide)) l r (by decide) (by decide) (by decide)
      · exact free _ _ _ (pt ha (by decide) (i:=0) (by decide)) l r (by decide) (by decide) (by decide)
      · exact free _ _ _ l r (pt ha (by decide) (i:=1) (by decide)) (by decide) (by decide) (by decide)
      · exact free _ _ _ l r (pt ha (by decide) (i:=0) (by decide)) (by decide) (by decide) (by decide)
    · rintro ⟨a,ha,b,hb,al,br,eq⟩
      have := gap hc h0 ha (by omega)
      have := gap hc h0 hb (by omega)
      rcases eq with eq|eq
      · exact free _ _ _ (pt ha (by omega) (i:=1) (by decide)) l
          (pt hb (by omega) (i:=1) (by decide)) (by omega) (by omega) (by omega)
      · exact free _ _ _ (pt ha (by omega) (i:=0) (by decide)) r
          (pt hb (by omega) (i:=0) (by decide)) (by omega) (by omega) (by omega)
  · rintro ⟨tight,centered⟩ a b c ha hb hc' ab bc eq
    have distant {s : ℤ} (hs : s ∈ C) (ne : s ≠ 0) : s ≤ -6 ∨ 6 ≤ s := by
      have := gap hc h0 hs ne
      have no : ¬ (s= -5 ∨ s= -4 ∨ s=4 ∨ s=5) := fun h => tight ⟨s,hs,h⟩
      omega
    have coords {x : ℤ} (hx : Piece C e x) :
        (∃ s ∈ C, (s ≤ -6 ∨ 6 ≤ s) ∧ ∃ i : ℤ, (0 ≤ i ∧ i ≤ 1) ∧ x=s+i) ∨
        (x= -1 ∨ x=e ∨ x=2) := by
      rcases hx with ⟨s,hs,ne,i,hi,eq'⟩|h
      · exact Or.inl ⟨s,hs,distant hs ne,i,hi,eq'⟩
      · exact Or.inr h
    rcases coords ha with ⟨p,hp,dp,i,hi,rfl⟩|ha
    all_goals rcases coords hb with ⟨q,hq,dq,j,hj,rfl⟩|hb
    all_goals rcases coords hc' with ⟨s,hs,ds,k,hk,rfl⟩|hc'
    · have := paired_sites hc hp hq hs hi hj hk (by omega)
      omega
    · have := hc p hp q hq 0 h0 (by omega) (by omega)
      omega
    · by_cases near : -3 ≤ p+s ∧ p+s ≤ 3
      · have := hc p hp 0 h0 s hs (by omega) (by omega)
        omega
      · exact centered ⟨p,hp,s,hs,by omega,by omega,by omega⟩
    · omega
    · have := hc 0 h0 q hq s hs (by omega) (by omega)
      omega
    · omega
    · omega
    · omega

#print axioms repair_iff

/-- At most one adjacent root can be within four or five on either side. -/
theorem no_consecutive_tight {C : Finset ℤ} (hc : Separated C)
    {a b c : ℤ} (ha : a ∈ C) (hb : b ∈ C) (hc' : c ∈ C)
    (left : b-a=4 ∨ b-a=5) (right : c-b=4 ∨ c-b=5) : False := by
  have := hc a ha b hb c hc' (by omega) (by omega)
  omega

#print axioms no_consecutive_tight
private theorem digit_choice {u v w t : ℤ} (hu : u=4 ∨ u=5)
    (hv : v=4 ∨ v=5) (hw : w=4 ∨ w=5) (ht : -11 ≤ t ∧ t ≤ 11) :
    ∃ i j k : ℤ, (i=0 ∨ i=u) ∧ (j=0 ∨ j=v) ∧ (k=0 ∨ k=w) ∧
      -3 ≤ t+i+k-2*j ∧ t+i+k-2*j ≤ 3 := by
  have alt : (-3 ≤ t ∧ t ≤ 3) ∨ (-3 ≤ t+u ∧ t+u ≤ 3) ∨
      (-3 ≤ t+u+w ∧ t+u+w ≤ 3) ∨ (-3 ≤ t+u-2*v ∧ t+u-2*v ≤ 3) ∨
      (-3 ≤ t-2*v ∧ t-2*v ≤ 3) := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> omega
  rcases alt with h|h|h|h|h
  · exact ⟨0,0,0,by simp,by simp,by simp,by omega,by omega⟩
  · exact ⟨u,0,0,by simp,by simp,by simp,by omega,by omega⟩
  · exact ⟨u,0,w,by simp,by simp,by simp,by omega,by omega⟩
  · exact ⟨u,v,0,by simp,by simp,by simp,by omega,by omega⟩
  · exact ⟨0,v,0,by simp,by simp,by simp,by omega,by omega⟩

/-- Roots of the disjoint tight pairs have a larger forbidden defect interval,
    including triples with two equal packet roots. -/
theorem matched_separation {C D : Finset ℤ} (hc : Separated C) (d : ℤ → ℤ)
    (gaps : ∀ a ∈ D, d a=4 ∨ d a=5)
    (inside : ∀ a ∈ D, ∀ i, (i=0 ∨ i=d a) → a+i ∈ C)
    (apart : ∀ a ∈ D, ∀ b ∈ D, ∀ i j, (i=0 ∨ i=d a) →
      (j=0 ∨ j=d b) → a+i=b+j → a=b)
    {a b c : ℤ} (ha : a ∈ D) (hb : b ∈ D) (hc' : c ∈ D)
    (close : -11 ≤ a+c-2*b ∧ a+c-2*b ≤ 11) : a=b ∧ b=c := by
  obtain ⟨i,j,k,hi,hj,hk,lo,up⟩ := digit_choice (gaps a ha) (gaps b hb) (gaps c hc') close
  obtain ⟨ab,bc⟩ := hc _ (inside _ ha _ hi) _ (inside _ hb _ hj) _ (inside _ hc' _ hk)
    (by omega) (by omega)
  exact ⟨apart a ha b hb i j hi hj ab,apart b hb c hc' j k hj hk bc⟩

/-- For such packet roots, division by six produces an ordinary Roth set. -/
theorem quotient_six {D : Finset ℤ}
    (strong : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, -11 ≤ a+c-2*b ∧ a+c-2*b ≤ 11 → a=b ∧ b=c) :
    Set.InjOn (fun a : ℤ => a/6) (↑D : Set ℤ) ∧
      Good (fun x => x ∈ D.image (fun a => a/6)) := by
  constructor
  · intro a ha b hb he
    dsimp at he
    exact (strong a ha b hb b hb (by omega)).1
  · intro x y z hx hy hz xy yz he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    obtain ⟨h,_⟩ := strong a ha b hb c hc (by omega)
    omega

#print axioms matched_separation
#print axioms quotient_six

def Bits (i : ℤ) : Prop := i=0 ∨ i=1 ∨ i=3 ∨ i=4

def lift (a i : ℤ) := (5*a+5)/6+i

private theorem lift_err {a i : ℤ} (h : Bits i) :
    0 ≤ 6*lift a i-5*a ∧ 6*lift a i-5*a ≤ 29 := by
  dsimp [lift]
  rcases h with rfl|rfl|rfl|rfl <;> omega

theorem lift_injective {D : Finset ℤ}
    (strong : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, -11 ≤ a+c-2*b ∧ a+c-2*b ≤ 11 → a=b ∧ b=c)
    {a b i j : ℤ} (ha : a ∈ D) (hb : b ∈ D) (hi : Bits i) (hj : Bits j)
    (eq : lift a i = lift b j) : a=b ∧ i=j := by
  have := lift_err (a:=a) hi
  have := lift_err (a:=b) hj
  have ab := (strong a ha b hb b hb (by omega)).1
  dsimp [lift] at eq; subst b; omega

theorem lift_free {D : Finset ℤ}
    (strong : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, -11 ≤ a+c-2*b ∧ a+c-2*b ≤ 11 → a=b ∧ b=c) :
    Good (fun x => ∃ a ∈ D, ∃ i, Bits i ∧ x=lift a i) := by
  rintro _ _ _ ⟨a,ha,i,hi,rfl⟩ ⟨b,hb,j,hj,rfl⟩ ⟨c,hc,k,hk,rfl⟩ ab bc eq
  have := lift_err (a:=a) hi
  have := lift_err (a:=b) hj
  have := lift_err (a:=c) hk
  obtain ⟨rfl,rfl⟩ := strong a ha b hb c hc (by omega)
  dsimp [lift] at ab bc eq
  dsimp [Bits] at hi hj hk
  omega

theorem lift_range {n a i : ℤ} (ha : 0 ≤ a ∧ a+6 ≤ n) (hi : Bits i) :
    0 ≤ lift a i ∧ lift a i < (5*n+5)/6 := by
  dsimp [lift]; dsimp [Bits] at hi; omega

#print axioms lift_injective
#print axioms lift_free
#print axioms lift_range

private theorem interval_rank (B : Finset ℤ) (n : ℕ)
    (fit : ∀ x ∈ B, 0 ≤ x ∧ x < (n : ℤ)) (good : Good (fun x => x ∈ B)) :
    B.card ≤ rothNumberNat n := by
  classical
  let A := B.image Int.toNat
  have fr : ThreeAPFree (↑A : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro a ha b hb c hc eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    have := fit x hx; have := fit y hy; have := fit z hz
    rcases lt_trichotomy x z with lt|rfl|gt
    · exact (good x y z hx hy hz (by omega) (by omega) (by omega)).elim
    · rfl
    · exact (good z y x hz hy hx (by omega) (by omega) (by omega)).elim
  apply fr.le_rothNumberNat
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have := fit a ha
    omega
  · apply card_image_of_injOn
    intro a ha b hb eq
    have := fit a ha; have := fit b hb; omega

theorem packet_ranks (D : Finset ℤ) (n : ℕ)
    (fit : ∀ a ∈ D, 0 ≤ a ∧ a+6 ≤ (n : ℤ))
    (strong : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, -11 ≤ a+c-2*b ∧ a+c-2*b ≤ 11 → a=b ∧ b=c) :
    D.card ≤ rothNumberNat (n/6) ∧ 4*D.card ≤ rothNumberNat ((5*n+5)/6) := by
  classical
  constructor
  · let H := D.image (fun a => a/6)
    have := quotient_six strong
    have size : H.card = D.card := card_image_of_injOn this.1
    rw [← size]
    apply interval_rank H _ _ this.2
    intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; have := fit a ha; omega
  · let I : Finset ℤ := {0,1,3,4}
    have bits {i : ℤ} (hi : i ∈ I) : Bits i := by
      simpa only [I,Bits,mem_insert,mem_singleton] using hi
    let f := fun t : ℤ × ℤ => lift t.1 t.2
    let B := (D ×ˢ I).image f
    have size : B.card = 4*D.card := by
      have inj : Set.InjOn f (↑(D ×ˢ I) : Set (ℤ × ℤ)) := by
        rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
        obtain ⟨ha,hi⟩ := mem_product.mp ha
        obtain ⟨hb,hj⟩ := mem_product.mp hb
        obtain ⟨rfl,rfl⟩ := lift_injective strong ha hb (bits hi) (bits hj) eq
        rfl
      dsimp [B]; rw [card_image_of_injOn inj,card_product]
      have hI : I.card=4 := by decide +kernel
      rw [hI,Nat.mul_comm]
    rw [← size]
    apply interval_rank
    · intro x hx
      obtain ⟨⟨a,i⟩,h,rfl⟩ := mem_image.mp hx
      have := lift_range (fit a (mem_product.mp h).1) (bits (mem_product.mp h).2)
      dsimp [f]; omega
    · intro x y z hx hy hz
      have mem {p : ℤ} (h : p ∈ B) : ∃ a ∈ D, ∃ i, Bits i ∧ p=lift a i := by
        obtain ⟨⟨a,i⟩,hi,rfl⟩ := mem_image.mp h
        exact ⟨a,(mem_product.mp hi).1,i,bits (mem_product.mp hi).2,rfl⟩
      exact lift_free strong x y z (mem hx) (mem hy) (mem hz)

#print axioms packet_ranks

/-- Rank loss paid by the unpaired roots, with the actual interval endpoints. -/
theorem covered_rank (C Z : Finset ℤ) (n : ℕ) (hc : Separated C)
    (fit : ∀ a ∈ C, 0 ≤ a ∧ a+2 ≤ (n : ℤ))
    (loc : ∀ a ∈ C, a ∈ Z ∨ ∃ b ∈ C, b-a=4 ∨ b-a=5 ∨ a-b=4 ∨ a-b=5) :
    2*C.card ≤ 2*Z.card + min (4*rothNumberNat (n/6)) (rothNumberNat ((5*n+5)/6)) := by
  classical
  let D := C.filter (fun a => a+4 ∈ C ∨ a+5 ∈ C)
  let d := fun a : ℤ => if a+4 ∈ C then (4 : ℤ) else 5
  have gaps (a : ℤ) : d a=4 ∨ d a=5 := by dsimp [d]; split_ifs <;> simp
  have base {a : ℤ} (ha : a ∈ D) : a ∈ C := (mem_filter.mp ha).1
  have top {a : ℤ} (ha : a ∈ D) : a+d a ∈ C := by
    have h := (mem_filter.mp ha).2
    dsimp [d]; split_ifs with e
    · exact e
    · exact h.resolve_left e
  have dist {a b : ℤ} (ha : a ∈ C) (hb : b ∈ C) :
      a=b ∨ 4 ≤ a-b ∨ 4 ≤ b-a := by
    by_contra! h
    have := hc a ha b hb b hb (by omega) (by omega)
    omega
  have apart (a : ℤ) (ha : a ∈ D) (b : ℤ) (hb : b ∈ D)
      (i j : ℤ) (hi : i=0 ∨ i=d a) (hj : j=0 ∨ j=d b) (eq : a+i=b+j) : a=b := by
    have al := gaps a; have bl := gaps b
    have far := dist (base ha) (base hb)
    by_contra ne
    rcases (show (b-a=4 ∨ b-a=5) ∨ (a-b=4 ∨ a-b=5) by omega) with h|h
    · exact no_consecutive_tight hc (base ha) (base hb) (top hb) h (by omega)
    · exact no_consecutive_tight hc (base hb) (base ha) (top ha) h (by omega)
  have incl (a : ℤ) (ha : a ∈ D) (i : ℤ) (hi : i=0 ∨ i=d a) : a+i ∈ C := by
    rcases hi with rfl|rfl
    · simpa using base ha
    · exact top ha
  have packfit (a : ℤ) (ha : a ∈ D) : 0 ≤ a ∧ a+6 ≤ (n : ℤ) := by
    have := fit a (base ha); have := fit (a+d a) (top ha); have := gaps a; omega
  have ranks := packet_ranks D n packfit
    (fun _ ha _ hb _ hc' close => matched_separation hc d (fun a _ => gaps a) incl apart ha hb hc' close)
  let E := D.image (fun a => a+d a)
  have cover : C ⊆ (D ∪ E) ∪ Z := by
    intro a ha
    rcases loc a ha with hz|⟨b,hb,near⟩
    · exact mem_union_right _ hz
    apply mem_union_left
    by_cases ab : a < b
    · apply mem_union_left
      apply mem_filter.mpr; refine ⟨ha,?_⟩
      rcases (show a+4=b ∨ a+5=b by omega) with eq|eq <;> simp [eq,hb]
    · apply mem_union_right
      have up : b+4=a ∨ b+5=a := by omega
      have hD : b ∈ D := mem_filter.mpr ⟨hb, by rcases up with eq|eq <;> simp [eq,ha]⟩
      have := dist (top hD) ha; have := gaps b
      exact mem_image.mpr ⟨b,hD,by omega⟩
  have cc := card_le_card cover
  have c1 := card_union_le (D ∪ E) Z
  have c2 := card_union_le D E
  have c3 : E.card ≤ D.card := card_image_le
  omega

#print axioms covered_rank

end Erdos142InteriorPairs
