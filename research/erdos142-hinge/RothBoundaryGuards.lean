import Mathlib

namespace Erdos142BoundaryGuards
open Finset

/-- Ordered triples include repetitions. -/
def Separated (S : Finset ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, -3 ≤ a+c-2*b → a+c-2*b ≤ 3 → a=b ∧ b=c

/-- A forbidden projection w can be realized by two arbitrarily distant new roots. -/
theorem extend_pair {S : Finset ℤ} (hs : Separated S) {M w y : ℤ}
    (hm : 4 ≤ M) (hw : -M ≤ w ∧ w ≤ M) (hy : 10*(M+1) ≤ y)
    (bounded : ∀ b ∈ S, -M ≤ b ∧ b ≤ M)
    (miss : ∀ b ∈ S, b-w < -3 ∨ 3 < b-w) :
    Separated (insert y (insert (2*y-w) S)) := by
  intro a ha b hb c hc lo hi
  simp only [mem_insert] at ha hb hc
  rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;>
    rcases hc with rfl | rfl | hc
  all_goals try exact hs _ ha _ hb _ hc lo hi
  all_goals try have := bounded _ ha
  all_goals try have := bounded _ hb
  all_goals try have := bounded _ hc
  all_goals try have := miss _ ha
  all_goals try have := miss _ hc
  all_goals omega

/-- Close triples among doubled roots can only involve the two sites of one root. -/
theorem paired_sites {S : Finset ℤ} (hs : Separated S) {a b c i j k : ℤ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1) (hk : 0 ≤ k ∧ k ≤ 1)
    (h : -1 ≤ (a+i)+(c+k)-2*(b+j) ∧ (a+i)+(c+k)-2*(b+j) ≤ 1) :
    a+i=b+j ∨ b+j=c+k ∨ a+i=c+k := by
  obtain ⟨rfl,rfl⟩ := hs _ ha _ hb _ hc (by omega) (by omega)
  omega

/-- The two far selected sites complete an arithmetic progression with x. -/
theorem guard_equation (x i j y : ℤ) :
    x + ((2*y-(x+j-2*i))+j) = 2*(y+i) := by ring

/-- The seed 0,4 protects no site beyond its eight-site safe interval. -/
theorem outside_seed {x : ℤ} (h : x < -1 ∨ 6 < x) :
    ∃ i j : ℤ, (0 ≤ i ∧ i ≤ 1) ∧ (0 ≤ j ∧ j ≤ 1) ∧
      (x+j-2*i ≤ -4 ∨ 8 ≤ x+j-2*i) := by
  rcases h with h|h
  · exact ⟨1,0,by omega,by omega,by omega⟩
  · exact ⟨0,1,by omega,by omega,by omega⟩

/-- Every possible projected point inside the safe interval is close to a seed root. -/
theorem inside_seed {x i j : ℤ} (hx : -1 ≤ x ∧ x ≤ 6)
    (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1) :
    (-3 ≤ x+j-2*i ∧ x+j-2*i ≤ 3) ∨ (1 ≤ x+j-2*i ∧ x+j-2*i ≤ 7) := by
  omega

-- Exhaust all subsets of the eight consecutive sites.
theorem eight_sites : ∀ S : Finset (Fin 8), 4 < S.card →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a.val < b.val ∧ b.val < c.val ∧
    a.val+c.val=2*b.val := by decide +kernel

#print axioms extend_pair
#print axioms paired_sites
#print axioms guard_equation
#print axioms outside_seed
#print axioms inside_seed
#print axioms eight_sites
def sites (S : Finset ℤ) := S ∪ S.image (·+1)

def Blocks (S : Finset ℤ) (P x : ℤ) : Prop :=
  ∃ v ∈ sites S, ∃ z ∈ sites S, P < v ∧ v < z ∧ x+z=2*v

private theorem sites_mono {S T : Finset ℤ} (h : S ⊆ T) : sites S ⊆ sites T := by
  exact union_subset_union h (image_subset_image h)

private theorem mem_sites {S : Finset ℤ} {x i : ℤ} (hx : x ∈ S)
    (hi : 0 ≤ i ∧ i ≤ 1) : x+i ∈ sites S := by
  rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
  · exact mem_union_left _ (by simpa)
  · exact mem_union_right _ (mem_image_of_mem _ hx)

private theorem seed : Separated {0,4} := by
  intro a ha b hb c hc lo hi
  simp only [mem_insert,mem_singleton] at ha hb hc
  omega

theorem simultaneous_guards (P : ℤ) (_hP : 7 ≤ P) (T : Finset ℤ)
    (hT : ∀ x ∈ T, -P ≤ x ∧ x ≤ P ∧ (x < -1 ∨ 6 < x)) :
    ∃ S : Finset ℤ, Separated S ∧ 0 ∈ S ∧ 4 ∈ S ∧
      (∀ b ∈ S, b=0 ∨ b=4 ∨ P+7 < b) ∧ ∀ x ∈ T, Blocks S P x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨{0,4},seed,by simp,by simp,?_,by simp⟩
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    omega
  | @insert x T fresh ih =>
    obtain ⟨S,hs,h0,h4,old,guards⟩ := ih (fun b hb => hT b (mem_insert_of_mem hb))
    obtain ⟨xl,xr,xout⟩ := hT x (mem_insert_self ..)
    obtain ⟨i,j,hi,hj,hw⟩ := outside_seed xout
    let w := x+j-2*i
    let M := P+10+∑ b ∈ S, |b|
    have nonneg : 0 ≤ ∑ b ∈ S, |b| := sum_nonneg (fun b _ => abs_nonneg b)
    have large : P+10 ≤ M := by dsimp [M]; omega
    have bound (b : ℤ) (hb : b ∈ S) : -M ≤ b ∧ b ≤ M := by
      have h := single_le_sum (fun t (_ : t ∈ S) => abs_nonneg t) hb
      change |b| ≤ ∑ t ∈ S, |t| at h
      obtain ⟨_,_⟩ := abs_le.mp h
      dsimp [M]; omega
    have safe (b : ℤ) (hb : b ∈ S) : b-w < -3 ∨ 3 < b-w := by
      have := old b hb
      dsimp [w]; omega
    let y := 10*(M+1)
    let U := insert y (insert (2*y-w) S)
    have sub : S ⊆ U := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    have hy : P+7 < y := by dsimp [y]; omega
    have hz : P+7 < 2*y-w := by dsimp [w]; omega
    refine ⟨U,extend_pair hs (by omega) (by dsimp [w]; omega) le_rfl bound safe,
      sub h0,sub h4,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact Or.inr (Or.inr hy)
      rcases mem_insert.mp hb with rfl|hb
      · exact Or.inr (Or.inr hz)
      exact old b hb
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨y+i,mem_sites (mem_insert_self ..) hi,
          (2*y-w)+j,mem_sites (mem_insert_of_mem (mem_insert_self ..)) hj,
          by omega,by dsimp [w]; omega,guard_equation _ _ _ _⟩
      obtain ⟨v,hv,z,hz',hr⟩ := guards _ ha
      exact ⟨v,sites_mono sub hv,z,sites_mono sub hz',hr⟩

private theorem eight_int : ∀ S ∈ (Icc (-1 : ℤ) 6).powerset, 4 < S.card →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ a+c=2*b := by decide +kernel

/-- No change confined to [-P,P] can improve the original four occupied sites.
    It suffices for the comparison to retain the protected sites to the right. -/
theorem boundary_obstruction (P : ℤ) (hP : 7 ≤ P) :
    ∃ S : Finset ℤ, Separated S ∧
      (sites S ∩ Icc (-P) P) = {0,1,4,5} ∧
      ∀ B : Finset ℤ, (∀ v ∈ sites S, P < v → v ∈ B) →
        (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c → a+c ≠ 2*b) →
        (B ∩ Icc (-P) P).card ≤ 4 := by
  classical
  let T := (Icc (-P) P).filter (fun x => x < -1 ∨ 6 < x)
  have rules (x : ℤ) (hx : x ∈ T) := And.intro (mem_Icc.mp (mem_filter.mp hx).1) (mem_filter.mp hx).2
  obtain ⟨S,hs,h0,h4,old,guards⟩ := simultaneous_guards P hP T
    (fun x hx => ⟨(rules x hx).1.1,(rules x hx).1.2,(rules x hx).2⟩)
  refine ⟨S,hs,?_,?_⟩
  · ext x
    simp only [mem_inter,mem_Icc,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hx,l,r⟩
      rcases mem_union.mp hx with hx|hx
      · have := old x hx; omega
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have := old a ha; omega
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨mem_union_left _ h0,by omega,by omega⟩
      · exact ⟨mem_union_right _ (mem_image_of_mem (·+1) h0),by omega,by omega⟩
      · exact ⟨mem_union_left _ h4,by omega,by omega⟩
      · exact ⟨mem_union_right _ (mem_image_of_mem (·+1) h4),by omega,by omega⟩
  · intro B keep free
    let V := B ∩ Icc (-P) P
    have sub : V ⊆ Icc (-1 : ℤ) 6 := by
      intro x hx
      obtain ⟨hb,hr⟩ := mem_inter.mp hx
      by_contra outside
      have bad : x < -1 ∨ 6 < x := by simp only [mem_Icc] at outside; omega
      obtain ⟨v,hv,z,hz,pv,vz,eq⟩ := guards x (mem_filter.mpr ⟨hr,bad⟩)
      have xr := (mem_Icc.mp hr).2
      exact free x hb v (keep v hv pv) z (keep z hz (by omega)) (by omega) vz eq
    by_contra! many
    obtain ⟨a,ha,b,hb,c,hc,ab,bc,eq⟩ := eight_int V (mem_powerset.mpr sub) many
    exact free a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 c (mem_inter.mp hc).1 ab bc eq

#print axioms simultaneous_guards
#print axioms boundary_obstruction

/-- Once the three packets are separated, only an old point, a first-packet
    midpoint and a second-packet endpoint can have a bounded mixed defect. -/
theorem packet_union {S U V : Finset ℤ} {M Y : ℤ}
    (_mpos : 0 ≤ M) (far : 10*(M+1) ≤ Y)
    (sS : Separated S) (sU : Separated U) (sV : Separated V)
    (bS : ∀ a ∈ S, -M ≤ a ∧ a ≤ M)
    (bU : ∀ a ∈ U, Y-M ≤ a ∧ a ≤ Y+M)
    (bV : ∀ a ∈ V, 2*Y-M ≤ a ∧ a ≤ 2*Y+M)
    (cross : ∀ b ∈ S, ∀ u ∈ U, ∀ v ∈ V, b+v-2*u < -3 ∨ 3 < b+v-2*u) :
    Separated (S ∪ U ∪ V) := by
  intro a ha b hb c hc lo hi
  simp only [mem_union] at ha hb hc
  rcases ha with (ha|ha)|ha <;> rcases hb with (hb|hb)|hb <;> rcases hc with (hc|hc)|hc
  all_goals first | exact sS _ ha _ hb _ hc lo hi | exact sU _ ha _ hb _ hc lo hi |
    exact sV _ ha _ hb _ hc lo hi | skip
  all_goals first | have := bS _ ha | have := bU _ ha | have := bV _ ha
  all_goals first | have := bS _ hb | have := bU _ hb | have := bV _ hb
  all_goals first | have := bS _ hc | have := bU _ hc | have := bV _ hc
  all_goals try have := cross _ ha _ hb _ hc
  all_goals try have := cross _ hc _ hb _ ha
  all_goals omega

/-- Read the t binary digits of n as base-four digits. -/
def digit : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => 4*digit t (n/2) + n%2

theorem digit_cover (t x : ℕ) (hx : x < 4^t) :
    ∃ a < 2^t, ∃ b < 2^t, 2*digit t a+digit t b = x := by
  induction t generalizing x with
  | zero =>
    simp at hx
    exact ⟨0,by decide,0,by decide,by simp [digit]; omega⟩
  | succ t ih =>
    rw [pow_succ] at hx
    obtain ⟨a,ha,b,hb,he⟩ := ih (x/4) (by omega)
    let i := x%4/2
    let j := x%2
    have hi : i < 2 := by dsimp [i]; omega
    have hj : j < 2 := by dsimp [j]; omega
    refine ⟨2*a+i,by rw [pow_succ]; omega,2*b+j,by rw [pow_succ]; omega,?_⟩
    have sa : (2*a+i)/2=a := by omega
    have sb : (2*b+j)/2=b := by omega
    have ma : (2*a+i)%2=i := by omega
    have mb : (2*b+j)%2=j := by omega
    simp only [digit,sa,sb,ma,mb]
    dsimp [i,j]; omega

theorem digit_free (t a b c : ℕ) (h : digit t a+digit t c = 2*digit t b) :
    digit t a = digit t b ∧ digit t b = digit t c := by
  induction t generalizing a b c with
  | zero => simp [digit]
  | succ t ih =>
    simp only [digit] at h ⊢
    have ds := ih (a/2) (b/2) (c/2) (by omega)
    omega

#print axioms packet_union
#print axioms digit_cover
#print axioms digit_free

end Erdos142BoundaryGuards
