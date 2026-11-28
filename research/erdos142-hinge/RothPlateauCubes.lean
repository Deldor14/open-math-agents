import Mathlib

open Finset
namespace Erdos142PlateauCubes

def Neighbor (h x y : ℕ) : Prop := x+h=y ∨ y+h=x

def Missing (h : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c →
    ¬ (a+c=2*b+h ∨ a+c+h=2*b)

def Paired (h : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∃ y ∈ A, Neighbor h x y

/-- Split an isolated point into two copies and translate its right side by h. -/
theorem split_isolated {n h p : ℕ} (pos : 0 < h) (A : Finset ℕ)
    (fit : A ⊆ range n) (free : ThreeAPFree (↑A : Set ℕ)) (no : Missing h A)
    (hp : p ∈ A) (isolated : ∀ y ∈ A, ¬ Neighbor h p y) :
    A.card+1 ≤ rothNumberNat (n+h) := by
  classical
  let f := fun x : ℕ => if x ≤ p then x else x+h
  let B := insert (p+h) (A.image f)
  have inj : Function.Injective f := by
    intro x y eq; dsimp [f] at eq; split_ifs at eq <;> omega
  have fresh : p+h ∉ A.image f := by
    intro hit; obtain ⟨x,_,eq⟩ := mem_image.mp hit
    dsimp [f] at eq; split_ifs at eq <;> omega
  have lift {v : ℕ} (hv : v ∈ B) :
      ∃ x ∈ A, (v=x ∧ x ≤ p) ∨ (v=x+h ∧ p ≤ x) := by
    rcases mem_insert.mp hv with he|hi
    · exact ⟨p,hp,Or.inr ⟨he,le_rfl⟩⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      refine ⟨x,hx,?_⟩; dsimp [f]; split_ifs <;> omega
  have out : ThreeAPFree (↑B : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro X hX Y hY Z hZ eq
    obtain ⟨a,ha,la⟩ := lift hX
    obtain ⟨b,hb,lb⟩ := lift hY
    obtain ⟨c,hc,lc⟩ := lift hZ
    have fr : a+c=b+b → a=c := threeAPFree_iff_eq_right.mp free ha hb hc
    have bad := no a ha b hb c hc
    have ap := isolated a ha; have bp := isolated b hb; have cp := isolated c hc
    unfold Neighbor at ap bp cp
    rcases la with ⟨rfl,la⟩|⟨rfl,la⟩ <;>
      rcases lb with ⟨rfl,lb⟩|⟨rfl,lb⟩ <;>
      rcases lc with ⟨rfl,lc⟩|⟨rfl,lc⟩ <;> omega
  apply out.le_rothNumberNat
  · intro v hv
    obtain ⟨x,hx,sides⟩ := lift hv
    have := mem_range.mp (fit hx); omega
  · dsimp [B]; rw [card_insert_of_notMem fresh,card_image_of_injective _ inj]

/-- Absence of one exact defect throughout an available plateau forces perfect pairing. -/
theorem plateau_paired {n h : ℕ} (pos : 0 < h) (A : Finset ℕ)
    (fit : A ⊆ range n) (free : ThreeAPFree (↑A : Set ℕ)) (no : Missing h A)
    (plateau : rothNumberNat (n+h) ≤ A.card) : Paired h A := by
  intro p hp
  by_contra! iso
  have bound := split_isolated pos A fit free no hp iso
  omega

private def starts (A : Finset ℕ) (h : ℕ) := A.filter (fun x => x+h ∈ A)

private theorem paired_layer {A : Finset ℕ} {h : ℕ} (pos : 0 < h)
    (fr : ThreeAPFree (↑A : Set ℕ)) (pairs : Paired h A) :
    A = starts A h ∪ (starts A h).image (fun x => x+h) ∧
    Disjoint (starts A h) ((starts A h).image (fun x => x+h)) := by
  classical
  let B := starts A h
  let C := B.image (fun x => x+h)
  have cover : A = B ∪ C := by
    ext x; constructor
    · intro hx
      obtain ⟨y,hy,edge⟩ := pairs x hx
      rcases edge with e|e
      · apply mem_union_left; apply mem_filter.mpr; exact ⟨hx,e ▸ hy⟩
      · apply mem_union_right; apply mem_image.mpr
        exact ⟨y,mem_filter.mpr ⟨hy,e ▸ hx⟩,e⟩
    · intro hx
      rcases mem_union.mp hx with b|c
      · exact (mem_filter.mp b).1
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp c
        exact (mem_filter.mp hy).2
  have dis : Disjoint B C := by
    rw [disjoint_left]
    intro x hx hc
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    have e := threeAPFree_iff_eq_right.mp fr (mem_filter.mp hy).1 (mem_filter.mp hx).1
      (mem_filter.mp hx).2 (show y+(y+h+h)=(y+h)+(y+h) by omega)
    omega
  exact ⟨cover,dis⟩

private theorem starts_card {A : Finset ℕ} {h : ℕ} (pos : 0 < h)
    (fr : ThreeAPFree (↑A : Set ℕ)) (pairs : Paired h A) :
    A.card = 2*(starts A h).card := by
  let B := starts A h
  let C := B.image (fun x => x+h)
  obtain ⟨cover,dis⟩ := paired_layer pos fr pairs
  calc
    A.card = (B ∪ C).card := congrArg Finset.card cover
    _ = B.card+C.card := card_union_of_disjoint dis
    _ = 2*B.card := by
      have c : C.card = B.card := card_image_of_injective _ (by intro a b eq; change a+h=b+h at eq; omega)
      omega

private theorem paired_starts {A : Finset ℕ} {t h : ℕ} (tp : 0 < t) (ne : h ≠ t)
    (free : ThreeAPFree (↑A : Set ℕ)) (no : Missing h A)
    (pt : Paired t A) (ph : Paired h A) : Paired h (starts A t) := by
  intro x hx
  have base := (mem_filter.mp hx).1
  have top := (mem_filter.mp hx).2
  obtain ⟨y,hy,xy⟩ := ph x base
  refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,xy⟩
  obtain ⟨z,hz,yz⟩ := pt y hy
  rcases yz with up|down
  · rwa [up]
  · exfalso
    have a : x+t ≠ x := by omega
    have b : x ≠ z := by unfold Neighbor at xy; omega
    have c : x+t ≠ z := by
      intro eq
      have e := threeAPFree_iff_eq_right.mp free base top hy
        (show x+y=(x+t)+(x+t) by omega)
      omega
    have impossible := no (x+t) top x base z hz a b c
    unfold Neighbor at xy
    omega

/-- Simultaneously missing paired directions each contribute a factor of two. -/
theorem simultaneous_divisibility (H A : Finset ℕ)
    (free : ThreeAPFree (↑A : Set ℕ))
    (data : ∀ h ∈ H, 0 < h ∧ Missing h A ∧ Paired h A) :
    2^H.card ∣ A.card := by
  classical
  induction H using Finset.induction_on generalizing A with
  | empty => simp
  | @insert t H new ih =>
    obtain ⟨tp,_,pt⟩ := data t (mem_insert_self _ _)
    let B := starts A t
    have sub : B ⊆ A := filter_subset _ _
    have smaller : 2^H.card ∣ B.card := by
      apply ih B (free.mono (fun _ hx => sub hx))
      intro h hh
      obtain ⟨hp,no,ph⟩ := data h (mem_insert_of_mem hh)
      refine ⟨hp,?_,paired_starts tp (fun eq => new (eq ▸ hh)) free no pt ph⟩
      intro a ha b hb c hc
      exact no a (sub ha) b (sub hb) c (sub hc)
    rw [card_insert_of_notMem new,pow_succ,starts_card tp free pt,mul_comm 2]
    exact Nat.mul_dvd_mul_right smaller 2

/-- Full result for the genuine Roth rank on a plateau. -/
theorem missing_steps_divide_rank {n : ℕ} (H A : Finset ℕ)
    (fit : A ⊆ range n) (free : ThreeAPFree (↑A : Set ℕ))
    (data : ∀ h ∈ H, 0 < h ∧ Missing h A ∧ rothNumberNat (n+h) ≤ A.card) :
    2^H.card ∣ A.card := by
  apply simultaneous_divisibility H A free
  intro h hh
  obtain ⟨pos,no,cap⟩ := data h hh
  exact ⟨pos,no,plateau_paired pos A fit free no cap⟩

/-- Every missing paired direction gives an actual binomial factor. The same set of base
    sites and the same directions work for every evaluation in the chosen semiring. -/
theorem simultaneous_factors {K : Type*} [CommSemiring K] (H A : Finset ℕ)
    (free : ThreeAPFree (↑A : Set ℕ))
    (data : ∀ h ∈ H, 0 < h ∧ Missing h A ∧ Paired h A) :
    ∃ S ⊆ A, ∀ z : K, (∑ a ∈ A, z^a) = (∑ a ∈ S, z^a)*∏ h ∈ H, (1+z^h) := by
  classical
  induction H using Finset.induction_on generalizing A with
  | empty =>
    exact ⟨A,Subset.rfl,by simp⟩
  | @insert t H new ih =>
    obtain ⟨tp,_,pt⟩ := data t (mem_insert_self _ _)
    let B := starts A t
    have sub : B ⊆ A := filter_subset _ _
    have tail : ∀ h ∈ H, 0 < h ∧ Missing h B ∧ Paired h B := by
      intro h hh
      obtain ⟨hp,no,ph⟩ := data h (mem_insert_of_mem hh)
      refine ⟨hp,?_,paired_starts tp (fun eq => new (eq ▸ hh)) free no pt ph⟩
      intro a ha b hb c hc
      exact no a (sub ha) b (sub hb) c (sub hc)
    obtain ⟨S,ss,ihz⟩ := ih B (free.mono (fun _ hx => sub hx)) tail
    refine ⟨S,ss.trans sub,?_⟩
    intro z
    obtain ⟨cover,dis⟩ := paired_layer tp free pt
    have sumEq : (∑ a ∈ A, z^a) = (∑ a ∈ B, z^a)*(1+z^t) := by
      conv_lhs => rw [cover,Finset.sum_union dis]
      rw [Finset.sum_image]
      · change (∑ a ∈ B, z^a) + (∑ a ∈ B, z^(a+t)) = _
        simp only [pow_add,Finset.sum_mul,mul_add,mul_one]
      · intro a _ b _ e; change a+t=b+t at e; omega
    rw [sumEq,ihz,prod_insert new]
    ring

/-- Few initial positions in a finite interval see a rank jump within a fixed distance. -/
theorem exceptional_windows (x w H : ℕ) :
    ((range w).filter (fun i => rothNumberNat (x+i) < rothNumberNat (x+i+H))).card ≤
      H*(rothNumberNat (x+w+H)-rothNumberNat x) := by
  classical
  let F := fun j : ℕ => rothNumberNat (x+j)
  have mono : Monotone F := fun _ _ hj => rothNumberNat.monotone (Nat.add_le_add_left hj x)
  have telescopes (a k : ℕ) :
      (∑ i ∈ range k, (F (a+i+1)-F (a+i))) = F (a+k)-F a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih]
      have u := mono (show a ≤ a+k by omega)
      have v := mono (show a+k ≤ a+k+1 by omega)
      have eq : a+(k+1) = a+k+1 := by omega
      rw [eq]; omega
  have sumBound (j : ℕ) (hj : j ∈ range H) :
      (∑ i ∈ range w, (F (i+j+1)-F (i+j))) ≤ F (w+H)-F 0 := by
    simp_rw [Nat.add_comm _ j]
    rw [telescopes]
    have hj' := mem_range.mp hj
    have a := mono (show j+w ≤ w+H by omega)
    have b := mono (show 0 ≤ j by omega)
    omega
  simp only [Nat.add_assoc]
  change ((range w).filter (fun i => F i < F (i+H))).card ≤ _
  calc
    _ ≤ ∑ i ∈ range w, (F (i+H)-F i) := by
      rw [Finset.card_filter]
      apply sum_le_sum
      intro i _; split_ifs <;> omega
    _ = ∑ i ∈ range w, ∑ j ∈ range H, (F (i+j+1)-F (i+j)) := by
      apply sum_congr rfl; intro i _; exact (telescopes i H).symm
    _ = ∑ j ∈ range H, ∑ i ∈ range w, (F (i+j+1)-F (i+j)) := sum_comm
    _ ≤ ∑ _j ∈ range H, (F (w+H)-F 0) := sum_le_sum sumBound
    _ = _ := by simp [F]

/-- Replace the minimum by its two left translates. The rest of the set is translated
    up by t in the natural-number model so that no negative positions are needed. -/
theorem two_boundary_gain {n p s t : ℕ} (sp : 0 < s) (st : s < t) (A : Finset ℕ)
    (fit : A ⊆ range n) (free : ThreeAPFree (↑A : Set ℕ))
    (ns : Missing s A) (nt : Missing t A)
    (hp : p ∈ A) (lowest : ∀ a ∈ A, p ≤ a) (top : p+t ∈ A) (corner : p+s+t ∈ A) :
    A.card+1 ≤ rothNumberNat (n+t) := by
  classical
  let C := (A.erase p).image (fun a => a+t)
  let B := insert p (insert (p+t-s) C)
  have old {v : ℕ} (hv : v ∈ C) : ∃ a ∈ A, p < a ∧ v=a+t := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨ne,aa⟩ := mem_erase.mp ha
    exact ⟨a,aa,lt_of_le_of_ne (lowest a aa) ne.symm,rfl⟩
  have tag {v : ℕ} (hv : v ∈ B) : v=p ∨ v=p+t-s ∨ ∃ a ∈ A, p < a ∧ v=a+t := by
    rcases mem_insert.mp hv with e|h
    · exact Or.inl e
    rcases mem_insert.mp h with e|h
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (old h))
  have one {d y z : ℕ} (nd : Missing d A) (hd : d ≤ t) (Y : y ∈ A) (Z : z ∈ A)
      (py : p < y) (yz : y < z) (eq : p+t-d+(z+t)=y+t+(y+t)) : False := by
    have bad := nd p hp y Y z Z (by omega) (by omega) (by omega)
    omega
  have two {z : ℕ} (Z : z ∈ A) (eq : p+(z+t)=p+t-s+(p+t-s)) : False := by
    have bad := ns z Z (p+t) top (p+s+t) corner (by omega) (by omega) (by omega)
    omega
  have ordered {X Y Z : ℕ} (hx : X ∈ B) (hy : Y ∈ B) (hz : Z ∈ B) (xy : X < Y)
      (yz : Y < Z) (eq : X+Z=Y+Y) : False := by
    rcases tag hx with rfl|rfl|⟨a,ha,pa,rfl⟩ <;>
      rcases tag hy with rfl|rfl|⟨b,hb,pb,rfl⟩ <;>
      rcases tag hz with rfl|rfl|⟨c,hc,pc,rfl⟩
    all_goals first | omega
                    | exact two hc eq
                    | exact one nt (le_refl t) hb hc pb (by omega) (by omega)
                    | exact one ns st.le hb hc pb (by omega) (by omega)
                    | have e := threeAPFree_iff_eq_right.mp free ha hb hc
                        (show a+c=b+b by omega); omega
  have out : ThreeAPFree (↑B : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro X hx Y hy Z hz eq
    rcases lt_trichotomy X Z with lt|same|gt
    · exact (ordered hx hy hz (by omega) (by omega) eq).elim
    · exact same
    · exact (ordered hz hy hx (by omega) (by omega) (by omega)).elim
  apply out.le_rothNumberNat
  · intro v hv
    have pp := mem_range.mp (fit hp)
    rcases tag hv with e|e|⟨a,ha,_,e⟩
    · omega
    · omega
    · have := mem_range.mp (fit ha); omega
  · have fresh₁ : p+t-s ∉ C := by intro h; obtain ⟨a,_,_,e⟩ := old h; omega
    have fresh₂ : p ∉ insert (p+t-s) C := by
      intro hy; rcases mem_insert.mp hy with e|h
      · omega
      · obtain ⟨a,_,_,e⟩ := old h; omega
    have cc : C.card = (A.erase p).card :=
      card_image_of_injective _ (by intro a b eq; change a+t=b+t at eq; omega)
    change (insert p (insert (p+t-s) C)).card=_
    rw [card_insert_of_notMem fresh₂,card_insert_of_notMem fresh₁,cc]
    have := card_erase_add_one hp
    omega

/-- Any two missing distinct positive defects force a rank increase by the larger
    displacement. This is unconditional for every nonempty progression-free set. -/
theorem two_missing_force_growth {n s t : ℕ} (sp : 0 < s) (st : s < t) (A : Finset ℕ)
    (nonempty : A.Nonempty) (fit : A ⊆ range n) (free : ThreeAPFree (↑A : Set ℕ))
    (ns : Missing s A) (nt : Missing t A) : A.card+1 ≤ rothNumberNat (n+t) := by
  by_contra! small
  have cap : rothNumberNat (n+t) ≤ A.card := by omega
  have ps := plateau_paired sp A fit free ns
    ((rothNumberNat.monotone (show n+s ≤ n+t by omega)).trans cap)
  have pt := plateau_paired (by omega : 0 < t) A fit free nt cap
  let p := A.min' nonempty
  have hp : p ∈ A := min'_mem A nonempty
  have lo (a : ℕ) (ha : a ∈ A) : p ≤ a := min'_le A a ha
  have above {a d : ℕ} (ha : a ∈ A) (pair : Paired d A) (low : a < p+d) : a+d ∈ A := by
    obtain ⟨y,hy,side⟩ := pair a ha
    rcases side with e|e
    · rwa [e]
    · have := lo y hy; omega
  have top := above hp pt (by omega)
  have side := above hp ps (by omega)
  have corner := above side pt (by omega)
  have gain := two_boundary_gain sp st A fit free ns nt hp lo top corner
  omega

/-- Replace the minimum by an entire free family of left translates. Only
    positively oriented defects with first point equal to the minimum matter. -/
theorem many_boundary_gain {n p H : ℕ} (A S : Finset ℕ) (hp : p ∈ A)
    (fit : A ⊆ range n) (lowest : ∀ a ∈ A, p ≤ a)
    (free : ThreeAPFree (↑A : Set ℕ)) (sf : ThreeAPFree (↑S : Set ℕ))
    (window : ∀ s ∈ S, H ≤ s ∧ s ≤ 2*H)
    (missing : ∀ s ∈ S, ∀ y ∈ A, ∀ z ∈ A, p < y → y < z → p+z ≠ 2*y+s) :
    (A.erase p).card + S.card ≤ rothNumberNat (n+2*H) := by
  classical
  let l := fun s : ℕ => p+2*H-s
  let r := fun a : ℕ => a+2*H
  let L := S.image l
  let C := (A.erase p).image r
  let B := L ∪ C
  have left {v : ℕ} (hv : v ∈ L) : ∃ s ∈ S, H ≤ s ∧ s ≤ 2*H ∧ v=p+2*H-s := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    exact ⟨s,hs,(window s hs).1,(window s hs).2,rfl⟩
  have right {v : ℕ} (hv : v ∈ C) : ∃ a ∈ A, p < a ∧ v=a+2*H := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨ne,aa⟩ := mem_erase.mp ha
    exact ⟨a,aa,lt_of_le_of_ne (lowest a aa) ne.symm,rfl⟩
  have dis : Disjoint L C := by
    rw [disjoint_left]; intro v hv hw
    obtain ⟨s,_,_,_,e⟩ := left hv; obtain ⟨a,_,_,e'⟩ := right hw; omega
  have out : ThreeAPFree (↑B : Set ℕ) := by
    have ordered {X Y Z : ℕ} (hx : X ∈ B) (hy : Y ∈ B) (hz : Z ∈ B)
        (xy : X < Y) (yz : Y < Z) (eq : X+Z=Y+Y) : False := by
      rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b <;>
        rcases mem_union.mp hz with c|c
      all_goals first | obtain ⟨x,hx',wx,wx',ex⟩ := left a | obtain ⟨x,hx',px,ex⟩ := right a
      all_goals first | obtain ⟨y,hy',wy,wy',ey⟩ := left b | obtain ⟨y,hy',py,ey⟩ := right b
      all_goals first | obtain ⟨z,hz',wz,wz',ez⟩ := left c | obtain ⟨z,hz',pz,ez⟩ := right c
      all_goals first | omega
                      | exact missing x hx' y hy' z hz' py (by omega) (by omega)
                      | have same := threeAPFree_iff_eq_right.mp sf hx' hy' hz'
                          (show x+z=y+y by omega); omega
                      | have same := threeAPFree_iff_eq_right.mp free hx' hy' hz'
                          (show x+z=y+y by omega); omega
    apply threeAPFree_iff_eq_right.mpr
    intro X hx Y hy Z hz eq
    rcases lt_trichotomy X Z with lt|same|gt
    · exact (ordered hx hy hz (by omega) (by omega) eq).elim
    · exact same
    · exact (ordered hz hy hx (by omega) (by omega) (by omega)).elim
  apply out.le_rothNumberNat
  · intro v hv
    rcases mem_union.mp hv with a|a
    · obtain ⟨s,_,_,_,e⟩ := left a; have := mem_range.mp (fit hp); omega
    · obtain ⟨x,hx,_,e⟩ := right a; have := mem_range.mp (fit hx); omega
  · have lc : L.card = S.card := by
      apply card_image_of_injOn
      intro a ha b hb e
      dsimp [l] at e; have := (window a ha).2; have := (window b hb).2; omega
    have rc : C.card = (A.erase p).card :=
      card_image_of_injective _ (by intro a b eq; change a+2*H=b+2*H at eq; omega)
    change (L ∪ C).card=_
    rw [card_union_of_disjoint dis,lc,rc,Nat.add_comm]

end Erdos142PlateauCubes

#print axioms Erdos142PlateauCubes.split_isolated
#print axioms Erdos142PlateauCubes.plateau_paired
#print axioms Erdos142PlateauCubes.simultaneous_divisibility
#print axioms Erdos142PlateauCubes.missing_steps_divide_rank
#print axioms Erdos142PlateauCubes.simultaneous_factors
#print axioms Erdos142PlateauCubes.exceptional_windows
#print axioms Erdos142PlateauCubes.two_boundary_gain
#print axioms Erdos142PlateauCubes.two_missing_force_growth
#print axioms Erdos142PlateauCubes.many_boundary_gain
