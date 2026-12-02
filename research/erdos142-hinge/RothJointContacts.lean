import RothContactRemainders

namespace Erdos142JointContacts

structure Profile (P : ℕ → ℕ) : Prop where
  zero : P 0 = 0
  mono : Monotone P
  add : ∀ i j, P (i+j) ≤ P i + P j

def Record (P : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ t → i * P t ≤ t * P i

def cost (P : ℕ → ℕ) (t c n q : ℕ) := q*c + P (n-q*t)

private theorem realized (P : ℕ → ℕ) (t c n : ℕ) :
    ∃ k : ℕ, ∃ q, cost P t c n q = k :=
  ⟨_,0,rfl⟩

noncomputable def cut (P : ℕ → ℕ) (t c n : ℕ) : ℕ := by
  classical exact Nat.find (realized P t c n)

theorem cut_attained (P : ℕ → ℕ) (t c n : ℕ) :
    ∃ q, cost P t c n q = cut P t c n := by
  classical exact Nat.find_spec (realized P t c n)

theorem cut_le_cost (P : ℕ → ℕ) (t c n q : ℕ) :
    cut P t c n ≤ cost P t c n q := by
  classical exact Nat.find_min' (realized P t c n) ⟨q,rfl⟩

theorem cut_le_base (P : ℕ → ℕ) (t c n : ℕ) : cut P t c n ≤ P n := by
  simpa [cost] using cut_le_cost P t c n 0

theorem cut_profile {P : ℕ → ℕ} (p : Profile P) (t c : ℕ) :
    Profile (cut P t c) := by
  constructor
  · have := cut_le_base P t c 0
    rw [p.zero] at this; omega
  · intro a b ab
    obtain ⟨q,h⟩ := cut_attained P t c b
    rw [← h]
    apply (cut_le_cost P t c a q).trans
    exact Nat.add_le_add_left (p.mono (Nat.sub_le_sub_right ab _)) _
  · intro a b
    obtain ⟨q,qa⟩ := cut_attained P t c a
    obtain ⟨k,kb⟩ := cut_attained P t c b
    rw [← qa,← kb]
    apply (cut_le_cost P t c (a+b) (q+k)).trans
    have arg : a+b-(q+k)*t ≤ (a-q*t)+(b-k*t) := by rw [Nat.add_mul]; omega
    have h := (p.mono arg).trans (p.add _ _)
    simp only [cost,Nat.add_mul] at h ⊢
    omega

theorem cut_prefix {P : ℕ → ℕ} (p : Profile P) {t c i : ℕ} (it : i ≤ t) :
    cut P t c i = min (P i) c := by
  apply Nat.le_antisymm
  · apply le_min (cut_le_base _ _ _ _)
    simpa [cost,Nat.sub_eq_zero_of_le it,p.zero] using cut_le_cost P t c i 1
  · obtain ⟨q,h⟩ := cut_attained P t c i
    rw [← h]
    cases q with
    | zero => simp [cost]
    | succ q => simp only [cost,Nat.succ_mul]; omega

/-- Every monotone subadditive function below the old profile satisfying
the additional cap lies below the updated profile at every length. -/
theorem cut_greatest {P F : ℕ → ℕ} (f : Profile F) (le : ∀ n, F n ≤ P n)
    {t c : ℕ} (bound : F t ≤ c) (n : ℕ) : F n ≤ cut P t c n := by
  obtain ⟨q,h⟩ := cut_attained P t c n
  rw [← h]
  have mult (k : ℕ) : F (k*t) ≤ k*c := by
    induction k with
    | zero => simp [f.zero]
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul]
      exact (f.add _ _).trans (Nat.add_le_add ih bound)
  have lift := (f.mono (show n ≤ q*t+(n-q*t) by omega)).trans (f.add _ _)
  exact lift.trans (Nat.add_le_add (mult q) (le _))

/-- The accepted next cap is the largest integer satisfying the old
benchmark slopes at this length. It imposes a true record in the new profile. -/
theorem insert_record {P : ℕ → ℕ} (p : Profile P) {t c : ℕ}
    (ht : 0 < t) (slope : ∀ i, 0 < i → i ≤ t → i*c ≤ t*P i) :
    cut P t c t = c ∧ Record (cut P t c) t := by
  have top := Nat.le_of_mul_le_mul_left (slope t ht le_rfl) ht
  have value : cut P t c t = c := by rw [cut_prefix p le_rfl,min_eq_right top]
  refine ⟨value,?_⟩
  intro i hi it
  rw [value,cut_prefix p it]
  rcases le_total (P i) c with a|a
  · rw [min_eq_left a]; exact slope i hi it
  · rw [min_eq_right a]; exact Nat.mul_le_mul_right _ it

theorem preserves_prefix {P : ℕ → ℕ} (p : Profile P) {t c u : ℕ}
    (ut : u ≤ t) (uc : P u ≤ c) (i : ℕ) (iu : i ≤ u) : cut P t c i = P i := by
  rw [cut_prefix p (iu.trans ut),min_eq_left ((p.mono iu).trans uc)]

/-- An index attaining the minimum quotient certifies that no admissible
rank function with this record can exceed the new integer cap. -/
theorem cap_forced {P F : ℕ → ℕ} (le : ∀ n, F n ≤ P n) {i t c : ℕ}
    (hi : 0 < i) (it : i ≤ t) (w : t*P i < i*(c+1)) (rec : Record F t) :
    F t ≤ c := by
  have h := (rec i hi it).trans (Nat.mul_le_mul_left t (le i))
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (h.trans_lt w))

theorem cap_above_prior_record {P : ℕ → ℕ} (p : Profile P) {i t c u : ℕ}
    (hi : 0 < i) (it : i ≤ t) (ut : u ≤ t)
    (w : t*P i < i*(c+1)) (rec : Record P u) : P u ≤ c := by
  have h : i*P u ≤ t*P i := by
    rcases le_total i u with left|right
    · exact (rec i hi left).trans (Nat.mul_le_mul_right _ ut)
    · exact Nat.mul_le_mul it (p.mono right)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (h.trans_lt w))

/-- When evaluating a future slope, the entire new cover profile adds
exactly one slope constraint to the old ones. -/
theorem slope_update {P : ℕ → ℕ} (p : Profile P) {t c u k : ℕ}
    (ht : 0 < t) (tu : t ≤ u) :
    (∀ i, 0 < i → i ≤ u → i*k ≤ u*cut P t c i) ↔
      (∀ i, 0 < i → i ≤ u → i*k ≤ u*P i) ∧ t*k ≤ u*c := by
  constructor
  · intro h
    refine ⟨fun i hi iu => (h i hi iu).trans (Nat.mul_le_mul_left _ (cut_le_base _ _ _ _)),?_⟩
    have v := h t ht tu
    rw [cut_prefix p le_rfl] at v
    exact v.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  · rintro ⟨base,cap⟩ i _ iu
    obtain ⟨q,h⟩ := cut_attained P t c i
    rw [← h]
    let s := i-q*t
    have part : i ≤ q*t+s := by dsimp [s]; omega
    have small : s*k ≤ u*P s := by
      by_cases z : s = 0
      · simp [z]
      · exact base s (by omega) ((Nat.sub_le _ _).trans iu)
    calc
      i*k ≤ (q*t+s)*k := Nat.mul_le_mul_right _ part
      _ = q*(t*k)+s*k := by ring
      _ ≤ q*(u*c)+u*P s := Nat.add_le_add (Nat.mul_le_mul_left _ cap) small
      _ = u*cost P t c i q := by unfold cost; dsimp [s]; ring

/-- With a target above all other lower anchors, two new pieces cannot
invalidate any lower anchor if each has cost at least half the target. -/
theorem two_pieces_safe {B c d : ℕ} (hc : B ≤ 2*c) (hd : B ≤ 2*d) : B ≤ c+d := by omega

theorem late_cap {F : ℕ → ℕ} (f : Profile F) {t N B : ℕ} (late : N ≤ 2*t)
    (anchor : B ≤ F N) : B ≤ 2 * F t := by
  have h := (f.mono late).trans (show F (2*t) ≤ 2*F t by simpa [two_mul] using f.add t t)
  exact anchor.trans h

theorem mixed_cover {F P : ℕ → ℕ} (f : Profile F) (le : ∀ i, F i ≤ P i)
    (sites : List ℕ) {n : ℕ} :
    F n ≤ (sites.map F).sum + P (n-sites.sum) := by
  have summed : F sites.sum ≤ (sites.map F).sum := by
    induction sites with
    | nil => simp [f.zero]
    | cons t ts ih => simpa using (f.add t ts.sum).trans (Nat.add_le_add_left ih (F t))
  have h := (f.mono (show n ≤ sites.sum+(n-sites.sum) by omega)).trans (f.add _ _)
  exact h.trans (Nat.add_le_add summed (le _))

/-- Every feasible profile above the lower anchor must violate at least one
of these selected upper costs. Repeated pieces are allowed. -/
theorem mixed_conflict {P F cap : ℕ → ℕ} (f : Profile F) (le : ∀ i, F i ≤ P i)
    {n L : ℕ} (low : L ≤ F n) (sites : List ℕ)
    (conflict : (sites.map cap).sum + P (n-sites.sum) < L) :
    ∃ t ∈ sites, cap t < F t := by
  by_contra! h
  have cmp (xs : List ℕ) (inc : ∀ t ∈ xs, F t ≤ cap t) :
      (xs.map F).sum ≤ (xs.map cap).sum := by
    induction xs with
    | nil => simp
    | cons t ts ih =>
      simpa using Nat.add_le_add (inc t (by simp))
        (ih (fun u hu => inc u (List.mem_cons_of_mem _ hu)))
  exact (not_lt_of_ge (low.trans ((mixed_cover f le sites).trans
    (Nat.add_le_add_right (cmp sites h) _)))) conflict

theorem actual_record {t : ℕ} (h : Erdos142ContactCount.Contact t) :
    Record rothNumberNat t := by
  intro i hi it
  simpa using Erdos142ContactRemainders.residue_bound (N:=t) hi it le_rfl h

theorem joint_twenty_two (eight : rothNumberNat 8 ≤ 4) (three : rothNumberNat 3 ≤ 2)
    (first : Erdos142ContactCount.Contact 17) (second : Erdos142ContactCount.Contact 19) :
    rothNumberNat 22 ≤ 10 := by
  have s := actual_record first 8 (by decide) (by decide)
  have t := actual_record second 17 (by decide) (by decide)
  have tail := rothNumberNat_add_le 19 3
  change rothNumberNat 22 ≤ rothNumberNat 19+rothNumberNat 3 at tail
  omega

end Erdos142JointContacts

#print axioms Erdos142JointContacts.cut_profile
#print axioms Erdos142JointContacts.cut_prefix
#print axioms Erdos142JointContacts.cut_greatest
#print axioms Erdos142JointContacts.insert_record
#print axioms Erdos142JointContacts.preserves_prefix
#print axioms Erdos142JointContacts.cap_forced
#print axioms Erdos142JointContacts.cap_above_prior_record
#print axioms Erdos142JointContacts.slope_update
#print axioms Erdos142JointContacts.late_cap
#print axioms Erdos142JointContacts.mixed_conflict
#print axioms Erdos142JointContacts.joint_twenty_two
