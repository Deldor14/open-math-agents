import WindowTheory

namespace SafeTuple
open Finset SafeWindows UniformWindows OMA.S_oeis_a066868

/-- Dickson's conjecture for finite families of positive-slope integral
affine forms with nonnegative constant terms. -/
def Dickson : Prop := ∀ (ι : Type) [Fintype ι] (A B : ι → ℕ),
  (∀ i, 0 < A i) →
  (∀ p : ℕ, Nat.Prime p → ∃ t : ℕ, ∀ i, ¬p ∣ A i*t+B i) →
  ∀ T : ℕ, ∃ t > T, ∀ i, Nat.Prime (A i*t+B i)

private theorem few_roots {ι : Type} [Fintype ι] (A B : ι → ℕ) {p : ℕ}
    (hp : p.Prime) (large : Fintype.card ι < p) (cop : ∀ i, ¬ p ∣ A i) :
    ∃ t : ℕ, ∀ i, ¬p ∣ A i*t+B i := by
  by_contra! h
  have bad (t : Fin p) : ∃ i, p ∣ A i*t.val+B i := h t
  choose f hits using bad
  have inj : Function.Injective f := by
    intro x y e
    have d : p ∣ A (f x)*y.val+B (f x) := by rw [e]; exact hits y
    have he := ((Nat.modEq_zero_iff_dvd.mpr (hits x)).trans
      (Nat.modEq_zero_iff_dvd.mpr d).symm).add_right_cancel' _
    have eq := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr (cop (f x))) he
    exact Fin.ext (eq.eq_of_lt_of_lt x.isLt y.isLt)
  have size := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at size
  exact large.not_ge size

private theorem congruent {a b m : ℕ} (h : a ≡ b [MOD m]) (c : b.Coprime m) :
    a.Coprime m := h.gcd_eq.trans c

private theorem cop_neg_one {n D : ℕ} (d : D ∣ n+1) : n.Coprime D := by
  by_contra bad
  obtain ⟨p,hp,pn,pd⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right pn).mp (pd.trans d)))

private def Layout (m D A B : ℕ) : Prop :=
  0 < A ∧ D ∣ A ∧ D ∣ B+1 ∧ ∀ i < m,
    (B+i*D).Coprime A ∧ (2*(B+i*D)+1).Coprime A

/-- Force every non-designated potential Sophie Germain prime to have
a small divisor, without introducing a local obstruction to any target. -/
private theorem install (m D : ℕ) (hD : 0 < D) (J : Finset ℕ)
    (holes : ∀ j ∈ J, j < m*D ∧ ¬ D ∣ j) :
    ∃ A B, Layout m D A B ∧ ∀ j ∈ J, ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B+j := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨D,D-1,⟨hD,dvd_refl _,by rw [Nat.sub_add_cancel hD],?_⟩,by simp⟩
    intro i hi
    have d : D ∣ D-1+i*D+1 := by
      rw [show D-1+i*D+1=D+i*D by omega]
      exact dvd_add (dvd_refl _) (dvd_mul_left D i)
    refine ⟨cop_neg_one d,cop_neg_one ?_⟩
    rw [show 2*(D-1+i*D)+1+1=2*(D-1+i*D+1) by omega]
    exact dvd_mul_of_dvd_right d _
  | @insert j J _ ih =>
    obtain ⟨A,B,⟨hA,dA,dB,reduced⟩,prior⟩ := ih (fun i h => holes i (mem_insert_of_mem h))
    obtain ⟨lt,miss⟩ := holes j (mem_insert_self _ _)
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (A+2*(m*D)+2)
    have cop : A.Coprime p :=
      (prime.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd hA f).not_gt (by omega))).symm
    obtain ⟨C,cb,cj⟩ := Nat.chineseRemainder cop B (p-j)
    have z : C+j ≡ 0 [MOD p] := by
      have e := cj.add_right j
      rw [Nat.sub_add_cancel (by omega : j ≤ p)] at e
      exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    have step : D ∣ C+1 := ((cb.add_right 1).dvd_iff dA).mpr dB
    refine ⟨A*p,C,⟨Nat.mul_pos hA prime.pos,dvd_mul_of_dvd_left dA p,step,?_⟩,?_⟩
    · intro i hi
      have idlt : i*D < m*D := Nat.mul_lt_mul_of_pos_right hi hD
      have e := cb.add_right (i*D)
      have old := reduced i hi
      refine ⟨Nat.coprime_mul_iff_right.mpr ⟨congruent e old.1,?_⟩,
        Nat.coprime_mul_iff_right.mpr ⟨congruent ((e.mul_left 2).add_right 1) old.2,?_⟩⟩
      · apply Nat.coprime_comm.mpr
        apply prime.coprime_iff_not_dvd.mpr
        intro div
        have h := (z.trans (Nat.modEq_zero_iff_dvd.mpr div).symm).add_left_cancel' C
        have eq := h.eq_of_lt_of_lt (by omega) (by omega)
        exact miss (eq.symm ▸ dvd_mul_left D i)
      · apply Nat.coprime_comm.mpr
        apply prime.coprime_iff_not_dvd.mpr
        intro div
        have e1 : 2*C+2*j ≡ 0 [MOD p] := by simpa only [mul_add,mul_zero] using z.mul_left 2
        have e2 : 2*C+(2*(i*D)+1) ≡ 0 [MOD p] := by
          rw [← add_assoc,← mul_add]
          exact Nat.modEq_zero_iff_dvd.mpr div
        have eq := ((e1.trans e2.symm).add_left_cancel' (2*C)).eq_of_lt_of_lt (by omega) (by omega)
        omega
    · intro x hx
      rcases mem_insert.mp hx with ex|mem
      · subst x
        exact ⟨p,prime,dvd_mul_left p A,Nat.modEq_zero_iff_dvd.mp z⟩
      obtain ⟨q,hq,qa,div⟩ := prior x mem
      exact ⟨q,hq,dvd_mul_of_dvd_left qa p,((cb.add_right x).dvd_iff qa).mpr div⟩

private theorem produce (hd : Dickson) (m D A B T : ℕ) (pos : 0 < m)
    (small : (2*m).factorial ∣ D) (shape : Layout m D A B) :
    ∃ x > T, x ≡ B [MOD A] ∧ ∀ i < m, (x+i*D).Prime ∧ (2*(x+i*D)+1).Prime := by
  obtain ⟨hA,dA,_,ok⟩ := shape
  let L : Fin m × Bool → ℕ := fun ij => if ij.2 then 2*A else A
  let R : Fin m × Bool → ℕ := fun ij => if ij.2 then 2*(B+ij.1.val*D)+1 else B+ij.1.val*D
  have slopes (ij) : 0 < L ij := by dsimp [L]; split <;> omega
  have admissible (p : ℕ) (prime : Nat.Prime p) : ∃ t, ∀ i, ¬p ∣ L i*t+R i := by
    by_cases pa : p ∣ A
    · refine ⟨0,?_⟩
      rintro ⟨i,b⟩
      simp only [mul_zero,zero_add]
      have c : (R (i,b)).Coprime A := by
        cases b
        · exact (ok i i.isLt).1
        · exact (ok i i.isLt).2
      exact fun f => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,f,pa⟩) c
    have big : 2*m < p := by
      by_contra! h
      exact pa (((Nat.dvd_factorial prime.pos h).trans small).trans dA)
    apply few_roots L R prime
    · simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      omega
    intro ij
    dsimp only [L]
    split
    · intro div
      rcases prime.dvd_mul.mp div with d|d
      · have := Nat.le_of_dvd (by decide : 0 < 2) d
        omega
      exact pa d
    exact pa
  obtain ⟨t,ht,all⟩ := hd _ L R slopes admissible T
  have le : t ≤ A*t := Nat.le_mul_of_pos_left _ hA
  refine ⟨A*t+B,by omega,by simp [Nat.ModEq],?_⟩
  intro i hi
  have g := all (⟨i,hi⟩,false)
  have q := all (⟨i,hi⟩,true)
  simp only [L,R,Bool.false_eq_true,if_false,if_true] at g q
  exact ⟨by rwa [add_assoc],by rw [show 2*(A*t+B+i*D)+1=2*A*t+(2*(B+i*D)+1) by ring]; exact q⟩


private theorem consecutive (x m D : ℕ) (hD : 0 < D)
    (targets : ∀ i < m, (x+i*D).Prime ∧ (2*(x+i*D)+1).Prime)
    (holes : ∀ j < m*D, ¬ D ∣ j → ¬ (x+j).Prime) :
    ∃ c : ℕ, ∀ i < m, Nat.nth IsSafePrime (c+i) = 2*(x+i*D)+1 := by
  classical
  let q := fun i : ℕ => 2*(x+i*D)+1
  have safe (i : ℕ) (hi : i < m) : IsSafePrime (q i) :=
    ⟨(targets i hi).2,x+i*D,(targets i hi).1,rfl⟩
  have gap (i : ℕ) (hi : i+1 < m) (y : ℕ) (low : q i < y) (high : y < q (i+1)) :
      ¬ IsSafePrime y := by
    rintro ⟨_,r,prime,rfl⟩
    dsimp only [q] at low high
    have ub := Nat.mul_le_mul_right D hi.le
    have miss : ¬ D ∣ r-x := by
      rintro ⟨w,hw⟩
      rcases le_or_gt w i with h|h
      · have := Nat.mul_le_mul_right D h
        rw [mul_comm D w] at hw
        omega
      · have := Nat.mul_le_mul_right D (show i+1 ≤ w by omega)
        rw [mul_comm D w] at hw
        omega
    exact holes (r-x) (by omega) miss (by rwa [Nat.add_sub_of_le (by omega : x ≤ r)])
  let c := Nat.count IsSafePrime (q 0)
  have counts (i : ℕ) (hi : i < m) : Nat.count IsSafePrime (q i) = c+i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have next : q i + 1 ≤ q (i+1) := by
        dsimp only [q]
        rw [Nat.add_mul,one_mul]
        omega
      have count := Nat.count_add IsSafePrime (q i+1) (q (i+1)-(q i+1))
      have empty : Nat.count (fun t => IsSafePrime (q i+1+t)) (q (i+1)-(q i+1)) = 0 := by
        rw [Nat.count_eq_card_filter_range,card_eq_zero,filter_eq_empty_iff]
        intro t ht
        have := mem_range.mp ht
        exact gap i hi _ (by omega) (by omega)
      rw [Nat.add_sub_of_le next,empty,add_zero,Nat.count_succ (n:=q i),if_pos (safe i (by omega)),
        ih (by omega)] at count
      exact count
  refine ⟨c,?_⟩
  intro i hi
  rw [← counts i hi]
  exact Nat.nth_count (safe i hi)

/-- Arbitrarily late blocks of m consecutive safe primes in arithmetic progression.
Their difference is 2D and every term is congruent to -1 modulo D. -/
theorem blocks (hd : Dickson) (m D T : ℕ) (pos : 0 < m) (hD : 0 < D)
    (small : (2*m).factorial ∣ D) :
    ∃ x > T, D ∣ x+1 ∧ ∃ c : ℕ, ∀ i < m,
        Nat.nth IsSafePrime (c+i) = 2*(x+i*D)+1 := by
  let J := (range (m*D)).filter fun j => ¬D ∣ j
  have holes : ∀ j ∈ J, j < m*D ∧ ¬D ∣ j := by simp [J]
  obtain ⟨A,B,shape,barriers⟩ := install m D hD J holes
  obtain ⟨x,hx,e,targets⟩ := produce hd m D A B (T+A) pos small shape
  obtain ⟨hA,dA,dB,_⟩ := shape
  refine ⟨x,by omega,((e.add_right 1).dvd_iff dA).mpr dB,consecutive x m D hD targets ?_⟩
  intro j hj ne pr
  obtain ⟨p,hp,pA,pb⟩ := barriers j (mem_filter.mpr ⟨mem_range.mpr hj,ne⟩)
  have div := ((e.add_right j).dvd_iff pA).mpr pb
  have le := Nat.le_of_dvd hA pA
  rcases (Nat.dvd_prime pr).mp div with h|h
  · exact hp.ne_one h
  omega


private theorem strand (hd : Dickson) (r b L H : ℕ) (hb : 0 < b) :
    ∃ k > L, S k ≡ r [MOD b] ∧ ∀ h ≤ H, S (k+h)+h ≡ S k [MOD b] ∧
        S (k+h-1)+H < S (k+h) ∧ S (k+h)+H < S (k+h+1) := by
  let m := L+b+H+3
  let D := (2*m).factorial*b
  obtain ⟨x,hx,dx,c,block⟩ := blocks hd m D H (by unfold m; omega)
    (by unfold D; positivity) (dvd_mul_right _ _)
  have db : b ∣ D := dvd_mul_left _ _
  let f := Nat.nth IsSafePrime
  have neg (i : ℕ) (hi : i < m) : f (c+i)+1 ≡ 0 [MOD b] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    dsimp only [f]
    rw [block i hi,show 2*(x+i*D)+1+1=2*((x+1)+i*D) by omega]
    exact dvd_mul_of_dvd_right (dvd_add (db.trans dx) (dvd_mul_of_dvd_right db i)) _
  let base := c+L+1
  have cycle (j : ℕ) (hj : j < b+H) : S (base+j)+j ≡ S base [MOD b] := by
    induction j with
    | zero => exact Nat.ModEq.refl _
    | succ j ih =>
      have e := neg (L+1+j) (by unfold m; omega)
      rw [show c+(L+1+j)=base+j by unfold base; omega] at e
      rw [show base+j.succ=base+j+1 by omega,succS]
      have h := (ih (by omega)).add e
      dsimp only [f] at h
      rw [add_zero] at h
      rw [show S (base+j)+Nat.nth IsSafePrime (base+j)+j.succ =
        S (base+j)+j+(Nat.nth IsSafePrime (base+j)+1) by omega]
      exact h
  let u := S base + b - r%b
  let j := u%b
  have rlt := Nat.mod_lt r hb
  have eq : r+j ≡ S base [MOD b] := by
    have hr : r ≡ r%b [MOD b] := by simp [Nat.ModEq]
    have hj : j ≡ u [MOD b] := by simp [j,Nat.ModEq]
    have e := hr.add hj
    rw [show r%b+u=S base+b by unfold u; omega] at e
    exact e.trans (by simp [Nat.ModEq])

  have jb : j < b := Nat.mod_lt _ hb
  have huge (i : ℕ) (lo : c ≤ i) (hi : i < c+m) : S i+H < S (i+1) := by
    have e := block (i-c) (by omega)
    rw [Nat.add_sub_of_le lo] at e
    rw [succS,e]
    omega
  refine ⟨base+j,by unfold base; omega,((cycle j (by omega)).trans eq.symm).add_right_cancel' j,?_⟩
  intro h hh
  have hj : S (base+j+h)+h ≡ S (base+j) [MOD b] := by
    have e := (cycle (j+h) (by omega)).trans (cycle j (by omega)).symm
    rw [show base+(j+h)=base+j+h by omega,show j+h=h+j by omega,← add_assoc] at e
    exact e.add_right_cancel' j
  have left := huge (base+j+h-1) (by unfold base; omega) (by unfold m base; omega)
  rw [Nat.sub_add_cancel (by unfold base; omega : 1 ≤ base+j+h)] at left
  exact ⟨hj,left,huge (base+j+h) (by unfold base; omega) (by unfold m base; omega)⟩

/-- Under Dickson the partial sums visit every residue class modulo every
positive integer at arbitrarily late indices. -/
theorem all_residues (hd : Dickson) (r b L : ℕ) (hb : 0 < b) :
    ∃ k > L, S k ≡ r [MOD b] := by
  obtain ⟨k,hk,hit,_⟩ := strand hd r b L 0 hb
  exact ⟨k,hk,hit⟩

theorem rough (hd : Dickson) : Rough S := by
  intro n b L
  let M := b.factorial
  have pos : 0 < M := Nat.factorial_pos _
  obtain ⟨k,late,hit⟩ := all_residues hd (M-n%M+1) M L pos
  have hn : n ≡ n%M [MOD M] := by simp [Nat.ModEq]
  have e := hn.add hit
  rw [show n%M+(M-n%M+1)=1+M by have := Nat.mod_lt n pos; omega] at e
  have c : (1+M).Coprime M := by simp
  exact ⟨k,late,congruent e c⟩

theorem prime_windows (hd : Dickson) : ∀ t : ℕ, ∃ K : ℕ, HitWindow t K :=
  local_iff_prime_progressions.mp (rough hd)

/-- Force every unselected shift to be composite and keep each selected shift
in a reduced residue class. -/
private theorem arrange (a M : ℕ) (P J : Finset ℕ)
    (hM : 0 < M) (reduced : ∀ u ∈ P, (a+u).Coprime M) (disj : ∀ j ∈ J, j ∉ P) :
    ∃ A B, 0 < A ∧ M ∣ A ∧ B ≡ a [MOD M] ∧ (∀ u ∈ P, (B+u).Coprime A) ∧
      ∀ j ∈ J, ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B+j := by
  induction J using Finset.induction_on with
  | empty => exact ⟨M,a,hM,dvd_refl _,Nat.ModEq.refl _,reduced,by simp⟩
  | @insert j J _ ih =>
    obtain ⟨A,B,hA,ma,ba,prior,killed⟩ := ih (fun i h => disj i (mem_insert_of_mem h))
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (A+P.sup id+j+1)
    have cop : A.Coprime p :=
      (prime.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd hA f).not_gt (by omega))).symm
    obtain ⟨C,cb,cj⟩ := Nat.chineseRemainder cop B (p-j)
    have z : C+j ≡ 0 [MOD p] := by
      have e := cj.add_right j
      rw [Nat.sub_add_cancel (by omega : j ≤ p)] at e
      exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    refine ⟨A*p,C,Nat.mul_pos hA prime.pos,dvd_mul_of_dvd_left ma p,(cb.of_dvd ma).trans ba,?_,?_⟩
    · intro u hu
      refine Nat.coprime_mul_iff_right.mpr ⟨congruent (cb.add_right u) (prior u hu),?_⟩
      apply Nat.coprime_comm.mpr
      apply prime.coprime_iff_not_dvd.mpr
      intro div
      have maxu : u ≤ P.sup id := Finset.le_sup (f:=id) hu
      have h := (z.trans (Nat.modEq_zero_iff_dvd.mpr div).symm).add_left_cancel' C
      have eq := h.eq_of_lt_of_lt (by omega) (by omega)
      exact disj j (mem_insert_self _ _) (eq.symm ▸ hu)
    · intro x hx
      rcases mem_insert.mp hx with ex|mem
      · subst x
        exact ⟨p,prime,dvd_mul_left p A,Nat.modEq_zero_iff_dvd.mp z⟩
      obtain ⟨q,hq,qa,div⟩ := killed x mem
      exact ⟨q,hq,dvd_mul_of_dvd_left qa p,((cb.add_right x).dvd_iff qa).mpr div⟩

/-- Under Dickson a finite pattern can be imposed exactly, provided that
all its positive positions are units in a modulus absorbing small primes. -/
theorem finite_pattern (hd : Dickson) (a M U T : ℕ) (P : Finset ℕ)
    (hM : 0 < M) (reduced : ∀ u ∈ P, (a+u).Coprime M) (small : P.card.factorial ∣ M) :
    ∃ n > T, n ≡ a [MOD M] ∧ ∀ u ≤ U, (n+u).Prime ↔ u ∈ P := by
  let J := (range (U+1)) \ P
  obtain ⟨A,B,hA,ma,ba,cop,kill⟩ := arrange a M P J hM reduced
    (fun _ h => (mem_sdiff.mp h).2)
  have valid (p : ℕ) (hp : p.Prime) : ∃ t : ℕ, ∀ i : P, ¬p ∣ A*t+(B+i.val) := by
    by_cases pa : p ∣ A
    · refine ⟨0,?_⟩
      intro i
      rw [mul_zero,zero_add]
      exact fun d => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,d,pa⟩) (cop i i.property)
    have many : P.card < p := by
      by_contra! h
      exact pa (((Nat.dvd_factorial hp.pos h).trans small).trans ma)
    exact few_roots (fun _ : P => A) (fun i : P => B+i.val) hp (by simpa using many) (fun _ => pa)
  obtain ⟨t,ht,all⟩ := hd P (fun _ => A) (fun i => B+i.val) (fun _ => hA) valid (T+A)
  let n := A*t+B
  have large : T+A < n := by
    have := Nat.le_mul_of_pos_left t hA
    unfold n
    omega
  have nb : n ≡ B [MOD A] := by simp [n,Nat.ModEq]
  refine ⟨n,by omega,(nb.of_dvd ma).trans ba,?_⟩
  intro u hu
  constructor
  · intro pr
    by_contra miss
    obtain ⟨p,hp,pA,pb⟩ := kill u (mem_sdiff.mpr ⟨mem_range.mpr (by omega),miss⟩)
    have div := ((nb.add_right u).dvd_iff pA).mpr pb
    have le := Nat.le_of_dvd hA pA
    rcases (Nat.dvd_prime pr).mp div with h|h
    · exact hp.ne_one h
    omega
  · intro mem
    unfold n
    rw [add_assoc]
    exact all ⟨u,mem⟩

/-- Under Dickson one common k works for every mask. Exactly the selected
diagonal entries are prime anywhere in the entire finite rectangle. -/
theorem mask (hd : Dickson) (a m H L : ℕ) (hm : 0 < m) :
    ∃ k > L, ∀ I : Finset ℕ, ∀ T : ℕ, ∃ n > T, n ≡ a [MOD m] ∧
      ∀ h ≤ H, ∀ i ≤ k+H, (n+h+S i).Prime ↔ h ∈ I ∧ i=k+h := by
  let M := (H+1).factorial*m
  have pos : 0 < M := Nat.mul_pos (Nat.factorial_pos _) hm
  obtain ⟨k,late,hit,run⟩ := strand hd (M-a%M+1) M L H pos
  have first : a+S k ≡ 1 [MOD M] := by
    have e := (show a ≡ a%M [MOD M] by simp [Nat.ModEq]).add hit
    rw [show a%M+(M-a%M+1)=1+M by have := Nat.mod_lt a pos; omega] at e
    exact e.trans (by simp [Nat.ModEq])
  let target := fun h => h+S (k+h)
  have reduced (h : ℕ) (hh : h ≤ H) : (a+target h).Coprime M := by
    have eq := (run h hh).1
    rw [add_comm] at eq
    exact congruent ((eq.add_left a).trans first) (by simp)
  have unique (h y i : ℕ) (hh : h ≤ H) (hy : y ≤ H) (eq : y+S i=target h) :
      y=h ∧ i=k+h := by
    obtain ⟨_,lo,hi⟩ := run h hh
    dsimp only [target] at eq
    rcases lt_trichotomy i (k+h) with il|ie|ig
    · have b : S i ≤ S (k+h-1) := monoS (by omega)
      omega
    · rw [ie] at eq
      exact ⟨by omega,ie⟩
    · have b : S (k+h+1) ≤ S i := monoS (by omega)
      omega
  refine ⟨k,late,?_⟩
  intro I T
  let P := ((range (H+1)) ∩ I).image target
  have sz : P.card ≤ H+1 := by
    exact card_image_le.trans ((card_le_card inter_subset_left).trans (card_range _).le)
  have all (u : ℕ) (hu : u ∈ P) : (a+u).Coprime M := by
    obtain ⟨h,hmem,rfl⟩ := mem_image.mp hu
    exact reduced h (Nat.le_of_lt_succ (mem_range.mp (mem_inter.mp hmem).1))
  have small : P.card.factorial ∣ M := dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial sz) _
  obtain ⟨n,hn,na,pattern⟩ := finite_pattern hd a M (H+S (k+H)) T P pos all small
  refine ⟨n,hn,na.of_dvd (dvd_mul_left _ _),?_⟩
  intro h hh i hi
  rw [add_assoc,pattern _ (Nat.add_le_add hh (monoS hi))]
  constructor
  · intro mem
    obtain ⟨y,hy,e⟩ := mem_image.mp mem
    obtain ⟨low,yes⟩ := mem_inter.mp hy
    obtain ⟨ey,ei⟩ := unique y h i (Nat.le_of_lt_succ (mem_range.mp low)) hh e.symm
    rw [ey]
    exact ⟨yes,ei⟩
  · rintro ⟨yes,rfl⟩
    exact mem_image.mpr ⟨h,mem_inter.mpr ⟨mem_range.mpr (by omega),yes⟩,rfl⟩

theorem consecutive_first_hits (hd : Dickson) (a m H L : ℕ) (hm : 0 < m) :
    ∃ k > L, ∀ T : ℕ, ∃ n > T, n ≡ a [MOD m] ∧ ∀ h ≤ H, First (n+h) (k+h) := by
  obtain ⟨k,late,all⟩ := mask hd a m H L hm
  refine ⟨k,late,?_⟩
  intro T
  obtain ⟨n,hn,e,ok⟩ := all (range (H+1)) T
  refine ⟨n,hn,e,?_⟩
  intro h hh
  exact ⟨by omega,(ok h hh (k+h) (by omega)).mpr ⟨mem_range.mpr (by omega),rfl⟩,
    fun i _ hi pr => hi.ne ((ok h hh i (by omega)).mp pr).2⟩

theorem remaining_condition (hd : Dickson) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ (n+S k).Prime) ↔
      (∀ a, SafeDichotomy.Bad a → SafeDichotomy.Covered a) := by
  rw [SafeDichotomy.equivalent,SafeDichotomy.finite_cover_iff_open]
  exact ⟨And.right,fun h => ⟨prime_windows hd,h⟩⟩

end SafeTuple
#print axioms SafeTuple.blocks
#print axioms SafeTuple.all_residues
#print axioms SafeTuple.rough
#print axioms SafeTuple.prime_windows
#print axioms SafeTuple.finite_pattern
#print axioms SafeTuple.mask
#print axioms SafeTuple.consecutive_first_hits
#print axioms SafeTuple.remaining_condition
