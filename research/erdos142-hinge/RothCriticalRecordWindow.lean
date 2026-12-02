import RothLastContactGain

open Finset Erdos142DyadicContactGaps

namespace Erdos142CriticalRecordWindow

private theorem rank_pos {n : ℕ} (hn : 0 < n) : 0 < rothNumberNat n := by
  have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  exact f.le_rothNumberNat {0} (by intro x h; simp at h; omega) (by simp)

theorem slope {s i : ℕ} (near : Near 0 s) (hi : 0 < i) (le : i ≤ s) :
    i*rothNumberNat s ≤ s*rothNumberNat i := by
  have h := near i hi le
  simp only [add_zero] at h
  have r : (0:ℝ) < rothNumberNat s := by exact_mod_cast rank_pos (hi.trans_le le)
  have cut : ((i:ℝ)*rothNumberNat s)*(rothNumberNat s:ℝ) ≤
      ((s:ℝ)*rothNumberNat i)*(rothNumberNat s:ℝ) := by linarith only [h]
  exact_mod_cast (le_of_mul_le_mul_right cut r)

/-- At a record of rank r, gluing two balanced integer ranks bounds the next
rank increase, with an extra half mean spacing at odd rank. -/
theorem rank_jump {s : ℕ} (hs : 0 < s) (near : Near 0 s) :
    ∃ t, s < t ∧ rothNumberNat (t-1)=rothNumberNat s ∧ rothNumberNat s < rothNumberNat t ∧
      2*t*rothNumberNat s + (2+rothNumberNat s%2)*s ≤ (3*s+4)*rothNumberNat s := by
  classical
  let r := rothNumberNat s
  have hr : 0 < r := rank_pos hs
  let cut (j : ℕ) := j*s/r+1
  have piece (j : ℕ) (jr : j < r) :
      j < rothNumberNat (cut j) ∧ r*cut j ≤ j*s+r := by
    have parts := Nat.mod_add_div (j*s) r
    have small := Nat.mod_lt (j*s) hr
    have low : j*s < r*cut j := by dsimp [cut]; rw [Nat.mul_add,Nat.mul_one]; omega
    have inside : cut j ≤ s := by
      have prod := Nat.mul_lt_mul_of_pos_right jr hs
      have : j*s/r < s := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [Nat.mul_comm] using prod)
      dsimp [cut]; omega
    have cmp := slope near (show 0 < cut j from Nat.zero_lt_succ _) inside
    change cut j*r ≤ s*rothNumberNat (cut j) at cmp
    rw [Nat.mul_comm (cut j) r] at cmp
    have strict := low.trans_le cmp
    rw [Nat.mul_comm j s] at strict
    exact ⟨Nat.lt_of_mul_lt_mul_left strict,by dsimp [cut]; rw [Nat.mul_add,Nat.mul_one]; omega⟩
  let u := r/2
  let v := r-1-u
  have uv : u+v+1=r := by dsimp [v,u]; omega
  have parity : 2*u+r%2=r := by dsimp [u]; omega
  have vu : v ≤ u := by dsimp [v,u]; omega
  have cu := piece u (by omega)
  have cv := piece v (by omega)
  have order : cut v ≤ cut u := Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ vu)) _
  let N := 2*cut u+cut v-1
  have len : N+1=2*cut u+cut v := by dsimp [N,cut]; omega
  have grow := Erdos142Growth.glue (cut u) (cut v) N
    (Nat.zero_lt_succ _) order len.ge
  have fresh : r < rothNumberNat N := by omega
  let ex : ∃ n, r < rothNumberNat n := ⟨N,fresh⟩
  let t := Nat.find ex
  have jump : r < rothNumberNat t := Nat.find_spec ex
  have st : s < t := by
    by_contra! h
    exact (not_lt_of_ge (rothNumberNat.mono h)) jump
  have tN : t ≤ N := Nat.find_min' ex fresh
  have prev : rothNumberNat (t-1)=r := le_antisymm
    (not_lt.mp (Nat.find_min ex (show t-1 < t by omega))) (rothNumberNat.mono (by omega))
  refine ⟨t,st,prev,jump,?_⟩
  change 2*t*r+(2+r%2)*s ≤ (3*s+4)*r
  have mul := Nat.mul_le_mul_right r tN
  have e := congrArg (fun z : ℕ => z*r) len
  have eq₁ := congrArg (fun z : ℕ => z*s) uv
  have eq₂ := congrArg (fun z : ℕ => z*s) parity
  nlinarith only [cu.2,cv.2,mul,e,eq₁,eq₂]

/-- A rank increase from r to at least r+1 gives a whole run of strict failures
of the record comparison, using the site immediately before the increase. -/
theorem jump_run {t j r : ℕ} (ht : 1 < t) (prev : rothNumberNat (t-1)=r)
    (jump : r < rothNumberNat t) (room : j*r < t-1) :
    ∀ n ∈ Ioc (t-1) (t-1+j), ¬Near 0 n := by
  intro n hn near
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
  have cmp := slope near (i:=t-1) (by omega) lo.le
  rw [prev] at cmp
  have rk : r+1 ≤ rothNumberNat n := jump.trans_le (rothNumberNat.mono (by omega))
  have a := Nat.mul_le_mul_left (t-1) rk
  have b := Nat.mul_le_mul_right r hi
  rw [Nat.add_mul] at b
  rw [Nat.mul_add,Nat.mul_one] at a
  omega

private theorem full {a b : ℕ} {z : ℝ} (excl : ∀ i ∈ Ioc a b, ¬Near z i) :
    certified z a b=b-a := by
  classical
  unfold certified
  rw [filter_eq_self.mpr excl, Nat.card_Ioc]

/-- Count the initial segment before the first near-site and a later
disjoint run certified by that site. -/
theorem first_then_run {a : ℝ} {M k B : ℕ} (short : M+k ≤ B)
    (witness : ∀ s, M < s → s ≤ M+k → Near a s → ∀ h j : ℕ, s=M+h+1 → j+h=k →
      ∃ t, s < t ∧ t-1+j ≤ B ∧ ∀ n ∈ Ioc (t-1) (t-1+j), ¬Near a n) :
    k ≤ certified a M B := by
  classical
  let S := (Ioc M (M+k)).filter (Near a)
  by_cases ne : S.Nonempty
  · let s := S.min' ne
    obtain ⟨win,near⟩ := mem_filter.mp (show s ∈ S from min'_mem S ne)
    obtain ⟨ms,sk⟩ := mem_Ioc.mp win
    let h := s-M-1
    let j := k-h
    have sh : s=M+h+1 := by dsimp [h]; omega
    have hk : h < k := by omega
    have jk : j+h=k := Nat.sub_add_cancel hk.le
    obtain ⟨t,st,end_le,run⟩ := witness s ms sk near h j sh jk
    have early : certified a M (s-1)=h := by
      apply (full ?_).trans (by dsimp [h]; omega)
      intro i hi test
      obtain ⟨left,right⟩ := mem_Ioc.mp hi
      have mem : i ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨left,by omega⟩,test⟩
      have := min'_le S i mem
      change s ≤ i at this
      omega
    have late : certified a (t-1) (t-1+j)=j := by
      rw [full run]; omega
    change k ≤ certified a M B
    rw [Erdos142ContactEndpoint.certified_split a (show M ≤ s-1 by omega) (by omega : s-1 ≤ B),
        Erdos142ContactEndpoint.certified_split a (show s-1 ≤ t-1 by omega) (by omega : t-1 ≤ B),
        Erdos142ContactEndpoint.certified_split a (show t-1 ≤ t-1+j by omega) end_le,
        early,late]
    omega
  · have all : certified a M (M+k)=k := by
      rw [full (fun i hi test => ne ⟨i,mem_filter.mpr ⟨hi,test⟩⟩)]
      omega
    change k ≤ certified a M B
    rw [Erdos142ContactEndpoint.certified_split a (by omega : M ≤ M+k) short,all]
    omega

/-- Count k nonrecords even after trimming d sites from the three-halves window. -/
theorem critical {M k d : ℕ} (hm : 3 ≤ M) (budget : (3*k+2*d+4)*rothNumberNat M ≤ 2*M) :
    k ≤ certified 0 M (3*M/2-d) := by
  classical
  let B := 3*M/2-d
  have rpos := rank_pos (show 0 < M by omega)
  have short : M+k ≤ B := by
    have two : 2 ≤ rothNumberNat M := by
      have fr : ThreeAPFree (↑({0,1} : Finset ℕ) : Set ℕ) :=
        threeAPFree_iff_eq_right.mpr (by decide)
      apply fr.le_rothNumberNat _ _ (by decide)
      intro x hx; simp at hx; omega
    have lower := Nat.mul_le_mul_left (3*k+2*d+4) two
    dsimp [B]; omega
  apply first_then_run short
  intro s ms sk near h j sh jk
  let r := rothNumberNat s
  have hr : 0 < r := rank_pos (by omega : 0 < s)
  have cmp := slope near (i:=M) (by omega) ms.le
  have sr : (3*k+2*d+4)*r ≤ 2*s := by
    apply Nat.le_of_mul_le_mul_right _ rpos
    calc
      (3*k+2*d+4)*r*rothNumberNat M = ((3*k+2*d+4)*rothNumberNat M)*r := by ring
      _ ≤ 2*M*r := Nat.mul_le_mul_right r budget
      _ = 2*(M*rothNumberNat s) := by dsimp [r]; ring
      _ ≤ 2*(s*rothNumberNat M) := Nat.mul_le_mul_left 2 cmp
      _ = 2*s*rothNumberNat M := by ring
  obtain ⟨t,st,prev,jump,bound⟩ := rank_jump (by omega : 0 < s) near
  change 2*t*r+(2+r%2)*s ≤ (3*s+4)*r at bound
  have deadline : 2*t+3*k+2*d+4 ≤ 3*s+4 := by
    apply Nat.le_of_mul_le_mul_right _ hr
    have extra : 2*s ≤ (2+r%2)*s := Nat.mul_le_mul_right s (by omega)
    nlinarith only [sr,bound,extra]
  have end_le : t-1+j ≤ B := by dsimp [B]; omega
  have jr : j*r < t-1 := by
    have low := Nat.mul_le_mul_right r (show j ≤ k by omega)
    have save : k*r < s := by nlinarith only [sr,hr,Nat.zero_le (k*r),Nat.zero_le (d*r)]
    omega
  exact ⟨t,st,end_le,jump_run (by omega) prev jump jr⟩

#print axioms slope
#print axioms rank_jump
#print axioms jump_run
#print axioms critical
end Erdos142CriticalRecordWindow
