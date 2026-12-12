import Prefix718
import ScanSound718
import Nodes718

namespace Mixed718
open A332786Lift Harmonic718 Tower718 OMA.S_oeis_a330718

/-- Absence of occupied base-p prefixes in [t, pt) propagates to all larger indices. -/
theorem classify {p k t : ℕ} [pr : Fact p.Prime] (hp2 : p≠2) (ht : 0<t)
    {nodes : List ℕ} (bound : ∀ j ∈ nodes, j<t)
    (v : good p (p^k) (p*t-1) nodes) {n : ℕ} (hn : 0<n) :
    (p:ℤ) ∣ a n ↔ n ∈ nodes := by
  have cap : ∀ i : ℕ, Deep p 1 (total i) → i<t := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro d
      by_cases iz : i=0
      · simpa [iz] using ht
      have par := parent hp2 (d.weaken (by decide : (0:ℤ)≤1))
      have small := ih (i/p) (Nat.div_lt_self (by omega) pr.out.one_lt) par
      have lt := (Nat.div_lt_iff_lt_mul pr.out.pos).mp small
      rw [mul_comm t p] at lt
      exact bound i ((scan_iff v (by omega) (by omega)).mp d)
  have link : (p:ℤ) ∣ a n ↔ Deep p 1 (total n) := by
    change (p:ℤ) ∣ (total n).num ↔ Deep p 1 (total n)
    simpa [Deep] using (scale_test (e:=0) pr.out (by decide : 0<1) (total n))
  rw [link]
  have pt : t≤p*t := by simpa using Nat.mul_le_mul_right t pr.out.one_le
  constructor
  · intro h
    have := cap n h
    exact (scan_iff v hn (by omega)).mp h
  · intro h
    have := bound n h
    exact (scan_iff v hn (by omega)).mpr h

theorem three {n : ℕ} (hn : 0<n) : (3:ℤ)∣a n ↔ n∈nodes3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact classify (p:=3) (t:=8505) (k:=9) (by decide) (by decide)
    (by intro j hj; simp only [nodes3,List.mem_cons,List.not_mem_nil,or_false] at hj;omega) good3 hn

theorem nineteen {n : ℕ} (hn : 0<n) : (19:ℤ)∣a n ↔ n∈nodes19 := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact classify (p:=19) (t:=362) (k:=3) (by decide) (by decide)
    (by intro j hj; simp only [nodes19,List.mem_cons,List.not_mem_nil,or_false] at hj;omega) good19 hn

theorem fiftythree {n : ℕ} (hn : 0<n) : (53:ℤ)∣a n ↔ n∈nodes53 := by
  letI : Fact (Nat.Prime 53) := ⟨by decide⟩
  exact classify (p:=53) (t:=2810) (k:=3) (by decide) (by decide)
    (by intro j hj; simp only [nodes53,List.mem_cons,List.not_mem_nil,or_false] at hj;omega) good53 hn

end Mixed718
