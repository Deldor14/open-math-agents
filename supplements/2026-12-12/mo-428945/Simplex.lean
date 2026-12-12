import Hexagon
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}


lemma simplex (h : Cluster S D) : Simplex D := by
  by_contra deny
  obtain ⟨a,ha,b,hb,t⟩ := triangle h
  have f := pick h (vol a b) (vol_neg a b)
  have s : ({a} : Finset Space).card ≤ 1 := by simp
  have sm := plusBound (a-b) (plusBound b s)
  obtain ⟨c,hc,pc,C⟩ := f {a-b,b,a} (sm.trans (by decide))
  obtain ⟨d,hd,pd,G⟩ := f {c,a-b,b,a} ((plusBound c sm).trans (by decide))
  obtain ⟨e,he,pe,E⟩ := f {d,c,a-b,b,a} (plusBound d (plusBound c sm))
  simp at C G E
  have u := altitude h ha hb hc t C.2.2 C.2.1 C.1 deny
  have v := altitude h ha hb hd t G.2.2.2 G.2.2.1 G.2.1 deny
  have w := altitude h ha hb he t E.2.2.2.2 E.2.2.2.1 E.2.2.1 deny
  have i := (pair h hc hd G.1.1).1
  have j := (pair h hc he E.2.1.1).1
  have k := (pair h hd he E.1.1).1
  have l := hadamard a b (c+d+e) (dot_one h ha) (dot_one h hb)
  rw [vol_add,vol_add,t,real_inner_self_eq_norm_sq,norm_add_sq_real,
    norm_add_sq_real,inner_add_left,h.unit _ hc,h.unit _ hd,h.unit _ he] at l
  have m : (vol a b c + vol a b d + vol a b e)^2 ≤ 9/2 := by linarith
  have R : 0 ≤ Real.sqrt (1/2) := Real.sqrt_nonneg _
  have g : Real.sqrt (1/2)^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have uc : Real.sqrt (1/2) < vol a b c := by nlinarith
  have ud : Real.sqrt (1/2) < vol a b d := by nlinarith
  have ue : Real.sqrt (1/2) < vol a b e := by nlinarith
  have big : 3 * Real.sqrt (1/2) < vol a b c + vol a b d + vol a b e := by linarith
  nlinarith only [m,g,pow_lt_pow_left₀ big (by positivity) (show (2:ℕ) ≠ 0 by decide)]
end Six
