import QuarticObstruction
namespace QuarticWheel
open Nat Finset
open scoped Classical

private theorem signs {p : ℕ} [Fact p.Prime] (p4 : p%4=3) {a b : ZMod p}
    (h : a^4=b^4) : a=b ∨ a= -b := by
  have sq : (a^2)^2=(b^2)^2 := by simpa [←pow_mul] using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|neg
  · exact sq_eq_sq_iff_eq_or_eq_neg.mp eq
  by_cases bz : b=0
  · simp [bz] at neg ⊢
    exact neg
  exfalso
  apply (ZMod.exists_sq_eq_neg_one_iff.mp ?_) p4
  refine ⟨a/b,?_⟩
  rw [←pow_two,div_pow];field_simp;linear_combination -neg

private theorem fiber_bound {b x₀ n p : ℕ} {x r : Fin (b+1) → ℕ} {P : Fin (b+1) → ℕ}
    (pr : p.Prime) (p4 : p%4=3) (bp : b<p) (j : Fin (b+1)) (pj : P j=p)
    (step : ∀ i, x i + i.val*primorial b=x₀) (dec : ∀ i, n=offset n+(x i)^4+r i)
    (dv : ∀ i, P i ∣ 4*r i+1) : (univ.filter fun i => P i=p).card≤2 := by
  have : Fact p.Prime := ⟨pr⟩
  let f := fun i : Fin (b+1) => (x i : ZMod p)
  have fstep (i : Fin (b+1)) : f i + (i.val:ZMod p)*(primorial b:ℕ) = x₀ := by
    simpa [f,Nat.cast_add,Nat.cast_mul] using congrArg (fun t : ℕ => (t : ZMod p)) (step i)
  have pu : (primorial b : ZMod p)≠0 := by
    intro z
    exact (Nat.not_le_of_lt bp) (pr.dvd_primorial_iff.mp ((ZMod.natCast_eq_zero_iff _ _).mp z))
  have inj : Function.Injective f := by
    intro i k eq
    have e : (i.val:ZMod p)*(primorial b:ℕ)=(k.val:ZMod p)*(primorial b:ℕ) := by
      exact add_left_cancel (by simpa only [eq] using (fstep i).trans (fstep k).symm)
    have m := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (mul_right_cancel₀ pu e)
    apply Fin.ext
    simpa [Nat.mod_eq_of_lt (by omega : i.val<p),Nat.mod_eq_of_lt (by omega : k.val<p)] using m
  have roots (i : Fin (b+1)) (pi : P i=p) : (4:ZMod p)*f i^4=(4*(n:ZMod p)+1)-4*(offset n:ℕ) := by
    have v := dv i
    rw [pi] at v
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr v
    push_cast at z
    have dn : (n:ZMod p)=(offset n:ℕ)+(x i:ZMod p)^4+(r i:ZMod p) := by
      simpa only [Nat.cast_add,Nat.cast_pow] using congrArg (fun t : ℕ => (t : ZMod p)) (dec i)
    dsimp [f]; linear_combination -4*dn-z
  have h4 : (4:ZMod p)≠0 := by
    have ne : ¬p∣4 := by
      intro pd; have le := Nat.le_of_dvd (by decide : 0<4) pd
      interval_cases p <;> simp_all
    exact_mod_cast (show ((4:ℕ):ZMod p)≠0 from fun z => ne ((ZMod.natCast_eq_zero_iff _ _).mp z))
  let T : Finset (ZMod p) := {f j, -(f j)}
  have sub : ∀ i∈univ.filter (fun i => P i=p), f i∈T := by
    intro i hi
    have eq := mul_left_cancel₀ h4 ((roots i (mem_filter.mp hi).2).trans (roots j pj).symm)
    simpa [T] using signs p4 eq
  exact (card_le_card_of_injOn f sub inj.injOn).trans (card_insert_le .. |>.trans (by simp))

/-- The obstructions in the near-fourth-power window cannot be supplied by
    a bounded roster: at least ceil((b+1)/2) different inert primes occur. -/
theorem distinct_obstructions {n b : ℕ} (hb : 3≤b)
    (lo : 2^(64*b)≤n) (hi : n<2^(64*(b+1))) (fails : ¬Shift n) :
    ∃ S : Finset ℕ, b+1≤2*S.card ∧ ∀ p∈S, p.Prime ∧ p%4=3 ∧ b<p ∧
      p<2^(26*b+28) ∧ ∃ x r : ℕ, 0<x ∧ n=offset n+x^4+r ∧
        ¬IsSquare (4*r+1) ∧ ¬Even ((4*r+1).factorization p) := by
  classical
  obtain ⟨x₀,rows⟩ := dyadic_obstructions hb lo hi fails
  have bl : b+1≤4^b := by
    exact (show b<2^b from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2≤4) b)
  choose x r p q prop using fun (i : Fin (b+1)) => rows i.val (i.isLt.trans_le bl)
  let S := univ.image p
  have val (i : Fin (b+1)) : ¬Even ((4*r i+1).factorization (p i)) := (prop i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have dv (i : Fin (b+1)) : p i∣4*r i+1 := by
    by_contra nd; exact val i (by simp [Nat.factorization_eq_zero_of_not_dvd nd])
  have fibers (t : ℕ) (ht : t∈S) : (univ.filter fun i => p i=t).card≤2 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    rcases prop j with ⟨_,_,_,_,pr,_,p4,_,_,bp,_⟩
    exact fiber_bound pr p4 bp j rfl (fun i => (prop i).1) (fun i => (prop i).2.2.1) dv
  refine ⟨S,?_,?_⟩
  · have c := card_eq_sum_card_image p univ
    have sm := Finset.sum_le_sum fibers
    change b+1≤2*(univ.image p).card
    change (∑ t∈univ.image p, (univ.filter fun i => p i=t).card)≤∑ _t∈univ.image p, 2 at sm
    rw [←c] at sm
    simpa [mul_comm] using sm
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rcases prop i with ⟨_,xp,dc,ns,pr,_,p4,_,_,bp,_,lim,oddp,_⟩
    exact ⟨pr,p4,bp,lim,x i,r i,xp,dc,ns,oddp⟩
end QuarticWheel
