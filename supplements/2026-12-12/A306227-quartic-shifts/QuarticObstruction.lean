import QuarticWindow

namespace QuarticWheel
open Nat

def Shift (n : ℕ) := ∃ w x r : ℕ, w≤1 ∧ w≤x ∧ 1≤x ∧
  n=w+x^4+r ∧ ¬ IsSquare (4*r+1) ∧ ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*r+1).factorization p)

private theorem fourth_root {n : ℕ} (hn : 0<n) :
    ∃ h : ℕ, h^4<n ∧ n≤(h+1)^4 := by
  let t := (n-1).sqrt
  let h := t.sqrt
  have a : h^2≤t := sqrt_le' _
  have b : t^2≤n-1 := sqrt_le' _
  have c : t<(h+1)^2 := lt_succ_sqrt' _
  have d : n-1<(t+1)^2 := lt_succ_sqrt' _
  have lo := Nat.pow_le_pow_left a 2
  have hi := Nat.pow_le_pow_left (show t+1≤(h+1)^2 by omega) 2
  refine ⟨h,?_,?_⟩ <;> norm_num only [←pow_mul,Nat.reduceMul] at lo hi <;> omega

set_option maxHeartbeats 800000 in
/-- For 2^(64b) ≤ n < 2^(64(b+1)), a failure forces an odd-valuation
    inert prime b < p < 2^(26b+28) at each of 4^b distinct shifts. -/
theorem dyadic_obstructions {n b : ℕ} (hb : 3≤b)
    (lo : 2^(64*b)≤n) (hi : n<2^(64*(b+1))) (fails : ¬Shift n) :
    ∃ x₀ : ℕ, ∀ i<4^b, ∃ x r p q : ℕ, x+i*primorial b=x₀ ∧ 0<x ∧
      n=offset n+x^4+r ∧ ¬ IsSquare (4*r+1) ∧
      p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧ p≠q ∧ b<p ∧ b<q ∧
      p<2^(26*b+28) ∧ ¬Even ((4*r+1).factorization p) ∧ ¬Even ((4*r+1).factorization q) := by
  obtain ⟨h,hl,hh⟩ := fourth_root (n:=n) (by exact lt_of_lt_of_le (by positivity) lo)
  let L : ℕ := 4^b
  have lp : 0<L := by dsimp [L]; positivity
  have pp : primorial b≤L := primorial_le_four_pow b
  have Lpow : L=2^(2*b) := by dsimp [L];rw [pow_mul];rfl
  have hlo : 2^(16*b)≤h+1 := by
    by_contra! contra
    have bad := Nat.pow_lt_pow_left contra (by decide : 4≠0)
    rw [←pow_mul,show 16*b*4=64*b by ring] at bad
    omega
  have hhi : h<2^(16*(b+1)) := by
    by_contra! contra
    have bad := Nat.pow_le_pow_left contra 4
    rw [←pow_mul,show 16*(b+1)*4=64*(b+1) by ring] at bad
    omega
  have room : (L+1)*primorial b≤h := by
    have low : 2^(4*b+2)≤2^(16*b) := Nat.pow_le_pow_right (by decide) (by omega)
    have id : 2^(4*b+2)=4*(L*L) := by
      rw [Lpow,←pow_add,show 4*(2^(2*b+2*b))=2^2*2^(2*b+2*b) by rfl,←pow_add]
      congr 1;ring
    have := Nat.mul_le_mul_left (L+1) pp
    rw [id] at low
    nlinarith only [this,low,hlo,lp,Nat.mul_le_mul_left L (show 1≤L by omega)]
  obtain ⟨x₀,rows⟩ := window hb hl hh room
  refine ⟨x₀,?_⟩
  intro i ilt
  obtain ⟨x,r,step,xp,dec,ns,sieve,bnd⟩ := rows i ilt
  have nogood : ¬∀ p : ℕ, p.Prime → p%4=3 → Even ((4*r+1).factorization p) := by
    intro good
    exact fails ⟨offset n,x,r,offset_le _,(offset_le _).trans xp,xp,dec,ns,good⟩
  have mod4 : (4*r+1)%4=1 := by omega
  obtain ⟨p,hp,p4,psq,ep⟩ := small_bad_prime mod4 nogood
  obtain ⟨q,hq,q4,ne,eq⟩ := companion mod4 hp p4 ep
  have above (t : ℕ) (pr : t.Prime) (e : ¬Even ((4*r+1).factorization t)) : b<t := by
    by_contra! le
    exact e (by simp [Nat.factorization_eq_zero_of_not_dvd (sieve t pr le)])
  refine ⟨x,r,p,q,step,xp,dec,ns,hp,hq,p4,q4,ne.symm,above p hp ep,above q hq eq,?_,ep,eq⟩
  have a : (i+1)*primorial b≤L*L := Nat.mul_le_mul ilt pp
  let H : ℕ := 2^(16*(b+1))
  have Hpos : 0<H := by dsimp [H];positivity
  have m := Nat.mul_le_mul (show (i+1)*primorial b+1≤2*(L*L) by nlinarith only [a,lp,Nat.mul_le_mul_left L (show 1≤L by omega)]) (Nat.pow_le_pow_left (show h+1≤H from hhi) 3)
  have size : 64*(L*L)*H^3=(2^(26*b+27))^2 := by
    rw [Lpow];dsimp [H];rw [←pow_add,←pow_mul,←pow_mul]
    change 2^6*2^(2*b+2*b)*2^(16*(b+1)*3)=2^((26*b+27)*2)
    rw [←pow_add,←pow_add];congr 1;ring
  have prodpos : 0<(L*L)*H^3 := by positivity
  have cmp : p^2≤(2^(26*b+27))^2 := by rw [←size]; nlinarith only [psq,bnd,m,prodpos]
  have pc : p≤2^(26*b+27) := by
    by_contra! con
    exact (Nat.not_lt_of_ge cmp) (Nat.pow_lt_pow_left con (by decide : 2≠0))
  exact lt_of_le_of_lt pc (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega))
end QuarticWheel
