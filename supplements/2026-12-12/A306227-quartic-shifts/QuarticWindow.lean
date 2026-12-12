import QuarticWheel
import InertPair

namespace QuarticWheel
open Nat

/-- The factor 4 in the difference of biquadrates is uniform down to x=0. -/
private theorem quartic_gap {x h : ℕ} (le : x ≤ h) :
    h^4 ≤ x^4 + 4*(h-x)*h^3 := by
  let d := h-x
  have eq : h=x+d := by dsimp [d]; omega
  change h^4≤x^4+4*d*h^3
  rw [eq]; nlinarith only [Nat.zero_le (x^2*d^2), Nat.zero_le (x*d^3), Nat.zero_le (d^4)]

/-- A decreasing progression of k positive shifts, all near the fourth
    root. Each residual is nonsquare and free of primes through b. -/
theorem window {n h b k : ℕ} (hb : 3≤b) (lo : h^4<n)
    (hi : n≤(h+1)^4) (room : (k+1)*primorial b≤h) :
    ∃ x₀ : ℕ, ∀ i<k, ∃ x r : ℕ, x+i*primorial b=x₀ ∧ 0<x ∧
      n=offset n+x^4+r ∧ ¬ IsSquare (4*r+1) ∧
      (∀ p : ℕ, p.Prime → p≤b → ¬p ∣ 4*r+1) ∧
      4*r+1 ≤ 16*((i+1)*primorial b+1)*(h+1)^3+1 := by
  obtain ⟨a,ha,good⟩ := wheel n b hb
  let P := primorial b
  have pp : 0<P := primorial_pos _
  change (k+1)*P≤h at room
  have ha' : a<P := ha
  have ah : a≤h := by nlinarith only [ha',room,Nat.zero_le (k*P)]
  let d := (h-a)%P
  have dlt : d<P := Nat.mod_lt _ pp
  let x₀ := h-d
  refine ⟨x₀,?_⟩
  intro i ik
  have ile : (i+1)*P≤k*P := Nat.mul_le_mul_right P ik
  let x := x₀-i*P
  have upper : i*P+d<h := by nlinarith only [dlt,room,ile,pp]
  have drop : d≤h := by omega
  have xstep : x+i*P=x₀ := Nat.sub_add_cancel (by dsimp [x₀];omega)
  have xeq : x+i*P+d=h := by rw [xstep]; exact Nat.sub_add_cancel drop
  have xpos : 0<x := by nlinarith only [xeq,room,ile,dlt,pp]
  have xh : x≤h := by omega
  have hcon : h-a ≡ d [MOD P] := Nat.mod_modEq _ _ |>.symm
  have addcon := hcon.add_right a
  rw [Nat.sub_add_cancel ah] at addcon
  have hxcon : x ≡ a [MOD P] := by
    have e : x+i*P+d ≡ a+d [MOD P] := by simpa [xeq,add_comm a d] using addcon
    have f := Nat.ModEq.add_right_cancel' d e
    exact (Nat.modEq_add_mul_modulus_iff (a:=a) (b:=x) (c:=i)).mp f.symm |>.symm
  have xpow := Nat.pow_le_pow_left xh 4
  have ow := offset_le n
  let r := n-(offset n+x^4)
  have dec : n=offset n+x^4+r := by dsimp [r];omega
  obtain ⟨ns,sv⟩ := good x r hxcon dec
  refine ⟨x,r,xstep,xpos,dec,ns,sv,?_⟩
  have gap := quartic_gap (h:=h+1) (by omega : x≤h+1)
  have steps : h+1-x≤(i+1)*P+1 := by nlinarith only [xeq,dlt, Nat.sub_add_cancel (by omega : x≤h+1)]
  have m := Nat.mul_le_mul_right ((h+1)^3) steps
  change 4*r+1≤16*((i+1)*P+1)*(h+1)^3+1
  nlinarith only [gap,dec,hi,m,Nat.zero_le (offset n)]
end QuarticWheel
