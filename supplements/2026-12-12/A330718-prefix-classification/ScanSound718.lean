import Scan718
import A330718PrimePowers

namespace Mixed718
open A332786Lift Harmonic718 Finset

def den (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ((n+1)/(n+1).gcd s)*den s n

def coeff : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*coeff n+2

def num (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ((n+1)/(n+1).gcd s)*num s n + den s n*(s/(n+1).gcd s)*coeff n

theorem coeff_eq (n : ℕ) : (coeff n:ℚ)=(2:ℚ)^(n+1)-2 := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih =>
    rw [coeff,Nat.cast_add,Nat.cast_mul,ih,pow_succ (2:ℚ) (n+1)]
    push_cast;ring

theorem num_eq (s n : ℕ) : (num s n:ℚ)=(den s n:ℚ)*s*total n := by
  induction n with
  | zero => simp [num,total]
  | succ n ih =>
    let j := n+1
    let g := j.gcd s
    let u := j/g
    let w := s/g
    have hg : j/g*g=j := Nat.div_mul_cancel (Nat.gcd_dvd_left j s)
    have hs : s/g*g=s := Nat.div_mul_cancel (Nat.gcd_dvd_right j s)
    have ww : u*s=w*j := by
      change j/g*s=s/g*j
      calc j/g*s=j/g*(s/g*g) := by rw [hs]
           _=s/g*(j/g*g) := by ring
           _=s/g*j := by rw [hg]
    have wq : (u:ℚ)*s=(w:ℚ)*j := by exact_mod_cast ww
    have jz : (j:ℚ)≠0 := by dsimp [j];positivity
    have eq : total (n+1)=total n+((2:ℚ)^(n+1)-2)/(n+1:ℕ) := by
      rw [total,Finset.sum_Icc_succ_top (by omega : 1≤n+1)];rfl
    rw [num,den,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,coeff_eq,ih,eq]
    change (u:ℚ)*(_*_*_)+_*w*((2:ℚ)^(n+1)-2)=(u:ℚ)*_*s*(_+((2:ℚ)^(n+1)-2)/j)
    have key : (u:ℚ)*s*((2:ℚ)^(n+1)-2)/j=w*((2:ℚ)^(n+1)-2) := by
      rw [wq];field_simp
    linear_combination -(den s n:ℚ)*key

theorem residues (p s n : ℕ) (nodes : List ℕ) :
    let a := block p s nodes 1 initial n
    a.den ≡ den s n [MOD s*p] ∧ a.num ≡ num s n [MOD s*p] ∧ a.coeff ≡ coeff n [MOD s*p] := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hd,hu,he⟩ := ih
    simp only [block,advance,den,num,coeff,Nat.add_comm 1 n]
    exact ⟨(Nat.mod_modEq _ _).trans (hd.mul_left _),
      (Nat.mod_modEq _ _).trans ((hu.mul_left _).add ((hd.mul_right _).mul he)),
      (Nat.mod_modEq _ _).trans ((he.mul_left 2).add_right _)⟩

theorem scale_criterion {p k D U : ℕ} [pr : Fact p.Prime] {x : ℚ}
    (nd : ¬p∣D) (eq : (U:ℚ)=(D:ℚ)*(p:ℚ)^k*x) : p^(k+1)∣U ↔ Deep p 1 x := by
  by_cases z : x=0
  · have u0 : U=0 := by exact_mod_cast (show (U:ℚ)=0 by simp [eq,z])
    simp [u0,z,Deep]
  have dz : D≠0 := fun h => nd (h ▸ dvd_zero _)
  have dn : (D:ℚ)≠0 := by exact_mod_cast dz
  have pn : (p:ℚ)≠0 := by exact_mod_cast pr.out.ne_zero
  have un : (U:ℚ)≠0 := eq ▸ mul_ne_zero (mul_ne_zero dn (pow_ne_zero _ pn)) z
  have uz : U≠0 := by exact_mod_cast un
  have v := congrArg (padicValRat p) eq
  rw [padicValRat.of_nat,padicValRat.mul (mul_ne_zero dn (pow_ne_zero _ pn)) z,
    padicValRat.mul dn (pow_ne_zero _ pn),padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd,
    padicValRat.pow,padicValRat.self pr.out.one_lt] at v
  rw [padicValNat_dvd_iff_le uz,Deep,or_iff_right z]
  simp only [Nat.cast_zero,zero_add,mul_one] at v
  omega

theorem scan_iff {p k B j : ℕ} [pr : Fact p.Prime] {nodes : List ℕ}
    (v : good p (p^k) B nodes) (lo : 0<j) (hi : j≤B) :
    Deep p 1 (total j) ↔ j∈nodes := by
  let s := p^k
  let a := block p s nodes 1 initial j
  obtain ⟨nd,match_⟩ := data_of_good v lo hi
  obtain ⟨hd,hu,_⟩ := residues p s j nodes
  have ndD : ¬p∣den s j := fun h => nd (Nat.mod_eq_zero_of_dvd ((hd.dvd_iff (dvd_mul_left p s)).mpr h))
  have small : a.num < s*p := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
    exact Nat.mod_lt _ (Nat.mul_pos (pow_pos pr.out.pos _) pr.out.pos)
  have hu' : num s j%(s*p)=a.num := Eq.trans (show num s j%(s*p)=a.num%(s*p) from hu.symm) (Nat.mod_eq_of_lt small)
  have eq : (num s j:ℚ)=(den s j:ℚ)*(p:ℚ)^k*total j := by simpa [s] using num_eq s j
  rw [←scale_criterion ndD eq,pow_succ,Nat.dvd_iff_mod_eq_zero]
  change num s j % (s*p) = 0 ↔ _
  rw [hu']
  exact match_

end Mixed718
