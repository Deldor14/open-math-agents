import SafeWindows
namespace PrimeCheck
/-- Fixed-depth binary powering by squaring for Lucas certificates. -/
def mp (p a : ℕ) : ℕ → ℕ → ℕ
 | 0, _ => 1
 | k+1, e => if e=0 then 1 else
     ((mp p a k (e/2))^2 * (if e%2=0 then 1 else a))%p

private theorem correct (p a k e : ℕ) (h : e < 2^k) :
    (↑(mp p a k e) : ZMod p) = (a:ZMod p)^e := by
  induction k generalizing e with
  | zero =>
    have : e=0 := by simpa using h
    simp [mp,this]
  | succ k ih =>
    rw [pow_succ] at h
    have d : e/2 < 2^k := by omega
    by_cases hz : e = 0
    · simp [mp,hz]
    rw [mp,if_neg hz,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ d,← pow_mul]
    by_cases even : e%2=0
    · rw [if_pos even,Nat.cast_one,mul_one,show e/2*2=e by omega]
    rw [if_neg even,← pow_succ,show e/2*2+1=e by omega]

private theorem isone (p a e : ℕ) (hp : 1<p) (h : e<2^64) :
    (a:ZMod p)^e=1 ↔ mp p a 64 e % p = 1 := by
  rw [← correct p a 64 e h,← Nat.cast_one, ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hp]

def AllPrime : List ℕ → Prop
 | [] => True
 | p::l => p.Prime ∧ AllPrime l

private theorem factor (q : ℕ) (hq : q.Prime) (l : List ℕ)
    (hl : AllPrime l) (dv : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact False.elim (hq.not_dvd_one (by simpa using dv))
  | cons p l ih =>
    rw [List.prod_cons] at dv
    rw [AllPrime] at hl
    rcases hq.dvd_mul.mp dv with d|d
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hl.1).mp d))
    exact List.mem_cons.mpr (Or.inr (ih hl.2 d))

def test (p a : ℕ) (F : List ℕ) : Bool :=
  decide (1<p ∧ p < 2^64 ∧ p-1=F.prod ∧ mp p a 64 (p-1) % p =1) &&
   F.all (fun q => decide (mp p a 64 ((p-1)/q) % p ≠ 1))

theorem check (p a : ℕ) (F : List ℕ) (hF : AllPrime F) (ok : test p a F = true) :
    p.Prime := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hp,bd,prod,full⟩,small⟩ := ok
  apply lucas_primality p (↑a) ((isone _ _ _ hp (by omega)).mpr full)
  intro q hq dv
  have hh := Nat.div_le_self (p-1) q
  exact mt (isone _ _ _ hp (by omega)).mp (small q (factor q hq F hF (prod ▸ dv)))
end PrimeCheck
#print axioms PrimeCheck.check
