import Mean
import PrimeNumberTheoremAnd.Wiener

namespace OrdinaryPrimeCounts
open Filter Finset Topology SafeDensity ArithmeticFunction.vonMangoldt

/-- The project PNT+ proves the von Mangoldt asymptotic in fixed progressions.
The prime-power remainder has summable harmonic weight (Mathlib). -/
theorem progression (m a : ℕ) (hm : 0 < m) (cp : a.Coprime m) :
    Mean (ap m a) (m.totient:ℝ)⁻¹ := by
  let : NeZero m := ⟨hm.ne'⟩
  have hc : (a%m).Coprime m := by
    change Nat.gcd (a%m) m = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact cp
  have hΛ : Mean (residueClass (a:ZMod m)) (m.totient:ℝ)⁻¹ := by
    have h := WeakPNT_AP hm hc (Nat.mod_lt _ hm)
    simpa only [Mean,cumsum,residueClass,Set.indicator,Set.mem_ofPred_eq,
      ZMod.natCast_eq_natCast_iff,Nat.ModEq,one_div] using h
  have herr := tiny (f:=fun n => if n.Prime then 0 else residueClass (a:ZMod m) n)
    (by simp [residueClass,Set.indicator]) (summable_residueClass_non_primes_div (a:ZMod m))
  have h := hΛ.sub herr
  rw [sub_zero] at h
  apply h.replace _ rfl
  intro n
  by_cases hp : n.Prime
  · simp [ap,primeLog,residueClass,Set.indicator,hp,ArithmeticFunction.vonMangoldt_apply_prime hp,
      ZMod.natCast_eq_natCast_iff]
  simp [ap,primeLog,hp]

theorem total : Mean primeLog 1 := by
  have e : ap 1 0 = primeLog := by funext n; simp [ap,Nat.modEq_one]
  simpa [e] using progression 1 0 (by decide) (by decide)

end OrdinaryPrimeCounts
