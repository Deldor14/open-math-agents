import QuarticBits
import BitCertificate
namespace QuarticBits
/-- The exact complementary branch holds throughout 351 ≤ n < 2^20. -/
theorem finite_cover {n : ℕ} (lo : 350<n) (hi : n<1048576)
    (miss : ¬(¬IsSquare (4*n+1) ∧ ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*n+1).factorization p))) :
    ∃ w x r : ℕ, w≤1 ∧ w≤x ∧ 1≤x ∧ n=w+x^4+r ∧ ¬ IsSquare (4*r+1) ∧
      ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*r+1).factorization p) :=
  (cover_sound lo hi (by decide : 1048576≤(2^10)^2) coverage).resolve_left miss
end QuarticBits
