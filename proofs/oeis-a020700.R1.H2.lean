import OMAReductions.R_oeis_a020700_R1
import Mathlib

/-! With `sopfr` the sum of prime factors with multiplicity: `sopfr (3 a r) = 3 + a + sopfr r` and
`sopfr (2 b s) = 2 + b + sopfr s` for primes `a`, `b`; the two hypotheses give
`a + sopfr r = b + sopfr s`. -/

namespace OMA.A020700R1H2

theorem sum_mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).primeFactorsList.sum = x.primeFactorsList.sum + y.primeFactorsList.sum := by
  rw [(Nat.perm_primeFactorsList_mul hx hy).sum_eq, List.sum_append]

theorem key (a b r s : ℕ) (ha : a.Prime) (hb : b.Prime) (hr : 0 < r) (hs : 0 < s)
    (h1 : a + r = b + s)
    (h2 : r + s.primeFactorsList.sum = s + r.primeFactorsList.sum) :
    (3 * a * r).primeFactorsList.sum = (2 * b * s).primeFactorsList.sum + 1 := by
  rw [sum_mul _ _ (by positivity [ha.pos]) hr.ne', sum_mul _ _ (by norm_num) ha.ne_zero,
    sum_mul _ _ (by positivity [hb.pos]) hs.ne', sum_mul _ _ (by norm_num) hb.ne_zero,
    Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb, Nat.primeFactorsList_prime Nat.prime_three,
    Nat.primeFactorsList_prime Nat.prime_two]
  simp only [List.sum_cons, List.sum_nil]
  omega

end OMA.A020700R1H2

theorem OMA.solution : OMA.R_oeis_a020700_R1.H2 := by
  intro a b r s ha hb hr hs h1 h2
  exact OMA.A020700R1H2.key a b r s ha hb hr hs h1 h2
