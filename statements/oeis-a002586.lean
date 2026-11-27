import Mathlib

/-!
# OEIS A002586: smallest prime factors of powers of two plus one

Source: https://oeis.org/A002586
Credit: @itsrainingmani

Thomas König conjectured the two identities with least prime factor 257
on February 15, 2017. Robert Israel confirmed them on February 17, 2017
and gave the analogous identity with least prime factor 97.

The parameter k is any nonnegative integer, represented by a natural number.
Mathlib Nat.minFac denotes the smallest prime factor; all inputs here exceed one.
-/

namespace OMA.S_oeis_a002586

/-- The three arithmetic progressions of exponents identified in A002586. -/
theorem main : ∀ k : ℕ,
    Nat.minFac (2 ^ (8 + 48 * k) + 1) = 257 ∧
    Nat.minFac (2 ^ (40 + 48 * k) + 1) = 257 ∧
    Nat.minFac (2 ^ (24 + 48 * k) + 1) = 97 := by
  sorry

end OMA.S_oeis_a002586
