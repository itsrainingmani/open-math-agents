import OMAReductions.R_oeis_a193072_R2

/-! A squarefree input with prime reduced abundancy numerator has a new
prime divisor in its divisor sum. Under the contrary assumption each local
factor p²+p+1 can only use primes already dividing the input. This forces 3
into that support and then the chain 3, 13, 61, 97, 3169. The four last primes
each contribute a factor of 3. Only two factors of 3 can cancel against N². -/

open ArithmeticFunction

namespace SquarefreeSigma

private lemma prime_divisor_three_or_one_mod_three {p q : ℕ} (hq : q.Prime)
    (hd : q ∣ p ^ 2 + p + 1) : q = 3 ∨ 3 ∣ q - 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + (p : ZMod q) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod q) ^ 3 = 1 := by
    calc
      (p : ZMod q) ^ 3 = ((p : ZMod q) - 1) *
          ((p : ZMod q) ^ 2 + (p : ZMod q) + 1) + 1 := by ring
      _ = 1 := by rw [hz, mul_zero, zero_add]
  have hne : (p : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hpow
  by_cases he : (p : ZMod q) = 1
  · left
    rw [he] at hz
    have h3 : (3 : ZMod q) = 0 := by
      calc
        (3 : ZMod q) = 1 ^ 2 + 1 + 1 := by ring
        _ = 0 := hz
    exact (Nat.prime_three.eq_one_or_self_of_dvd _ ((ZMod.natCast_eq_zero_iff 3 q).mp h3)).resolve_left hq.ne_one
  · right
    have ho : orderOf (p : ZMod q) = 3 :=
      (Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
        (fun h => he (orderOf_eq_one_iff.mp h))
    simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hne

private lemma sigma_square_product {N : ℕ} (hN : Squarefree N) :
    sigma 1 (N ^ 2) = ∏ p ∈ N.primeFactors, (p ^ 2 + p + 1) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hN.ne_zero),
    Nat.primeFactors_pow _ (by decide)]
  apply Finset.prod_congr rfl
  intro p hp
  have hf := Nat.factorization_eq_one_of_squarefree hN (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)
  simp [Nat.factorization_pow, hf, Finset.sum_range_succ]
  ring

private lemma three_dvd_sum_square {p : ℕ} (h : 3 ∣ p - 1) (hp : 1 ≤ p) :
    3 ∣ p ^ 2 + p + 1 := by
  obtain ⟨k, hk⟩ := h
  have hp' : p = 3 * k + 1 := by omega
  use 3 * k ^ 2 + 3 * k + 1
  rw [hp']
  ring

/-- If a squarefree input has prime reduced abundancy numerator, its square's
divisor sum has a prime divisor outside the input. -/
theorem outside_prime_of_squarefree {N : ℕ} (hN : Squarefree N) (hOne : 1 < N)
    (hNum : (sigma 1 (N ^ 2) / (sigma 1 (N ^ 2)).gcd (N ^ 2)).Prime) :
    ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 (N ^ 2) ∧ ¬ p ∣ N ^ 2 := by
  by_contra! hClosed
  have next {p q : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hq : q.Prime)
      (h : q ∣ p ^ 2 + p + 1) : q ∣ N := by
    apply hq.dvd_of_dvd_pow
    apply hClosed q hq
    rw [sigma_square_product hN]
    exact h.trans (Finset.dvd_prod_of_mem _ (hp.mem_primeFactors hpN hN.ne_zero))
  obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (show N ≠ 1 by omega)
  obtain ⟨q, hq, hqDiv⟩ := Nat.exists_prime_and_dvd
    (show p ^ 2 + p + 1 ≠ 1 by have := hp.pos; omega)
  have hqN := next hp hpN hq hqDiv
  have h3 : 3 ∣ N := by
    rcases prime_divisor_three_or_one_mod_three hq hqDiv with rfl | hm
    · exact hqN
    · exact next hq hqN Nat.prime_three (three_dvd_sum_square hm hq.one_lt.le)
  have hp13 : Nat.Prime 13 := by decide
  have hp61 : Nat.Prime 61 := by decide
  have hp97 : Nat.Prime 97 := by decide
  have hp3169 : Nat.Prime 3169 := by norm_num
  have h13 := next Nat.prime_three h3 hp13 (by decide)
  have h61 := next hp13 h13 hp61 (by decide)
  have h97 := next hp61 h61 hp97 (by decide)
  have h3169 := next hp97 h97 hp3169 (by decide)
  let S : Finset ℕ := {13, 61, 97, 3169}
  have hS : S ⊆ N.primeFactors := by
    intro i hi
    simp [S] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hp13.mem_primeFactors h13 hN.ne_zero
    · exact hp61.mem_primeFactors h61 hN.ne_zero
    · exact hp97.mem_primeFactors h97 hN.ne_zero
    · exact hp3169.mem_primeFactors h3169 hN.ne_zero
  have h81 : 3 ^ 4 ∣ sigma 1 (N ^ 2) := by
    rw [sigma_square_product hN]
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset S _ _ hS)
    decide
  let a := sigma 1 (N ^ 2)
  let g := a.gcd (N ^ 2)
  have ha : a ≠ 0 := (sigma_pos _ _ (pow_ne_zero _ hN.ne_zero)).ne'
  have hg : g ≠ 0 := Nat.gcd_ne_zero_left ha
  have hg2 : g.factorization 3 ≤ (N ^ 2).factorization 3 :=
    (Nat.factorization_le_iff_dvd hg (pow_ne_zero _ hN.ne_zero)).mpr
      (Nat.gcd_dvd_right a _) 3
  have h3le : (N ^ 2).factorization 3 ≤ 2 := by
    simpa [Nat.factorization_pow] using hN.natFactorization_le_one 3
  have h4 : 4 ≤ a.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization ha).mp h81
  have h2 : 2 ≤ (a / g).factorization 3 := by
    rw [Nat.factorization_div (Nat.gcd_dvd_left a _), Finsupp.tsub_apply]
    change 2 ≤ a.factorization 3 - g.factorization 3
    exact Nat.le_sub_of_add_le (calc
      2 + g.factorization 3 ≤ 2 + 2 := Nat.add_le_add_left (hg2.trans h3le) 2
      _ ≤ a.factorization 3 := h4)
  have hNum' : (a / g).Prime := hNum
  exact (by decide : ¬ 2 ≤ 1) (h2.trans (hNum'.squarefree.natFactorization_le_one 3))

end SquarefreeSigma

namespace OMA.R_oeis_a193072_R2_H2_R1

open OMA.S_oeis_a193072

/-- Outside-prime assertion for nonsquarefree inputs divisible by three. -/
def H1 : Prop := ∀ N : ℕ, IsTerm N → ¬ Squarefree N → 3 ∣ N →
    ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 (N ^ 2) ∧ ¬ p ∣ N ^ 2

/-- Outside-prime assertion for nonsquarefree inputs coprime to three. -/
def H2 : Prop := ∀ N : ℕ, IsTerm N → ¬ Squarefree N → ¬ 3 ∣ N →
    ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 (N ^ 2) ∧ ¬ p ∣ N ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a193072_R2.H2 := by
  intro h3 hNoThree N hN
  by_cases hsf : Squarefree N
  · apply SquarefreeSigma.outside_prime_of_squarefree hsf _ hN.2.1
    have hSigma := hN.2.2.1
    by_contra! hle
    interval_cases N <;> simp at hSigma
  · by_cases hdiv : 3 ∣ N
    · exact h3 N hN hsf hdiv
    · exact hNoThree N hN hsf hdiv

end OMA.R_oeis_a193072_R2_H2_R1
