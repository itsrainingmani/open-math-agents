import FixedCoreFinal

/-! Bounded-multiplicity prime-order labels on branch families. -/
namespace OddBlocks
open Finset ArithmeticFunction

private theorem mixed_slots {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c)
    (mix : ∃ u∈(ordCompl[2] a).primeFactors, ∃ v∈(ordCompl[2] a).primeFactors, u≠v)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    cardFactors (ordCompl[2] a) ≤ cardFactors c := by
  obtain ⟨u,hu,v,hv,ne⟩ := mix
  have on := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha.ne')
  have pf (p : ℕ) (h : p∈(ordCompl[2] a).primeFactors) : p.Prime ∧ Odd p ∧ p∣a := by
    have d := Nat.dvd_of_mem_primeFactors h
    exact ⟨Nat.prime_of_mem_primeFactors h, Odd.of_dvd_nat on d,d.trans (Nat.ordCompl_dvd a 2)⟩
  obtain ⟨pu,ou,du⟩ := pf u hu
  obtain ⟨pv,ov,dv⟩ := pf v hv
  have size : 5≤u ∨ 5≤v := by have := pu.two_le; have := pv.two_le; obtain ⟨j,hj⟩ := ou; obtain ⟨k,hk⟩ := ov; omega
  have bound : cardFactors (ordCompl[2] a) ≤ cardFactors c := by
    rcases size with b | b
    · exact fixed_core_mixed_exact ha hc pu ou b pv ov ne du dv hs balance
    · exact fixed_core_mixed_exact ha hc pv ov b pu ou ne.symm dv du hs balance
  exact bound


/-- A finite family labelled by odd prime divisors of the exponent has
at most t max(1, Omega(c)) members if no label is used more than t times.
For a seed root any odd prime divisor of its order supplies such a label. -/
theorem bounded_prime_labels {ι : Type*} {a c t : ℕ} {S : Finset ℕ}
    (F : Finset ι) (label : ι → ℕ) (ha : 0<a) (hc : Odd c)
    (labels : ∀ x∈F, (label x).Prime ∧ Odd (label x) ∧ label x∣a)
    (fibers : ∀ q, (F.filter (fun x => label x=q)).card ≤ t)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) :
    F.card ≤ max 1 (cardFactors c)*t := by
  let n := ordCompl[2] a
  have nz : n≠0 := (Nat.ordCompl_pos 2 ha.ne').ne'
  have place (x : ι) (hx : x∈F) : label x∈n.primeFactors := by
    obtain ⟨prime,odd,dvd⟩ := labels x hx
    have dx : label x∣n := by
      apply ((Nat.coprime_two_right.mpr odd).pow_right (a.factorization 2)).dvd_of_dvd_mul_left
      rwa [Nat.ordProj_mul_ordCompl_eq_self]
    exact Nat.mem_primeFactors.mpr ⟨prime,dx,nz⟩
  have N : n.primeFactors.card ≤ max 1 (cardFactors c) := by
    by_cases small : n.primeFactors.card≤1
    · exact small.trans (le_max_left _ _)
    · have bound := mixed_slots ha hc (Finset.one_lt_card.mp (by omega : 1<n.primeFactors.card)) hs bal
      exact n.primeFactorsList.toFinset_card_le.trans ((show cardFactors n ≤ cardFactors c from bound).trans (le_max_right _ _))
  rw [Finset.card_eq_sum_card_fiberwise (t:=n.primeFactors) (f:=label) (fun x hx => place x hx)]
  have summed := Finset.sum_le_sum (s:=n.primeFactors) (fun q _ => fibers q)
  simpa using summed.trans (show (∑ _ ∈ n.primeFactors, t) ≤ _ by
    simpa using Nat.mul_le_mul_right t N)

end OddBlocks
#print axioms OddBlocks.bounded_prime_labels
