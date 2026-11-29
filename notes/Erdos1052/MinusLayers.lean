import MersenneTerminals

/-!
A supply of labels for internal vertices as well as terminal ones.
For each odd divisor d of a the product of the distinct primes assigned
to d divides 2^d−1. Only k of them can each carry at least 1/k of its
logarithmic size. Both d and the assigned primes may vary in every
completion, but the total capacity is bounded in terms of c and k.
-/
namespace MersenneTerminals
open Finset ArithmeticFunction Relation
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

/-- A fixed finite supply of distinct descendant vertices can service
at most its own cardinality in incomparable support branches. -/
theorem antichain_of_slots {S U : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (parents : Relator.RightUnique (Function.swap (Edge S)))
    (edges : ∀ e∈A, Edge S e.1 e.2)
    (anti : ∀ e∈A, ∀ f∈A, e≠f → ¬ReflTransGen (Edge S) e.2 f.1)
    (witness : ∀ e∈A, ∃ z∈U, ReflTransGen (Edge S) e.2 z) : A.card ≤ U.card := by
  classical
  let f (e : ℕ×ℕ) := if he : e∈A then (witness e he).choose else 0
  have pf (e : ℕ×ℕ) (he : e∈A) : f e∈U ∧ ReflTransGen (Edge S) e.2 (f e) := by
    simpa only [f,dif_pos he] using (witness e he).choose_spec
  apply Finset.card_le_card_of_injOn f (fun e he => (pf e he).1)
  intro e he g hg eq
  exact disjoint_descendants parents edges anti he hg (pf e he).2 (eq ▸ (pf g hg).2)

/-- Product packing within one fixed odd divisor layer. -/
theorem large_factors {F k : ℕ} (hF : 0<F) (T : Finset ℕ)
    (props : ∀ q∈T, q.Prime ∧ q∣F ∧ F≤q^k) : T.card≤k := by
  by_cases little : F=1
  · have empty : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q h =>
      (props q h).1.not_dvd_one (little ▸ (props q h).2.1))
    simp [empty]
  have div : (∏ q∈T,q)∣F := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (props p hp).1 (props q hq).1).mpr ne)
    · exact fun q h => (props q h).2.1
  have mass : F^T.card ≤ F^k := calc
    F^T.card = ∏ _∈T,F := by simp
    _ ≤ ∏ q∈T,q^k := Finset.prod_le_prod' (fun q h => (props q h).2.2)
    _ = (∏ q∈T,q)^k := Finset.prod_pow ..
    _ ≤ F^k := Nat.pow_le_pow_left (Nat.le_of_dvd hF div) _
  exact (Nat.pow_le_pow_iff_right (by omega : 1<F)).mp mass

def minusSlots (S : Finset ℕ) (a k : ℕ) : Finset ℕ :=
  (ordCompl[2] a).divisors.biUnion (fun d=>S.filter (fun q=> q∣mersenne d ∧ mersenne d≤q^k))

theorem slots_bound {a c k : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) :
    (minusSlots S a k).card ≤ max (2^cardFactors c) (2*cardFactors c+2)*k := by
  let L := (ordCompl[2] a).divisors
  let D := fun d : ℕ => S.filter (fun q => q∣mersenne d ∧ mersenne d≤q^k)
  have bound (d : ℕ) (hd : d∈L) : (D d).card≤k := by
    have dp := Nat.pos_of_mem_divisors hd
    apply large_factors (mersenne_pos.mpr dp)
    intro q hq
    obtain ⟨inS,div,size⟩ := mem_filter.mp hq
    exact ⟨(hs q inS).1,div,size⟩
  calc (minusSlots S a k).card ≤ ∑ d∈L,(D d).card := card_biUnion_le
       _ ≤ ∑ _∈L,k := sum_le_sum bound
       _ ≤ _ := by simpa using Nat.mul_le_mul_right k (OddBlocks.fixed_core_order_max ha hc hs bal)

theorem antichain_minus_layers {a c k : ℕ} {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (edges : ∀ e∈A, Edge S e.1 e.2)
    (anti : ∀ e∈A, ∀ f∈A, e≠f → ¬ReflTransGen (Edge S) e.2 f.1)
    (witness : ∀ e∈A, ∃ z∈minusSlots S a k, ReflTransGen (Edge S) e.2 z) :
    A.card ≤ max (2^cardFactors c) (2*cardFactors c+2)*k := by
  have lo (q : ℕ) (hq : q∈S) : 2<q := by
    apply lt_of_le_of_ne (hs q hq).1.two_le
    rintro rfl
    exact (hs 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have parents : Relator.RightUnique (Function.swap (Edge S)) := by
    intro z x y zx zy
    exact unique_parent (mul_ne_zero (by positivity) hc.pos.ne') lo hs bal zx.2.1 zx.1 zy.1 zx.2.2 zy.2.2
  exact (antichain_of_slots parents edges anti witness).trans (slots_bound ha hc hs bal)

end MersenneTerminals
#print axioms MersenneTerminals.slots_bound
#print axioms MersenneTerminals.antichain_minus_layers
