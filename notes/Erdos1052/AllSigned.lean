import MinusLayers
import ForkRoutes

/-! Large factors of both signs at all odd divisor layers in a nested chain. -/
namespace SignedSideArms
open Finset ArithmeticFunction Relation
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

def slots (S : Finset ℕ) (a k : ℕ) : Finset ℕ :=
  (ordCompl[2] a).divisors.biUnion (fun i =>
    S.filter (fun z => (z∣mersenne i ∧ mersenne i≤z^k) ∨ (z∣2^i+1 ∧ 2^i+1≤z^k)))

theorem slot_count {a c k : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p)) :
    (slots S a k).card ≤ max (2^cardFactors c) (2*cardFactors c+2)*(2*k) := by
  let L := (ordCompl[2] a).divisors
  let M := fun i : ℕ => S.filter (fun z => z∣mersenne i ∧ mersenne i≤z^k)
  let P := fun i : ℕ => S.filter (fun z => z∣2^i+1 ∧ 2^i+1≤z^k)
  have count (i : ℕ) (hi : i∈L) : (M i ∪ P i).card≤2*k := by
    have zr := MersenneTerminals.large_factors (mersenne_pos.mpr (Nat.pos_of_mem_divisors hi)) (M i)
      (fun z hz => ⟨(pr z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
    have zz := MersenneTerminals.large_factors (Nat.succ_pos (2^i)) (P i)
      (fun z hz => ⟨(pr z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
    have cap := card_union_le (M i) (P i)
    omega
  have union : slots S a k = L.biUnion (fun i => M i∪P i) := by
    simp [slots,L,M,P,Finset.filter_or]
  calc (slots S a k).card = (L.biUnion (fun i => M i∪P i)).card := congrArg Finset.card union
       _ ≤ ∑ i∈L,(M i∪P i).card := card_biUnion_le
       _ ≤ ∑ _i∈L,2*k := sum_le_sum count
       _ = L.card*(2*k) := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ (OddBlocks.fixed_core_order_max ha hc pr bal)

/-- For arbitrary nested marks, one signed factor on each larger side arm is
sufficient. Arithmetic paths may even leave the simple support. -/
theorem nested_signed {a c k : ℕ} {S : Finset ℕ} {l : List (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c) (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p))
    (marks : ∀ e∈l, ForkRoutes.Edge S e.1 e.2)
    (chain : l.IsChain (fun e f => ReflTransGen (ForkRoutes.Edge S) e.2 f.1 ∧ f.2^2≤e.2))
    (hits : ∀ e∈l, ∃ s, ForkRoutes.Edge S e.1 s ∧ e.2<s ∧ ∃ z∈slots S a k, ForkRoutes.Descent s z) :
    let K := ∏ q∈c.primeFactors,(1+q^c.factorization q)
    l.length ≤ max (2^cardFactors c) (2*cardFactors c+2)*(2*k) +
      ∑ q∈c.primeFactors, (c.factorization q-K.factorization q-(2^a+1).factorization q) := by
  intro K
  have k0 : K≠0 := Finset.prod_ne_zero_iff.mpr (fun q hq => by omega)
  have bal' : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
    exact bal
  exact (ForkRoutes.nested_arithmetic_side_hits ha hc k0 pr bal' marks chain hits).trans
    (Nat.add_le_add_right (slot_count ha hc pr bal) _)

/-- Each precision k may be increased using c alone to activate all odd
divisor layers for every completion at that core. -/
theorem all_divisors_eligible (c k : ℕ) (hc : Odd c) :
    ∃ h≥k, ∀ (a : ℕ) (S : Finset ℕ), 0<a → (∀ p∈S,p.Prime ∧ ¬p∣2^a*c) →
      (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏ p∈S,(1+p))=
        2*(2^a*c)*(∏ p∈S,p) → (ordCompl[2] a).divisors.card≤h := by
  refine ⟨max k (max (2^cardFactors c) (2*cardFactors c+2)),le_max_left ..,?_⟩
  intro a S ha pr bal
  exact (OddBlocks.fixed_core_order_max ha hc pr bal).trans (le_max_right ..)
end SignedSideArms
#print axioms SignedSideArms.nested_signed
#print axioms SignedSideArms.all_divisors_eligible
