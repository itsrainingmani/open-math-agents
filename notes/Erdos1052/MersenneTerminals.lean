import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
import PrimeLabelMultiplicity
import Mathlib.NumberTheory.LucasLehmer

/-!
At a completed antichain there is no overlap in the complete sets of
support descendants of its child endpoints. In particular, if a branch
can reach a Mersenne prime dividing 2^a−1, it uses the *distinct* prime
exponent of that Mersenne number among the prime divisors of a.
-/

namespace MersenneTerminals
open Finset ArithmeticFunction Relation
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

abbrev Edge (S : Finset ℕ) (x y : ℕ) : Prop := x∈S ∧ y∈S ∧ y∣1+x

theorem disjoint_descendants {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (parents : Relator.RightUnique (Function.swap (Edge S)))
    (edges : ∀ e∈A, Edge S e.1 e.2)
    (anti : ∀ e∈A, ∀ f∈A, e≠f → ¬ReflTransGen (Edge S) e.2 f.1)
    {e f : ℕ×ℕ} (he : e∈A) (hf : f∈A) {z : ℕ}
    (pe : ReflTransGen (Edge S) e.2 z) (pf : ReflTransGen (Edge S) f.2 z) :
    e=f := by
  have compare {g h : ℕ×ℕ} (hg : g∈A) (hh : h∈A)
      (walk : ReflTransGen (Edge S) g.2 h.2) : g=h := by
    by_contra ne
    rcases walk.cases_tail with eq | ⟨p,prev,edge⟩
    · have ep := edges g hg
      have hp := edges h hh
      have eg : Edge S g.1 h.2 := eq ▸ ep
      exact ne (Prod.ext (parents eg hp) eq.symm)
    · have eq := parents edge (edges h hh)
      exact anti g hg h hh ne (eq ▸ prev)
  have rt := ReflTransGen.total_of_right_unique parents (reflTransGen_swap.mpr pe)
    (reflTransGen_swap.mpr pf)
  rcases rt with v|v
  · exact (compare hf he (reflTransGen_swap.mp v)).symm
  · exact compare he hf (reflTransGen_swap.mp v)

theorem mersenne_dvd_iff (t a : ℕ) : mersenne t ∣ mersenne a ↔ t ∣ a := by
  rw [←Nat.gcd_eq_left_iff_dvd,←Nat.gcd_eq_left_iff_dvd (m:=t)]
  change (2^t-1).gcd (2^a-1) = 2^t-1 ↔ _
  rw [Nat.pow_sub_one_gcd_pow_sub_one]
  exact strictMono_mersenne.injective.eq_iff

/-- All branches that reach an odd-exponent Mersenne prime dividing the
Mersenne number at the binary exponent. There is no assumed multiplicity
bound on labels or on the number of descendants of any root. -/
theorem antichain_bound {a c : ℕ} {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (edges : ∀ e∈A, Edge S e.1 e.2)
    (anti : ∀ e∈A, ∀ f∈A, e≠f → ¬ReflTransGen (Edge S) e.2 f.1)
    (leaves : ∀ e∈A, ∃ t : ℕ, t≠2 ∧ mersenne t∈S ∧
      mersenne t ∣ mersenne a ∧ ReflTransGen (Edge S) e.2 (mersenne t)) :
    A.card ≤ max 1 (cardFactors c) := by
  classical
  have lo (q : ℕ) (hq : q∈S) : 2<q := by
    have p := (hs q hq).1
    refine lt_of_le_of_ne p.two_le ?_
    rintro rfl
    exact (hs 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have parents : Relator.RightUnique (Function.swap (Edge S)) := by
    intro z x y zx zy
    exact unique_parent (mul_ne_zero (by positivity) hc.pos.ne') lo hs bal zx.2.1 zx.1 zy.1 zx.2.2 zy.2.2
  let t (e : ℕ×ℕ) := if he : e∈A then (leaves e he).choose else 1
  have spec (e : ℕ×ℕ) (he : e∈A) : t e≠2 ∧ mersenne (t e)∈S ∧
      mersenne (t e)∣mersenne a ∧ ReflTransGen (Edge S) e.2 (mersenne (t e)) := by
    simpa only [t,dif_pos he] using (leaves e he).choose_spec
  have inj : Set.InjOn t (↑A : Set (ℕ×ℕ)) := by
    intro e he f hf eq
    apply disjoint_descendants parents edges anti he hf (spec e he).2.2.2
    rw [eq]
    exact (spec f hf).2.2.2
  have count := OddBlocks.bounded_prime_labels (t:=1) A t ha hc (fun e he => by
    obtain ⟨two,inS,dvd,_⟩ := spec e he
    have pr := ((hs _ inS).1).of_mersenne
    exact ⟨pr,pr.odd_of_ne_two two,(mersenne_dvd_iff ..).mp dvd⟩) (fun q => by
    apply Finset.card_le_one.mpr
    intro e ee f ff
    exact inj (mem_filter.mp ee).1 (mem_filter.mp ff).1 ((mem_filter.mp ee).2.trans (mem_filter.mp ff).2.symm)) hs bal
  simpa using count

/-- The prime 3 can label only one branch of an antichain. This also
covers even exponents, when 3 itself divides the Mersenne number. -/
theorem including_three {a c : ℕ} {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (edges : ∀ e∈A, Edge S e.1 e.2)
    (anti : ∀ e∈A, ∀ f∈A, e≠f → ¬ReflTransGen (Edge S) e.2 f.1)
    (leaves : ∀ e∈A, ∃ t : ℕ, mersenne t∈S ∧
      mersenne t ∣ mersenne a ∧ ReflTransGen (Edge S) e.2 (mersenne t)) :
    A.card ≤ max 1 (cardFactors c) + (if Even a then 1 else 0) := by
  classical
  let T := A.filter (fun e => Even a ∧ ReflTransGen (Edge S) e.2 3)
  have sub : T⊆A := filter_subset .. 
  have lo (q : ℕ) (hq : q∈S) : 2<q := by
    apply lt_of_le_of_ne (hs q hq).1.two_le
    rintro rfl
    exact (hs 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have parents : Relator.RightUnique (Function.swap (Edge S)) := by
    intro z x y zx zy
    exact unique_parent (mul_ne_zero (by positivity) hc.pos.ne') lo hs bal zx.2.1 zx.1 zy.1 zx.2.2 zy.2.2
  have cap : T.card ≤ if Even a then 1 else 0 := by
    split_ifs with even
    · apply Finset.card_le_one.mpr
      intro e he f hf
      exact disjoint_descendants parents edges anti (sub he) (sub hf) (mem_filter.mp he).2.2 (mem_filter.mp hf).2.2
    · simp [T,even]
  have un := antichain_bound (A:=A \ T) ha hc hs bal (fun e he=>edges e (mem_sdiff.mp he).1)
    (fun e he f hf => anti e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1) (fun e he => by
      obtain ⟨t,ins,dvd,w⟩ := leaves e (mem_sdiff.mp he).1
      refine ⟨t,?_,ins,dvd,w⟩
      rintro rfl
      exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,
        even_iff_two_dvd.mpr ((mersenne_dvd_iff ..).mp dvd),w⟩))
  have sz := Finset.card_sdiff_add_card_eq_card sub
  omega

end MersenneTerminals
#print axioms MersenneTerminals.disjoint_descendants
#print axioms MersenneTerminals.antichain_bound
#print axioms MersenneTerminals.including_three
