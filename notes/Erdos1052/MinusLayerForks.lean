import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
import PrimeLabelMultiplicity
import ForkRoutes
import Mathlib.NumberTheory.LucasLehmer


/-!
# Fixed-core charges from divisors of 2^a−1 inside fork branches

For each odd divisor d of the binary exponent a, at most k distinct
support primes z can have z ∣ 2^d−1 and 2^d−1 ≤ z^k. Combining this
with the fixed-core divisor bound gives a supply of distinct vertices
of cardinality at most k max(2^Ω(c), 2Ω(c)+2). Incomparable branches
that reach any of the vertices use distinct members of this supply.
A nested chain uses distinct members if its larger sibling subtrees
meet the supply. A path that leaves the simple support spends an
additional prime occurrence in the odd core. All bounds are independent
of a, the support, and the sizes of its primes.

The last two theorems certify an internal charge missed by Mersenne
terminals alone, and a local pure fork that escapes every minus layer.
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

/-- This estimate works on any finite collection of primes, including
primes outside the simple support of a completion. -/
theorem raw_slots_bound (a k : ℕ) (S : Finset ℕ) (pr : ∀ q∈S, q.Prime) :
    (minusSlots S a k).card ≤ (ordCompl[2] a).divisors.card*k := by
  let L := (ordCompl[2] a).divisors
  let D := fun d : ℕ => S.filter (fun q => q∣mersenne d ∧ mersenne d≤q^k)
  have bound (d : ℕ) (hd : d∈L) : (D d).card≤k := by
    have dp := Nat.pos_of_mem_divisors hd
    apply large_factors (mersenne_pos.mpr dp)
    intro q hq
    obtain ⟨inS,div,size⟩ := mem_filter.mp hq
    exact ⟨pr q inS,div,size⟩
  calc (minusSlots S a k).card ≤ ∑ d∈L,(D d).card := card_biUnion_le
       _ ≤ ∑ _∈L,k := sum_le_sum bound
       _ = _ := by simp [L]

theorem slots_bound {a c k : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) :
    (minusSlots S a k).card ≤ max (2^cardFactors c) (2*cardFactors c+2)*k := by
  exact (raw_slots_bound a k S (fun q h=>(hs q h).1)).trans
    (Nat.mul_le_mul_right k (OddBlocks.fixed_core_order_max ha hc hs bal))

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

namespace MersenneTerminals
open Finset ArithmeticFunction Relation
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
open scoped Classical

def reachesSlots (S U : Finset ℕ) (p : ℕ) : Prop :=
  ∃ z∈U, ReflTransGen (Edge S) p z

/-- No antichain assumption. For each fork counted here, both the
smaller child and some larger sibling have a support path to a witness.
These forks, together with the roots that can reach witnesses, consume
at most one unit each from the entire supply of witness vertices. -/
theorem nested_of_slots {S U : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (parents : Relator.RightUnique (Function.swap (Edge S)))
    (marks : ∀ e∈A, Edge S e.1 e.2 ∧ reachesSlots S U e.2 ∧
      ∃ s : ℕ, Edge S e.1 s ∧ e.2<s ∧ reachesSlots S U s) :
    A.card + ((S.filter (reachesSlots S U)).filter (fun r=>¬∃ p∈S,r∣1+p)).card ≤ U.card := by
  classical
  let B := S.filter (reachesSlots S U)
  let kids := fun p : ℕ => B.filter (fun r => r ∣ 1+p)
  let smaller := fun p : ℕ => (kids p).filter (fun r => ∃ s ∈ kids p, r<s)
  let live := B.filter (fun p => (kids p).card≠0)
  let leaf := B.filter (fun p => (kids p).card=0)
  let roots := B.filter (fun r => ¬∃ p∈S, r ∣ 1+p)
  have bS : B⊆S := filter_subset _ _
  have prev {p r : ℕ} (ed : Edge S p r) (h : reachesSlots S U r) : reachesSlots S U p := by
    obtain ⟨z,hz,walk⟩ := h
    exact ⟨z,hz,walk.head ed⟩
  have leafU : leaf⊆U := by
    intro p hp
    obtain ⟨pb,zero⟩ := mem_filter.mp hp
    obtain ⟨z,hz,walk⟩ := (mem_filter.mp pb).2
    rcases walk.cases_head with eq|⟨r,e,rest⟩
    · exact eq ▸ hz
    · have rb : r∈B := mem_filter.mpr ⟨e.2.1,z,hz,rest⟩
      have pos := card_pos.mpr (show (kids p).Nonempty from ⟨r,mem_filter.mpr ⟨rb,e.2.2⟩⟩)
      omega
  have dis : (B : Set ℕ).PairwiseDisjoint kids := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro r hr hs
    obtain ⟨rb,rp⟩ := mem_filter.mp hr
    obtain ⟨_,rq⟩ := mem_filter.mp hs
    exact ne (parents (show Edge S p r from ⟨bS hp,bS rb,rp⟩)
      (show Edge S q r from ⟨bS hq,bS rb,rq⟩))
  have covered : B.biUnion kids ⊆ B \ roots := by
    intro r hr
    obtain ⟨p,hp,hp'⟩ := mem_biUnion.mp hr
    obtain ⟨rb,rp⟩ := mem_filter.mp hp'
    exact mem_sdiff.mpr ⟨rb,fun h => (mem_filter.mp h).2 ⟨p,bS hp,rp⟩⟩
  have rootB : roots⊆B := filter_subset _ _
  have count : (∑ p∈B,(kids p).card) + roots.card ≤ B.card := by
    rw [←card_biUnion dis]
    have size := card_le_card covered
    have total := card_sdiff_add_card_eq_card rootB
    omega
  have contain : A ⊆ B.biUnion (fun p => (smaller p).image (Prod.mk p)) := by
    rintro ⟨p,q⟩ h
    obtain ⟨pq,qslot,s,ps,qs,sslot⟩ := marks ⟨p,q⟩ h
    have pb : p∈B := mem_filter.mpr ⟨pq.1,prev pq qslot⟩
    have qk : q∈kids p := mem_filter.mpr ⟨mem_filter.mpr ⟨pq.2.1,qslot⟩,pq.2.2⟩
    have sk : s∈kids p := mem_filter.mpr ⟨mem_filter.mpr ⟨ps.2.1,sslot⟩,ps.2.2⟩
    exact mem_biUnion.mpr ⟨p,pb,mem_image.mpr ⟨q,mem_filter.mpr ⟨qk,s,sk,qs⟩,rfl⟩⟩
  have number := card_le_card contain
  rw [fibre_card] at number
  have leftover : (∑ p∈B,(smaller p).card) + live.card = ∑ p∈B,(kids p).card := by
    have nz : live.card = ∑ p∈B, if (kids p).card≠0 then 1 else 0 := by
      rw [←sum_filter]
      simp [live]
    rw [nz,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have cap : (smaller p).card=(kids p).card-1 := lesser_card (kids p)
    by_cases zero : (kids p).card=0 <;> simp [cap, zero]
    all_goals omega
  have partition : live.card + leaf.card = B.card := by
    simpa [live,leaf] using card_filter_add_card_filter_not (s:=B) (p:=fun p => (kids p).card≠0)
  have paid := card_le_card leafU
  change A.card+roots.card≤U.card
  omega

theorem nested_minus_layers {a c k : ℕ} {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (marks : ∀ e∈A, Edge S e.1 e.2 ∧ reachesSlots S (minusSlots S a k) e.2 ∧
      ∃ s : ℕ, Edge S e.1 s ∧ e.2<s ∧ reachesSlots S (minusSlots S a k) s) :
    A.card + ((S.filter (reachesSlots S (minusSlots S a k))).filter (fun r=>¬∃ p∈S,r∣1+p)).card ≤
      max (2^cardFactors c) (2*cardFactors c+2)*k := by
  have lo (q : ℕ) (hq : q∈S) : 2<q := by
    apply lt_of_le_of_ne (hs q hq).1.two_le
    rintro rfl
    exact (hs 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have parents : Relator.RightUnique (Function.swap (Edge S)) := by
    intro z x y zx zy
    exact unique_parent (mul_ne_zero (by positivity) hc.pos.ne') lo hs bal zx.2.1 zx.1 zy.1 zx.2.2 zy.2.2
  exact (nested_of_slots parents marks).trans (slots_bound ha hc hs bal)

end MersenneTerminals

namespace MersenneTerminals
open Finset ArithmeticFunction Relation

/-- Only the larger sibling's side branch needs a qualifying minus-layer
vertex. Nothing is required of the smaller child or the continuation
along the chain. -/
theorem chain_minus_layers {a c k : ℕ} {S : Finset ℕ} {l : List (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (edges : ∀ e∈l, Edge S e.1 e.2)
    (chain : l.IsChain (fun e f => ReflTransGen (Edge S) e.2 f.1 ∧ f.2^2≤e.2))
    (witness : ∀ e∈l, ∃ s : ℕ, Edge S e.1 s ∧ e.2<s ∧
      ∃ z∈minusSlots S a k, ReflTransGen (Edge S) s z) :
    l.length ≤ max (2^cardFactors c) (2*cardFactors c+2)*k := by
  let K := ∏ p∈c.primeFactors,(1+p^c.factorization p)
  have key := bal
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at key
  have normalized : (2^a+1)*K*(∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p) := by
    simpa [K,Nat.add_comm 1] using key
  have nz : K≠0 := Finset.prod_ne_zero_iff.mpr (fun p _=>by omega)
  exact (ForkRoutes.nested_side_hits ha hc nz hs normalized edges chain witness).trans
    (slots_bound ha hc hs bal)

/-- Every odd prime on the larger sibling's unrestricted arithmetic descent
is admissible as a witness, including primes outside S. If a witnessing
path exits S, the first exit debits an actual factor of c. -/
theorem arithmetic_chain_minus_layers {a c k : ℕ} {S : Finset ℕ} {l : List (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (edges : ∀ e∈l, Edge S e.1 e.2)
    (chain : l.IsChain (fun e f => ReflTransGen (Edge S) e.2 f.1 ∧ f.2^2≤e.2))
    (witness : ∀ e∈l, ∃ s : ℕ, Edge S e.1 s ∧ e.2<s ∧
      ∃ z∈minusSlots (mersenne a).primeFactors a k, ForkRoutes.Descent s z) :
    l.length ≤ max (2^cardFactors c) (2*cardFactors c+2)*k + cardFactors c := by
  let K := ∏ p∈c.primeFactors,(1+p^c.factorization p)
  have key := bal
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at key
  have normalized : (2^a+1)*K*(∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p) := by
    simpa [K,Nat.add_comm 1] using key
  have nz : K≠0 := Finset.prod_ne_zero_iff.mpr (fun p _=>by omega)
  have count := ForkRoutes.nested_arithmetic_side_hits ha hc nz hs normalized edges chain witness
  have left := (raw_slots_bound a k (mersenne a).primeFactors
      (fun q h=>Nat.prime_of_mem_primeFactors h)).trans
    (Nat.mul_le_mul_right k (OddBlocks.fixed_core_order_max ha hc hs bal))
  have right : (∑ q∈c.primeFactors,
      (c.factorization q-K.factorization q-(2^a+1).factorization q)) ≤ cardFactors c := by
    rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    exact Finset.sum_le_sum (fun q _=>by omega)
  exact count.trans (Nat.add_le_add left right)

end MersenneTerminals

namespace MersenneTerminals
open Finset

private theorem periodic {m a r : ℕ} (h : Nat.Coprime 2 m) (v : Nat.ModEq m (2^a) r) (j : ℕ) :
    Nat.ModEq m (2^(a+j*Nat.totient m)) r := by
  have cycle : Nat.ModEq m (2^(j*Nat.totient m)) 1 := by
    rw [Nat.mul_comm j,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient h).pow j
  rw [pow_add]
  simpa only [mul_one] using v.mul cycle

private theorem periodic_at {m a D r : ℕ} (v : Nat.ModEq m (2^a) r)
    (cyc : Nat.ModEq m (2^D) 1) (j : ℕ) : Nat.ModEq m (2^(a+D*j)) r := by
  rw [pow_add,pow_mul]
  simpa only [one_pow,mul_one] using v.mul (cyc.pow j)

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (primes : ∀ t ∈ factors, t.Prime) (hd : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons t ts ih =>
    obtain h | h := hq.dvd_mul.mp (show q ∣ t * ts.prod from hd)
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (primes t (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun z hz => primes z (by simp [hz])) h))

/-- Lucas' criterion with an explicit factor list for checking each exponent. -/
private theorem prime_cert (n : ℕ) (g : ZMod n) (factors : List ℕ)
    (fac : n-1 = factors.prod) (prime : ∀ t ∈ factors, t.Prime)
    (one : g^(n-1) = 1) (rest : ∀ t ∈ factors, g^((n-1)/t) ≠ 1) : n.Prime := by
  apply lucas_primality n g one
  intro q hq hd
  exact rest q (prime_mem_factors hq factors prime (fac ▸ hd))

private theorem prime_root : Nat.Prime 10011361 := by
  refine prime_cert 10011361 7 [2,2,2,2,2,3,5,20857] (by decide) ?_ (by reduce_mod_char) ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num1
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

/-- The clean smaller branch is 223→7. On an infinite progression of
binary sources it receives an internal minus-layer charge at d=37, k=5,
although its only Mersenne leaf, 7, never divides 2^a−1. -/
theorem internal_example (j : ℕ) :
    let p := 10011361
    let S : Finset ℕ := {10011361,223,7,22447,23,3,61,31}
    let m := p^2*223*7*22447*23*3*61*31
    let a := 30868360 + 152604843498809903520*j
    (∀ z∈S, z.Prime) ∧
    (p+1=2*223*22447 ∧ 223<22447 ∧ 223+1=2^5*7 ∧ 7+1=2^3) ∧
    p*(∏ z∈S,(1+z))=2^24*(∏ z∈S,z) ∧
    Nat.gcd (2^a+1) m=p ∧ ¬7∣mersenne a ∧ 223∈minusSlots S a 5 ∧
    223^4 < mersenne 37 ∧ 37∣a := by
  intro p S m a
  have e37 : 37∣a := by
    refine ⟨834280 + 4124455229697564960*j,?_⟩
    dsimp [a]
    ring
  have no3 : ¬3∣a := by
    dsimp only [a]; omega
  have split : 37∣ordCompl[2] a := by
    apply (show Nat.Coprime 37 2 by decide).pow_right (a.factorization 2) |>.dvd_of_dvd_mul_left
    rwa [Nat.ordProj_mul_ordCompl_eq_self]
  have apos : 0<a := by dsimp [a]; omega
  have c : Nat.ModEq m (2^30868360) 416875565377133670521426260 := by
    rw [show m=458234805284965157917740153 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    reduce_mod_char
  have cyc : Nat.ModEq m (2^152604843498809903520) 1 := by
    rw [show m=458234805284965157917740153 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    reduce_mod_char
  have step := periodic_at c cyc j
  refine ⟨?_,by decide,by decide,((step.add_right 1).gcd_eq).trans (by decide),?_,?_,by decide,e37⟩
  · intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_root | norm_num1
  · exact fun dv => no3 ((mersenne_dvd_iff 3 a).mp dv)
  · exact mem_biUnion.mpr ⟨37,Nat.mem_divisors.mpr ⟨split,(Nat.ordCompl_pos 2 apos.ne').ne'⟩,
      mem_filter.mpr ⟨by decide,by decide,by decide⟩⟩

/-- On infinitely many exponents the entire pure fork 1777→{7,127}
is coprime to 2^a−1. Thus none of its nodes can divide 2^d−1 for d|a,
however large the permitted power k becomes. -/
theorem escaped_example (j : ℕ) :
    let m := 1777^2*7*127
    let a := 37+j*Nat.totient m
    let S : Finset ℕ := {1777,7,127}
    (∀ z∈S,z.Prime) ∧
    (1777+1=2*7*127 ∧ 7<127 ∧ 7+1=2^3 ∧ 127+1=2^7) ∧
    1777*(∏ z∈S,(1+z))=2^11*(∏ z∈S,z) ∧
    Nat.gcd (2^a+1) m=1777 ∧ Nat.gcd (mersenne a) m=1 ∧
    ∀ (k : ℕ), minusSlots S a k=∅ := by
  intro m a S
  have base : Nat.ModEq m (2^37) 2692341584 := by decide
  have visit := periodic (by decide : Nat.Coprime 2 m) base j
  have away := Nat.ModEq.sub_right (show 1≤2^a from one_le_pow₀ (by decide))
    (show 1≤2692341584 by decide) visit
  have cop : Nat.gcd (mersenne a) m=1 := away.gcd_eq.trans (by decide)
  refine ⟨?_,by decide,by decide,(visit.add_right 1).gcd_eq.trans (by decide),cop,?_⟩
  · simp only [S, Finset.mem_insert,Finset.mem_singleton]
    rintro z (rfl|rfl|rfl) <;> norm_num1
  intro k
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨d,hd,inD⟩ := mem_biUnion.mp hz
  obtain ⟨inS,divide,_⟩ := mem_filter.mp inD
  have da : d∣a := (Nat.dvd_of_mem_divisors hd).trans (Nat.ordCompl_dvd a 2)
  have share := divide.trans ((mersenne_dvd_iff d a).mpr da)
  have lower : z∣m ∧ 1<z := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at inS
    rcases inS with rfl|rfl|rfl <;> decide
  have one := Nat.dvd_gcd share lower.1
  rw [cop] at one
  exact (Nat.not_dvd_of_pos_of_lt (by decide) lower.2) one

end MersenneTerminals

#print axioms MersenneTerminals.disjoint_descendants
#print axioms MersenneTerminals.antichain_bound
#print axioms MersenneTerminals.including_three
#print axioms MersenneTerminals.slots_bound
#print axioms MersenneTerminals.antichain_minus_layers
#print axioms MersenneTerminals.nested_minus_layers
#print axioms MersenneTerminals.chain_minus_layers
#print axioms MersenneTerminals.arithmetic_chain_minus_layers
#print axioms MersenneTerminals.internal_example
#print axioms MersenneTerminals.escaped_example
