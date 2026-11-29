import MinusLayers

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
    by_cases zero : (kids p).card=0 <;> simp [cap,zero] <;> omega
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
#print axioms MersenneTerminals.nested_minus_layers
