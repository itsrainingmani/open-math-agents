import ForkForest
import CompanionCharge

/-! The vertices common to distinct complete seed-root trees have a fixed-core size cutoff. -/
namespace CrossRoots
open Finset Relation MinimalSeed
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

private abbrev Edge (S : Finset ℕ) (x y : ℕ) := x∈S ∧ y∈S ∧ y∣1+x

private theorem falls {x y : ℕ} (px : x.Prime) (ox : 2<x) (py : y.Prime) (oy : 2<y)
    (dv : y∣x+1) : y≤x := by
  have le := Nat.le_of_dvd (Nat.succ_pos x) dv
  obtain ⟨u,hu⟩ := px.odd_of_ne_two ox.ne'
  obtain ⟨v,hv⟩ := py.odd_of_ne_two oy.ne'
  omega

private theorem desc_spec {p z : ℕ} (pp : p.Prime) (po : 2<p) (path : Descends p z) :
    z.Prime ∧ 2<z ∧ z≤p := by
  induction path with
  | refl => exact ⟨pp,po,le_rfl⟩
  | @tail x y _ ed ih =>
    exact ⟨ed.1,ed.2.1,(falls ih.1 ih.2.1 ed.1 ed.2.1 ed.2.2).trans ih.2.2⟩

private theorem seed_in_source {a c p : ℕ} (ha : 0<a) (hc : Odd c) (seed : p∣2^a+1) :
    p∣∏ x∈(2^a*c).primeFactors,(1+x^(2^a*c).factorization x) := by
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc]
  exact dvd_mul_of_dvd_left seed _

private theorem seed_prime {a p : ℕ} (ha : 0<a) (hp : p∈(2^a+1).primeFactors) :
    p.Prime ∧ 2<p ∧ p∣2^a+1 := by
  have dv := Nat.dvd_of_mem_primeFactors hp
  have ph := Nat.prime_of_mem_primeFactors hp
  have odd := ((Even.pow_of_ne_zero (by decide : Even (2:ℕ)) ha.ne').add_one).of_dvd_nat dv
  exact ⟨ph,lt_of_le_of_ne ph.two_le (by rintro rfl; exact (by decide : ¬Odd (2:ℕ)) odd),dv⟩

private theorem high_supported {c a p z : ℕ} {S : Finset ℕ}
    (hc : Odd c) (full : Completed c a S) (pp : p.Prime) (po : 2<p)
    (start : c<p → p∈S) (path : Descends p z) (big : c<z) :
    p∈S ∧ z∈S ∧ ReflTransGen (Edge S) p z := by
  induction path with
  | refl => exact ⟨start big,start big,.refl⟩
  | @tail x y hx ed ih =>
    have ps := desc_spec pp po hx
    have le := falls ps.1 ps.2.1 ed.1 ed.2.1 ed.2.2
    obtain ⟨pS,xS,w⟩ := ih (big.trans_le le)
    have next := (show y∣1+x by simpa only [Nat.add_comm 1] using ed.2.2).trans
      (Finset.dvd_prod_of_mem (fun t:ℕ=>1+t) xS)
    have pay : y∣(2*(2^a*c))*(∏ t∈S,t) := by rw [←full.2]; exact dvd_mul_of_dvd_right next _
    have inS := (MersenneTerminals.core_or_support ed.1 ed.2.1.ne' full.1 pay).resolve_left
      (fun d=>big.not_ge (Nat.le_of_dvd hc.pos d))
    exact ⟨pS,inS,w.tail ⟨xS,inS,by simpa only [Nat.add_comm 1] using ed.2.2⟩⟩

/-- Above the fixed odd core all the vertices of both descending paths
are in the simple support. Deterministic reverse paths and the absence
of a support predecessor for a binary root force both roots to agree. -/
theorem common_is_small {c a p q z : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (full : Completed c a S)
    (pseed : p∈(2^a+1).primeFactors) (qseed : q∈(2^a+1).primeFactors) (different : p≠q)
    (pw : Descends p z) (qw : Descends q z) : z≤c := by
  by_contra! big
  have lo (x : ℕ) (hx : x∈S) : 2<x := by
    apply lt_of_le_of_ne (full.1 x hx).1.two_le
    rintro rfl
    exact (full.1 2 hx).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have parents : Relator.RightUnique (Function.swap (Edge S)) := by
    intro r x y ea eb
    exact unique_parent (mul_ne_zero (by positivity) hc.pos.ne') lo full.1 full.2 ea.2.1 ea.1 eb.1 ea.2.2 eb.2.2
  have lift (x : ℕ) (xs : x∈(2^a+1).primeFactors) (w : Descends x z) :
      x∈S ∧ z∈S ∧ ReflTransGen (Edge S) x z := by
    obtain ⟨xp,xo,xd⟩ := seed_prime ha xs
    apply high_supported hc full xp xo _ w big
    intro xbig
    have d := seed_in_source ha hc xd
    have pay : x∣(2*(2^a*c))*(∏ t∈S,t) := by rw [←full.2]; exact dvd_mul_of_dvd_left d _
    exact (MersenneTerminals.core_or_support xp xo.ne' full.1 pay).resolve_left
      (fun v=>xbig.not_ge (Nat.le_of_dvd hc.pos v))
  have no_parent {x y : ℕ} (xs : x∈(2^a+1).primeFactors) (e : Edge S y x) : False := by
    obtain ⟨xp,xo,xd⟩ := seed_prime ha xs
    have dues := Nat.mul_dvd_mul (seed_in_source ha hc xd) (e.2.2.trans (Finset.dvd_prod_of_mem (fun t:ℕ=>1+t) e.1))
    rw [full.2,←sq] at dues
    have raw := MersenneTerminals.pay_power hc.pos full.1 xp xo.ne' (by decide : 2≤2) dues
    exact (full.1 x e.2.1).2 (dvd_mul_of_dvd_right ((dvd_pow_self x (by decide : 2≠0)).trans raw) _)
  have pz := lift p pseed pw
  have qz := lift q qseed qw
  rcases ReflTransGen.total_of_right_unique parents (reflTransGen_swap.mpr pz.2.2)
      (reflTransGen_swap.mpr qz.2.2) with one|two
  · rcases (reflTransGen_swap.mp one).cases_tail with eq|⟨_,_,edge⟩
    · exact different eq
    · exact no_parent pseed edge
  · rcases (reflTransGen_swap.mp two).cases_tail with eq|⟨_,_,edge⟩
    · exact different eq.symm
    · exact no_parent qseed edge

open scoped Classical in
/-- Every binary root whose unrestricted tree meets *any* other binary
root's tree is counted. The bound is the number of odd primes ≤c plus
the remaining core-factor budget. There is no degree bound on the graph
of intersecting trees and no hypothesis on the number of companions. -/
theorem cross_root_count {a c : ℕ} {S W : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (full : Completed c a S) (roots : W⊆(2^a+1).primeFactors)
    (meet : ∀ p∈W, ∃ q∈(2^a+1).primeFactors, p≠q ∧ ∃ z : ℕ, Descends p z ∧ Descends q z) :
    W.card ≤ ((Finset.Icc 3 c).filter Nat.Prime).card +
      (c/c.gcd (coreSum c)).primeFactorsList.length := by
  classical
  obtain ⟨K,_,cap,cover⟩ := collision_cover (N:=1) (X:=2^a+1) hc ha (by simp) full
  let T := W \ K
  let L := (Finset.Icc 3 c).filter Nat.Prime
  have witness (p : ℕ) (hp : p∈W) : ∃ z∈L, Descends p z := by
    obtain ⟨q,qs,ne,z,pz,qz⟩ := meet p hp
    obtain ⟨pp,po,_⟩ := seed_prime ha (roots hp)
    have prop := desc_spec pp po pz
    have cutoff := common_is_small ha hc full (roots hp) qs ne pz qz
    exact ⟨z,mem_filter.mpr ⟨mem_Icc.mpr ⟨prop.2.1,cutoff⟩,prop.1⟩,pz⟩
  let f (p : ℕ) := if h:p∈W then (witness p h).choose else 0
  have spec (p : ℕ) (hp : p∈W) : f p∈L ∧ Descends p (f p) := by
    simpa only [f,dif_pos hp] using (witness p hp).choose_spec
  have count : T.card ≤ L.card := by
    apply Finset.card_le_card_of_injOn f (fun p hp=>(spec p (mem_sdiff.mp hp).1).1)
    intro p hp q hq eq
    obtain ⟨pw,pout⟩ := mem_sdiff.mp hp
    obtain ⟨qw,qout⟩ := mem_sdiff.mp hq
    by_contra ne
    have intersects : ∃ z : ℕ, Descends p z ∧ Descends q z := ⟨f p,(spec p pw).2,eq ▸ (spec q qw).2⟩
    exact (cover p (roots pw) q (roots qw) ne intersects).elim pout qout
  have up := Finset.card_le_card_sdiff_add_card (s:=W) (t:=K)
  simpa [T,L] using up.trans (Nat.add_le_add count cap)

end CrossRoots
#print axioms CrossRoots.common_is_small
#print axioms CrossRoots.cross_root_count
