import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
import Mathlib

/-! A second divisor of the least binary source forces an odd-core cost. -/
namespace MersenneTerminals
open Finset

theorem core_or_support {a c p : ℕ} {S : Finset ℕ} (pp : p.Prime) (p2 : p≠2)
    (hs : ∀ q∈S, q.Prime ∧ ¬q∣2^a*c)
    (d : p∣(2*(2^a*c))*(∏ q∈S,q)) : p∣c ∨ p∈S := by
  have miss : ¬p∣2 := fun dv=>p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv)
  rcases pp.dvd_mul.mp d with d|d
  · rcases pp.dvd_mul.mp ((pp.dvd_mul.mp d).resolve_left miss) with dy|core
    · exact (miss (pp.dvd_of_dvd_pow dy)).elim
    · exact .inl core
  · obtain ⟨q,hq,dv⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
    exact .inr (((Nat.prime_dvd_prime_iff_eq pp (hs q hq).1).mp dv).symm ▸ hq)

/-- Two different primes forced by a source and sharing an immediate
odd child force one of the two source primes or two child occurrences
into the fixed core. It is valid for arbitrary positive source and for
simple support using the completed balance. -/
theorem shared_child_charge {a c p q r u : ℕ} {S : Finset ℕ}
    (hc : 0<c) (hs : ∀ z∈S, z.Prime ∧ ¬z∣2^a*c)
    (balance : u*(∏ z∈S,(1+z))=(2*(2^a*c))*(∏ z∈S,z))
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (p2 : p≠2) (q2 : q≠2) (r2 : r≠2)
    (ne : p≠q) (pu : p∣u) (qu : q∣u) (rp : r∣1+p) (rq : r∣1+q) :
    p∣c ∨ q∣c ∨ r^2∣c := by
  classical
  have give (x : ℕ) (px : x.Prime) (x2 : x≠2) (xu : x∣u) : x∣c ∨ x∈S := by
    apply core_or_support px x2 hs
    rw [←balance]
    exact dvd_mul_of_dvd_left xu _
  rcases give p pp p2 pu with core|ps
  · exact .inl core
  rcases give q pq q2 qu with core|qs
  · exact .inr (.inl core)
  right; right
  have prod : (∏ z∈S,(1+z))∣(2*(2^a*c))*(∏ z∈S,z) := by rw [←balance]; exact dvd_mul_left _ _
  have cap := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget
    (show 2*(2^a*c)≠0 by have := hc.ne'; positivity) (fun z h=>(hs z h).1)
    (d:=fun z=>1+z) (fun _ _=>by omega) prod pr
  have lower : 2 ≤ (S.filter (fun z=> r∣1+z)).card := by
    apply Finset.one_lt_card.mpr
    exact ⟨p,mem_filter.mpr ⟨ps,rp⟩,q,mem_filter.mpr ⟨qs,rq⟩,ne⟩
  have dy : ¬r ∣ 2^(a+1) := fun h => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))
  rw [show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ]; ring,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd dy, zero_add] at cap
  apply (pr.pow_dvd_iff_le_factorization hc.ne').mpr
  by_cases ins : r∈S
  · have ncore : ¬r∣c := (fun h => (hs r ins).2 (dvd_mul_of_dvd_right h _))
    rw [if_pos ins,Nat.factorization_eq_zero_of_not_dvd ncore] at cap
    omega
  · rw [if_neg ins] at cap
    omega

private theorem companion_prime : Nat.Prime 25781083 := by
  apply lucas_primality 25781083 (5 : ZMod 25781083) (by reduce_mod_char)
  intro q hq div
  rw [show (25781083-1 : ℕ)=2*(3*(37*116131)) by decide] at div
  have factors := hq.dvd_mul.mp div
  have rest (h : q∣3*(37*116131)) : q=3 ∨ q=37 ∨ q=116131 := by
    rcases hq.dvd_mul.mp h with d|d
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp d)
    rcases hq.dvd_mul.mp d with d|d
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 37)).mp d))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 116131)).mp d))
  rcases factors with d|d
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d
    reduce_mod_char; decide
  · rcases rest d with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem minimal_seed {a : ℕ} (seed : 1777∣2^a+1) : 2^37+1 ∣ 2^a+1 := by
  have o : orderOf (2 : ZMod 1777)=74 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0<74) (by decide)
    intro q hq div
    rw [show (74:ℕ)=2*37 by decide] at div
    rcases hq.dvd_mul.mp div with d|d
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 37)).mp d
      decide
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) 1777).mpr seed
  push_cast at z
  have neg := eq_neg_of_add_eq_zero_left z
  have twice : 74∣2*a := by
    rw [←o]
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,neg]
    norm_num
  have diff : ¬74∣a := by
    intro h
    rw [←o] at h
    exact (by decide : (-1:ZMod 1777)≠1) (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨j,eq⟩ : 37∣a := by omega
  have oj : Odd j := by
    obtain h|h := Nat.even_or_odd j
    · obtain ⟨x,hx⟩ := h
      exact (diff ⟨x,by omega⟩).elim
    · exact h
  rw [eq,pow_mul]
  simpa only [one_pow] using oj.nat_add_dvd_pow_add_pow ((2:ℕ)^37) 1

/-- Though the three-node fork in escaped_example is completely free of
minus-layer witnesses, every actual completion supplying its root has
the companion 25781083 in the same binary source. Its shift and 1777's
both contain 7, giving an explicit obstruction for the fixed core. -/
theorem escaped_core_obstruction {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hs : ∀ z∈S, z.Prime ∧ ¬z∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ z∈S,(1+z))=(2*(2^a*c))*(∏ z∈S,z))
    (seed : 1777∣2^a+1) : 1777∣c ∨ 25781083∣c ∨ 49∣c := by
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
  have companion := (by decide : 25781083∣2^37+1).trans (minimal_seed seed)
  exact shared_child_charge (p:=1777) (q:=25781083) (r:=7) hc.pos hs bal
    (by norm_num1) companion_prime (by decide) (by decide) (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_left (by simpa [Nat.add_comm] using seed) _)
    (dvd_mul_of_dvd_left (by simpa [Nat.add_comm] using companion) _) (by decide) (by decide)

theorem pay_power {a c r k : ℕ} {S : Finset ℕ}
    (hc : 0<c) (hs : ∀ z∈S, z.Prime ∧ ¬z∣2^a*c) (pr : r.Prime) (odd : r≠2) (hk : 2≤k)
    (d : r^k∣(2*(2^a*c))*(∏ z∈S,z)) : r^k∣c := by
  classical
  have prodpos : (∏ z∈S,z)≠0 := Finset.prod_ne_zero_iff.mpr (fun z hz=>(hs z hz).1.ne_zero)
  have pos : 2*(2^a*c)≠0 := by have := hc.ne'; positivity
  have budget := (pr.pow_dvd_iff_le_factorization (mul_ne_zero pos prodpos)).mp d
  have value : (∏ z∈S,z).factorization r = if r∈S then 1 else 0 := by
    rw [Nat.factorization_prod (fun z hz=>(hs z hz).1.ne_zero),Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun z hz=>by rw [(hs z hz).1.factorization,Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S r _
  have dy : ¬r∣2^(a+1) := fun h=>odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))
  rw [Nat.factorization_mul pos prodpos,Finsupp.add_apply,value,
    show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ]; ring,
    Nat.factorization_mul (by positivity) hc.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd dy,zero_add] at budget
  apply (pr.pow_dvd_iff_le_factorization hc.ne').mpr
  by_cases ins : r∈S
  · have no : ¬ r∣c := fun h=>(hs r ins).2 (dvd_mul_of_dvd_right h _)
    rw [Nat.factorization_eq_zero_of_not_dvd no,if_pos ins] at budget
    omega
  · simpa [ins] using budget

set_option maxHeartbeats 1800000 in
/-- A quantitative full-balance obstruction for the supposedly free local
tree. The least seed forces a second root and its further descendant.
Unless either is absorbed by the odd core, the latter shift forces
3^4·17^2 into that core. Together with the 7^2 fork charge (or the root
1777 itself), this gives a uniform explicit lower bound for c. -/
theorem escaped_core_floor {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hs : ∀ z∈S, z.Prime ∧ ¬z∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ z∈S,(1+z))=(2*(2^a*c))*(∏ z∈S,z))
    (seed : 1777∣2^a+1) : 1147041 ≤ c := by
  have fork := escaped_core_obstruction ha hc hs bal seed
  let u := ∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p)
  let shifts := ∏ z∈S,(1+z)
  let payout := (2*(2^a*c))*(∏ z∈S,z)
  have low (m : ℕ) (d : m∣c) : m≤c := Nat.le_of_dvd hc.pos d
  have accounting : u*shifts=payout := bal
  have nudge (m : ℕ) (d : m∣u) : m∣payout := accounting ▸ dvd_mul_of_dvd_left d shifts
  have raise (m : ℕ) (d : m∣shifts) : m∣payout := accounting ▸ dvd_mul_of_dvd_right d u
  have source : 2^37+1∣u := by
    dsimp [u]
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc]
    have raw := minimal_seed seed
    exact Nat.dvd_trans raw (Nat.dvd_mul_right _ _)
  have qin := core_or_support (a:=a) companion_prime (by decide) hs
    (nudge 25781083 ((by decide : 25781083∣2^37+1).trans source))
  rcases qin with qpaid|qS
  · have := low _ qpaid
    omega
  have sdiv : 920753∣shifts := (by decide : 920753∣1+25781083).trans
    (Finset.dvd_prod_of_mem (fun z:ℕ=>1+z) qS)
  have sin := core_or_support (a:=a) (by norm_num1 : Nat.Prime 920753) (by decide) hs (raise 920753 sdiv)
  have disj : 1777∣c ∨ 49∣c := by
    rcases fork with paid|large|paid
    · exact .inl paid
    · exact False.elim ((hs _ qS).2 (dvd_mul_of_dvd_right large _))
    · exact .inr paid
  rcases sin with mid|sS
  · rcases disj with pcore|child
    · have lim := low _ ((by decide : Nat.Coprime 920753 1777).mul_dvd_of_dvd_of_dvd mid pcore)
      omega
    · have lim := low _ ((by decide : Nat.Coprime 920753 49).mul_dvd_of_dvd_of_dvd mid child)
      omega
  have shiftdiv := Finset.dvd_prod_of_mem (fun z:ℕ=>1+z) sS
  have e3 : 3∣u := (by decide : 3∣2^37+1).trans source
  have v3 : 3^4∣c := pay_power hc.pos hs (by decide) (by decide) (by decide)
    (show 3^4∣payout from accounting ▸ (show 3*27∣u*shifts from Nat.mul_dvd_mul e3 ((by decide : 27∣1+920753).trans shiftdiv)))
  have v17 : 17^2∣c := pay_power hc.pos hs (by decide) (by decide) (by decide)
    (raise (17^2) ((by decide : 17^2∣1+920753).trans shiftdiv))
  have both : 23409∣c := (by decide : Nat.Coprime 81 289).mul_dvd_of_dvd_of_dvd v3 v17
  rcases disj with pcore|child
  · have lim := low _ ((by decide : Nat.Coprime 23409 1777).mul_dvd_of_dvd_of_dvd both pcore)
    omega
  · exact low _ ((by decide : Nat.Coprime 23409 49).mul_dvd_of_dvd_of_dvd both child)

end MersenneTerminals
#print axioms MersenneTerminals.shared_child_charge
#print axioms MersenneTerminals.escaped_core_obstruction
#print axioms MersenneTerminals.escaped_core_floor
