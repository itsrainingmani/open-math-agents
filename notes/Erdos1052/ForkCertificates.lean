import notes.Erdos1052.CoprimeCore

/-!
# Binary roots and shared fork resources in Erdős 1052

These exact integer and finite-field certificates distinguish local fork trees
from full unitary-product balance. Two children can share a binary root, and two
disjoint trees can have roots with the same full order of 2. A different pair,
with roots 26161 and 8312046097, requires at least 23 units of binary excess in
any common seed. The last theorem transfers this cost to the fixed odd core.
The local examples do not assert the existence of a unitary-perfect completion.

The simultaneous-seed condition is the multiplicative order criterion studied
by Pieter Moree in On the divisors of a^k + b^k (1997).
-/

namespace UnitaryDyadic

/-- On a list of distinct odd primes, every single-prime improvement survives,
as well as the unit cost from every unordered pair. -/
theorem distinct_pure_costs (E : ℕ → ℕ)
    (mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d)
    (l : List ℕ) (hl : ∀ p ∈ l, p.Prime ∧ Odd p) (nd : l.Nodup) (d : ℕ) (hd : 0 < d) :
    E d + (l.map (fun p => E (d*p))).sum + l.length.choose 2 ≤
      E (d*l.prod) + l.length*E d := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hn, hn'⟩ := List.nodup_cons.mp nd
    obtain ⟨hp, hop⟩ := hl p List.mem_cons_self
    have ht : ∀ q ∈ l, q.Prime ∧ Odd q := fun q hq => hl q (List.mem_cons_of_mem p hq)
    have dif : ∀ q ∈ l, p ≠ q := fun q hq e => hn (e ▸ hq)
    have prev := ih ht hn'
    have first : ∀ x ∈ [p], x.Prime ∧ Odd x := by simpa using And.intro hp hop
    have cross : ∀ x ∈ [p], ∀ q ∈ l, x ≠ q := by simpa using dif
    have step := disjoint_rectangle E mixed [p] l first ht cross d hd
    simp only [List.prod_cons, List.prod_nil, mul_one, List.length_singleton, one_mul] at step
    rw [show d*p*l.prod = d*l.prod*p by ring] at step
    have idx : d*(p*l.prod) = d*l.prod*p := by ring
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.choose_succ_succ,
      Nat.choose_one_right, show Nat.succ 1 = 2 by decide, List.prod_cons, Nat.succ_mul, idx]
    omega

private theorem five_prime_symbolic (E : ℕ → ℕ)
    (mono : ∀ d m : ℕ, 0 < d → Odd m → E d ≤ E (d*m))
    (mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d)
    (c4 : E 4 = 1) (c12 : E 12 = 2) (c20 : E 20 = 3) (c68 : E 68 = 10)
    {r : ℕ} (pr : r.Prime) (hr : 109 < r) :
    23 ≤ E (4*(3*(5*(17*(109*r))))) := by
  let l : List ℕ := [3,5,17,109,r]
  have o := pr.odd_of_ne_two (by omega)
  have hl : ∀ p ∈ l, p.Prime ∧ Odd p := by
    intro p hp
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨pr, o⟩
  have nr3 : 3 ≠ r := by omega
  have nr5 : 5 ≠ r := by omega
  have nr17 : 17 ≠ r := by omega
  have nr109 : 109 ≠ r := by omega
  have nd : l.Nodup := by simp [l,nr3,nr5,nr17,nr109]
  have bound := distinct_pure_costs E mixed l hl nd 4 (by decide)
  have a109 := mono 4 109 (by decide) (by decide)
  have aR := mono 4 r (by decide) o
  simp only [l, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, List.prod_cons, List.prod_nil, Nat.mul_one, Nat.add_zero] at bound
  change E 4 + (E 12+(E 20+(E 68+(E (4*109)+E (4*r))))) + 10 ≤
      E (4*(3*(5*(17*(109*r))))) + 5*E 4 at bound
  clear mixed mono pr o hl nd
  omega

/-- The common half-period of the two local forks has five distinct odd prime factors. -/
theorem five_prime_budget (E : ℕ → ℕ)
    (mono : ∀ d m : ℕ, 0 < d → Odd m → E d ≤ E (d*m))
    (mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d)
    (c4 : E 4 = 1) (c12 : E 12 = 2) (c20 : E 20 = 3) (c68 : E 68 = 10)
    (big : (10186331 : ℕ).Prime) (k : ℕ) (hk : Odd k) :
    23 ≤ E (1132516280580*k) := by
  have h := five_prime_symbolic E mono mixed c4 c12 c20 c68 big (by decide)
  rw [show 4*(3*(5*(17*(109*10186331)))) = 1132516280580 by decide] at h
  exact h.trans (mono 1132516280580 k (by decide) hk)

end UnitaryDyadic


/- The half-period criterion below is the base-two case of Pieter Moree,
*On the divisors of a^k + b^k*, Proposition 2, Lemma 1 and Theorem 1.
We also test exclusions at the least exponent, including squared root moduli,
and give explicit compatible and incompatible successor trees. -/

namespace SeedCompatibility

/-- A prime sees a negative unit exactly at the strict half-period. -/
theorem prime_dvd_seed_iff (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a : ℕ) :
    p ∣ 2 ^ a + 1 ↔ orderOf (2 : ZMod p) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod p) ∣ a := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have he : (2 : ZMod p) = 0 := by linear_combination -h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have shift : p ∣ 2 ^ a + 1 ↔ (2 : ZMod p)^a = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact add_eq_zero_iff_eq_neg
  rw [shift, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, Nat.mul_comm 2 a, pow_mul]
  constructor
  · intro h
    simp [h, hne]
  · intro ⟨h,hn⟩
    exact (sq_eq_one_iff.mp h).resolve_left hn

/-- For a nonempty set of odd prime roots, half the joint period is the first
feasible binary seed exponent. It suffices to test the other moduli at this
single exponent, including all root squares when exact valuations are wanted. -/
theorem least_simultaneous_seed (R : Finset ℕ) (hR : R.Nonempty)
    (roots : ∀ p ∈ R, p.Prime ∧ p ≠ 2) (a : ℕ) (supply : ∀ p ∈ R, p ∣ 2^a+1) :
    let e := R.lcm (fun p => orderOf (2 : ZMod p)) / 2
    (∀ p ∈ R, p ∣ 2^e+1) ∧ ∃ k : ℕ, Odd k ∧ a = e*k := by
  classical
  let O (p : ℕ) := orderOf (2 : ZMod p)
  let D := R.lcm O
  have hs (p : ℕ) (hp : p ∈ R) : O p ∣ 2*a ∧ ¬ O p ∣ a :=
    (prime_dvd_seed_iff p (roots p hp).1 (roots p hp).2 a).mp (supply p hp)
  have divis : D ∣ 2*a := Finset.lcm_dvd fun p hp => (hs p hp).1
  have nd : ¬ D ∣ a := by
    obtain ⟨p,hp⟩ := hR
    exact fun h => (hs p hp).2 ((Finset.dvd_lcm hp).trans h)
  have even : 2 ∣ D := by
    by_contra hodd
    have cop : Nat.Coprime D 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm
    exact nd (cop.dvd_of_dvd_mul_left divis)
  obtain ⟨d,hd⟩ := even
  have divides : d ∣ a := by
    rw [hd] at divis
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) divis
  obtain ⟨k,hk⟩ := divides
  have odd : Odd k := by
    by_contra hh
    obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp hh
    apply nd
    refine ⟨t,?_⟩
    rw [hk, ht, hd]
    ring
  change (∀ p ∈ R, p ∣ 2^(D/2)+1) ∧ ∃ k, Odd k ∧ a = D/2*k
  rw [hd, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine ⟨?_,k,odd,hk⟩
  intro p hp
  apply (prime_dvd_seed_iff p (roots p hp).1 (roots p hp).2 d).mpr
  constructor
  · exact hd ▸ (Finset.dvd_lcm (f := O) hp : O p ∣ D)
  · exact fun h => (hs p hp).2 (h.trans ⟨k,hk⟩)

/-- The prescribed binary source profile is realizable iff the half-LCM
passes all divisibility and avoidance tests. -/
theorem simultaneous_seed_test (R E : Finset ℕ) (hR : R.Nonempty)
    (roots : ∀ p ∈ R, p.Prime ∧ p ≠ 2) :
    let e := R.lcm (fun p => orderOf (2 : ZMod p)) / 2
    (∃ a : ℕ, (∀ p ∈ R, p ∣ 2^a+1) ∧ ∀ q ∈ E, ¬ q ∣ 2^a+1) ↔
      (∀ p ∈ R, p ∣ 2^e+1) ∧ ∀ q ∈ E, ¬ q ∣ 2^e+1 := by
  intro e
  constructor
  · rintro ⟨a,raw,avoid⟩
    obtain ⟨least,k,hk,ha⟩ := least_simultaneous_seed R hR roots a raw
    refine ⟨least,?_⟩
    intro q hq hd
    apply avoid q hq
    apply hd.trans
    rw [ha]
    simpa [pow_mul] using (hk.nat_add_dvd_pow_add_pow (x:=2^e) (y:=1))
  · exact fun h => ⟨e,h⟩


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

set_option maxRecDepth 12000 in
private theorem large_root_prime : (8312046097 : ℕ).Prime := by
  refine prime_cert 8312046097 5 [2,2,2,2,3,17,10186331] (by decide) ?_ ?_ ?_
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  · reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

/-- Two disjoint forks whose grandchildren and Mersenne leaves use ten distinct primes. -/
theorem compatible_components :
    (∀ p ∈ ([26161,127,103,13,7,8312046097,524287,7927,991,31] : List ℕ), p.Prime) ∧
    1+26161 = 2*103*127 ∧ 1+103 = 2^3*13 ∧ 1+13 = 2*7 ∧
    1+7 = 2^3 ∧ 1+127 = 2^7 ∧
    1+8312046097 = 2*7927*524287 ∧ 1+7927 = 2^3*991 ∧
    1+991 = 2^5*31 ∧ 1+31 = 2^5 ∧ 1+524287 = 2^19 := by
  constructor
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact large_root_prime | norm_num
  · decide

private theorem periodic_seed {m a residue roots : ℕ} (cop : Nat.Coprime 2 m)
    (modeq : Nat.ModEq m (2^a) residue) (check : Nat.gcd (residue+1) m = roots) (t : ℕ) :
    Nat.gcd (2^(a+t*Nat.totient m)+1) m = roots := by
  have cycle : Nat.ModEq m (2^(t * Nat.totient m)) 1 := by
    rw [Nat.mul_comm t, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient cop).pow t
  have e : Nat.ModEq m (2^(a+t*Nat.totient m)+1) (residue+1) := by
    rw [pow_add]
    simpa only [mul_one] using (modeq.mul cycle).add_right 1
  exact e.gcd_eq.trans check

/-- A common binary source supplies both roots once and none of their eight
other vertices. The same local profile recurs in an arithmetic progression. -/
theorem paired_seed (t : ℕ) :
    let roots := 26161 * 8312046097
    let m := roots^2 * (127 * 103 * 13 * 7 * 524287 * 7927 * 991 * 31)
    Nat.gcd (2^(1132516280580 + t * Nat.totient m)+1) m = roots := by
  intro roots m
  have modeq : Nat.ModEq m (2^1132516280580) 5789554938276362690018297723235032406474042793988 := by
    rw [show m = 7186545863193407374939756288140594086603656438651 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    reduce_mod_char
  exact periodic_seed (by decide) modeq (by decide) t

/-- A different prospective root always preempts the child 61 of 15493.
The 60th-order projection witnesses this obstruction without searching a. -/
theorem forced_61 {a : ℕ} (supply : 4294148101 ∣ 2^a+1) : 61 ∣ 2^a+1 := by
  let y : ZMod 4294148101 := 694101174
  have hy : (2 : ZMod 4294148101)^71569135 = y := by
    change _ = 694101174
    reduce_mod_char
  have order : orderOf y = 60 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_ ?_
    · change (694101174 : ZMod 4294148101)^60 = 1
      reduce_mod_char
    · intro p hp hd
      have h : p ∈ ([2,2,3,5] : List ℕ) :=
        prime_mem_factors hp _ (by intro q hq; simp at hq; rcases hq with rfl|rfl|rfl <;> decide)
          (by simpa using hd)
      simp at h
      rcases h with rfl|rfl|rfl <;> change (694101174 : ZMod 4294148101)^_ ≠ 1 <;> reduce_mod_char <;> decide
  have neg : (2:ZMod 4294148101)^a = -1 := by
    apply add_eq_zero_iff_eq_neg.mp
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ _).mpr supply
  have ny : y^a = -1 := by
    rw [← hy, ← pow_mul, Nat.mul_comm 71569135 a, pow_mul, neg]
    exact (show Odd (71569135:ℕ) by decide).neg_one_pow
  have dy : 60 ∣ 2*a := by
    rw [← order, orderOf_dvd_iff_pow_eq_one, Nat.mul_comm 2 a, pow_mul, ny]
    norm_num
  have nd : ¬60 ∣ a := by
    rw [← order, orderOf_dvd_iff_pow_eq_one, ny]
    decide
  have ha : a = 30*(2*(a/60)+1) := by omega
  apply Nat.dvd_trans (by decide : (61 : ℕ) ∣ 2^30+1)
  conv_rhs => rw [ha, pow_mul]
  simpa only [one_pow] using ((show Odd (2*(a/60)+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (x:=2^30) (y:=1))

set_option maxRecDepth 12000 in
/-- The second root is itself a prime with a mixed fork. -/
theorem conflicting_component :
    (4294148101 : ℕ).Prime ∧ (16381 : ℕ).Prime ∧ (131071 : ℕ).Prime ∧ (8191 : ℕ).Prime ∧
    1+4294148101 = 2*16381*131071 ∧ 1+16381 = 2*8191 ∧ 1+8191 = 2^13 ∧ 1+131071 = 2^17 ∧
    61 ∣ 1+15493 := by
  have prime : (4294148101:ℕ).Prime := by
    refine prime_cert 4294148101 2 [2,2,3,5,5,11,1301257] (by decide) ?_ ?_ ?_
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide
  exact ⟨prime, by norm_num, by norm_num, by norm_num, by decide⟩


private theorem order_cert {n : ℕ} (g : ZMod n) (k : ℕ) (factors : List ℕ)
    (pos : 0 < k) (fac : k = factors.prod) (prime : ∀ t ∈ factors, t.Prime)
    (one : g^k = 1) (rest : ∀ t ∈ factors, g^(k/t) ≠ 1) : orderOf g = k := by
  apply orderOf_eq_of_pow_and_pow_div_prime pos one
  exact fun q hq hd => rest q (prime_mem_factors hq factors prime (fac ▸ hd))

private theorem factor_10186331_prime : (10186331 : ℕ).Prime := by
  refine prime_cert 10186331 2 [2,5,7,11,13229] (by decide) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

/-- The five distinct odd prime factors of the universal common half-period. -/
theorem paired_factorization :
    1132516280580 = 4*3*5*17*109*10186331 ∧ (3:ℕ).Prime ∧ (5:ℕ).Prime ∧
      (17:ℕ).Prime ∧ (109:ℕ).Prime ∧ (10186331:ℕ).Prime := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, factor_10186331_prime⟩

private theorem paired_orders :
    orderOf (2 : ZMod 26161) = 4360 ∧ orderOf (2 : ZMod 8312046097) = 4156023048 := by
  constructor
  · refine order_cert 2 4360 [2,2,2,5,109] (by decide) (by decide) ?_ ?_ ?_
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hq
      rcases hq with rfl | rfl | rfl <;> decide
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide
  · refine order_cert 2 4156023048 [2,2,2,3,17,10186331] (by decide) (by decide) ?_ ?_ ?_
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact factor_10186331_prime | decide
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

/-- Every common seed exponent for the two mixed fork roots is an odd multiple
of the displayed number. In particular its odd part contains five distinct primes. -/
theorem paired_exponent {a : ℕ} (left : 26161 ∣ 2^a+1) (right : 8312046097 ∣ 2^a+1) :
    ∃ k : ℕ, Odd k ∧ a = 1132516280580*k := by
  classical
  let R : Finset ℕ := {26161,8312046097}
  have existsRoot : R.Nonempty := ⟨26161, by simp [R]⟩
  have primes : ∀ r ∈ R, r.Prime ∧ r ≠ 2 := by
    intro r hr
    rcases (show r=26161 ∨ r=8312046097 by simpa [R] using hr) with rfl|rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨large_root_prime, by decide⟩
  have raw : ∀ r ∈ R, r ∣ 2^a+1 := by
    intro r hr
    rcases (show r=26161 ∨ r=8312046097 by simpa [R] using hr) with rfl|rfl
    · exact left
    · exact right
  obtain ⟨_,h⟩ := least_simultaneous_seed R existsRoot primes a raw
  have per : R.lcm (fun p => orderOf (2 : ZMod p)) / 2 = 1132516280580 := by
    simp only [R, Finset.lcm_insert, Finset.lcm_singleton, paired_orders.1, paired_orders.2]
    decide
  rwa [per] at h


/-- The second fork in the incompatible pair is locally realizable by itself.
The exponent also forces the prime 61 used by the separate 15493-fork. -/
theorem separate_seed (t : ℕ) :
    let m := 4294148101^2 * 16381 * 131071 * 8191
    Nat.gcd (2^(2147074050+t*Nat.totient m)+1) m = 4294148101 := by
  intro m
  have raw : Nat.ModEq m (2^2147074050) 143235614097775339025094876235850 := by
    rw [show m = 324293307858126725116863132245941 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    reduce_mod_char
  exact periodic_seed (by decide) raw (by decide) t

/-- If the second root occurs in the binary seed and 15493 is simple, then 61
cannot be simple or absent in an actual balanced support. Both factors consume
one copy of 61. The statement assumes only the unitary product balance. -/
theorem collision_forces_core {n : ℕ} (h2 : 2 ∈ n.primeFactors)
    (edge : 15493 ∈ n.primeFactors) (simple : n.factorization 15493 = 1)
    (balance : ∏ p ∈ n.primeFactors, (1+p^(n.factorization p)) = 2*n)
    (seed : 4294148101 ∣ 2^(n.factorization 2)+1) : 61^2 ∣ n := by
  classical
  let f (p : ℕ) := 1+p^(n.factorization p)
  have src : 61 ∣ f 2 := by simpa only [f, Nat.add_comm 1] using forced_61 seed
  have spent : 61 ∣ f 15493 := by simp only [f, simple, pow_one]; decide
  have distinct : (2:ℕ) ≠ 15493 := by decide
  have hle : ({2,15493} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with h|h
    · simpa only [h] using h2
    · simpa only [Finset.mem_singleton.mp h] using edge
  have div : (∏ p ∈ ({2,15493} : Finset ℕ), f p) ∣ ∏ p ∈ n.primeFactors, f p :=
    Finset.prod_dvd_prod_of_subset _ _ f hle
  have total : 61^2 ∣ 2*n := by
    rw [← balance, pow_two]
    apply (Nat.mul_dvd_mul src spent).trans
    simpa only [Finset.prod_insert (Finset.notMem_singleton.mpr distinct), Finset.prod_singleton] using div
  exact (show Nat.Coprime (61^2) 2 by decide).dvd_of_dvd_mul_left total


/-- The 15493 mixed fork survives at arbitrarily large exponents whose
odd parts are powers of the single prime 1291. Every unequal-pair charge
therefore vanishes throughout this local family. -/
theorem unbounded_single_prime_fork (N : ℕ) :
    ∃ a : ℕ, N < a ∧ (∃ j : ℕ, 0 < j ∧ a = 2*1291^j) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ a → q = 1291) ∧
      Nat.gcd (2^a+1) (15493^2*61*127*31) = 15493 := by
  let d : ℕ := 21082874400
  let j := 1+N*Nat.totient d
  let e := 1291^(N*Nat.totient d)
  have cop : Nat.Coprime 1291 d := by decide
  have same : Nat.ModEq d e 1 := by
    change Nat.ModEq d (1291^(N*d.totient)) 1
    rw [Nat.mul_comm N, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient cop).pow N
  obtain ⟨k,hk⟩ := same.symm.dvd'
  have ep : 0 < e := Nat.pow_pos (by decide)
  have eq : e = 1+d*k := by omega
  have exp : 2*1291^j = 2582+54435981700800*k := by
    change 2*1291^(1+N*d.totient) = _
    rw [pow_add,pow_one]
    change 2*(1291*e) = _
    rw [eq]
    dsimp only [d]
    ring
  refine ⟨2*1291^j, ?_,⟨j,by dsimp [j]; omega,rfl⟩,?_,?_⟩
  · have pd : 0 < d.totient := Nat.totient_pos.mpr (by decide)
    have step : N ≤ j := by dsimp [j]; nlinarith
    have small : N < 2^N := Nat.lt_two_pow_self
    have bound : 2^N ≤ 1291^j := (Nat.pow_le_pow_left (by decide : 2 ≤ 1291) N).trans
      (Nat.pow_le_pow_right (by decide) step)
    omega
  · intro q hq hn hdiv
    obtain two|power := hq.dvd_mul.mp hdiv
    · exact False.elim (hn ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp two))
    · exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1291)).mp (hq.dvd_of_dvd_pow power)
  · let m : ℕ := 15493^2*61*127*31
    have period : Nat.ModEq m (2^54435981700800) 1 := by
      rw [show m = 57645616948693 by decide]
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      reduce_mod_char
    have seed : Nat.ModEq m (2^2582) 24161988575025 := by
      rw [show m = 57645616948693 by decide]
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      reduce_mod_char
    have raw : Nat.ModEq m (2^(2*1291^j)+1) (24161988575025+1) := by
      rw [exp,pow_add,pow_mul]
      simpa only [one_pow,mul_one] using (seed.mul (period.pow k)).add_right 1
    exact raw.gcd_eq.trans (by decide)


private theorem prime_776166109 : (776166109:ℕ).Prime := by
  refine prime_cert 776166109 7 [2,2,3,4783,13523] (by decide) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem double_root_prime : (232849832701 : ℕ).Prime := by
  refine prime_cert 232849832701 6 [2,2,3,5,5,776166109] (by decide) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals first | exact prime_776166109 | decide
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

/-- Two distinct smaller children of the same root have simple grandchildren.
The entire six-vertex component uses only its own five internal odd factors. -/
theorem two_children_one_root :
    let S : Finset ℕ := {232849832701,3583,3967,8191,7,31}
    (∀ p ∈ S, p.Prime) ∧
    1+232849832701 = 2*3583*3967*8191 ∧ 1+3583 = 2^9*7 ∧ 1+3967 = 2^7*31 ∧
    1+8191 = 2^13 ∧ 1+7 = 2^3 ∧ 1+31 = 2^5 ∧
    ∀ r ∈ ({3583,3967} : Finset ℕ), r ∈ S ∧ r ∣ 1+232849832701 ∧ r < 8191 ∧
      (∃ g ∈ S, g ∣ 1+r) ∧ ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1+r → 6 < g ∧ g ∈ S := by
  intro S
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  · intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact double_root_prime | norm_num
  · intro r hr
    have only_odd {g t k : ℕ} (gprime : g.Prime) (tprime : t.Prime) (gtwo : g ≠ 2)
        (div : g ∣ 2^k * t) : g = t := by
      rcases gprime.dvd_mul.mp div with h2|ht
      · exact False.elim (gtwo ((Nat.prime_dvd_prime_iff_eq gprime Nat.prime_two).mp
          (gprime.dvd_of_dvd_pow h2)))
      · exact (Nat.prime_dvd_prime_iff_eq gprime tprime).mp ht
    rcases (show r=3583 ∨ r=3967 by simpa using hr) with rfl|rfl
    · refine ⟨by decide,by decide,by decide,⟨7,by decide,by decide⟩,?_⟩
      intro g hg h2 hd
      have gj := only_odd hg (by decide : Nat.Prime 7) h2 (show g ∣ 2^9*7 from hd)
      subst g
      decide
    · refine ⟨by decide,by decide,by decide,⟨31,by decide,by decide⟩,?_⟩
      intro g hg h2 hd
      have gj := only_odd hg (by decide : Nat.Prime 31) h2 (show g ∣ 2^7*31 from hd)
      subst g
      decide

/-- The binary seed supplies the common root exactly once and avoids all five
others for infinitely many exponents. -/
theorem two_children_seed (t : ℕ) :
    let m := 232849832701^2 * 3583*3967*8191*7*31
    Nat.gcd (2^(23284983270+t*Nat.totient m)+1) m = 232849832701 := by
  intro m
  have raw : Nat.ModEq m (2^23284983270) 509367989907597447613813000019705322 := by
    rw [show m = 1369801157603547219628887486841599967 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    reduce_mod_char
  exact periodic_seed (by decide) raw (by decide) t

end SeedCompatibility

namespace SeedCompatibility

set_option maxRecDepth 4000 in
/-- Two distinct mixed seed-root trees with the same full order of 2.
At cutoff four, 79 has larger sibling 3557 and grandchild 5; 13 has
larger sibling 18013 and grandchild 7. All odd demand outside the two
trees is the displayed fixed power of 3. -/
theorem equal_order_components :
    let roots : List ℕ := [1686017,4215041]
    let lower : List ℕ := [3557,5,11,79,593,7,13,47,9007,563,18013]
    (∀ q ∈ roots ++ lower, q.Prime) ∧
    orderOf (2 : ZMod 1686017) = 210752 ∧ orderOf (2 : ZMod 4215041) = 210752 ∧
    (210752 : ℕ).primeFactors.erase 2 = {37,89} ∧
    1+1686017 = 2*3*79*3557 ∧ 1+79 = 2^4*5 ∧
    1+4215041 = 2*3^2*13*18013 ∧ 1+13 = 2*7 ∧
    ((roots ++ lower).map (1+·)).prod = 2^26*3^11*lower.prod := by
  intro roots lower
  have factors : ∀ t ∈ ([2,2,2,2,2,2,37,89] : List ℕ), t.Prime := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> decide
  have sig : (210752 : ℕ).primeFactors.erase 2 = {37,89} := by
    ext q
    simp only [Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn,pq,dv,_⟩
      have mem := prime_mem_factors pq _ factors (show q ∣ ([2,2,2,2,2,2,37,89] : List ℕ).prod from dv)
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at mem
      exact mem.resolve_left hn
    · rintro (rfl|rfl) <;> decide
  refine ⟨?_,?_,?_,sig,by decide,by decide,by decide,by decide,by decide⟩
  · intro q hq
    simp only [roots,lower,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · refine order_cert 2 210752 _ (by decide) (by decide) factors (by reduce_mod_char) ?_
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> reduce_mod_char <;> decide
  · refine order_cert 2 210752 _ (by decide) (by decide) factors (by reduce_mod_char) ?_
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> reduce_mod_char <;> decide

/-- The binary seed supplies each equal-order root precisely once and
avoids 3 and the eleven other simple vertices. The fixed 3^11 core
supplies no further odd factor among these vertices or 3. -/
theorem equal_order_seed (t : ℕ) :
    let roots := 1686017*4215041
    let lower := 3557*5*11*79*593*7*13*47*9007*563*18013
    let m := 3*roots^2*lower
    Nat.gcd (2^(105376+t*Nat.totient m)+1) m = roots ∧ Nat.Coprime (3^11+1) m := by
  intro roots lower m
  refine ⟨?_,by decide⟩
  have raw : Nat.ModEq m (2^105376) 190268710915642004618287290566531016974820036855211 := by
    rw [show m = 542489024733832372387074392293324998549230704479915 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    reduce_mod_char
  exact periodic_seed (by decide) raw (by decide) t

end SeedCompatibility


/- Four exact binary seed costs for the two compatible local forks. -/
namespace UnitaryDyadic

private theorem nonzero_product_height (h : ℕ → ℕ)
    (hm : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (l : List ℕ) (hne : l.prod ≠ 0) : h l.prod = (l.map h).sum := by
  induction l with
  | nil =>
    have h1 := hm 1 1 (by decide) (by decide)
    simp only [Nat.mul_one] at h1
    simp only [List.prod_nil, List.map_nil, List.sum_nil]
    omega
  | cons p l ih =>
    have pos := mul_ne_zero_iff.mp hne
    rw [List.prod_cons, hm p l.prod pos.1 pos.2, ih pos.2]
    rfl

private theorem budget_prime_mem_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (primes : ∀ t ∈ factors, t.Prime) (hd : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons t ts ih =>
    obtain h | h := hq.dvd_mul.mp (show q ∣ t * ts.prod from hd)
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (primes t (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun z hz => primes z (by simp [hz])) h))

/-- Lucas' criterion with an explicit factor list for checking each exponent. -/
private theorem budget_prime_cert (n : ℕ) (g : ZMod n) (factors : List ℕ)
    (fac : n-1 = factors.prod) (prime : ∀ t ∈ factors, t.Prime)
    (one : g^(n-1) = 1) (rest : ∀ t ∈ factors, g^((n-1)/t) ≠ 1) : n.Prime := by
  apply lucas_primality n g one
  intro q hq hd
  exact rest q (budget_prime_mem_factors hq factors prime (fac ▸ hd))

set_option maxRecDepth 12000 in
private theorem budget_big_prime : (2879347902817 : ℕ).Prime := by
  refine budget_prime_cert 2879347902817 15 [2, 2, 2, 2, 2, 3, 7, 11, 17, 19, 1205951] (by decide) ?_ ?_ ?_
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

/-- The exponent seeds at 4, 12, 20 and 68 have excess heights 1, 2, 3 and 10. -/
theorem common_period_seed_costs (h : ℕ → ℕ) (ht : h 2 = 1)
    (hm : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (hs : ∀ p : ℕ, p.Prime → 2 < p → h (p+1) = h p) :
    h (2^4+1) - 4 = 1 ∧ h (2^12+1) - 12 = 2 ∧
      h (2^20+1) - 20 = 3 ∧ h (2^68+1) - 68 = 10 := by
  have w3 : h (3) = 2 := by
    rw [← hs 3 (by norm_num) (by decide), show 3+1 = ([2, 2] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht]
    decide
  have w5 : h (5) = 3 := by
    rw [← hs 5 (by norm_num) (by decide), show 5+1 = ([2, 3] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w3]
    decide
  have w7 : h (7) = 3 := by
    rw [← hs 7 (by norm_num) (by decide), show 7+1 = ([2, 2, 2] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht]
    decide
  have w11 : h (11) = 4 := by
    rw [← hs 11 (by norm_num) (by decide), show 11+1 = ([2, 2, 3] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w3]
    decide
  have w17 : h (17) = 5 := by
    rw [← hs 17 (by norm_num) (by decide), show 17+1 = ([2, 3, 3] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w3]
    decide
  have w19 : h (19) = 5 := by
    rw [← hs 19 (by norm_num) (by decide), show 19+1 = ([2, 2, 5] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w5]
    decide
  have w29 : h (29) = 6 := by
    rw [← hs 29 (by norm_num) (by decide), show 29+1 = ([2, 3, 5] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w3, w5]
    decide
  have w31 : h (31) = 5 := by
    rw [← hs 31 (by norm_num) (by decide), show 31+1 = ([2, 2, 2, 2, 2] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht]
    decide
  have w47 : h (47) = 6 := by
    rw [← hs 47 (by norm_num) (by decide), show 47+1 = ([2, 2, 2, 2, 3] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w3]
    decide
  have w149 : h (149) = 9 := by
    rw [← hs 149 (by norm_num) (by decide), show 149+1 = ([2, 3, 5, 5] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w3, w5]
    decide
  have w191 : h (191) = 8 := by
    rw [← hs 191 (by norm_num) (by decide), show 191+1 = ([2, 2, 2, 2, 2, 2, 3] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w3]
    decide
  have w241 : h (241) = 9 := by
    rw [← hs 241 (by norm_num) (by decide), show 241+1 = ([2, 11, 11] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w11]
    decide
  have w563 : h (563) = 10 := by
    rw [← hs 563 (by norm_num) (by decide), show 563+1 = ([2, 2, 3, 47] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w3, w47]
    decide
  have w2203 : h (2203) = 13 := by
    rw [← hs 2203 (by norm_num) (by decide), show 2203+1 = ([2, 2, 19, 29] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w19, w29]
    decide
  have w12647 : h (12647) = 15 := by
    rw [← hs 12647 (by norm_num) (by decide), show 12647+1 = ([2, 2, 2, 3, 17, 31] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w3, w17, w31]
    decide
  have w30841 : h (30841) = 17 := by
    rw [← hs 30841 (by norm_num) (by decide), show 30841+1 = ([2, 7, 2203] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w7, w2203]
    decide
  have w61681 : h (61681) = 18 := by
    rw [← hs 61681 (by norm_num) (by decide), show 61681+1 = ([2, 30841] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w30841]
    decide
  have w227671 : h (227671) = 20 := by
    rw [← hs 227671 (by norm_num) (by decide), show 227671+1 = ([2, 2, 2, 149, 191] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w149, w191]
    decide
  have w354689 : h (354689) = 21 := by
    rw [← hs 354689 (by norm_num) (by decide), show 354689+1 = ([2, 3, 3, 5, 7, 563] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w3, w5, w7, w563]
    decide
  have w455341 : h (455341) = 21 := by
    rw [← hs 455341 (by norm_num) (by decide), show 455341+1 = ([2, 227671] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w227671]
    decide
  have w3161749 : h (3161749) = 25 := by
    rw [← hs 3161749 (by norm_num) (by decide), show 3161749+1 = ([2, 5, 5, 5, 12647] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w5, w12647]
    decide
  have w2879347902817 : h (2879347902817) = 47 := by
    rw [← hs 2879347902817 budget_big_prime (by decide), show 2879347902817+1 = ([2, 455341, 3161749] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, w455341, w3161749]
    decide
  have cost4 : h (2^4+1) = 5 := by
    rw [show 2^4+1 = ([17] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, w17]
    decide
  have cost12 : h (2^12+1) = 14 := by
    rw [show 2^12+1 = ([17, 241] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, w17, w241]
    decide
  have cost20 : h (2^20+1) = 23 := by
    rw [show 2^20+1 = ([17, 61681] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, w17, w61681]
    decide
  have cost68 : h (2^68+1) = 78 := by
    rw [show 2^68+1 = ([17, 17, 354689, 2879347902817] : List ℕ).prod by decide,
      nonzero_product_height h hm _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, w17, w354689, w2879347902817]
    decide
  rw [cost4, cost12, cost20, cost68]
  decide

end UnitaryDyadic

namespace UnitaryDyadic

/-- Every common binary seed for the two exhibited disjoint fork roots
requires excess at least 23. Only the four small seed heights are evaluated. -/
theorem paired_seed_excess (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (two : h 2 = 1) (shift : ∀ p, Nat.Prime p → 2 < p → h (p+1) = h p)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n)) {a : ℕ}
    (left : 26161 ∣ 2^a+1) (right : 8312046097 ∣ 2^a+1) :
    23 ≤ h (2^a+1) - a := by
  let E (d : ℕ) := h (2^d+1)-d
  have mono : ∀ d m : ℕ, 0 < d → Odd m → E d ≤ E (d*m) :=
    fun _ _ hd hm => excess_mono h add bound hd hm
  have mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d :=
    fun _ _ _ hd hp op hq oq ne => excess_mixed h add bound hd hp hq op oq ne
  obtain ⟨c4,c12,c20,c68⟩ := common_period_seed_costs h two add shift
  obtain ⟨k,ok,eqn⟩ := SeedCompatibility.paired_exponent left right
  change 23 ≤ E a
  rw [eqn]
  exact five_prime_budget E mono mixed c4 c12 c20 c68
    SeedCompatibility.paired_factorization.2.2.2.2.2 k ok

/-- Locally the two fork components need no odd core vertex. Globally their
coexistence costs at least 22 units of the fixed core after its shift is paid. -/
theorem paired_core_charge (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (two : h 2 = 1) (shift : ∀ p, Nat.Prime p → 2 < p → h (p+1) = h p)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n)) {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (left : 26161 ∣ 2^a+1) (right : 8312046097 ∣ 2^a+1) :
    22 + h (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) ≤ h c := by
  have bal' := fixed_core_height_balance h (fun x y hx hy => add x y hx.ne' hy.ne') two
    (fun p pp pn => shift p pp (by have := pp.two_le; omega)) ha hc hp bal
  have charged := paired_seed_excess h add two shift bound left right
  omega

end UnitaryDyadic

#print axioms SeedCompatibility.two_children_one_root
#print axioms SeedCompatibility.two_children_seed
#print axioms SeedCompatibility.equal_order_components
#print axioms SeedCompatibility.equal_order_seed
#print axioms SeedCompatibility.collision_forces_core
#print axioms SeedCompatibility.paired_exponent
#print axioms SeedCompatibility.paired_seed
#print axioms SeedCompatibility.compatible_components
#print axioms UnitaryDyadic.paired_seed_excess
#print axioms UnitaryDyadic.paired_core_charge
