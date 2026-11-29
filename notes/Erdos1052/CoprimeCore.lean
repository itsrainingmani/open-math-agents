import Mathlib

/-!
# A two-factor inequality for the binary exponent at a fixed odd core

Let c be the product of repeated odd prime powers, C the unitary divisor sum
of c, and E(t) = h(2^t+1) - t for Defant's additive function h. The theorem
rectangle_at_core applies when the binary exponent is d*u*v*k, with u, v, k
odd and u, v coprime. Each cross-pair of prime factors of u and v costs one
unit, in addition to the measured heights E(du) and E(dv).

Defant, An arithmetic function arising from the Dedekind psi function (2017).
The fixed-core identity and the one-base lower bounds are due to @ubuwaits,
fixed-core notes, sections 5–6, commit 3956165ebd. The pair factorization
below follows the merged @Rexarrior and @wtho704 argument. This note adds
the mixed difference at arbitrary positive base d and its sum over both
coprime blocks, retaining their individual costs.
-/


/-
# Additive dyadic height on positive integers

The successor recurrence specializes the terminal weights introduced by
Pixelstorm44 in upstream commit 0ce76ed93f. Here the prime 2 has weight one
and the first odd prime follows the same recurrence as every other odd prime.
-/

namespace UnitaryDyadic

/-- The weights are pinned by their values on 2 and on the successor of every odd
prime. The resulting height gives an exponential upper bound for each integer. -/
theorem exists_height : ∃ h : ℕ → ℕ, h 2 = 1 ∧
    (∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n) ∧
    (∀ p : ℕ, p.Prime → 2 < p → h (p+1) = h p) ∧
    (∀ n : ℕ, n ≠ 0 → n ≤ 2^(h n)) := by
  let step (p : ℕ) (prior : (q : ℕ) → q < p → ℕ) :=
    if hp : 2 < p then
      1 + (((p+1)/2).primeFactorsList.attach.map fun q =>
        prior q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega)).sum
    else 1
  let w : ℕ → ℕ := fun p => Nat.strongRecOn p step
  let h : ℕ → ℕ := fun n => (n.primeFactorsList.map w).sum
  have unroll (p : ℕ) : w p = step p (fun q _ => w q) := Nat.strongRecOn_eq step p
  have hprime {p : ℕ} (hp : p.Prime) : h p = w p := by
    simp [h, Nat.primeFactorsList_prime hp]
  have htwo : h 2 = 1 := by
    rw [hprime Nat.prime_two, unroll]
    simp [step]
  have hadd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : h (m*n) = h m + h n := by
    simpa [h] using ((Nat.perm_primeFactorsList_mul hm hn).map w).sum_eq
  have wstep {p : ℕ} (hp : 2 < p) : w p = 1 + h ((p+1)/2) := by
    rw [unroll]
    simp [step, hp, h]
  refine ⟨h, htwo, fun _ _ => hadd, ?_, ?_⟩
  · intro p hp hl
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    have he : p + 1 = 2 * ((p + 1)/2) := by omega
    calc
      h (p+1) = h (2*((p+1)/2)) := congrArg h he
      _ = 1 + h ((p+1)/2) := by rw [hadd (by decide) (by omega), htwo]
      _ = h p := by rw [hprime hp, wstep hl]
  · have bound (l : List ℕ) (hb : ∀ q ∈ l, q ≤ 2^w q) : l.prod ≤ 2^(l.map w).sum := by
      induction l with
      | nil => simp
      | cons q l ih =>
        have hl := ih (fun t ht => hb t (List.mem_cons_of_mem q ht))
        simpa [pow_add] using Nat.mul_le_mul (hb q List.mem_cons_self) hl
    have primeBound (p : ℕ) (hp : p.Prime) : p ≤ 2^w p := by
      induction p using Nat.strong_induction_on with
      | h p ih =>
        by_cases hl : 2 < p
        · have hb := bound ((p+1)/2).primeFactorsList fun q hq =>
            ih q (by have := Nat.le_of_mem_primeFactorsList hq; omega) (Nat.prime_of_mem_primeFactorsList hq)
          rw [Nat.prod_primeFactorsList (by omega)] at hb
          change (p+1)/2 ≤ 2 ^ h ((p+1)/2) at hb
          rw [wstep hl, Nat.pow_add]
          omega
        · have eqtwo : p = 2 := by have := hp.two_le; omega
          subst p
          rw [← hprime Nat.prime_two, htwo]
          decide
    intro n hn
    have hb := bound n.primeFactorsList fun q hq => primeBound q (Nat.prime_of_mem_primeFactorsList hq)
    rwa [Nat.prod_primeFactorsList hn] at hb

end UnitaryDyadic


namespace UnitaryDyadic

/- The factorization through pair_identity is from @Rexarrior, reduction R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.R2. -/
/- Divisor-product lemmas adapted from @wtho704's Erdos1052Mersenne,
commit 420bc34fd939a27ce9b3a7270a2b36f474537ee4, note 211040. -/
private theorem divisors_double {m : ℕ} (hm : Odd m) :
    (2 * m).divisors = m.divisors ∪ m.divisors.image (fun d => 2 * d) := by
  ext d
  have hm0 := hm.pos.ne'
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors, mul_ne_zero (by decide : 2 ≠ 0) hm0,
    hm0, ne_eq, not_false_eq_true, and_true]
  constructor
  · intro h
    by_cases hd : 2 ∣ d
    · obtain ⟨c, rfl⟩ := hd
      exact Or.inr ⟨c, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h, rfl⟩
    · exact Or.inl ((Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h)
  · rintro (hd | ⟨j, hj, rfl⟩)
    · exact hd.mul_left _
    · exact Nat.mul_dvd_mul_left 2 hj

private theorem disjoint_divisors_double {m : ℕ} (hm : Odd m) :
    Disjoint m.divisors (m.divisors.image (fun d => 2 * d)) := by
  rw [Finset.disjoint_left]
  intro d hd hm'
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hm'
  exact hm.not_two_dvd_nat ((dvd_mul_right 2 e).trans (Nat.dvd_of_mem_divisors hd))

/-- A positive integer factor in the cyclotomic decomposition. -/

private theorem cyc_product {x n : ℕ} (hx : 0 < x) (hn : 0 < n) :
    ∏ d ∈ n.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x d = x ^ n - 1 := by
  have h := congrArg (Polynomial.eval (x : ℤ)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at h
  have hp : 1 ≤ x ^ n := Nat.pow_pos hx
  calc
    ∏ d ∈ n.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x d =
        (∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs :=
      (map_prod Int.natAbsHom _ _).symm
    _ = ((x : ℤ) ^ n - 1).natAbs := congrArg Int.natAbs h
    _ = x ^ n - 1 := by
      rw [← Nat.cast_pow, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, ← Int.ofNat_sub hp]
      rfl

theorem odd_cyc_product {x m : ℕ} (hx : 1 < x) (hm : Odd m) :
    ∏ d ∈ m.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2 * d) = x ^ m + 1 := by
  have h := cyc_product (x := x) (n := 2*m) (by omega) (Nat.mul_pos (by decide) hm.pos)
  rw [divisors_double hm, Finset.prod_union (disjoint_divisors_double hm),
    Finset.prod_image (by intro d _ e _ h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h),
    cyc_product (by omega) hm.pos] at h
  have hx' : 1 < x ^ m := Nat.one_lt_pow hm.pos.ne' hx
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x ^ m - 1)
  rw [h, mul_comm 2 m, pow_mul]
  simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two (x^m) 1


private theorem prime_pair_divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).divisors = {1,p,q,p*q} := by
  ext d
  simp only [Nat.divisors_mul, Finset.mem_mul, hp.divisors, hq.divisors,
    Finset.mem_insert, Finset.mem_singleton]
  aesop (add simp [mul_one, one_mul])

theorem pair_identity {x p q : ℕ} (hx : 1 < x)
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hd : p ≠ q) :
    (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*q)) * ((x^p+1)*(x^q+1)) = (x^(p*q)+1)*(x+1) := by
  have h1 := odd_cyc_product hx (show Odd 1 by decide)
  have h2 := odd_cyc_product hx hop
  have h3 := odd_cyc_product hx hoq
  have h4 := odd_cyc_product hx (hop.mul hoq)
  have hn : 1 ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  have hpq : p ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  have hqp : q ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  simp at h1
  rw [hp.divisors] at h2
  rw [hq.divisors] at h3
  rw [prime_pair_divisors hp hq] at h4
  simp [hp.ne_one.symm, hq.ne_one.symm, hn, hpq, hqp, hd] at h2 h3 h4
  rw [← h2, ← h3, ← h4, ← h1]
  ring

/-- The pair factor strictly exceeds its leading power for every integer base at least two. -/
theorem pair_above {x p q f : ℕ} (hx : 2 ≤ x) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (eqn : f * ((x^p+1)*(x^q+1)) = (x^(p*q)+1)*(x+1)) :
    x^((p-1)*(q-1)) < f := by
  let l := (p-1)*(q-1)
  let k := p+q-1
  have pp : p-1+1=p := by omega
  have qq : q-1+1=q := by omega
  have lk : l+k = p*q := by
    dsimp [l,k]
    have z := congrArg₂ Nat.mul pp qq
    nlinarith [show p+q-1+1=p+q by omega]
  have h4 (j : ℕ) (hj : 3 ≤ j) : 4 ≤ x^(j-1) := by
    calc 4 = 2^2 := by decide
         _ ≤ x^2 := Nat.pow_le_pow_left hx _
         _ ≤ x^(j-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hP : 4*x^p ≤ x^k := by
    rw [show k=q-1+p by dsimp [k]; omega, pow_add]
    exact Nat.mul_le_mul_right _ (h4 q hq)
  have hQ : 4*x^q ≤ x^k := by
    rw [show k=p-1+q by dsimp [k]; omega, pow_add]
    exact Nat.mul_le_mul_right _ (h4 p hp)
  have hpos : 0 < x^p := pow_pos (by omega) _
  have small : x^p+x^q+1 < x^k := by omega
  have mulsmall := Nat.mul_lt_mul_of_pos_left small (pow_pos (by omega : 0<x) l)
  have hv : x^l*(x^p*x^q)=x^(p*q)*x := by
    rw [←pow_add, ←pow_add, ←pow_succ]
    congr 1
    have : k+1=p+q := by dsimp [k]; omega
    omega
  rw [←pow_add, lk] at mulsmall
  by_contra! bad
  have le := Nat.mul_le_mul_right ((x^p+1)*(x^q+1)) bad
  rw [eqn] at le
  change f ≤ x^l at bad
  nlinarith only [le, mulsmall, hv]

/-- Excess height is monotone along odd multiples of the exponent. -/
theorem excess_mono (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    {d m : ℕ} (_hd : 0 < d) (hm : Odd m) :
    h (2^d+1) - d ≤ h (2^(d*m)+1) - d*m := by
  have dv : 2^d+1 ∣ (2^(d*m)+1 : ℕ) := by
    simpa only [one_pow, ←pow_mul] using hm.nat_add_dvd_pow_add_pow (2^d) 1
  obtain ⟨t, ht⟩ := dv
  have htpos : 0 < t := by by_contra! hz; simp [show t=0 by omega] at ht
  have md : d ≤ d*m := Nat.le_mul_of_pos_right _ hm.pos
  have powid : (2:ℕ)^(d*m) = 2^d * 2^(d*m-d) := by rw [←pow_add]; congr 1; omega
  have lb : d*m-d ≤ h t := by
    by_contra! hh
    have powle := Nat.pow_le_pow_right (n:=2) (by decide) (show h t+1 ≤ d*m-d by omega)
    rw [pow_succ] at powle
    have bt := bound t htpos.ne'
    have pd : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
    rw [powid] at ht
    nlinarith only [ht, bt, Nat.mul_le_mul_left (2^d) powle, Nat.mul_le_mul_left (2^d) bt, Nat.mul_le_mul_right t pd]
  rw [ht, add _ _ (by positivity) htpos.ne']
  omega

/-- Introducing two distinct odd prime factors costs one additional unit even after
the two separate one-prime contributions have been charged. -/
theorem excess_mixed (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    {d p q : ℕ} (hd : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (ne : p ≠ q) :
    (h (2^(d*p)+1)-d*p) + (h (2^(d*q)+1)-d*q) + 1 ≤
      (h (2^(d*p*q)+1)-d*p*q) + (h (2^d+1)-d) := by
  let x : ℕ := 2^d
  let f := ((Polynomial.cyclotomic (2*(p*q)) ℤ).eval (x : ℤ)).natAbs
  have hx : 2 ≤ x := Nat.one_lt_pow hd.ne' (by decide)
  have ep := pair_identity (x:=x) hx hp hq op oq ne
  change f * ((x^p+1)*(x^q+1)) = (x^(p*q)+1)*(x+1) at ep
  have pp : 3 ≤ p := by have := hp.two_le; rcases op with ⟨i,hi⟩; omega
  have qq : 3 ≤ q := by have := hq.two_le; rcases oq with ⟨i,hi⟩; omega
  have below := pair_above hx pp qq ep
  have hf : f ≠ 0 := by omega
  have high : d*((p-1)*(q-1)) < h f := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]; exact below.trans_le (bound f hf)
  have e := congrArg h ep
  rw [add _ _ hf (by positivity), add _ _ (by positivity) (by positivity),
    add _ _ (by positivity) (by positivity)] at e
  dsimp [x] at e
  simp only [←pow_mul, ←Nat.mul_assoc] at e
  have each (t : ℕ) : t < h (2^t+1) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    exact (Nat.lt_succ_self _).trans_le (bound _ (by positivity))
  have algebra : d*((p-1)*(q-1)) + (d*p+d*q) = d*p*q+d := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  have A := each (d*p)
  have B := each (d*q)
  have C := each (d*p*q)
  have D := each d
  omega

end UnitaryDyadic


/-
# Exact costs for two disjoint blocks of odd prime factors

Repeated primes within either block are allowed. Each cross-block pair
contributes one in addition to the individually computed cost of each block.
-/

namespace UnitaryDyadic

private theorem rectangle_prod_pos (l : List ℕ) (hl : ∀ p ∈ l, p.Prime ∧ Odd p) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    exact Nat.mul_pos (hl p List.mem_cons_self).1.pos
      (ih (fun q hq => hl q (List.mem_cons_of_mem p hq)))

private theorem one_by_list (E : ℕ → ℕ)
    (mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d)
    (p : ℕ) (hp : p.Prime) (hop : Odd p)
    (b : List ℕ) (hb : ∀ q ∈ b, q.Prime ∧ Odd q) (dif : ∀ q ∈ b, p ≠ q)
    (d : ℕ) (hd : 0 < d) :
    E (d*p) + E (d*b.prod) + b.length ≤ E (d*b.prod*p) + E d := by
  induction b with
  | nil => simp
  | cons q b ih =>
    have hb' : ∀ x ∈ b, x.Prime ∧ Odd x := fun x hx => hb x (List.mem_cons_of_mem q hx)
    have prev := ih hb' (fun x hx => dif x (List.mem_cons_of_mem q hx))
    obtain ⟨hq, hoq⟩ := hb q List.mem_cons_self
    have newstep := mixed (d*b.prod) p q (Nat.mul_pos hd (rectangle_prod_pos b hb'))
      hp hop hq hoq (dif q List.mem_cons_self)
    have e1 : d*(q*b.prod) = d*b.prod*q := by ring
    have e2 : d*b.prod*q*p = d*b.prod*p*q := by ring
    simp only [List.prod_cons, List.length_cons, e1, e2]
    omega

theorem disjoint_rectangle (E : ℕ → ℕ)
    (mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d)
    (a b : List ℕ) (ha : ∀ p ∈ a, p.Prime ∧ Odd p) (hb : ∀ q ∈ b, q.Prime ∧ Odd q)
    (dif : ∀ p ∈ a, ∀ q ∈ b, p ≠ q) (d : ℕ) (hd : 0 < d) :
    E (d*a.prod) + E (d*b.prod) + a.length*b.length ≤ E (d*a.prod*b.prod) + E d := by
  induction a with
  | nil => simp [Nat.add_comm]
  | cons p a ih =>
    have ha' : ∀ x ∈ a, x.Prime ∧ Odd x := fun x hx => ha x (List.mem_cons_of_mem p hx)
    have prev := ih ha' (fun x hx => dif x (List.mem_cons_of_mem p hx))
    obtain ⟨hp, hop⟩ := ha p List.mem_cons_self
    have newstep := one_by_list E mixed p hp hop b hb (dif p List.mem_cons_self)
      (d*a.prod) (Nat.mul_pos hd (rectangle_prod_pos a ha'))
    have e1 : d*(p*a.prod) = d*a.prod*p := by ring
    have e2 : d*a.prod*p*b.prod = d*a.prod*b.prod*p := by ring
    simp only [List.prod_cons, List.length_cons, Nat.succ_mul, e1, e2]
    omega

/-- Arithmetic formulation of the rectangle. The positive odd factors u,v are
coprime, so no prime occurring on the two sides of the rectangle coincides. -/
theorem coprime_rectangle (E : ℕ → ℕ)
    (mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d)
    {d u v : ℕ} (hd : 0 < d) (hu : Odd u) (hv : Odd v) (cop : u.Coprime v) :
    E (d*u) + E (d*v) + u.primeFactorsList.length*v.primeFactorsList.length ≤
      E (d*u*v) + E d := by
  have hpos {x : ℕ} (hx : Odd x) : x ≠ 0 := by rintro rfl; simp at hx
  have primes {x : ℕ} (hx : Odd x) (p : ℕ) (hp : p ∈ x.primeFactorsList) : p.Prime ∧ Odd p := by
    obtain ⟨hpr, hdiv⟩ := (Nat.mem_primeFactorsList (hpos hx)).mp hp
    exact ⟨hpr, hpr.odd_of_ne_two fun e => (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr (e ▸ hdiv))⟩
  have dis : ∀ p ∈ u.primeFactorsList, ∀ q ∈ v.primeFactorsList, p ≠ q := by
    intro p hp q hq e
    subst q
    have hdvd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hq)
    rw [cop.gcd_eq_one] at hdvd
    exact (Nat.prime_of_mem_primeFactorsList hp).ne_one (Nat.dvd_one.mp hdvd)
  simpa only [Nat.prod_primeFactorsList (hpos hu), Nat.prod_primeFactorsList (hpos hv)] using
    disjoint_rectangle E mixed u.primeFactorsList v.primeFactorsList (primes hu) (primes hv) dis d hd

end UnitaryDyadic



/- Completely additive heights on unitary divisor products. -/

namespace UnitaryDyadic

private lemma additive_at_one (h : ℕ → ℕ)
    (hm : ∀ x y, 0 < x → 0 < y → h (x*y) = h x + h y) : h 1 = 0 := by
  have eqn := hm 1 1 (by decide) (by decide)
  simp only [mul_one] at eqn
  omega

private lemma additive_at_power (h : ℕ → ℕ)
    (hm : ∀ x y, 0 < x → 0 < y → h (x*y) = h x + h y)
    {p : ℕ} (hp : 0 < p) (e : ℕ) : h (p ^ e) = e * h p := by
  induction e with
  | zero => simp [additive_at_one h hm]
  | succ e ih => rw [pow_succ, hm _ _ (pow_pos hp _) hp, ih, Nat.succ_mul]

private lemma additive_at_product (h : ℕ → ℕ)
    (hm : ∀ x y, 0 < x → 0 < y → h (x*y) = h x + h y)
    (P : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ P, 0 < f p) :
    h (∏ p ∈ P, f p) = ∑ p ∈ P, h (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [additive_at_one h hm]
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    have hP : ∀ q ∈ P, 0 < f q := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    rw [hm _ _ (hf p (Finset.mem_insert_self ..)) (Finset.prod_pos hP), ih hP]

-- The core product factorization is from merged reduction Erdos1052.erdos_1052.R2.H2.R3.
private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- In the exact coordinates of the fixed-core reduction, the additive height
    cancels every prime in the variable simple support. -/
theorem fixed_core_height_balance (h : ℕ → ℕ)
    (hm : ∀ x y, 0 < x → 0 < y → h (x*y) = h x + h y) (htwo : h 2 = 1)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → h (p+1) = h p) {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    h (2^a+1) + h (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) = a + 1 + h c := by
  let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have cpos : 0 < C := Finset.prod_pos (fun q _ => by positivity)
  have simplepos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hm => (hp p hm).1.pos)
  have shiftpos : 0 < ∏ p ∈ S, (1+p) := Finset.prod_pos (fun p _ => by omega)
  rw [sigma_power_two_times ha hc hc.pos.ne'] at bal
  change ((2^a+1)*C)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p) at bal
  have add := congrArg h bal
  rw [hm _ _ (Nat.mul_pos (by positivity) cpos) shiftpos,
    hm _ _ (Nat.mul_pos (by decide) (Nat.mul_pos (by positivity) hc.pos)) simplepos, hm _ _ (by positivity) cpos,
    hm _ _ (by decide) (Nat.mul_pos (by positivity) hc.pos),
    hm _ _ (by positivity) hc.pos, htwo, additive_at_power h hm (by decide : 0 < 2) a,
    htwo, Nat.mul_one] at add
  have shift := additive_at_product h hm S (fun p => 1+p) (by intros; omega)
  have simppr := additive_at_product h hm S id (fun p hmem => (hp p hmem).1.pos)
  have heq : h (∏ p ∈ S, (1+p)) = h (∏ p ∈ S, p) := by
    rw [shift]
    refine (Finset.sum_congr rfl ?_).trans simppr.symm
    intro p hmem
    simpa only [Nat.add_comm 1, id_eq] using hs p (hp p hmem).1 (hp p hmem).2
  rw [heq] at add
  change h (2^a+1) + h C = a + 1 + h c
  omega

end UnitaryDyadic

namespace UnitaryDyadic

/-- Under the fixed-core balance, two coprime odd subindices retain both actual
height costs as well as the product of their prime-factor multiplicities. The
last odd factor k can vary freely as long as the full balance holds. -/
theorem rectangle_at_core (h : ℕ → ℕ)
    (add : ∀ m n, m ≠ 0 → n ≠ 0 → h (m*n) = h m + h n)
    (two : h 2 = 1) (shift : ∀ p, Nat.Prime p → 2 < p → h (p+1) = h p)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    {a c d u v k : ℕ} {S : Finset ℕ} (hd : 0 < d) (hu : Odd u) (hv : Odd v)
    (hk : Odd k) (cop : u.Coprime v) (idx : a = d*u*v*k)
    (hc : Odd c) (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    let E := fun t : ℕ => h (2^t+1) - t
    E (d*u) + E (d*v) + u.primeFactorsList.length*v.primeFactorsList.length +
      h (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) ≤ 1+h c+E d := by
  intro E
  have mixed : ∀ d p q : ℕ, 0 < d → p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
      E (d*p) + E (d*q) + 1 ≤ E (d*p*q) + E d :=
    fun _ _ _ hd hp op hq oq ne => excess_mixed h add bound hd hp hq op oq ne
  have pos := Nat.mul_pos (Nat.mul_pos hd hu.pos) hv.pos
  have amin : 0 < a := idx ▸ Nat.mul_pos pos hk.pos
  have pay := fixed_core_height_balance h (fun x y hx hy => add x y hx.ne' hy.ne') two
    (fun p pp pn => shift p pp (by have := pp.two_le; omega)) amin hc hp bal
  have rect := coprime_rectangle E mixed hd hu hv cop
  have keep : E (d*u*v) ≤ E a := idx ▸ excess_mono h add bound pos hk
  have enough : a < h (2^a+1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.lt_succ_self _).trans_le (bound _ (by positivity)))
  have ea : E a = h (2^a+1)-a := rfl
  omega

end UnitaryDyadic

#print axioms UnitaryDyadic.rectangle_at_core
#print axioms UnitaryDyadic.exists_height
