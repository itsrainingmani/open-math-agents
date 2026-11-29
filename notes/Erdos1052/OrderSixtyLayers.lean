import OrderSixty

/-! Binary order exclusions for a small powerful core. -/
namespace OrderSixty

private theorem odd_multiple_from_slot {a u : ℕ} (ou : Odd u)
    (dv : (60*u)∣2*a) (nd : ¬(60*u)∣a) : ∃ t, Odd t ∧ a=30*t := by
  obtain ⟨r,hr⟩ := dv
  have ee : a=30*(u*r) := by
    have eq : 2*a=2*(30*(u*r)) := hr.trans (by ring)
    omega
  have ro : Odd r := by
    by_contra no
    obtain ⟨b,h⟩ := Nat.not_odd_iff_even.mp no
    apply nd
    exact ⟨b,by rw [ee,h]; ring⟩
  exact ⟨u*r,ou.mul ro,ee⟩

/-- An entire infinite family of possible orders is excluded for a powerful
core having fewer than eight prime occurrences. -/
theorem active_order_excludes_small_core {a c u : ℕ} {S : Finset ℕ}
    (hc : Odd c) (powc : ∀ p∈c.primeFactors,2≤c.factorization p)
    (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
       (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) (ou : Odd u)
    (slot : 60*u∈(2*a).divisors \ a.divisors) : 8≤c.primeFactorsList.length := by
  obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp slot
  have nz : a≠0 := by
    intro eq
    simp [eq] at yes
  have nd : ¬60*u∣a := fun div=>no (Nat.mem_divisors.mpr ⟨div,nz⟩)
  obtain ⟨t,ot,eq⟩ := odd_multiple_from_slot ou (Nat.dvd_of_mem_divisors yes) nd
  exact eight_core_occurrences hc powc ot eq pr bal

/-- Direct version for any prime divisor of the binary source of a completion. -/
theorem root_order_excludes_small_core {a c p u : ℕ} {S : Finset ℕ}
    (hc : Odd c) (powc : ∀ r∈c.primeFactors,2≤c.factorization r)
    (pr : ∀ r∈S,r.Prime ∧ ¬r∣2^a*c)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
       (∏ r∈S,(1+r))=(2*(2^a*c))*(∏ r∈S,r))
    (ha : 0<a) (pp : p.Prime) (seed : p∣2^a+1)
    (ou : Odd u) (ord : orderOf (2 : ZMod p)=60*u) : 8≤c.primeFactorsList.length := by
  have po : 2<p := by
    have n2 : p≠2 := by
      rintro rfl
      have ev := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) ha.ne'
      exact (Nat.not_even_iff_odd.mpr ev.add_one) (even_iff_two_dvd.mpr seed)
    exact lt_of_le_of_ne pp.two_le n2.symm
  have hneg : (-1 : ZMod p)≠1 := by
    intro eq
    have two : (2 : ZMod p)=0 := by linear_combination -eq
    have d : p∣(2:ℕ) := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using two)
    exact (not_le_of_gt po) (Nat.le_of_dvd (by decide) d)
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr seed
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at z
  have eq := eq_neg_of_add_eq_zero_left z
  have dv : orderOf (2 : ZMod p)∣2*a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,eq]
    norm_num
  have nd : ¬orderOf (2 : ZMod p)∣a :=
    fun h => hneg (eq.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  apply active_order_excludes_small_core hc powc pr bal ou
  rw [←ord]
  exact Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dv,by positivity⟩,
    fun h=>nd (Nat.dvd_of_mem_divisors h)⟩

end OrderSixty
#print axioms OrderSixty.active_order_excludes_small_core
#print axioms OrderSixty.root_order_excludes_small_core
