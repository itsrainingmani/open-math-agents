import MinusLayerForks

/-! An internal charge in the larger sibling of a clean fork. -/
namespace MersenneTerminals
open Finset

/-- At every exponent in this progression the larger sibling 487 is a
nonterminal witness in the odd divisor layer d=243. Its sole Mersenne
leaf 31 never divides 2^a−1. The root is present once in the binary
source and none of the lower support occurs there. -/
theorem larger_sibling_example (j : ℕ) :
    let p := 147073
    let S : Finset ℕ := {147073,151,19,5,3,487,61,31}
    let m := p^2*151*19*5*3*487*61*31
    let a := 1489104+43801398518400*j
    (∀ z∈S,z.Prime) ∧ p+1=2*151*487 ∧ 151<487 ∧
    487+1=2^3*61 ∧ 61+1=2*31 ∧ 31+1=2^5 ∧
    p*(∏ z∈S,(1+z))=2^18*(∏ z∈S,z) ∧
    Nat.gcd (2^a+1) m=p ∧ 243∣ordCompl[2] a ∧ ¬31∣mersenne a ∧
    487∣mersenne 243 ∧ 487^27 < mersenne 243 ∧ mersenne 243 ≤ 487^28 ∧
    487∈minusSlots S a 28 := by
  intro p S m a
  have step : Nat.ModEq m (2^43801398518400) 1 := by
    rw [show m=857251393770332523255 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    reduce_mod_char
  have base : Nat.ModEq m (2^1489104) 383082273492018063541 := by
    rw [show m=857251393770332523255 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    reduce_mod_char
  have rx : Nat.ModEq m (2^a) 383082273492018063541 := by
    dsimp only [a]
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using base.mul (step.pow j)
  have index : 243∣ordCompl[2] a := by
    apply (show Nat.Coprime 243 2 by decide).pow_right (a.factorization 2) |>.dvd_of_dvd_mul_left
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact ⟨6128+180252668800*j,by dsimp only [a]; ring⟩
  have out : ¬31∣mersenne a := by
    intro dv
    have v := (mersenne_dvd_iff 5 a).mp dv
    dsimp only [a] at v
    omega
  have apos : 0<a := by dsimp only [a]; omega
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,by decide,
    (rx.add_right 1).gcd_eq.trans (by decide),index,out,by decide,by decide,by decide,?_⟩
  · simp only [S,mem_insert,mem_singleton]
    rintro z (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num1
  · exact mem_biUnion.mpr ⟨243,Nat.mem_divisors.mpr ⟨index,(Nat.ordCompl_pos 2 apos.ne').ne'⟩,
      mem_filter.mpr ⟨by decide,by decide,by decide⟩⟩

end MersenneTerminals
#print axioms MersenneTerminals.larger_sibling_example
