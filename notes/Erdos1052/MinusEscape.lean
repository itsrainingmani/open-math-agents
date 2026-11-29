import MinusLayers

/-! Pure local fork configurations on both sides of the internal minus-layer estimate. -/
namespace MersenneTerminals
open Finset

private theorem periodic {m a r : ℕ} (h : Nat.Coprime 2 m) (v : Nat.ModEq m (2^a) r) (j : ℕ) :
    Nat.ModEq m (2^(a+j*Nat.totient m)) r := by
  have cycle : Nat.ModEq m (2^(j*Nat.totient m)) 1 := by
    rw [Nat.mul_comm j,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient h).pow j
  rw [pow_add]
  simpa only [mul_one] using v.mul cycle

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

#print axioms MersenneTerminals.escaped_example
