import Mathlib

/-! The larger cone 487→61→31 on the eight-node fork of 147073 can also
avoid every positive and negative layer, with the same clean simple source. -/
namespace SignedEscape

/-- An unsigned test for simultaneous exclusion from every signed layer. -/
theorem avoids {a d z U : ℕ} (da : d∣a) (zu : z∣U) (zbig : 1<z)
    (cop : Nat.gcd (mersenne (2*a)) U = 1) :
    ¬ z∣mersenne d ∧ ¬ z∣2^d+1 := by
  have eq : (2^d+1)*(2^d-1)=mersenne (2*d) := by
    change (2^d+1)*(2^d-1)=2^(2*d)-1
    rw [Nat.mul_comm 2 d,pow_mul]
    simpa only [one_pow] using (Nat.pow_two_sub_pow_two (2^d) 1).symm
  have both : (2^d+1)∣mersenne (2*d) := ⟨2^d-1,eq.symm⟩
  have transfer : mersenne (2*d)∣mersenne (2*a) := Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul_left 2 da)
  have exclude (f : ℕ) (fd : f∣mersenne (2*a)) : ¬z∣f := by
    intro dz
    have one := Nat.dvd_gcd (dz.trans fd) zu
    rw [cop] at one
    exact Nat.not_dvd_of_pos_of_lt (by decide) zbig one
  exact ⟨exclude _ (Nat.pow_sub_one_dvd_pow_sub_one 2 (da.trans (dvd_mul_left ..))),exclude _ (both.trans transfer)⟩

theorem larger_cone_avoids (j : ℕ) :
    let p := 147073
    let m := p^2*151*19*5*3*487*61*31
    let a := 6128+43801398518400*j
    let U := 487*61*31
    Nat.gcd (2^a+1) m=p ∧ Nat.gcd (mersenne (2*a)) U=1 ∧
    ∀ d, d∣a → ∀ z∈({487,61,31}:Finset ℕ), ¬z∣mersenne d ∧ ¬z∣2^d+1 := by
  intro p m a U
  have cyc : Nat.ModEq m (2^43801398518400) 1 := by
    rw [show m=857251393770332523255 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    reduce_mod_char
  have base : Nat.ModEq m (2^6128) 589163500179819151846 := by
    rw [show m=857251393770332523255 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    reduce_mod_char
  have visit : Nat.ModEq m (2^a) 589163500179819151846 := by
    dsimp only [a]
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using base.mul (cyc.pow j)
  have side : Nat.ModEq U (2^a) 589163500179819151846 := visit.of_dvd (by decide)
  have square : Nat.ModEq U (2^(2*a)) (589163500179819151846^2) := by
    simpa only [Nat.mul_comm 2 a,pow_mul] using side.pow 2
  have minus := Nat.ModEq.sub_right (show 1≤2^(2*a) from one_le_pow₀ (by decide))
    (show 1≤589163500179819151846^2 by decide) square
  have cop : Nat.gcd (mersenne (2*a)) U=1 := minus.gcd_eq.trans (by decide)
  refine ⟨(visit.add_right 1).gcd_eq.trans (by decide),cop,?_⟩
  intro d da z hz
  have small : z∣U ∧ 1<z := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> decide
  exact avoids da small.1 small.2 cop
end SignedEscape
#print axioms SignedEscape.larger_cone_avoids
