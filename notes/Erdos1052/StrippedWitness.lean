import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4
import Mathlib

/-! Seven distinct minimal bases for one normalized denominator. The
example concerns the stripped balance in R4.H1, with d=81 and k=7. -/

namespace StrippedWitness

def balance (a : ℕ) : Prop :=
  max 5 7≤a ∧ ∃ T : Finset ℕ, (∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣81) ∧
    (2^a+1)*(∏p∈T,(1+p))=2^(a+1-7)*81*(∏p∈T,p)

def candidates : Finset ℕ := {9,11,13,15,16,17,19}

set_option maxRecDepth 10000 in
private theorem check_bases {a : ℕ} (mem : a∈candidates) : balance a := by
  simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,{5,19},by decide,by decide⟩
  · exact ⟨by decide,{5,19,683},by decide,by decide⟩
  · exact ⟨by decide,{5,19,683,2731},by decide,by decide⟩
  · exact ⟨by decide,{7,11,83,331},by decide,by decide⟩
  · exact ⟨by decide,{7,11,83,331,65537},by norm_num [Finset.forall_mem_insert],by decide⟩
  · exact ⟨by decide,{7,11,83,331,43691},by norm_num [Finset.forall_mem_insert],by decide⟩
  · exact ⟨by decide,{7,11,83,331,43691,174763},by norm_num [Finset.forall_mem_insert],by decide⟩

/-- All parent assumptions, the size of the available odd denominator,
and seven different minimal stripped bases are simultaneous. -/
theorem seven_minimal_at_81 :
    Odd (81:ℕ) ∧ 1<(81:ℕ) ∧ 81<(2:ℕ)^7 ∧ (2:ℕ)^7<2*81 ∧
    (81:ℕ).primeFactors.card=1 ∧
    (¬∃ A : Finset ℕ, A⊆(81:ℕ).primeFactors ∧
      2^7*(∏q∈A,q) = 81*(∏q∈A,(q+1))) ∧
    (81:ℕ).primeFactorsList.length=4 ∧ candidates.card=7 ∧
    ∀a∈candidates,balance a ∧ ∀b<a,(∃m : ℕ,Odd m ∧ a=b*m) → ¬balance b := by
  have one : (81:ℕ).primeFactors={3} :=
    Nat.primeFactors_prime_pow (by decide : 4≠0) (by decide : Nat.Prime 3)
  have length : (81:ℕ).primeFactorsList.length=4 := by
    change ((3:ℕ)^4).primeFactorsList.length=4
    rw [Nat.Prime.primeFactorsList_pow (by decide : Nat.Prime 3)]
    rfl
  refine ⟨by decide,by decide,by decide,by decide,by rw [one];rfl,?_,length,by decide,?_⟩
  · rintro ⟨A,sub,eq⟩
    rw [one] at sub
    have mem := Finset.mem_powerset.mpr sub
    have ps : ({3}:Finset ℕ).powerset={∅,{3}} := by decide
    rw [ps] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl <;> norm_num at eq
  · intro a member
    refine ⟨check_bases member,?_⟩
    intro b below ⟨m,om,eq⟩ base
    have low : 7≤b := base.1
    have upper : a<21 := by
      simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at member
      omega
    have proper : 1 < m := by
      by_contra! sm
      have := Nat.mul_le_mul_left b sm
      rw [Nat.mul_one,←eq] at this
      omega
    obtain ⟨t,ht⟩ := om
    have step : 3 ≤ m := by omega
    have product := Nat.mul_le_mul low step
    omega

end StrippedWitness
#print axioms StrippedWitness.seven_minimal_at_81
