import FixedCoreFinal
import TernaryOrders

/-! The complete balance charges the odd-order parts of two simultaneous ternary roots to five slots. -/
namespace OddBlocks.TernarySources
open Finset ArithmeticFunction
private theorem binary_seed_layer {p a : ℕ} (different : (-1 : ZMod p)≠1) (seed : p∣2^a+1) :
    orderOf (2 : ZMod p) ∣ 2*a ∧ ¬orderOf (2 : ZMod p)∣a := by
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr seed
  push_cast at z
  have neg := eq_neg_of_add_eq_zero_left z
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,neg]; norm_num
  · intro h
    exact different (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))



/-- A product of nontrivial odd labels dividing the exponent pays for every
label once if two distinct odd primes occur in the product. -/
private theorem list_budget {a c : ℕ} {S : Finset ℕ} (L : List ℕ)
    (ha : 0<a) (hc : Odd c) (lt : ∀ r∈L, 1<r) (odd : ∀ r∈L, Odd r)
    (d3 : 3∣L.prod) (d31 : 31∣L.prod) (div : L.prod∣a)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) :
    L.length ≤ cardFactors c := by
  have pay := fixed_core_mixed_exact ha hc (by decide : (31:ℕ).Prime) (by decide) (by decide)
    (by decide : (3:ℕ).Prime) (by decide) (by decide) (d31.trans div) (d3.trans div) hs bal
  have ol : Odd L.prod := List.prod_induction Odd (fun _ _ => Odd.mul) odd_one odd
  have dd : L.prod∣ordCompl[2] a := by
    apply ((Nat.coprime_two_right.mpr ol).pow_right (a.factorization 2)).dvd_of_dvd_mul_left
    rwa [Nat.ordProj_mul_ordCompl_eq_self]
  obtain ⟨k,eq⟩ := dd
  have kn : k≠0 := by rintro rfl; rw [Nat.mul_zero] at eq; exact (Nat.ordCompl_pos 2 ha.ne').ne' eq
  have lengths (A : List ℕ) (gt : ∀ r∈A,1<r) : A.length ≤ cardFactors A.prod := by
    induction A with
    | nil => simp
    | cons x A ih =>
      have tail (q : ℕ) (h : q∈A) : 1<q := gt q (by simp [h])
      have low := ih tail
      have hx := gt x (by simp)
      have cost : 0<cardFactors x := by
        by_contra! z
        rcases cardFactors_eq_zero_iff_eq_zero_or_one.mp (Nat.eq_zero_of_le_zero z) with e|e <;> omega
      rw [List.length_cons,List.prod_cons,cardFactors_mul (by omega : x≠0)
        (List.prod_pos (fun q h => by have := tail q h; omega)).ne']
      omega
  rw [eq,cardFactors_mul ol.pos.ne' kn] at pay
  exact (lengths L lt).trans (by omega)

theorem simultaneous_five {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (first : 227540557∣2^a+1) (second : 272695050493∣2^a+1)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) :
    5 ≤ cardFactors c := by
  have a1 := (binary_seed_layer (by decide : (-1:ZMod 227540557)≠1) first).1
  have a2 := (binary_seed_layer (by decide : (-1:ZMod 272695050493)≠1) second).1
  rw [first_order] at a1
  rw [second_order] at a2
  have d1 : 18961713∣a := (by decide : 18961713∣37923426).trans
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) a1)
  have d2 : 22724587541∣a := (by decide : 22724587541∣45449175082).trans
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) a2)
  let L : List ℕ := [3,3,31,2106857,733051211]
  have sep : L.prod=18961713*22724587541 := by decide
  have joint : L.prod∣a := sep ▸ (by decide : Nat.Coprime 18961713 22724587541).mul_dvd_of_dvd_of_dvd d1 d2
  exact list_budget L ha hc (by decide) (by decide) (by decide) (by decide) joint hs bal

end OddBlocks.TernarySources
#print axioms OddBlocks.TernarySources.simultaneous_five
