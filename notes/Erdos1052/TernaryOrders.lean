import Mathlib

/-! The two simultaneous collision-free ternary-star roots force five
prime occurrences in any odd core supporting the complete balance. The
prime certificates for their order factors come from SimultaneousStars.lean. -/

set_option maxRecDepth 20000

namespace OddBlocks.TernarySources
open Finset ArithmeticFunction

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

private theorem prime2106857 : Nat.Prime 2106857 := by
  refine prime_cert 2106857 3 [2, 2, 2, 53, 4969] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl <;> first | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime21817 : Nat.Prime 21817 := by
  refine prime_cert 21817 7 [2, 2, 2, 3, 3, 3, 101] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl <;> first | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime73305121 : Nat.Prime 73305121 := by
  refine prime_cert 73305121 26 [2, 2, 2, 2, 2, 3, 5, 7, 21817] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl <;> first | exact prime21817 | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime733051211 : Nat.Prime 733051211 := by
  refine prime_cert 733051211 2 [2, 5, 73305121] (by decide) ?_ (by reduce_mod_char) ?_
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl <;> first | exact prime73305121 | norm_num1
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem order_cert (x n : ℕ) (L : List ℕ) (n0 : 0<n)
    (eq : n=L.prod) (pr : ∀ p∈L, p.Prime) (one : (2 : ZMod x)^n=1)
    (rest : ∀ p∈L, (2 : ZMod x)^(n/p)≠1) : orderOf (2 : ZMod x)=n := by
  exact orderOf_eq_of_pow_and_pow_div_prime n0 one
    (fun p hp dv => rest p (prime_mem_factors hp L pr (eq ▸ dv)))

theorem first_order : orderOf (2 : ZMod 227540557) = 75846852 := by
  refine order_cert _ _ [2, 2, 3, 3, 2106857] (by decide) (by decide) ?_ (by reduce_mod_char) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with rfl|rfl|rfl <;> first | exact prime2106857 | exact prime733051211 | norm_num1
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with rfl|rfl|rfl <;> reduce_mod_char <;> decide

theorem second_order : orderOf (2 : ZMod 272695050493) = 90898350164 := by
  refine order_cert _ _ [2, 2, 31, 733051211] (by decide) (by decide) ?_ (by reduce_mod_char) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with rfl|rfl|rfl <;> first | exact prime2106857 | exact prime733051211 | norm_num1
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem layer_of_seed {p a : ℕ} (different : (-1 : ZMod p)≠1) (seed : p∣2^a+1) :
    orderOf (2 : ZMod p) ∣ 2*a ∧ ¬orderOf (2 : ZMod p)∣a := by
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr seed
  push_cast at z
  have neg := eq_neg_of_add_eq_zero_left z
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,neg]; norm_num
  · intro h
    exact different (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))

private theorem list_count (L : List ℕ) (pr : ∀ p∈L, p.Prime) : cardFactors L.prod=L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have pp := pr p (by simp)
    have tail (t : ℕ) (h : t∈L) := pr t (by simp [h])
    rw [List.prod_cons,cardFactors_mul pp.ne_zero (List.prod_pos (fun t h => (tail t h).pos)).ne',
      cardFactors_apply_prime pp,ih tail,List.length_cons,Nat.add_comm]


end OddBlocks.TernarySources
#print axioms OddBlocks.TernarySources.first_order
#print axioms OddBlocks.TernarySources.second_order
