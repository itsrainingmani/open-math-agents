import Mathlib

/-! A binary root with four nested smaller-child marks and four disjoint unary
larger arms. The complete fourteen-vertex payout is a power of two. The
certificate concerns the arithmetic tree and its binary source. -/
namespace NestedForkWitness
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



set_option maxRecDepth 12000 in
private theorem prime8191 : Nat.Prime 8191 := by
  refine prime_cert 8191 17 [2,3,3,5,7,13] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime8737 : Nat.Prime 8737 := by
  refine prime_cert 8737 5 [2,2,2,2,2,3,7,13] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime262111 : Nat.Prime 262111 := by
  refine prime_cert 262111 13 [2,3,5,8737] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime8737
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime524287 : Nat.Prime 524287 := by
  refine prime_cert 524287 3 [2,3,3,3,7,19,73] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime6933853 : Nat.Prime 6933853 := by
  refine prime_cert 6933853 2 [2,2,3,3,101,1907] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime6269 : Nat.Prime 6269 := by
  refine prime_cert 6269 2 [2,2,1567] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime12539 : Nat.Prime 12539 := by
  refine prime_cert 12539 2 [2,6269] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl
    · norm_num1
    · exact prime6269
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime16777183 : Nat.Prime 16777183 := by
  refine prime_cert 16777183 3 [2,3,223,12539] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime12539
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime2903 : Nat.Prime 2903 := by
  refine prime_cert 2903 5 [2,1451] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime563183 : Nat.Prime 563183 := by
  refine prime_cert 563183 5 [2,97,2903] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · exact prime2903
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime9463 : Nat.Prime 9463 := by
  refine prime_cert 9463 3 [2,3,19,83] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime321743 : Nat.Prime 321743 := by
  refine prime_cert 321743 5 [2,17,9463] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · exact prime9463
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime232661041352197 : Nat.Prime 232661041352197 := by
  refine prime_cert 232661041352197 2 [2,2,3,107,321743,563183] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime321743
    · exact prime563183
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime4019 : Nat.Prime 4019 := by
  refine prime_cert 4019 2 [2,7,7,41] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime148829 : Nat.Prime 148829 := by
  refine prime_cert 148829 2 [2,2,29,1283] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime297659 : Nat.Prime 297659 := by
  refine prime_cert 297659 2 [2,148829] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl
    · norm_num1
    · exact prime148829
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime93813181076821 : Nat.Prime 93813181076821 := by
  refine prime_cert 93813181076821 6 [2,2,3,5,1307,4019,297659] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime4019
    · exact prime297659
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime562879086460927 : Nat.Prime 562879086460927 := by
  refine prime_cert 562879086460927 3 [2,3,93813181076821] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · exact prime93813181076821
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime244021 : Nat.Prime 244021 := by
  refine prime_cert 244021 10 [2,2,3,5,7,7,83] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime58076999 : Nat.Prime 58076999 := by
  refine prime_cert 58076999 7 [2,7,17,244021] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime244021
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime12041 : Nat.Prime 12041 := by
  refine prime_cert 12041 3 [2,2,2,5,7,43] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime24083 : Nat.Prime 24083 := by
  refine prime_cert 24083 2 [2,12041] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl
    · norm_num1
    · exact prime12041
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime6841 : Nat.Prime 6841 := by
  refine prime_cert 6841 22 [2,2,2,3,3,5,19] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime2601281 : Nat.Prime 2601281 := by
  refine prime_cert 2601281 3 [2,2,2,2,2,2,5,11,739] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime2237 : Nat.Prime 2237 := by
  refine prime_cert 2237 2 [2,2,13,43] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime31319 : Nat.Prime 31319 := by
  refine prime_cert 31319 7 [2,7,2237] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · exact prime2237
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime325878078557 : Nat.Prime 325878078557 := by
  refine prime_cert 325878078557 2 [2,2,31319,2601281] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl
    · norm_num1
    · exact prime31319
    · exact prime2601281
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
private theorem prime261920068822745214518572213237 : Nat.Prime 261920068822745214518572213237 := by
  refine prime_cert 261920068822745214518572213237 13 [2,2,3,7,6841,24083,58076999,325878078557] (by decide) ?_ (by reduce_mod_char) ?_
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime6841
    · exact prime24083
    · exact prime58076999
    · exact prime325878078557
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

abbrev S : Finset ℕ := {7,31,61,127,1777,1951,8191,262111,524287,6933853,16777183,232661041352197,562879086460927,261920068822745214518572213237}
abbrev marks : List (ℕ×ℕ) := [(261920068822745214518572213237,232661041352197),(232661041352197,6933853),(6933853,1777),(1777,7)]

theorem primes : ∀ p∈S,p.Prime := by
  intro p hp
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime8191
  · exact prime262111
  · exact prime524287
  · exact prime6933853
  · exact prime16777183
  · exact prime232661041352197
  · exact prime562879086460927
  · exact prime261920068822745214518572213237

/-- Every shift, including all terminal shifts. -/
theorem complete_shifts :
  7+1=(2:ℕ)^3 ∧
  31+1=(2:ℕ)^5 ∧
  61+1=(2:ℕ)^1*31 ∧
  127+1=(2:ℕ)^7 ∧
  1777+1=(2:ℕ)^1*7*127 ∧
  1951+1=(2:ℕ)^5*61 ∧
  8191+1=(2:ℕ)^13 ∧
  262111+1=(2:ℕ)^5*8191 ∧
  524287+1=(2:ℕ)^19 ∧
  6933853+1=(2:ℕ)^1*1777*1951 ∧
  16777183+1=(2:ℕ)^5*524287 ∧
  232661041352197+1=(2:ℕ)^1*6933853*16777183 ∧
  562879086460927+1=(2:ℕ)^31*262111 ∧
  261920068822745214518572213237+1=(2:ℕ)^1*232661041352197*562879086460927 := by decide

/-- The nested marks need no external odd divisor in this local payout. -/
theorem payout : 261920068822745214518572213237*(∏ p∈S,(p+1))=2^98*(∏ p∈S,p) := by decide

theorem four_nested :
    marks.length=4 ∧
    (∀ e∈marks,e.1∈S ∧ e.2∈S ∧ e.2∣1+e.1 ∧
      e.1%3=1 ∧ (1+e.1)%4=2 ∧ 2*e.2*(e.2+2)≤1+e.1 ∧
      ∃ s∈S, e.2<s ∧ s∣1+e.1) ∧
    marks.IsChain (fun e f => Relation.ReflTransGen
      (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣1+x) e.2 f.1 ∧ f.2^2≤e.2) := by
  refine ⟨rfl,?_,?_⟩
  · intro e he
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,562879086460927,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,16777183,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,1951,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,127,by decide,by decide,by decide⟩
  · simp only [marks,List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨⟨.refl,by decide⟩,⟨.refl,by decide⟩,⟨.refl,by decide⟩⟩

set_option maxRecDepth 16000 in
/-- The root occurs once, with no other tree prime in the binary source, on
an infinite arithmetic progression of exponents. -/
theorem isolated_source (j : ℕ) :
    let m := 261920068822745214518572213237*(∏ p∈S,p)
    Nat.gcd (2^(130960034411372607259286106618+j*m.totient)+1) m = 261920068822745214518572213237 := by
  intro m
  have em : m=6856449069588786139550166329587171729450021860885886202177729541726850505549634587043121170783764634556895141541192778500875281939 := by decide
  have raw : Nat.ModEq m (2^130960034411372607259286106618) 6089247543169597455347480861084984235492653406090652116564792372559764358152903064053220880815658964715995982160344057275026032755 := by
    rw [em]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    reduce_mod_char
  exact periodic_seed (by rw [em]; decide) raw (by rw [em]; decide) j

end NestedForkWitness
#print axioms NestedForkWitness.primes
#print axioms NestedForkWitness.complete_shifts
#print axioms NestedForkWitness.four_nested
#print axioms NestedForkWitness.payout
#print axioms NestedForkWitness.isolated_source
