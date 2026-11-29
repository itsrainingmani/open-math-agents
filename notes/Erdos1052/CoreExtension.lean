import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1
import Mathlib

/-!
# Comparable exponents at one odd core

The common-multiplier theorem and the excluded residue classes at the end use
the exact balance for a finite set of simple odd primes. All graph edges record
an actual odd prime dividing the successor of another prime.

Graham's path argument and Rob Van's finite product lemma underlie the leaf
estimate. Sections 5–9 of @ubuwaits' fixed-core notes (commit 3956165ebd)
use Mersenne path losses to exclude individual cyclotomic layers. The present
comparison cancels two completions and applies a forced fresh leaf at every
intermediate exponent; a terminal of its upper tree is shared by all of them.
-/


/- Graham's path estimate. The finite-product proof below is due to Rob Van, upstream commit 47d2e792eb. -/

namespace UnitaryDyadic

open Finset
open scoped Classical

/-- A successor forest's Euler product is bounded by the product of its terminal charges.
    A leaf r has charge (r+1)/(r-1), the exact limiting upper bound for a single path
    whose successive vertices take the smallest permitted values. -/
theorem leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (large : ∀ r ∈ T, 1 < r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i+1)
    (uniq : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, r ∣ i+1 → r ∣ j+1 → i=j)
    (grow : ∀ r ∈ T, ∀ i ∈ T, r ∣ i+1 → 2*r ≤ i+1) :
    ∏ r ∈ T, (((r:ℚ)+1)/r) ≤ ∏ r ∈ E, (((r:ℚ)+1)/(r-1)) := by
  classical
  let I := T \ E
  let u (r : ℕ) : ℚ := (r+1)/r
  let v (r : ℕ) : ℚ := (r+1)/(r-1)
  let w (r : ℕ) : ℚ := r/(r-1)
  choose! f hf using child
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj he
    exact uniq _ (hf i hi).1 _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1
      (hf i hi).2 (he ▸ (hf j hj).2)
  have inc : I.image f ⊆ T := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (hf i hi).1
  have pos {r : ℕ} (hr : r ∈ T) : (1:ℚ) < r := by exact_mod_cast large r hr
  have wone {r : ℕ} (hr : r ∈ T) : 1 ≤ w r := by
    have h := pos hr
    exact (le_div_iff₀ (by linarith : 0 < (r:ℚ)-1)).mpr (by linarith)
  have bound (i : ℕ) (hi : i ∈ I) : v i ≤ w (f i) := by
    have h1 := pos (hf i hi).1
    have h2 := pos (mem_sdiff.mp hi).1
    have h3 : 2*(f i : ℚ) ≤ (i:ℚ)+1 := by
      exact_mod_cast grow _ (hf i hi).1 _ (mem_sdiff.mp hi).1 (hf i hi).2
    apply (div_le_div_iff₀ (by linarith : 0 < (i:ℚ)-1)
      (by linarith : 0 < (f i:ℚ)-1)).mpr
    nlinarith
  have paid : ∏ i ∈ I, v i ≤ ∏ r ∈ T, w r := calc
    _ ≤ ∏ i ∈ I, w (f i) := Finset.prod_le_prod (fun i hi => by
      have h := pos (mem_sdiff.mp hi).1; dsimp [v]; positivity) bound
    _ = ∏ r ∈ I.image f, w r := (Finset.prod_image inj).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le inc (fun r hr => (wone (inc hr)).trans' zero_le_one) (fun r hr _ => wone hr)
  have eq : (∏ r ∈ T, w r) * (∏ r ∈ T, u r) = ∏ r ∈ T, v r := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have h := pos hr
    dsimp [u,v,w]
    field_simp
  have hu : 0 ≤ ∏ r ∈ T, u r := by
    apply Finset.prod_nonneg; intro r hr; dsimp [u]; positivity
  have total := mul_le_mul_of_nonneg_right paid hu
  rw [eq] at total
  have split : (∏ r ∈ I, v r) * (∏ r ∈ E, v r) = ∏ r ∈ T, v r := Finset.prod_sdiff sub
  rw [← split] at total
  have vi : 0 < ∏ r ∈ I, v r := by
    apply Finset.prod_pos
    intro r hr
    have h := pos (mem_sdiff.mp hr).1
    dsimp [v]; positivity
  exact (le_of_mul_le_mul_left total vi)

/-- Bonferroni's product inequality for a finite list of retention factors. -/
theorem retention_loss (T : Finset ℕ) (f : ℕ → ℚ)
    (nonneg : ∀ r ∈ T, 0 ≤ f r) (atMostOne : ∀ r ∈ T, f r ≤ 1) :
    1 - ∏ r ∈ T, f r ≤ ∑ r ∈ T, (1 - f r) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    have hmem (r : ℕ) (hr : r ∈ T) : r ∈ insert x T := Finset.mem_insert_of_mem hr
    have old := ih (fun r hr => nonneg r (hmem r hr)) (fun r hr => atMostOne r (hmem r hr))
    have hprod : ∏ r ∈ T, f r ≤ 1 :=
      Finset.prod_le_one (fun r hr => nonneg r (hmem r hr)) (fun r hr => atMostOne r (hmem r hr))
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hxle := atMostOne x (Finset.mem_insert_self x T)
    nlinarith only [old, mul_nonneg (sub_nonneg.mpr hxle) (sub_nonneg.mpr hprod)]

/-- Every nonterminal has an odd prime child and every child has at most one
parent. The reciprocal loss is paid entirely by distinct terminal primes. -/
theorem leaf_loss (T E : Finset ℕ) (sub : E ⊆ T)
    (oddPrime : ∀ r ∈ T, r.Prime ∧ r ≠ 2)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i+1)
    (uniq : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, r ∣ i+1 → r ∣ j+1 → i=j) :
    1 - ∏ r ∈ T, ((r:ℚ)/(r+1)) ≤ ∑ r ∈ E, (2/((r:ℚ)+1)) := by
  classical
  have large (r : ℕ) (hr : r ∈ T) : 1 < r := (oddPrime r hr).1.one_lt
  have grow (r : ℕ) (hr : r ∈ T) (i : ℕ) (hi : i ∈ T) (dv : r ∣ i+1) : 2*r ≤ i+1 := by
    obtain ⟨t,ht⟩ := dv
    have ro := (oddPrime r hr).1.odd_of_ne_two (oddPrime r hr).2
    have io := (oddPrime i hi).1.odd_of_ne_two (oddPrime i hi).2
    have two : 2 ≤ t := by
      by_contra! small
      obtain ⟨a,ha⟩ := ro
      obtain ⟨b,hb⟩ := io
      rcases (show t=0 ∨ t=1 by omega) with h|h <;> subst t <;> simp at ht
      omega
    simpa [ht,Nat.mul_comm] using Nat.mul_le_mul_right r two
  have charge := leaf_product T E sub large child uniq grow
  have positive (r : ℕ) (hr : r ∈ T) : (1:ℚ) < r := by exact_mod_cast large r hr
  have prodpos : 0 < ∏ r ∈ T, (((r:ℚ)+1)/r) := by
    apply Finset.prod_pos
    intro r hr
    have := positive r hr
    positivity
  have inv := one_div_le_one_div_of_le prodpos charge
  simp only [one_div, ← Finset.prod_inv_distrib, inv_div] at inv
  have leaf (r : ℕ) (hr : r ∈ E) : 0 ≤ ((r:ℚ)-1)/(r+1) := by
    have h := positive r (sub hr)
    positivity
  have leafle (r : ℕ) (hr : r ∈ E) : ((r:ℚ)-1)/(r+1) ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℚ) < r+1)).mpr
    linarith
  have losses := retention_loss E (fun r => ((r:ℚ)-1)/(r+1)) leaf leafle
  refine (sub_le_sub_left inv 1).trans (losses.trans ?_)
  exact le_of_eq (Finset.sum_congr rfl fun r _ => by field_simp; ring)

/-- A finite odd-prime forest whose terminal successors are powers of two. -/
theorem mersenne_leaf_loss (T : Finset ℕ)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r) :
    1 - ∏ p ∈ T, ((p:ℚ)/(p+1)) ≤
      ∑ p ∈ T.filter (fun q => ∃ k : ℕ, 1+q = 2^k), (2/((p:ℚ)+1)) := by
  classical
  apply leaf_loss T _ (Finset.filter_subset _ _) oddPrime
  · intro p hp
    obtain ⟨hpT,hpN⟩ := Finset.mem_sdiff.mp hp
    simpa only [Nat.add_comm 1] using
      (closed p hpT).resolve_left (fun h => hpN (Finset.mem_filter.mpr ⟨hpT,h⟩))
  · simpa only [Nat.add_comm 1] using uniqueParent

end UnitaryDyadic

namespace UnitaryDyadic

open scoped Classical

/-- The dyadic mass of distinct odd indices starting at b. -/
theorem odd_geometric_tail (K : Finset ℕ) (b : ℕ)
    (large : ∀ k ∈ K, b ≤ k) (odd : ∀ k ∈ K, Odd k) :
    (∑ k ∈ K, (1/2 : ℚ)^k) ≤ (4/3 : ℚ)*(1/2 : ℚ)^b := by
  induction K using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert k K lower ih =>
    have hk : k ∈ insert k K := Finset.mem_insert_self k K
    have inc (r : ℕ) (hr : r ∈ K) : r ∈ insert k K := Finset.mem_insert_of_mem hr
    have step (r : ℕ) (hr : r ∈ K) : k+2 ≤ r := by
      obtain ⟨i,hi⟩ := odd k hk
      obtain ⟨j,hj⟩ := odd r (inc r hr)
      have := lower r hr
      omega
    have next := ih (k+2) step (fun r hr => odd r (inc r hr))
    have nmem : k ∉ K := fun h => (Nat.lt_irrefl k) (lower k h)
    rw [Finset.sum_insert nmem]
    rw [pow_add] at next
    have lepow := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num : (1/2 : ℚ) ≤ 1) (large k hk)
    linarith

/-- A Mersenne terminal above 2^d whose exponent differs from d+1 costs
part of a geometric tail with ratio 1/4, since its exponent is an odd prime. -/
theorem missing_first_leaf_charge (T : Finset ℕ) {d : ℕ}
    (hd : 2 ≤ d) (hT : ∀ p ∈ T, p.Prime) (large : ∀ p ∈ T, 2^d < p)
    (missing : 2^(d+1)-1 ∉ T) :
    (∑ p ∈ T.filter (fun q => ∃ k : ℕ, 1+q = 2^k), (2/((p:ℚ)+1))) ≤
      (2/3 : ℚ)*(1/2 : ℚ)^d := by
  classical
  let L := T.filter (fun q => ∃ k : ℕ, 1+q = 2^k)
  let j (p : ℕ) := (1+p).factorization 2
  have shape (p : ℕ) (hp : p ∈ L) : 1+p = 2^(j p) := by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
    have hj : j p = k := by
      dsimp only [j]
      rw [hk]
      exact Nat.factorization_pow_self Nat.prime_two
    rwa [hj]
  have indexes (p : ℕ) (hp : p ∈ L) : d+2 ≤ j p ∧ Odd (j p) := by
    have hpT := (Finset.mem_filter.mp hp).1
    have big := large p hpT
    have pow_gt : 2^d < (2:ℕ)^(j p) := by rw [← shape p hp]; omega
    have j_gt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp pow_gt
    have jb : j p ≠ d+1 := by
      intro e
      have val := shape p hp
      rw [e] at val
      exact missing (show 2^(d+1)-1 ∈ T from (by simpa [show 2^(d+1)-1 = p by omega] using hpT))
    have mers : mersenne (j p) = p := by
      dsimp only [mersenne]
      have := shape p hp
      omega
    have prime := Nat.Prime.of_mersenne (mers ▸ hT p hpT)
    exact ⟨by omega, prime.odd_of_ne_two (by omega)⟩
  have inj : Set.InjOn j L := by
    intro u hu v hv same
    have eq : 1+u = 1+v := (shape u hu).trans ((congrArg ((2:ℕ)^·) same).trans (shape v hv).symm)
    omega
  have all (k : ℕ) (hk : k ∈ L.image j) : d+2 ≤ k ∧ Odd k := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    exact indexes p hp
  have tail := odd_geometric_tail (L.image j) (d+2) (fun k hk => (all k hk).1) (fun k hk => (all k hk).2)
  rw [Finset.sum_image inj] at tail
  have total : (∑ p ∈ L, 2/((p:ℚ)+1)) = 2*(∑ p ∈ L, (1/2 : ℚ)^(j p)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have cast : 1+(p:ℚ) = 2^(j p) := by exact_mod_cast shape p hp
    rw [add_comm (p:ℚ) 1, cast, div_pow, one_pow]
    ring
  change (∑ p ∈ L, _) ≤ _
  rw [total]
  rw [pow_add] at tail
  linarith

/-- Between exponent d and at least 3d, the exact binary ratio incurs more
reciprocal loss than all Mersenne exponents strictly above d+1 can supply. -/
theorem extension_gap {d a : ℕ} (hd : 2 ≤ d) (ha : 3*d ≤ a) :
    (2/3 : ℚ)*(1/2 : ℚ)^d < 1 - ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) := by
  let y := (1/2:ℚ)^d
  let z := (1/2:ℚ)^a
  have yi : 0 < y := by dsimp only [y]; positivity
  have ye : y ≤ 1/4 := by
    calc y ≤ (1/2:ℚ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
         _ = 1/4 := by norm_num
  have cube : z ≤ y^3 := by
    dsimp only [z,y]
    rw [← pow_mul, Nat.mul_comm d]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have ratio : ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) = (1+z)/(1+y) := by
    dsimp only [z,y]
    simp only [div_pow, one_pow]
    field_simp
  rw [ratio]
  change 2/3*y < 1-(1+z)/(1+y)
  have base : (1+z)/(1+y) ≤ 1-y+y^2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1+y)).mpr
    nlinarith only [cube]
  nlinarith only [base, yi, mul_nonneg yi.le (sub_nonneg.mpr ye)]

/-- Fresh support in a nested extension at the same odd core must contain
the specific Mersenne prime with exponent d+1. -/
theorem forced_mersenne_in_extension {d a : ℕ} (T : Finset ℕ)
    (hd : 2 ≤ d) (ha : 3*d ≤ a) (large : ∀ p ∈ T, 2^d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    2^(d+1)-1 ∈ T := by
  classical
  by_contra missing
  have tree := mersenne_leaf_loss T oddPrime closed uniqueParent
  have charge := missing_first_leaf_charge T hd (fun p hp => (oddPrime p hp).1) large missing
  rw [ratio] at tree
  exact (not_lt_of_ge (tree.trans charge)) (extension_gap hd ha)

end UnitaryDyadic

namespace UnitaryDyadic
open scoped Classical

/-- Remove one terminal m before charging the remaining forest. If its only
possible parent is at least B*m-1, that path costs at most (1+2/B)/(m+1). -/
theorem prune_vertex (T : Finset ℕ) {m B : ℕ} (hm : m ∈ T) (hB : 0 < B)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, p ≠ m → (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (largeParent : ∀ p ∈ T, m ∣ 1+p → B*m ≤ 1+p) :
    1 - ∏ p ∈ T, ((p:ℚ)/(p+1)) ≤
      (1+2/(B:ℚ))/(m+1) + ∑ p ∈ (T.erase m).filter (fun q => ∃ k : ℕ, 1+q = 2^k),
        (2/((p:ℚ)+1)) := by
  classical
  let R := T.erase m
  let L := R.filter (fun q => ∃ k : ℕ, 1+q = 2^k)
  let W := R.filter (fun p => m ∣ 1+p)
  let w (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  let v (p : ℕ) : ℚ := p/((p:ℚ)+1)
  have sub : R ⊆ T := Finset.erase_subset _ _
  have tree : 1 - ∏ p ∈ R, v p ≤ ∑ p ∈ L ∪ W, w p := by
    apply leaf_loss R (L ∪ W) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (fun p hp => oddPrime p (sub hp))
    · intro p hp
      obtain ⟨hR,hn⟩ := Finset.mem_sdiff.mp hp
      have hL : p ∉ L := fun h => hn (Finset.mem_union_left W h)
      obtain ⟨q,hq,dv⟩ := (closed p (sub hR) (Finset.mem_erase.mp hR).1).resolve_left (fun h => hL (Finset.mem_filter.mpr ⟨hR,h⟩))
      have ne : q ≠ m := by
        rintro rfl
        exact hn (Finset.mem_union_right L (Finset.mem_filter.mpr ⟨hR,dv⟩))
      exact ⟨q,Finset.mem_erase.mpr ⟨ne,hq⟩,by simpa only [Nat.add_comm 1] using dv⟩
    · intro q hq p hp r hr h1 h2
      exact uniqueParent q (sub hq) p (sub hp) r (sub hr) (by simpa only [Nat.add_comm 1] using h1)
        (by simpa only [Nat.add_comm 1] using h2)
  have disj : Disjoint L W := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hw
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hp).2
    have dv := (Finset.mem_filter.mp hw).2
    rw [hk] at dv
    exact (oddPrime m hm).2 ((Nat.prime_dvd_prime_iff_eq (oddPrime m hm).1 Nat.prime_two).mp
      ((oddPrime m hm).1.dvd_of_dvd_pow dv))
  rw [Finset.sum_union disj] at tree
  have mpos : (0:ℚ) < m := by exact_mod_cast (oddPrime m hm).1.pos
  have Bpos : (0:ℚ) < B := by exact_mod_cast hB
  have parentCost : ∑ p ∈ W, w p ≤ 2/((B:ℚ)*m) := by
    by_cases non : W.Nonempty
    · obtain ⟨p,hp⟩ := non
      have sw : W = {p} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, ?_⟩
        intro r hr
        exact uniqueParent m hm r (sub (Finset.mem_filter.mp hr).1) p (sub (Finset.mem_filter.mp hp).1)
          (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hp).2
      rw [sw, Finset.sum_singleton]
      have big : (B:ℚ)*m ≤ (p:ℚ)+1 := by
        have n := largeParent p (sub (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
        rw [Nat.add_comm 1] at n
        exact_mod_cast n
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos Bpos mpos) big
    · rw [Finset.not_nonempty_iff_eq_empty.mp non, Finset.sum_empty]
      positivity
  have vl : 0 ≤ v m := by dsimp only [v]; positivity
  have vu : v m ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℚ) < m+1)).mpr
    linarith
  have weights : 0 ≤ ∑ p ∈ L, w p := Finset.sum_nonneg fun p _ => by dsimp only [w]; positivity
  have applyTree := mul_le_mul_of_nonneg_left (tree.trans (add_le_add le_rfl parentCost)) vl
  have exactCost : 1-v m+v m*(2/((B:ℚ)*m))=(1+2/(B:ℚ))/(m+1) := by
    dsimp only [v]
    field_simp
    ring
  have oldCharge := mul_le_mul_of_nonneg_right vu weights
  change 1 - ∏ p ∈ T, v p ≤ _ + ∑ p ∈ L, w p
  rw [← Finset.mul_prod_erase T v hm]
  change 1 - v m * (∏ p ∈ R, v p) ≤ _ + ∑ p ∈ L, w p
  linarith only [applyTree, exactCost, oldCharge]

theorem prune_one_terminal (T : Finset ℕ) {m B : ℕ} (hm : m ∈ T) (hB : 0 < B)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (largeParent : ∀ p ∈ T, m ∣ 1+p → B*m ≤ 1+p) :
    1 - ∏ p ∈ T, ((p:ℚ)/(p+1)) ≤
      (1+2/(B:ℚ))/(m+1) + ∑ p ∈ (T.erase m).filter (fun q => ∃ k : ℕ, 1+q = 2^k),
        (2/((p:ℚ)+1))  :=
  prune_vertex T hm hB oddPrime (fun p hp _ => closed p hp) uniqueParent largeParent

/-- Uniform bound for the reciprocal loss charges of distinct Mersenne leaves
when all their odd exponents are at least b. -/
private theorem tail_charge_from (L : Finset ℕ) (b : ℕ)
    (shape : ∀ p ∈ L, ∃ k : ℕ, b ≤ k ∧ Odd k ∧ 1+p = 2^k) :
    (∑ p ∈ L, 2/((p:ℚ)+1)) ≤ (8/3 : ℚ)*(1/2 : ℚ)^b := by
  classical
  choose! j jb jo js using shape
  have inj : Set.InjOn j L := by
    intro u hu v hv same
    have eq : 1+u = 1+v := (js u hu).trans ((congrArg ((2:ℕ)^·) same).trans (js v hv).symm)
    omega
  have indexes (k : ℕ) (hk : k ∈ L.image j) : b ≤ k ∧ Odd k := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨jb p hp, jo p hp⟩
  have cost := odd_geometric_tail (L.image j) b (fun k hk => (indexes k hk).1) (fun k hk => (indexes k hk).2)
  rw [Finset.sum_image inj] at cost
  have total : (∑ p ∈ L, 2/((p:ℚ)+1)) = 2*(∑ p ∈ L, (1/2 : ℚ)^(j p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have cast : 1+(p:ℚ) = 2^(j p) := by exact_mod_cast js p hp
    rw [add_comm (p:ℚ) 1,cast,div_pow,one_pow]
    ring
  linarith only [total,cost]

/-- The first fresh Mersenne leaf must have a parent with quotient two, four,
or six. A quotient at least eight leaves too large a gap to reach the target. -/
theorem short_parent_in_extension {d a : ℕ} (T : Finset ℕ)
    (hd : 5 ≤ d) (ha : 3*d ≤ a) (large : ∀ p ∈ T, 2^d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    let m := 2^(d+1)-1
    ∃ p ∈ T, m ∣ 1+p ∧ 1+p < 8*m := by
  classical
  intro m
  have hm := forced_mersenne_in_extension T (by omega : 2 ≤ d) ha large oddPrime closed uniqueParent ratio
  change m ∈ T at hm
  have mshape : 1+m = 2^(d+1) := by
    dsimp only [m]
    have h : 0 < (2:ℕ)^(d+1) := by positivity
    omega
  have modd : Odd (d+1) :=
    (Nat.Prime.of_mersenne (show (mersenne (d+1)).Prime from (oddPrime m hm).1)).odd_of_ne_two (by omega)
  by_contra! h
  have far := prune_one_terminal T hm (by decide : 0 < 8) oddPrime closed uniqueParent h
  let L := (T.erase m).filter (fun q => ∃ k : ℕ, 1+q = 2^k)
  have more (p : ℕ) (hp : p ∈ L) : ∃ k : ℕ, d+3 ≤ k ∧ Odd k ∧ 1+p=2^k := by
    obtain ⟨hr,k,pow⟩ := Finset.mem_filter.mp hp
    obtain ⟨ne,hpT⟩ := Finset.mem_erase.mp hr
    have dl : d < k := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [← pow]
      have := large p hpT
      omega
    have pk : k.Prime := Nat.Prime.of_mersenne (by
      have eq : mersenne k=p := by dsimp only [mersenne]; omega
      exact eq ▸ (oddPrime p hpT).1)
    have ko := pk.odd_of_ne_two (by omega)
    have nk : k ≠ d+1 := by rintro rfl; omega
    refine ⟨k,?_,ko,pow⟩
    obtain ⟨u,hu⟩ := modd
    obtain ⟨v,hv⟩ := ko
    omega
  have tail := tail_charge_from L (d+3) more
  let y := (1/2:ℚ)^d
  let z := (1/2:ℚ)^a
  have yi : 0 < y := by dsimp only [y]; positivity
  have ye : y ≤ 1/32 := by
    calc y ≤ (1/2:ℚ)^5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
         _ = 1/32 := by norm_num
  have cube : z ≤ y^3 := by
    dsimp only [z,y]
    rw [← pow_mul,Nat.mul_comm d]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have reform : ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) = (1+z)/(1+y) := by
    dsimp only [z,y]
    simp only [div_pow,one_pow]
    field_simp
  have gt : (23/24:ℚ)*y < 1 - (1+z)/(1+y) := by
    have base : (1+z)/(1+y) ≤ 1-y+y^2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1+y)).mpr
      nlinarith only [cube]
    nlinarith only [base,yi,mul_nonneg yi.le (sub_nonneg.mpr ye)]
  have charge : (1+2/(8:ℚ))/((m:ℚ)+1) = (5/8:ℚ)*y := by
    have cast : 1+(m:ℚ) = 2^(d+1) := by exact_mod_cast mshape
    rw [add_comm (m:ℚ) 1,cast,pow_succ]
    dsimp only [y]
    simp only [div_pow,one_pow]
    field_simp
    ring
  simp only [Nat.cast_ofNat] at far
  rw [ratio,reform,charge] at far
  rw [pow_add] at tail
  change 1-(1+z)/(1+y) ≤ (5/8)*y + ∑ p ∈ L, _ at far
  change (∑ p ∈ L, _) ≤ (8/3)*(y*(1/2:ℚ)^3) at tail
  linarith only [far,tail,gt]

end UnitaryDyadic

namespace UnitaryDyadic

/-- If every fresh shift avoids the old prime 3, the small parent of the
first Mersenne leaf has exactly twice that leaf as its successor. -/
theorem forced_second_prime {d a : ℕ} (T : Finset ℕ)
    (hd : 5 ≤ d) (ha : 3*d ≤ a) (large : ∀ p ∈ T, 2^d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (avoidThree : ∀ p ∈ T, ¬ 3 ∣ 1+p)
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    2^(d+2)-3 ∈ T := by
  let m := 2^(d+1)-1
  have hm : m ∈ T := forced_mersenne_in_extension T (by omega) ha large oddPrime closed uniqueParent ratio
  have mpos := (oddPrime m hm).1.pos
  have mprime := (oddPrime m hm).1
  have modd := mprime.odd_of_ne_two (oddPrime m hm).2
  have expOdd : Odd (d+1) :=
    (Nat.Prime.of_mersenne (show (mersenne (d+1)).Prime from mprime)).odd_of_ne_two (by omega)
  have mshape : 1+m = 2^(d+1) := by
    dsimp only [m]
    have h : 0 < (2:ℕ)^(d+1) := by positivity
    omega
  have twoMod : 2^(d+1) ≡ 2 [MOD 3] := by
    obtain ⟨j,hj⟩ := expOdd
    rw [hj,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using ((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j).mul_right 2
  have mres : m%3=1 := by change 2^(d+1)%3=2%3 at twoMod; omega
  obtain ⟨p,hp,dvd,small⟩ := short_parent_in_extension T hd ha large oddPrime closed uniqueParent ratio
  change m ∣ 1+p at dvd
  change 1+p < 8*m at small
  obtain ⟨k,hk⟩ := dvd
  have kbelow : k < 8 := by
    apply (Nat.mul_lt_mul_left mpos).mp
    simpa only [←hk,Nat.mul_comm m 8] using small
  have kpos : 0 < k := by
    by_contra! zero
    simp [show k=0 by omega] at hk
  have keven : Even k := by
    rcases Nat.even_or_odd k with he | ho
    · exact he
    · have prodOdd := modd.mul ho
      rw [←hk] at prodOdd
      have shiftEven : Even (1+p) := by simpa [Nat.add_comm 1] using ((oddPrime p hp).1.odd_of_ne_two (oddPrime p hp).2).add_one
      exact ((Nat.not_even_iff_odd.mpr prodOdd) shiftEven).elim
  have eq : k=2 ∨ k=4 ∨ k=6 := by obtain ⟨t,ht⟩ := keven; omega
  rcases eq with eq | eq | eq
  · rw [eq] at hk
    have power : (2:ℕ)^(d+2)= (2^(d+1))*2 := pow_succ 2 (d+1)
    have result : 2^(d+2)-3=p := by omega
    simpa only [result] using hp
  · rw [eq] at hk
    have divides3 : 3 ∣ p := by omega
    have deq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (oddPrime p hp).1).mp divides3
    have big := large p hp
    have pd : 2^2 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [eq] at hk
    exact (avoidThree p hp (show 3 ∣ 1+p by omega)).elim

/-- Every putative extension of an exponent congruent to six modulo ten forces
a multiple of eleven, larger than eleven, to be a prime. -/
theorem composite_second_of_six_mod_ten {d : ℕ} (res : d % 10 = 6) :
    ¬ (2^(d+2)-3).Prime := by
  have de : d+2 = 10*(d/10)+8 := by omega
  have cong : (2:ℕ)^(d+2) ≡ 3 [MOD 11] := by
    rw [de, pow_add, pow_mul]
    have one := ((show (2:ℕ)^10 ≡ 1 [MOD 11] by decide).pow (d/10)).mul_right ((2:ℕ)^8)
    apply (one.trans ?_)
    simpa only [one_pow,one_mul] using (show (2:ℕ)^8 ≡ 3 [MOD 11] by decide)
  have size : 2^8 ≤ (2:ℕ)^(d+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have dv : 11 ∣ 2^(d+2)-3 := by
    change 2^(d+2)%11 = 3%11 at cong
    omega
  intro prime
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) prime).mp dv
  omega

end UnitaryDyadic

namespace UnitaryDyadic
open scoped Classical

/-- In the absence of a second short Mersenne leaf, the reciprocal loss forces
the next doubling edge of the fresh path. -/
theorem forced_third_of_missing_second_leaf {d a : ℕ} (T : Finset ℕ)
    (hd : 5 ≤ d) (ha : 3*d ≤ a) (large : ∀ p ∈ T, 2^d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (avoidThree : ∀ p ∈ T, ¬ 3 ∣ 1+p) (missingLeaf : 2^(d+3)-1 ∉ T)
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    2^(d+3)-7 ∈ T := by
  classical
  let m := 2^(d+1)-1
  let p := 2*m-1
  have hm : m ∈ T := forced_mersenne_in_extension T (by omega) ha large oddPrime closed uniqueParent ratio
  have mshape : 1+m = 2^(d+1) := by
    dsimp only [m]
    have h : 0 < (2:ℕ)^(d+1) := by positivity
    omega
  have mlarge := (oddPrime m hm).1.one_lt
  have pshape : 1+p = 2*m := by dsimp only [p]; omega
  have p2 : (2:ℕ)^(d+2) = 2^(d+1)*2 := pow_succ 2 (d+1)
  have p3 : (2:ℕ)^(d+3) = 2^(d+2)*2 := pow_succ 2 (d+2)
  have ep : p = 2^(d+2)-3 := by omega
  have hp : p ∈ T := ep ▸ forced_second_prime T hd ha large oddPrime closed uniqueParent avoidThree ratio
  have mdiv : m ∣ 1+p := ⟨2,by omega⟩
  let R := T.erase m
  have hpR : p ∈ R := Finset.mem_erase.mpr ⟨by omega,hp⟩
  have Rsub : R ⊆ T := Finset.erase_subset m T
  have closedR (r : ℕ) (hr : r ∈ R) (ne : r ≠ p) :
      (∃ k : ℕ, 1+r=2^k) ∨ ∃ q ∈ R, q ∣ 1+r := by
    rcases closed r (Rsub hr) with leaf | ⟨q,hq,dv⟩
    · exact Or.inl leaf
    · refine Or.inr ⟨q, Finset.mem_erase.mpr ⟨?_,hq⟩,dv⟩
      intro eq
      subst q
      exact ne (uniqueParent m hm r (Rsub hr) p hp dv mdiv)
  by_contra missing
  have bigParent (r : ℕ) (hr : r ∈ R) (dv : p ∣ 1+r) : 4*p ≤ 1+r := by
    have po := (oddPrime p hp).1.odd_of_ne_two (oddPrime p hp).2
    have twoDiv : 2 ∣ 1+r := by
      simpa only [← even_iff_two_dvd,Nat.add_comm 1] using
        ((oddPrime r (Rsub hr)).1.odd_of_ne_two (oddPrime r (Rsub hr)).2).add_one
    have cop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
      (by simpa only [← even_iff_two_dvd] using Nat.not_even_iff_odd.mpr po)
    obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd twoDiv dv
    have low : 2 ≤ k := by
      by_contra! low
      rcases (show k=0 ∨ k=1 by omega) with e|e
      · simp only [e, Nat.mul_zero] at hk
        omega
      · simp only [e, Nat.mul_one] at hk
        have eq : 2^(d+3)-7 = r := by omega
        exact missing (eq ▸ Rsub hr)
    calc 4*p = (2*p)*2 := by ring
         _ ≤ (2*p)*k := Nat.mul_le_mul_left _ low
         _ = 1+r := hk.symm
  have bound := prune_vertex R hpR (by decide : 0 < 4) (fun r hr => oddPrime r (Rsub hr)) closedR
    (fun q hq r hr t ht => uniqueParent q (Rsub hq) r (Rsub hr) t (Rsub ht)) bigParent
  let L := (R.erase p).filter (fun r => ∃ k : ℕ, 1+r=2^k)
  have dOdd : Odd (d+1) := (Nat.Prime.of_mersenne (show (mersenne (d+1)).Prime from
    (oddPrime m hm).1)).odd_of_ne_two (by omega)
  have highLeaf (r : ℕ) (hr : r ∈ L) : ∃ k : ℕ, d+5 ≤ k ∧ Odd k ∧ 1+r=2^k := by
    obtain ⟨he,k,shape⟩ := Finset.mem_filter.mp hr
    have hrR := Finset.mem_of_mem_erase he
    obtain ⟨ne,hrT⟩ := Finset.mem_erase.mp (show r ∈ T.erase m from hrR)
    have dl : d < k := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [← shape]
      have := large r hrT
      omega
    have pk : k.Prime := Nat.Prime.of_mersenne (by
      have eq : mersenne k=r := by dsimp only [mersenne]; omega
      exact eq ▸ (oddPrime r hrT).1)
    have ko := pk.odd_of_ne_two (by omega)
    have ne1 : k ≠ d+1 := by rintro rfl; omega
    have ne3 : k ≠ d+3 := by
      intro e
      rw [e] at shape
      exact missingLeaf (show 2^(d+3)-1 ∈ T from (by simpa only [show 2^(d+3)-1 = r by omega] using hrT))
    refine ⟨k,?_,ko,shape⟩
    obtain ⟨u,hu⟩ := dOdd
    obtain ⟨v,hv⟩ := ko
    omega
  have tail := tail_charge_from L (d+5) highLeaf
  let y := (1/2:ℚ)^d
  let z := (1/2:ℚ)^a
  have yi : 0 < y := by dsimp only [y]; positivity
  have ye : y ≤ 1/32 := by
    calc y ≤ (1/2:ℚ)^5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
         _ = 1/32 := by norm_num
  have cube : z ≤ y^3 := by
    dsimp only [z,y]
    rw [← pow_mul,Nat.mul_comm d]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have reform : ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) = (1+z)/(1+y) := by
    dsimp only [z,y]
    simp only [div_pow,one_pow]
    field_simp
  have gt : (23/24:ℚ)*y < 1 - (1+z)/(1+y) := by
    have base : (1+z)/(1+y) ≤ 1-y+y^2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1+y)).mpr
      nlinarith only [cube]
    nlinarith only [base,yi,mul_nonneg yi.le (sub_nonneg.mpr ye)]
  let v (t : ℕ) : ℚ := t/((t:ℚ)+1)
  have split : ∏ t ∈ T, v t = v m*(∏ t ∈ R,v t) := (Finset.mul_prod_erase T v hm).symm
  change (∏ t ∈ T,v t) = _ at ratio
  rw [split,reform] at ratio
  have mpos : (0:ℚ) < m := by exact_mod_cast (oddPrime m hm).1.pos
  have mnon : 0 ≤ v m := by dsimp only [v]; positivity
  have mle : v m ≤ 1 := (div_le_one (by positivity : (0:ℚ) < m+1)).mpr (by linarith)
  have cost : 1-v m+v m*((1+2/(4:ℚ))/((p:ℚ)+1)) = (7/8:ℚ)*y := by
    have pcast : 1+(p:ℚ) = 2*m := by exact_mod_cast pshape
    have mcast : 1+(m:ℚ) = 2^(d+1) := by exact_mod_cast mshape
    have pin : (p:ℚ)+1 = 2*m := by linarith
    have min : (m:ℚ)+1 = 2*2^d := by rw [add_comm (m:ℚ) 1,mcast,pow_succ]; ring
    calc 1-v m+v m*((1+2/(4:ℚ))/((p:ℚ)+1)) = (7/4:ℚ)/((m:ℚ)+1) := by
           rw [pin]
           dsimp only [v]
           field_simp
           ring
         _ = _ := by
           rw [min]
           dsimp only [y]
           simp only [div_pow,one_pow]
           field_simp
           ring
  simp only [Nat.cast_ofNat] at bound
  change 1 - ∏ t ∈ R, v t ≤ (1+2/4)/((p:ℚ)+1) + ∑ q ∈ L, _ at bound
  have take := mul_le_mul_of_nonneg_left bound mnon
  have lower : 0 ≤ ∑ q ∈ L, 2/((q:ℚ)+1) :=
    Finset.sum_nonneg fun q _ => by positivity
  have charge := mul_le_mul_of_nonneg_right mle lower
  rw [pow_add] at tail
  change (∑ q ∈ L, _) ≤ (8/3)*(y*(1/2:ℚ)^5) at tail
  linarith only [gt,ratio,take,charge,tail,cost]

/-- At every base exponent at least five, a fresh extension contains
a second nearby Mersenne leaf or the third prime of the doubling path. -/
theorem forced_third_alternatives {d a : ℕ} (T : Finset ℕ)
    (hd : 5 ≤ d) (ha : 3*d ≤ a) (large : ∀ p ∈ T, 2^d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (avoidThree : ∀ p ∈ T, ¬ 3 ∣ 1+p)
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    2^(d+3)-1 ∈ T ∨ 2^(d+3)-7 ∈ T := by
  by_cases h : 2^(d+3)-1 ∈ T
  · exact Or.inl h
  · exact Or.inr (forced_third_of_missing_second_leaf T hd ha large oddPrime closed uniqueParent avoidThree h ratio)

/-- When three divides the base, the second Mersenne leaf is composite.
The third prime of the doubling path must occur. -/
theorem forced_third_prime {d a : ℕ} (T : Finset ℕ)
    (hd : 5 ≤ d) (ha : 3*d ≤ a) (three : 3 ∣ d) (large : ∀ p ∈ T, 2^d < p)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
    (uniqueParent : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ 1+p → q ∣ 1+r → p=r)
    (avoidThree : ∀ p ∈ T, ¬ 3 ∣ 1+p)
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    2^(d+3)-7 ∈ T := by
  apply (forced_third_alternatives T hd ha large oddPrime closed uniqueParent avoidThree ratio).resolve_left
  intro h
  have prime := Nat.Prime.of_mersenne (show (mersenne (d+3)).Prime from (oddPrime _ h).1)
  have factor : 3 ∣ d+3 := Nat.dvd_add three (by decide)
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp factor
  omega

set_option maxRecDepth 8000 in
/-- The third forced prime is composite for every d congruent to 12 modulo 180. -/
theorem composite_third_of_twelve_mod_180 {d : ℕ} (res : d%180=12) :
    ¬ (2^(d+3)-7).Prime := by
  have de : d+3 = 180*(d/180)+15 := by omega
  have cong : (2:ℕ)^(d+3) ≡ 7 [MOD 181] := by
    rw [de,pow_add,pow_mul]
    have one := ((show (2:ℕ)^180 ≡ 1 [MOD 181] by decide).pow (d/180)).mul_right ((2:ℕ)^15)
    apply (one.trans ?_)
    simpa only [one_pow,one_mul] using (show (2:ℕ)^15 ≡ 7 [MOD 181] by decide)
  have size : 2^15 ≤ (2:ℕ)^(d+3) := Nat.pow_le_pow_right (by decide) (by omega)
  have dv : 181 ∣ 2^(d+3)-7 := by
    change 2^(d+3)%181 = 7%181 at cong
    omega
  intro pr
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 181) pr).mp dv
  omega

set_option maxRecDepth 8000 in
theorem twelve_witness :
    (2^13-1).Prime ∧ (2^14-3).Prime ∧ (2^15-7 : ℕ) = 181^2 := by norm_num

/-- This obstruction excludes all base exponents congruent to six modulo
twelve once the third-prime theorem applies. -/
theorem composite_third_of_two_mod_four {d : ℕ} (res : d%4=2) :
    ¬ (2^(d+3)-7).Prime := by
  have de : d+3 = 4*(d/4)+5 := by omega
  have cong : (2:ℕ)^(d+3) ≡ 7 [MOD 5] := by
    rw [de,pow_add,pow_mul]
    have one := ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (d/4)).mul_right ((2:ℕ)^5)
    apply (one.trans ?_)
    simpa only [one_pow,one_mul] using (show (2:ℕ)^5 ≡ 7 [MOD 5] by decide)
  have size : 2^5 ≤ (2:ℕ)^(d+3) := Nat.pow_le_pow_right (by decide) (by omega)
  have dv : 5 ∣ 2^(d+3)-7 := by
    change 2^(d+3)%5 = 7%5 at cong
    omega
  intro pr
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp dv
  omega

end UnitaryDyadic

/- Comparing two completions of one odd core. -/
namespace UnitaryExtension
open scoped BigOperators

private theorem odd_parent_larger {p r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : Odd r) (hd : p ∣ 1+r) : p < r := by
  have h := Nat.le_of_dvd (by omega : 0 < 1+r) hd
  have hn : p ≠ r := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl p)).mpr hd)
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨i,hi⟩ := ho
  obtain ⟨j,hj⟩ := hr
  omega

/-- Cancel the common simple support. A disappearing prime must divide the
successor of a strictly larger disappearing prime, which rules it out. -/
theorem support_monotone {Q k : ℕ} {A B : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime ∧ 2 < p) (hB : ∀ p ∈ B, p.Prime)
    (bal : Q * (∏ p ∈ B, (1+p)) * (∏ p ∈ A, p) =
      2^k * (∏ p ∈ B, p) * (∏ p ∈ A, (1+p))) :
    A ⊆ B ∧ Q * (∏ p ∈ B \ A, (1+p)) = 2^k * (∏ p ∈ B \ A, p) := by
  classical
  let I := A ∩ B
  have splitA (f : ℕ → ℕ) : (∏ p ∈ I, f p) * (∏ p ∈ A \ B, f p) = ∏ p ∈ A, f p :=
    Finset.prod_inter_mul_prod_sdiff A B f
  have splitB (f : ℕ → ℕ) : (∏ p ∈ I, f p) * (∏ p ∈ B \ A, f p) = ∏ p ∈ B, f p := by
    dsimp only [I]
    rw [Finset.inter_comm]
    exact Finset.prod_inter_mul_prod_sdiff B A f
  have cn : 0 < (∏ p ∈ I, (1+p)) * (∏ p ∈ I, p) :=
    Nat.mul_pos (Finset.prod_pos (by intros; omega))
      (Finset.prod_pos (fun p h => (hA p (Finset.mem_inter.mp h).1).1.pos))
  have diff : Q * (∏ p ∈ B \ A, (1+p)) * (∏ p ∈ A \ B, p) =
      2^k * (∏ p ∈ B \ A, p) * (∏ p ∈ A \ B, (1+p)) := by
    apply Nat.eq_of_mul_eq_mul_left cn
    rw [← splitB (fun p => 1+p), ← splitA (fun p => p), ← splitB (fun p => p), ← splitA (fun p => 1+p)] at bal
    simpa only [id_eq, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using bal
  have sub : A ⊆ B := by
    by_contra bad
    obtain ⟨r,hr,hn⟩ := Finset.not_subset.mp bad
    have non : (A \ B).Nonempty := ⟨r,Finset.mem_sdiff.mpr ⟨hr,hn⟩⟩
    let p := (A \ B).max' non
    have hpm : p ∈ A \ B := Finset.max'_mem _ non
    have pp := hA p (Finset.mem_sdiff.mp hpm).1
    have hpd := Finset.dvd_prod_of_mem id hpm
    change p ∣ ∏ q ∈ A \ B, q at hpd
    have dvd := dvd_mul_of_dvd_right hpd (Q * (∏ q ∈ B \ A, (1+q)))
    rw [diff] at dvd
    rcases pp.1.dvd_mul.mp dvd with h | h
    · rcases pp.1.dvd_mul.mp h with e | e
      · have := Nat.le_of_dvd (by decide : 0 < 2) (pp.1.dvd_of_dvd_pow e)
        omega
      · obtain ⟨q,hq,hd⟩ := (pp.1.prime.dvd_finsetProd_iff _).mp e
        have eq := (Nat.prime_dvd_prime_iff_eq pp.1 (hB q (Finset.mem_sdiff.mp hq).1)).mp hd
        exact (Finset.mem_sdiff.mp hpm).2 (eq ▸ (Finset.mem_sdiff.mp hq).1)
    · obtain ⟨q,hq,hd⟩ := (pp.1.prime.dvd_finsetProd_iff _).mp h
      have qq := hA q (Finset.mem_sdiff.mp hq).1
      have less := odd_parent_larger pp.1 pp.2 (qq.1.odd_of_ne_two (by omega)) hd
      exact (Finset.le_max' _ q hq).not_gt less
  refine ⟨sub, ?_⟩
  simpa [Finset.sdiff_eq_empty_iff_subset.mpr sub] using diff

/-- The two factor balances with identical fixed core supply the comparison. -/
theorem compare_balances {d a c C Q : ℕ} {A B : Finset ℕ}
    (hC : 0 < C) (da : d ≤ a) (fac : 2^a+1 = (2^d+1)*Q)
    (old : ((2^d+1)*C)*(∏ p ∈ A, (1+p)) = (2*(2^d*c))*(∏ p ∈ A, p))
    (newb : ((2^a+1)*C)*(∏ p ∈ B, (1+p)) = (2*(2^a*c))*(∏ p ∈ B, p)) :
    Q * (∏ p ∈ B, (1+p)) * (∏ p ∈ A, p) =
      2^(a-d) * (∏ p ∈ B, p) * (∏ p ∈ A, (1+p)) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity : 0 < 2^d+1) hC)
  have split : 2^(a-d)*2^d = (2:ℕ)^a := by rw [←pow_add,Nat.sub_add_cancel da]
  calc
    _ = (((2^a+1)*C)*(∏ p ∈ B, (1+p))) * (∏ p ∈ A, p) := by rw [fac]; ring
    _ = (2^(a-d) * (∏ p ∈ B, p)) * ((2*(2^d*c))*(∏ p ∈ A, p)) := by rw [newb,← split]; ring
    _ = _ := by rw [←old]; ring

end UnitaryExtension
namespace UnitaryExtension
open scoped BigOperators

theorem fresh_closed {Q k : ℕ} {T : Finset ℕ} (primeT : ∀ q ∈ T, q.Prime)
    (bal : Q*(∏ p ∈ T, (1+p))=2^k*(∏ p ∈ T, p)) :
    ∀ p ∈ T, (∃ j : ℕ, 1+p=2^j) ∨ (∃ q ∈ T, q ∣ 1+p) := by
  intro p hp
  by_cases he : ordCompl[2] (1+p) = 1
  · left
    exact ⟨(1+p).factorization 2, by simpa [he] using (Nat.ordProj_mul_ordCompl_eq_self (1+p) 2).symm⟩
  · obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd he
    have q2 : q ≠ 2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hdiv
    have dq := hdiv.trans (Nat.ordCompl_dvd (1+p) 2)
    have dv := dvd_mul_of_dvd_right (dq.trans (Finset.dvd_prod_of_mem (fun t : ℕ => 1+t) hp)) Q
    rw [bal] at dv
    rcases hq.dvd_mul.mp dv with h | h
    · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)))
    · obtain ⟨t,ht,eq⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
      have et := (Nat.prime_dvd_prime_iff_eq hq (primeT t ht)).mp eq
      exact Or.inr ⟨q,et ▸ ht,dq⟩

theorem fresh_ratio {d a Q : ℕ} {T : Finset ℕ} (da : d ≤ a)
    (fac : 2^a+1=(2^d+1)*Q) (bal : Q*(∏ p ∈ T, (1+p)) = 2^(a-d)*(∏ p ∈ T, p)) :
    (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) := by
  have f : (2:ℚ)^a+1=(2^d+1)*Q := by exact_mod_cast fac
  have b : (Q:ℚ)*(∏ p ∈ T, (1+(p:ℚ)))=2^(a-d)*(∏ p ∈ T, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ℚ)) bal
  have split : (2:ℚ)^(a-d)*2^d=2^a := by rw [←pow_add,Nat.sub_add_cancel da]
  rw [Finset.prod_div_distrib]
  have pos : (0:ℚ) < ∏ p ∈ T, (1+(p:ℚ)) := Finset.prod_pos (by intros; positivity)
  simp_rw [add_comm (↑_ : ℚ) 1]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    _ = ((2:ℚ)^d+1)*2^d*(2^(a-d)*(∏ p ∈ T, (p:ℚ))) := by rw [←split]; ring
    _ = _ := by rw [←b, add_comm 1 ((2:ℚ)^a), f]; ring

theorem fresh_large {a d : ℕ} {T : Finset ℕ}
    (ratio : (∏ p ∈ T, (p:ℚ)/(p+1)) = ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a)) :
    ∀ p ∈ T, 2^d < p := by
  intro p hp
  let f : ℕ → ℚ := fun q => q/(q+1)
  have e : (∏ q ∈ T.erase p, f q) ≤ 1 :=
    Finset.prod_le_one (by intros; dsimp [f]; positivity) (by intro q _; dsimp [f]; apply (div_le_one (by positivity)).mpr; linarith)
  have prodle : (∏ q ∈ T, f q) ≤ f p := by
    rw [←Finset.prod_erase_mul T f hp]; exact mul_le_of_le_one_left (by dsimp [f]; positivity) e
  change (∏ q ∈ T, (q:ℚ)/(q+1)) ≤ (p:ℚ)/(p+1) at prodle
  have lt : (2:ℚ)^d/(2^d+1) < ((2:ℚ)^a+1)*2^d/((2^d+1)*2^a) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [show 0 < (2:ℚ)^d*(2^d+1) by positivity]
  rw [ratio] at prodle
  have h := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (lt.trans_le prodle)
  have comp : (2:ℚ)^d < p := by linarith
  exact_mod_cast comp

/-- The same odd core at d and a proper odd multiple a of d forces
the smaller support to persist and the Mersenne prime 2^(d+1)-1 to appear. -/
theorem forced_prime_at_same_core {a d m c : ℕ} {A B : Finset ℕ}
    (hd : 2 ≤ d) (hm : Odd m) (hm1 : 1 < m) (ha : a = d*m) (hc : Odd c)
    (oldPrime : ∀ p ∈ A, p.Prime ∧ 2 < p)
    (newPrime : ∀ p ∈ B, p.Prime ∧ ¬p ∣ 2^a*c)
    (old : (∏ q ∈ (2^d*c).primeFactors, (1+q^(2^d*c).factorization q))*(∏ p ∈ A, (1+p))
      = (2*(2^d*c))*(∏ p ∈ A, p))
    (largeBal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q))*(∏ p ∈ B, (1+p))
      = (2*(2^a*c))*(∏ p ∈ B, p)) :
    A ⊆ B ∧ 2^(d+1)-1 ∈ B \ A ∧ ∀ p ∈ B \ A, 2^d < p := by
  have hm3 : 3 ≤ m := by obtain ⟨i,hi⟩ := hm; omega
  have big : 3*d ≤ a := by rw [ha, Nat.mul_comm d]; exact Nat.mul_le_mul_right d hm3
  have da : d ≤ a := by omega
  have dv : 2^d+1 ∣ (2^a+1 : ℕ) := by
    rw [ha]; simpa only [one_pow,←pow_mul] using hm.nat_add_dvd_pow_add_pow (2^d) 1
  obtain ⟨Q,fac⟩ := dv
  let T := B \ A
  have newb := largeBal
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega : 0 < d) hc] at old
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega : 0 < a) hc] at newb
  have cross := compare_balances (by apply Finset.prod_pos; intros; positivity) da fac old newb
  obtain ⟨sub,bal⟩ := support_monotone oldPrime (fun p hp => (newPrime p hp).1) cross
  have rat := fresh_ratio da fac bal
  have hi := fresh_large rat
  have pr (p) (hp : p ∈ T) := (newPrime p (Finset.mem_sdiff.mp hp).1).1
  have op (p) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := by
    have : 4 ≤ (2:ℕ)^d := (Nat.pow_le_pow_right (by decide) hd : 2^2 ≤ (2:ℕ)^d)
    have ge := hi p hp
    exact ⟨pr p hp,by omega⟩
  have un (q) (hq : q ∈ T) (p) (hp : p ∈ T) (r) (hr : r ∈ T) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.unique_shift_parent (by omega : 0 < a) hc
      newPrime largeBal (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hr).1
  exact ⟨sub,UnitaryDyadic.forced_mersenne_in_extension T hd big hi op (fresh_closed pr bal) un rat,hi⟩

end UnitaryExtension
namespace UnitaryExtension

/-- The product coordinates of a unitary completion at a given core and exponent. -/
structure Completion (c a : ℕ) (S : Finset ℕ) : Prop where
  support : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c
  balance : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q))*(∏ p ∈ S, (1+p)) =
    (2*(2^a*c))*(∏ p ∈ S, p)

private theorem Completion.oddSupport {c a : ℕ} {S : Finset ℕ} (sol : Completion c a S) (ha : 0 < a) :
    ∀ p ∈ S, p.Prime ∧ 2 < p := by
  intro p hp
  have h := sol.support p hp
  have ge := h.1.two_le
  refine ⟨h.1, lt_of_le_of_ne ge ?_⟩
  rintro rfl
  exact h.2 (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)

private theorem interval {c d a m : ℕ} {A B : Finset ℕ} (hc : Odd c) (hd : 0 < d)
    (hm : Odd m) (ha : a=d*m) (lo : Completion c d A) (hi : Completion c a B) :
    A ⊆ B ∧ ∃ Q : ℕ, 2^a+1=(2^d+1)*Q ∧
      Q*(∏ p ∈ B \ A, (1+p))=2^(a-d)*(∏ p ∈ B \ A, p) := by
  have da : d ≤ a := ha ▸ Nat.le_mul_of_pos_right _ hm.pos
  have dv : 2^d+1 ∣ (2^a+1 : ℕ) := by
    rw [ha]; simpa only [one_pow,←pow_mul] using hm.nat_add_dvd_pow_add_pow (2^d) 1
  obtain ⟨Q,fac⟩ := dv
  have old := lo.balance
  have newb := hi.balance
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times hd hc] at old
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega : 0 < a) hc] at newb
  have cross := compare_balances (by apply Finset.prod_pos; intros; positivity) da fac old newb
  obtain ⟨sub,bal⟩ := support_monotone (lo.oddSupport hd) (fun p hp => (hi.support p hp).1) cross
  exact ⟨sub,Q,fac,bal⟩

private theorem child_of_fresh {Q k p q : ℕ} {T : Finset ℕ} (pr : ∀ z ∈ T, z.Prime)
    (bal : Q*(∏ z ∈ T, (1+z))=2^k*(∏ z ∈ T, z))
    (hp : p ∈ T) (hq : q.Prime) (q2 : q ≠ 2) (dv : q ∣ 1+p) : q ∈ T := by
  have div := dvd_mul_of_dvd_right (dv.trans (Finset.dvd_prod_of_mem (fun z : ℕ => 1+z) hp)) Q
  rw [bal] at div
  rcases hq.dvd_mul.mp div with h|h
  · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)))
  · obtain ⟨t,ht,e⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    exact ((Nat.prime_dvd_prime_iff_eq hq (pr t ht)).mp e) ▸ ht

/-- One prime in the top fresh forest divides the binary seed of every
intermediate completion strictly above the bottom and fails to divide the
bottom seed. The choice is simultaneous, including for incomparable middle levels. -/
theorem common_seed_prime {c d a m : ℕ} {A B : Finset ℕ} (hc : Odd c) (hd : 2 ≤ d)
    (hm : Odd m) (hm1 : 1 < m) (ha : a=d*m) (lo : Completion c d A) (hi : Completion c a B) :
    ∃ t ∈ B \ A, t.Prime ∧ 2^d < t ∧ ¬t ∣ 2^d+1 ∧
      ∀ (j k : ℕ) (I : Finset ℕ), Odd j → 1 < j → Odd k → a=(d*j)*k →
        Completion c (d*j) I → t ∣ 2^(d*j)+1 := by
  classical
  let T := B \ A
  let M := 2^(d+1)-1
  obtain ⟨_,memM,big⟩ := forced_prime_at_same_core hd hm hm1 ha hc (lo.oddSupport (by omega)) hi.support lo.balance hi.balance
  let step : ℕ → ℕ → Prop := fun x y => y ∈ T ∧ x < y ∧ x ∣ 1+y
  let R := T.filter (fun q => Relation.ReflTransGen step M q)
  have start : M ∈ R := Finset.mem_filter.mpr ⟨memM,Relation.ReflTransGen.refl⟩
  let t := R.max' ⟨M,start⟩
  have tm : t ∈ R := Finset.max'_mem _ _
  obtain ⟨tT,reach⟩ := Finset.mem_filter.mp tm
  have prop := hi.support t (Finset.mem_sdiff.mp tT).1
  have nodonor (p : ℕ) (hp : p∈T) : ¬ t ∣ 1+p := by
    intro dv
    have hbp := (hi.oddSupport (by rw [ha]; exact Nat.mul_pos (by omega) hm.pos)) p (Finset.mem_sdiff.mp hp).1
    have hbt := big t tT
    have ht2 : 2 < t := by have : (4:ℕ) ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd; omega
    have lt := odd_parent_larger prop.1 ht2 (hbp.1.odd_of_ne_two (by omega)) dv
    have mem : p ∈ R := Finset.mem_filter.mpr ⟨hp,reach.tail (show step t p from ⟨hp,lt,dv⟩)⟩
    exact lt.not_ge (Finset.le_max' _ _ mem)
  have unseed : ¬ t ∣ 2^d+1 := by
    intro dv
    have old := lo.balance
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega) hc] at old
    have whole := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv (∏ q ∈ c.primeFactors, (1+q^c.factorization q))) (∏ p ∈ A, (1+p)))
    rw [old] at whole
    have hn2 : ¬ t ∣ 2 := fun e => by have h := Nat.le_of_dvd (by decide : 0 < 2) e; have hb := big t tT; have : (4:ℕ) ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd; omega
    rcases prop.1.dvd_mul.mp whole with h | h
    · rcases prop.1.dvd_mul.mp h with h|h
      · exact hn2 h
      · rcases prop.1.dvd_mul.mp h with h|h
        · exact hn2 (prop.1.dvd_of_dvd_pow h)
        · exact prop.2 (dvd_mul_of_dvd_right h _)
    · obtain ⟨q,hq,e⟩ := (prop.1.prime.dvd_finsetProd_iff _).mp h
      have et := (Nat.prime_dvd_prime_iff_eq prop.1 (lo.support q hq).1).mp e
      exact (Finset.mem_sdiff.mp tT).2 (et ▸ hq)
  refine ⟨t,tT,prop.1,big t tT,unseed,?_⟩
  intro j k I oj hj ok top mid
  have dj : 0 < d*j := Nat.mul_pos (by omega) oj.pos
  obtain ⟨sub,Q,fac,bal⟩ := interval hc dj ok top mid hi
  obtain ⟨_,Qj,fj,bj⟩ := interval hc (by omega) oj rfl lo mid
  have base := (forced_prime_at_same_core hd oj hj rfl hc (lo.oddSupport (by omega)) mid.support lo.balance mid.balance).2.1
  have follow {v : ℕ} (w : Relation.ReflTransGen step M v) : v ∈ I := by
    induction w with
    | refl => exact (Finset.mem_sdiff.mp base).1
    | @tail x y _ e ih =>
      by_contra no
      have yin : y ∈ B \ I := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp e.1).1,no⟩
      have xp := mid.oddSupport dj x ih
      have xin := child_of_fresh (fun z hz => (hi.support z (Finset.mem_sdiff.mp hz).1).1)
        bal yin xp.1 (by omega) e.2.2
      exact (Finset.mem_sdiff.mp xin).2 ih
  have tf : t ∈ I \ A := Finset.mem_sdiff.mpr ⟨follow reach,(Finset.mem_sdiff.mp tT).2⟩
  have dd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) tf) (2^(d*j-d))
  rw [←bj] at dd
  rcases prop.1.dvd_mul.mp dd with e|e
  · exact fj ▸ dvd_mul_of_dvd_right e _
  · obtain ⟨p,hp,dv⟩ := (prop.1.prime.dvd_finsetProd_iff _).mp e
    exact False.elim (nodonor p (Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2⟩) dv)

/-- The same odd prime divides every nontrivial intermediate multiplier of
a comparable pair of exponents, however many middle completions there are. -/
theorem common_multiplier_prime {c d a m : ℕ} {A B : Finset ℕ} (hc : Odd c) (hd : 2 ≤ d)
    (hm : Odd m) (hm1 : 1 < m) (ha : a=d*m) (lo : Completion c d A) (hi : Completion c a B) :
    ∃ l : ℕ, l.Prime ∧ Odd l ∧ l ∣ m ∧
      ∀ (j k : ℕ) (I : Finset ℕ), Odd j → 1 < j → Odd k → a=(d*j)*k →
        Completion c (d*j) I → l ∣ j := by
  obtain ⟨t,_,_,_,miss,all⟩ := common_seed_prime hc hd hm hm1 ha lo hi
  let z := -((2:ZMod t)^d)
  have mark {j : ℕ} (oj : Odd j) (dv : t ∣ 2^(d*j)+1) : orderOf z ∣ j := by
    apply orderOf_dvd_of_pow_eq_one
    have zz := (ZMod.natCast_eq_zero_iff _ t).mpr dv
    push_cast at zz
    dsimp only [z]
    rw [oj.neg_pow,←pow_mul]
    linear_combination -zz
  have positiveOrder : orderOf z ≠ 1 := by
    intro eq
    have iz := orderOf_eq_one_iff.mp eq
    have zero : (2:ZMod t)^d+1=0 := by dsimp only [z] at iz; linear_combination -iz
    apply miss
    apply (ZMod.natCast_eq_zero_iff _ t).mp
    push_cast
    exact zero
  obtain ⟨l,pl,dv⟩ := Nat.exists_prime_and_dvd positiveOrder
  have top := all m 1 B hm hm1 (by decide) (by simpa using ha) (ha ▸ hi)
  have lm := dv.trans (mark hm top)
  refine ⟨l,pl,pl.odd_of_ne_two ?_,lm,fun j k I oj hj ok hab sol => dv.trans (mark oj (all j k I oj hj ok hab sol))⟩
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr lm)

end UnitaryExtension

namespace UnitaryExtension

/-- No common upper completion above two coprime proper odd multipliers. -/
theorem no_coprime_diamond {c d u v k : ℕ} {A I J B : Finset ℕ} (hc : Odd c) (hd : 2 ≤ d)
    (ou : Odd u) (ov : Odd v) (ok : Odd k) (hu : 1 < u) (hv : 1 < v)
    (cop : u.Coprime v) (lo : Completion c d A)
    (left : Completion c (d*u) I) (right : Completion c (d*v) J) :
    ¬ Completion c (d*(u*v*k)) B := by
  intro top
  have mult : 1 < u*v*k := by
    have h := Nat.le_mul_of_pos_right u ov.pos
    have h' := Nat.le_mul_of_pos_right (u*v) ok.pos
    omega
  obtain ⟨p,pr,_,_,all⟩ := common_multiplier_prime hc hd ((ou.mul ov).mul ok) mult rfl lo top
  have pu := all u (v*k) I ou hu (ov.mul ok) (by ring) left
  have pv := all v (u*k) J ov hv (ou.mul ok) (by ring) right
  exact pr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pu pv)

/-- The known pair 60 and 87360 realizes this constraint, with new primes 7 and 13. -/
theorem sixty_to_87360 :
    Completion 1 2 {3,5} ∧ Completion 1 6 {3,5,7,13} ∧
    ({3,5,7,13} : Finset ℕ) \ {3,5} = {7,13} ∧
    2^(2+1)-1 = (7 : ℕ) ∧ (2^2+1:ℕ)*13 = 2^6+1 ∧ 7 ∣ 1+(13:ℕ) := by
  constructor
  · constructor <;> decide +kernel
  constructor
  · constructor <;> decide +kernel
  decide +kernel
end UnitaryExtension

namespace UnitaryExtension

/-- Two forced parents of the new Mersenne leaf. The second parent is
forced when the smaller exponent is divisible by three. -/
theorem forced_parents_at_core {c d a m : ℕ} {A B : Finset ℕ}
    (hc : Odd c) (hd : 5 ≤ d) (hm : Odd m) (hm1 : 1 < m) (ha : a = d*m)
    (lo : Completion c d A) (hi : Completion c a B) :
    2^(d+2)-3 ∈ B \ A ∧ (3 ∣ d → 2^(d+3)-7 ∈ B \ A) := by
  have hm3 : 3 ≤ m := by obtain ⟨i,h⟩ := hm; omega
  have big : 3*d ≤ a := by rw [ha,Nat.mul_comm d]; exact Nat.mul_le_mul_right d hm3
  obtain ⟨_,Q,fac,bal⟩ := interval hc (by omega) hm ha lo hi
  let T := B \ A
  have rat := fresh_ratio (by omega) fac bal
  have large := fresh_large rat
  have pr (p) (hp : p∈T) := (hi.support p (Finset.mem_sdiff.mp hp).1).1
  have op (p) (hp : p∈T) : p.Prime ∧ p ≠ 2 := by
    have h := hi.oddSupport (by omega : 0 < a) p (Finset.mem_sdiff.mp hp).1
    exact ⟨h.1,h.2.ne'⟩
  have un (q) (hq : q∈T) (p) (hp : p∈T) (r) (hr : r∈T) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.unique_shift_parent (by omega : 0<a) hc
      hi.support hi.balance (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hr).1
  have no3 (p) (hp : p∈T) (dv : 3 ∣ 1+p) : False := by
    have small := child_of_fresh pr bal hp (by decide : Nat.Prime 3) (by decide) dv
    have := large 3 small
    have : 32 ≤ (2:ℕ)^d := (Nat.pow_le_pow_right (by decide) hd : 2^5 ≤ (2:ℕ)^d)
    omega
  exact ⟨UnitaryDyadic.forced_second_prime T hd big large op (fresh_closed pr bal) un no3 rat,
    fun h => UnitaryDyadic.forced_third_prime T hd big h large op (fresh_closed pr bal) un no3 rat⟩

/-- These residue classes of bottom exponents admit no proper odd-multiple
extension at any fixed odd core. -/
theorem excluded_bottom_residues {c d a m : ℕ} {A B : Finset ℕ}
    (hc : Odd c) (hm : Odd m) (hm1 : 1 < m) (ha : a=d*m) (lo : Completion c d A)
    (res : d%10=6 ∨ d%12=6 ∨ d%180=12) : ¬ Completion c a B := by
  intro hi
  have hd : 5 ≤ d := by omega
  obtain ⟨p,q⟩ := forced_parents_at_core hc hd hm hm1 ha lo hi
  rcases res with h|h|h
  · exact UnitaryDyadic.composite_second_of_six_mod_ten h (hi.support _ (Finset.mem_sdiff.mp p).1).1
  · exact UnitaryDyadic.composite_third_of_two_mod_four (by omega : d%4=2)
      (hi.support _ (Finset.mem_sdiff.mp (q (by omega))).1).1
  · exact UnitaryDyadic.composite_third_of_twelve_mod_180 h
      (hi.support _ (Finset.mem_sdiff.mp (q (by omega))).1).1
end UnitaryExtension
