import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1
import Mathlib

/-!
# Counting the odd prime factors of a balanced exponent

Partition the binary source into quotients of consecutive layers of odd divisors.
The global gain of the simple support is less than two. A constituent with
dyadic payout must therefore be exactly neutral. The classification of neutral
quotients forces its multiplier to be prime, so a layer with two odd factors
consumes at least one odd factor of the fixed core.

ubuwaits proved qualitative boundedness of the same divisor count in the
fixed-core notes (commit 3956165e, section 6, equation (12)), using height
and residue estimates. The direct allocation below gives the explicit bound
2*Omega(c)+3 without a cutoff depending on the largest prime in the core.

For mixed odd parts, two distinct prime factors force every subsequent layer
to consume a fresh odd factor of c. For odd exponents, the same holds from
the first factor. A fixed core admitting a completion at b=1 admits no
proper odd-multiple completion. At b=2 the only possible proper multiplier
is three. These last two assertions splice the quotient into the classical
small completions and invoke Graham's classification as formalized upstream.

The proof of the neutral-quotient classification is taken from PR 77170 and
the fixed-core notes (itsrainingmani, commit 6f4279c). The cubic exclusion is
from Pixelstorm44's merged R2.H2.R1.H3.R1.H1.R4. The layer partition is due to
drdedge, and the cap on a subset is from merged LeafArithmetic.cap_subset.
The original unitary divisor identity is due to Subbarao and Warren.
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
theorem prune_one_terminal (T : Finset ℕ) {m B : ℕ} (hm : m ∈ T) (hB : 0 < B)
    (oddPrime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, (∃ k : ℕ, 1+p = 2^k) ∨ (∃ q ∈ T, q ∣ 1+p))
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
      obtain ⟨q,hq,dv⟩ := (closed p (sub hR)).resolve_left (fun h => hL (Finset.mem_filter.mpr ⟨hR,h⟩))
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

/- Allocation of a factored source, following drdedge's merged
LeafArithmetic.partition_source, commit 3b18bad765339008102c06f8a7a18ac6f8b0dcf2. -/

namespace UnitaryDyadic
open Finset

theorem split_two_sources (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 2<p)
    (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p∈P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq:q∈P) := P.le_max' q hq
      have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p=q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q+1=p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_,py⟩ := po
          obtain ⟨_,qy⟩ := qo
          omega
      have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
      rw [←eq] at rhs
      have fg : p∣F ∨ p∣G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
      rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [insert_union,un,insert_erase pm]
        · rw [prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [union_insert,un,insert_erase pm]
        · rw [prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

/-- Partition a dyadic balance according to any factorization of its source.
The two resulting powers of two add to the full exponent. -/
theorem partition_binary (T : Finset ℕ) (F G k : ℕ)
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (balance : F*G*(∏ p ∈ T, (1+p)) = 2^k * (∏ p ∈ T,p)) :
    ∃ (L R : Finset ℕ) (s t : ℕ), Disjoint L R ∧ L∪R=T ∧ s+t=k ∧
      F*(∏ p ∈ L,(1+p)) = 2^s * (∏ p ∈ L,p) ∧
      G*(∏ p ∈ R,(1+p)) = 2^t * (∏ p ∈ R,p) := by
  have hpr (p : ℕ) (hp : p ∈ T) : p.Prime ∧ 2 < p := by
    obtain ⟨pp,ne⟩ := prime p hp
    exact ⟨pp,lt_of_le_of_ne pp.two_le ne.symm⟩
  obtain ⟨L,R,dis,un,C,D,eq,first,last⟩ := split_two_sources T F G (2^k) hpr
    (by simpa only [Nat.add_comm 1] using balance)
  obtain ⟨s,_,cs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show C ∣ 2^k from eq ▸ dvd_mul_right C D)
  obtain ⟨t,_,dt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show D ∣ 2^k from eq ▸ dvd_mul_left D C)
  rw [cs,dt,← pow_add] at eq
  have sums := (Nat.pow_right_injective (by decide : 2 ≤ 2)) eq
  refine ⟨L,R,s,t,dis,un,sums,?_,?_⟩
  · simpa only [Nat.add_comm 1,cs] using first
  · simpa only [Nat.add_comm 1,dt] using last

end UnitaryDyadic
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


end UnitaryExtension
namespace NeutralExtension
private theorem child_of_fresh {Q k p q : ℕ} {T : Finset ℕ} (pr : ∀ z ∈ T, z.Prime)
    (bal : Q*(∏ z ∈ T, (1+z))=2^k*(∏ z ∈ T, z))
    (hp : p ∈ T) (hq : q.Prime) (q2 : q ≠ 2) (dv : q ∣ 1+p) : q ∈ T := by
  have div := dvd_mul_of_dvd_right (dv.trans (Finset.dvd_prod_of_mem (fun z : ℕ => 1+z) hp)) Q
  rw [bal] at div
  rcases hq.dvd_mul.mp div with h|h
  · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)))
  · obtain ⟨t,ht,e⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    exact ((Nat.prime_dvd_prime_iff_eq hq (pr t ht)).mp e) ▸ ht


theorem source_baseline {d a F s : ℕ} {T : Finset ℕ} (da : d≤a)
    (prime : ∀ q ∈ T, q.Prime) (factor : 2^a+1=(2^d+1)*F)
    (group : F*(∏ q ∈ T, (1+q)) = 2^s*(∏ q ∈ T, q)) : a-d ≤ s := by
  have pos : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q h => (prime q h).pos)
  have inc : ∏ q ∈ T, q ≤ ∏ q ∈ T, (1+q) := Finset.prod_le_prod' fun q _ => by omega
  have lim : F ≤ 2^s := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq group) pos
  by_contra! hs
  have small : s+1+d ≤ a := by omega
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) small
  change 2^(s+1+d) ≤ (2:ℕ)^a at powers
  rw [pow_add,pow_succ] at powers
  have enough := Nat.mul_le_mul_right (2^d+1) lim
  have one : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
  nlinarith only [factor,powers,enough, Nat.mul_le_mul_left (2^s) one]

end NeutralExtension
namespace NeutralExtension

abbrev Neutral (d a : ℕ) : Prop := ∃ (Q : ℕ) (T : Finset ℕ),
  (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧ (2^d+1)*Q=2^a+1 ∧
  Q*(∏ p ∈ T, (1+p))=2^(a-d)*(∏ p ∈ T, p)

theorem split {d a j k : ℕ} (_hd : 0 < d) (oj : Odd j) (ok : Odd k)
    (ha : a=(d*j)*k) (h : Neutral d a) : Neutral d (d*j) ∧ Neutral (d*j) a := by
  obtain ⟨Q,T,pr,factor,bal⟩ := h
  have dm : d ≤ d*j := Nat.le_mul_of_pos_right _ oj.pos
  have ma : d*j ≤ a := ha ▸ Nat.le_mul_of_pos_right _ ok.pos
  obtain ⟨F,f⟩ : 2^d+1 ∣ (2^(d*j)+1:ℕ) := by
    simpa only [one_pow,←pow_mul] using oj.nat_add_dvd_pow_add_pow (2^d) 1
  obtain ⟨G,g⟩ : 2^(d*j)+1 ∣ (2^a+1:ℕ) := by
    rw [ha]; simpa only [one_pow,←pow_mul] using ok.nat_add_dvd_pow_add_pow (2^(d*j)) 1
  have qe : Q=F*G := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^d+1)
    rw [factor,g,f,Nat.mul_assoc]
  rw [qe] at bal
  obtain ⟨L,R,s,t,_,union,add,left,right⟩ := UnitaryDyadic.partition_binary T F G (a-d) pr bal
  have pl (p) (hp : p ∈ L) := pr p (union ▸ Finset.mem_union_left R hp)
  have rr (p) (hp : p ∈ R) := pr p (union ▸ Finset.mem_union_right L hp)
  have low := source_baseline dm (fun q h' => (pl q h').1) f left
  have high := source_baseline ma (fun q h' => (rr q h').1) g right
  exact ⟨⟨F,L,pl,f.symm,(show s=d*j-d by omega) ▸ left⟩,
         ⟨G,R,rr,g.symm,(show t=a-d*j by omega) ▸ right⟩⟩

private theorem one_parent {Q k : ℕ} {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime ∧ p≠2)
    (bal : Q*(∏ p ∈ T, (1+p))=2^k*(∏ p ∈ T, p)) (q : ℕ) (hq : q∈T)
    (p : ℕ) (hp : p∈T) (r : ℕ) (hr : r∈T) (dp : q∣1+p) (dr : q∣1+r) : p=r := by
  classical
  by_contra ne
  have hqr := (pr q hq).1
  have fs : ({p,r} : Finset ℕ) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have dd : q^2 ∣ ∏ p ∈ T, (1+p) := by
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset (f:=fun z : ℕ => 1+z) _ _ fs)
    simpa [ne,pow_two] using Nat.mul_dvd_mul dp dr
  have full := dvd_mul_of_dvd_right dd Q
  rw [bal] at full
  have cop := (Nat.coprime_primes hqr Nat.prime_two).mpr (pr q hq).2
  have inT : q^2 ∣ ∏ z ∈ T, z := ((cop.pow_left 2).pow_right k).dvd_of_dvd_mul_left full
  have nz : ∏ z ∈ T, z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z h => (pr z h).1.ne_zero
  have fac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hqr.ne_zero) nz).mpr inT q
  rw [hqr.factorization_pow,Finsupp.single_eq_same, Nat.factorization_prod (fun z h => (pr z h).1.ne_zero),Finsupp.finsetSum_apply] at fac
  have val : (∑ z ∈ T, z.factorization q) = ∑ z ∈ T, (if z=q then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [(pr z hz).1.factorization,Finsupp.single_apply]
  rw [val,Finset.sum_ite_eq'] at fac
  simp [hq] at fac

theorem forced_pair {d a : ℕ} (hd : 5≤d) (ha : 3*d≤a) (n : Neutral d a) :
    (d+1).Prime ∧ (2^(d+2)-3 : ℕ).Prime := by
  obtain ⟨Q,T,pr,fac,bal⟩ := n
  have rat := UnitaryExtension.fresh_ratio (by omega) fac.symm bal
  have large := UnitaryExtension.fresh_large rat
  have closed := UnitaryExtension.fresh_closed (fun z hz => (pr z hz).1) bal
  have uniq := one_parent pr bal
  have no3 (p) (hp : p∈T) (dv : 3 ∣ 1+p) : False := by
    have small := child_of_fresh (fun z hz => (pr z hz).1) bal hp (by decide : Nat.Prime 3) (by decide) dv
    have := large 3 small
    have : 32 ≤ (2:ℕ)^d := (Nat.pow_le_pow_right (by decide) hd : 2^5 ≤ (2:ℕ)^d)
    omega
  have one := UnitaryDyadic.forced_mersenne_in_extension T (by omega) ha large pr closed uniq rat
  have two := UnitaryDyadic.forced_second_prime T hd ha large pr closed uniq no3 rat
  exact ⟨Nat.Prime.of_mersenne (pr _ one).1,(pr _ two).1⟩
end NeutralExtension

/- A two-factor refinement of Defant’s height sieve for arbitrary fixed odd cores. The cancellation and one-base lower bounds are due to @ubuwaits, fixed-core notes sections 5–6, commit 3956165ebd. -/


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

namespace NeutralHeight

/-- A plateau of dyadic excess over an odd multiplication admits at most
one prime in the multiplier, and cannot cross a distinct odd prime in the base. -/
theorem prime_labels (E : ℕ → ℕ)
    (mono : ∀ u n : ℕ, 0<u → Odd n → E u ≤ E (u*n))
    (mixed : ∀ u p q : ℕ, 0<u → p.Prime → Odd p → q.Prime → Odd q → p≠q →
      E (u*p)+E (u*q)+1 ≤ E (u*p*q)+E u)
    {b m : ℕ} (hb : 0<b) (hm : Odd m) (flat : E (b*m)=E b) :
    (∀ p q : ℕ, p.Prime → q.Prime → p∣m → q∣m → p=q) ∧
    (∀ s q : ℕ, s.Prime → Odd s → q.Prime → s∣b → q∣m → s=q) := by
  have stay (n : ℕ) (div : n∣m) : E (b*n) = E b := by
    have oddn := hm.of_dvd_nat div
    obtain ⟨t, eqn⟩ := div
    have oddt := hm.of_dvd_nat (eqn ▸ dvd_mul_left t n)
    have ub := mono (b*n) t (Nat.mul_pos hb oddn.pos) oddt
    rw [Nat.mul_assoc,←eqn,flat] at ub
    exact le_antisymm ub (mono b n hb oddn)
  constructor
  · intro p q pp pq pd qd
    by_contra ne
    have both := ((Nat.coprime_primes pp pq).mpr ne).mul_dvd_of_dvd_of_dvd pd qd
    have step := mixed b p q hb pp (hm.of_dvd_nat pd) pq (hm.of_dvd_nat qd) ne
    rw [stay p pd,stay q qd,Nat.mul_assoc,stay _ both] at step
    omega
  · intro s q ps os pq sb qd
    by_contra ne
    obtain ⟨u,eqn⟩ := sb
    have hu : 0<u := by by_contra! hz; simp [show u=0 by omega] at eqn; omega
    have ub : u*s=b := by rw [eqn,Nat.mul_comm]
    have step := mixed u s q hu ps os pq (hm.of_dvd_nat qd) ne
    rw [ub,stay q qd] at step
    have base := mono u q hu (hm.of_dvd_nat qd)
    omega

theorem plateau (h : ℕ→ℕ) (two : h 2=1)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → h (x*y)=h x+h y)
    (shift : ∀ p, p.Prime → 2<p → h (p+1)=h p)
    (bound : ∀ n, n≠0 → n ≤ 2^h n) {b m Q : ℕ} {T : Finset ℕ}
    (hm : Odd m) (prime : ∀ p ∈ T, p.Prime ∧ p≠2)
    (quotient : (2^b+1)*Q=2^(b*m)+1)
    (balance : Q*(∏ p ∈ T, (1+p))=2^(b*m-b)*(∏ p ∈ T,p)) :
    h (2^(b*m)+1)-b*m=h (2^b+1)-b := by
  have posQ : Q≠0 := by rintro rfl; simp at quotient
  have one : h 1=0 := by have eqn := add 1 1 (by decide) (by decide); simp at eqn; omega
  have twopow (j : ℕ) : h (2^j)=j := by
    induction j with
    | zero => simpa using one
    | succ j ih => rw [pow_succ, add _ _ (by positivity) (by decide),ih,two]
  have sprod (S : Finset ℕ) (f : ℕ→ℕ) (nz : ∀ p∈ S, f p ≠ 0) :
      h (∏ p∈S,f p)=∑ p∈S,h (f p) := by
    induction S using Finset.induction_on with
    | empty => simpa using one
    | @insert p S hn ih =>
      have rest : ∀ q∈S, f q ≠ 0 := fun q mem => nz q (Finset.mem_insert_of_mem mem)
      rw [Finset.prod_insert hn,Finset.sum_insert hn,add _ _ (nz p (Finset.mem_insert_self ..))
        (Finset.prod_ne_zero_iff.mpr rest), ih rest]
  have np : ∀ p∈T, p ≠ 0 := fun p mem => (prime p mem).1.ne_zero
  have ns : ∀ p∈T, 1+p ≠ 0 := fun _ _ => by omega
  have hb := congrArg h balance
  rw [add _ _ posQ (Finset.prod_ne_zero_iff.mpr ns),
    add _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr np),
    sprod T (fun p=>1+p) ns,sprod T (fun p=>p) np,twopow] at hb
  have se : (∑ p∈T,h (1+p))=∑ p∈T,h p := by
    apply Finset.sum_congr rfl
    intro p mem
    obtain ⟨pp,n2⟩ := prime p mem
    rw [Nat.add_comm 1 p,shift p pp (by have := pp.two_le; omega)]
  rw [se] at hb
  have hq := congrArg h quotient
  rw [add _ _ (by positivity) posQ] at hq
  have low : b<h (2^b+1) := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.lt_succ_self _).trans_le (bound _ (by positivity)))
  have bm := Nat.le_mul_of_pos_right b hm.pos
  omega

/-- Every nontrivial pure neutral tail has a single prime direction; the same
prime contains the entire odd part of its starting exponent. -/
theorem exponent_shape {b m Q : ℕ} {T : Finset ℕ}
    (hb : 0<b) (hm : 1 < m) (odd : Odd m)
    (prime : ∀ p∈T, p.Prime ∧ p≠2)
    (quotient : (2^b+1)*Q=2^(b*m)+1)
    (balance : Q*(∏ p∈T,(1+p))=2^(b*m-b)*(∏ p∈T,p)) :
    ∃ q e j k : ℕ, q.Prime ∧ Odd q ∧ 0<e ∧ m=q^e ∧ b=2^j*q^k := by
  obtain ⟨h,two,add,shift,bound⟩ := UnitaryDyadic.exists_height
  let E := fun n => h (2^n+1)-n
  have mon : ∀ d n : ℕ, 0<d → Odd n → E d ≤ E (d*n) :=
    fun _ _ hd hn => UnitaryDyadic.excess_mono h add bound hd hn
  have mix : ∀ d p q : ℕ, 0<d → p.Prime → Odd p → q.Prime → Odd q → p≠q →
      E (d*p)+E (d*q)+1 ≤ E (d*p*q)+E d :=
    fun _ _ _ hd pp op pq oq ne => UnitaryDyadic.excess_mixed h add bound hd pp pq op oq ne
  have labels := prime_labels E mon mix hb odd (plateau h two add shift bound odd prime quotient balance)
  obtain ⟨q,pq,qd⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have mpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : m≠0)
    (fun {r} pr rd => labels.1 r q pr pq rd qd)
  let v := ordCompl[2] b
  have vp : v ≠ 0 := (Nat.ordCompl_pos 2 hb.ne').ne'
  have bv := Nat.ordCompl_dvd b 2
  have vpow : v=q^v.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd vp
    (fun {r} pr rd => labels.2 r q pr (pr.odd_of_ne_two (by
      rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two hb.ne' rd)) pq (rd.trans bv) qd)
  refine ⟨q,m.primeFactorsList.length,b.factorization 2,v.primeFactorsList.length,
    pq,odd.of_dvd_nat qd,?_,mpow,?_⟩
  · by_contra! hz
    rw [show m.primeFactorsList.length=0 by omega,pow_zero] at mpow
    omega
  · calc
      b = ordProj[2] b * v := (Nat.ordProj_mul_ordCompl_eq_self b 2).symm
      _ = 2^b.factorization 2*q^v.primeFactorsList.length := congrArg (_*·) vpow

end NeutralHeight
namespace UnitaryDyadic

/-- The base of an extension cannot be 2 modulo 3, or 1 or 4 modulo 5.
The first and last residues kill the Mersenne index and the middle
residue kills the next forced prime modulo 11 at an even base. -/
private def forbidden_residue (x : ℕ) : Prop := x%3=2 ∨ x%5=1 ∨ x%5=4

private instance (x : ℕ) : Decidable (forbidden_residue x) := by
  unfold forbidden_residue
  infer_instance

private def power_residues (q : ℕ) : Finset ℕ :=
  (Finset.range 5).image (fun j => q^j % 15)

private theorem power_residues_closed :
    ∀ (q r : Fin 15), r.val ∈ power_residues q.val →
      (r.val * q.val) % 15 ∈ power_residues q.val := by decide

private theorem power_residue_mem (q i : ℕ) : q^i % 15 ∈ power_residues (q%15) := by
  induction i with
  | zero => exact Finset.mem_image.mpr ⟨0,by decide,by simp⟩
  | succ i ih =>
    let b : Fin 15 := ⟨q%15,Nat.mod_lt _ (by decide)⟩
    let r : Fin 15 := ⟨q^i%15,Nat.mod_lt _ (by decide)⟩
    have step := power_residues_closed b r ih
    rw [pow_succ,Nat.mul_mod]
    exact step

set_option maxRecDepth 8000 in
private theorem consecutive_residue_table :
    ∀ (q h t : Fin 15), q.val%3 ≠ 0 → (q.val%5 ≠ 0 ∨ q.val%3=2) →
      h.val ∈ power_residues 2 → t.val ∈ power_residues q.val →
      forbidden_residue (h.val*t.val) ∨ forbidden_residue (h.val*t.val*q.val) := by decide

private theorem forbidden_of_mod_eq {x y : ℕ} (eq : x ≡ y [MOD 15])
    (bad : forbidden_residue x) : forbidden_residue y := by
  have three := eq.of_dvd (by decide : 3 ∣ 15)
  have five := eq.of_dvd (by decide : 5 ∣ 15)
  unfold forbidden_residue at *
  change x%3=y%3 at three
  change x%5=y%5 at five
  omega

private theorem prime_failure {x : ℕ} (bound : 5 ≤ x) (evenX : Even x)
    (bad : forbidden_residue x) :
    ¬ ((x+1).Prime ∧ (2^(x+2)-3).Prime) := by
  intro both
  rcases bad with res | res | res
  · have divisor : 3 ∣ x+1 := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three both.1).mp divisor
    omega
  · have six : x%10=6 := by obtain ⟨k,hk⟩ := evenX; omega
    exact composite_second_of_six_mod_ten six both.2
  · have divisor : 5 ∣ x+1 := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) both.1).mp divisor
    omega

/-- No power of two from eight upwards can be a base. -/
theorem binary_base_impossible (s : ℕ) (bound : 5 ≤ 2^s) :
    ¬ (((2^s:ℕ)+1).Prime ∧ (2^(2^s+2)-3).Prime) := by
  have nonzero : s≠0 := by rintro rfl; norm_num at bound
  have evenX : Even ((2:ℕ)^s) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) nonzero
  have table : ∀ r : Fin 15, r.val ∈ power_residues 2 → forbidden_residue r.val := by decide
  have mem := power_residue_mem 2 s
  have h := table ⟨2^s%15,Nat.mod_lt _ (by decide)⟩ mem
  exact prime_failure bound evenX (forbidden_of_mod_eq (Nat.mod_modEq _ _) h)

/-- Two consecutive bases differing by one factor q cannot both pass the
first two forced-prime tests. Here q is any prime other than three. -/
theorem consecutive_bases_impossible (s t q : ℕ) (pq : q.Prime) (q3 : q ≠ 3)
    (bound : 5 ≤ 2^s*q^t) (evenX : Even (2^s*q^t)) :
    let x := 2^s*q^t
    ¬ (((x+1).Prime ∧ (2^(x+2)-3).Prime) ∧
      ((x*q+1).Prime ∧ (2^(x*q+2)-3).Prime)) := by
  let h : Fin 15 := ⟨2^s%15,Nat.mod_lt _ (by decide)⟩
  let b : Fin 15 := ⟨q%15,Nat.mod_lt _ (by decide)⟩
  let t' : Fin 15 := ⟨q^t%15,Nat.mod_lt _ (by decide)⟩
  have ne3 : q%3 ≠ 0 := fun hh =>
    q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp (Nat.dvd_of_mod_eq_zero hh)).symm
  have type5 : q%5 ≠ 0 ∨ q%3=2 := by
    by_cases h5 : q%5=0
    · have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pq).mp (Nat.dvd_of_mod_eq_zero h5)
      exact Or.inr (by rw [←e])
    · exact Or.inl h5
  have h3 : b.val%3=q%3 := Nat.mod_mod_of_dvd q (by decide)
  have h5 : b.val%5=q%5 := Nat.mod_mod_of_dvd q (by decide)
  have either := consecutive_residue_table b h t' (h3 ▸ ne3)
    (by rwa [h3,h5]) (power_residue_mem 2 s) (power_residue_mem q t)
  have eq : h.val*t'.val ≡ 2^s*q^t [MOD 15] :=
    (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
  intro x both
  rcases either with failure | failure
  · exact prime_failure bound evenX (forbidden_of_mod_eq eq failure) both.1
  · have pos := Nat.le_mul_of_pos_right (2^s*q^t) pq.pos
    exact prime_failure (bound.trans pos) (evenX.mul_right q)
      (forbidden_of_mod_eq (eq.mul (Nat.mod_modEq q 15)) failure) both.2

end UnitaryDyadic
namespace UnitaryDyadic

/-- The multiplier is the unique odd prime divisor of the base. -/
theorem unique_multiplier {N : ℕ → ℕ → Prop}
    (split_interval : ∀ {d a j k : ℕ}, 0 < d → Odd j → Odd k →
      a=(d*j)*k → N d a → N d (d*j) ∧ N (d*j) a)
    (pair_at : ∀ {d a : ℕ}, 5≤d → 3*d≤a → N d a →
      (d+1).Prime ∧ (2^(d+2)-3 : ℕ).Prime)
    {b m : ℕ} (start : 5≤b) (no3 : ¬ 3∣m) (n : N b (b*m))
    (shape : ∃ q e s t : ℕ, q.Prime ∧ Odd q ∧ 0<e ∧ m=q^e ∧ b=2^s*q^t) :
    m.Prime ∧ Odd m ∧ m∣b ∧
      ∀ r : ℕ, r.Prime → Odd r → r∣b → r=m := by
  obtain ⟨q,e,s,t,pq,oq,ep,rfl,base⟩ := shape
  cases e with
  | zero => omega
  | succ f =>
    have three : 3≤q := by
      have lo := pq.two_le
      obtain ⟨r,eqn⟩ := oq
      omega
    have divides : q ∣ q^(f+1) := dvd_pow_self q (by omega)
    have q3 : q≠3 := fun eqn => no3 (eqn ▸ divides)
    have lo := three.trans (Nat.le_of_dvd (pow_pos pq.pos _) divides)
    have gap : 3*b ≤ b*q^(f+1) := by
      rw [Nat.mul_comm 3 b]
      exact Nat.mul_le_mul_left _ lo
    have first := pair_at start gap n
    have evenB : Even b := by
      obtain ⟨r,eqn⟩ := first.1.odd_of_ne_two (by omega)
      exact ⟨r,by omega⟩
    have one : f=0 := by
      by_contra nz
      have htop : b*q^(f+1)=(b*q)*q^f := by rw [pow_succ]; ring
      have next := (split_interval (by omega : 0<b) oq (oq.pow (n:=f)) htop n).2
      have further := three.trans (Nat.le_of_dvd (pow_pos pq.pos _) (dvd_pow_self q nz))
      have gap' : 3*(b*q) ≤ b*q^(f+1) := by
        rw [htop,Nat.mul_comm 3 (b*q)]
        exact Nat.mul_le_mul_left _ further
      have second := pair_at (start.trans (Nat.le_mul_of_pos_right _ pq.pos)) gap' next
      have excluded := consecutive_bases_impossible s t q pq q3 (base ▸ start) (base ▸ evenB)
      rw [←base] at excluded
      exact excluded ⟨first,second⟩
    subst f
    rw [pow_one]
    by_cases z : t=0
    · subst t
      simp only [pow_zero,mul_one] at base
      exact False.elim (binary_base_impossible s (base ▸ start) (base ▸ first))
    · have qb : q∣b := base ▸ dvd_mul_of_dvd_right (dvd_pow_self q z) (2^s)
      refine ⟨pq,oq,qb,?_⟩
      intro r pr oddr rb
      rw [base] at rb
      rcases pr.dvd_mul.mp rb with two | qpow
      · have rt := pr.dvd_of_dvd_pow two
        have eqn := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp rt
        exact False.elim ((by decide : ¬Odd (2:ℕ)) (eqn ▸ oddr))
      · exact (Nat.prime_dvd_prime_iff_eq pr pq).mp (pr.dvd_of_dvd_pow qpow)

end UnitaryDyadic

/-- A proper neutral extension picks out the unique odd prime dividing its base. -/
theorem NeutralExtension.unique_extension_multiplier {b m : ℕ} (hb : 5 ≤ b)
    (large : 1 < m) (odd : Odd m) (no3 : ¬ 3 ∣ m) (ext : Neutral b (b*m)) :
    m.Prime ∧ Odd m ∧ m ∣ b ∧ ∀ r : ℕ, r.Prime → Odd r → r ∣ b → r=m := by
  obtain ⟨Q,D,pr,seed,bal⟩ := ext
  exact UnitaryDyadic.unique_multiplier @NeutralExtension.split @NeutralExtension.forced_pair
    hb no3 ⟨Q,D,pr,seed,bal⟩ (NeutralHeight.exponent_shape (by omega) large odd pr seed bal)

namespace OddBlocks.Cubic
/-- A cubic subquotient forces a full chain of primes between its size
and the Mersenne number at the bottom of the chain. -/
lemma cubic_chain {a b Q : ℕ} {D : Finset ℕ} (hb : 5 ≤ b)
    (ht : ∀ p ∈ D, p.Prime ∧ p ≠ 2) (low : ∀ p ∈ D, 2^b < p)
    (bal : Q*(∏ p ∈ D, (1+p)) = 2^(a-b)*(∏ p ∈ D, p))
    (seed : 2^a+1 = (2^b+1)*Q)
    {m : ℕ} (hm : Odd m) (ac : a = (b*3)*m) :
    ∀ i : ℕ, 1 ≤ i → i ≤ b → (1+2^i*(2^b-1)).Prime := by
  let C := fun i : ℕ => 1+2^i*(2^b-1)
  have hbpow : 2 ≤ (2:ℕ)^b := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ b by omega)
  have sub1 : (2^b-1 : ℕ)+1 = 2^b := by omega
  have cubic : (2^b+1)*C b = (2:ℕ)^(b*3)+1 := by
    rw [pow_mul]
    dsimp [C]
    nlinarith [congrArg (fun x : ℕ => (2^b)^2*x) sub1, congrArg (fun x : ℕ => 2^b*x) sub1]
  have root : C b ∣ Q := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < (2:ℕ)^b+1 by positivity)
    rw [cubic,←seed,ac,pow_mul 2 (b*3) m]
    simpa using hm.nat_add_dvd_pow_add_pow ((2:ℕ)^(b*3)) 1
  have force (i : ℕ) (hi : 1 ≤ i) (ib : i ≤ b)
      (dv : C i ∣ Q*(∏ p ∈ D, (1+p))) : C i ∈ D := by
    have ipos := Nat.two_pow_pos i
    have cgt : 1 < C i := by dsimp [C]; nlinarith only [Nat.mul_pos ipos (show 0 < (2^b-1 : ℕ) by omega)]
    let q := (C i).minFac
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have qdvd : q ∣ C i := Nat.minFac_dvd _
    have nq : q ≠ 2 := by
      intro eq
      have ev : 2 ∣ 2^i*(2^b-1 : ℕ) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : i ≠ 0)) _
      have : 2 ∣ 1+2^i*(2^b-1 : ℕ) := by simpa only [eq] using (show q ∣ 1+2^i*(2^b-1 : ℕ) from qdvd)
      have := (Nat.dvd_add_left ev).mp this
      norm_num at this
    have all := qdvd.trans dv
    rw [bal] at all
    have nt : ¬q ∣ 2^(a-b) := fun z => nq ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow z))
    obtain ⟨p,hp,pd⟩ := (qp.prime.dvd_finsetProd_iff _).mp ((qp.dvd_mul.mp all).resolve_left nt)
    have eq := (Nat.prime_dvd_prime_iff_eq qp (ht p hp).1).mp pd
    have qm : q ∈ D := eq ▸ hp
    have pr : (C i).Prime := by
      by_contra bad
      have bound := Nat.minFac_sq_le_self (n := C i) (by omega) bad
      have qgt := low q qm
      have cs : C i ≤ C b := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ib)) 1
      have lt : C b < (2^b : ℕ)^2 := by
        dsimp [C]
        nlinarith only [congrArg (fun x : ℕ => 2^b*x) sub1,hbpow]
      have sq := Nat.pow_le_pow_left qgt.le 2
      change q^2 ≤ C i at bound
      omega
    exact (Nat.Prime.minFac_eq pr) ▸ qm
  have descend : ∀ n ≤ b, 1 ≤ b-n → C (b-n) ∈ D := by
    intro n
    induction n with
    | zero => intro _ _; simpa using force b (by omega) le_rfl (dvd_mul_of_dvd_left root _)
    | succ n ih =>
      intro nb hn
      have prev := ih (by omega) (by omega)
      have step : b-n = (b-(n+1))+1 := by omega
      have edge : C (b-(n+1)) ∣ 1+C (b-n) := by
        refine ⟨2,?_⟩
        dsimp [C]
        rw [step,pow_succ]
        ring
      exact force _ hn (Nat.sub_le ..) (dvd_mul_of_dvd_right
        (edge.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) prev)) _)
  intro i hi ib
  have cm := descend (b-i) (Nat.sub_le ..) (by omega)
  rw [show b-(b-i)=i by omega] at cm
  exact (ht (C i) cm).1

/-- A chain of this shape cannot consist entirely of primes for b ≥ 5. -/
lemma no_cubic_chain {b : ℕ} (hb : 5 ≤ b)
    (chain : ∀ i : ℕ, 1 ≤ i → i ≤ b → (1+2^i*(2^b-1)).Prime) : False := by
  by_cases small : b < 10
  · interval_cases b
    · exact (by norm_num : ¬Nat.Prime 63) (chain 1 (by decide) (by decide))
    · exact (by norm_num : ¬Nat.Prime 253) (chain 2 (by decide) (by decide))
    · exact (by norm_num : ¬Nat.Prime 255) (chain 1 (by decide) (by decide))
    · exact (by norm_num : ¬Nat.Prime 511) (chain 1 (by decide) (by decide))
    · exact (by norm_num : ¬Nat.Prime 1023) (chain 1 (by decide) (by decide))
  have five : 5 ∣ b := by
    by_contra nf
    have period : (2 : ZMod 11)^b = 2^(b%10) := by
      calc
        _ = (2 : ZMod 11)^(b%10 + 10*(b/10)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,mul_one]
    have table : ∀ r : Fin 10, r.val % 5 ≠ 0 →
        ∃ j : Fin 10, 1+(2:ZMod 11)^(j.val+1)*(2^r.val-1)=0 := by decide
    have rem : b%10%5 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
      exact fun eq => nf (Nat.dvd_of_mod_eq_zero eq)
    obtain ⟨j,bad⟩ := table ⟨b%10,Nat.mod_lt _ (by decide)⟩ rem
    let i := j.val+1
    have ib : i ≤ b := by dsimp [i]; omega
    have one : 1 ≤ (2:ℕ)^b := Nat.one_le_two_pow
    have dv : 11 ∣ (1+2^i*(2^b-1) : ℕ) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast [one]
      rw [period]
      exact bad
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (chain i (by dsimp [i]; omega) ib)).mp dv
    have lb : 2^4 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at lb
    have := Nat.mul_le_mul_right (2^b-1) (Nat.one_le_two_pow (n := i))
    omega
  obtain ⟨t,bt⟩ := five
  have tp : 0 < t := by omega
  let x := (2:ℕ)^t
  let i := 2*t-1
  have hi : 1 ≤ i := by dsimp [i]; omega
  have ib : i ≤ b := by dsimp [i]; omega
  let C := 1+2^i*(2^b-1 : ℕ)
  have cp : C.Prime := chain i hi ib
  have xx : 1 < x := Nat.one_lt_pow tp.ne' (by decide)
  have powb : (2:ℕ)^b = x^5 := by rw [bt,mul_comm,pow_mul]
  have powi : 2*2^i = x^2 := by
    rw [←pow_succ',show i+1= t*2 by dsimp [i]; omega,pow_mul]
  have low : x+1 < C := by
    have two : 2 ≤ (2:ℕ)^i := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hi
    have base : x < x^5 := by simpa using Nat.pow_lt_pow_right xx (show 1 < 5 by decide)
    dsimp [C]; rw [powb]
    nlinarith [Nat.mul_le_mul_right (x^5-1) two, Nat.sub_add_cancel (show 1 ≤ x^5 by omega)]
  have cop : (x+1).Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have dv : 2 ∣ x := dvd_pow_self 2 tp.ne'
    intro h
    have := (Nat.dvd_add_right dv).mp h
    norm_num at this
  have dv : x+1 ∣ C := by
    apply cop.dvd_of_dvd_mul_left
    apply (Nat.modEq_zero_iff_dvd).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    have hx : (x : ZMod (x+1)) = -1 := by
      have z : ((x+1 : ℕ) : ZMod (x+1)) = 0 := ZMod.natCast_self _
      push_cast at z
      exact eq_neg_of_add_eq_zero_left z
    dsimp only [C]
    push_cast [Nat.one_le_two_pow]
    have piZ : (2:ZMod (x+1))*2^i = (x:ZMod (x+1))^2 := by simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod (x+1))) powi
    have pbZ : (2:ZMod (x+1))^b = (x:ZMod (x+1))^5 := by simpa only [Nat.cast_ofNat,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod (x+1))) powb
    rw [hx] at piZ pbZ
    linear_combination (2^(i) : ZMod (x+1)) * 2 * pbZ - 2 * piZ
  exact (Nat.dvd_prime cp).mp dv |>.elim (by omega) (by omega)
end OddBlocks.Cubic

namespace NeutralExtension

/-- Pixelstorm44's cubic subquotient obstruction applies to every pure neutral
balance. The retention ratio places every fresh vertex above the cutoff. -/
theorem no_three_multiplier {b m : ℕ} (hb : 5≤b) (odd : Odd m)
    (ext : Neutral b (b*m)) : ¬3∣m := by
  obtain ⟨Q,T,pr,seed,bal⟩ := ext
  have cut := UnitaryExtension.fresh_large
    (UnitaryExtension.fresh_ratio (Nat.le_mul_of_pos_right b odd.pos) seed.symm bal)
  rintro ⟨t,mt⟩
  have ot := (Nat.odd_mul.mp (mt ▸ odd : Odd (3*t))).2
  apply OddBlocks.Cubic.no_cubic_chain hb
  exact OddBlocks.Cubic.cubic_chain
    hb pr cut bal seed.symm ot (by rw [mt,Nat.mul_assoc])

/-- Every proper pure neutral interval from a base at least five multiplies
by the unique odd prime divisor of that base. -/
theorem unconditional_unique_multiplier {b m : ℕ} (hb : 5 ≤ b) (hm : 1 < m)
    (odd : Odd m) (ext : Neutral b (b*m)) :
    m.Prime ∧ Odd m ∧ m ∣ b ∧ ∀ r : ℕ, r.Prime → Odd r → r ∣ b → r=m :=
  unique_extension_multiplier hb hm odd (no_three_multiplier hb odd ext) ext

end NeutralExtension


namespace OddBlocks

open Finset ArithmeticFunction

/-- The gain bound for a complete support passes to every allocated part. -/
theorem cap_subset {S L : Finset ℕ} (sub : L ⊆ S)
    (cap : (∏ p ∈ S, (p+1)) < 2*(∏ p ∈ S, p)) :
    (∏ p ∈ L, (p+1)) < 2*(∏ p ∈ L, p) := by
  classical
  let R := S \ L
  have dis : Disjoint L R := Finset.disjoint_left.mpr (fun _ hl hr => (mem_sdiff.mp hr).2 hl)
  have union : L∪R=S := union_sdiff_of_subset sub
  have inc : (∏ p ∈ R, p) ≤ ∏ p ∈ R, (p+1) := prod_le_prod' fun _ _ => by omega
  rw [← union,prod_union dis,prod_union dis] at cap
  have less := (Nat.mul_le_mul_left (∏ p ∈ L, (p+1)) inc).trans_lt cap
  rw [← Nat.mul_assoc 2] at less
  exact Nat.lt_of_mul_lt_mul_right less

/-- If an allocated quotient has dyadic payout, the strict upper gain
bound forces that payout to be its unique neutral power of two. -/
theorem neutral_of_dyadic_payout {b m Q s : ℕ} {T : Finset ℕ} (om : Odd m)
    (prime : ∀ p ∈ T, p.Prime ∧ 2 < p)
    (factor : 2^(b*m)+1=(2^b+1)*Q)
    (cap : (∏ p ∈ T, (p+1)) < 2*(∏ p ∈ T, p))
    (bal : Q*(∏ p ∈ T, (p+1))=2^s*(∏ p ∈ T, p)) :
    NeutralExtension.Neutral b (b*m) := by
  let a := b*m
  have ba : b ≤ a := Nat.le_mul_of_pos_right _ om.pos
  have lim : Q ≤ 2^(a-b) := by
    have mul : 2^b * (2:ℕ)^(a-b)=2^a := by rw [← pow_add, Nat.add_sub_of_le ba]
    have pos : 1 ≤ (2:ℕ)^(a-b) := Nat.one_le_two_pow
    have upper : (2^b+1)*Q ≤ (2^b+1)*2^(a-b) := by
      rw [←factor]
      change 2^a+1 ≤ _
      nlinarith only [mul,pos]
    exact Nat.le_of_mul_le_mul_left upper (by positivity)
  have Qpos : 0 < Q := by by_contra! z; rw [show Q=0 by omega] at factor; simp at factor
  have cp := Nat.mul_lt_mul_of_pos_left cap Qpos
  rw [bal] at cp
  have size : 2^s < 2*Q := Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cp :
    2^s*(∏ p ∈ T,p) < (2*Q)*(∏ p ∈ T,p))
  have high : s < (a-b)+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    simpa [pow_succ,Nat.mul_comm] using size.trans_le (Nat.mul_le_mul_left 2 lim)
  have group : Q*(∏ p ∈ T, (1+p))=2^s*(∏ p ∈ T,p) := by
    simpa only [Nat.add_comm 1] using bal
  have low : a-b ≤ s := NeutralExtension.source_baseline ba (fun p hp => (prime p hp).1) factor group
  exact ⟨Q,T,(fun p hp => ⟨(prime p hp).1,(prime p hp).2.ne'⟩),factor.symm,
    (show s=a-b by omega) ▸ group⟩

/-- A quotient crossing a composite odd multiplier spends an odd factor
of its particular payout, independently of the rest of the completion. -/
theorem composite_block_cost {b m Q D : ℕ} {T : Finset ℕ}
    (hb : 5≤b) (om : Odd m) (big : 1 < m) (comp : ¬m.Prime) (dpos : 0<D)
    (prime : ∀ p ∈ T, p.Prime ∧ 2<p) (factor : 2^(b*m)+1=(2^b+1)*Q)
    (cap : (∏ p ∈ T,(p+1))<2*(∏ p ∈ T,p))
    (bal : Q*(∏ p ∈ T,(p+1))=D*(∏ p ∈ T,p)) : 0 < cardFactors (ordCompl[2] D) := by
  by_contra! nothing
  have zer : cardFactors (ordCompl[2] D) = 0 := by omega
  have one := (cardFactors_eq_zero_iff_eq_zero_or_one.mp zer).resolve_left (Nat.ordCompl_pos 2 dpos.ne').ne'
  have deq : D=2^D.factorization 2 := by simpa [one] using (Nat.ordProj_mul_ordCompl_eq_self D 2).symm
  rw [deq] at bal
  have neutral := neutral_of_dyadic_payout om prime factor cap bal
  exact comp (NeutralExtension.unconditional_unique_multiplier hb big om neutral).1

/-- Every pair of odd factors beyond the bottom three consumes a fresh
odd prime occurrence. The fixed binary base can be any positive integer. -/
theorem odd_factor_chain (B K : ℕ) (bpos : 0 < B) (L : List ℕ) :
    ∀ {M : ℕ} {S : Finset ℕ}, 0 < M →
      (∀ q ∈ L, q.Prime ∧ Odd q) → (∀ p ∈ S, p.Prime ∧ 2<p) →
      (∏ p ∈ S, (p+1))<2*(∏ p ∈ S, p) →
      (2^(B*L.prod)+1)*K*(∏ p ∈ S,(p+1))=M*(∏ p ∈ S,p) →
      L.length ≤ 2*cardFactors (ordCompl[2] M)+3 := by
  induction L using List.twoStepInduction with
  | nil => intros; simp
  | singleton x => intros; simp
  | cons_cons x y L ih _ =>
    intro M S mpos oddL prime cap eqn
    have hx := oddL x (by simp)
    have hy := oddL y (by simp)
    have tail (q : ℕ) (mem : q ∈ L) : q.Prime ∧ Odd q := oddL q (by simp [mem])
    by_cases small : L.length ≤ 1
    · simp only [List.length_cons]; omega
    let b := B*L.prod
    have hb : 5 ≤ b := by
      cases L with
      | nil => simp at small
      | cons z zs =>
        cases zs with
        | nil => simp at small
        | cons w ws =>
          have h1 := (tail z (by simp)).1.two_le
          have h2 := (tail w (by simp)).1.two_le
          have o1 := (tail z (by simp)).2
          obtain ⟨j,hj⟩ := o1
          have z3 : 3 ≤ z := by omega
          have wpos : 0 < ws.prod := List.prod_pos (fun q h => (tail q (by simp [h])).1.pos)
          change 5 ≤ B*(z*(w*ws.prod))
          nlinarith only [Nat.mul_le_mul bpos (Nat.mul_le_mul z3 (Nat.mul_le_mul h2 wpos))]
    have om : Odd (x*y) := hx.2.mul hy.2
    have comp : ¬(x*y).Prime := by
      intro pp
      rcases (Nat.dvd_prime pp).mp (dvd_mul_right x y) with one | same
      · exact hx.1.ne_one one
      · exact (Nat.mul_lt_mul_of_pos_left hy.1.one_lt hx.1.pos).ne (by simpa using same)
    have big : 1 < x*y := by have := Nat.mul_le_mul hx.1.two_le hy.1.two_le; omega
    have div : (2:ℕ)^b+1 ∣ 2^(b*(x*y))+1 := by
      simpa only [one_pow,←pow_mul] using om.nat_add_dvd_pow_add_pow (2^b) 1
    obtain ⟨Q,factor⟩ := div
    have exp : B*(x::y::L).prod=b*(x*y) := by simp [b]; ring
    rw [exp,factor] at eqn
    have all : ((2^b+1)*K)*Q*(∏ p ∈ S, (p+1))=M*(∏ p ∈ S,p) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using eqn
    obtain ⟨U,V,_,un,C,D,cd,left,right⟩ := UnitaryDyadic.split_two_sources _ _ _ _ prime all
    have us : U ⊆ S := un ▸ Finset.subset_union_left
    have vs : V ⊆ S := un ▸ Finset.subset_union_right
    have pos : 0<C*D := cd ▸ mpos
    have cp : 0<C := Nat.pos_of_mul_pos_right pos
    have dp : 0<D := Nat.pos_of_mul_pos_left pos
    have spent := composite_block_cost hb om big comp dp (fun p h => prime p (vs h)) factor
      (cap_subset vs cap) right
    have prev := ih cp tail (fun p h => prime p (us h)) (cap_subset us cap) left
    rw [←cd,Nat.ordCompl_mul,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne' (Nat.ordCompl_pos 2 dp.ne').ne']
    simp only [List.length_cons]
    omega

/-- For a fixed odd core, all odd prime factors of the exponent (with
multiplicity) share a bound that depends only on the core. -/
theorem fixed_core_odd_factors {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    cardFactors (ordCompl[2] a) ≤ 2*cardFactors c+3 := by
  let C := ∏ p ∈ c.primeFactors,(1+p^c.factorization p)
  have cle : c ≤ C := (Nat.prod_factorization_pow_eq_self hc.pos.ne').symm ▸
    (Finset.prod_le_prod' (fun p (_ : p ∈ c.primeFactors) => by omega :
      ∀ p ∈ c.primeFactors, p^c.factorization p ≤ 1+p^c.factorization p))
  have pr (p : ℕ) (hp : p∈S) : p.Prime ∧ 2<p := by
    have no2 : p≠2 := by
      rintro rfl; exact (hs 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    exact ⟨(hs p hp).1,lt_of_le_of_ne (hs p hp).1.two_le no2.symm⟩
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at balance
  have eqn : (2^a+1)*C*(∏ p ∈ S,(p+1))=(2*(2^a*c))*(∏ p ∈ S,p) := by
    simpa only [C,Nat.add_comm 1] using balance
  have cap : (∏ p ∈ S,(p+1))<2*(∏ p ∈ S,p) := by
    have less : 2^a*c<(2^a+1)*C :=
      (by nlinarith only [hc.pos] : 2^a*c<(2^a+1)*c).trans_le (Nat.mul_le_mul_left _ cle)
    have pos : 0<∏ p ∈ S,p := prod_pos (fun p h => (pr p h).1.pos)
    by_contra! bad
    have one := Nat.mul_le_mul_left ((2^a+1)*C) bad
    have two := Nat.mul_lt_mul_of_pos_right less (show 0<2*(∏ p ∈ S,p) by positivity)
    nlinarith only [eqn,one,two]
  let v := ordCompl[2] a
  have vpos : 0 < v := Nat.ordCompl_pos 2 ha.ne'
  let base := 2^a.factorization 2
  have recover : base*v.primeFactorsList.prod=a := by
    rw [Nat.prod_primeFactorsList vpos.ne']
    exact Nat.ordProj_mul_ordCompl_eq_self a 2
  have primes (q : ℕ) (mem : q∈v.primeFactorsList) : q.Prime ∧ Odd q := by
    have pq := Nat.prime_of_mem_primeFactorsList mem
    refine ⟨pq,pq.odd_of_ne_two ?_⟩
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (Nat.dvd_of_mem_primeFactorsList mem)
  have paid := odd_factor_chain base C (by dsimp [base]; positivity) v.primeFactorsList
    (show 0<2*(2^a*c) by have := hc.pos; positivity) primes pr cap (recover ▸ eqn)
  rw [show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ]; ring,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr hc.not_two_dvd_nat)] at paid
  exact paid

theorem divisors_le_two_pow_factors {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2^cardFactors n := by
  rw [Nat.card_divisors hn, cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro p _
  exact (n.factorization p).lt_two_pow_self

end OddBlocks

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4.H1 := by
  intro c hc _
  refine ⟨2^(2*ArithmeticFunction.cardFactors c+3),?_⟩
  intro a S
  dsimp only
  intro ha _ _ hp hbal
  have h := OddBlocks.fixed_core_odd_factors (by omega : 0<a) hc hp hbal
  exact (OddBlocks.divisors_le_two_pow_factors (Nat.ordCompl_pos 2 (by omega : a≠0)).ne').trans
    (Nat.pow_le_pow_right (by decide) h)

namespace OddBlocks

open Finset ArithmeticFunction

/-- Remove one cyclotomic block whose assigned supporters cannot yield
a neutral quotient. Its odd divisor is unavailable to the remaining blocks. -/
theorem remove_charged {b m K M : ℕ} {S : Finset ℕ}
    (om : Odd m) (mpos : 0 < M)
    (forbid : ¬ NeutralExtension.Neutral b (b*m))
    (pr : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (cap : (∏ p ∈ S,(p+1)) < 2*(∏ p ∈ S,p))
    (bal : (2^(b*m)+1)*K*(∏ p ∈ S,(p+1))=M*(∏ p ∈ S,p)) :
    ∃ (C : ℕ) (U : Finset ℕ), 0 < C ∧
      (∀ p ∈ U, p.Prime ∧ 2 < p) ∧
      (∏ p ∈ U,(p+1)) < 2*(∏ p ∈ U,p) ∧
      (2^b+1)*K*(∏ p ∈ U,(p+1))=C*(∏ p ∈ U,p) ∧
      cardFactors (ordCompl[2] C)+1 ≤ cardFactors (ordCompl[2] M) := by
  have div : (2:ℕ)^b+1 ∣ 2^(b*m)+1 := by
    simpa only [one_pow,←pow_mul] using om.nat_add_dvd_pow_add_pow (2^b) 1
  obtain ⟨Q,factor⟩ := div
  rw [factor] at bal
  have all : ((2^b+1)*K)*Q*(∏ p ∈ S, (p+1))=M*(∏ p ∈ S,p) := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bal
  obtain ⟨U,V,_,un,C,D,cd,left,right⟩ := UnitaryDyadic.split_two_sources _ _ _ _ pr all
  have us : U ⊆ S := un ▸ Finset.subset_union_left
  have vs : V ⊆ S := un ▸ Finset.subset_union_right
  have pos : 0<C*D := cd ▸ mpos
  have cp : 0<C := Nat.pos_of_mul_pos_right pos
  have dp : 0<D := Nat.pos_of_mul_pos_left pos
  have spent : 0 < cardFactors (ordCompl[2] D) := by
    by_contra! no
    have zero : cardFactors (ordCompl[2] D)=0 := by omega
    have one := (cardFactors_eq_zero_iff_eq_zero_or_one.mp zero).resolve_left (Nat.ordCompl_pos 2 dp.ne').ne'
    have pure : D=2^D.factorization 2 := by simpa [one] using (Nat.ordProj_mul_ordCompl_eq_self D 2).symm
    rw [pure] at right
    exact forbid (neutral_of_dyadic_payout om (fun p h => pr p (vs h)) factor (cap_subset vs cap) right)
  refine ⟨C,U,cp,(fun p h => pr p (us h)),cap_subset us cap,left,?_⟩
  rw [←cd,Nat.ordCompl_mul,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne' (Nat.ordCompl_pos 2 dp.ne').ne']
  omega

/-- For a prime multiplier q, a different odd prime already in the base
forces this block to spend a core factor. -/
theorem forbid_other_prime {b q r : ℕ} (hb : 5 ≤ b) (pq : q.Prime) (oq : Odd q)
    (pr : r.Prime) (oddr : Odd r) (dv : r ∣ b) (ne : r ≠ q) :
    ¬ NeutralExtension.Neutral b (b*q) := fun ext =>
  ne ((NeutralExtension.unconditional_unique_multiplier hb pq.one_lt oq ext).2.2.2 r pr oddr dv)

/-- Put two different odd prime factors at the bottom of the chain.
The second factor and every later factor then spend different odd
prime occurrences, regardless of how the remaining factors repeat. -/
theorem mixed_factor_chain {u v B K : ℕ} (hb : 5 ≤ B)
    (hu : u.Prime) (ou : Odd u) (ub : u ∣ B)
    (hv : v.Prime) (ov : Odd v) (uv : u ≠ v) (L : List ℕ) :
    ∀ {M : ℕ} {S : Finset ℕ}, 0 < M → (∀ q ∈ L, q.Prime ∧ Odd q) →
      (∀ p ∈ S, p.Prime ∧ 2<p) →
      (∏ p ∈ S, (p+1))<2*(∏ p ∈ S, p) →
      (2^(B*v*L.prod)+1)*K*(∏ p ∈ S,(p+1))=M*(∏ p ∈ S,p) →
      L.length+1 ≤ cardFactors (ordCompl[2] M) := by
  induction L with
  | nil =>
    intro M S mp _ pr cap bal
    simp only [List.prod_nil,mul_one] at bal
    have no := forbid_other_prime hb hv ov hu ou ub uv
    obtain ⟨C,U,_,_,_,_,cost⟩ := remove_charged ov mp no pr cap bal
    simp only [List.length_nil]; omega
  | cons q L ih =>
    intro M S mp pL pr cap bal
    obtain ⟨pq,oq⟩ := pL q (by simp)
    have tail (x : ℕ) (mem : x∈L) := pL x (List.mem_cons_of_mem _ mem)
    have lp := List.prod_pos (fun x h => (tail x h).1.pos)
    let b := B*v*L.prod
    have hb' : 5 ≤ b := hb.trans ((Nat.le_mul_of_pos_right _ hv.pos).trans (Nat.le_mul_of_pos_right _ lp))
    have ud : u ∣ b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ub v) L.prod
    have vd : v ∣ b := dvd_mul_of_dvd_left (dvd_mul_left v B) L.prod
    have no : ¬ NeutralExtension.Neutral b (b*q) := by
      by_cases eq : u=q
      · exact forbid_other_prime hb' pq oq hv ov vd (eq ▸ uv.symm)
      · exact forbid_other_prime hb' pq oq hu ou ud eq
    rw [show B*v*(q::L).prod=b*q by simp [b]; ring] at bal
    obtain ⟨C,U,cp,pr',cap',left,cost⟩ := remove_charged oq mp no pr cap bal
    have lower := ih cp tail pr' cap' left
    simp only [List.length_cons]; omega

/-- Mixed odd parts have at most one uncharged prime occurrence. -/
theorem fixed_core_mixed_bound {a c u v : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hu : u.Prime) (ou : Odd u) (hu5 : 5 ≤ u)
    (hv : v.Prime) (ov : Odd v) (uv : u ≠ v) (du : u ∣ a) (dv : v ∣ a)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    cardFactors (ordCompl[2] a) ≤ cardFactors c+1 := by
  let C := ∏ p ∈ c.primeFactors,(1+p^c.factorization p)
  have cle : c ≤ C := (Nat.prod_factorization_pow_eq_self hc.pos.ne').symm ▸
    (Finset.prod_le_prod' (fun p (_ : p ∈ c.primeFactors) => by omega :
      ∀ p ∈ c.primeFactors, p^c.factorization p ≤ 1+p^c.factorization p))
  have pr (p : ℕ) (hp : p∈S) : p.Prime ∧ 2<p := by
    have no2 : p≠2 := by rintro rfl; exact (hs 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    exact ⟨(hs p hp).1,lt_of_le_of_ne (hs p hp).1.two_le no2.symm⟩
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at balance
  have eqn : (2^a+1)*C*(∏ p ∈ S,(p+1))=(2*(2^a*c))*(∏ p ∈ S,p) := by simpa only [C,Nat.add_comm 1] using balance
  have cap : (∏ p ∈ S,(p+1))<2*(∏ p ∈ S,p) := by
    have less : 2^a*c<(2^a+1)*C :=
      (by nlinarith only [hc.pos] : 2^a*c<(2^a+1)*c).trans_le (Nat.mul_le_mul_left _ cle)
    have pos : 0<∏ p ∈ S,p := prod_pos (fun p h => (pr p h).1.pos)
    by_contra! bad
    have one := Nat.mul_le_mul_left ((2^a+1)*C) bad
    have two := Nat.mul_lt_mul_of_pos_right less (show 0<2*(∏ p ∈ S,p) by positivity)
    nlinarith only [eqn,one,two]
  let h := 2^a.factorization 2
  let n := ordCompl[2] a
  have heq : h*n=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have ond : (u*v).Coprime h := ((Nat.coprime_two_right.mpr (ou.mul ov)).pow_right _)
  have product_dvd := ((Nat.coprime_primes hu hv).mpr uv).mul_dvd_of_dvd_of_dvd du dv
  rw [←heq] at product_dvd
  have joint : u*v ∣ n := ond.dvd_of_dvd_mul_left product_dvd
  obtain ⟨w,hw⟩ := joint
  have wn : w≠0 := by rintro rfl; simp at hw; exact (Nat.ordCompl_pos 2 ha.ne').ne' hw
  have oddn := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha.ne')
  have ow := Odd.of_dvd_nat oddn (hw ▸ dvd_mul_left w (u*v))
  have primes (q : ℕ) (mem : q∈w.primeFactorsList) : q.Prime ∧ Odd q :=
    ⟨Nat.prime_of_mem_primeFactorsList mem, Odd.of_dvd_nat ow (Nat.dvd_of_mem_primeFactorsList mem)⟩
  have endp : (h*u)*v*w.primeFactorsList.prod=a := by
    rw [Nat.prod_primeFactorsList wn, ←heq, hw]; ring
  have huB : 5≤h*u := hu5.trans (Nat.le_mul_of_pos_left _ (by dsimp [h]; positivity))
  have paid := mixed_factor_chain (K := C) huB hu ou (dvd_mul_left u h) hv ov uv w.primeFactorsList
    (show 0<2*(2^a*c) by have := hc.pos; positivity) primes pr cap (endp ▸ eqn)
  rw [show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ]; ring,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr hc.not_two_dvd_nat)] at paid
  change cardFactors n ≤ _
  rw [hw,cardFactors_mul (Nat.mul_ne_zero hu.ne_zero hv.ne_zero) wn,
    cardFactors_mul hu.ne_zero hv.ne_zero,cardFactors_apply_prime hu,cardFactors_apply_prime hv,cardFactors_apply]
  omega

end OddBlocks

namespace OddBlocks

open Finset ArithmeticFunction

/-- An allocated block cannot take a simple prime that divides the other
source. If that prime occurs in the partitioned support, it is coprime
to the whole payout, and hence to the payout of the other source. -/
theorem absent_from_second {p F M C D : ℕ} {S U V : Finset ℕ}
    (pp : p.Prime) (div : p ∣ F)
    (prime : ∀ q ∈ S, q.Prime ∧ ¬q ∣ M)
    (un : U ∪ V=S) (dis : Disjoint U V) (cd : C*D=M)
    (left : F*(∏ q ∈ U, (q+1))=C*(∏ q ∈ U,q)) : p ∉ V := by
  intro pv
  have ps : p ∈ S := un ▸ mem_union_right U pv
  have pd := dvd_mul_of_dvd_left div (∏ q ∈ U, (q+1))
  rw [left] at pd
  rcases pp.dvd_mul.mp pd with h | h
  · exact (prime p ps).2 (cd ▸ dvd_mul_of_dvd_left h D)
  · obtain ⟨q,hq,dq⟩ := (pp.prime.dvd_finsetProd_iff _).mp h
    have eq := (Nat.prime_dvd_prime_iff_eq pp (prime q (un ▸ mem_union_left V hq)).1).mp dq
    exact Finset.disjoint_left.mp dis (eq ▸ hq) pv

/-- Adjoining the missing classical base support turns a neutral block
into a squarefree odd-part completion at its upper binary exponent. -/
theorem splice_classical {b a Q : ℕ} {F T : Finset ℕ} (ba : b≤a)
    (dis : Disjoint F T)
    (prF : ∀ p ∈ F, p.Prime ∧ p≠2) (prT : ∀ p ∈ T, p.Prime ∧ p≠2)
    (classicalBase : (2^b+1)*(∏ p ∈ F,(p+1))=2^(b+1)*(∏ p ∈ F,p))
    (seed : (2^b+1)*Q=2^a+1)
    (neutral : Q*(∏ p ∈ T,(1+p))=2^(a-b)*(∏ p ∈ T,p)) :
    a=1 ∨ a=2 ∨ a=6 ∨ a=0 := by
  by_cases az : a=0
  · exact Or.inr (Or.inr (Or.inr az))
  have all (p : ℕ) (hp : p∈F∪T) : p.Prime ∧ p≠2 := (Finset.mem_union.mp hp).elim (prF p) (prT p)
  have upper : (2^a+1)*(∏p∈F∪T,(p+1))=2^(a+1)*(∏p∈F∪T,p) := by
    rw [←seed, Finset.prod_union dis, Finset.prod_union dis]
    have dyad : (2:ℕ)^(b+1)*2^(a-b)=2^(a+1) := by rw [←pow_add,show b+1+(a-b)=a+1 by omega]
    have top : Q*(∏ q∈T,(q+1))=2^(a-b)*(∏ q∈T,q) := by simpa only [Nat.add_comm 1] using neutral
    calc
      (2^b+1)*Q*((∏ p∈F,(p+1))*(∏ p∈T,(p+1))) =
          ((2^b+1)*(∏ p∈F,(p+1)))*(Q*(∏ p∈T,(p+1))) := by ring
      _ = _ := by rw [classicalBase,top,←dyad]; ring
  rcases OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.core all upper (by omega) with h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inl h.1))

/-- For an actual allocated quotient of the seed with lower exponent 1
or 2, dyadic payout bounds the entire upper exponent by six. The other
source contains the lower Fermat prime, which supplies the disjointness
needed for Graham's squarefree classification. -/
theorem small_base_dyadic {b m K Q j C D M : ℕ} {S U T : Finset ℕ}
    (base : b=1 ∨ b=2) (om : Odd m)
    (pr : ∀ q ∈ S, q.Prime ∧ 2<q ∧ ¬q ∣ M)
    (un : U ∪ T=S) (dis : Disjoint U T) (cd : C*D=M)
    (left : ((2^b+1)*K)*(∏ q ∈ U,(q+1))=C*(∏ q ∈ U,q))
    (seed : (2^b+1)*Q=2^(b*m)+1)
    (cap : (∏ p ∈ T,(p+1)) < 2*(∏ p ∈ T,p))
    (right : Q*(∏ q ∈ T,(q+1))=2^j*(∏ q ∈ T,q)) :
    (b=1 → m=1) ∧ (b=2 → m=1 ∨ m=3) := by
  have inS {p : ℕ} (ht : p∈T) : p∈S := un ▸ mem_union_right U ht
  have pq (p : ℕ) (h : p∈T) : p.Prime ∧ 2<p := ⟨(pr p (inS h)).1,(pr p (inS h)).2.1⟩
  have no (p : ℕ) (hp : p.Prime) (d : p ∣ 2^b+1) : p∉T :=
    absent_from_second hp (dvd_mul_of_dvd_left d K) (fun z hz => ⟨(pr z hz).1,(pr z hz).2.2⟩)
      un dis cd left
  have exactPow : j=b*m-b := by
    have ba := Nat.le_mul_of_pos_right b om.pos
    have db := NeutralExtension.source_baseline ba (fun p h => (pq p h).1) seed.symm (by simpa only [Nat.add_comm 1] using right)
    have lim : Q ≤ 2^(b*m-b) := by
      have pow : 2^b*(2:ℕ)^(b*m-b)=2^(b*m) := by rw [←pow_add,Nat.add_sub_of_le ba]
      refine Nat.le_of_mul_le_mul_left (c := 2^b+1) ?_ (by positivity)
      nlinarith only [seed,pow,Nat.one_le_two_pow (n:=b*m-b)]
    have qp : 0<Q := by by_contra! h; rw [show Q=0 by omega] at seed; simp at seed
    have sc := Nat.mul_lt_mul_of_pos_left cap qp
    rw [right] at sc
    have sz : 2^j < 2*Q := Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using sc :
      2^j*(∏ q∈T,q) < (2*Q)*(∏ q∈T,q))
    have up : j < (b*m-b)+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (by simpa only [pow_succ,Nat.mul_comm] using sz.trans_le (Nat.mul_le_mul_left 2 lim))
    omega
  have bal : Q*(∏p∈T,(1+p))=2^(b*m-b)*(∏p∈T,p) := by
    rw [←exactPow]; simpa only [Nat.add_comm 1] using right
  have primes (p : ℕ) (h : p∈T) : p.Prime ∧ p≠2 := ⟨(pq p h).1,(pq p h).2.ne'⟩
  obtain ⟨n,hn⟩ := om
  rcases base with rfl | rfl
  · have fresh3 := no 3 (by decide) (by decide)
    have g := splice_classical (F := {3}) (Nat.le_mul_of_pos_right _ (by omega : 0 < m))
      (Finset.disjoint_singleton_left.mpr fresh3) (by intro p hp; simp at hp; subst p; decide) primes
      (by decide) seed bal
    constructor <;> intro _ <;> omega
  · have fresh5 := no 5 (by decide) (by decide)
    have large := UnitaryExtension.fresh_large (UnitaryExtension.fresh_ratio (Nat.le_mul_of_pos_right 2 (by omega : 0 < m)) seed.symm bal)
    have fresh3 : 3∉T := by intro h; have := large 3 h; omega
    have disBase : Disjoint ({3,5}:Finset ℕ) T := by simpa only [Finset.disjoint_insert_left,Finset.disjoint_singleton_left] using And.intro fresh3 fresh5
    have g := splice_classical (F := {3,5}) (Nat.le_mul_of_pos_right 2 (by omega : 0 < m))
      disBase (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl|rfl <;> decide) primes
      (by decide) seed bal
    constructor <;> intro _ <;> omega

end OddBlocks

namespace OddBlocks
open Finset ArithmeticFunction

private theorem one_parent_again {Q k : ℕ} {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime ∧ p≠2)
    (bal : Q*(∏ p ∈ T, (1+p))=2^k*(∏ p ∈ T, p)) (q : ℕ) (hq : q∈T)
    (p : ℕ) (hp : p∈T) (r : ℕ) (hr : r∈T) (dp : q∣1+p) (dr : q∣1+r) : p=r := by
  classical
  by_contra ne
  have hqr := (pr q hq).1
  have fs : ({p,r} : Finset ℕ) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have dd : q^2 ∣ ∏ p ∈ T, (1+p) := by
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset (f:=fun z : ℕ => 1+z) _ _ fs)
    simpa [ne,pow_two] using Nat.mul_dvd_mul dp dr
  have full := dvd_mul_of_dvd_right dd Q
  rw [bal] at full
  have cop := (Nat.coprime_primes hqr Nat.prime_two).mpr (pr q hq).2
  have inT : q^2 ∣ ∏ z ∈ T, z := ((cop.pow_left 2).pow_right k).dvd_of_dvd_mul_left full
  have nz : ∏ z ∈ T, z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z h => (pr z h).1.ne_zero
  have fac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hqr.ne_zero) nz).mpr inT q
  rw [hqr.factorization_pow,Finsupp.single_eq_same, Nat.factorization_prod (fun z h => (pr z h).1.ne_zero),Finsupp.finsetSum_apply] at fac
  have val : (∑ z ∈ T, z.factorization q) = ∑ z ∈ T, (if z=q then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [(pr z hz).1.factorization,Finsupp.single_apply]
  rw [val,Finset.sum_ite_eq'] at fac
  simp [hq] at fac

/-- A pure neutral quotient beginning at an odd base at least three
would have a Mersenne leaf of composite index b+1. -/
theorem no_neutral_odd_start {b m : ℕ} (hb : 3 ≤ b) (ob : Odd b)
    (hm : 3 ≤ m) (om : Odd m) : ¬ NeutralExtension.Neutral b (b*m) := by
  rintro ⟨Q,T,pr,seed,bal⟩
  have dist : 3*b ≤ b*m := by simpa [Nat.mul_comm 3 b] using Nat.mul_le_mul_left b hm
  have ratio := UnitaryExtension.fresh_ratio (Nat.le_mul_of_pos_right b om.pos) seed.symm bal
  have leaf := UnitaryDyadic.forced_mersenne_in_extension T (by omega : 2 ≤ b) dist
    (UnitaryExtension.fresh_large ratio) pr
    (UnitaryExtension.fresh_closed (fun q h => (pr q h).1) bal)
    (one_parent_again pr bal) ratio
  have ip := Nat.Prime.of_mersenne (p := b+1) (by simpa only [mersenne] using (pr _ leaf).1)
  have two : 2 ∣ b+1 := by obtain ⟨v,h⟩ := ob; exact ⟨v+1,by omega⟩
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ip).mp two
  omega

/-- In a completion at an odd exponent, every odd prime multiplier
consumes a distinct odd prime occurrence of the payout. -/
theorem one_cost_per_odd_factor (K : ℕ) (L : List ℕ) :
    ∀ {M : ℕ} {S : Finset ℕ}, 0 < M → (∀ q ∈ L, q.Prime ∧ Odd q) →
      (∀ p ∈ S, p.Prime ∧ 2<p ∧ ¬p ∣ M) →
      (∏ p ∈ S,(p+1))<2*(∏ p ∈ S,p) →
      (2^L.prod+1)*K*(∏ p ∈ S,(p+1))=M*(∏ p ∈ S,p) →
      L.length ≤ cardFactors (ordCompl[2] M) := by
  induction L with
  | nil => intros; simp
  | cons q L ih =>
    intro M S mp primes pr cap eqn
    obtain ⟨pq,oq⟩ := primes q (by simp)
    have tail (p : ℕ) (mem : p∈L) := primes p (List.mem_cons_of_mem _ mem)
    let b := L.prod
    have ob : Odd b := by
      dsimp [b]
      apply List.prod_induction Odd (fun _ _ => Odd.mul) odd_one
      intro p hp
      exact (tail p hp).2
    have qq := pq.two_le
    have q3 : 3≤q := by obtain ⟨j,hj⟩ := oq; omega
    have div : (2:ℕ)^b+1 ∣ 2^(b*q)+1 := by
      simpa only [one_pow,←pow_mul] using oq.nat_add_dvd_pow_add_pow (2^b) 1
    obtain ⟨Q,factor⟩ := div
    rw [show (q::L).prod=b*q by simp [b,Nat.mul_comm],factor] at eqn
    have all : ((2^b+1)*K)*Q*(∏ p ∈ S,(p+1))=M*(∏ p ∈ S,p) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using eqn
    obtain ⟨U,T,dis,un,C,D,cd,left,right⟩ := UnitaryDyadic.split_two_sources _ _ _ _
      (fun p h => ⟨(pr p h).1,(pr p h).2.1⟩) all
    have us : U⊆S := un ▸ Finset.subset_union_left
    have ts : T⊆S := un ▸ Finset.subset_union_right
    have pos : 0<C*D := cd ▸ mp
    have cp : 0<C := Nat.pos_of_mul_pos_right pos
    have dp : 0<D := Nat.pos_of_mul_pos_left pos
    have up (p : ℕ) (h : p∈U) : p.Prime ∧ 2<p ∧ ¬p ∣ C :=
      ⟨(pr p (us h)).1,(pr p (us h)).2.1,fun d => (pr p (us h)).2.2 (cd ▸ dvd_mul_of_dvd_left d D)⟩
    have spent : 0 < cardFactors (ordCompl[2] D) := by
      by_contra! no
      have zero : cardFactors (ordCompl[2] D)=0 := by omega
      have one := (cardFactors_eq_zero_iff_eq_zero_or_one.mp zero).resolve_left (Nat.ordCompl_pos 2 dp.ne').ne'
      have pure : D=2^D.factorization 2 := by simpa [one] using (Nat.ordProj_mul_ordCompl_eq_self D 2).symm
      rw [pure] at right
      by_cases small : b=1
      · have result := small_base_dyadic (.inl small) oq pr un dis cd left factor.symm (cap_subset ts cap) right
        have := result.1 small
        omega
      · have hb : 3≤b := by obtain ⟨z,hz⟩ := ob; omega
        exact no_neutral_odd_start hb ob q3 oq (neutral_of_dyadic_payout oq
          (fun p h => ⟨(pr p (ts h)).1,(pr p (ts h)).2.1⟩) factor (cap_subset ts cap) right)
    have prev := ih cp tail up (cap_subset us cap) left
    rw [←cd,Nat.ordCompl_mul,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne' (Nat.ordCompl_pos 2 dp.ne').ne']
    simp only [List.length_cons]; omega

theorem fixed_core_odd_exponent {a c : ℕ} {S : Finset ℕ}
    (oa : Odd a) (hc : Odd c) (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    cardFactors a ≤ cardFactors c := by
  let C := ∏ p ∈ c.primeFactors,(1+p^c.factorization p)
  have cle : c ≤ C := (Nat.prod_factorization_pow_eq_self hc.pos.ne').symm ▸
    (Finset.prod_le_prod' (fun p (_ : p ∈ c.primeFactors) => by omega :
      ∀ p ∈ c.primeFactors, p^c.factorization p ≤ 1+p^c.factorization p))
  have pr (p : ℕ) (hp : p∈S) : p.Prime ∧ 2<p ∧ ¬p ∣  2*(2^a*c) := by
    have no2 : p≠2 := by rintro rfl; exact (hs 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 oa.pos.ne') c)
    refine ⟨(hs p hp).1,lt_of_le_of_ne (hs p hp).1.two_le no2.symm,?_⟩
    intro d
    rcases (hs p hp).1.dvd_mul.mp d with two | old
    · exact no2 ((Nat.prime_dvd_prime_iff_eq (hs p hp).1 Nat.prime_two).mp two)
    · exact (hs p hp).2 old
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times oa.pos hc] at balance
  have eqn : (2^a+1)*C*(∏ p ∈ S,(p+1))=(2*(2^a*c))*(∏ p ∈ S,p) := by simpa only [C,Nat.add_comm 1] using balance
  have cap : (∏ p ∈ S,(p+1))<2*(∏ p ∈ S,p) := by
    have less : 2^a*c<(2^a+1)*C :=
      (by nlinarith only [hc.pos] : 2^a*c<(2^a+1)*c).trans_le (Nat.mul_le_mul_left _ cle)
    have pos : 0<∏ p ∈ S,p := prod_pos (fun p h => (pr p h).1.pos)
    by_contra! bad
    have one := Nat.mul_le_mul_left ((2^a+1)*C) bad
    have two := Nat.mul_lt_mul_of_pos_right less (show 0<2*(∏ p ∈ S,p) by positivity)
    nlinarith only [eqn,one,two]
  have primes (q : ℕ) (mem : q∈a.primeFactorsList) : q.Prime ∧ Odd q :=
    ⟨Nat.prime_of_mem_primeFactorsList mem, Odd.of_dvd_nat oa (Nat.dvd_of_mem_primeFactorsList mem)⟩
  have paid := one_cost_per_odd_factor C a.primeFactorsList (show 0<2*(2^a*c) by have := hc.pos; positivity)
    primes pr cap (by rwa [Nat.prod_primeFactorsList oa.pos.ne'])
  rw [show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ]; ring,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr hc.not_two_dvd_nat)] at paid
  exact paid

end OddBlocks

namespace OddBlocks

open Finset ArithmeticFunction

/-- A mixed odd part contributes at most 2^(Omega(c)+1) possible root
orders. An odd exponent contributes at most 2^Omega(c). -/
theorem mixed_order_count {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c)
    (mix : ∃ u∈(ordCompl[2] a).primeFactors, ∃ v∈(ordCompl[2] a).primeFactors, u≠v)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    (ordCompl[2] a).divisors.card ≤ 2^(cardFactors c+1) := by
  obtain ⟨u,hu,v,hv,ne⟩ := mix
  have on := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha.ne')
  have pf (p : ℕ) (h : p∈(ordCompl[2] a).primeFactors) : p.Prime ∧ Odd p ∧ p∣a := by
    have d := Nat.dvd_of_mem_primeFactors h
    exact ⟨Nat.prime_of_mem_primeFactors h, Odd.of_dvd_nat on d,d.trans (Nat.ordCompl_dvd a 2)⟩
  obtain ⟨pu,ou,du⟩ := pf u hu
  obtain ⟨pv,ov,dv⟩ := pf v hv
  have size : 5≤u ∨ 5≤v := by have := pu.two_le; have := pv.two_le; obtain ⟨j,hj⟩ := ou; obtain ⟨k,hk⟩ := ov; omega
  have bound : cardFactors (ordCompl[2] a) ≤ cardFactors c+1 := by
    rcases size with b | b
    · exact fixed_core_mixed_bound ha hc pu ou b pv ov ne du dv hs balance
    · exact fixed_core_mixed_bound ha hc pv ov b pu ou ne.symm dv du hs balance
  exact (divisors_le_two_pow_factors (Nat.ordCompl_pos 2 ha.ne').ne').trans (Nat.pow_le_pow_right (by decide) bound)

theorem odd_order_count {a c : ℕ} {S : Finset ℕ}
    (oa : Odd a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    a.divisors.card ≤ 2^cardFactors c :=
  (divisors_le_two_pow_factors oa.pos.ne').trans (Nat.pow_le_pow_right (by decide)
    (fixed_core_odd_exponent oa hc hs bal))

/-- The upper limit three at binary base two is attained. -/
theorem small_base_example :
    (2^2+1)*(13:ℕ)=2^6+1 ∧
    13*(1+7)*(1+13) = 2^(6-2)*(7*13) ∧
    (∀ q∈({7,13}:Finset ℕ), Nat.Prime q ∧ 2<q) := by decide

end OddBlocks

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

theorem allocated_interval {c d a m : ℕ} {A B : Finset ℕ} (hc : Odd c) (hd : 0 < d)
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

end UnitaryExtension

namespace OddBlocks

open Finset ArithmeticFunction

/-- Fix the core and two actual completed supports, which may differ.
A completion at one has no larger odd-multiple completion. From two the
only proper completed odd multiple is six. -/
theorem small_completions {b c m : ℕ} {U V : Finset ℕ} (base : b=1 ∨ b=2)
    (hc : Odd c) (om : Odd m)
    (lo : UnitaryExtension.Completion c b U)
    (hi : UnitaryExtension.Completion c (b*m) V) :
    (b=1 → m=1) ∧ (b=2 → m=1 ∨ m=3) := by
  have bp : 0<b := by rcases base with h | h <;> omega
  have ba := Nat.le_mul_of_pos_right b om.pos
  have ap := Nat.mul_pos bp om.pos
  obtain ⟨sub,Q,seed,bal⟩ := UnitaryExtension.allocated_interval hc bp om rfl lo hi
  let T := V \ U
  have inV {p : ℕ} (h : p∈T) : p∈V := (Finset.mem_sdiff.mp h).1
  have pr (p : ℕ) (h : p∈T) : p.Prime ∧ p≠2 := by
    have ptop := hi.support p (inV h)
    exact ⟨ptop.1,fun two => ptop.2 (two ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ap.ne') c)⟩
  have no (p : ℕ) (pp : p.Prime) (d : p∣2^b+1) : p∉T := by
    intro pt
    obtain ⟨_,no2⟩ := pr p pt
    have top := (hi.support p (inV pt)).2
    have low := lo.balance
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times bp hc] at low
    have total := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d
      (∏q∈c.primeFactors,(1+q^c.factorization q))) (∏q ∈ U,(1+q))
    rw [low] at total
    have n2 : ¬p ∣ 2 := fun d => no2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
    rcases pp.dvd_mul.mp total with pcore | ps
    · rcases pp.dvd_mul.mp ((pp.dvd_mul.mp pcore).resolve_left n2) with pbin | pc
      · exact n2 (pp.dvd_of_dvd_pow pbin)
      · exact top (dvd_mul_of_dvd_right pc _)
    · obtain ⟨q,hq,eq⟩ := (pp.prime.dvd_finsetProd_iff _).mp ps
      have same := (Nat.prime_dvd_prime_iff_eq pp (lo.support q hq).1).mp eq
      exact (Finset.mem_sdiff.mp pt).2 (same ▸ hq)
  rcases base with rfl | rfl
  · have n3 := no 3 (by decide) (by decide)
    have g := splice_classical (F := {3}) ba
      (Finset.disjoint_singleton_left.mpr n3) (by intro p h; simp at h; subst p; decide) pr
      (by decide) seed.symm bal
    obtain ⟨k,hk⟩ := om
    constructor <;> intro _ <;> omega
  · have n5 := no 5 (by decide) (by decide)
    have large := UnitaryExtension.fresh_large (UnitaryExtension.fresh_ratio ba seed bal)
    have n3 : 3 ∉ T := by intro h; have := large 3 h; omega
    have dis : Disjoint ({3,5}:Finset ℕ) T := by simpa only [Finset.disjoint_insert_left,Finset.disjoint_singleton_left] using And.intro n3 n5
    have g := splice_classical (F := {3,5}) ba dis
      (by intro p h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl | rfl <;> decide) pr
      (by decide) seed.symm bal
    obtain ⟨k,hk⟩ := om
    constructor <;> intro _ <;> omega

end OddBlocks

#print axioms OddBlocks.mixed_order_count
#print axioms OddBlocks.odd_order_count
#print axioms OddBlocks.small_base_dyadic
#print axioms OddBlocks.small_completions
#print axioms OddBlocks.small_base_example

set_option maxRecDepth 20000

namespace OddBlocks.Four

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

private def charge (p : ℕ) : ℚ :=
  if p=31 then 20/19 else if p=61 then 155/152 else if p=127 then 2048/2031
  else if p=487 then 976/973 else ((p:ℚ)+1)/(p-1)

private theorem charge_bounds {p : ℕ} (hp : 2≤p) :
    1+1/(p:ℚ) ≤ charge p ∧ charge p ≤ ((p:ℚ)+1)/(p-1) := by
  unfold charge
  split_ifs with h h h h
  all_goals first | (subst p; norm_num) | exact ⟨one_add_le_B hp,le_rfl⟩

/-- Every prime successor divisible by 31, 61, or 487 has one of
the indicated sizes. The finite multiplier tests use kernel reduction. -/
private theorem first_parents {p c : ℕ} (pp : p.Prime) (dv : c ∣ p+1) :
    (c=31 → p=61 ∨ 123≤p) ∧ (c=61 → p=487 ∨ 609≤p) ∧ (c=487 → 1947≤p) := by
  obtain ⟨k,h⟩ := dv
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    by_contra! bad
    have hk : k<4 := by omega
    have tab : ∀ j : Fin 4, (31*j.val-1).Prime → 31*j.val-1=61 := by decide
    have eq : p=31*k-1 := by omega
    exact bad.1 (eq.trans (tab ⟨k,hk⟩ (eq ▸ pp)))
  · rintro rfl
    by_contra! bad
    have hk : k<10 := by omega
    have tab : ∀ j : Fin 10, (61*j.val-1).Prime → 61*j.val-1=487 := by decide
    have eq : p=61*k-1 := by omega
    exact bad.1 (eq.trans (tab ⟨k,hk⟩ (eq ▸ pp)))
  · rintro rfl
    by_contra! bad
    have hk : k<4 := by omega
    have tab : ∀ j : Fin 4, ¬(487*j.val-1).Prime := by decide
    have eq : p=487*k-1 := by omega
    exact tab ⟨k,hk⟩ (eq ▸ pp)

/-- If 127 is the least odd prime divisor of p+1, all multipliers
less than 32 either make p composite or force a smaller odd divisor. -/
private theorem parent_127 {p : ℕ} (pp : p.Prime) (dv : 127∣p+1)
    (least : ∀ q : ℕ, q.Prime → q≠2 → q∣p+1 → 127≤q) : 4063 ≤ p := by
  obtain ⟨k,e⟩ := dv
  by_contra! small
  have hk : k<32 := by omega
  have tab : ∀ j : Fin 32, (127*j.val-1).Prime →
    ∃ r : Fin 17, r.val.Prime ∧ r.val≠2 ∧ r.val∣j.val := by decide
  have eq : p=127*k-1 := by omega
  obtain ⟨r,pr,nt,div⟩ := tab ⟨k,hk⟩ (eq ▸ pp)
  have := least r pr nt (e ▸ dvd_mul_of_dvd_right div 127)
  have := r.isLt
  omega

private theorem step {c p : ℕ} (cp : c.Prime) (cn : c≠2) (pp : p.Prime) (pn : p≠2)
    (dv : c∣p+1) (least : ∀ q : ℕ, q.Prime → q≠2 → q∣p+1 → c≤q) :
    (1+1/(c:ℚ))*charge p ≤ charge c := by
  have cap {n : ℕ} (hn : 2≤n) (np : n≤p) : charge p ≤ ((n:ℚ)+1)/(n-1) :=
    (charge_bounds pp.two_le).2.trans (B_anti hn np)
  by_cases h31 : c=31
  · subst c
    rcases (first_parents pp dv).1 rfl with rfl | big
    · norm_num [charge]
    · have h := cap (by decide : 2≤123) big
      refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 1+1/31)).trans ?_
      norm_num [charge]
  by_cases h61 : c=61
  · subst c
    rcases (first_parents pp dv).2.1 rfl with rfl | big
    · norm_num [charge]
    · have h := cap (by decide : 2≤609) big
      refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 1+1/61)).trans ?_
      norm_num [charge]
  by_cases h127 : c=127
  · subst c
    have h := cap (by decide : 2≤4063) (parent_127 pp dv least)
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 1+1/127)).trans ?_
    norm_num [charge]
  by_cases h487 : c=487
  · subst c
    have h := cap (by decide : 2≤1947) ((first_parents pp dv).2.2 rfl)
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 1+1/487)).trans ?_
    norm_num [charge]
  rw [show charge c=((c:ℚ)+1)/(c-1) by simp [charge,h31,h61,h127,h487]]
  exact (mul_le_mul_of_nonneg_left (charge_bounds pp.two_le).2 (by positivity)).trans
    (B_step cp.two_le (two_mul_le cp cn pp pn dv))

end OddBlocks.Four

namespace OddBlocks.Four

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

/-- Above 16 the two small Mersenne leaves contribute at most 20/19 and
2048/2031. The other endpoints start at 8191 and have Graham's tail bound. -/
theorem forest_gain {P : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (large : ∀ p∈P, 16<p)
    (closed : ∀ p∈P, ∀ c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈P)
    (parent : ∀ c∈P, ∀ p∈P, ∀ r∈P, c∣p+1 → c∣r+1 → p=r) :
    ∏ p∈P, (1+1/(p:ℚ)) ≤ (20/19)*(2048/2031)*(2048/2047) := by
  classical
  obtain ⟨g,hg⟩ := exists_child
  have hpos : ∀ p∈P, 0<p := fun p h => (hP p h).1.pos
  have hβpos : ∀ p∈P, (0:ℚ) ≤ charge p := fun p hp =>
    (show (0:ℚ) ≤ 1+1/(p:ℚ) by positivity).trans (charge_bounds (hP p hp).1.two_le).1
  have path := path_bound g charge P.card P rfl hpos
    (fun p hp h => by
      have := two_mul_le (hP _ h).1 (hP _ h).2 (hP _ hp).1 (hP _ hp).2 (hg p).1
      have := large _ h
      omega)
    (fun p hp r hr h eq => parent _ h p hp r hr (hg p).1 (eq ▸ (hg r).1))
    (fun p hp => (charge_bounds (hP p hp).1.two_le).1)
    (fun p hp h => step (hP _ h).1 (hP _ h).2 (hP _ hp).1 (hP _ hp).2 (hg p).1 (hg p).2.2.2)
  let L := P.filter (fun q => g q ∉ P)
  have inP {q : ℕ} (hq : q∈L) : q∈P := (mem_filter.mp hq).1
  have leaf {q : ℕ} (hq : q∈L) : ∃ k, q+1=2^k := by
    by_cases one : g q=1
    · exact (hg q).2.1 one
    · have f := (hg q).2.2.1 one
      exact False.elim ((mem_filter.mp hq).2 (closed q (inP hq) _ f.1 f.2 (hg q).1))
  have small : ∏ q∈L.filter (· < 8191), charge q ≤ (20/19)*(2048/2031) := by
    have sub : L.filter (·<8191) ⊆ ({31,127}:Finset ℕ) := by
      intro q hq
      obtain ⟨h,lt⟩ := mem_filter.mp hq
      obtain ⟨k,hk⟩ := leaf h
      have alts := mersenne_small (hP q (inP h)).1 hk lt
      have big := large q (inP h)
      simp only [mem_insert,mem_singleton]
      omega
    have bd := Finset.prod_le_prod_of_subset_of_one_le (f:=charge) sub
      (fun q hq => hβpos q (inP (mem_filter.mp hq).1))
      (fun q hq _ => by
        simp only [mem_insert,mem_singleton] at hq
        rcases hq with rfl | rfl <;> norm_num [charge])
    rw [Finset.prod_insert (by decide), Finset.prod_singleton] at bd
    exact bd.trans (le_of_eq (by norm_num [charge]))
  have tail : ∏ q∈L.filter (fun q => ¬q<8191), charge q ≤ 2048/2047 := by
    let K := L.filter (fun q => ¬q<8191)
    have left {q : ℕ} (h : q∈K) : q∈L := (mem_filter.mp h).1
    have bound : ∏ q∈K, charge q ≤ ∏ q∈K, (((q:ℚ)+1)/(q-1)) :=
      Finset.prod_le_prod (fun q hq => hβpos q (inP (left hq)))
        (fun q hq => (charge_bounds (hP q (inP (left hq))).1.two_le).2)
    have gtail := tail_bound K.card K 8191 rfl (by decide)
      (fun q hq => Nat.le_of_not_gt (mem_filter.mp hq).2)
      (fun q hq r hr lt => by
        obtain ⟨k,e⟩ := leaf (left hq)
        obtain ⟨j,f⟩ := leaf (left hr)
        have kj : k<j := by
          by_contra! bad
          have := Nat.pow_le_pow_right (n:=2) (by decide) bad
          omega
        have := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1≤j by omega)
        rw [pow_succ] at this
        omega)
    exact bound.trans (gtail.trans (by norm_num))
  refine path.trans ?_
  change ∏ q∈L, charge q ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q<8191) charge]
  exact mul_le_mul small tail (Finset.prod_nonneg (fun q hq => hβpos q (inP (mem_filter.mp hq).1))) (by norm_num)

/-- At binary base four, the neutral quotient required by any exponent
at least twelve has more mass than the entire closed fresh forest. -/
theorem no_neutral_four {a : ℕ} (ha : 12≤a) : ¬ NeutralExtension.Neutral 4 a := by
  rintro ⟨Q,P,pr,seed,bal⟩
  have ratio := UnitaryExtension.fresh_ratio (by omega : 4≤a) seed.symm bal
  have big := UnitaryExtension.fresh_large ratio
  have mass := forest_gain pr (by simpa using big)
    (fun p hp q pq nt dv => NeutralExtension.child_of_fresh (fun z hz => (pr z hz).1)
      bal hp pq nt (by simpa only [Nat.add_comm] using dv))
    (fun q hq p hp r hr dp dr => OddBlocks.one_parent_again pr bal q hq p hp r hr
      (by simpa only [Nat.add_comm] using dp) (by simpa only [Nat.add_comm] using dr))
  have inv : ∏ p∈P, (1+1/(p:ℚ)) = (∏ p∈P, (p:ℚ)/(p+1))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (pr p hp).1.ne_zero
    rw [inv_div]
    field_simp
  rw [inv,ratio,inv_div] at mass
  have lower : (4096:ℚ) ≤ 2^a := by
    exact_mod_cast (Nat.pow_le_pow_right (n:=2) (by decide) ha)
  norm_num at mass
  have clear := (div_le_iff₀ (by positivity)).mp mass
  nlinarith only [lower,clear]

/-- The identity interval is the unique neutral interval starting at four. -/
theorem neutral_four_iff (a : ℕ) : NeutralExtension.Neutral 4 a ↔ a=4 := by
  constructor
  · intro h
    by_cases large : 12≤a
    · exact False.elim (no_neutral_four large h)
    obtain ⟨Q,_,_,eq,_⟩ := h
    have dv : 17∣2^a+1 := ⟨Q,eq.symm⟩
    have table : ∀ j : Fin 12, 17∣2^j.val+1 → j.val=4 := by decide
    exact table ⟨a,by omega⟩ dv
  · rintro rfl
    exact ⟨1,∅,by simp,by decide,by simp⟩

end OddBlocks.Four

namespace OddBlocks

open Finset ArithmeticFunction

/-- For any fixed odd core, the only proper odd-multiple pair of completions
whose lower exponent is a power of two is the possible pair 2 and 6. -/
theorem dyadic_completions {s c m : ℕ} {U V : Finset ℕ}
    (hc : Odd c) (om : Odd m)
    (lo : UnitaryExtension.Completion c (2^s) U)
    (hi : UnitaryExtension.Completion c ((2^s)*m) V) :
    m=1 ∨ s=1 ∧ m=3 := by
  by_cases unit : m=1
  · exact Or.inl unit
  have three : 3 ≤ m := by obtain ⟨j,e⟩ := om; omega
  by_cases small : s≤1
  · interval_cases s
    · have old : UnitaryExtension.Completion c 1 U := by simpa using lo
      have newb : UnitaryExtension.Completion c (1*m) V := by simpa using hi
      exact Or.inl ((small_completions (Or.inl rfl) hc om old newb).1 rfl)
    · have old : UnitaryExtension.Completion c 2 U := by simpa using lo
      have newb : UnitaryExtension.Completion c (2*m) V := by simpa using hi
      exact ((small_completions (Or.inr rfl) hc om old newb).2 rfl).imp id (fun h => ⟨rfl,h⟩)
  have bp : 0 < (2:ℕ)^s := by positivity
  obtain ⟨_,Q,seed,bal⟩ := UnitaryExtension.allocated_interval hc bp om rfl lo hi
  have neutral : NeutralExtension.Neutral (2^s) (2^s*m) := by
    refine ⟨Q,V \ U,?_,seed.symm,bal⟩
    intro q hq
    have top := hi.support q (Finset.mem_sdiff.mp hq).1
    refine ⟨top.1,?_⟩
    rintro rfl
    exact top.2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.mul_pos bp om.pos).ne') _)
  by_cases two : s=2
  · subst s
    change NeutralExtension.Neutral 4 (4*m) at neutral
    exact False.elim (Four.no_neutral_four (by omega : 12≤4*m) neutral)
  have b8 := Nat.pow_le_pow_right (n:=2) (by decide) (show 3 ≤ s by omega)
  have force := NeutralExtension.unconditional_unique_multiplier (by omega : 5≤2^s) (by omega : 1 < m) om neutral
  have two := (Nat.prime_dvd_prime_iff_eq force.1 Nat.prime_two).mp (force.1.dvd_of_dvd_pow force.2.2.1)
  exact False.elim ((by decide : ¬Odd (2:ℕ)) (two ▸ om))

theorem dyadic_completions_sharp :
    UnitaryExtension.Completion 1 2 {3,5} ∧ UnitaryExtension.Completion 1 6 {3,5,7,13} := by
  constructor
  · constructor
    · decide
    · rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by decide : 0 < 2) (by decide : Odd 1)]
      norm_num
  · constructor
    · decide
    · rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by decide : 0 < 6) (by decide : Odd 1)]
      norm_num

end OddBlocks

namespace OddBlocks
open Finset ArithmeticFunction
theorem paired_chain (B K : ℕ) (bpos : 0 < B) (L : List ℕ) :
    ∀ {M : ℕ} {S : Finset ℕ}, 0 < M →
      (∀ q ∈ L, q.Prime ∧ Odd q) → (∀ p ∈ S, p.Prime ∧ 2<p ∧ ¬p∣M) →
      (∏ p ∈ S, (p+1))<2*(∏ p ∈ S, p) →
      (2^(B*L.prod)+1)*K*(∏ p ∈ S,(p+1))=M*(∏ p ∈ S,p) →
      L.length ≤ 2*cardFactors (ordCompl[2] M)+1 := by
  induction L using List.twoStepInduction with
  | nil => intros; simp
  | singleton x => intros; simp
  | cons_cons x y L ih _ =>
    intro M S mpos oddL prime cap eqn
    have hx := oddL x (by simp)
    have hy := oddL y (by simp)
    have tail (q : ℕ) (mem : q ∈ L) : q.Prime ∧ Odd q := oddL q (by simp [mem])
    let b := B*L.prod
    have bp : 0<b := Nat.mul_pos bpos (List.prod_pos (fun q h => (tail q h).1.pos))
    have om : Odd (x*y) := hx.2.mul hy.2
    have comp : ¬(x*y).Prime := by
      intro pp
      rcases (Nat.dvd_prime pp).mp (dvd_mul_right x y) with one | same
      · exact hx.1.ne_one one
      · exact (Nat.mul_lt_mul_of_pos_left hy.1.one_lt hx.1.pos).ne (by simpa using same)
    have big : 1 < x*y := by have := Nat.mul_le_mul hx.1.two_le hy.1.two_le; omega
    have div : (2:ℕ)^b+1 ∣ 2^(b*(x*y))+1 := by
      simpa only [one_pow,←pow_mul] using om.nat_add_dvd_pow_add_pow (2^b) 1
    obtain ⟨Q,factor⟩ := div
    have exp : B*(x::y::L).prod=b*(x*y) := by simp [b]; ring
    rw [exp,factor] at eqn
    have all : ((2^b+1)*K)*Q*(∏ p ∈ S, (p+1))=M*(∏ p ∈ S,p) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using eqn
    obtain ⟨U,V,dis,un,C,D,cd,left,right⟩ := UnitaryDyadic.split_two_sources _ _ _ _ (fun q h => ⟨(prime q h).1,(prime q h).2.1⟩) all
    have us : U ⊆ S := un ▸ Finset.subset_union_left
    have vs : V ⊆ S := un ▸ Finset.subset_union_right
    have pos : 0<C*D := cd ▸ mpos
    have cp : 0<C := Nat.pos_of_mul_pos_right pos
    have dp : 0<D := Nat.pos_of_mul_pos_left pos
    have upper (p : ℕ) (h : p ∈ V) : p.Prime ∧ 2<p := ⟨(prime p (vs h)).1,(prime p (vs h)).2.1⟩
    have spent : 0<cardFactors (ordCompl[2] D) := by
      by_cases hb : 5≤b
      · exact composite_block_cost hb om big comp dp upper factor (cap_subset vs cap) right
      by_contra! none
      have zero : cardFactors (ordCompl[2] D)=0 := by omega
      have one := (cardFactors_eq_zero_iff_eq_zero_or_one.mp zero).resolve_left (Nat.ordCompl_pos 2 dp.ne').ne'
      have pure : D=2^D.factorization 2 := by simpa [one] using (Nat.ordProj_mul_ordCompl_eq_self D 2).symm
      rw [pure] at right
      by_cases small : b=1 ∨ b=2
      · have low := small_base_dyadic small om prime un dis cd left factor.symm (cap_subset vs cap) right
        have more := Nat.mul_le_mul hx.1.two_le hy.1.two_le
        rcases small with h | h
        · have := low.1 h; omega
        · rcases low.2 h with alt|alt <;> omega
      have ext := neutral_of_dyadic_payout om upper factor (cap_subset vs cap) right
      have xy3 : 3≤x*y := by have := Nat.mul_le_mul hx.1.two_le hy.1.two_le; omega
      rcases (show b=3 ∨ b=4 by omega) with h | h
      · rw [h] at ext
        exact no_neutral_odd_start (by decide : 3≤3) (by decide) xy3 om ext
      · rw [h] at ext
        exact Four.no_neutral_four (by omega : 12≤4*(x*y)) ext
    have prev := ih cp tail (fun p h => ⟨(prime p (us h)).1,(prime p (us h)).2.1,
      fun dvd => (prime p (us h)).2.2 (cd ▸ dvd_mul_of_dvd_left dvd D)⟩) (cap_subset us cap) left
    rw [←cd,Nat.ordCompl_mul,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne' (Nat.ordCompl_pos 2 dp.ne').ne']
    simp only [List.length_cons]
    omega

theorem fixed_core_paired_bound {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    cardFactors (ordCompl[2] a) ≤ 2*cardFactors c+1 := by
  let C := ∏ p ∈ c.primeFactors,(1+p^c.factorization p)
  have cle : c ≤ C := (Nat.prod_factorization_pow_eq_self hc.pos.ne').symm ▸
    (Finset.prod_le_prod' (fun p (_ : p ∈ c.primeFactors) => by omega :
      ∀ p ∈ c.primeFactors, p^c.factorization p ≤ 1+p^c.factorization p))
  have pr (p : ℕ) (hp : p∈S) : p.Prime ∧ 2<p := by
    have no2 : p≠2 := by
      rintro rfl; exact (hs 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    exact ⟨(hs p hp).1,lt_of_le_of_ne (hs p hp).1.two_le no2.symm⟩
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at balance
  have eqn : (2^a+1)*C*(∏ p ∈ S,(p+1))=(2*(2^a*c))*(∏ p ∈ S,p) := by
    simpa only [C,Nat.add_comm 1] using balance
  have cap : (∏ p ∈ S,(p+1))<2*(∏ p ∈ S,p) := by
    have less : 2^a*c<(2^a+1)*C :=
      (by nlinarith only [hc.pos] : 2^a*c<(2^a+1)*c).trans_le (Nat.mul_le_mul_left _ cle)
    have pos : 0<∏ p ∈ S,p := prod_pos (fun p h => (pr p h).1.pos)
    by_contra! bad
    have one := Nat.mul_le_mul_left ((2^a+1)*C) bad
    have two := Nat.mul_lt_mul_of_pos_right less (show 0<2*(∏ p ∈ S,p) by positivity)
    nlinarith only [eqn,one,two]
  let v := ordCompl[2] a
  have vpos : 0 < v := Nat.ordCompl_pos 2 ha.ne'
  let base := 2^a.factorization 2
  have recover : base*v.primeFactorsList.prod=a := by
    rw [Nat.prod_primeFactorsList vpos.ne']
    exact Nat.ordProj_mul_ordCompl_eq_self a 2
  have primes (q : ℕ) (mem : q∈v.primeFactorsList) : q.Prime ∧ Odd q := by
    have pq := Nat.prime_of_mem_primeFactorsList mem
    refine ⟨pq,pq.odd_of_ne_two ?_⟩
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (Nat.dvd_of_mem_primeFactorsList mem)
  have paid := paired_chain base C (by dsimp [base]; positivity) v.primeFactorsList
    (show 0<2*(2^a*c) by have := hc.pos; positivity) primes (fun q h => ⟨(pr q h).1,(pr q h).2,fun dv => (hs q h).2
      (((Nat.coprime_primes (pr q h).1 Nat.prime_two).mpr (pr q h).2.ne').dvd_of_dvd_mul_left dv)⟩) cap (recover ▸ eqn)
  rw [show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ]; ring,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr hc.not_two_dvd_nat)] at paid
  exact paid


end OddBlocks

#print axioms OddBlocks.Four.no_neutral_four
#print axioms OddBlocks.dyadic_completions
#print axioms OddBlocks.dyadic_completions_sharp
#print axioms OddBlocks.fixed_core_paired_bound

namespace OddBlocks
open Finset ArithmeticFunction
theorem peel_allocated {b m K M : ℕ} {S : Finset ℕ}
    (bp : 0 < b) (om : Odd m) (mpos : 0 < M)
    (size : 3≤b ∨ 5 ≤ m)
    (forbid : 3≤b → ¬ NeutralExtension.Neutral b (b*m))
    (pr : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬p∣M)
    (cap : (∏ p ∈ S,(p+1)) < 2*(∏ p ∈ S,p))
    (bal : (2^(b*m)+1)*K*(∏ p ∈ S,(p+1))=M*(∏ p ∈ S,p)) :
    ∃ (C : ℕ) (U : Finset ℕ), 0 < C ∧
      (∀ p ∈ U, p.Prime ∧ 2 < p ∧ ¬p∣C) ∧
      (∏ p ∈ U,(p+1)) < 2*(∏ p ∈ U,p) ∧
      (2^b+1)*K*(∏ p ∈ U,(p+1))=C*(∏ p ∈ U,p) ∧
      cardFactors (ordCompl[2] C)+1 ≤ cardFactors (ordCompl[2] M) := by
  have div : (2:ℕ)^b+1 ∣ 2^(b*m)+1 := by
    simpa only [one_pow,←pow_mul] using om.nat_add_dvd_pow_add_pow (2^b) 1
  obtain ⟨Q,factor⟩ := div
  rw [factor] at bal
  have all : ((2^b+1)*K)*Q*(∏ p ∈ S, (p+1))=M*(∏ p ∈ S,p) := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bal
  obtain ⟨U,V,dis,un,C,D,cd,left,right⟩ := UnitaryDyadic.split_two_sources _ _ _ _ (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) all
  have us : U ⊆ S := un ▸ Finset.subset_union_left
  have vs : V ⊆ S := un ▸ Finset.subset_union_right
  have pos : 0<C*D := cd ▸ mpos
  have cp : 0<C := Nat.pos_of_mul_pos_right pos
  have dp : 0<D := Nat.pos_of_mul_pos_left pos
  have spent : 0 < cardFactors (ordCompl[2] D) := by
    by_contra! no
    have zero : cardFactors (ordCompl[2] D)=0 := by omega
    have one := (cardFactors_eq_zero_iff_eq_zero_or_one.mp zero).resolve_left (Nat.ordCompl_pos 2 dp.ne').ne'
    have pure : D=2^D.factorization 2 := by simpa [one] using (Nat.ordProj_mul_ordCompl_eq_self D 2).symm
    rw [pure] at right
    by_cases high : 3≤b
    · exact forbid high (neutral_of_dyadic_payout om (fun p h => ⟨(pr p (vs h)).1,(pr p (vs h)).2.1⟩)
        factor (cap_subset vs cap) right)
    have bs : b=1 ∨ b=2 := by omega
    have low := small_base_dyadic bs om pr un dis cd left factor.symm (cap_subset vs cap) right
    rcases bs with h | h
    · have := low.1 h; omega
    · rcases low.2 h with hh|hh <;> omega
  refine ⟨C,U,cp,(fun p h => ⟨(pr p (us h)).1,(pr p (us h)).2.1,fun dv => (pr p (us h)).2.2 (cd ▸ dvd_mul_of_dvd_left dv D)⟩),cap_subset us cap,left,?_⟩
  rw [←cd,Nat.ordCompl_mul,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne' (Nat.ordCompl_pos 2 dp.ne').ne']
  omega

/-- Every bottom prime of size at least five spends a fixed-core occurrence,
including all binary heights. -/
theorem binary_first_cost {s q K M : ℕ} {S : Finset ℕ}
    (pq : q.Prime) (oq : Odd q) (q5 : 5≤q) (mp : 0<M)
    (pr : ∀ p∈S, p.Prime ∧ 2<p ∧ ¬p∣M)
    (cap : (∏ p∈S,(p+1)) < 2*(∏ p∈S,p))
    (bal : (2^(2^s*q)+1)*K*(∏ p∈S,(p+1))=M*(∏ p∈S,p)) :
    1 ≤ cardFactors (ordCompl[2] M) := by
  have forbid (hb : 3≤2^s) : ¬ NeutralExtension.Neutral (2^s) (2^s*q) := by
    intro ext
    by_cases big : 5≤2^s
    · have f := NeutralExtension.unconditional_unique_multiplier big pq.one_lt oq ext
      have same := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow f.2.2.1)
      omega
    rcases (show 2^s=3 ∨ 2^s=4 by omega) with h | h
    · rw [h] at ext
      exact no_neutral_odd_start (by decide : 3≤3) (by decide) (by omega : 3≤q) oq ext
    · rw [h] at ext
      exact Four.no_neutral_four (by omega : 12≤4*q) ext
  obtain ⟨_,_,_,_,_,_,cost⟩ := peel_allocated (by positivity : 0 < (2:ℕ)^s) oq mp (Or.inr q5) forbid pr cap bal
  omega
theorem mixed_chain_all {u v B K s : ℕ} (hb : 5 ≤ B) (eqB : B=2^s*u) (u5 : 5≤u)
    (hu : u.Prime) (ou : Odd u) (ub : u ∣ B)
    (hv : v.Prime) (ov : Odd v) (uv : u ≠ v) (L : List ℕ) :
    ∀ {M : ℕ} {S : Finset ℕ}, 0 < M → (∀ q ∈ L, q.Prime ∧ Odd q) →
      (∀ p ∈ S, p.Prime ∧ 2<p ∧ ¬p∣M) →
      (∏ p ∈ S, (p+1))<2*(∏ p ∈ S, p) →
      (2^(B*v*L.prod)+1)*K*(∏ p ∈ S,(p+1))=M*(∏ p ∈ S,p) →
      L.length+2 ≤ cardFactors (ordCompl[2] M) := by
  induction L with
  | nil =>
    intro M S mp _ pr cap bal
    simp only [List.prod_nil,mul_one] at bal
    have no := forbid_other_prime hb hv ov hu ou ub uv
    obtain ⟨C,U,cp,pru,cu,low,cost⟩ := peel_allocated (by omega : 0<B) ov mp (Or.inl (by omega)) (fun _ => no) pr cap bal
    rw [eqB] at low
    have bottom := binary_first_cost hu ou u5 cp pru cu low
    simp only [List.length_nil]; omega
  | cons q L ih =>
    intro M S mp pL pr cap bal
    obtain ⟨pq,oq⟩ := pL q (by simp)
    have tail (x : ℕ) (mem : x∈L) := pL x (List.mem_cons_of_mem _ mem)
    have lp := List.prod_pos (fun x h => (tail x h).1.pos)
    let b := B*v*L.prod
    have hb' : 5 ≤ b := hb.trans ((Nat.le_mul_of_pos_right _ hv.pos).trans (Nat.le_mul_of_pos_right _ lp))
    have ud : u ∣ b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ub v) L.prod
    have vd : v ∣ b := dvd_mul_of_dvd_left (dvd_mul_left v B) L.prod
    have no : ¬ NeutralExtension.Neutral b (b*q) := by
      by_cases eq : u=q
      · exact forbid_other_prime hb' pq oq hv ov vd (eq ▸ uv.symm)
      · exact forbid_other_prime hb' pq oq hu ou ud eq
    rw [show B*v*(q::L).prod=b*q by simp [b]; ring] at bal
    obtain ⟨C,U,cp,pr',cap',left,cost⟩ := peel_allocated (by omega : 0<b) oq mp (Or.inl (by omega)) (fun _ => no) pr cap bal
    have lower := ih cp tail pr' cap' left
    simp only [List.length_cons]; omega

theorem fixed_core_mixed_exact {a c u v : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hu : u.Prime) (ou : Odd u) (hu5 : 5 ≤ u)
    (hv : v.Prime) (ov : Odd v) (uv : u ≠ v) (du : u ∣ a) (dv : v ∣ a)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    cardFactors (ordCompl[2] a) ≤ cardFactors c := by
  let C := ∏ p ∈ c.primeFactors,(1+p^c.factorization p)
  have cle : c ≤ C := (Nat.prod_factorization_pow_eq_self hc.pos.ne').symm ▸
    (Finset.prod_le_prod' (fun p (_ : p ∈ c.primeFactors) => by omega :
      ∀ p ∈ c.primeFactors, p^c.factorization p ≤ 1+p^c.factorization p))
  have pr (p : ℕ) (hp : p∈S) : p.Prime ∧ 2<p := by
    have no2 : p≠2 := by rintro rfl; exact (hs 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    exact ⟨(hs p hp).1,lt_of_le_of_ne (hs p hp).1.two_le no2.symm⟩
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at balance
  have eqn : (2^a+1)*C*(∏ p ∈ S,(p+1))=(2*(2^a*c))*(∏ p ∈ S,p) := by simpa only [C,Nat.add_comm 1] using balance
  have cap : (∏ p ∈ S,(p+1))<2*(∏ p ∈ S,p) := by
    have less : 2^a*c<(2^a+1)*C :=
      (by nlinarith only [hc.pos] : 2^a*c<(2^a+1)*c).trans_le (Nat.mul_le_mul_left _ cle)
    have pos : 0<∏ p ∈ S,p := prod_pos (fun p h => (pr p h).1.pos)
    by_contra! bad
    have one := Nat.mul_le_mul_left ((2^a+1)*C) bad
    have two := Nat.mul_lt_mul_of_pos_right less (show 0<2*(∏ p ∈ S,p) by positivity)
    nlinarith only [eqn,one,two]
  let h := 2^a.factorization 2
  let n := ordCompl[2] a
  have heq : h*n=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have ond : (u*v).Coprime h := ((Nat.coprime_two_right.mpr (ou.mul ov)).pow_right _)
  have product_dvd := ((Nat.coprime_primes hu hv).mpr uv).mul_dvd_of_dvd_of_dvd du dv
  rw [←heq] at product_dvd
  have joint : u*v ∣ n := ond.dvd_of_dvd_mul_left product_dvd
  obtain ⟨w,hw⟩ := joint
  have wn : w≠0 := by rintro rfl; simp at hw; exact (Nat.ordCompl_pos 2 ha.ne').ne' hw
  have oddn := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha.ne')
  have ow := Odd.of_dvd_nat oddn (hw ▸ dvd_mul_left w (u*v))
  have primes (q : ℕ) (mem : q∈w.primeFactorsList) : q.Prime ∧ Odd q :=
    ⟨Nat.prime_of_mem_primeFactorsList mem, Odd.of_dvd_nat ow (Nat.dvd_of_mem_primeFactorsList mem)⟩
  have endp : (h*u)*v*w.primeFactorsList.prod=a := by
    rw [Nat.prod_primeFactorsList wn, ←heq, hw]; ring
  have huB : 5≤h*u := hu5.trans (Nat.le_mul_of_pos_left _ (by dsimp [h]; positivity))
  have paid := mixed_chain_all (K := C) huB (show h*u=2^a.factorization 2*u by rfl) hu5 hu ou (dvd_mul_left u h) hv ov uv w.primeFactorsList
    (show 0<2*(2^a*c) by have := hc.pos; positivity) primes (fun q h => ⟨(pr q h).1,(pr q h).2,fun dv => (hs q h).2
      (((Nat.coprime_primes (pr q h).1 Nat.prime_two).mpr (pr q h).2.ne').dvd_of_dvd_mul_left dv)⟩) cap (endp ▸ eqn)
  rw [show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ]; ring,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr hc.not_two_dvd_nat)] at paid
  change cardFactors n ≤ _
  rw [hw,cardFactors_mul (Nat.mul_ne_zero hu.ne_zero hv.ne_zero) wn,
    cardFactors_mul hu.ne_zero hv.ne_zero,cardFactors_apply_prime hu,cardFactors_apply_prime hv,cardFactors_apply]
  omega

theorem mixed_order_tight {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c)
    (mix : ∃ u∈(ordCompl[2] a).primeFactors, ∃ v∈(ordCompl[2] a).primeFactors, u≠v)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    (ordCompl[2] a).divisors.card ≤ 2^cardFactors c := by
  obtain ⟨u,hu,v,hv,ne⟩ := mix
  have on := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha.ne')
  have pf (p : ℕ) (h : p∈(ordCompl[2] a).primeFactors) : p.Prime ∧ Odd p ∧ p∣a := by
    have d := Nat.dvd_of_mem_primeFactors h
    exact ⟨Nat.prime_of_mem_primeFactors h, Odd.of_dvd_nat on d,d.trans (Nat.ordCompl_dvd a 2)⟩
  obtain ⟨pu,ou,du⟩ := pf u hu
  obtain ⟨pv,ov,dv⟩ := pf v hv
  have size : 5≤u ∨ 5≤v := by have := pu.two_le; have := pv.two_le; obtain ⟨j,hj⟩ := ou; obtain ⟨k,hk⟩ := ov; omega
  have bound : cardFactors (ordCompl[2] a) ≤ cardFactors c := by
    rcases size with b | b
    · exact fixed_core_mixed_exact ha hc pu ou b pv ov ne du dv hs balance
    · exact fixed_core_mixed_exact ha hc pv ov b pu ou ne.symm dv du hs balance
  exact (divisors_le_two_pow_factors (Nat.ordCompl_pos 2 ha.ne').ne').trans (Nat.pow_le_pow_right (by decide) bound)


end OddBlocks

#print axioms OddBlocks.mixed_order_tight
#print axioms OddBlocks.fixed_core_mixed_exact

namespace OddBlocks

open Finset ArithmeticFunction

/-- When all prime divisors coincide, divisor orders form a single chain. -/
theorem one_prime_divisor_count {n : ℕ} (np : 0<n)
    (single : ¬∃ u∈n.primeFactors, ∃ v∈n.primeFactors, u≠v) :
    n.divisors.card = cardFactors n+1 := by
  by_cases unit : n=1
  · simp [unit]
  obtain ⟨r,pr,dv⟩ := Nat.exists_prime_and_dvd unit
  have rp : r∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dv,np.ne'⟩
  have power : IsPrimePow n := isPrimePow_iff_unique_prime_dvd.mpr ⟨r,⟨pr,dv⟩,by
    intro q hq
    by_contra ne
    exact single ⟨q,Nat.mem_primeFactors.mpr ⟨hq.1,hq.2,np.ne'⟩,r,rp,ne⟩⟩
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff n).mp power
  simp [Nat.divisors_prime_pow hp,cardFactors_apply_prime_pow hp]

/-- With k odd prime slots in the core, mixed exponents give at most
2^k possible orders, and a prime-power odd part gives at most 2k+2. -/
theorem fixed_core_order_max {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    (ordCompl[2] a).divisors.card ≤ max (2^cardFactors c) (2*cardFactors c+2) := by
  by_cases mix : ∃ u∈(ordCompl[2] a).primeFactors, ∃ v∈(ordCompl[2] a).primeFactors, u≠v
  · exact (mixed_order_tight ha hc mix hs balance).trans (le_max_left _ _)
  · rw [one_prime_divisor_count (Nat.ordCompl_pos 2 ha.ne') mix]
    have count := fixed_core_paired_bound ha hc hs balance
    exact (show cardFactors (ordCompl[2] a)+1 ≤ 2*cardFactors c+2 by omega).trans (le_max_right _ _)

theorem fixed_core_order_bound {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    (ordCompl[2] a).divisors.card ≤ 2^(cardFactors c+1) := by
  refine (fixed_core_order_max ha hc hs balance).trans (max_le ?_ ?_)
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [pow_succ]
    have := (cardFactors c).lt_two_pow_self
    omega

theorem fixed_core_order_many {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hk : 3≤cardFactors c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p ∈ S,(1+p))=(2*(2^a*c))*(∏ p ∈ S,p)) :
    (ordCompl[2] a).divisors.card ≤ 2^cardFactors c := by
  have dom (k : ℕ) (h : 3≤k) : 2*k+2 ≤ 2^k := by
    induction k, h using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  simpa [max_eq_left (dom _ hk)] using fixed_core_order_max ha hc hs balance

end OddBlocks
#print axioms OddBlocks.fixed_core_order_max
#print axioms OddBlocks.fixed_core_order_bound
#print axioms OddBlocks.fixed_core_order_many
