import Mathlib

/-!
# Two local forks that survive the fixed-core separation test

The terminal fork has two Mersenne children. The internal example has a
smaller child with one further descendant. Each parent divides 2^a+1
to the first power along an explicit progression of exponents. These are
certificates for local configurations. The full unitary product balance
and a fixed-core family are separate conditions.
-/
namespace DyadicForkWitness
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


private theorem near_power {x y n : ℕ} (positive : 0<x) (le : y ≤ x)
    (small : 2*n*(x-y)<x) : x^n < 2*y^n := by
  have xr : (0:ℚ) < x := by exact_mod_cast positive
  have yr : (0:ℚ) ≤ y := by positivity
  have small' : (2:ℚ)*n*((x:ℚ)-y)<x := by
    have lifted : (2:ℚ)*n*(↑(x-y):ℚ)<x := by exact_mod_cast small
    rwa [Nat.cast_sub le] at lifted
  let t := (y:ℚ)/x
  have nonneg : 0 ≤ t := div_nonneg yr xr.le
  have lower := one_add_mul_le_pow (a:=t-1) (by linarith : -2≤t-1) n
  rw [show 1+(t-1)=t by ring] at lower
  have quick : (1:ℚ)/2 < 1+n*(t-1) := by
    dsimp [t]
    field_simp
    linarith
  have boosted := quick.trans_le lower
  dsimp [t] at boosted
  rw [div_pow, lt_div_iff₀ (pow_pos xr _)] at boosted
  exact_mod_cast (show (x:ℚ)^n < 2*(y:ℚ)^n by linarith)

/-- A pure binary fork with zero odd terminal demand and two child subtrees
lying extremely close to their dyadic endpoints. It is a local component. -/
theorem clean_fork :
    (∀ q ∈ ([4294148101,16381,131071,8191] : List ℕ), q.Prime) ∧
    4294148101+1 = 2*16381*131071 ∧ 16381+1 = 2*8191 ∧
    8191+1 = 2^13 ∧ 131071+1 = 2^17 ∧
    (4294148101+1)*(16381+1)*(131071+1)*(8191+1) =
      2^32*(16381*131071*8191) ∧
    (∀ q ∈ ([16381,131071,8191] : List ℕ), 2^(1000*Nat.clog 2 q)<2*q^1000) := by
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,?_⟩
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · refine prime_cert 4294148101 2 [2,2,3,5,5,11,1301257] (by decide) ?_ (by reduce_mod_char) ?_
      · intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
        rcases ht with rfl|rfl|rfl|rfl|rfl <;> norm_num1
      · intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at ht
        rcases ht with rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide
    all_goals norm_num1
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rw [Nat.mul_comm 1000, pow_mul]
    apply near_power (by positivity) (Nat.le_pow_clog (by decide) _)
    rcases hq with rfl|rfl|rfl <;> decide

/-- The root occurs exactly once in the binary source for this arithmetic
progression, and none of its three lower primes occurs in the source. -/
theorem clean_seed (t : ℕ) :
    let p := 4294148101
    let m := p^2*(16381*131071*8191)
    Nat.gcd (2^(2147074050+t*Nat.totient m)+1) m = p := by
  intro p m
  have raw : Nat.ModEq m (2^2147074050) 143235614097775339025094876235850 := by
    rw [show m = 324293307858126725116863132245941 by decide]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    reduce_mod_char
  exact periodic_seed (by decide) raw (by decide) t

/-- The inequalities hold on the full odd-prime successor trees of both
siblings, with a nonterminal smaller child. -/
theorem clean_descendants :
    (¬ ∃ k : ℕ, 1+16381 = 2^k) ∧
    ∀ t ∈ ([16381,131071] : List ℕ), ∀ q : ℕ,
      Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ 2<x ∧ y.Prime ∧
        2<y ∧ x ∣ 1+y) q t →
      2^(1000*Nat.clog 2 q)<2*q^1000 := by
  let L : List ℕ := [16381,131071,8191]
  have closed {x y : ℕ} (mem : y ∈ L) (px : x.Prime) (hx : 2<x) (dv : x∣1+y) : x ∈ L := by
    have ex : ¬x ∣ 2 := fun hz => hx.not_ge (Nat.le_of_dvd (by decide : 0<2) hz)
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    rcases mem with rfl|rfl|rfl
    · change x ∣ 2*8191 at dv
      exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq px (by norm_num1)).mp ((px.dvd_mul.mp dv).resolve_left ex)))
    · exact (ex (px.dvd_of_dvd_pow (show x ∣ 2^17 from dv))).elim
    · exact (ex (px.dvd_of_dvd_pow (show x ∣ 2^13 from dv))).elim
  have reach {x y : ℕ} (p : Relation.ReflTransGen (fun a b : ℕ => a.Prime ∧
      2<a ∧ b.Prime ∧ 2<b ∧ a∣1+b) x y) : y∈L → x∈L := by
    induction p with
    | refl => exact id
    | tail _ e ih => exact fun hy => ih (closed hy e.1 e.2.1 e.2.2.2.2)
  constructor
  · rintro ⟨k,eqn⟩
    have dv : (8191:ℕ) ∣ 2^k := eqn ▸ (by decide : (8191:ℕ)∣1+16381)
    have forced := (show Nat.Prime 8191 by norm_num1).dvd_of_dvd_pow dv
    norm_num1 at forced
  · intro t ht q path
    exact clean_fork.2.2.2.2.2.2 q (reach path (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl <;> simp [L]))

/-- A second local component witnesses the other width residual: its smaller
child is the Mersenne terminal 8191. The complete tree consumes only powers
of two and its binary source supplies the root exactly once. -/
theorem terminal_fork (t : ℕ) :
    let p := 2147205121
    let m := p^2*(8191*131071)
    p.Prime ∧ 1+p=2*8191*131071 ∧
    (1+p)*(1+8191)*(1+131071) = 2^31*(8191*131071) ∧
    Nat.gcd (2^(536801280+t*Nat.totient m)+1) m = p := by
  intro p m
  refine ⟨?_,by decide,by decide,?_⟩
  · change Nat.Prime 2147205121
    refine prime_cert 2147205121 7 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,8737] (by decide) ?_ (by reduce_mod_char) ?_
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> norm_num1
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide
  · have modEq : Nat.ModEq m (2^536801280) 2532835698580513715307872206 := by
      rw [show m = 4949833690722422266705305601 by decide]
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simp only [Nat.cast_pow,Nat.cast_ofNat]
      reduce_mod_char
    exact periodic_seed (by decide) modEq (by decide) t

end DyadicForkWitness

#print axioms DyadicForkWitness.terminal_fork
#print axioms DyadicForkWitness.clean_descendants
