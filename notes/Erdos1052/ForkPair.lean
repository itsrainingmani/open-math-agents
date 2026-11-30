import CompanionCharge
/-! Two compatible mixed forks and the core divisors forced by their binary companions. -/
set_option maxRecDepth 100000
namespace ForkPair
open Finset MersenneTerminals
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

def R : ℕ := 384826657*26161
def M : ℕ := R^2*367*23*3*524287*103*13*7*127
def D : ℕ := 17*13121*141041*52321
def A : ℕ := 8738771980

theorem local_data :
    (∀ p ∈ ([384826657,367,23,3,524287,26161,103,13,7,127] : List ℕ), p.Prime) ∧
    384826657+1=2*367*524287 ∧ 367+1=16*23 ∧ 23+1=8*3 ∧
    26161+1=2*103*127 ∧ 103+1=8*13 ∧ 13+1=2*7 ∧
    3+1=2^2 ∧ 7+1=2^3 ∧ 127+1=2^7 ∧ 524287+1=2^19 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  norm_num

private theorem base_residue : Nat.ModEq (M*D) (2^A) 1142210989725062411340615125784233477435720519620371839200 := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow]
  unfold M D R A
  reduce_mod_char

private theorem shift_seed {x m d r v : ℕ} (t : ℕ) (cop : Nat.Coprime 2 (m*d))
    (base : Nat.ModEq (m*d) (2^x) v) (g : Nat.gcd (v+1) m=r) (vd : d∣v+1) :
    let a := x+t*Nat.totient (m*d)
    Nat.gcd (2^a+1) m=r ∧ d∣2^a+1 := by
  intro a
  have per : Nat.ModEq (m*d) (2^(t*Nat.totient (m*d))) 1 := by
    rw [Nat.mul_comm t,pow_mul]
    simpa using (Nat.ModEq.pow_totient cop).pow t
  have eq : Nat.ModEq (m*d) (2^a) v := by
    dsimp [a]; rw [pow_add]
    exact ((per.mul_left (2^x)).trans (by simpa only [mul_one] using base))
  have res := eq.add_right 1
  exact ⟨((res.of_dvd (dvd_mul_right m d)).gcd_eq).trans g,
    Nat.modEq_zero_iff_dvd.mp ((res.of_dvd (dvd_mul_left d m)).trans (Nat.modEq_zero_iff_dvd.mpr vd))⟩

theorem seed (t : ℕ) :
    let a := A+t*Nat.totient (M*D)
    Nat.gcd (2^a+1) M=R ∧ D∣2^a+1 :=
  shift_seed t (by decide) base_residue (by decide) (by decide)

/-- A simple child already supplied by a support parent forces every other
source prime with the same child into the fixed core. -/
theorem forced {a c u r s q : ℕ} {S : Finset ℕ}
    (hc : 0<c) (lo : ∀ z∈S,2<z) (hs : ∀ z∈S,z.Prime ∧ ¬z∣2^a*c)
    (bal : u*(∏ z∈S,(1+z))=(2*(2^a*c))*(∏ z∈S,z))
    (hr : r∈S) (hS : s∈S) (rs : r∣1+s)
    (pq : q.Prime) (oq : q≠2) (qs : q≠s) (qu : q∣u) (rq : r∣1+q) : q∣c := by
  apply (core_or_support (a:=a) pq oq hs (bal ▸ dvd_mul_of_dvd_left qu _)).resolve_right
  intro mem
  exact qs (unique_parent (by positivity) lo hs bal hr mem hS rq rs)

theorem core_charge {a c u : ℕ} {S : Finset ℕ}
    (hc : 0<c) (lo : ∀ z∈S,2<z) (hs : ∀ z∈S,z.Prime ∧ ¬z∣2^a*c)
    (bal : u*(∏ z∈S,(1+z))=(2*(2^a*c))*(∏ z∈S,z))
    (three : 3∈S) (parent : 23∈S) (src : D∣u) (root : 26161∈S)
    (binary : 26161∣u) : D∣c := by
  have pay (q : ℕ) (p : q.Prime) (h2 : q≠2) (ne : q≠23) (dv : q∣D) (child : 3∣1+q) :=
    forced hc lo hs bal three parent (by decide) p h2 ne (dv.trans src) child
  have h₁ := pay 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := pay 13121 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  have h₃ := pay 141041 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  have h₄ : 52321∣c := by
    apply (core_or_support (a:=a) (by norm_num1 : Nat.Prime 52321) (by decide) hs
      (bal ▸ dvd_mul_of_dvd_left ((by decide : 52321∣D).trans src) _)).resolve_right
    intro mem
    have dv := Nat.mul_dvd_mul binary ((by decide : 26161∣1+52321).trans
      (dvd_prod_of_mem (fun z : ℕ=>1+z) mem))
    rw [bal,←sq] at dv
    have paid := pay_power hc hs (by norm_num1 : Nat.Prime 26161) (by decide) (by decide : 2≤2) dv
    exact (hs _ root).2 (dvd_mul_of_dvd_right ((dvd_pow_self 26161 (by decide : 2≠0)).trans paid) _)
  exact (by decide : Nat.Coprime (17*13121*141041) 52321).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime (17*13121) 141041).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 17 13121).mul_dvd_of_dvd_of_dvd h₁ h₂) h₃) h₄

private theorem prime_in_list {q : ℕ} (pq : q.Prime) (L : List ℕ)
    (prime : ∀ p∈L, p.Prime) (dv : q∣L.prod) : q∈L := by
  induction L with
  | nil => exact False.elim (pq.not_dvd_one dv)
  | cons t ts ih =>
    rcases pq.dvd_mul.mp (show q∣t*ts.prod from dv) with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pq (prime t (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun s hs => prime s (by simp [hs])) h))

private theorem order_cert (x n : ℕ) (L : List ℕ) (n0 : 0<n)
    (eq : n=L.prod) (pr : ∀ p∈L, p.Prime) (one : (2 : ZMod x)^n=1)
    (rest : ∀ p∈L, (2 : ZMod x)^(n/p)≠1) : orderOf (2 : ZMod x)=n := by
  exact orderOf_eq_of_pow_and_pow_div_prime n0 one
    (fun p hp dv => rest p (prime_in_list hp L pr (eq ▸ dv)))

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

private theorem order_384826657 : orderOf (2 : ZMod 384826657)=32068888 := by
  refine order_cert _ _ [2, 2, 2, 41, 97771] (by decide) (by decide) ?_ (by reduce_mod_char) ?_
  · intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with rfl|rfl|rfl <;> norm_num1
  · intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem order_26161 : orderOf (2 : ZMod 26161)=4360 := by
  refine order_cert _ _ [2, 2, 2, 5, 109] (by decide) (by decide) ?_ (by reduce_mod_char) ?_
  · intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with rfl|rfl|rfl <;> norm_num1
  · intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at h
    rcases h with rfl|rfl|rfl <;> reduce_mod_char <;> decide

theorem companions {a : ℕ} (x : 384826657∣2^a+1) (y : 26161∣2^a+1) : D∣2^a+1 := by
  have hx := layer_of_seed (by decide : (-1:ZMod 384826657)≠1) x
  have hy := layer_of_seed (by decide : (-1:ZMod 26161)≠1) y
  rw [order_384826657] at hx
  rw [order_26161] at hy
  have div := Nat.lcm_dvd (show 16034444∣a by omega) (show 2180∣a by omega)
  change 8738771980∣a at div
  obtain ⟨k,rfl⟩ := div
  have odd : Odd k := by
    rcases Nat.even_or_odd k with ⟨j,h⟩|h
    · exact (hy.2 ⟨4008611*j,by omega⟩).elim
    · exact h
  have base : (2:ZMod D)^8738771980 = -1 := by unfold D; reduce_mod_char
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [pow_mul,base,odd.neg_one_pow]
  simp

theorem fixed_core_divisor {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (lo : ∀ z∈S,2<z) (hs : ∀ z∈S,z.Prime ∧ ¬z∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ z∈S,(1+z))=(2*(2^a*c))*(∏ z∈S,z))
    (x : 384826657∣2^a+1) (y : 26161∣2^a+1)
    (three : 3∈S) (parent : 23∈S) (root : 26161∈S) : D∣c := by
  have src : 2^a+1∣∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc]
    exact dvd_mul_right _ _
  exact core_charge hc.pos lo hs bal three parent ((companions x y).trans src) root (y.trans src)

/-- Every marked simple child with a different forced binary parent is
labelled by its own value inside a finite set determined before a and S.
A single forced core prime may supply several different labels. -/
theorem external_parent_bound {a c u : ℕ} {S W : Finset ℕ}
    (hc : 0<c) (lo : ∀ z∈S,2<z) (hs : ∀ z∈S,z.Prime ∧ ¬z∣2^a*c)
    (bal : u*(∏ z∈S,(1+z))=(2*(2^a*c))*(∏ z∈S,z))
    (source : 2^a+1∣u) (inside : W⊆S)
    (witness : ∀ r∈W, ∃ s∈S, r∣1+s ∧ ∃ q∈(2^a+1).primeFactors,
      q≠2 ∧ q≠s ∧ r∣1+q) :
    W ⊆ c.primeFactors.biUnion (fun q=>(1+q).primeFactors) ∧
    W.card ≤ (c.primeFactors.biUnion (fun q=>(1+q).primeFactors)).card := by
  suffices sub : W ⊆ c.primeFactors.biUnion (fun q=>(1+q).primeFactors) from
    ⟨sub,card_le_card sub⟩
  intro r hr
  obtain ⟨s,sm,rs,q,qm,odd,ne,rq⟩ := witness r hr
  have pq := Nat.prime_of_mem_primeFactors qm
  have paid := forced hc lo hs bal (inside hr) sm rs pq odd ne
    ((Nat.dvd_of_mem_primeFactors qm).trans source) rq
  exact mem_biUnion.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨pq,paid,hc.ne'⟩,
    Nat.mem_primeFactors.mpr ⟨(hs _ (inside hr)).1,rq,by omega⟩⟩

#print axioms external_parent_bound
/-- This exclusion only needs the smaller root in the seed. It does not
assume that either fork, or any prescribed child, belongs to the support. -/
theorem small_root_floor {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (powerful : ∀ p∈c.primeFactors,2≤c.factorization p)
    (hs : ∀ z∈S,z.Prime ∧ ¬z∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ z∈S,(1+z))=(2*(2^a*c))*(∏ z∈S,z))
    (y : 26161∣2^a+1) : 26161^2≤c := by
  have hy := layer_of_seed (by decide : (-1:ZMod 26161)≠1) y
  rw [order_26161] at hy
  obtain ⟨k,hk⟩ : 2180∣a := by omega
  have odd : Odd k := by
    rcases Nat.even_or_odd k with ⟨j,h⟩|h
    · exact (hy.2 ⟨j,by omega⟩).elim
    · exact h
  have big : 52321∣2^a+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hk,pow_mul,show (2:ZMod 52321)^2180 = -1 by reduce_mod_char,odd.neg_one_pow]
    simp
  let u := ∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p)
  have src : 2^a+1∣u := by
    dsimp [u]
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc]
    exact dvd_mul_right _ _
  have qprime : Nat.Prime 52321 := by norm_num1
  rcases core_or_support (a:=a) qprime (by decide) hs
    (bal ▸ dvd_mul_of_dvd_left (big.trans src) _) with paid|mem
  · have e := powerful _ (Nat.mem_primeFactors.mpr ⟨qprime,paid,hc.pos.ne'⟩)
    exact (by decide : 26161^2≤52321^2).trans
      (Nat.le_of_dvd hc.pos ((qprime.pow_dvd_iff_le_factorization hc.pos.ne').mpr e))
  · have dv := Nat.mul_dvd_mul (y.trans src) ((by decide : 26161∣1+52321).trans
        (dvd_prod_of_mem (fun z : ℕ=>1+z) mem))
    change u*(∏ z∈S,(1+z))=_ at bal
    rw [bal,←sq] at dv
    exact Nat.le_of_dvd hc.pos
      (pay_power hc.pos hs (by norm_num1 : Nat.Prime 26161) (by decide) (by decide : 2≤2) dv)

#print axioms small_root_floor
#print axioms fixed_core_divisor

#print axioms local_data
#print axioms seed
#print axioms core_charge
end ForkPair
