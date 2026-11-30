import ForkRoutes
import CompanionCharge
/-! Recovering the high simple support of any completion from the binary seed. -/
namespace HighSupport
open Finset Relation ForkRoutes MersenneTerminals

def binaryTree (a x : ℕ) : Prop :=
  ∃ p∈(2^a+1).primeFactors, Descent p x

private theorem falls {x y : ℕ} (px : x.Prime) (ox : 2<x) (py : y.Prime) (oy : 2<y)
    (dv : y∣1+x) : y<x := by
  have le := Nat.le_of_dvd (show 0<1+x by omega) dv
  obtain ⟨i,hi⟩ := px.odd_of_ne_two ox.ne'
  obtain ⟨j,hj⟩ := py.odd_of_ne_two oy.ne'
  have ne : y≠x := by
    intro heq
    exact px.not_dvd_one ((Nat.dvd_add_left (dvd_refl x)).mp (heq ▸ dv))
  omega

theorem mem_iff_binaryTree {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hs : ∀ z∈S,z.Prime ∧ ¬z∣2^a*c)
    (bal : (∏ q∈(2^a*c).primeFactors,(1+q^(2^a*c).factorization q))*
      (∏ z∈S,(1+z))=(2*(2^a*c))*(∏ z∈S,z))
    {x : ℕ} (high : c<x) : x∈S ↔ binaryTree a x := by
  classical
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
  let K := ∏ q∈c.primeFactors,(1+q^c.factorization q)
  change (2^a+1)*K*(∏ z∈S,(1+z))=_ at bal
  have lo {p : ℕ} (pS : p∈S) : 2<p := by
    apply lt_of_le_of_ne (hs _ pS).1.two_le
    rintro rfl
    exact (hs _ pS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have hit {p : ℕ} (pp : p.Prime) (op : 2<p) (big : c<p)
      (dv : p∣(2^a+1)*K*(∏ z∈S,(1+z))) : p∈S :=
    (core_or_support (a:=a) pp op.ne' hs (bal ▸ dv)).resolve_left
      (fun d=>big.not_ge (Nat.le_of_dvd hc.pos d))
  have small {p : ℕ} (pp : p.Prime) (op : 2<p) (dv : p∣K) : p≤c := by
    obtain ⟨q,hq,odd⟩ := (pp.prime.dvd_finsetProd_iff _).mp dv
    have le := Nat.le_of_dvd (show 0<1+q^c.factorization q by omega) odd
    have bound := Nat.le_of_dvd hc.pos (Nat.ordProj_dvd c q)
    change q^c.factorization q ≤ c at bound
    obtain ⟨i,hi⟩ := pp.odd_of_ne_two op.ne'
    obtain ⟨j,hj⟩ := hc
    omega
  constructor
  · intro start
    let m := S.sup id
    have reach (k p : ℕ) (meas : m-p=k) (hp : c<p) (pS : p∈S) : binaryTree a p := by
      induction k using Nat.strong_induction_on generalizing p with
      | h k ih =>
        have pp := (hs _ pS).1
        have dv : p∣(2^a+1)*K*(∏ z∈S,(1+z)) := by
          rw [bal]
          exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun z : ℕ=>z) pS) _
        rcases pp.dvd_mul.mp dv with src|shifts
        · rcases pp.dvd_mul.mp src with binary|core
          · exact ⟨p,Nat.mem_primeFactors.mpr ⟨pp,binary,by positivity⟩,.refl⟩
          · exact (hp.not_ge (small pp (lo pS) core)).elim
        · obtain ⟨q,qS,edge⟩ := (pp.prime.dvd_finsetProd_iff _).mp shifts
          have strict := falls (hs _ qS).1 (lo qS) pp (lo pS) edge
          have bound : q ≤ m := Finset.le_sup (f:=id) qS
          obtain ⟨t,ht,path⟩ := ih (m-q) (by omega) q rfl (hp.trans strict) qS
          exact ⟨t,ht,path.tail ⟨pp,lo pS,edge⟩⟩
    exact reach _ _ rfl high start
  · rintro ⟨p,hp,path⟩
    have pp := Nat.prime_of_mem_primeFactors hp
    have dvd := Nat.dvd_of_mem_primeFactors hp
    have op : 2<p := by
      apply lt_of_le_of_ne pp.two_le
      rintro rfl
      exact (((Even.pow_of_ne_zero (by decide : Even (2:ℕ)) ha.ne').add_one).not_two_dvd_nat dvd)
    have along : x.Prime ∧ 2<x ∧ (c<x → x∈S) := by
      clear high
      induction path with
      | refl => exact ⟨pp,op,fun big=>hit pp op big (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd _) _)⟩
      | @tail v w _ edge ih =>
        refine ⟨edge.1,edge.2.1,fun big=>?_⟩
        have vS := ih.2.2 (big.trans (falls ih.1 ih.2.1 edge.1 edge.2.1 edge.2.2))
        exact hit edge.1 edge.2.1 big (dvd_mul_of_dvd_right
          (edge.2.2.trans (dvd_prod_of_mem (fun z : ℕ=>1+z) vS)) _)
    exact along.2.2 high

/-- Exact counted-child predicate, including the outer membership test. -/
def marked (P : ℕ → Prop) (T r : ℕ) : Prop :=
  P r ∧ (∃ p, P p ∧ r∣1+p ∧ ∃ s, P s ∧ r<s ∧ s∣1+p) ∧
    (∃ g, P g ∧ g∣1+r) ∧
    ∀ g : ℕ, g.Prime → g≠2 → g∣1+r → T<g ∧ P g

theorem marked_iff_tree {a c T r : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (cut : c≤T)
    (hs : ∀ z∈S,z.Prime ∧ ¬z∣2^a*c)
    (bal : (∏ q∈(2^a*c).primeFactors,(1+q^(2^a*c).factorization q))*
      (∏ z∈S,(1+z))=(2*(2^a*c))*(∏ z∈S,z)) :
    marked (·∈S) T r ↔ marked (fun z=>c<z ∧ binaryTree a z) T r := by
  have eqv {z : ℕ} (high : c<z) := mem_iff_binaryTree ha hc hs bal high
  have restore {z : ℕ} (h : c<z ∧ binaryTree a z) : z∈S := (eqv h.1).mpr h.2
  have lo {z : ℕ} (h : z∈S) : 2<z := by
    apply lt_of_le_of_ne (hs _ h).1.two_le
    rintro rfl
    exact (hs _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  constructor
  · rintro ⟨rm,⟨p,pm,rp,s,sm,rs,sp⟩,⟨g,gm,gr⟩,all⟩
    have gh := cut.trans_lt (all g (hs _ gm).1 (lo gm).ne' gr).1
    have rh := gh.trans (falls (hs _ rm).1 (lo rm) (hs _ gm).1 (lo gm) gr)
    have ph := rh.trans (falls (hs _ pm).1 (lo pm) (hs _ rm).1 (lo rm) rp)
    have sh := rh.trans rs
    refine ⟨⟨rh,(eqv rh).mp rm⟩,⟨p,⟨ph,(eqv ph).mp pm⟩,rp,s,⟨sh,(eqv sh).mp sm⟩,rs,sp⟩,
      ⟨g,⟨gh,(eqv gh).mp gm⟩,gr⟩,?_⟩
    intro z zp odd dv
    obtain ⟨above,mem⟩ := all z zp odd dv
    exact ⟨above,cut.trans_lt above,(eqv (cut.trans_lt above)).mp mem⟩
  · rintro ⟨rm,⟨p,pm,rp,s,sm,rs,sp⟩,⟨g,gm,gr⟩,all⟩
    exact ⟨restore rm,⟨p,restore pm,rp,s,restore sm,rs,sp⟩,⟨g,restore gm,gr⟩,
      fun z zp odd dv=>⟨(all z zp odd dv).1,restore (all z zp odd dv).2⟩⟩

#print axioms marked_iff_tree
#print axioms mem_iff_binaryTree
end HighSupport
