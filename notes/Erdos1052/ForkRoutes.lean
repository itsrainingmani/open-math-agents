import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1

/-! Fixed-core exceptions and Mersenne endpoints for arbitrary nested nonmaximum
support edges in a unitary-perfect balance. We use the merged source-valuation,
odd-prime support and root uniqueness lemmas of OMA.E1052.SeedTree. -/
namespace ForkRoutes
open Finset Relation
open OMA.E1052.SeedTree
open scoped Classical

abbrev Edge (S : Finset ℕ) (x y : ℕ) := x∈S ∧ y∈S ∧ y∣1+x
abbrev Largest (S : Finset ℕ) (x y : ℕ) := Edge S x y ∧ ∀ z, Edge S x z → z ≤ y
abbrev Nonmax (S : Finset ℕ) (e : ℕ × ℕ) := Edge S e.1 e.2 ∧ ∃ z, Edge S e.1 z ∧ e.2 < z
abbrev CoreHit (c x : ℕ) := ∃ q ∈ c.primeFactors, q ∣ 1+x
abbrev Descent (r s : ℕ) := ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y∣1+x) r s

private theorem comparable {R : ℕ → ℕ → Prop}
    (unique : ∀ {x y z}, R x z → R y z → x=y)
    {x y z : ℕ} (px : ReflTransGen R x z) (py : ReflTransGen R y z) :
    ReflTransGen R x y ∨ ReflTransGen R y x := by
  induction px generalizing y with
  | refl => exact Or.inr py
  | @tail p q trail last ih =>
    cases py with
    | refl => exact Or.inl (trail.tail last)
    | @tail t _ other endEdge =>
      cases unique last endEdge
      exact ih other

private theorem count_hits {A : Finset (ℕ × ℕ)} {T : Finset ℕ} {R : (ℕ × ℕ) → ℕ → Prop}
    (witness : ∀ e∈A, ∃ x∈T, R e x)
    (disjoint : ∀ e∈A, ∀ f∈A, ∀ x : ℕ, R e x → R f x → e=f) :
    A.card ≤ T.card := by
  classical
  have existsWitness (e : ℕ×ℕ) : ∃ x, e∈A → x∈T ∧ R e x := by
    by_cases he : e∈A
    · obtain ⟨x,hx,route⟩ := witness e he
      exact ⟨x,fun _ => ⟨hx,route⟩⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose f hf using existsWitness
  exact Finset.card_le_card_of_injOn f (fun e he => (hf e he).1)
    fun e he g hg eq => disjoint e he g hg (f e) (hf e he).2 (eq ▸ (hf g hg).2)

private theorem edge_unique {S : Finset ℕ} {a c K : ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p)) = 2*(2^a*c)*(∏ p∈S,p)) :
    ∀ {x y z}, Edge S x z → Edge S y z → x=y := by
  intro x y z aEdge bEdge
  apply OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.unique_parent
    (mul_ne_zero (by positivity : 2^a ≠ 0) hc.pos.ne') _ pr bal aEdge.2.1 aEdge.1 bEdge.1 aEdge.2.2 bEdge.2.2
  intro t ht
  have n2 : t ≠ 2 := fun h => (pr t ht).2 (h ▸ dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)
  exact lt_of_le_of_ne (pr t ht).1.two_le n2.symm

private theorem edge_decreases {a c K : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c) (hK : K≠0)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p)) = 2*(2^a*c)*(∏ p∈S,p))
    {x y : ℕ} (link : Edge S x y) : y<x := by
  have n2 : y ≠ 2 := fun h => (pr y link.2.1).2 (h ▸ dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)
  exact (clean_child ha hc.pos.ne' hK pr bal link.1 (pr y link.2.1).1 n2 link.2.2
    (fun d => (pr y link.2.1).2 (dvd_mul_of_dvd_right d _))).2.1

private theorem largest_disjoint {S : Finset ℕ}
    (unique : ∀ {x y z}, Edge S x z → Edge S y z → x=y)
    {e f : ℕ×ℕ} (he : Nonmax S e) (hf : Nonmax S f)
    {v : ℕ} (p : ReflTransGen (Largest S) e.2 v) (q : ReflTransGen (Largest S) f.2 v) : e=f := by
  have noParent (g : ℕ×ℕ) (h : Nonmax S g) (u : ℕ) (largest : Largest S u g.2) : False := by
    obtain ⟨edge,z,other,lt⟩ := h
    have eq := unique largest.1 edge
    exact lt.not_ge (largest.2 z (eq ▸ other))
  have snd := root_unique_of_reach (fun hp hq => unique hp.1 hq.1)
    (noParent e he) (noParent f hf) p q
  exact Prod.ext (unique he.1 (snd ▸ hf.1)) snd

private theorem largest_exists {S : Finset ℕ} {x y : ℕ} (link : Edge S x y) :
    ∃ z, Largest S x z := by
  classical
  let T := S.filter (fun z => z ∣ 1+x)
  have nonempty : T.Nonempty := ⟨y,Finset.mem_filter.mpr link.2⟩
  let z := T.max' nonempty
  have hz : z∈T := T.max'_mem _
  exact ⟨z,⟨link.1,Finset.mem_filter.mp hz⟩,fun t ht => T.le_max' t (Finset.mem_filter.mpr ht.2)⟩

private theorem leaf_on_route {S : Finset ℕ}
    (decreases : ∀ {p q}, Edge S p q → q<p) {p : ℕ} (hp : p∈S) :
    ∃ x∈S, ReflTransGen (Largest S) p x ∧ ∀ y, ¬ Edge S x y := by
  classical
  let D := S.filter (fun y => ReflTransGen (Largest S) p y)
  have ne : D.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,.refl⟩⟩
  let x := D.min' ne
  obtain ⟨xs,route⟩ := Finset.mem_filter.mp (D.min'_mem ne)
  refine ⟨x,xs,route,?_⟩
  intro y link
  obtain ⟨z,last⟩ := largest_exists link
  have mem : z∈D := Finset.mem_filter.mpr ⟨last.1.2.1,route.tail last⟩
  exact (decreases last.1).not_ge (D.min'_le _ mem)

private theorem mersenne_of_no_child {a c K : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c) (hK : K≠0)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p)) = 2*(2^a*c)*(∏ p∈S,p))
    {x : ℕ} (hx : x∈S) (noCore : ¬CoreHit c x) (leaf : ∀ y, ¬Edge S x y) :
    1+x = 2^((1+x).factorization 2) := by
  let d := ordCompl[2] (1+x)
  have d_one : d=1 := by
    by_contra n1
    let q := d.minFac
    have hq : q.Prime := Nat.minFac_prime n1
    have qd : q∣d := Nat.minFac_dvd d
    have n2 : q≠2 := by
      intro h
      have twoD : 2∣d := h ▸ (show q∣d from qd)
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+x≠0) twoD
    have div : q∣1+x := qd.trans (Nat.ordCompl_dvd ..)
    have ncore : ¬q∣c := fun h => noCore ⟨q,Nat.mem_primeFactors.mpr ⟨hq,h,hc.pos.ne'⟩,div⟩
    exact leaf q ⟨hx,(clean_child ha hc.pos.ne' hK pr bal hx hq n2 div ncore).1,div⟩
  have prod : 2^((1+x).factorization 2)*d=1+x := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
  rw [d_one,mul_one] at prod
  exact prod.symm

/-- The two source factors have already consumed some of each core valuation.
What remains is exactly the *total multiplicity* of that core prime in all
simple shifts, whether or not the input core is powerful. -/
theorem residual_core_valuation {a c K q : ℕ} {S : Finset ℕ} (hc : Odd c) (hK : K≠0)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p)) (hq : q∈c.primeFactors) :
    (∑ p∈S,(1+p).factorization q) + (2^a+1).factorization q + K.factorization q =
      c.factorization q := by
  obtain ⟨prime,dv,nc⟩ := Nat.mem_primeFactors.mp hq
  have noTwo : ¬q∣2 := by
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d
    exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr (eq ▸ dv))
  have hprod : (∏ p∈S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (pr p hp).1.ne_zero
  have hshift : (∏ p∈S,(1+p))≠0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have simple : (∏ p∈S,p).factorization q=0 := by
    rw [Nat.factorization_prod_apply (g:=fun p : ℕ => p) (fun p hp => (pr p hp).1.ne_zero)]
    apply sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (pr p hp).1).mp d
    exact (pr q hp).2 (dvd_mul_of_dvd_right dv _)
  have eq := congrArg (fun n : ℕ => n.factorization q) bal
  rw [Nat.factorization_mul (mul_ne_zero (Nat.succ_ne_zero _) hK) hshift,
    Nat.factorization_mul (Nat.succ_ne_zero _) hK,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega),
    Nat.factorization_mul (by positivity : 2*(2^a*c)≠0) hprod,
    Nat.factorization_mul (by decide : (2:ℕ)≠0) (by positivity : 2^a*c≠0),
    Nat.factorization_mul (by positivity : 2^a≠0) nc] at eq
  simp only [Finsupp.add_apply,simple,Nat.factorization_eq_zero_of_not_dvd noTwo,
    Nat.factorization_eq_zero_of_not_dvd (fun h => noTwo (prime.dvd_of_dvd_pow h)),zero_add,add_zero] at eq
  change (2^a+1).factorization q + K.factorization q + (∑ p∈S,(1+p).factorization q) = c.factorization q at eq
  omega

theorem residual_hit_count {a c K : ℕ} {S : Finset ℕ} (hc : Odd c) (hK : K≠0)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p)) :
    (S.filter (CoreHit c)).card ≤ ∑ q∈c.primeFactors,
      (c.factorization q - K.factorization q - (2^a+1).factorization q) := by
  let H := S.filter (CoreHit c)
  calc
    H.card = ∑ _∈H,1 := by simp
    _ ≤ ∑ p∈H,∑ q∈c.primeFactors,(1+p).factorization q := by
      apply sum_le_sum
      intro p hp
      obtain ⟨q,hq,dv⟩ := (Finset.mem_filter.mp hp).2
      exact ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (by omega) dv).trans_le
        (single_le_sum (f:=fun q => (1+p).factorization q) (fun _ _ => Nat.zero_le _) hq)
    _ ≤ ∑ p∈S, ∑ q∈c.primeFactors,(1+p).factorization q :=
      sum_le_sum_of_subset (Finset.filter_subset ..)
    _ = ∑ q∈c.primeFactors,∑ p∈S,(1+p).factorization q := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro q hq
      have h := residual_core_valuation hc hK pr bal hq
      omega

/-- After every nonmaximal edge choose only largest children. These routes are pairwise
disjoint, including when the original nonmaximum marks are nested. Discard at most
Ω(c) routes. Every remaining visit has only simple supported odd children, and its
last prime is a Mersenne prime. The endpoints of all the remaining routes are distinct. -/
theorem global_mersenne_routes {a c K : ℕ} {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c) (hK : K≠0) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p))
    (marks : ∀ e∈A, Nonmax S e) :
    ∃ E ⊆ A, E.card ≤ ∑ q∈c.primeFactors, (c.factorization q - K.factorization q - (2^a+1).factorization q) ∧
      (∀ e∈A \ E, ∀ x, ReflTransGen (Largest S) e.2 x →
        ∀ q : ℕ, q.Prime → 2<q → q∣1+x → q∈S ∧ (1+x).factorization q=1) ∧
      ∃ leaf : (ℕ×ℕ) → ℕ, Set.InjOn leaf ↑(A \ E) ∧
        ∀ e∈A \ E, leaf e∈S ∧ ReflTransGen (Largest S) e.2 (leaf e) ∧
          1+leaf e=2^((1+leaf e).factorization 2) := by
  classical
  let H := S.filter (CoreHit c)
  let R := fun (e : ℕ×ℕ) (x : ℕ) => ReflTransGen (Largest S) e.2 x
  let E := A.filter (fun e => ∃ x∈H, R e x)
  have cap : E.card ≤ H.card := count_hits (R:=R) (fun e he => (Finset.mem_filter.mp he).2)
    (fun e he f hf _ p q => largest_disjoint (edge_unique ha hc pr bal)
      (marks e (Finset.mem_filter.mp he).1) (marks f (Finset.mem_filter.mp hf).1) p q)
  have hs := residual_hit_count hc hK pr bal
  have mem {e : ℕ×ℕ} (he : e∈A) {x : ℕ} (w : R e x) : x∈S := by
    induction w with
    | refl => exact (marks e he).1.2.1
    | tail _ link _ => exact link.1.2.1
  have clean {e : ℕ×ℕ} (he : e∈A \ E) {x : ℕ} (w : R e x) : ¬CoreHit c x := by
    intro hit
    obtain ⟨aE,out⟩ := Finset.mem_sdiff.mp he
    exact out (Finset.mem_filter.mpr ⟨aE,x,Finset.mem_filter.mpr ⟨mem aE w,hit⟩,w⟩)
  refine ⟨E,Finset.filter_subset ..,cap.trans hs,?_,?_⟩
  · intro e he x w q hq hOdd div
    have fact := clean_child ha hc.pos.ne' hK pr bal (mem (Finset.mem_sdiff.mp he).1 w) hq hOdd.ne' div
      (fun d => clean he w ⟨q,Nat.mem_primeFactors.mpr ⟨hq,d,hc.pos.ne'⟩,div⟩)
    exact ⟨fact.1,fact.2.2⟩
  have pick (e : ℕ×ℕ) : ∃ r, e∈A \ E → r∈S ∧ R e r ∧ 1+r=2^((1+r).factorization 2) := by
    by_cases he : e∈A \ E
    · obtain ⟨r,hr,reach,terminal⟩ := leaf_on_route (edge_decreases ha hc hK pr bal)
        (marks e (Finset.mem_sdiff.mp he).1).1.2.1
      exact ⟨r,fun _ => ⟨hr,reach,mersenne_of_no_child ha hc hK pr bal hr (clean he reach) terminal⟩⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose leaf final using pick
  refine ⟨leaf,?_,final⟩
  intro e he f hf eq
  exact largest_disjoint (edge_unique ha hc pr bal) (marks e (Finset.mem_sdiff.mp he).1)
    (marks f (Finset.mem_sdiff.mp hf).1) (final e he).2.1 (eq ▸ (final f hf).2.1)

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1 (deterministic_terminal)

/-- Mersenne endpoints of largest-child continuations of this family of nonmaximal
edges. Only prime exponents above the cutoff L are counted. -/
noncomputable def highEnds (S : Finset ℕ) (A : Finset (ℕ×ℕ)) (L : ℕ) :=
  S.filter fun r => L < (1+r).factorization 2 ∧ 1+r = 2^((1+r).factorization 2) ∧
    ∃ e∈A, ReflTransGen (Largest S) e.2 r

/-- The full number of arbitrary marked edges and the number of high Mersenne
endpoints differ by at most the *remaining* fixed-core budget and π(L).
This is a two-sided reduction for any family, even a nested chain. -/
theorem global_endpoint_sandwich {a c K L : ℕ} {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c) (hK : K≠0)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p))
    (marks : ∀ e∈A, Nonmax S e) :
    (highEnds S A L).card ≤ A.card ∧
    A.card ≤ (highEnds S A L).card + ((range (L+1)).filter Nat.Prime).card +
      ∑ q∈c.primeFactors, (c.factorization q - K.factorization q - (2^a+1).factorization q) := by
  classical
  let k := fun (r : ℕ) => (1+r).factorization 2
  let T := highEnds S A L
  have end_unique {e : ℕ×ℕ} {r s : ℕ}
      (h : ReflTransGen (Largest S) e.2 r) (h' : ReflTransGen (Largest S) e.2 s)
      (hr : 1+r=2^k r) (hs : 1+s=2^k s) : r=s := by
    apply deterministic_terminal (T:=fun x => 1+x=2^(k x))
      (fun one two => Nat.le_antisymm (two.2 _ one.1) (one.2 _ two.1)) _ h h' hr hs
    intro x y hx edge
    have dy : y∣2^(k x) := hx ▸ edge.1.2.2
    have eq := (Nat.prime_dvd_prime_iff_eq (pr y edge.1.2.1).1 Nat.prime_two).mp
      ((pr y edge.1.2.1).1.dvd_of_dvd_pow dy)
    exact (pr y edge.1.2.1).2 (eq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)
  have sel (r : ℕ) : ∃ e : ℕ×ℕ, r∈T → e∈A ∧ ReflTransGen (Largest S) e.2 r := by
    by_cases hr : r∈T
    · obtain ⟨e,he,h⟩ := (Finset.mem_filter.mp hr).2.2.2
      exact ⟨e,fun _=>⟨he,h⟩⟩
    · exact ⟨(0,0),fun h=>(hr h).elim⟩
  choose origin orig using sel
  constructor
  · exact card_le_card_of_injOn origin (fun r hr => (orig r hr).1)
      fun r hr s hs eq => end_unique (orig r hr).2 (eq ▸ (orig s hs).2)
        (Finset.mem_filter.mp hr).2.2.1 (Finset.mem_filter.mp hs).2.2.1
  obtain ⟨E,ea,cap,_,leaf,inj,ends⟩ := global_mersenne_routes ha hc hK pr bal marks
  let G := A \ E
  let big := G.filter (fun e => L < k (leaf e))
  let small := G.filter (fun e => ¬ L < k (leaf e))
  have bcap : big.card ≤ T.card := by
    apply card_le_card_of_injOn leaf _ (inj.mono (Finset.coe_subset.mpr (filter_subset ..)))
    intro e he
    obtain ⟨eg,large⟩ := Finset.mem_filter.mp he
    obtain ⟨rS,route,dyad⟩ := ends e eg
    exact Finset.mem_filter.mpr ⟨rS,large,dyad,e,(Finset.mem_sdiff.mp eg).1,route⟩
  have scap : small.card ≤ ((range (L+1)).filter Nat.Prime).card := by
    apply card_le_card_of_injOn (fun e => k (leaf e))
    · intro e he
      obtain ⟨eg,low⟩ := Finset.mem_filter.mp he
      obtain ⟨rS,_,dyad⟩ := ends e eg
      have form : mersenne (k (leaf e)) = leaf e := by unfold mersenne; dsimp only [k]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show k (leaf e)<L+1 by omega),
        Nat.Prime.of_mersenne (form ▸ (pr _ rS).1)⟩
    · intro e he f hf eq
      have em := (Finset.mem_filter.mp he).1
      have fm := (Finset.mem_filter.mp hf).1
      have a₁ := (ends e em).2.2
      have a₂ := (ends f fm).2.2
      change k (leaf e)=k (leaf f) at eq
      change 1+leaf e=2^(k (leaf e)) at a₁
      change 1+leaf f=2^(k (leaf f)) at a₂
      exact inj em fm (by rw [eq] at a₁; omega)
  have sizes : big.card+small.card=G.card := Finset.card_filter_add_card_filter_not ..
  have all := Finset.card_sdiff_add_card_eq_card ea
  change G.card + E.card = A.card at all
  change A.card ≤ T.card + _ + _
  omega

private theorem monotone_path {S : Finset ℕ}
    (down : ∀ {p q}, Edge S p q → q<p) {p q : ℕ} (w : ReflTransGen (Edge S) p q) : q≤p := by
  induction w with
  | refl => rfl
  | tail _ last ih => exact (down last).le.trans ih

private theorem siblings_apart {S : Finset ℕ} (unique : ∀ {p q t}, Edge S p t → Edge S q t → p=q)
    (down : ∀ {p q}, Edge S p q → q<p) {p x y z : ℕ}
    (left : Edge S p x) (right : Edge S p y) (ne : x≠y)
    (u : ReflTransGen (Edge S) x z) (v : ReflTransGen (Edge S) y z) : False := by
  have no {t b : ℕ} (pt : Edge S p t) (pb : Edge S p b) (diff : t≠b)
      (reaches : ReflTransGen (Edge S) t b) : False := by
    rcases reaches.cases_tail with eq|⟨k,trail,link⟩
    · exact diff eq.symm
    · obtain rfl := unique link pb
      exact (down pt).not_ge (monotone_path down trail)
  exact (comparable (R:=Edge S) (fun l r => unique l r) u v).elim (no left right ne) (no right left ne.symm)

private theorem spine_pairwise {S : Finset ℕ} {l : List (ℕ×ℕ)}
    (marks : ∀ e∈l, Edge S e.1 e.2)
    (chain : l.IsChain (fun e f => ReflTransGen (Edge S) e.2 f.1 ∧ f.2^2 ≤ e.2)) :
    l.Pairwise (fun e f => ReflTransGen (Edge S) e.2 f.1) := by
  induction l with
  | nil => exact .nil
  | cons e v ih =>
    cases v with
    | nil => simp
    | cons f t =>
      obtain ⟨ef,ft⟩ := List.isChain_cons_cons.mp chain
      have pm := ih (fun g hg => marks g (List.mem_cons_of_mem _ hg)) ft
      apply List.pairwise_cons.mpr ⟨?_,pm⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl|ht
      · exact ef.1
      · exact (ef.1.tail (marks f (by simp))).trans ((List.pairwise_cons.mp pm).1 g ht)

private theorem resource_card {R : (ℕ×ℕ) → (ℕ×ℕ) → Prop} {l : List (ℕ×ℕ)}
    (spine : l.Pairwise R) {F : Finset ℕ} {P : (ℕ×ℕ) → ℕ → Prop}
    (hits : ∀ e∈l, ∃ z∈F, P e z)
    (apart : ∀ e∈l, ∀ f∈l, R e f → ∀ z, P e z → P f z → False) : l.length ≤ F.card := by
  induction l generalizing F with
  | nil => simp
  | cons e t ih =>
    obtain ⟨sz,rest⟩ := List.pairwise_cons.mp spine
    obtain ⟨x,xF,ex⟩ := hits e (by simp)
    have short := ih rest (F:=F.erase x) (fun f hf => by
      have fl := List.mem_cons_of_mem e hf
      obtain ⟨z,zF,fz⟩ := hits f fl
      refine ⟨z,Finset.mem_erase.mpr ⟨?_,zF⟩,fz⟩
      rintro rfl
      exact apart e (by simp) f fl (sz f hf) z ex fz)
      (fun f hf g hg => apart f (List.mem_cons_of_mem _ hf) g (List.mem_cons_of_mem _ hg))
    rw [Finset.card_erase_of_mem xF] at short
    have pos := Finset.card_pos.mpr ⟨x,xF⟩
    simp only [List.length_cons]
    omega

/-- On a nested chain, follow a *larger sibling* at each marked fork. Its entire
support cone is disjoint from the side cones attached at every other level.
Any finite hitting set F for these side cones therefore bounds the chain length. -/
theorem nested_side_hits {a c K : ℕ} {S F : Finset ℕ} {l : List (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c) (hK : K≠0) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p))
    (marks : ∀ e∈l, Edge S e.1 e.2)
    (chain : l.IsChain (fun e f => ReflTransGen (Edge S) e.2 f.1 ∧ f.2^2≤e.2))
    (hits : ∀ e∈l, ∃ s, Edge S e.1 s ∧ e.2<s ∧ ∃ z∈F, ReflTransGen (Edge S) s z) :
    l.length ≤ F.card := by
  let P := fun (e : ℕ×ℕ) (z : ℕ) => ∃ s, Edge S e.1 s ∧ e.2<s ∧ ReflTransGen (Edge S) s z
  apply resource_card (P:=P) (spine_pairwise marks chain)
  · intro e he
    obtain ⟨s,es,gt,z,zF,w⟩ := hits e he
    exact ⟨z,zF,s,es,gt,w⟩
  · intro e he f _ pf z ez fz
    obtain ⟨u,eu,lt,uz⟩ := ez
    obtain ⟨v,fv,_,vz⟩ := fz
    exact siblings_apart (edge_unique ha hc pr bal) (edge_decreases ha hc hK pr bal)
      (marks e he) eu lt.ne ((pf.tail fv).trans vz) uz

/-- Before a descent leaves the support it passes through a support shift
whose odd prime divisor lies in the fixed core. -/
private theorem supported_or_exit {a c K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hK : K≠0) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p))
    {s y : ℕ} (hs : s∈S) (w : Descent s y) :
    (y∈S ∧ ReflTransGen (Edge S) s y) ∨ ∃ h∈S.filter (CoreHit c), ReflTransGen (Edge S) s h := by
  induction w with
  | refl => exact Or.inl ⟨hs,.refl⟩
  | @tail u v _ step ih =>
    rcases ih with ⟨us,path⟩|hit
    · by_cases d : v∣c
      · exact Or.inr ⟨u,Finset.mem_filter.mpr ⟨us,v,Nat.mem_primeFactors.mpr ⟨step.1,d,hc.pos.ne'⟩,step.2.2⟩,path⟩
      · have first := clean_child ha hc.pos.ne' hK pr bal us step.1 step.2.1.ne' step.2.2 d
        exact Or.inl ⟨first.1,path.tail ⟨us,first.1,step.2.2⟩⟩
    · exact Or.inr hit

/-- The side-cone hitting bound for *unrestricted arithmetic* descendants.
Any first exit from the actual support consumes one of the residual odd-core
occurrences, shared with the other branches at multiplicity one. -/
theorem nested_arithmetic_side_hits {a c K : ℕ} {S F : Finset ℕ} {l : List (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c) (hK : K≠0) (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p))
    (marks : ∀ e∈l, Edge S e.1 e.2)
    (chain : l.IsChain (fun e f => ReflTransGen (Edge S) e.2 f.1 ∧ f.2^2≤e.2))
    (hits : ∀ e∈l, ∃ s, Edge S e.1 s ∧ e.2<s ∧ ∃ z∈F, Descent s z) :
    l.length ≤ F.card + ∑ q∈c.primeFactors, (c.factorization q-K.factorization q-(2^a+1).factorization q) := by
  classical
  let H := S.filter (CoreHit c)
  have routed : l.length ≤ (F∪H).card := by
    apply nested_side_hits ha hc hK pr bal marks chain
    intro e he
    obtain ⟨s,es,lt,z,zF,zs⟩ := hits e he
    refine ⟨s,es,lt,?_⟩
    rcases supported_or_exit ha hc hK pr bal es.2.1 zs with ⟨_,path⟩|⟨b,bH,path⟩
    · exact ⟨z,Finset.mem_union_left _ zF,path⟩
    · exact ⟨b,Finset.mem_union_right _ bH,path⟩
  exact routed.trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left (residual_hit_count hc hK pr bal) _))

end ForkRoutes

#print axioms ForkRoutes.global_mersenne_routes
#print axioms ForkRoutes.global_endpoint_sandwich
#print axioms ForkRoutes.nested_side_hits
#print axioms ForkRoutes.nested_arithmetic_side_hits
