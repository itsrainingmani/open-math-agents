import MinusLayerForks
import CompanionCharge

/-!
Crossings between incomparable branches have a fixed-core charge even
when each branch individually has a collision-free arithmetic tree.
The size and degree of the intersection graph are unrestricted.
-/
namespace CrossBranches
open Finset Relation ForkRoutes
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

abbrev coreSum (c : ℕ) := ∏ q∈c.primeFactors,(1+q^c.factorization q)

open scoped Classical in
noncomputable def coreDescendants (c : ℕ) : Finset ℕ :=
  (Icc 3 c).filter (fun z=>∃ q∈c.primeFactors, Descent q z)

private theorem under_core {c q z : ℕ} (hc : Odd c) (qd : q∈c.primeFactors) (walk : Descent q z) :
    z∈coreDescendants c := by
  classical
  have prime := Nat.prime_of_mem_primeFactors qd
  have dvd := Nat.dvd_of_mem_primeFactors qd
  have qo : 2<q := lt_of_le_of_ne prime.two_le (by
    rintro rfl
    exact hc.not_two_dvd_nat dvd)
  have along : z.Prime ∧ 2<z ∧ z≤q := by
    induction walk with
    | refl => exact ⟨prime,qo,le_rfl⟩
    | @tail x y _ edge ih =>
      have bound := Nat.le_of_dvd (show 0<1+x by omega) edge.2.2
      obtain ⟨i,hi⟩ := ih.1.odd_of_ne_two ih.2.1.ne'
      obtain ⟨j,hj⟩ := edge.1.odd_of_ne_two edge.2.1.ne'
      exact ⟨edge.1,edge.2.1,(show y≤x by omega).trans ih.2.2⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨along.2.1,along.2.2.trans (Nat.le_of_dvd hc.pos dvd)⟩,
    q,qd,walk⟩

private theorem route {c a K x z : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hs : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (2^a+1)*K*(∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (mem : x∈S) (walk : Descent x z) :
    (z∈S ∧ ReflTransGen (Edge S) x z) ∨
    ∃ h∈S.filter (CoreHit c), ReflTransGen (Edge S) x h ∧
      ∃ q∈c.primeFactors, Descent q z := by
  classical
  induction walk with
  | refl => exact .inl ⟨mem,.refl⟩
  | @tail v w _ edge ih =>
    rcases ih with ⟨vS,path⟩|⟨h,hh,path,q,qd,rest⟩
    · by_cases ws : w∈S
      · exact .inl ⟨ws,path.tail ⟨vS,ws,edge.2.2⟩⟩
      · have supply : w∣(2*(2^a*c))*(∏ p∈S,p) := by
          rw [←bal]
          exact dvd_mul_of_dvd_right (edge.2.2.trans (dvd_prod_of_mem (fun p:ℕ=>1+p) vS)) _
        have wc := (MersenneTerminals.core_or_support edge.1 edge.2.1.ne' hs supply).resolve_right ws
        have wf := Nat.mem_primeFactors.mpr ⟨edge.1,wc,hc.pos.ne'⟩
        exact .inr ⟨v,mem_filter.mpr ⟨vS,w,wf,edge.2.2⟩,path,w,wf,.refl⟩
    · exact .inr ⟨h,hh,path,q,qd,rest.tail edge⟩

/-- A collision inside one unrestricted arithmetic tree includes a
repeated child (u=v) and a later meeting of two distinct children. -/
def InternalCollision (p : ℕ) : Prop :=
  ∃ x u v z : ℕ, Descent p x ∧ u.Prime ∧ 2<u ∧ v.Prime ∧ 2<v ∧
    u*v∣1+x ∧ Descent u z ∧ Descent v z

private theorem self_hits_core {c a K p : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hs : ∀ q∈S,q.Prime ∧ ¬q∣2^a*c) (lo : ∀ q∈S,2<q)
    (bal : (2^a+1)*K*(∏ q∈S,(1+q))=(2*(2^a*c))*(∏ q∈S,q))
    (parents : Relator.RightUnique (Function.swap (Edge S)))
    (pm : p∈S) (collision : InternalCollision p) :
    ∃ h∈S.filter (CoreHit c), ReflTransGen (Edge S) p h := by
  classical
  by_contra! miss
  have real {x : ℕ} (w : Descent p x) : x∈S ∧ ReflTransGen (Edge S) p x :=
    (route hc hs bal pm w).resolve_right (by rintro ⟨h,hh,walk,_⟩; exact miss h hh walk)
  have after {x z : ℕ} (first : Descent p x) (next : Descent x z) :
      ReflTransGen (Edge S) x z := by
    rcases route hc hs bal (real first).1 next with ⟨_,w⟩|⟨h,hh,w,_⟩
    · exact w
    · exact (miss h hh ((real first).2.trans w)).elim
  obtain ⟨x,u,v,z,px,pu,ou,pv,ov,div,uz,vz⟩ := collision
  have xm := (real px).1
  have du := (dvd_mul_right u v).trans div
  have dv := (dvd_mul_left v u).trans div
  have adu := px.tail (show u.Prime ∧ 2<u ∧ u∣1+x from ⟨pu,ou,du⟩)
  have adv := px.tail (show v.Prime ∧ 2<v ∧ v∣1+x from ⟨pv,ov,dv⟩)
  have um := (real adu).1
  have vm := (real adv).1
  by_cases eq : u=v
  · subst v
    have sqr : u^2∣(2*(2^a*c))*(∏ q∈S,q) := by
      rw [←bal,pow_two]
      exact dvd_mul_of_dvd_right (div.trans (dvd_prod_of_mem (fun q:ℕ=>1+q) xm)) _
    have paid := MersenneTerminals.pay_power hc.pos hs pu ou.ne' (by decide : 2≤2) sqr
    exact (hs u um).2 (dvd_mul_of_dvd_right ((dvd_pow_self u (by decide : 2≠0)).trans paid) _)
  have strict {w : ℕ} (ed : Edge S x w) : w<x := by
    have wx := path_le lo (fun y h=>(hs y h).1) (ReflTransGen.single ed)
    apply lt_of_le_of_ne wx
    rintro rfl
    exact (hs w ed.1).1.not_dvd_one ((Nat.dvd_add_left (dvd_refl w)).mp ed.2.2)
  have forbid {r s : ℕ} (er : Edge S x r) (es : Edge S x s) (ne : r≠s)
      (walk : ReflTransGen (Edge S) r s) : False := by
    rcases walk.cases_tail with same|⟨w,head,last⟩
    · exact ne same.symm
    · have same := parents last es
      have back := path_le lo (fun y h=>(hs y h).1) head
      exact (strict er).not_ge (same ▸ back)
  have eu : Edge S x u := ⟨xm,um,du⟩
  have ev : Edge S x v := ⟨xm,vm,dv⟩
  rcases ReflTransGen.total_of_right_unique parents (reflTransGen_swap.mpr (after adu uz))
      (reflTransGen_swap.mpr (after adv vz)) with one|two
  · exact forbid ev eu (Ne.symm eq) (reflTransGen_swap.mp one)
  · exact forbid eu ev eq (reflTransGen_swap.mp two)

open scoped Classical in
/-- A is a selected subfamily of the ambient antichain B. Its
members have an internal collision or meet another member of B.
A different companion and descendant may be used on every marked edge. -/
theorem interfering_marks {a c : ℕ} {S : Finset ℕ} {A B : Finset (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c) (hs : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (sub : A⊆B) (edges : ∀ e∈B, Edge S e.1 e.2)
    (anti : ∀ e∈B, ∀ f∈B, e≠f → ¬ReflTransGen (Edge S) e.2 f.1)
    (cross : ∀ e∈A, InternalCollision e.2 ∨ ∃ f∈B, e≠f ∧ ∃ z, Descent e.2 z ∧ Descent f.2 z) :
    A.card ≤ (coreDescendants c).card +
      ∑ q∈c.primeFactors,(c.factorization q - (coreSum c).factorization q) := by
  classical
  have lo (p : ℕ) (hp : p∈S) : 2<p := by
    apply lt_of_le_of_ne (hs p hp).1.two_le
    rintro rfl
    exact (hs 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have parents : Relator.RightUnique (Function.swap (Edge S)) := by
    intro y x t first second
    exact unique_parent (mul_ne_zero (by positivity) hc.pos.ne') lo hs bal first.2.1 first.1 second.1 first.2.2 second.2.2
  have norm := bal
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at norm
  let H := S.filter (CoreHit c)
  let F := coreDescendants c ∪ H
  have hits (e : ℕ×ℕ) (he : e∈A) : ∃ v∈F, ReflTransGen (Edge S) e.2 v := by
    rcases cross e he with own|shared
    · obtain ⟨h,hh,path⟩ := self_hits_core hc hs lo norm parents (edges e (sub he)).2.1 own
      exact ⟨h,mem_union_right _ hh,path⟩
    · obtain ⟨f,hf,ne,z,ez,fz⟩ := shared
      rcases route hc hs norm (edges e (sub he)).2.1 ez with ⟨_,er⟩|⟨v,vh,er,_⟩
      · rcases route hc hs norm (edges f hf).2.1 fz with ⟨_,fr⟩|⟨_,_,_,q,qd,tail⟩
        · exact (ne (MersenneTerminals.disjoint_descendants parents edges anti (sub he) hf er fr)).elim
        · exact ⟨z,mem_union_left _ (under_core hc qd tail),er⟩
      · exact ⟨v,mem_union_right _ vh,er⟩
  have bound := MersenneTerminals.antichain_of_slots parents (fun e he=>edges e (sub he))
    (fun e he f hf=>anti e (sub he) f (sub hf)) hits
  have nz : coreSum c ≠ 0 := prod_ne_zero_iff.mpr (fun q _=>by omega)
  have cap := residual_hit_count hc nz hs norm
  have fixed : H.card ≤ ∑ q∈c.primeFactors,(c.factorization q - (coreSum c).factorization q) :=
    cap.trans (sum_le_sum (fun q _=>Nat.sub_le _ _))
  exact bound.trans ((card_union_le ..).trans (Nat.add_le_add_left fixed _))

open scoped Classical in
/-- A is a selected subfamily of the ambient antichain B. Its
members each share some arithmetic descendant with another member of B.
A different companion and descendant may be used on every marked edge. -/
theorem crossing_marks {a c : ℕ} {S : Finset ℕ} {A B : Finset (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c) (hs : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (sub : A⊆B) (edges : ∀ e∈B, Edge S e.1 e.2)
    (anti : ∀ e∈B, ∀ f∈B, e≠f → ¬ReflTransGen (Edge S) e.2 f.1)
    (cross : ∀ e∈A, ∃ f∈B, e≠f ∧ ∃ z, Descent e.2 z ∧ Descent f.2 z) :
    A.card ≤ (coreDescendants c).card +
      ∑ q∈c.primeFactors,(c.factorization q - (coreSum c).factorization q) := by
  exact interfering_marks ha hc hs bal sub edges anti (fun e he=>Or.inr (cross e he))

open scoped Classical in
/-- The exceptional set removes every internal collision and every
intersection with a distinct tree in the ambient antichain. Every
remaining arithmetic tree is collision-free and disjoint, even from
the other exceptional trees. The *single* core budget pays for both
sorts of exceptions together. -/
theorem split_antichain {a c : ℕ} {S : Finset ℕ} {B : Finset (ℕ×ℕ)}
    (ha : 0<a) (hc : Odd c) (hs : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (edges : ∀ e∈B, Edge S e.1 e.2)
    (anti : ∀ e∈B, ∀ f∈B, e≠f → ¬ReflTransGen (Edge S) e.2 f.1) :
    let E := B.filter (fun e=>InternalCollision e.2 ∨
        ∃ f∈B, e≠f ∧ ∃ z, Descent e.2 z ∧ Descent f.2 z)
    let R := B \ E
    Disjoint E R ∧ E∪R=B ∧
    E.card ≤ (coreDescendants c).card+∑ q∈c.primeFactors,(c.factorization q-(coreSum c).factorization q) ∧
    ∀ e∈R, ¬InternalCollision e.2 ∧
      ∀ f∈B, e≠f → ¬∃ z, Descent e.2 z ∧ Descent f.2 z := by
  classical
  intro E R
  have sub : E⊆B := filter_subset .. 
  have cap := interfering_marks ha hc hs bal sub edges anti (fun e he=>(mem_filter.mp he).2)
  refine ⟨Finset.disjoint_sdiff,Finset.union_sdiff_of_subset sub,cap,?_⟩
  intro e he
  obtain ⟨eb,notE⟩ := mem_sdiff.mp he
  refine ⟨fun h=>notE (mem_filter.mpr ⟨eb,.inl h⟩),?_⟩
  exact fun f hf ne h=>notE (mem_filter.mpr ⟨eb,.inr ⟨f,hf,ne,h⟩⟩)

end CrossBranches
#print axioms CrossBranches.crossing_marks
#print axioms CrossBranches.interfering_marks
#print axioms CrossBranches.split_antichain
