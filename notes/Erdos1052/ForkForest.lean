import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1
import Mathlib

/-!
# A bounded certificate for the minimal exponents at a fixed odd core

Use the descending allocation of simple primes to source factors from
drdedge's merged LeafArithmetic.partition_source (commit 3b18bad765).
-/
namespace MinimalSeed
open Finset

private theorem split_two_sources (P : Finset ℕ) (F G M : ℕ)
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

private abbrev shifts (S : Finset ℕ) := ∏ p ∈ S, (p+1)
private abbrev supportProd (S : Finset ℕ) := ∏ p ∈ S, p
private abbrev Dyadic (F c : ℕ) (S : Finset ℕ) : Prop :=
  ∃ k : ℕ, F * shifts S = (2^k*c) * supportProd S

private theorem split_dyadic {x y c : ℕ} {S : Finset ℕ}
    (hc : Odd c) (pr : ∀ p ∈ S, p.Prime ∧ 2 < p) (h : Dyadic (x*y) c S) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=S ∧ ∃ u v : ℕ, u*v=c ∧
      Dyadic x u L ∧ Dyadic y v R := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨L,R,dis,un,U,V,eq,left,right⟩ := split_two_sources S x y (2^k*c) pr hk
  refine ⟨L,R,dis,un,ordCompl[2] U,ordCompl[2] V,?_,?_,?_⟩
  · rw [← Nat.ordCompl_mul,eq,Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two]
    exact fun ht => (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr ht)
  · exact ⟨U.factorization 2, by rw [show 2 ^ U.factorization 2 * ordCompl[2] U = U from
       Nat.ordProj_mul_ordCompl_eq_self U 2]; exact left⟩
  · exact ⟨V.factorization 2, by rw [show 2 ^ V.factorization 2 * ordCompl[2] V = V from
       Nat.ordProj_mul_ordCompl_eq_self V 2]; exact right⟩

private theorem dyadic_merge {u v i j : ℕ} {L R : Finset ℕ}
    (dis : Disjoint L R) (left : Dyadic u i L) (right : Dyadic v j R) :
    Dyadic (u*v) (i*j) (L∪R) := by
  obtain ⟨s,left⟩ := left
  obtain ⟨t,right⟩ := right
  refine ⟨s+t,?_⟩
  unfold shifts supportProd at *
  rw [Finset.prod_union dis,Finset.prod_union dis,pow_add]
  linear_combination v*(∏ p ∈ R, (p+1))*left + (2^s*i*(∏ p ∈ L,p))*right

private theorem length_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq

/-- Separate the root occurrences which use part of the odd core. -/
private theorem charged_factors (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p)
    {c : ℕ} {S : Finset ℕ} (hc : Odd c) (pr : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (bal : Dyadic l.prod c S) :
    ∃ d f : ℕ, d*f=l.prod ∧ d.primeFactorsList.length ≤ c.primeFactorsList.length ∧
      ∃ A B : Finset ℕ, Disjoint A B ∧ A∪B=S ∧ Dyadic d c A ∧ Dyadic f 1 B := by
  classical
  induction l generalizing c S with
  | nil => exact ⟨1,1,by simp,by simp,S,∅,by simp,by simp,bal,0,by simp [shifts,supportProd]⟩
  | cons p ps ih =>
    have pp := hl p (by simp)
    have plist (q : ℕ) (hq : q ∈ ps) := hl q (by simp [hq])
    have pspos : 0 < ps.prod := List.prod_pos (fun q hq => (plist q hq).pos)
    obtain ⟨L,R,dis,un,u,v,uv,hL,hR⟩ := split_dyadic hc pr bal
    have odds := Nat.odd_mul.mp (uv ▸ hc : Odd (u*v))
    have inR {q : ℕ} (hq : q ∈ R) := pr q (un ▸ mem_union_right L hq)
    obtain ⟨d,f,df,cap,A,B,dAB,AB,hA,hB⟩ := ih plist odds.2 (fun _ => inR) hR
    have dfpos : 0 < d*f := df ▸ pspos
    have dpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at dfpos)
    have inA : A⊆R := AB ▸ subset_union_left
    have inB : B⊆R := AB ▸ subset_union_right
    have dLA := Finset.disjoint_of_subset_right inA dis
    have dLB := Finset.disjoint_of_subset_right inB dis
    by_cases one : u=1
    · subst u
      simp only [one_mul] at uv
      subst v
      refine ⟨d,p*f,by rw [List.prod_cons,←df]; ring,cap,A,L∪B,?_,?_,hA,?_⟩
      · exact Finset.disjoint_union_right.mpr ⟨dLA.symm,dAB⟩
      · rw [←un,←AB]; ac_rfl
      · simpa only [one_mul] using dyadic_merge dLB hL hB
    · have cost : 0 < u.primeFactorsList.length := by
        by_contra! no
        have hn : u.primeFactorsList=[] := List.length_eq_zero_iff.mp (by omega)
        have prod := Nat.prod_primeFactorsList odds.1.pos.ne'
        rw [hn,List.prod_nil] at prod
        exact one prod.symm
      refine ⟨p*d,f,by rw [List.prod_cons,←df]; ring,?_,L∪A,B,?_,?_,?_,hB⟩
      · rw [length_mul pp.ne_zero dpos.ne', Nat.primeFactorsList_prime pp, ←uv,
          length_mul odds.1.pos.ne' odds.2.pos.ne']
        simpa using (by omega : 1+d.primeFactorsList.length ≤ u.primeFactorsList.length+v.primeFactorsList.length)
      · exact Finset.disjoint_union_left.mpr ⟨dLB,dAB⟩
      · rw [←un,←AB]; exact Finset.union_assoc _ _ _
      · rw [←uv]; exact dyadic_merge dLA hL hA

/-- A source divisor with at most as many prime factors as the odd denominator
suffices to preserve the whole denominator when the source is reduced. -/
private theorem keep_denominator {x c : ℕ} {S : Finset ℕ} (hx : 0 < x) (hc : Odd c)
    (pr : ∀ p ∈ S, p.Prime ∧ 2 < p) (bal : Dyadic x c S) :
    ∃ d : ℕ, d ∣ x ∧ d.primeFactorsList.length ≤ c.primeFactorsList.length ∧
      (∃ B ⊆ S, Dyadic (x/d) 1 B) ∧
      ∀ y : ℕ, d ∣ y → y ∣ x → ∃ V ⊆ S, Dyadic y c V := by
  classical
  obtain ⟨d,f,df,cap,A,B,dis,un,hA,hB⟩ := charged_factors x.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) hc pr
    (by simpa only [Nat.prod_primeFactorsList hx.ne'] using bal)
  rw [Nat.prod_primeFactorsList hx.ne'] at df
  have dpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at df; omega)
  refine ⟨d,⟨f,df.symm⟩,cap,?_,?_⟩
  · refine ⟨B,un ▸ subset_union_right,?_⟩
    rwa [←df,Nat.mul_div_cancel_left _ dpos]
  intro y dy yx
  obtain ⟨e,ye⟩ := dy
  obtain ⟨z,xz⟩ := yx
  have ff : f = e*z := by
    apply Nat.eq_of_mul_eq_mul_left dpos
    rw [df,xz,ye,Nat.mul_assoc]
  obtain ⟨k,hk⟩ := hB
  simp only [mul_one] at hk
  have pB (p : ℕ) (hp : p ∈ B) := pr p (un ▸ mem_union_right A hp)
  obtain ⟨U,V,_,uv,C,D,cd,hh,_⟩ := split_two_sources B e z (2^k) pB (ff ▸ hk)
  obtain ⟨k',_,eqC⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (cd ▸ dvd_mul_right C D : C ∣ 2^k)
  have us : U ⊆ B := uv ▸ subset_union_left
  have ua : Disjoint A U := Finset.disjoint_of_subset_right us dis
  refine ⟨A∪U,?_,?_⟩
  · rw [←un]
    exact Finset.union_subset_union (fun _ hx => hx) us
  · rw [ye]
    simpa only [mul_one] using dyadic_merge ua hA
      (show Dyadic e 1 U from ⟨k',by simpa only [mul_one,← eqC] using hh⟩)

/-- Abundancy at the lower exponent is a power of two, strictly above one
and strictly below four, as its support is contained in a full completion. -/
private theorem dyadic_is_complete {c C a b : ℕ} {S V : Finset ℕ} (hC : c ≤ C)
    (hc : 0 < c) (pr : ∀ p ∈ S, 0 < p) (sub : V ⊆ S)
    (full : (2^a+1)*C*shifts S ≤ (2^(a+1)*c)*supportProd S)
    (low : Dyadic ((2^b+1)*C) c V) :
    (2^b+1)*C*shifts V = (2^(b+1)*c)*supportProd V := by
  classical
  obtain ⟨k,hk⟩ := low
  have sp : 0 < shifts S := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have posV : 0 < supportProd V := Finset.prod_pos (fun p h => pr p (sub h))
  have prod_le (W : Finset ℕ) : supportProd W ≤ shifts W :=
    Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have small : C*shifts S < (2*c)*supportProd S := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^a)
    calc 2^a*(C*shifts S) < (2^a+1)*(C*shifts S) :=
           Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos (lt_of_lt_of_le hc hC) sp)
         _ ≤ 2^a*((2*c)*supportProd S) := by
           rw [←Nat.mul_assoc]; calc _ ≤ _ := full
                                     _ = _ := by rw [pow_succ]; ring
  have smallV : C*shifts V < (2*c)*supportProd V := by
    by_contra! le
    have step := Nat.mul_le_mul le (prod_le (S \ V))
    have hu := Finset.union_sdiff_of_subset sub
    have hd : Disjoint V (S \ V) := Finset.disjoint_sdiff
    unfold supportProd shifts at small step
    rw [←hu,Finset.prod_union hd,Finset.prod_union hd] at small
    exact (not_le_of_gt small) (by simpa only [Nat.mul_assoc] using step)
  have lowK : b < k := by
    by_contra! kb
    have f := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) kb)
      (Nat.mul_le_mul hC (prod_le V))
    have strict : 2^b*(C*shifts V) < (2^b+1)*(C*shifts V) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
        (Nat.mul_pos (lt_of_lt_of_le hc hC) (Finset.prod_pos (fun _ _ => Nat.succ_pos _)))
    rw [←Nat.mul_assoc (2^b+1),hk] at strict
    exact (not_le_of_gt strict) (by simpa only [Nat.mul_assoc] using f)
  have hiK : k < b+2 := by
    by_contra! bad
    have upper := Nat.mul_lt_mul_of_pos_left smallV (Nat.succ_pos (2^b))
    have powpos : 0 < (2:ℕ)^b := by positivity
    have factor : (2^b+1)*2 ≤ (2:ℕ)^(b+2) := by rw [pow_add]; norm_num; omega
    have cap := Nat.mul_le_mul_right (c*supportProd V)
      (factor.trans (Nat.pow_le_pow_right (by decide : 0<2) bad))
    rw [←Nat.mul_assoc,hk] at upper
    exact (not_le_of_gt upper) (by simpa only [Nat.mul_assoc] using cap)
  rwa [show k=b+1 by omega] at hk

abbrev coreSum (c : ℕ) := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)

/-- A full arithmetic completion before imposing the redundant support bounds. -/
def Completed (c a : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) ∧
  (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
       (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p)

private theorem exact_balance {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0<a)
    (e : Completed c a S) :
    (2^a+1)*coreSum c*shifts S = (2^(a+1)*c)*supportProd S := by
  have h := e.2
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.sigma_power_two_times ha hc] at h
  simpa only [coreSum,shifts,supportProd,pow_succ,Nat.add_comm 1,Nat.mul_comm (2:ℕ) (2^a*c),Nat.mul_assoc,
      Nat.mul_comm c 2] using h

private theorem core_le (c : ℕ) (hc : 0<c) : c ≤ coreSum c := by
  calc c = ∏ p ∈ c.primeFactors, p^c.factorization p := Nat.prod_primeFactors_pow_factorization hc.ne'
       _ ≤ coreSum c := Finset.prod_le_prod' (fun p _ => by omega)

private theorem primes_gt_two {c a : ℕ} {S : Finset ℕ} (ha : 0<a) (E : Completed c a S) :
    ∀ p ∈ S, p.Prime ∧ 2<p := by
  intro p hp
  have s := E.1 p hp
  refine ⟨s.1,lt_of_le_of_ne s.1.two_le ?_⟩
  rintro rfl
  exact s.2 (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)

private theorem complete_subset {c a b : ℕ} {S U : Finset ℕ} (hc : Odd c) (ha : 0<a) (hb : 0<b)
    (full : Completed c a S) (sub : U ⊆ S) (low : Dyadic ((2^b+1)*coreSum c) c U) : Completed c b U := by
  have eqn := dyadic_is_complete (core_le c hc.pos) hc.pos (fun p hp => (full.1 p hp).1.pos)
    sub (exact_balance hc ha full).le low
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨pp,hi⟩ := full.1 p (sub hp)
    refine ⟨pp,?_⟩
    intro pd
    rcases pp.dvd_mul.mp pd with p2 | pc
    · have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow p2)
      exact hi (eq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)
    · exact hi (dvd_mul_of_dvd_right pc _)
  · rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.sigma_power_two_times hb hc]
    simpa only [coreSum,shifts,supportProd,pow_succ,Nat.add_comm 1,Nat.mul_comm (2:ℕ) (2^b*c),
      Nat.mul_assoc,Nat.mul_comm c 2] using eqn

/-- Cancel the part of the denominator already supplied by a fixed source H, then
isolate the prime occurrences of the variable source x which use the remainder. -/
private theorem relative_dyadic {x H c : ℕ} {S : Finset ℕ} (hx : 0 < x) (hc : Odd c)
    (pr : ∀ p ∈ S, p.Prime ∧ 2 < p) (bal : Dyadic (x*H) c S) :
    ∃ d : ℕ, d ∣ x ∧ d.primeFactorsList.length ≤ (c/c.gcd H).primeFactorsList.length ∧
      (∃ B ⊆ S, Dyadic (x/d) 1 B) ∧
      ∀ y : ℕ, d ∣ y → y ∣ x → ∃ V ⊆ S, Dyadic (y*H) c V := by
  classical
  let g := c.gcd H
  let C := c/g
  let K := H/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hc.pos
  have gc : g*C=c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c H)
  have gh : g*K=H := Nat.mul_div_cancel' (Nat.gcd_dvd_right c H)
  have oc := (Nat.odd_mul.mp (gc ▸ hc : Odd (g*C))).2
  obtain ⟨k,hk⟩ := bal
  have smaller : Dyadic (x*K) C S := by
    refine ⟨k,Nat.eq_of_mul_eq_mul_left gp ?_⟩
    calc g*(x*K*shifts S) = (x*(g*K))*shifts S := by ring
         _ = (2^k*c)*supportProd S := by rwa [gh]
         _ = _ := by rw [←gc]; ring
  obtain ⟨L,R,dis,un,u,v,uv,left,right⟩ := split_dyadic oc pr smaller
  have odds := Nat.odd_mul.mp (uv ▸ oc : Odd (u*v))
  have pL (p : ℕ) (hp : p ∈ L) := pr p (un ▸ mem_union_left R hp)
  obtain ⟨d,dv,cap,pure,keep⟩ := keep_denominator hx odds.1 pL left
  refine ⟨d,dv,cap.trans ?_,?_,?_⟩
  · change _ ≤ C.primeFactorsList.length
    rw [←uv,length_mul odds.1.pos.ne' odds.2.pos.ne']; omega
  · obtain ⟨B,bL,hB⟩ := pure
    exact ⟨B,bL.trans (un ▸ subset_union_left),hB⟩
  intro y dy yx
  obtain ⟨U,sU,hU⟩ := keep y dy yx
  have dUR := Finset.disjoint_of_subset_left sU dis
  have sub : U∪R ⊆ S := un ▸ Finset.union_subset_union sU (fun _ hp => hp)
  obtain ⟨l,hl⟩ := dyadic_merge dUR hU right
  rw [uv] at hl
  refine ⟨U∪R,sub,l,?_⟩
  calc (y*H)*shifts (U∪R) = g*((y*K)*shifts (U∪R)) := by rw [←gh]; ring
       _ = g*((2^l*C)*supportProd (U∪R)) := congrArg (g* ·) hl
       _ = _ := by rw [←gc]; ring

private theorem pure_exponents {c a : ℕ} {S T : Finset ℕ} (hc : Odd c)
    (ha : 0<a) (full : Completed c a S) (sub : T ⊆ S) (pure : Dyadic (2^a+1) 1 T) :
    a=1 ∨ a=2 ∨ a=6 := by
  have hC := core_le c hc.pos
  have bare : (2^a+1)*1*shifts S ≤ (2^(a+1)*1)*supportProd S := by
    simp only [mul_one]
    apply Nat.le_of_mul_le_mul_left (c:=c) _ hc.pos
    calc c*((2^a+1)*shifts S) ≤ coreSum c*((2^a+1)*shifts S) := Nat.mul_le_mul_right _ hC
         _ = (2^a+1)*coreSum c*shifts S := by ring
         _ = (2^(a+1)*c)*supportProd S := exact_balance hc ha full
         _ = _ := by ring
  have final := dyadic_is_complete (c:=1) (C:=1) (by decide) (by decide)
    (fun p hp => (full.1 p hp).1.pos) sub bare (by simpa only [mul_one] using pure)
  have prime (p : ℕ) (hp : p ∈ T) := primes_gt_two ha full p (sub hp)
  have classify := OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.core
    (fun p hp => ⟨(prime p hp).1,(prime p hp).2.ne'⟩) (by simpa only [mul_one] using final) ha
  tauto

/-- Mark at most one binary-source prime occurrence per surviving odd core token.
If the lower binary seed contains the marked divisor, its support can be taken
inside the upper one. -/
theorem completion_certificate {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0 < a)
    (full : Completed c a S) :
    ∃ d : ℕ, d ∣ 2^a+1 ∧ d.primeFactorsList.length ≤ (c/c.gcd (coreSum c)).primeFactorsList.length ∧
      (∃ B ⊆ S, ∃ k : ℕ, ((2^a+1)/d)*(∏ p ∈ B, (p+1))=2^k*(∏ p ∈ B,p)) ∧
      (d=1 → a=1 ∨ a=2 ∨ a=6) ∧
      ∀ b : ℕ, 0<b → d ∣ 2^b+1 → 2^b+1 ∣ 2^a+1 → ∃ V ⊆ S, Completed c b V := by
  obtain ⟨d,dv,cap,pure,keep⟩ := relative_dyadic (by positivity : 0 < 2^a+1) hc (primes_gt_two ha full)
    (show Dyadic ((2^a+1)*coreSum c) c S from ⟨a+1,exact_balance hc ha full⟩)
  obtain ⟨B,sub,k,hB⟩ := pure
  refine ⟨d,dv,cap,⟨B,sub,k,by simpa only [mul_one] using hB⟩,?_,?_⟩
  · intro d1
    exact pure_exponents hc ha full sub ⟨k,by simpa only [d1,Nat.div_one] using hB⟩
  intro b hb db ba
  obtain ⟨V,sub,ledger⟩ := keep (2^b+1) db ba
  exact ⟨V,sub,complete_subset hc ha hb full sub ledger⟩

/-- A fixed divisor of the binary seed can be included with the fixed core
source for free. Only the residual odd denominator pays for additional roots. -/
theorem anchored_certificate {c a N X : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0<a)
    (source : N*X=2^a+1) (full : Completed c a S) :
    ∃ d : ℕ, d ∣ X ∧ d.primeFactorsList.length ≤ (c/c.gcd (N*coreSum c)).primeFactorsList.length ∧
      (∃ B ⊆ S, ∃ k : ℕ, (X/d)*(∏ p ∈ B, (p+1))=2^k*(∏ p ∈ B,p)) ∧
      ∀ b : ℕ, 0<b → N*d ∣ 2^b+1 → 2^b+1 ∣ 2^a+1 → ∃ V ⊆ S, Completed c b V := by
  have nx : 0<N*X := source ▸ Nat.succ_pos _
  have xp : 0<X := Nat.pos_of_ne_zero (by rintro rfl; simp at nx)
  have np : 0<N := Nat.pos_of_ne_zero (by rintro rfl; simp at nx)
  have input : Dyadic (X*(N*coreSum c)) c S := by
    refine ⟨a+1,?_⟩
    rw [show X*(N*coreSum c)=(N*X)*coreSum c by ring,source]
    exact exact_balance hc ha full
  obtain ⟨d,dv,cap,⟨B,sub,k,free⟩,keep⟩ := relative_dyadic xp hc (primes_gt_two ha full) input
  refine ⟨d,dv,cap,⟨B,sub,k,by simpa only [mul_one] using free⟩,?_⟩
  intro b hb db ba
  obtain ⟨e,eq⟩ := db
  let y := d*e
  have ey : N*y = 2^b+1 := by rw [eq]; dsimp only [y]; ring
  have yx : y ∣ X := (Nat.dvd_of_mul_dvd_mul_left np) (ey ▸ source ▸ ba)
  obtain ⟨V,sub,lower⟩ := keep y (dvd_mul_right d e) yx
  have rewriteSource : y*(N*coreSum c)=(2^b+1)*coreSum c := by rw [←ey]; ring
  rw [rewriteSource] at lower
  exact ⟨V,sub,complete_subset hc ha hb full sub lower⟩

/-- The exponents for the negative unit modulo an odd d > 1 are the odd
multiples of half the order. This also works for composite d. -/
theorem seed_half_period {d a : ℕ} (hd : 2 < d) (oddD : Odd d) (dv : d ∣ 2^a+1) :
    ∃ h m : ℕ, 0<h ∧ Odd m ∧ a=h*m ∧ d ∣ 2^h+1 ∧ 2*h = orderOf (2:ZMod d) ∧ 2*h ≤ d.totient := by
  let o := orderOf (2 : ZMod d)
  let h := a%o
  have cp : (2:ℕ).Coprime d := Nat.coprime_two_left.mpr oddD
  have et : (2 : ZMod d)^d.totient=1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ d).mpr (Nat.ModEq.pow_totient cp)
  have od : o ∣ d.totient := orderOf_dvd_of_pow_eq_one et
  have op := Nat.pos_of_dvd_of_pos od (Nat.totient_pos.mpr (by omega))
  have boundO := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) od
  have toNeg (b : ℕ) : d ∣ (2:ℕ)^b+1 ↔ (2 : ZMod d)^b = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact add_eq_zero_iff_eq_neg
  have neg : (2 : ZMod d)^h = -1 :=
    (pow_mod_orderOf _ _).trans ((toNeg a).mp dv)
  have hp : 0<h := by
    by_contra! he
    rw [show h=0 by omega, pow_zero] at neg
    have heq : (2 : ZMod d)=0 := by linear_combination neg
    have impossible := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using heq)
    have := Nat.le_of_dvd (by decide : 0<2) impossible
    omega
  have hl : h<o := Nat.mod_lt _ op
  have half : 2*h=o := by
    have dd : o ∣ h*2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul,neg]; norm_num : (2:ZMod d)^(h*2)=1)
    obtain ⟨v,hv⟩ := dd
    have vlt : v<2 := (Nat.mul_lt_mul_left op).mp (by omega : o*v<o*2)
    have nz : v≠0 := by
      rintro rfl
      simp at hv
      omega
    have one : v=1 := by omega
    simpa only [one, Nat.mul_one, Nat.mul_comm h] using hv
  refine ⟨h,2*(a/o)+1,hp,⟨a/o,rfl⟩,?_,(toNeg h).mpr neg,half,half ▸ boundO⟩
  have e := Nat.mod_add_div a o
  change h + o*(a/o) = a at e
  calc a = h + o*(a/o) := e.symm
       _ = h*(2*(a/o)+1) := by
         nth_rw 1 [← half]
         ring

/-- Minimality in the full positive odd-divisibility column. Supports may vary. -/
def Minimal (c a : ℕ) : Prop := 0<a ∧ ∀ b : ℕ, 0<b → b<a →
    (∃ t : ℕ, Odd t ∧ a=b*t) → ¬ ∃ U : Finset ℕ, Completed c b U

private theorem divided_seed {a b t : ℕ} (ot : Odd t) (eq : a=b*t) :
    2^b+1 ∣ (2:ℕ)^a+1 := by
  rw [eq]
  simpa only [one_pow,←pow_mul] using ot.nat_add_dvd_pow_add_pow (2^b) 1

private theorem minimal_eq {c a b t : ℕ} (minimal : Minimal c a)
    (hb : 0<b) (ot : Odd t) (eq : a=b*t) (complete : ∃ U : Finset ℕ, Completed c b U) : b=a := by
  have le : b ≤ a := eq ▸ Nat.le_mul_of_pos_right _ ot.pos
  exact le_antisymm le (le_of_not_gt (fun lt => minimal.2 b hb lt ⟨t,ot,eq⟩ complete))

/-- Every positive minimal exponent except the three Graham exponents is
half the order of 2 at a divisor of its binary seed. That divisor uses at
most Ω(c/gcd(c,σ*(c))) prime factors, counted with multiplicity. -/
theorem minimal_order {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (minA : Minimal c a)
    (full : Completed c a S) (other : a ≠ 1 ∧ a ≠ 2 ∧ a ≠ 6) :
    ∃ d : ℕ, 2<d ∧ d ∣ 2^a+1 ∧
      d.primeFactorsList.length ≤ (c/c.gcd (coreSum c)).primeFactorsList.length ∧
      (∃ B ⊆ S, ∃ k : ℕ, ((2^a+1)/d)*(∏ p ∈ B, (p+1))=2^k*(∏ p ∈ B,p)) ∧
      orderOf (2:ZMod d) = 2*a ∧ 2*a ≤ d.totient := by
  have ha := minA.1
  obtain ⟨d,dv,cap,free,pure,keep⟩ := completion_certificate hc ha full
  have ne : d ≠ 1 := by intro h; rcases pure h with e|e|e <;> tauto
  have os : Odd ((2:ℕ)^a+1) := (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) ha.ne').add_one
  have od := os.of_dvd_nat dv
  have big : 2<d := by obtain ⟨z,hz⟩ := od; omega
  obtain ⟨b,t,hb,ot,eq,db,ord,size⟩ := seed_half_period big od dv
  obtain ⟨U,_,hU⟩ := keep b hb db (divided_seed ot eq)
  have ba := minimal_eq minA hb ot eq ⟨U,hU⟩
  exact ⟨d,big,dv,cap,free,ba ▸ ord.symm,ba ▸ size⟩

private theorem one_factor {d : ℕ} (pos : 0<d) (ne : d≠1)
    (cap : d.primeFactorsList.length ≤ 1) : d.Prime := by
  have prod := Nat.prod_primeFactorsList pos.ne'
  have primes (p : ℕ) (hp : p ∈ d.primeFactorsList) := Nat.prime_of_mem_primeFactorsList hp
  cases de : d.primeFactorsList with
  | nil => rw [de,List.prod_nil] at prod; exact (ne prod.symm).elim
  | cons p tail =>
    rw [de,List.length_cons] at cap
    have nil : tail = [] := List.length_eq_zero_iff.mp (by omega)
    subst tail
    have pp := primes p (by simp [de])
    rw [de,List.prod_cons,List.prod_nil,mul_one] at prod
    exact prod ▸ pp

/-- Suppose the positive minimal exponent a strictly exceeds its dyadic part h.
If the fixed source (2^h+1)σ*(c) leaves at most one odd core token, then either
a varies among a finite, explicit range determined by h (the charged prime divides
2^h+1), or a single prime in the remaining source has exact binary order 2a. -/
theorem one_root_at_dyadic_base {c a v m : ℕ} {S : Finset ℕ} (hc : Odd c)
    (minA : Minimal c a) (full : Completed c a S)
    (om : Odd m) (shape : a=2^v*m) (proper : 2^v<a)
    (budget : (c/c.gcd ((2^(2^v)+1)*coreSum c)).primeFactorsList.length ≤ 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (2^a+1)/(2^(2^v)+1) ∧
      (∃ B ⊆ S, ∃ k : ℕ, (((2^a+1)/(2^(2^v)+1))/p)*(∏ t ∈ B, (t+1))=2^k*(∏ t ∈ B,t)) ∧
      ((p ∣ 2^(2^v)+1 ∧ 2*a ≤ ((2^(2^v)+1)*p).totient) ∨
       (¬ p ∣ 2^(2^v)+1 ∧ orderOf (2:ZMod p)=2*a)) := by
  let h := (2:ℕ)^v
  let N := (2:ℕ)^h+1
  have hpos : 0<h := by dsimp [h]; positivity
  have np : 0<N := Nat.succ_pos _
  have nd := divided_seed om shape
  let X := (2^a+1)/N
  have source : N*X=2^a+1 := Nat.mul_div_cancel' nd
  obtain ⟨p,pX,cap,free,keep⟩ := anchored_certificate hc minA.1 source full
  have nx : 0 < N*X := source ▸ Nat.succ_pos _
  have posX : 0 < X := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) nx
  have pp : p.Prime := by
    apply one_factor (Nat.pos_of_dvd_of_pos pX posX) _ (cap.trans budget)
    rintro rfl
    obtain ⟨U,_,hU⟩ := keep h hpos (by simp [N]) nd
    exact minA.2 h hpos proper ⟨m,om,shape⟩ ⟨U,hU⟩
  refine ⟨p,pp,pX,free,?_⟩
  have divAll : N*p ∣ 2^a+1 := source ▸ Nat.mul_dvd_mul_left N pX
  have oddAll : Odd ((2:ℕ)^a+1) := (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) minA.1.ne').add_one
  have op := oddAll.of_dvd_nat divAll
  by_cases shared : p ∣ N
  · have n2 : 1<N := by dsimp [N]; have := Nat.two_pow_pos h; omega
    have big : 2<N*p := lt_of_lt_of_le (by omega : 2<N*2) (Nat.mul_le_mul_left N pp.two_le)
    obtain ⟨b,t,hb,ot,eq,db,_,size⟩ := seed_half_period big op divAll
    obtain ⟨U,_,hU⟩ := keep b hb db (divided_seed ot eq)
    obtain rfl := minimal_eq minA hb ot eq ⟨U,hU⟩
    exact Or.inl ⟨shared,size⟩
  · have pd : p ∣ 2^a+1 := (dvd_mul_left _ _).trans divAll
    have po := oddAll.of_dvd_nat pd
    have pbig : 2 < p := by have := pp.two_le; obtain ⟨j,hj⟩ := po; omega
    obtain ⟨b,t,hb,ot,eq,db,ord,_⟩ := seed_half_period pbig po pd
    have cop := (Nat.coprime_two_left.mpr ot).pow_left v
    have divb : h ∣ b := cop.dvd_of_dvd_mul_right (eq ▸ shape ▸ dvd_mul_right h m)
    obtain ⟨j,hj⟩ := divb
    have mj : m = j*t := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc h*m = a := shape.symm
           _ = b*t := eq
           _ = h*(j*t) := by rw [hj,Nat.mul_assoc]
    have oj := (Nat.odd_mul.mp (mj ▸ om : Odd (j*t))).1
    have dn : N ∣ 2^b+1 := divided_seed oj hj
    have both := (pp.coprime_iff_not_dvd.mpr shared).symm.mul_dvd_of_dvd_of_dvd dn db
    obtain ⟨U,_,hU⟩ := keep b hb both (divided_seed ot eq)
    obtain rfl := minimal_eq minA hb ot eq ⟨U,hU⟩
    exact Or.inr ⟨shared,ord.symm⟩

/-- Follow the odd prime divisors of each shifted vertex. A root is its own descendant. -/
abbrev Descends (p q : ℕ) : Prop :=
  Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y ∣ x+1) p q

private theorem force_mem {S : Finset ℕ} {x k p : ℕ} (pr : ∀ r ∈ S, r.Prime)
    (pp : p.Prime) (odd : 2<p) (bal : x*shifts S=2^k*supportProd S)
    (source : p ∣ x*shifts S) : p ∈ S := by
  rw [bal] at source
  rcases pp.dvd_mul.mp source with two | factors
  · exact False.elim (odd.ne'
      ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow two)))
  · obtain ⟨r,hr,div⟩ := (pp.prime.dvd_finsetProd_iff _).mp factors
    exact ((Nat.prime_dvd_prime_iff_eq pp (pr r hr)).mp div) ▸ hr

private theorem descendants_in_group {S : Finset ℕ} {F p q : ℕ}
    (pr : ∀ r ∈ S, r.Prime) (bal : Dyadic F 1 S)
    (pp : p.Prime) (odd : 2<p) (pd : p ∣ F) (path : Descends p q) : q ∈ S := by
  obtain ⟨k,hk⟩ := bal
  simp only [mul_one] at hk
  induction path with
  | refl => exact force_mem pr pp odd hk (dvd_mul_of_dvd_left pd _)
  | @tail x y _ edge ih =>
    exact force_mem pr edge.1 edge.2.1 hk
      (dvd_mul_of_dvd_right (edge.2.2.trans (Finset.dvd_prod_of_mem (fun r => r+1) ih)) _)

private theorem distinct_trees {S : Finset ℕ} {F p q r : ℕ} (pr : ∀ t ∈ S, t.Prime ∧ 2<t)
    (bal : Dyadic F 1 S) (pp : p.Prime) (po : 2<p) (pd : p ∣ F)
    (qp : q.Prime) (qo : 2<q) (qd : q ∣ F) (ne : p≠q)
    (pathP : Descends p r) (pathQ : Descends q r) : False := by
  obtain ⟨f,eq⟩ := pd
  rw [eq] at bal qd
  have qf : q ∣ f := (qp.dvd_mul.mp qd).resolve_left
    (fun div => ne ((Nat.prime_dvd_prime_iff_eq qp pp).mp div).symm)
  obtain ⟨L,R,dis,un,u,v,uv,hl,hr⟩ := split_dyadic (by decide : Odd (1:ℕ)) pr bal
  have u1 : u=1 := Nat.eq_one_of_dvd_one (uv ▸ dvd_mul_right u v)
  have v1 : v=1 := Nat.eq_one_of_dvd_one (uv ▸ dvd_mul_left v u)
  subst u
  subst v
  have pL (t : ℕ) (ht : t ∈ L) := (pr t (un ▸ mem_union_left R ht)).1
  have pR (t : ℕ) (ht : t ∈ R) := (pr t (un ▸ mem_union_right L ht)).1
  exact Finset.disjoint_left.mp dis (descendants_in_group pL hl pp po dvd_rfl pathP)
    (descendants_in_group pR hr qp qo qf pathQ)

/-- All collisions between the full descent trees of distinct odd prime
roots of X have a common vertex cover. Its size is bounded by the number of
prime factors of the residual fixed core, with multiplicity. The descendant
witness may vary between collisions. -/
theorem collision_cover {c a N X : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0<a)
    (source : N*X=2^a+1) (full : Completed c a S) :
    ∃ K ⊆ X.primeFactors, K.card ≤ (c/c.gcd (N*coreSum c)).primeFactorsList.length ∧
      ∀ p ∈ X.primeFactors, ∀ q ∈ X.primeFactors, p≠q →
        (∃ r : ℕ, Descends p r ∧ Descends q r) → p ∈ K ∨ q ∈ K := by
  classical
  obtain ⟨d,dv,cap,⟨B,sub,k,ledger⟩,_⟩ := anchored_certificate hc ha source full
  have prodPos : 0<N*X := source ▸ Nat.succ_pos _
  have xp := Nat.pos_of_dvd_of_pos (dvd_mul_left X N) prodPos
  have dp := Nat.pos_of_dvd_of_pos dv xp
  have eq : d*(X/d)=X := Nat.mul_div_cancel' dv
  have os : Odd ((2:ℕ)^a+1) := (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) ha.ne').add_one
  have oX := (Nat.odd_mul.mp (source ▸ os : Odd (N*X))).2
  have oddRoot (p : ℕ) (hp : p ∈ X.primeFactors) : 2<p := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have op := oX.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have ge := pp.two_le
    obtain ⟨j,oj⟩ := op
    omega
  refine ⟨d.primeFactors,Nat.primeFactors_mono dv xp.ne',?_,?_⟩
  · apply le_trans _ cap
    change d.primeFactorsList.toFinset.card ≤ d.primeFactorsList.length
    exact List.toFinset_card_le _
  intro p hp q hq ne ⟨r,pt,qt⟩
  by_contra! missing
  have inF (z : ℕ) (hz : z ∈ X.primeFactors) (outside : z ∉ d.primeFactors) : z ∣ X/d := by
    have pp := Nat.prime_of_mem_primeFactors hz
    have divides := Nat.dvd_of_mem_primeFactors hz
    rw [←eq] at divides
    exact (pp.dvd_mul.mp divides).resolve_left (fun zd => outside (Nat.mem_primeFactors.mpr ⟨pp,zd,dp.ne'⟩))
  have dy : Dyadic (X/d) 1 B := ⟨k,by simpa only [mul_one] using ledger⟩
  exact distinct_trees (fun p hp => primes_gt_two ha full p (sub hp)) dy
    (Nat.prime_of_mem_primeFactors hp) (oddRoot p hp) (inF p hp missing.1)
    (Nat.prime_of_mem_primeFactors hq) (oddRoot q hq) (inF q hq missing.2) ne pt qt

/-- Distinct source primes whose trees all contain a single marked vertex
cost a separate odd core factor apart from one possible free root. -/
theorem common_descendant_bound {c a N X r : ℕ} {S W : Finset ℕ} (hc : Odd c) (ha : 0<a)
    (source : N*X=2^a+1) (full : Completed c a S)
    (roots : W ⊆ X.primeFactors) (paths : ∀ p ∈ W, Descends p r) :
    W.card ≤ (c/c.gcd (N*coreSum c)).primeFactorsList.length+1 := by
  classical
  obtain ⟨K,_,cap,cover⟩ := collision_cover hc ha source full
  have unique : (W \ K).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨pw,outP⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨qw,outQ⟩ := Finset.mem_sdiff.mp hq
    by_contra ne
    exact (cover p (roots pw) q (roots qw) ne ⟨r,paths p pw,paths q qw⟩).elim outP outQ
  have upper := (Finset.card_le_card_sdiff_add_card (s:=W) (t:=K))
  omega

private theorem step {x y : ℕ} (py : y.Prime) (oy : 2<y) (dvd : y ∣ x+1) : Descends x y :=
  Relation.ReflTransGen.single ⟨py,oy,dvd⟩

set_option maxRecDepth 8000 in
/-- Six certified binary roots reach 3 on every odd multiple of exponent
105, so the residual fixed core must contain at least five prime factors
counted with multiplicity. -/
theorem cost_at_odd_multiple_105 {c t : ℕ} {S : Finset ℕ} (hc : Odd c)
    (ot : Odd t) (full : Completed c (105*t) S) :
    5 ≤ (c/c.gcd (coreSum c)).primeFactorsList.length := by
  let W : Finset ℕ := {3,11,43,211,281,331}
  have valid : ∀ p ∈ W, p.Prime ∧ p ∣ 2^105+1 := by decide
  have dvd := divided_seed (b:=105) ot rfl
  have root (p : ℕ) (hp : p ∈ W) : p ∈ (2^(105*t)+1 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(valid p hp).1,(valid p hp).2.trans dvd,Nat.succ_ne_zero _⟩
  have paths : ∀ p ∈ W, Descends p 3 := by
    intro p hp
    simp only [W,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .refl
    · exact step (by decide) (by decide) (by decide)
    · exact (step (x:=43) (y:=11) (by decide) (by decide) (by decide)).trans
        (step (by decide) (by decide) (by decide))
    · exact (step (x:=211) (y:=53) (by decide) (by decide) (by decide)).trans
        (step (by decide) (by decide) (by decide))
    · exact step (by decide) (by decide) (by decide)
    · exact (step (x:=331) (y:=83) (by decide) (by decide) (by decide)).trans
        (step (by decide) (by decide) (by decide))
  have cost := common_descendant_bound (N:=1) (X:=2^(105*t)+1) hc
    (Nat.mul_pos (by decide : 0<105) ot.pos) (one_mul _) full
    (fun p hp => root p hp) paths
  rw [one_mul,show W.card=6 by decide] at cost
  omega


/-- The prime tree rooted at p contains a fork whose two branches reach a
common odd prime. Two occurrences of the same child also count. -/
def CollidingFork (p : ℕ) : Prop :=
  ∃ x u v r : ℕ, Descends p x ∧ u.Prime ∧ 2<u ∧ v.Prime ∧ 2<v ∧
    u*v ∣ x+1 ∧ Descends u r ∧ Descends v r

private theorem pure_factor {S : Finset ℕ} {F q : ℕ}
    (pr : ∀ r ∈ S, r.Prime ∧ 2<r) (bal : Dyadic F 1 S) (qd : q∣F) :
    ∃ B ⊆ S, Dyadic q 1 B := by
  obtain ⟨z,rfl⟩ := qd
  obtain ⟨L,R,_,un,u,v,uv,hL,_⟩ := split_dyadic (by decide : Odd (1:ℕ)) pr bal
  obtain rfl := Nat.eq_one_of_dvd_one (uv ▸ dvd_mul_right u v)
  exact ⟨L,un ▸ subset_union_left,hL⟩

private theorem remove_root {S : Finset ℕ} {z : ℕ}
    (pr : ∀ r ∈ S, r.Prime ∧ 2<r) (bal : Dyadic z 1 S) (pz : z.Prime) (oz : 2<z) :
    ∃ U ⊆ S, Dyadic (z+1) 1 U := by
  obtain ⟨k,hk⟩ := bal
  simp only [mul_one] at hk
  have hz := force_mem (fun p h => (pr p h).1) pz oz hk (dvd_mul_right z (shifts S))
  refine ⟨S.erase z,erase_subset ..,k,?_⟩
  simp only [mul_one]
  unfold shifts supportProd at *
  rw [←Finset.mul_prod_erase S (fun p : ℕ => p+1) hz,←Finset.mul_prod_erase S (fun p : ℕ => p) hz] at hk
  apply Nat.eq_of_mul_eq_mul_left pz.pos
  linear_combination hk

private theorem path_component {S : Finset ℕ} {F p x : ℕ}
    (pr : ∀ r ∈ S, r.Prime ∧ 2<r) (bal : Dyadic F 1 S) (pd : p ∣ F)
    (pp : p.Prime) (po : 2<p) (path : Descends p x) :
    x.Prime ∧ 2<x ∧ ∃ U ⊆ S, Dyadic x 1 U := by
  induction path with
  | refl => exact ⟨pp,po,pure_factor pr bal pd⟩
  | @tail x y _ edge ih =>
    obtain ⟨xp,xo,T,tS,hT⟩ := ih
    obtain ⟨A,aT,hA⟩ := remove_root (fun t ht => pr t (tS ht)) hT xp xo
    obtain ⟨U,uA,hU⟩ := pure_factor (fun r hr => pr r (tS (aT hr))) hA edge.2.2
    exact ⟨edge.1,edge.2.1,U,uA.trans (aT.trans tS),hU⟩

private theorem pure_root_no_collision {S : Finset ℕ} {F p : ℕ}
    (pr : ∀ r ∈ S, r.Prime ∧ 2<r) (bal : Dyadic F 1 S)
    (pp : p.Prime) (po : 2<p) (pd : p∣F) : ¬CollidingFork p := by
  rintro ⟨x,u,v,r,path,up,uo,vp,vo,⟨f,eq⟩,ur,vr⟩
  obtain ⟨xp,xo,T,tS,hT⟩ := path_component pr bal pd pp po path
  obtain ⟨A,aT,hA⟩ := remove_root (fun t ht => pr t (tS ht)) hT xp xo
  rw [eq,Nat.mul_assoc] at hA
  have prA (t : ℕ) (ht : t ∈ A) := pr t (tS (aT ht))
  obtain ⟨L,R,dis,un,U,V,uv,left,right⟩ := split_dyadic (by decide : Odd (1:ℕ)) prA hA
  have u1 : U=1 := Nat.eq_one_of_dvd_one (uv ▸ dvd_mul_right U V)
  have v1 : V=1 := Nat.eq_one_of_dvd_one (uv ▸ dvd_mul_left V U)
  subst U
  subst V
  have pL (p : ℕ) (hp : p∈L) := (prA p (un ▸ mem_union_left R hp)).1
  have pR (p : ℕ) (hp : p∈R) := (prA p (un ▸ mem_union_right L hp)).1
  exact Finset.disjoint_left.mp dis (descendants_in_group pL left up uo dvd_rfl ur)
    (descendants_in_group pR right vp vo (dvd_mul_right v f) vr)

/-- For any exact routed ledger, every distinct odd root of its specified
source factor X with a collision in its entire descent uses an odd core token.
The fixed source H cancels before the tokens are counted. -/
theorem charged_fork_roots {W A : Finset ℕ} {X H c k : ℕ} (hc : Odd c) (hx : 0<X)
    (pr : ∀ p ∈ A, p.Prime ∧ 2<p)
    (bal : (X*H)*(∏ p∈A,(p+1)) = (2^k*c)*(∏ p∈A,p))
    (w : ∀ p∈W, p.Prime ∧ 2<p ∧ p∣X ∧ CollidingFork p) :
    W.card ≤ (c/c.gcd H).primeFactorsList.length := by
  obtain ⟨d,dv,cap,⟨B,sub,hB⟩,_⟩ := relative_dyadic hx hc pr (show Dyadic (X*H) c A from ⟨k,bal⟩)
  have dp := Nat.pos_of_dvd_of_pos dv hx
  have incl : W ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨pp,po,pd,bad⟩ := w p hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨pp,?_,dp.ne'⟩
    rw [←Nat.mul_div_cancel' dv] at pd
    exact (pp.dvd_mul.mp pd).resolve_right (fun h => pure_root_no_collision (fun r hr => pr r (sub hr))
      hB pp po h bad)
  exact (Finset.card_le_card incl).trans ((List.toFinset_card_le d.primeFactorsList).trans cap)

/-- A path confined to the actual support. -/
abbrev SupportPath (S : Finset ℕ) (p q : ℕ) : Prop :=
  Relation.ReflTransGen (fun x y : ℕ => y∈S ∧ y ∣ x+1) p q

private theorem smaller_child {p q : ℕ} (pp : p.Prime) (po : 2<p)
    (qp : q.Prime) (qo : 2<q) (edge : q∣p+1) : q<p := by
  have bound := Nat.le_of_dvd (Nat.succ_pos p) edge
  by_contra! bad
  have e : q=p ∨ q=p+1 := by omega
  rcases e with rfl|rfl
  · exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp edge)
  · obtain ⟨i,eq1⟩ := pp.odd_of_ne_two po.ne'
    obtain ⟨j,eq2⟩ := qp.odd_of_ne_two qo.ne'
    omega

private theorem along_le {S : Finset ℕ} {p q : ℕ} (pr : ∀ r∈S, r.Prime ∧ 2<r)
    (mem : p∈S) (path : SupportPath S p q) : q∈S ∧ q≤p := by
  induction path with
  | refl => exact ⟨mem,le_rfl⟩
  | @tail x y _ edge ih =>
    have lt := smaller_child (pr x ih.1).1 (pr x ih.1).2 (pr y edge.1).1 (pr y edge.1).2 edge.2
    exact ⟨edge.1,lt.le.trans ih.2⟩

/-- Every antichain of genuine simple-support vertices with a collision in
each fully expanded odd-shift subtree has cardinality bounded by Ω(c),
uniformly in the exponent and all support primes. -/
theorem colliding_fork_antichain {c a : ℕ} {S W : Finset ℕ} (hc : Odd c) (ha : 0<a)
    (full : Completed c a S) (ws : W⊆S)
    (anti : ∀ p∈W, ∀ q∈W, SupportPath S p q → p=q)
    (collides : ∀ p∈W, CollidingFork p) : W.card ≤ c.primeFactorsList.length := by
  classical
  let A := S.filter (fun z => ∃ w∈W, SupportPath S w z)
  let U := S \ A
  have aS : A⊆S := Finset.filter_subset _ _
  have wA : W⊆A := fun _ hp => Finset.mem_filter.mpr ⟨ws hp,_,hp,.refl⟩
  have pr := primes_gt_two ha full
  have outside : ∀ q ∈ U∪W, ∀ p∈A, ¬ q∣p+1 := by
    intro q hq p hp dv
    obtain ⟨pS,w,hw,path⟩ := Finset.mem_filter.mp hp
    have qS : q∈S := (Finset.mem_union.mp hq).elim (fun h => (Finset.mem_sdiff.mp h).1) (fun h => ws h)
    have path' := path.tail (show q∈S ∧ q∣p+1 from ⟨qS,dv⟩)
    rcases Finset.mem_union.mp hq with qU|qW
    · exact (Finset.mem_sdiff.mp qU).2 (Finset.mem_filter.mpr ⟨qS,w,hw,path'⟩)
    · have same := anti w hw q qW path'
      have le := (along_le pr (ws hw) path).2
      have lt := smaller_child (pr p pS).1 (pr p pS).2 (pr q qS).1 (pr q qS).2 dv
      omega
  let F := (2^a+1)*coreSum c
  have fullBal : F*shifts S = (2^(a+1)*c)*supportProd S := exact_balance hc ha full
  have dUA : Disjoint U A := Finset.sdiff_disjoint
  have uA : U∪A=S := Finset.sdiff_union_of_subset aS
  have dUW : Disjoint U W := Finset.disjoint_of_subset_right wA dUA
  have supplies (q : ℕ) (hq : q∈U∪W) : q∣F*shifts U := by
    have qs : q∈S := (Finset.mem_union.mp hq).elim (fun hh => (Finset.mem_sdiff.mp hh).1) (fun hh => ws hh)
    have divide := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) qs) (2^(a+1)*c)
    rw [←fullBal,show shifts S=shifts U*shifts A by
      unfold shifts; rw [←uA,Finset.prod_union dUA]] at divide
    rw [←Nat.mul_assoc] at divide
    exact ((pr q qs).1.dvd_mul.mp divide).resolve_right (fun d => by
      obtain ⟨p,hp,v⟩ := ((pr q qs).1.prime.dvd_finsetProd_iff _).mp d
      exact outside q hq p hp v)
  have primeUW (q : ℕ) (hq : q ∈ U∪W) := (pr q ((Finset.mem_union.mp hq).elim
    (fun hu => (Finset.mem_sdiff.mp hu).1) (fun hw => ws hw))).1
  have supply : (∏ q∈U∪W,q) ∣ F*shifts U := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primeUW p hp) (primeUW q hq)).mpr ne)
    · exact supplies
  rw [Finset.prod_union dUW] at supply
  obtain ⟨H,eq⟩ := supply
  have uPos : 0<supportProd U := Finset.prod_pos (fun r h => (pr r (Finset.mem_sdiff.mp h).1).1.pos)
  have wPos : 0<supportProd W := Finset.prod_pos (fun r h => (pr r (ws h)).1.pos)
  have cut : (supportProd W*H)*shifts A=(2^(a+1)*c)*supportProd A := by
    apply Nat.eq_of_mul_eq_mul_left uPos
    have hsum : shifts S=shifts U*shifts A := by unfold shifts; rw [←uA,Finset.prod_union dUA]
    have idsum : supportProd S=supportProd U*supportProd A := by unfold supportProd; rw [←uA,Finset.prod_union dUA]
    rw [hsum,idsum,←Nat.mul_assoc F,eq] at fullBal
    linear_combination fullBal
  have paid := charged_fork_roots (W:=W) hc wPos (fun r hr => pr r (aS hr)) cut
    (fun p hp => ⟨(pr p (ws hp)).1,(pr p (ws hp)).2,Finset.dvd_prod_of_mem (fun q : ℕ => q) hp,collides p hp⟩)
  have gpos := Nat.gcd_pos_of_pos_left H hc.pos
  have gc := Nat.mul_div_cancel' (Nat.gcd_dvd_left c H)
  have qpos : 0<c/c.gcd H := Nat.div_pos (Nat.le_of_dvd hc.pos (Nat.gcd_dvd_left c H)) gpos
  have adj := length_mul gpos.ne' qpos.ne'
  rw [gc] at adj
  omega

end MinimalSeed

namespace MinimalSeed
open Finset OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

private abbrev RealEdge (S : Finset ℕ) (x y : ℕ) : Prop := x∈S ∧ y∈S ∧ y ∣ 1+x

private theorem support_path_real {S : Finset ℕ} {p q : ℕ} (hp : p∈S) (path : SupportPath S p q) :
    q ∈ S ∧ Relation.ReflTransGen (RealEdge S) p q := by
  induction path with
  | refl => exact ⟨hp,.refl⟩
  | @tail x y _ edge ih =>
    exact ⟨edge.1,ih.2.tail ⟨ih.1,edge.1,by simpa only [Nat.add_comm 1] using edge.2⟩⟩

/-- In the edge antichains of the existing high-fork target R2.H2.R3.H1.R1.H2.R2.H1,
the subfamily whose smaller child itself contains a (possibly deep) collision has
cardinality at most Ω(c). The statement works for *any* support edges. -/
theorem colliding_marked_edges {c a : ℕ} {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (hc : Odd c) (ha : 0<a) (full : Completed c a S)
    (marks : ∀ e∈A, e.1∈S ∧ e.2∈S ∧ e.2 ∣ 1+e.1)
    (anti : ∀ e∈A, ∀ f∈A, e≠f →
      ¬Relation.ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y ∣ 1+x) e.2 f.1)
    (bad : ∀ e∈A, CollidingFork e.2) : A.card ≤ c.primeFactorsList.length := by
  classical
  let W := A.image Prod.snd
  have lo (r : ℕ) (hr : r∈S) := (primes_gt_two ha full r hr).2
  have bn : 2^a*c≠0 := mul_ne_zero (by positivity) hc.pos.ne'
  have unique := @unique_parent (2^a*c) _ S bn lo full.1 full.2
  have inj : Set.InjOn Prod.snd (↑A : Set (ℕ×ℕ)) := by
    intro e he f hf eq
    have ep := marks e he
    have fp := marks f hf
    apply Prod.ext _ eq
    exact unique ep.2.1 ep.1 fp.1 ep.2.2 (eq ▸ fp.2.2)
  have wS : W⊆S := by
    rintro r hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    exact (marks e he).2.1
  have collision (r : ℕ) (hr : r∈W) : CollidingFork r := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    exact bad e he
  have antiW (p : ℕ) (hp : p∈W) (q : ℕ) (hq : q∈W) (path : SupportPath S p q) : p=q := by
    by_contra ne
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
    have em := marks e he
    have fm := marks f hf
    have path' := (support_path_real em.2.1 path).2
    rcases path'.cases_tail with rev|⟨z,head,edge⟩
    · exact ne rev.symm
    · have zp : z=f.1 := unique fm.2.1 edge.1 fm.1 edge.2.2 fm.2.2
      exact anti e he f hf (fun eq => ne (congrArg Prod.snd eq)) (zp ▸ head)
  have bound := colliding_fork_antichain hc ha full wS antiW collision
  rw [show W.card=A.card from Finset.card_image_of_injOn inj] at bound
  exact bound

end MinimalSeed

namespace MinimalSeed
open Finset OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

private theorem collision_ancestor {p q : ℕ} (ancestor : Descends p q) :
    CollidingFork q → CollidingFork p := by
  rintro ⟨x,u,v,r,path,rest⟩
  exact ⟨x,u,v,r,ancestor.trans path,rest⟩

private theorem descends_of_support {S : Finset ℕ} {p q : ℕ} (pr : ∀ r∈S, r.Prime ∧ 2<r)
    (path : SupportPath S p q) : Descends p q := by
  induction path with
  | refl => exact .refl
  | @tail x y _ edge ih => exact ih.tail ⟨(pr y edge.1).1,(pr y edge.1).2,edge.2⟩

open scoped Classical in
/-- Globally, including nested forks, smaller children with a collision in their
descent and a larger sibling also containing a collision consume at most Ω(c).
The unused portion of the budget also pays for every collision-bearing vertex
whose support parents are all collision-free. -/
theorem global_colliding_siblings {c a : ℕ} {S : Finset ℕ} {A : Finset (ℕ×ℕ)}
    (hc : Odd c) (ha : 0<a) (full : Completed c a S)
    (marks : ∀ e∈A, e.1∈S ∧ e.2∈S ∧ e.2 ∣ 1+e.1 ∧ CollidingFork e.2 ∧
      ∃ s∈S, s ∣ 1+e.1 ∧ e.2<s ∧ CollidingFork s) :
    A.card + ((S.filter CollidingFork).filter (fun r => ¬∃ p∈S, r ∣ 1+p)).card ≤
      c.primeFactorsList.length := by
  classical
  let B := S.filter CollidingFork
  let kids := fun p : ℕ => B.filter (fun r => r ∣ 1+p)
  let smaller := fun p : ℕ => (kids p).filter (fun r => ∃ s ∈ kids p, r<s)
  let live := B.filter (fun p => (kids p).card≠0)
  let leaf := B.filter (fun p => (kids p).card=0)
  let roots := B.filter (fun r => ¬∃ p∈S, r ∣ 1+p)
  have all := primes_gt_two ha full
  have lo (r : ℕ) (hr : r∈S) := (all r hr).2
  have bS : B⊆S := Finset.filter_subset _ _
  have source (x y : ℕ) (hy : y∈S) (dvd : y ∣ 1+x) (bad : CollidingFork y) : CollidingFork x :=
    collision_ancestor (Relation.ReflTransGen.single
      ⟨(all y hy).1,(all y hy).2,by simpa only [Nat.add_comm 1] using dvd⟩) bad
  have leafB : leaf ⊆ B := Finset.filter_subset _ _
  have incomparable (p : ℕ) (hp : p∈leaf) (q : ℕ) (hq : q∈leaf)
      (path : SupportPath S p q) : p=q := by
    rcases path.cases_head with same|⟨z,first,rest⟩
    · exact same
    · have zbad := collision_ancestor (descends_of_support all rest) (Finset.mem_filter.mp (leafB hq)).2
      have zk : z∈kids p := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨first.1,zbad⟩,
        by simpa only [Nat.add_comm 1] using first.2⟩
      have pos := Finset.card_pos.mpr ⟨z,zk⟩
      have zero : (kids p).card=0 := (Finset.mem_filter.mp hp).2
      omega
  have terminal := colliding_fork_antichain hc ha full (leafB.trans bS) incomparable
    (fun r hr => (Finset.mem_filter.mp (leafB hr)).2)
  have dis : (B : Set ℕ).PairwiseDisjoint kids := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro r hr hs
    obtain ⟨rb,rp⟩ := Finset.mem_filter.mp hr
    obtain ⟨_,rq⟩ := Finset.mem_filter.mp hs
    exact ne (unique_parent (mul_ne_zero (by positivity : 2^a≠0) hc.pos.ne')
      (S:=S) lo full.1 full.2 (bS rb) (bS hp) (bS hq) rp rq)
  have covered : B.biUnion kids ⊆ B \ roots := by
    intro r hr
    obtain ⟨p,hp,hp'⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨rb,rp⟩ := Finset.mem_filter.mp hp'
    exact Finset.mem_sdiff.mpr ⟨rb,fun h => (Finset.mem_filter.mp h).2 ⟨p,bS hp,rp⟩⟩
  have rootB : roots⊆B := Finset.filter_subset _ _
  have edges : (∑ p∈B,(kids p).card) + roots.card ≤ B.card := by
    rw [←Finset.card_biUnion dis]
    have size := Finset.card_le_card covered
    have total := Finset.card_sdiff_add_card_eq_card rootB
    omega
  have choose : A ⊆ B.biUnion (fun p => (smaller p).image (Prod.mk p)) := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨pS,qS,qd,qbad,s,sS,sd,qs,sbad⟩ := marks (p,q) hpq
    have pk : p∈B := Finset.mem_filter.mpr ⟨pS,source p q qS qd qbad⟩
    have qk : q∈kids p := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨qS,qbad⟩,qd⟩
    have sk : s∈kids p := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sS,sbad⟩,sd⟩
    exact Finset.mem_biUnion.mpr ⟨p,pk,Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr
      ⟨qk,s,sk,qs⟩,rfl⟩⟩
  have number := Finset.card_le_card choose
  rw [fibre_card] at number
  have leftover : (∑ p∈B,(smaller p).card) + live.card = ∑ p∈B,(kids p).card := by
    have nz : live.card = ∑ p∈B, if (kids p).card≠0 then 1 else 0 := by
      rw [←Finset.sum_filter]
      simp [live]
    rw [nz,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have csm : (smaller p).card=(kids p).card-1 := lesser_card (kids p)
    by_cases zero : (kids p).card=0 <;> simp [csm,zero] <;> omega
  have partition : live.card + leaf.card = B.card := by
    simpa [live,leaf] using Finset.card_filter_add_card_filter_not
      (s:=B) (p:=fun p => (kids p).card≠0)
  change A.card+roots.card≤c.primeFactorsList.length
  omega

end MinimalSeed

namespace MinimalSeed
open Finset

set_option maxRecDepth 8000 in
/-- Two genuine, mutually disjoint dyadic binary forks occur as prime factors
of the same binary seed for every odd multiple of 11433. This is a local
ledger, with no global unitary-perfect existence assumption or assertion. -/
theorem two_clean_binary_seed_forks {t : ℕ} (ot : Odd t) :
    619*1777 ∣ (2:ℕ)^(11433*t)+1 ∧
    Nat.Prime 619 ∧ Nat.Prime 1777 ∧ 619+1=2^2*(5*31) ∧ 1777+1=2*(7*127) ∧
    (let S : Finset ℕ := {3,5,7,31,127,619,1777}
     (619*1777)*(∏ p∈S,(p+1)) = 2^21*(∏ p∈S,p)) ∧
    ¬CollidingFork 619 ∧ ¬CollidingFork 1777 ∧
    ¬∃ r : ℕ, Descends 619 r ∧ Descends 1777 r := by
  classical
  let S : Finset ℕ := {3,5,7,31,127,619,1777}
  have pr : ∀ p∈S, p.Prime ∧ 2<p := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> constructor <;> norm_num1
  have arithmetic : (619*1777)*shifts S=2^21*supportProd S := by
    norm_num [shifts,supportProd,S,Finset.prod_insert]
  have ledger : Dyadic (619*1777) 1 S := ⟨21,by simpa only [mul_one] using arithmetic⟩
  have pp : Nat.Prime 619 := by norm_num1
  have qp : Nat.Prime 1777 := by norm_num1
  have first : (619:ℕ)∣619*1777 := dvd_mul_right .. 
  have second : (1777:ℕ)∣619*1777 := dvd_mul_left .. 
  have pd := (by decide : 619 ∣ (2:ℕ)^309+1).trans
    (divided_seed (by decide : Odd 37) (by decide : 11433=309*37))
  have qd := (by decide : 1777 ∣ (2:ℕ)^37+1).trans
    (divided_seed (by decide : Odd 309) (by decide : 11433=37*309))
  have product := ((Nat.coprime_primes pp qp).mpr (by decide)).mul_dvd_of_dvd_of_dvd pd qd
  refine ⟨product.trans (divided_seed ot rfl),
    pp,qp,by decide,by decide,arithmetic,
    pure_root_no_collision pr ledger pp (by decide) first,
    pure_root_no_collision pr ledger qp (by decide) second,?_⟩
  rintro ⟨r,pathP,pathQ⟩
  exact distinct_trees pr ledger pp (by decide) first qp (by decide) second (by decide) pathP pathQ

end MinimalSeed

#print axioms MinimalSeed.two_clean_binary_seed_forks
