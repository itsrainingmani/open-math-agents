import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4

/-! Same-order source allocation for unitary-perfect completions. -/
namespace LocalizedFiber
open Finset ArithmeticFunction
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/- Descending allocation is due to drdedge's merged LeafArithmetic.partition_source.
The required parent imports a different branch of the reduction tree. -/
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

/-- Discard a source prime precisely when its part of the payout has an odd
divisor or its disjoint part of the support contains a forbidden vertex. -/
theorem clean_packet (R U Z : Finset ℕ) {M : ℕ} (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p)
    (bal : (∏ p∈R,p)*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    ∃ G ⊆ R, ∃ T ⊆ U, Disjoint T Z ∧ ∃ k : ℕ,
      (∏ p∈G,p)*(∏ p∈T,(p+1))=2^k*(∏ p∈T,p) ∧
      R.card ≤ G.card + cardFactors (ordCompl[2] M) + (U∩Z).card := by
  classical
  induction R using Finset.induction_on generalizing U M with
  | empty => exact ⟨∅,by simp,∅,by simp,by simp,0,by simp,by simp⟩
  | @insert p R out ih =>
    rw [prod_insert out] at bal
    obtain ⟨L,V,dis,un,C,D,cd,left,right⟩ := split_two_sources U p (∏ q∈R,q) M pr bal
    have lsub : L ⊆ U := un ▸ subset_union_left
    have vsub : V ⊆ U := un ▸ subset_union_right
    have pos : 0<C*D := cd ▸ mp
    have cp : 0<C := Nat.pos_of_mul_pos_right pos
    have dp : 0<D := Nat.pos_of_mul_pos_left pos
    obtain ⟨G,gr,T,tv,tz,k,eq,bd⟩ := ih V dp (fun q h => pr q (vsub h)) right
    have cost : cardFactors (ordCompl[2] M) =
        cardFactors (ordCompl[2] C) + cardFactors (ordCompl[2] D) := by
      rw [←cd,Nat.ordCompl_mul,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne'
        (Nat.ordCompl_pos 2 dp.ne').ne']
    have cover : (U∩Z).card = (L∩Z).card + (V∩Z).card := by
      rw [←un,Finset.union_inter_distrib_right,Finset.card_union_of_disjoint]
      exact dis.mono Finset.inter_subset_left Finset.inter_subset_left
    have pg : p∉G := fun h => out (gr h)
    by_cases clean : ordCompl[2] C = 1 ∧ Disjoint L Z
    · have pure : C=2^C.factorization 2 := by
        simpa [clean.1] using (Nat.ordProj_mul_ordCompl_eq_self C 2).symm
      rw [pure] at left
      have dt := Finset.disjoint_of_subset_right tv dis
      refine ⟨insert p G,Finset.insert_subset_insert _ gr,L∪T,un ▸ union_subset_union (by rfl) tv,
        Finset.disjoint_union_left.mpr ⟨clean.2,tz⟩,C.factorization 2+k,?_,?_⟩
      · rw [prod_insert pg,prod_union dt,prod_union dt,pow_add]
        linear_combination ((∏ q∈G,q)*(∏ q∈T,(q+1)))*left +
          (2^C.factorization 2*(∏ q∈L,q))*eq
      · rw [card_insert_of_notMem out,card_insert_of_notMem pg]; omega
    · have pay : 0<cardFactors (ordCompl[2] C) + (L∩Z).card := by
        by_contra! zero
        apply clean
        refine ⟨(cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega)).resolve_left
          (Nat.ordCompl_pos 2 cp.ne').ne',?_⟩
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
      exact ⟨G,gr.trans (subset_insert _ _),T,tv.trans vsub,tz,k,eq,by rw [card_insert_of_notMem out]; omega⟩

theorem shifts_two {F M : ℕ} {U : Finset ℕ} (fp : 0<F) (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p)
    (bal : F*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    (∑ p∈U,(p+1).factorization 2) ≤ M.factorization 2 := by
  have pu := Finset.prod_pos (f:=fun p : ℕ => p) (fun p h => (pr p h).1.pos)
  have oddp : Odd (∏ p∈U,p) := U.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun p h => (pr p h).1.odd_of_ne_two (pr p h).2.ne')
  have z : (∏ p∈U,p).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd oddp.not_two_dvd_nat
  have eq := congrArg (fun x : ℕ => x.factorization 2) bal
  simp only [Nat.factorization_mul fp.ne' (Finset.prod_pos (fun p (_ : p∈U) => Nat.succ_pos p)).ne',
    Nat.factorization_mul mp.ne' pu.ne', Finsupp.add_apply, z, Nat.add_zero,
    Nat.factorization_prod (fun p (_ : p∈U) => (Nat.succ_pos p).ne'), Finsupp.finsetSum_apply] at eq
  change F.factorization 2 + (∑ p∈U,(p+1).factorization 2) = M.factorization 2 at eq
  omega

/-- The two-adic spend is local to the source factor and to its odd payout.
In particular its upper bound is independent of the exponent of the full seed. -/
theorem local_price {F M : ℕ} {U : Finset ℕ} (fp : 0<F) (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p) (cap : (∏ p∈U,(p+1)) < 2*(∏ p∈U,p))
    (bal : F*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    M < 2*F ∧ (∑ p∈U,(p+1).factorization 2) ≤ Nat.clog 2 F := by
  have pay : M < 2*F := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏ p∈U,p)
    rw [←bal]
    simpa [Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left cap fp
  have div := Nat.ordProj_dvd M 2
  have bd := Nat.le_of_dvd mp div
  change 2^M.factorization 2 ≤ M at bd
  have ceil := Nat.le_pow_clog (by decide : 1<2) F
  have small : M.factorization 2 ≤ Nat.clog 2 F := by
    by_contra! h
    have he := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show Nat.clog 2 F+1≤M.factorization 2 by omega)
    rw [pow_succ] at he
    omega
  exact ⟨pay,(shifts_two fp mp pr bal).trans small⟩

/-- A uniform bound for the vertices consuming at least a fixed fraction of
the localized binary budget. -/
theorem expensive_card (U : Finset ℕ) (v : ℕ → ℕ) {B D : ℕ}
    (pos : 0<D) (budget : (∑ q∈U,v q)≤D) :
    (U.filter (fun q => D ≤ (B+1)*v q)).card ≤ B+1 := by
  let T := U.filter (fun q => D ≤ (B+1)*v q)
  have mass : T.card*D ≤ (B+1)*D := calc
    T.card*D = ∑ _ ∈ T,D := by simp
    _ ≤ ∑ q∈T,(B+1)*v q := Finset.sum_le_sum (fun _ h => (mem_filter.mp h).2)
    _ = (B+1)*∑ q∈T,v q := (Finset.mul_sum ..).symm
    _ ≤ (B+1)*D := Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset
      (Finset.filter_subset _ _)).trans budget)
  exact Nat.le_of_mul_le_mul_right mass pos
/-- Extract a dyadic subpacket, excluding both small primes and large
two-adic shifts everywhere below the retained roots. -/
theorem packet_window {R S : Finset ℕ} {M K D : ℕ} (B : ℕ) (mp : 0<M) (dp : 0<D)
    (pr : ∀ p∈S, p.Prime ∧ 2<p) (roots : ∀ p∈R, p.Prime)
    (bound : (∏ p∈R,p) ≤ 2^D)
    (cap : (∏ p∈S,(p+1)) < 2*(∏ p∈S,p))
    (bal : (∏ p∈R,p)*K*(∏ p∈S,(p+1))=M*(∏ p∈S,p)) :
    ∃ G ⊆ R, ∃ T ⊆ S,
      (∀ q∈T, B<q ∧ (B+1)*(q+1).factorization 2 < D) ∧
      (∏ p∈G,p)*(∏ q∈T,(q+1))=2^(Nat.clog 2 (∏ p∈G,p))*(∏ q∈T,q) ∧
      R.card ≤ G.card + cardFactors (ordCompl[2] M) + 2*(B+1) := by
  classical
  let Q := ∏ p∈R,p
  have qp : 0<Q := Finset.prod_pos (fun p h => (roots p h).pos)
  obtain ⟨U,V,_,uv,C,E,ce,left,_⟩ := split_two_sources S Q K M pr bal
  have us : U⊆S := uv ▸ subset_union_left
  have pu (q : ℕ) (h : q∈U) := pr q (us h)
  have pos : 0<C*E := ce ▸ mp
  have cp : 0<C := Nat.pos_of_mul_pos_right pos
  have ep : 0<E := Nat.pos_of_mul_pos_left pos
  have cu := cap_subset us cap
  have budget := (local_price qp cp pu cu left).2.trans
    ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr bound)
  let small := U.filter (fun q => q≤B)
  let high := U.filter (fun q : ℕ => D≤(B+1)*(q+1).factorization 2)
  have ch : high.card ≤ B+1 := expensive_card U (fun q : ℕ => (q+1).factorization 2) dp budget
  have cs : small.card ≤ B+1 := by
    calc small.card ≤ (range (B+1)).card := Finset.card_le_card (fun q h =>
          Finset.mem_range.mpr (by have := (mem_filter.mp h).2; change q≤B at this; omega))
         _ = B+1 := Finset.card_range _
  let Z := small ∪ high
  have cz : (U∩Z).card ≤ 2*(B+1) := by
    have lo := Finset.card_le_card (show U∩Z ⊆ Z from inter_subset_right)
    have hi := Finset.card_union_le small high
    change Z.card ≤ small.card+high.card at hi
    omega
  obtain ⟨G,gr,T,tu,tz,k,pay,bd⟩ := clean_packet R U Z cp pu left
  have gt : 0 < ∏ p∈G,p := Finset.prod_pos (fun p h => (roots p (gr h)).pos)
  have tt : 0 < ∏ q∈T,q := Finset.prod_pos (fun q h => (pu q (tu h)).1.pos)
  have hi := (local_price gt (Nat.two_pow_pos k) (fun q h => pu q (tu h))
    (cap_subset tu cu) pay).1
  have low : (∏ p∈G,p) ≤ 2^k := by
    apply Nat.le_of_mul_le_mul_right _ tt
    rw [←pay]
    exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun q _ => Nat.le_succ q))
  have ceil := Nat.le_pow_clog (by decide : 1<2) (∏ p∈G,p)
  have he : k=Nat.clog 2 (∏ p∈G,p) := by
    have lo := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr low
    by_contra ne
    have strict := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show Nat.clog 2 (∏ p∈G,p)+1≤k by omega)
    rw [pow_succ] at strict
    omega
  have cost : cardFactors (ordCompl[2] C) ≤ cardFactors (ordCompl[2] M) := by
    rw [←ce,Nat.ordCompl_mul,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne'
      (Nat.ordCompl_pos 2 ep.ne').ne']
    omega
  refine ⟨G,gr,T,tu.trans us,?_,he ▸ pay,by omega⟩
  intro q h
  have nz := Finset.disjoint_left.mp tz h
  constructor
  · by_contra! sm; exact nz (Finset.mem_union_left high (mem_filter.mpr ⟨tu h,sm⟩))
  · by_contra! big; exact nz (Finset.mem_union_right small (mem_filter.mpr ⟨tu h,big⟩))

theorem layer_source {c a o : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hs : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (ord : o∈(2*a).divisors \ a.divisors) :
    let R := S.filter (fun p => orderOf (2:ZMod p)=o)
    let Q := ∏ p∈R,p
    (∀ p∈S,p.Prime ∧ 2<p) ∧ Q≤2^(o/2+1) ∧
      (∏ p∈S,(p+1)) < 2*(∏ p∈S,p) ∧
      ∃ K : ℕ, Q*K*(∏ p∈S,(p+1))=(2*(2^a*c))*(∏ p∈S,p) := by
  classical
  dsimp only
  let R := S.filter (fun p => orderOf (2:ZMod p)=o)
  let Q := ∏ p∈R,p
  let C := ∏ p∈c.primeFactors,(1+p^c.factorization p)
  have pr (p : ℕ) (h : p∈S) : p.Prime ∧ 2<p := by
    have no : p≠2 := by
      rintro rfl
      exact (hs _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    exact ⟨(hs p h).1,lt_of_le_of_ne (hs p h).1.two_le no.symm⟩
  have pro (p : ℕ) (h : p∈R) := (pr p (mem_filter.mp h).1).1
  obtain ⟨om,on⟩ := mem_sdiff.mp ord
  have odv := (Nat.mem_divisors.mp om).1
  have eveno : 2∣o := by
    by_contra no
    exact on (Nat.mem_divisors.mpr ⟨(Nat.coprime_two_right.mpr
      (Nat.not_even_iff_odd.mp (fun e => no (even_iff_two_dvd.mp e)))).dvd_of_dvd_mul_left odv,ha.ne'⟩)
  have eqo : o=2*(o/2) := (Nat.mul_div_cancel' eveno).symm
  have opos := Nat.pos_of_mem_divisors om
  have dp : 0<o/2 := by omega
  have divides (n : ℕ) (pos : 0<n) (all : ∀ p∈R,p∣n) : Q∣n := by
    exact (Finset.prod_dvd_prod_of_subset R n.primeFactors _ (fun p h =>
      Nat.mem_primeFactors.mpr ⟨pro p h,all p h,pos.ne'⟩)).trans (Nat.prod_primeFactors_dvd _)
  have source : Q∣2^a+1 := divides _ (by positivity) (fun p h =>
    SeedPartition.seed_of_layer (pro p h) ((mem_filter.mp h).2 ▸ ord))
  have localDiv : Q∣2^(o/2)+1 := divides _ (by positivity) (fun p h =>
    (SeedFiber.same_order dp (pro p h) (pr p (mem_filter.mp h).1).2.ne'
      ((mem_filter.mp h).2.trans eqo)).1)
  have bound : Q ≤ 2^(o/2+1) := by
    have le := Nat.le_of_dvd (by positivity : 0<2^(o/2)+1) localDiv
    rw [pow_succ]; have := Nat.two_pow_pos (o/2); omega
  have cle : c≤C := (Nat.prod_factorization_pow_eq_self hc.pos.ne').symm ▸
    (Finset.prod_le_prod' (fun p (_ : p∈c.primeFactors) => by omega :
      ∀ p∈c.primeFactors, p^c.factorization p ≤ 1+p^c.factorization p))
  rw [sigma_power_two_times ha hc] at bal
  have orig : (2^a+1)*C*(∏ p∈S,(p+1))=(2*(2^a*c))*(∏ p∈S,p) := by
    simpa only [C,Nat.add_comm 1] using bal
  have cap : (∏ p∈S,(p+1))<2*(∏ p∈S,p) := by
    have less : 2^a*c<(2^a+1)*C :=
      (by nlinarith only [hc.pos] : 2^a*c<(2^a+1)*c).trans_le (Nat.mul_le_mul_left _ cle)
    have pos := Finset.prod_pos (f:=fun q : ℕ => q) (fun q h => (pr q h).1.pos)
    by_contra! bad
    have one := Nat.mul_le_mul_left ((2^a+1)*C) bad
    have two := Nat.mul_lt_mul_of_pos_right less (show 0<2*(∏ q∈S,q) by positivity)
    nlinarith only [orig,one,two]
  obtain ⟨K,eqk⟩ := source
  have all : Q*(K*C)*(∏ p∈S,(p+1))=(2*(2^a*c))*(∏ p∈S,p) := by
    rw [←Nat.mul_assoc Q K C,←eqk]; exact orig
  exact ⟨pr,bound,cap,K*C,all⟩

theorem layer_window {c a o : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hs : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (ord : o∈(2*a).divisors \ a.divisors) (B : ℕ) :
    let R := S.filter (fun p => orderOf (2:ZMod p)=o)
    ∃ G ⊆ R, ∃ T ⊆ S,
      (∀ q∈T, B<q ∧ (B+1)*(q+1).factorization 2 < o/2+1) ∧
      (∏ p∈G,p)*(∏ q∈T,(q+1))=2^(Nat.clog 2 (∏ p∈G,p))*(∏ q∈T,q) ∧
      R.card ≤ G.card + cardFactors c + 2*(B+1) := by
  classical
  obtain ⟨pr,bound,cap,K,all⟩ := layer_source ha hc hs bal ord
  let R := S.filter (fun p => orderOf (2:ZMod p)=o)
  have pro (p : ℕ) (h : p∈R) := (pr p (mem_filter.mp h).1).1
  have result := packet_window B (by have := hc.pos; positivity : 0<2*(2^a*c))
    (Nat.succ_pos (o/2)) pr pro bound cap all
  rw [show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ];ring,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr hc.not_two_dvd_nat)] at result
  exact result

end LocalizedFiber
#print axioms LocalizedFiber.layer_window
#print axioms LocalizedFiber.local_price
