import SameOrderWindow
/-! Sharp square packing in an exact order class. -/
namespace LocalizedFiber
open Finset ArithmeticFunction
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R4
/-- Any nonempty set of n different primes has sum at least n²+1. -/
theorem prime_sum_square {E : Finset ℕ} (ps : ∀ q∈E, q.Prime) :
    E.Nonempty → E.card^2+1 ≤ ∑ q∈E,q := by
  classical
  induction E using Finset.strongInduction with
  | H E ih =>
    intro ne
    let m := E.max' ne
    have hm : m∈E := E.max'_mem _
    have pm := ps m hm
    have encode (q : ℕ) (hq : q∈E) : q=2 ∨ ∃ k, q=2*k+1 ∧ 0<k := by
      by_cases h : q=2
      · exact Or.inl h
      · obtain ⟨v,hv⟩ := (ps q hq).odd_of_ne_two h
        exact Or.inr ⟨v,hv,by have := (ps q hq).two_le; omega⟩
    have packed : E.card ≤ (m+1)/2 := by
      rw [←Finset.card_range ((m+1)/2)]
      apply Finset.card_le_card_of_injOn (fun q : ℕ => (q-1)/2)
      · intro q h
        have mx := E.le_max' q h
        change q≤ m at mx
        apply Finset.mem_range.mpr
        change (q-1)/2 < (m+1)/2
        rcases encode q h with h|⟨k,hk,_⟩ <;> omega
      · intro q h r g eq
        change (q-1)/2=(r-1)/2 at eq
        rcases encode q h with h|⟨k,h,_⟩ <;> rcases encode r g with g|⟨v,g,_⟩ <;> omega
    let W := E.erase m
    have count : W.card+1=E.card := Finset.card_erase_add_one hm
    have sum : (∑ q∈W,q)+m=∑ q∈E,q := Finset.sum_erase_add _ _ hm
    by_cases some : W.Nonempty
    · have prior := ih W (erase_ssubset hm) (fun q h => ps q (mem_of_mem_erase h)) some
      have lift : 2*W.card+1≤ m := by omega
      rw [←count,←sum,pow_two] at ⊢
      nlinarith [prior,lift]
    · have empty := not_nonempty_iff_eq_empty.mp some
      rw [empty] at count sum
      simp only [card_empty,zero_add,sum_empty] at count sum
      rw [←count,←sum]
      simpa using pm.two_le

/-- In one allocated component the number of source primes is paid for by
the odd payout and the Mersenne leaves. This requires no global exponent. -/
theorem local_leaves {R U : Finset ℕ} {M : ℕ} (mp : 0<M)
    (pr : ∀ p∈U, p.Prime ∧ 2<p) (rr : ∀ p∈R, p.Prime ∧ 2<p)
    (bal : (∏ p∈R,p)*(∏ p∈U,(p+1))=M*(∏ p∈U,p)) :
    R.card ≤ cardFactors (ordCompl[2] M) + (U.filter (fun p => ordCompl[2] (p+1)=1)).card := by
  classical
  have oddSet (T : Finset ℕ) (ts : ∀ p∈T,p.Prime ∧ 2<p) :
      ordCompl[2] (∏ p∈T,p) = ∏ p∈T,p := by
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    right
    exact (T.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
      (fun p h => (ts p h).1.odd_of_ne_two (ts p h).2.ne')).not_two_dvd_nat
  have count (T : Finset ℕ) (ts : ∀ p∈T,p.Prime ∧ 2<p) :
      cardFactors (∏ p∈T,p)=T.card := by
    rw [SeedLayers.omega_finset_prod T (fun p => p) (fun _ h => (ts _ h).1.ne_zero)]
    rw [Finset.sum_congr rfl (fun p hp => cardFactors_apply_prime (ts p hp).1)]
    simp
  have hrp := Finset.prod_pos (f:=fun p : ℕ => p) (fun p h => (rr p h).1.pos)
  have hup := Finset.prod_pos (f:=fun p : ℕ => p) (fun p h => (pr p h).1.pos)
  have nz (p : ℕ) := (Nat.ordCompl_pos 2 (Nat.succ_pos p).ne').ne'
  have oddEq := congrArg (fun n : ℕ => ordCompl[2] n) bal
  simp only [Nat.ordCompl_mul,oddSet R rr,oddSet U pr] at oddEq
  have dist (A : Finset ℕ) : ordCompl[2] (∏ p∈A,(p+1)) = ∏ p∈A,ordCompl[2] (p+1) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert x T hx ih => rw [prod_insert hx,prod_insert hx,Nat.ordCompl_mul,ih]
  rw [dist] at oddEq
  have eq := congrArg cardFactors oddEq
  rw [cardFactors_mul hrp.ne' (prod_ne_zero_iff.mpr (fun p _ => nz p)),
    cardFactors_mul (Nat.ordCompl_pos 2 mp.ne').ne' hup.ne',count R rr,count U pr,
    SeedLayers.omega_finset_prod U _ (fun p _ => nz p)] at eq
  have lo : U.card ≤ (U.filter (fun p => ordCompl[2] (p+1)=1)).card +
      ∑ p∈U,cardFactors (ordCompl[2] (p+1)) := by
    rw [Finset.card_filter,←Finset.sum_add_distrib]
    calc U.card = ∑ _ ∈ U,1 := by simp
         _ ≤ _ := Finset.sum_le_sum (fun p h => by
              by_cases one : ordCompl[2] (p+1)=1
              · simp [one]
              · simp only [one,if_false,zero_add]
                exact Nat.one_le_iff_ne_zero.mpr (fun z =>
                  (cardFactors_eq_zero_iff_eq_zero_or_one.mp z).elim (nz p) one))
  change R.card + (∑ p∈U,cardFactors (ordCompl[2] (p+1))) = cardFactors (ordCompl[2] M)+U.card at eq
  omega

/-- Measure the Mersenne terminals by their distinct prime exponents. -/
theorem square_terminal_price {U : Finset ℕ} {N : ℕ}
    (pr : ∀ p∈U,p.Prime) (cap : (∑ q∈U,(q+1).factorization 2)≤N) :
    let L := U.filter (fun p => ordCompl[2] (p+1)=1)
    L.Nonempty → L.card^2+1≤N := by
  classical
  let L := U.filter (fun p => ordCompl[2] (p+1)=1)
  let v := fun p : ℕ => (p+1).factorization 2
  have shape (p : ℕ) (h : p∈L) : 2^(v p) = p+1 := by
    simpa [v,(mem_filter.mp h).2] using Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have inj : Set.InjOn v L := by
    intro p h q g eq
    have a := shape p h
    rw [eq,shape q g] at a; omega
  have prime (x : ℕ) (h : x∈L.image v) : x.Prime := by
    obtain ⟨p,hm,rfl⟩ := mem_image.mp h
    apply Nat.Prime.of_mersenne
    have id : mersenne (v p) = p := by unfold mersenne; rw [shape p hm]; omega
    rw [id]; exact pr p (mem_filter.mp hm).1
  change L.Nonempty → L.card^2+1≤N
  intro ne
  have lower := prime_sum_square prime (ne.image v)
  rw [Finset.card_image_of_injOn inj,Finset.sum_image inj] at lower
  exact lower.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans cap)
/-- The budget is the ceiling binary logarithm of the *product of the roots
in the selected layer*. The final bound involves the half-order, even for
an imprimitive layer of an arbitrarily larger binary exponent. -/
theorem order_square {c a o : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hs : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p))
    (ord : o∈(2*a).divisors \ a.divisors) :
    let R := S.filter (fun p => orderOf (2:ZMod p)=o)
    let y := R.card-cardFactors c
    y^2 ≤ o/2 ∧ (0<y → y^2+1≤Nat.clog 2 (∏ p∈R,p)) := by
  classical
  let R := S.filter (fun p => orderOf (2:ZMod p)=o)
  let Q := ∏ p∈R,p
  let y := R.card-cardFactors c
  change y^2≤o/2 ∧ (0<y → y^2+1≤Nat.clog 2 Q)
  obtain ⟨pr,bound,cap,K,all⟩ := layer_source ha hc hs bal ord
  have rr (p : ℕ) (h : p∈R) := pr p (mem_filter.mp h).1
  have qp : 0<Q := Finset.prod_pos (fun p h => (rr p h).1.pos)
  obtain ⟨U,V,_,uv,C,E,ce,left,_⟩ := split_two_sources S Q K (2*(2^a*c)) pr all
  have us : U⊆S := uv ▸ subset_union_left
  have pu (q : ℕ) (h : q∈U) := pr q (us h)
  have pos : 0<C*E := by rw [ce]; have := hc.pos; positivity
  have cp : 0<C := Nat.pos_of_mul_pos_right pos
  have ep : 0<E := Nat.pos_of_mul_pos_left pos
  have cost : cardFactors (ordCompl[2] C) ≤ cardFactors c := by
    have cd : ordCompl[2] C * ordCompl[2] E = c := by
      rw [←Nat.ordCompl_mul,ce,show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ]; ring,
        Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
        (Nat.ordCompl_eq_self_iff_zero_or_not_dvd c Nat.prime_two).mpr (Or.inr hc.not_two_dvd_nat)]
    rw [←cd,cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne' (Nat.ordCompl_pos 2 ep.ne').ne']
    omega
  have price := (local_price qp cp pu (cap_subset us cap) left).2
  let L := U.filter (fun p => ordCompl[2] (p+1)=1)
  have lc := local_leaves cp pu rr left
  change R.card ≤ cardFactors (ordCompl[2] C)+L.card at lc
  have yl : y ≤ L.card := by dsimp [y]; omega
  have sharp (hy : 0<y) : y^2+1≤Nat.clog 2 Q := by
    have ln : L.Nonempty := Finset.card_pos.mp (hy.trans_le yl)
    exact (Nat.succ_le_succ (Nat.pow_le_pow_left yl 2)).trans
      (square_terminal_price (fun p h => (pu p h).1) price ln)
  refine ⟨?_,sharp⟩
  by_cases zero : y=0
  · simp [zero]
  · have strong := sharp (Nat.pos_of_ne_zero zero)
    have ceil : Nat.clog 2 Q≤o/2+1 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr bound
    omega
end LocalizedFiber
#print axioms LocalizedFiber.order_square
