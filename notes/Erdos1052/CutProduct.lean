import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
import Mathlib

/-!
# Exact product bound for antichains at a fixed odd core

Use Defant's additive height h, with h(2)=1 and h(p)=h(p+1) for odd primes.
For strict support edges p→r whose child-bearing subtrees are pairwise
incomparable in the parent reduction's sense, one obtains the exact rational
budget

    ∏(2^h(r) / r) ≤ 2^(a+1+h(c)) / ((2^a+1) σ*(c)).

The Lean statement clears denominators. The right side is strictly below
2^(1+h(c)) / σ*(c) when the support balance holds. No lower bound per edge,
sibling condition, or discretization of the ratios is required.
-/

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

namespace ForkMass

theorem list_height (h : ℕ → ℕ)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → h (x*y) = h x + h y)
    (l : List ℕ) (pos : ∀ p ∈ l, p ≠ 0) : (l.map h).sum = h l.prod := by
  induction l with
  | nil => simpa using (show 0 = h 1 by have := add 1 1 (by decide) (by decide); simp at this; omega)
  | cons p l ih =>
    have hp := pos p List.mem_cons_self
    have hl : ∀ q ∈ l, q ≠ 0 := fun q hq => pos q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add p l.prod hp
      (List.prod_ne_zero (fun hz => hl 0 hz rfl)), ih hl]

end ForkMass

namespace ForkMass

theorem product_weight_mul (g : ℕ → ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((x*y).primeFactorsList.map g).prod =
      (x.primeFactorsList.map g).prod*(y.primeFactorsList.map g).prod := by
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map g).prod_eq

theorem product_weight_prod (g : ℕ → ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (nz : ∀ p ∈ S, f p ≠ 0) :
    ((∏ p ∈ S, f p).primeFactorsList.map g).prod =
      ∏ p ∈ S, ((f p).primeFactorsList.map g).prod := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T h ih =>
    have nt : ∀ q ∈ T, f q ≠ 0 := fun q m => nz q (Finset.mem_insert_of_mem m)
    rw [Finset.prod_insert h, Finset.prod_insert h, product_weight_mul g
      (nz p (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr nt), ih nt]

/-- Exact rational mass bound, in integer form. For an arbitrary antichain,
multiply the dyadic height-to-size ratios at its child endpoints. The resulting
product is bounded by 2^(a+1+h(c)) divided by the entire unsplit core seed.
The antichain may consist of any strict support edges. -/
theorem cut_product (h : ℕ → ℕ)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y)
    (two : h 2=1) (shift : ∀ p, p.Prime → 2<p → h (p+1)=h p)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ 2<p)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p))
    (A : Finset (ℕ × ℕ))
    (edges : ∀ e ∈ A, e.1 ∈ S ∧ e.2 ∈ S ∧ e.2 ∣ 1+e.1 ∧ e.2<e.1)
    (anti : ∀ e ∈ A, ∀ f ∈ A, e ≠ f →
      ¬ Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x) e.2 f.1) :
    (2^a+1)*(∏ q ∈ c.primeFactors, (1+q^c.factorization q))*(∏ e ∈ A,2^(h e.2)) ≤
      2^(a+1+h c)*(∏ e ∈ A,e.2) := by
  classical
  let E (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
  let below (p : ℕ) := ∃ e ∈ A, Relation.ReflTransGen E e.2 p
  let g (q : ℕ) := if q∈S ∧ ¬below q then q else 2^(h q)
  let w (n : ℕ) := (n.primeFactorsList.map g).prod
  let row (p : ℕ) := S.filter (fun r => (p,r)∈A)
  have wmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : w (x*y)=w x*w y := product_weight_mul g hx hy
  have wprod (T : Finset ℕ) (f : ℕ → ℕ) (nz : ∀ p ∈ T, f p ≠ 0) :
      w (∏ p ∈ T, f p) = ∏ p ∈ T, w (f p) := product_weight_prod g T f nz
  have wprime {q : ℕ} (pr : q.Prime) : w q=g q := by simp [w,Nat.primeFactorsList_prime pr]
  have lo {q : ℕ} (nz : q ≠ 0) : q ≤ g q := by
    dsimp only [g]; split <;> first | exact le_rfl | exact bound q nz
  have up {q : ℕ} (nz : q ≠ 0) : g q ≤ 2^(h q) := by
    dsimp only [g]; split <;> first | exact le_rfl | exact bound q nz
  have compare (l : List ℕ) (f k : ℕ→ℕ) (per : ∀ q ∈ l, f q ≤ k q) :
      (l.map f).prod ≤ (l.map k).prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      exact Nat.mul_le_mul (per p List.mem_cons_self)
        (ih (fun q hq => per q (List.mem_cons_of_mem _ hq)))
  have powprod (l : List ℕ) : (l.map (fun q => 2^(h q))).prod = 2^(l.map h).sum := by
    induction l with
    | nil => simp
    | cons p l ih => simp [ih,pow_add]
  have exactheight (n : ℕ) (hn : n ≠ 0) : (n.primeFactorsList.map (fun q => 2^(h q))).prod = 2^(h n) := by
    rw [powprod,list_height h add _ (fun q hq => (Nat.prime_of_mem_primeFactorsList hq).ne_zero),
      Nat.prod_primeFactorsList hn]
  have wlo {n : ℕ} (hn : n ≠ 0) : n ≤ w n := by
    simpa only [List.map_id_fun,id_eq,Nat.prod_primeFactorsList hn] using
      compare n.primeFactorsList id g (fun q hq => lo (Nat.prime_of_mem_primeFactorsList hq).ne_zero)
  have wup {n : ℕ} (hn : n ≠ 0) : w n ≤ 2^(h n) :=
    (compare n.primeFactorsList g _ (fun q hq => up (Nat.prime_of_mem_primeFactorsList hq).ne_zero)).trans_eq
      (exactheight n hn)
  have child {e : ℕ × ℕ} (he : e∈A) : below e.2 := ⟨e,he,.refl⟩
  have parent {e : ℕ × ℕ} (he : e∈A) : ¬below e.1 := by
    rintro ⟨f,hf,path⟩
    by_cases eqn : f=e
    · subst f
      have back := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.path_le
        (fun q hq => (hp q hq).2) (fun q hq => (hp q hq).1) path
      exact (edges e he).2.2.2.not_ge back
    · exact anti f hf e he eqn path
  have exact_at {q : ℕ} (deep : q∈S → below q) : g q=2^(h q) := by
    simp [g,show ¬(q∈S ∧ ¬below q) from fun ⟨mem,not⟩ => not (deep mem)]
  have charge (p : ℕ) (ps : p∈S) :
      w p*(∏ r ∈ row p,2^(h r)) ≤ w (1+p)*(∏ r ∈ row p,r) := by
    by_cases deep : below p
    · have er : row p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq =>
        parent ((Finset.mem_filter.mp hq).2 : (p,q)∈A) deep
      have all (q : ℕ) (hq : q ∈ (1+p).primeFactorsList) : g q = 2^(h q) := by
        apply exact_at
        intro qs
        obtain ⟨e,he,path⟩ := deep
        exact ⟨e,he,path.tail ⟨ps,qs,Nat.dvd_of_mem_primeFactorsList hq⟩⟩
      have exact' : w (1+p) = 2^(h (1+p)) :=
        (congrArg List.prod (List.map_congr_left all)).trans (exactheight _ (by omega))
      rw [er,Finset.prod_empty,Finset.prod_empty,Nat.mul_one,Nat.mul_one,wprime (hp p ps).1,
        exact_at (fun _ => deep),exact',Nat.add_comm 1 p,shift p (hp p ps).1 (hp p ps).2]
    · let P := ∏ r ∈ row p,r
      have sub : row p ⊆ (1+p).primeFactors := by
        intro q mem
        have ed := edges (p,q) (Finset.mem_filter.mp mem).2
        exact Nat.mem_primeFactors.mpr ⟨(hp q ed.2.1).1,ed.2.2.1,by omega⟩
      have dv : P ∣ 1+p := (Finset.prod_dvd_prod_of_subset (row p) (1+p).primeFactors (fun q => q) sub).trans (Nat.prod_primeFactors_dvd _)
      obtain ⟨k,eqn⟩ := dv
      have nz : k ≠ 0 := by rintro rfl; simp at eqn
      have pn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r mem => (hp r (Finset.mem_filter.mp mem).1).1.ne_zero
      have wP : w P = ∏ r ∈ row p, 2^(h r) := by
        change w (∏ r ∈ row p, r) = _
        rw [wprod (row p) (fun r => r) (fun r mem => (hp r (Finset.mem_filter.mp mem).1).1.ne_zero)]
        apply Finset.prod_congr rfl
        intro r mem
        rw [wprime (hp r (Finset.mem_filter.mp mem).1).1,exact_at (fun _ => child (e:=(p,r)) (Finset.mem_filter.mp mem).2)]
      rw [←wP,wprime (hp p ps).1,show g p=p by simp [g,ps,deep],eqn,wmul pn nz]
      change p*w P ≤ w P*w k*P
      calc
        p*w P ≤ (P*k)*w P := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (P*w k)*w P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (wlo nz))
        _ = w P*w k*P := by ac_rfl
  have eqA : S.biUnion (fun p => (row p).image (Prod.mk p)) = A := by
    ext e
    constructor
    · intro he
      obtain ⟨p,_,r,hr,rfl⟩ := (show ∃ p ∈ S, ∃ r, r ∈ row p ∧ (p,r)=e by
        obtain ⟨p,hs,hx⟩ := Finset.mem_biUnion.mp he; exact ⟨p,hs,Finset.mem_image.mp hx⟩)
      exact (Finset.mem_filter.mp hr).2
    · intro he
      exact Finset.mem_biUnion.mpr ⟨e.1,(edges e he).1,Finset.mem_image.mpr
        ⟨e.2,Finset.mem_filter.mpr ⟨(edges e he).2.1,he⟩,rfl⟩⟩
  have rows (f : ℕ → ℕ) : (∏ p ∈ S, ∏ r ∈ row p, f r) = ∏ e ∈ A, f e.2 := by
    rw [←eqA,Finset.prod_biUnion]
    · apply Finset.prod_congr rfl
      intro p hp'
      rw [Finset.prod_image (fun _ _ _ _ eqn => Prod.mk.inj eqn |>.2)]
    · intro p _ q _ ne
      apply Finset.disjoint_left.mpr
      rintro e em en
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp em
      obtain ⟨s,_,eqn⟩ := Finset.mem_image.mp en
      exact ne (congrArg Prod.fst eqn).symm
  let C := ∏ q ∈ c.primeFactors,(1+q^c.factorization q)
  let M := 2^a+1
  let P := ∏ p ∈ S,w p
  let U := ∏ p ∈ S,w (1+p)
  let H := ∏ e ∈ A,2^(h e.2)
  let V := ∏ e ∈ A,e.2
  have h2 : w 2=2 := by
    have exc : 2 ∉ S := fun m => lt_irrefl _ (hp 2 m).2
    simp [wprime Nat.prime_two,g,exc,two]
  have wt (j : ℕ) : w (2^j)=2^j := by
    induction j with
    | zero => simp [w]
    | succ n ih => rw [pow_succ,wmul (by positivity) (by decide),ih,h2]
  have cpos : C ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have sn : ∀ p ∈ S, 1+p ≠ 0 := fun _ _ => by omega
  have pn : ∀ p ∈ S, p ≠ 0 := fun q m => (hp q m).1.ne_zero
  have posP : 0<P := Finset.prod_pos (fun p mem => (hp p mem).1.pos.trans_le (wlo (pn p mem)))
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
  change (M*C)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p) at bal
  have rb := congrArg w bal
  rw [wmul (Nat.mul_ne_zero (by dsimp [M]; positivity) cpos) (Finset.prod_ne_zero_iff.mpr sn),
    wmul (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (by positivity) hc.pos.ne')) (Finset.prod_ne_zero_iff.mpr pn),
    wmul (by dsimp [M]; positivity) cpos, wmul (by decide : 2 ≠ 0) (Nat.mul_ne_zero (by positivity) hc.pos.ne'),
    wmul (by positivity) hc.pos.ne',h2,wt,wprod S _ sn,wprod S (fun p=>p) pn] at rb
  change w M*w C*U = (2*(2^a*w c))*P at rb
  have cp := Finset.prod_le_prod' charge
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,rows (fun r=>2^(h r)),rows (fun r => r)] at cp
  change P*H ≤ U*V at cp
  have full : (w M*w C*H)*P ≤ ((2*(2^a*w c))*V)*P := calc
    (w M*w C*H)*P = (w M*w C)*(P*H) := by ac_rfl
    _ ≤ (w M*w C)*(U*V) := Nat.mul_le_mul_left _ cp
    _ = (w M*w C*U)*V := by ac_rfl
    _ = ((2*(2^a*w c))*V)*P := by rw [rb]; ac_rfl
  have cut := Nat.le_of_mul_le_mul_right full posP
  change M*C*H ≤ 2^(a+1+h c)*V
  calc
    M*C*H ≤ w M*w C*H := Nat.mul_le_mul_right _ (Nat.mul_le_mul (wlo (by dsimp [M]; positivity)) (wlo cpos))
    _ ≤ (2*(2^a*w c))*V := cut
    _ ≤ (2*(2^a*2^(h c)))*V := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (wup hc.pos.ne')))
    _ = 2^(a+1+h c)*V := by simp only [pow_add,pow_one]; ac_rfl

end ForkMass

#print axioms ForkMass.cut_product
