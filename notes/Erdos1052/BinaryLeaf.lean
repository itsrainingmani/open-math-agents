import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3
import Mathlib.Data.Nat.BitIndices
import Mathlib

/-! A binary weight obstruction to a Mersenne prime dividing a shifted seed factor.
The digit-weight fact is classical, as in Fredricksen, Ionascu, Luca and Stănică,
Minimal Niven numbers (2008), proof of Theorem 7. -/

namespace BinaryLeaf

private theorem sum_powers (k : ℕ) : (∑ i ∈ Finset.range k, (2:ℕ)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

private theorem rotate_pow {k : ℕ} (n : ℕ) :
    (2:ℕ)^(n % k) ≡ 2^n [MOD 2^k-1] := by
  have h : 1 ≡ (2:ℕ)^k [MOD 2^k-1] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (dvd_refl _)
  have e := ((h.pow (n/k)).mul_left (2^(n%k)))
  simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using e

/-- A positive sum of powers of two divisible by 2^k−1 has at least k summands.
Averaging its k cyclic shifts avoids having to specify a carry algorithm. -/
theorem mersenne_le_number_of_terms {k : ℕ} (hk : 0 < k) (L : List ℕ) (hn : L ≠ [])
    (dv : 2^k-1 ∣ (L.map (fun i => (2:ℕ)^i)).sum) : k ≤ L.length := by
  classical
  let q := 2^k-1
  have hq : 0 < q := by
    have := Nat.one_lt_pow hk.ne' (by decide : (1:ℕ)<2)
    dsimp [q]; omega
  let : NeZero k := ⟨hk.ne'⟩
  let rot (j : Fin k) (i : ℕ) := (2:ℕ)^((i+j.val)%k)
  have valid (j : Fin k) (l : List ℕ) :
      (l.map (rot j)).sum ≡ 2^j.val * (l.map (fun i => (2:ℕ)^i)).sum [MOD q] := by
    induction l with
    | nil => simp [Nat.ModEq]
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      refine Nat.ModEq.add ?_ ih
      simpa only [rot, q, pow_add, Nat.mul_comm] using rotate_pow (k:=k) (i+j.val)
  have lower (j : Fin k) : q ≤ (L.map (rot j)).sum := by
    apply Nat.le_of_dvd
    · cases L with
      | nil => contradiction
      | cons i l => simp only [List.map_cons, List.sum_cons, rot]; positivity
    exact ((valid j L).dvd_iff (dvd_refl q)).mpr (dvd_mul_of_dvd_right dv _)
  have totalOne (i : ℕ) : ∑ j : Fin k, rot j i = q := by
    have eqn := Equiv.sum_comp (Equiv.addLeft (Fin.ofNat k i)) (fun j : Fin k => (2:ℕ)^j.val)
    have hc (j : Fin k) : (Equiv.addLeft (Fin.ofNat k i) j).val = (i+j.val)%k := by
      change ((Fin.ofNat k i) + j).val = _
      rw [Fin.val_add, Fin.val_ofNat, Nat.mod_add_mod]
    simp only [hc] at eqn
    rw [← show (∑ j : Fin k, rot j i) = ∑ j : Fin k, (2:ℕ)^((i+j.val)%k) from rfl]
      at eqn
    rw [eqn, Fin.sum_univ_eq_sum_range]
    have he := sum_powers k
    dsimp [q]; omega
  have total (l : List ℕ) : ∑ j : Fin k, (l.map (rot j)).sum = l.length*q := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_add_distrib, totalOne,
        ih, Nat.succ_mul, Nat.add_comm]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => lower j)
  simp only [total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact Nat.le_of_mul_le_mul_right h hq

/-- The cofactor d of a binary seed root t controls every Mersenne divisor
of t+1, irrespective of the size or the order of t. -/
theorem root_shift_weight {k a t d : ℕ} (hk : 0 < k) (hd : d*t = 2^a+1)
    (hm : 2^k-1 ∣ t+1) : k ≤ 1 + (d+1).bitIndices.length := by
  have divs := dvd_mul_of_dvd_right hm d
  have e : d*(t+1) = 2^a+(d+1) := by rw [Nat.mul_add,hd,Nat.mul_one]; omega
  rw [e] at divs
  simpa [Nat.add_comm] using mersenne_le_number_of_terms hk (a :: (d+1).bitIndices)
    (List.cons_ne_nil _ _) (by simpa using divs)

/-- For a Mersenne prime with k > 2 the modular condition is exact.
The criterion only needs the cofactor d and a modulo k. -/
theorem root_shift_iff {a k t d : ℕ} (hk : 2 < k) (hp : (2^k-1).Prime)
    (hd : d*t = 2^a+1) :
    2^k-1 ∣ t+1 ↔ 2^k-1 ∣ 2^(a%k)+(d+1) := by
  let q := 2^k-1
  have ns : ¬ q ∣ 2^a+1 := by
    intro dv
    have he := mersenne_le_number_of_terms (by omega : 0 < k) [a,0] (by simp)
      (by simpa [q] using dv)
    simp at he
    omega
  have cop : q.Coprime d := hp.coprime_iff_not_dvd.mpr (fun h =>
    ns (hd ▸ dvd_mul_of_dvd_left h t))
  have e : d*(t+1) = 2^a+(d+1) := by rw [Nat.mul_add,hd,Nat.mul_one]; omega
  have cyc := (rotate_pow (k:=k) a).add (Nat.ModEq.refl (d+1))
  rw [cyc.dvd_iff (dvd_refl _), ← e]
  exact ⟨(dvd_mul_of_dvd_right · d),cop.dvd_of_dvd_mul_left⟩

/-- The ordinary odd seed divides the product of the core and the simple primes.
This is the seed divisibility in @KoaOkano's fixed-core reductions. -/
theorem seed_dvd {c a : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    2^a+1 ∣ c*(∏ p ∈ S, p) := by
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
  have h : 2^a+1 ∣ 2^(a+1)*(c*(∏ q ∈ S, q)) := by
    rw [show 2^(a+1)*(c*(∏ q ∈ S, q)) = 2*(2^a*c)*(∏ q ∈ S, q) by rw [pow_succ]; ring, ← bal]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have oddSeed : Odd (2^a+1) := (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) ha.ne').add_one
  exact ((Nat.coprime_two_right.mpr oddSeed).pow_right (a+1)).dvd_of_dvd_mul_left h

/-- If t is the only member of the simple support dividing 2^a+1, its
cofactor divides the fixed core. -/
theorem sole_root_cofactor {c a t d : ℕ} {S : Finset ℕ}
    (seed : 2^a+1 ∣ c * ∏ q ∈ S,q) (ps : ∀ q ∈ S, q.Prime) (ht : t ∈ S)
    (sole : ∀ q ∈ S, q ∣ 2^a+1 → q = t) (eqn : d*t = 2^a+1) : d ∣ c := by
  let R := ∏ q ∈ S.erase t, q
  have cop : d.Coprime R := by
    refine Nat.Coprime.prod_right (fun q hq => ?_)
    obtain ⟨ne,hs⟩ := Finset.mem_erase.mp hq
    exact ((ps q hs).coprime_iff_not_dvd.mpr (fun h =>
      ne (sole q hs (eqn ▸ dvd_mul_of_dvd_left h t)))).symm
  have fact : R*t = ∏ q ∈ S, q := Finset.prod_erase_mul S _ ht
  rw [← eqn, ← fact, ← Nat.mul_assoc] at seed
  exact cop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_right (ps t ht).pos).mp seed)

/-- Each exponent of a Mersenne child of a sole simple binary root belongs
to a finite, effectively computable sieve that depends on c only. -/
theorem sole_root_child_sieve {c a k t : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (ps : ∀ q ∈ S, q.Prime) (ht : t ∈ S)
    (seedT : t ∣ 2^a+1) (sole : ∀ q ∈ S, q ∣ 2^a+1 → q = t)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (hk : 2 < k) (hp : (2^k-1).Prime) (hchild : 2^k-1 ∣ t+1) :
    ∃ d ∈ c.divisors, d*t = 2^a+1 ∧
      k ≤ 1 + (d+1).bitIndices.length ∧ 2^k-1 ∣ 2^(a%k)+(d+1) := by
  obtain ⟨d,eqn⟩ := seedT
  have hd : d*t = 2^a+1 := (Nat.mul_comm _ _).trans eqn.symm
  exact ⟨d,Nat.mem_divisors.mpr ⟨sole_root_cofactor (seed_dvd ha hc bal) ps ht sole hd,hc.pos.ne'⟩,
    hd,root_shift_weight (by omega) hd hchild,(root_shift_iff hk hp hd).mp hchild⟩

/-- A list of dyadic shifts from a root to a parent. Each displayed step
allows an arbitrary power of two and exactly one odd child. -/
def Trunk (t : ℕ) : List ℕ → ℕ → Prop
  | [], u => t = u
  | j::js, u => ∃ x, t+1 = 2^j*x ∧ Trunk x js u

/-- A dyadic shift appends exactly the bit support of the incoming odd
cofactor to a representation of the numerator as a sum of powers. -/
theorem sparse_trunk {k : ℕ} (hk : 0 < k) (J : List ℕ) {t p D : ℕ}
    (E : List ℕ) (hne : E ≠ []) (sparse : D*(t+1) = (E.map (fun i => (2:ℕ)^i)).sum)
    (trunk : Trunk t J p) (hm : 2^k-1 ∣ p+1) :
    k ≤ E.length + J.length * D.bitIndices.length := by
  induction J generalizing t D E with
  | nil =>
    have he : t = p := trunk
    have dv := dvd_mul_of_dvd_right (he ▸ hm : 2^k-1 ∣ t+1) D
    rw [sparse] at dv
    simpa using mersenne_le_number_of_terms hk E hne dv
  | cons j js ih =>
    obtain ⟨x,eqn,tail⟩ := trunk
    let A := 2^j * D
    have pop : A.bitIndices.length = D.bitIndices.length := by
      simp [A]
    have next : A*(x+1) = ((E ++ A.bitIndices).map (fun i => (2:ℕ)^i)).sum := by
      simp only [List.map_append,List.sum_append,Nat.sum_map_two_pow_bitIndices]
      rw [← sparse,eqn]
      dsimp [A]
      ring
    have append_ne : E ++ A.bitIndices ≠ [] := fun h => hne (List.append_eq_nil_iff.mp h).1
    have reduced := ih (E ++ A.bitIndices) append_ne
      next tail
    simp only [List.length_append,List.length_cons,pop,Nat.succ_mul] at reduced ⊢
    omega

/-- Large Mersenne leaves require a long trunk or a cofactor with many binary digits. -/
theorem root_trunk_weight {a k t p d : ℕ} (hk : 0 < k) (hd : d*t=2^a+1)
    (J : List ℕ) (tr : Trunk t J p) (hm : 2^k-1 ∣ p+1) :
    k ≤ 1+(d+1).bitIndices.length + J.length*d.bitIndices.length := by
  have sparse : d*(t+1) = ((a :: (d+1).bitIndices).map (fun i => (2:ℕ)^i)).sum := by
    simp only [List.map_cons, List.sum_cons, Nat.sum_map_two_pow_bitIndices]
    rw [Nat.mul_add,hd,Nat.mul_one]; omega
  simpa [Nat.add_comm 1] using sparse_trunk hk J _ (List.cons_ne_nil _ _) sparse tr hm

/-- All Mersenne children reached at any fixed dyadic depth from the unique
simple seed root fit an explicit limit depending only on the odd core
and the chosen depth. Distinct children are counted once. -/
theorem sole_root_trunk_count {c a t H : ℕ} {S F : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (ps : ∀ q ∈ S, q.Prime) (ht : t ∈ S)
    (seedT : t ∣ 2^a+1) (sole : ∀ q ∈ S, q ∣ 2^a+1 → q=t)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (reaches : ∀ r ∈ F, ∃ (k p : ℕ) (J : List ℕ), 0 < k ∧ r=2^k-1 ∧
      J.length ≤ H ∧ Trunk t J p ∧ r ∣ p+1) :
    F.card ≤ 1 + c.divisors.sup (fun d => 1+(d+1).bitIndices.length+H*d.bitIndices.length) := by
  classical
  let B := c.divisors.sup (fun d => 1+(d+1).bitIndices.length+H*d.bitIndices.length)
  obtain ⟨d, eqn⟩ := seedT
  have hd : d*t=2^a+1 := (Nat.mul_comm _ _).trans eqn.symm
  have hdv : d ∈ c.divisors :=
    Nat.mem_divisors.mpr ⟨sole_root_cofactor (seed_dvd ha hc bal) ps ht sole hd,hc.pos.ne'⟩
  have sub : F ⊆ (Finset.range (B+1)).image (fun k : ℕ => 2^k-1) := by
    intro r hr
    obtain ⟨k,p,J,hk,rfl,hlen,hpath,divs⟩ := reaches r hr
    have lim := root_trunk_weight hk hd J hpath divs
    have bound : 1+(d+1).bitIndices.length+H*d.bitIndices.length ≤ B :=
      Finset.le_sup (f:=fun d => 1+(d+1).bitIndices.length+H*d.bitIndices.length) hdv
    have hm := Nat.mul_le_mul_right d.bitIndices.length hlen
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
  have sz := (Finset.card_le_card sub).trans Finset.card_image_le
  change F.card ≤ 1+B
  simpa only [Finset.card_range,Nat.add_comm 1] using sz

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

private theorem intermediate_factor {d t A N : ℕ} (hd : 0<d) (ht : t.Prime)
    (prod : d*t=N) (low : d ∣ A) (high : A ∣ N) : A=d ∨ A=N := by
  obtain ⟨v,ev⟩ := low
  rw [ev,← prod] at high
  have vdiv := (Nat.mul_dvd_mul_iff_left hd).mp high
  rcases ht.eq_one_or_self_of_dvd v vdiv with one | eqt
  · left; simpa [one] using ev
  · right; simpa [eqt,prod] using ev

private theorem odd_exp_dvd {h m : ℕ} (hm : Odd m) :
    (2:ℕ)^h+1 ∣ 2^(h*m)+1 := by
  simpa only [one_pow,← pow_mul] using hm.nat_add_dvd_pow_add_pow (2^h) 1

/-- The ternary multiplier is the only exceptional odd multiple when the
cofactor is itself 2^h+1 and t+1 has a Mersenne divisor of exponent >2. -/
theorem sparse_cofactor_cubic {a h m t k : ℕ} (hh : 0<h) (hm : Odd m) (eh : a=h*m)
    (ht : t.Prime) (fac : (2^h+1)*t=2^a+1) (hk : 2<k) (child : 2^k-1 ∣ t+1) :
    k=3 ∧ a=3*h := by
  have dterm := dvd_mul_of_dvd_right child (2^h+1)
  have ee : (2^h+1)*(t+1) = 2^a+2^h+2 := by
    rw [Nat.mul_add, fac, Nat.mul_one]; omega
  rw [ee] at dterm
  have terms := mersenne_le_number_of_terms (by omega : 0<k) [a,h,1] (by simp)
    (by simpa [Nat.add_assoc] using dterm)
  have keq : k=3 := by
    change k ≤ 3 at terms
    omega
  subst k
  have red := (((rotate_pow (k:=3) a).add (rotate_pow (k:=3) h)).add (Nat.ModEq.refl 2)).dvd_iff
      (dvd_refl (2^3-1))
  have dd : 7 ∣ (2:ℕ)^(a%3)+2^(h%3)+2 := red.mpr dterm
  have tab : ∀ (x y : Fin 3), 7 ∣ (2:ℕ)^((x.val*y.val)%3)+2^x.val+2 → y.val=0 := by decide
  rw [eh,Nat.mul_mod] at dd
  have three : 3 ∣ m := Nat.dvd_of_mod_eq_zero
    (tab ⟨h%3,Nat.mod_lt _ (by decide)⟩ ⟨m%3,Nat.mod_lt _ (by decide)⟩ dd)
  obtain ⟨j,rfl⟩ := three
  have oddj : Odd j := (Nat.odd_mul.mp hm).2
  have base3 : (2:ℕ)^h+1 ∣ 2^(h*3)+1 := odd_exp_dvd (by decide : Odd 3)
  have cube : (2:ℕ)^(h*3)+1 ∣ 2^a+1 := by
    rw [eh,← Nat.mul_assoc]
    exact odd_exp_dvd oddj
  have lt : (2:ℕ)^h < 2^(h*3) := Nat.pow_lt_pow_right (by decide) (by omega)
  rcases intermediate_factor (by positivity) ht fac base3 cube with small | eqn
  · omega
  · have he : (h*3) = a := Nat.pow_right_injective (a:=2) (by decide) (Nat.add_right_cancel eqn)
    exact ⟨rfl,by omega⟩

/-- With any number of simple binary roots, the complement of a root that
has a large Mersenne child carries the full order 2a, with one cubic exception. -/
theorem prime_quotient_order_dichotomy {d t a k : ℕ}
    (oddD : Odd d) (ht : t.Prime) (fac : d*t=2^a+1)
    (hk : 2<k) (child : 2^k-1 ∣ t+1) :
    orderOf (2:ZMod d) ≤ d.totient ∧
    (orderOf (2:ZMod d) = 2*a ∨ ∃ h, 0<h ∧ d=2^h+1 ∧ k=3 ∧ a=3*h ∧ orderOf (2:ZMod d)=2*h) := by
  by_cases small : d ≤ 2
  · have one : d=1 := by obtain ⟨v,hv⟩ := oddD; omega
    rw [one] at fac
    have bound := root_shift_weight (by omega : 0<k) fac child
    have w : (1+(1+1:ℕ).bitIndices.length)=2 := by decide
    omega
  obtain ⟨h,m,hpos,mo,hm,divh,ord,period⟩ := seed_half_period (by omega : 2<d) oddD
    (fac ▸ dvd_mul_right d t)
  refine ⟨ord ▸ period,?_⟩
  have divSeed : (2:ℕ)^h+1 ∣ 2^a+1 := hm ▸ odd_exp_dvd mo
  rcases intermediate_factor oddD.pos ht fac divh divSeed with same | last
  · have cub := sparse_cofactor_cubic hpos mo hm ht (same ▸ fac) hk child
    exact Or.inr ⟨h,hpos,same.symm,cub.1,cub.2,ord.symm⟩
  · have he : h=a := Nat.pow_right_injective (a:=2) (by decide) (Nat.add_right_cancel last)
    exact Or.inl (he ▸ ord.symm)

/-- A Mersenne divisor of the shift of a prime quotient gives a bound
on a depending only on the complementary factor d. -/
theorem prime_quotient_exponent_bound {d t a k : ℕ}
    (oddD : Odd d) (ht : t.Prime) (fac : d*t=2^a+1)
    (hk : 2<k) (child : 2^k-1 ∣ t+1) : 2*a ≤ 3*d.totient := by
  obtain ⟨bound,full | ⟨h,_,_,_,eqn,order⟩⟩ :=
    prime_quotient_order_dichotomy oddD ht fac hk child <;> omega

/-- The exceptional branch forces the entire binary exponent into a
computable range depending on the fixed odd core alone. -/
theorem sole_root_large_leaf_exponent_bound {c a k t : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (ps : ∀ q ∈ S, q.Prime) (ht : t∈S)
    (seedT : t ∣ 2^a+1) (sole : ∀ q ∈ S, q ∣ 2^a+1 → q=t)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (hk : 2<k) (child : 2^k-1 ∣ t+1) : 2*a ≤ 3*c := by
  obtain ⟨d,eqn⟩ := seedT
  have hd : d*t=2^a+1 := (Nat.mul_comm _ _).trans eqn.symm
  have dc := sole_root_cofactor (seed_dvd ha hc bal) ps ht sole hd
  have oddD : Odd d := Odd.of_dvd_nat hc dc
  have bd := prime_quotient_exponent_bound oddD (ps t ht) hd hk child
  have dsmall := (Nat.totient_le d).trans (Nat.le_of_dvd hc.pos dc)
  omega

/-- In this subfamily the bound applies to every fork in the forest, even
if the Mersenne child is in another branch. -/
theorem sole_root_large_leaf_fork_bound {c a k t : ℕ} {S F : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (ps : ∀ q ∈ S, q.Prime) (ht : t∈S)
    (seedT : t ∣ 2^a+1) (sole : ∀ q ∈ S, q ∣ 2^a+1 → q=t)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (support : S ⊆ Finset.Icc 3 (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
    (hk : 2<k) (child : 2^k-1 ∣ t+1) (counted : F ⊆ S) :
    F.card ≤ (2^(3*c/2)+1)*(∏ q ∈ c.primeFactors,(1+q^c.factorization q)) := by
  have ae := sole_root_large_leaf_exponent_bound ha hc ps ht seedT sole bal hk child
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at support
  have size := Finset.card_le_card (counted.trans support)
  rw [Nat.card_Icc] at size
  have pw : (2:ℕ)^a ≤ 2^(3*c/2) := Nat.pow_le_pow_right (by decide) (by omega)
  have upper := Nat.mul_le_mul_right (∏ q ∈ c.primeFactors,(1+q^c.factorization q)) (Nat.add_le_add_right pw 1)
  omega

/-- The cubic alternative is necessary, witnessed by the two primes 13 and 7. -/
theorem cubic_example :
    5*13 = 2^6+1 ∧ Nat.Prime 13 ∧ Nat.Prime 7 ∧ 7 ∣ 13+1 ∧
    orderOf (2:ZMod 5)=4 ∧ 2*6 = 3*Nat.totient 5 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide⟩
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
  intro p hp hd
  have pp : p=2 := by
    have : p ∣ 2^2 := hd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
  subst p; decide

/-- A binary seed root has a Mersenne sibling 31 beside the smaller child
13, whose successor has the actual grandchild 7 above cutoff 6. This
certifies the local fork data, without assuming a balance for this exponent. -/
theorem order_example :
    22924391016562290974225*54001=2^90+1 ∧ Nat.Prime 54001 ∧
    54001+1=2*13*31*67 ∧ Nat.Prime 13 ∧ Nat.Prime 31 ∧ Nat.Prime 67 ∧ Nat.Prime 7 ∧
    13+1=2*7 ∧ orderOf (2:ZMod 22924391016562290974225) = 180 := by
  have eqn : 22924391016562290974225*54001=2^90+1 := by decide
  have pt : Nat.Prime 54001 := by norm_num1
  refine ⟨eqn,pt,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  have h := (prime_quotient_order_dichotomy
    (d:=22924391016562290974225) (k:=5) (by decide) pt eqn (by decide) (by decide)).2
  exact h.resolve_right (by rintro ⟨_,_,_,no,_⟩; omega)

end BinaryLeaf
