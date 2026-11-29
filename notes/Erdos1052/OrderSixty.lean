import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3
import Mathlib

/-!
# A complete order-sixty class with dyadic payout, and the forced core divisors

The two prime factors of the order-sixty block have disjoint descent sets.
In any actual fixed-core completion with exponent an odd multiple of thirty,
three paths from the full seed meet at seven. The first two paths appear
in @adammcarter’s fixed-core-625 reduction R1.H2.R1.H1.R1.H2.R1.H2.R1. The last theorem lists the
divisibility alternatives for a powerful core forced by those paths.
-/

namespace OrderSixty

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (primes : ∀ t ∈ factors, t.Prime) (hd : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons t ts ih =>
    obtain h | h := hq.dvd_mul.mp (show q ∣ t * ts.prod from hd)
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (primes t (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun z hz => primes z (by simp [hz])) h))

/-- Lucas' criterion with an explicit factor list for checking each exponent. -/
private theorem order_sixty (p : ℕ)
    (h60 : (2 : ZMod p)^60=1) (h30 : (2 : ZMod p)^30≠1)
    (h20 : (2 : ZMod p)^20≠1) (h12 : (2 : ZMod p)^12≠1) :
    orderOf (2 : ZMod p)=60 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) h60 ?_
  intro q hq hdiv
  have : q=2 ∨ q=3 ∨ q=5 := by
    have hl : q∈([2,2,3,5]:List ℕ) := prime_mem_factors hq _ (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
      rcases hr with rfl|rfl|rfl <;> norm_num1) (by simpa using hdiv)
    simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] using hl
  rcases this with rfl|rfl|rfl <;> assumption

theorem both_orders :
    orderOf (2 : ZMod 61)=60 ∧ orderOf (2 : ZMod 1321)=60 := by
  constructor <;> apply order_sixty <;> reduce_mod_char <;> decide

/-- The primitive class fills the whole component; every proper descendant
of either root is absent from the binary source throughout a progression. -/
theorem clean_same_order (j : ℕ) :
    let m := 61^2*1321^2*(3*7*31*83*331*661)
    let S : Finset ℕ := {3,7,31,61,83,331,661,1321}
    (∀ q ∈ S, q.Prime) ∧
    61+1=2*31 ∧ 1321+1=2*661 ∧ 661+1=2*331 ∧
    331+1=4*83 ∧ 83+1=4*3*7 ∧ 3+1=2^2 ∧ 7+1=2^3 ∧ 31+1=2^5 ∧
    Nat.gcd (2^(30+j*Nat.totient m)+1) m = 61*1321 ∧
    (61*1321)*(∏ p ∈ S, (p+1))=2^17*∏ p ∈ S,p := by
  dsimp only
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,?_,by decide⟩
  · intro q h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
  · let m := 61^2*1321^2*(3*7*31*83*331*661)
    change Nat.gcd (2^(30+j*Nat.totient m)+1) m = _
    have cycle : Nat.ModEq m (2^(j*Nat.totient m)) 1 := by
      rw [Nat.mul_comm j,pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_totient (show Nat.Coprime 2 m by decide)).pow j
    have agree : Nat.ModEq m (2^(30+j*Nat.totient m)+1) (2^30+1) := by
      rw [pow_add]
      simpa only [mul_one] using (Nat.ModEq.refl (2^30) |>.mul cycle).add_right 1
    exact agree.gcd_eq.trans (by decide)

theorem prime_order_sixty_iff {p : ℕ} (prime : p.Prime) :
    orderOf (2 : ZMod p) = 60 ↔ p=61 ∨ p=1321 := by
  refine ⟨fun ord => ?_,fun pr=>?_⟩
  · let _ : Fact p.Prime := ⟨prime⟩
    have pow60 : (2 : ZMod p)^60=1 := by rw [←ord]; exact pow_orderOf_eq_one _
    have impossible (e : ℕ) (eq : (2 : ZMod p)^e=1) (ne : ¬ 60∣e) : False :=
      ne (ord ▸ orderOf_dvd_of_pow_eq_one eq)
    have eqsq : ((2 : ZMod p)^30)^2=1 := by simpa only [←pow_mul] using pow60
    have eqneg := (sq_eq_one_iff.mp eqsq).resolve_left (fun eq => impossible 30 eq (by decide))
    have sd : p∣2^30+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
      rw [eqneg]
      norm_num
    have hm : p∈([5,5,13,41,61,1321]:List ℕ) := prime_mem_factors prime _ (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl <;> norm_num1) (by
        rw [show ([5,5,13,41,61,1321]:List ℕ).prod = 2^30+1 by decide]
        exact sd)
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · exact (impossible 4 (by reduce_mod_char) (by decide)).elim
    · exact (impossible 12 (by reduce_mod_char) (by decide)).elim
    · exact (impossible 20 (by reduce_mod_char) (by decide)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases pr with rfl|rfl
    · exact both_orders.1
    · exact both_orders.2

private theorem rhs_val {a c : ℕ} {S : Finset ℕ} (hc : 0<c)
    (pr : ∀ p ∈ S, p.Prime) {q : ℕ} (odd : q≠2) :
    ((2*(2^a*c))*(∏ p ∈ S,p)).factorization q
      = c.factorization q + if q∈S then 1 else 0 := by
  have hpos : 0 < ∏ p ∈ S,p := Finset.prod_pos (fun p h=>(pr p h).pos)
  rw [Nat.factorization_mul (by positivity) hpos.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne odd,Finsupp.single_eq_of_ne odd,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val pr]
  simp

private theorem pow_into_core {a c q k : ℕ} {S : Finset ℕ}
    (hc : 0<c) (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c) (qp : q.Prime) (qo : q≠2)
    (k2 : 2≤k) (h : q^k ∣ (2*(2^a*c))*(∏ p∈S,p)) : q^k∣c := by
  have hp : 0 < ∏ p∈S,p := Finset.prod_pos fun p h=>(pr p h).1.pos
  have v := (qp.pow_dvd_iff_le_factorization (by positivity)).mp h
  rw [rhs_val hc (fun p h=>(pr p h).1) qo] at v
  apply (qp.pow_dvd_iff_le_factorization hc.ne').mpr
  by_cases hm : q∈S
  · have nd : ¬q∣c := fun d => (pr q hm).2 (dvd_mul_of_dvd_right d _)
    rw [Nat.factorization_eq_zero_of_not_dvd nd,if_pos hm] at v
    omega
  · simpa [hm] using v

private theorem simple_or_square {a c q : ℕ} {S : Finset ℕ}
    (hc : 0<c) (powerful : ∀ r∈c.primeFactors,2≤c.factorization r)
    (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c) (qp : q.Prime) (qo : q≠2)
    (h : q∣(2*(2^a*c))*(∏ p∈S,p)) : q∈S ∨ q^2∣c := by
  by_cases hm : q∈S
  · exact Or.inl hm
  right
  apply (qp.pow_dvd_iff_le_factorization hc.ne').mpr
  apply powerful
  have hp : 0 < ∏ p∈S,p := Finset.prod_pos fun p h=>(pr p h).1.pos
  have v := qp.factorization_pos_of_dvd (by positivity) h
  rw [rhs_val hc (fun p h=>(pr p h).1) qo, if_neg hm, Nat.add_zero] at v
  apply Nat.mem_primeFactors.mpr
  refine ⟨qp,?_,hc.ne'⟩
  by_contra nd
  rw [Nat.factorization_eq_zero_of_not_dvd nd] at v
  omega


private theorem joinFactors {D E c : ℕ} (cop : D.Coprime E) (hD : D ∣ c) (hE : E ∣ c) :
    D*E ∣ c := cop.mul_dvd_of_dvd_of_dvd hD hE

/-- Every odd multiple of thirty forces either three copies of seven or
powerful blockers on the three otherwise disjoint paths to seven. The
listed divisors include the two seed copies of five. -/
theorem forced_divisors {a c t : ℕ} {S : Finset ℕ}
    (hc : Odd c) (powc : ∀ p∈c.primeFactors,2≤c.factorization p)
    (ot : Odd t) (at30 : a=30*t)
    (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
       (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) :
    ∃ D ∈ ({8575, 207025, 2059225, 7102225, 8439025, 29106025, 134212225, 289510225, 462895225, 535228225, 1845991225, 2137675225, 4604301025, 7372798225, 18361605025, 73335348025} : Finset ℕ), D ∣ c := by
  have ha : 0<a := at30 ▸ Nat.mul_pos (by decide) ot.pos
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.sigma_power_two_times ha hc] at bal
  let R := (2*(2^a*c))*(∏ p∈S,p)
  have seed : 2^30+1 ∣ R := by
    have h : (2:ℕ)^30+1 ∣ 2^a+1 := by
      rw [at30,pow_mul]
      simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow ((2:ℕ)^30) 1
    exact h.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_of_eq bal)))
  have sh : (∏ p∈S,(1+p)) ∣ R := (dvd_mul_left _ _).trans (dvd_of_eq bal)
  have edge {p q : ℕ} (h : p∈S) (d : q∣1+p) : q∣R :=
    d.trans ((Finset.dvd_prod_of_mem (fun p:ℕ=>1+p) h).trans sh)
  have sq {q : ℕ} (p : q.Prime) (o : q≠2) (d : q∣R) : q∈S ∨ q^2∣c :=
    simple_or_square hc.pos powc pr p o d
  have five : 25∣c := pow_into_core hc.pos pr (by decide : Nat.Prime 5) (by decide)
    (by decide : 2≤2) ((show 5^2∣2^30+1 by decide).trans seed)
  have seven (Q : Finset ℕ) (k : ℕ) (sub : Q⊆S) (k2 : 2≤k)
      (cost : 7^k ∣ ∏ p∈Q,(1+p)) : 7^k∣c :=
    pow_into_core hc.pos pr (by decide) (by decide) k2
      (cost.trans ((Finset.prod_dvd_prod_of_subset Q S (fun p:ℕ=>1+p) sub).trans sh))
  have p13 := sq (by norm_num1 : Nat.Prime 13) (by decide) ((show 13∣2^30+1 by decide).trans seed)
  have p41 := sq (by norm_num1 : Nat.Prime 41) (by decide) ((show 41∣2^30+1 by decide).trans seed)
  have p83 : 83∈S ∨ 1321^2∣c ∨ 661^2∣c ∨ 331^2∣c ∨ 83^2∣c := by
    rcases sq (by norm_num1 : Nat.Prime 1321) (by decide)
      ((show 1321∣2^30+1 by decide).trans seed) with h | d
    · rcases sq (by norm_num1 : Nat.Prime 661) (by decide) (edge h (by decide)) with h | d
      · rcases sq (by norm_num1 : Nat.Prime 331) (by decide) (edge h (by decide)) with h | d
        · rcases sq (by norm_num1 : Nat.Prime 83) (by decide) (edge h (by decide)) with h | d <;> tauto
        · tauto
      · tauto
    · tauto
  have hit13_41 (h13 : 13∈S) (h41 : 41∈S) : 7^2∣c :=
    seven {13,41} 2 (by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption) (by decide) (by decide)
  have hit13_83 (h13 : 13∈S) (h83 : 83∈S) : 7^2∣c :=
    seven {13,83} 2 (by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption) (by decide) (by decide)
  have hit41_83 (h41 : 41∈S) (h83 : 83∈S) : 7^2∣c :=
    seven {41,83} 2 (by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption) (by decide) (by decide)
  have hit13_41_83 (h13 : 13∈S) (h41 : 41∈S) (h83 : 83∈S) : 7^3∣c :=
    seven {13,41,83} 3 (by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption) (by decide) (by decide)
  rcases p13 with h13|d13 <;> rcases p41 with h41|d41 <;> rcases p83 with h83|d1321|d661|d331|d83
  · exact ⟨8575,by decide,(joinFactors (D:=25) (E:=343) (by decide) five (hit13_41_83 h13 h41 h83))⟩
  · exact ⟨2137675225,by decide,(joinFactors (D:=1225) (E:=1745041) (by decide) (joinFactors (D:=25) (E:=49) (by decide) five (hit13_41 h13 h41)) d1321)⟩
  · exact ⟨535228225,by decide,(joinFactors (D:=1225) (E:=436921) (by decide) (joinFactors (D:=25) (E:=49) (by decide) five (hit13_41 h13 h41)) d661)⟩
  · exact ⟨134212225,by decide,(joinFactors (D:=1225) (E:=109561) (by decide) (joinFactors (D:=25) (E:=49) (by decide) five (hit13_41 h13 h41)) d331)⟩
  · exact ⟨8439025,by decide,(joinFactors (D:=1225) (E:=6889) (by decide) (joinFactors (D:=25) (E:=49) (by decide) five (hit13_41 h13 h41)) d83)⟩
  · exact ⟨2059225,by decide,(joinFactors (D:=1225) (E:=1681) (by decide) (joinFactors (D:=25) (E:=49) (by decide) five (hit13_83 h13 h83)) d41)⟩
  · exact ⟨73335348025,by decide,(joinFactors (D:=42025) (E:=1745041) (by decide) (joinFactors (D:=25) (E:=1681) (by decide) five d41) d1321)⟩
  · exact ⟨18361605025,by decide,(joinFactors (D:=42025) (E:=436921) (by decide) (joinFactors (D:=25) (E:=1681) (by decide) five d41) d661)⟩
  · exact ⟨4604301025,by decide,(joinFactors (D:=42025) (E:=109561) (by decide) (joinFactors (D:=25) (E:=1681) (by decide) five d41) d331)⟩
  · exact ⟨289510225,by decide,(joinFactors (D:=42025) (E:=6889) (by decide) (joinFactors (D:=25) (E:=1681) (by decide) five d41) d83)⟩
  · exact ⟨207025,by decide,(joinFactors (D:=1225) (E:=169) (by decide) (joinFactors (D:=25) (E:=49) (by decide) five (hit41_83 h41 h83)) d13)⟩
  · exact ⟨7372798225,by decide,(joinFactors (D:=4225) (E:=1745041) (by decide) (joinFactors (D:=25) (E:=169) (by decide) five d13) d1321)⟩
  · exact ⟨1845991225,by decide,(joinFactors (D:=4225) (E:=436921) (by decide) (joinFactors (D:=25) (E:=169) (by decide) five d13) d661)⟩
  · exact ⟨462895225,by decide,(joinFactors (D:=4225) (E:=109561) (by decide) (joinFactors (D:=25) (E:=169) (by decide) five d13) d331)⟩
  · exact ⟨29106025,by decide,(joinFactors (D:=4225) (E:=6889) (by decide) (joinFactors (D:=25) (E:=169) (by decide) five d13) d83)⟩
  · exact ⟨7102225,by decide,(joinFactors (D:=4225) (E:=1681) (by decide) (joinFactors (D:=25) (E:=169) (by decide) five d13) d41)⟩
  · exact ⟨7102225,by decide,(joinFactors (D:=4225) (E:=1681) (by decide) (joinFactors (D:=25) (E:=169) (by decide) five d13) d41)⟩
  · exact ⟨7102225,by decide,(joinFactors (D:=4225) (E:=1681) (by decide) (joinFactors (D:=25) (E:=169) (by decide) five d13) d41)⟩
  · exact ⟨7102225,by decide,(joinFactors (D:=4225) (E:=1681) (by decide) (joinFactors (D:=25) (E:=169) (by decide) five d13) d41)⟩
  · exact ⟨7102225,by decide,(joinFactors (D:=4225) (E:=1681) (by decide) (joinFactors (D:=25) (E:=169) (by decide) five d13) d41)⟩

set_option maxRecDepth 8192 in
theorem core_floor {a c t : ℕ} {S : Finset ℕ}
    (hc : Odd c) (powc : ∀ p∈c.primeFactors,2≤c.factorization p)
    (ot : Odd t) (at30 : a=30*t) (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
       (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) :
    8575 ≤ c ∧ 5 ≤ c.primeFactorsList.length := by
  obtain ⟨D,hD,div⟩ := forced_divisors hc powc ot at30 pr bal
  have count (d : ℕ) (L : List ℕ) (e : L.prod=d)
      (prime : L.all (fun p => decide p.Prime)=true) (length : 5≤L.length) :
      5≤d.primeFactorsList.length := by
    have h := Nat.primeFactorsList_unique e
      (fun p hp => of_decide_eq_true (List.all_eq_true.mp prime p hp))
    exact length.trans_eq h.length_eq
  have floor (d : ℕ) (h : d ∈ ({8575, 207025, 2059225, 7102225, 8439025, 29106025, 134212225, 289510225, 462895225, 535228225, 1845991225, 2137675225, 4604301025, 7372798225, 18361605025, 73335348025}: Finset ℕ)) :
      8575≤d ∧ 5≤d.primeFactorsList.length := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,count _ [5, 5, 7, 7, 7] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 7, 7, 13, 13] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 7, 7, 41, 41] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 13, 13, 41, 41] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 7, 7, 83, 83] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 13, 13, 83, 83] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 7, 7, 331, 331] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 41, 41, 83, 83] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 13, 13, 331, 331] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 7, 7, 661, 661] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 13, 13, 661, 661] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 7, 7, 1321, 1321] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 41, 41, 331, 331] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 13, 13, 1321, 1321] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 41, 41, 661, 661] (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide,count _ [5, 5, 41, 41, 1321, 1321] (by decide) (by decide) (by decide)⟩
  have size := floor D hD
  exact ⟨size.1.trans (Nat.le_of_dvd hc.pos div),
    size.2.trans (Nat.primeFactorsList_sublist_of_dvd div hc.pos.ne').length_le⟩



theorem cost_eight (v f s x y z : ℕ) (f2 : 2 ≤ f)
    (alternatives : 3 ≤ s ∨ (2 ≤ s ∧ (2≤x ∨ 2≤y ∨ 2≤z)) ∨
      (2≤x ∧ 2≤y) ∨ (2≤x ∧ 2≤z) ∨ (2≤y ∧ 2≤z))
    (fiveTwo : f=2 → 2≤x ∧ x≠2 ∧ s≠2)
    (fiveThree : f=3 → 2≤v)
    (twoParents : y=0 → z=0 → 2≤v)
    (left : x=3 → y=0 → 2 ≤ s)
    (right : x=3 → z=0 → 2 ≤ s) :
    8≤v+f+s+x+y+z := by
  by_contra! small
  obtain h|h|h : f=2 ∨ f=3 ∨ 4 ≤ f := by omega
  · obtain ⟨hx,ne,ns⟩ := fiveTwo h
    by_cases a : x=3
    · by_cases b : y=0
      · have := left a b; omega
      · by_cases q : z=0
        · have := right a q; omega
        · omega
    · omega
  · have := fiveThree h
    omega
  · by_cases b : y=0
    · by_cases q : z=0
      · have := twoParents b q; omega
      · omega
    · omega

private theorem subcost (c : ℕ) (L : Finset ℕ) :
    ∑ r∈L,c.factorization r ≤ c.primeFactorsList.length := by
  rw [←ArithmeticFunction.cardFactors_apply,ArithmeticFunction.cardFactors_eq_sum_factorization]
  change _ ≤ ∑ r ∈ c.primeFactors, c.factorization r
  calc
    _ ≤ ∑ r ∈ L ∪ c.primeFactors, c.factorization r :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = _ := (Finset.sum_subset (Finset.subset_union_right (s₁ := L) (s₂ := c.primeFactors))
      (fun r _ h => Finsupp.notMem_support_iff.mp h)).symm

/-- Core shifts themselves force three additional prime occurrences beyond
the first forest-only lower bound. -/
theorem eight_core_occurrences {a c t : ℕ} {S : Finset ℕ}
    (hc : Odd c) (powc : ∀ p∈c.primeFactors,2≤c.factorization p)
    (ot : Odd t) (at30 : a=30*t) (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
       (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) : 8≤c.primeFactorsList.length := by
  obtain ⟨D,hD,dD⟩ := forced_divisors hc powc ot at30 pr bal
  have ha : 0<a := at30 ▸ Nat.mul_pos (by decide) ot.pos
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.sigma_power_two_times ha hc] at bal
  let R := (2*(2^a*c))*(∏ p∈S,p)
  let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  let P := ∏ q ∈ S, (1+q)
  let Z := c.factorization 83+c.factorization 331+c.factorization 661+c.factorization 1321
  have hM : (2:ℕ)^30+1 ∣ 2^a+1 := by
    rw [at30,pow_mul]
    simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow ((2:ℕ)^30) 1
  have joined {x y z q k : ℕ} (qp : q.Prime) (qo : q≠2) (k2 : 2≤k)
      (first : x∣2^30+1) (core : y∣C) (shifts : z∣P) (cost : q^k∣x*y*z) :
      k≤c.factorization q := by
    have div : q^k∣R := cost.trans (((mul_dvd_mul (mul_dvd_mul (first.trans hM) core) shifts)).trans
      (dvd_of_eq bal))
    exact (qp.pow_dvd_iff_le_factorization hc.pos.ne').mp (pow_into_core hc.pos pr qp qo k2 div)
  have fromCore {q e v : ℕ} (qp : q.Prime) (ep : 0<e) (eq : c.factorization q=e)
      (d : v∣1+q^e) : v∣C := by
    have qd : q∣c := by
      by_contra no
      have h := Nat.factorization_eq_zero_of_not_dvd no
      omega
    have mem := Nat.mem_primeFactors.mpr ⟨qp,qd,hc.pos.ne'⟩
    exact d.trans (eq ▸ Finset.dvd_prod_of_mem (fun u : ℕ => 1+u^c.factorization u) mem)
  have fromSimple {q : ℕ} (h : q∈S) : 1+q ∣ P := Finset.dvd_prod_of_mem _ h
  have fromSeed {x : ℕ} (d : x∣2^30+1) : x∣R :=
    (d.trans hM).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_of_eq bal)))
  have shifted {p q : ℕ} (h : p∈S) (d : q∣1+p) : q∣R :=
    d.trans ((fromSimple h).trans ((dvd_mul_left _ _).trans (dvd_of_eq bal)))
  have mustSimple {q : ℕ} (qp : q.Prime) (qo : q≠2) (div : q∣R)
      (e : c.factorization q=0) : q∈S := by
    rcases simple_or_square hc.pos powc pr qp qo div with h|h
    · exact h
    · have v := (qp.pow_dvd_iff_le_factorization hc.pos.ne').1 h
      omega
  have yZero (e : c.factorization 41=0) : 41∈S :=
    mustSimple (by norm_num1) (by decide) (fromSeed (by decide)) e
  have zZero (e : Z=0) : 83∈S := by
    dsimp only [Z] at e
    have r : 1321∈S := mustSimple (by norm_num1) (by decide) (fromSeed (by decide)) (by omega)
    have u : 661∈S := mustSimple (by norm_num1) (by decide) (shifted r (by decide)) (by omega)
    have v : 331∈S := mustSimple (by norm_num1) (by decide) (shifted u (by decide)) (by omega)
    exact mustSimple (by norm_num1) (by decide) (shifted v (by decide)) (by omega)
  have fiveTwo (e : c.factorization 5=2) :
      2≤c.factorization 13 ∧ c.factorization 13≠2 ∧ c.factorization 7≠2 := by
    have d13 : 13∣C := fromCore (by decide : Nat.Prime 5) (by decide) e (by decide)
    refine ⟨joined (x:=13) (y:=13) (z:=1) (by decide) (by decide) (by decide)
      (by decide) d13 (one_dvd _) (by decide),?_,?_⟩
    · intro h
      have x : 5∣C := fromCore (by decide : Nat.Prime 13) (by decide) h (by decide)
      have bad := joined (q:=5) (k:=3) (x:=25) (y:=5) (z:=1) (by decide) (by decide)
        (by decide) (by decide) x (one_dvd _) (by decide)
      omega
    · intro h
      have x : 5∣C := fromCore (by decide : Nat.Prime 7) (by decide) h (by decide)
      have bad := joined (q:=5) (k:=3) (x:=25) (y:=5) (z:=1) (by decide) (by decide)
        (by decide) (by decide) x (one_dvd _) (by decide)
      omega
  have fiveThree (e : c.factorization 5=3) : 2≤c.factorization 3 :=
    joined (x:=1) (y:=9) (z:=1) (by decide) (by decide) (by decide) (one_dvd _)
      (fromCore (by decide : Nat.Prime 5) (by decide) e (by decide)) (one_dvd _) (by decide)
  have twoSimple (y : c.factorization 41=0) (z : Z=0) : 2≤c.factorization 3 := by
    have sub : ({41,83}:Finset ℕ) ⊆ S := by
      intro q h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      · exact yZero y
      · exact zZero z
    have shifts : 9∣P := (show 9∣∏ q∈({41,83}:Finset ℕ),(1+q) by decide).trans
      (Finset.prod_dvd_prod_of_subset {41,83} S (fun q:ℕ=>1+q) sub)
    exact joined (x:=1) (y:=1) (z:=9) (by decide) (by decide) (by decide) (one_dvd _)
      (one_dvd _) shifts (by decide)
  have mixed {q : ℕ} (e : c.factorization 13=3) (qs : q∈S) (d : 7∣1+q) :
      2≤c.factorization 7 :=
    joined (x:=1) (y:=7) (z:=7) (by decide) (by decide) (by decide) (one_dvd _)
      (fromCore (by decide : Nat.Prime 13) (by decide) e (by decide))
      (d.trans (fromSimple qs)) (by decide)
  have twoFive : 2≤c.factorization 5 :=
    joined (x:=25) (y:=1) (z:=1) (by decide) (by decide) (by decide)
      (by decide) (one_dvd _) (one_dvd _) (by decide)
  have base {p k : ℕ} (qp : p.Prime) (div : p^k∣D) : k≤c.factorization p :=
    (qp.pow_dvd_iff_le_factorization hc.pos.ne').mp (div.trans dD)
  have alt : 3≤c.factorization 7 ∨
      (2≤c.factorization 7 ∧ (2≤c.factorization 13 ∨ 2≤c.factorization 41 ∨ 2≤Z)) ∨
      (2≤c.factorization 13 ∧ 2≤c.factorization 41) ∨ (2≤c.factorization 13 ∧ 2≤Z) ∨
      (2≤c.factorization 41 ∧ 2≤Z) := by
    dsimp only [Z]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hD
    rcases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have := base (k:=3) (by norm_num1 : Nat.Prime 7) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 7) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 7) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 13) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 7) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 41) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 13) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 41) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 7) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 83) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 13) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 83) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 7) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 331) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 41) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 83) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 13) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 331) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 7) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 661) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 13) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 661) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 7) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 1321) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 41) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 331) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 13) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 1321) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 41) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 661) (by decide)
      omega
    · have := base (k:=2) (by norm_num1 : Nat.Prime 41) (by decide)
      have := base (k:=2) (by norm_num1 : Nat.Prime 1321) (by decide)
      omega

  have eight := cost_eight _ _ _ _ _ Z twoFive alt fiveTwo fiveThree twoSimple
    (fun x y => mixed x (yZero y) (by decide)) (fun x z => mixed x (zZero z) (by decide))
  have upper := subcost c {3,5,7,13,41,83,331,661,1321}
  have expansion : ∑ r ∈ ({3,5,7,13,41,83,331,661,1321}:Finset ℕ), c.factorization r =
      c.factorization 3+c.factorization 5+c.factorization 7+c.factorization 13+
      c.factorization 41+Z := by
    dsimp only [Z]
    simp [Finset.sum_insert, Nat.add_left_comm, Nat.add_comm]
  exact eight.trans (expansion ▸ upper)



end OrderSixty
#print axioms OrderSixty.prime_order_sixty_iff
#print axioms OrderSixty.clean_same_order
#print axioms OrderSixty.forced_divisors
#print axioms OrderSixty.core_floor
#print axioms OrderSixty.eight_core_occurrences
