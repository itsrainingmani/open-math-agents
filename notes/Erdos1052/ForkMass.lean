import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
import Mathlib

/-!
A bound for forks with two children whose Defant heights are separated
from their sizes. The rounding is performed at any fixed precision d.
-/

namespace ForkMass

theorem weighted_mul (f : ℕ → ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((x*y).primeFactorsList.map f).sum =
      (x.primeFactorsList.map f).sum + (y.primeFactorsList.map f).sum := by
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map f).sum_eq

theorem weighted_prod (f : ℕ → ℕ) (S : Finset ℕ) (g : ℕ → ℕ)
    (nz : ∀ p ∈ S, g p ≠ 0) :
    ((∏ p ∈ S, g p).primeFactorsList.map f).sum =
      ∑ p ∈ S, ((g p).primeFactorsList.map f).sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have hn : ∀ q ∈ S, g q ≠ 0 := fun q hq => nz q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert h, Finset.sum_insert h, weighted_mul f
      (nz p (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr hn), ih hn]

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

theorem list_round (d : ℕ) (l : List ℕ) :
    l.prod^d ≤ 2^(l.map (fun p => Nat.clog 2 (p^d))).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, mul_pow, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ih

theorem list_flag (l : List ℕ) (L : ℕ → ℕ) (flag : ℕ → Bool) :
    (l.map (fun p => L p + (if flag p then 1 else 0))).sum =
      (l.map L).sum + (l.filter flag).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    cases eqn : flag p <;> simp [eqn,ih] <;> omega

theorem branch_slots (S : Finset ℕ) (p : ℕ) (prime : ∀ r ∈ S, r.Prime) (flag : ℕ → Bool) :
    (S.filter (fun r => r ∣ 1+p ∧ flag r ∧
      ∃ s ∈ S, r < s ∧ s ∣ 1+p ∧ flag s)).card ≤
    ((1+p).primeFactorsList.filter flag).length - 1 := by
  classical
  let D := ((1+p).primeFactorsList.filter flag).toFinset
  let F := S.filter (fun r => r ∣ 1+p ∧ flag r ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p ∧ flag s)
  change F.card ≤ _
  have mem {r : ℕ} (hs : r ∈ S) (dv : r ∣ 1+p) (mr : flag r) : r ∈ D := by
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    exact ⟨(Nat.mem_primeFactorsList (by omega)).mpr ⟨prime r hs,dv⟩, mr⟩
  have sub : F ⊆ D := by
    intro r hr
    obtain ⟨hs,dv,mr,_⟩ := Finset.mem_filter.mp hr
    exact mem hs dv mr
  by_cases h : D.Nonempty
  · have miss : D.max' h ∉ F := by
      intro hx
      obtain ⟨_,_,_,s,hs,lt,dv,mr⟩ := Finset.mem_filter.mp hx
      exact lt.not_ge (Finset.le_max' D _ (mem hs dv mr))
    have strict : F ⊂ D := Finset.ssubset_iff_of_subset sub |>.mpr ⟨D.max' h, D.max'_mem h, miss⟩
    have lt := Finset.card_lt_card strict
    have bound := List.toFinset_card_le (l := (1+p).primeFactorsList.filter flag)
    change D.card ≤ _ at bound
    omega
  · have e : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have ef : F = ∅ := Finset.subset_empty.mp (e ▸ sub)
    simp [ef]

/-- Each smaller child counted here has a larger sibling, and both satisfy
2 q^d ≤ 2^(d h(q)). The bound is uniform in the binary exponent and simple support.
A parent may have any number of children. Counted branches may be nested. -/
theorem separated_siblings (h : ℕ → ℕ)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → h (x*y) = h x + h y)
    (two : h 2 = 1) (shift : ∀ p, p.Prime → 2 < p → h (p+1) = h p)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    (d : ℕ) (hd : 0 < d) {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hp : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    let flag := fun r : ℕ => Nat.clog 2 (r^d) < d*h r
    let w := fun n : ℕ => (n.primeFactorsList.map (fun p =>
       Nat.clog 2 (p^d) + (if flag p then 1 else 0))).sum
    let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
    (S.filter (fun r => flag r ∧ ∃ p ∈ S, r ∣ 1+p ∧
      ∃ s ∈ S, r < s ∧ s ∣ 1+p ∧ flag s)).card + w C + 1 ≤ d + w c := by
  classical
  intro flag w C
  let L := fun p : ℕ => Nat.clog 2 (p^d)
  let mark := fun p : ℕ => decide (flag p)
  let g := fun p : ℕ => L p + (if mark p then 1 else 0)
  have wshape (n : ℕ) : w n = (n.primeFactorsList.map g).sum := by simp [w,g,L,mark]
  have wmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : w (x*y) = w x + w y := by
    simpa only [wshape] using weighted_mul g hx hy
  have wprod (T : Finset ℕ) (f : ℕ → ℕ) (nz : ∀ p ∈ T, f p ≠ 0) :
      w (∏ p ∈ T, f p) = ∑ p ∈ T, w (f p) := by simpa only [wshape] using weighted_prod g T f nz
  have wprime {p : ℕ} (pr : p.Prime) : w p = g p := by simp [wshape,Nat.primeFactorsList_prime pr]
  have total (n : ℕ) : w n = (n.primeFactorsList.map L).sum + (n.primeFactorsList.filter mark).length := by
    rw [wshape]; exact list_flag n.primeFactorsList L mark
  have rounds (n : ℕ) (hn : n ≠ 0) : L n ≤ (n.primeFactorsList.map L).sum := by
    apply Nat.clog_le_of_le_pow
    simpa only [Nat.prod_primeFactorsList hn, L] using list_round d n.primeFactorsList
  have cap (n : ℕ) (hn : n ≠ 0) : L n ≤ d*h n := by
    apply Nat.clog_le_of_le_pow
    have hn' := Nat.pow_le_pow_left (bound n hn) d
    simpa only [← pow_mul, Nat.mul_comm (h n)] using hn'
  let row := fun p : ℕ => S.filter (fun r => r ∣ 1+p ∧ mark r ∧
    ∃ s ∈ S, r < s ∧ s ∣ 1+p ∧ mark s)
  have row_le (p : ℕ) (hs : p ∈ S) : w p + (row p).card ≤ w (1+p) := by
    have pr := (hp p hs).1
    let l := (1+p).primeFactorsList
    have positive (q : ℕ) (hq : q ∈ l) : q ≠ 0 := (Nat.prime_of_mem_primeFactorsList hq).ne_zero
    have count := branch_slots S p (fun r hr => (hp r hr).1) mark
    change (row p).card ≤ (l.filter mark).length - 1 at count
    have step : L p ≤ (l.map L).sum :=
      (Nat.clog_mono_right 2 (Nat.pow_le_pow_left (by omega : p ≤ 1+p) d)).trans (rounds (1+p) (by omega))
    have eqn : w (1+p) = (l.map L).sum + (l.filter mark).length := total (1+p)
    rw [wprime pr]
    by_cases none : (l.filter mark).length = 0
    · have unmarked (q : ℕ) (hq : q ∈ l) : L q = d*h q := by
        have hm : mark q = false := by
          by_contra! hne
          have hv : q ∈ l.filter mark := List.mem_filter.mpr ⟨hq,by simpa using hne⟩
          rw [List.length_eq_zero_iff.mp none] at hv
          exact List.not_mem_nil hv
        have hle := cap q (positive _ hq)
        have hnot : ¬ L q < d*h q := by simpa [mark,flag,L] using hm
        omega
      have map : (l.map L).sum = d*h (1+p) := by
        have em : l.map L = l.map (fun q => d*h q) := List.map_congr_left unmarked
        rw [em]
        have mulsum (ks : List ℕ) : (ks.map (fun q => d*h q)).sum = d*(ks.map h).sum := by
          induction ks with
          | nil => simp
          | cons q ks ih => simp [ih,Nat.mul_add]
        rw [mulsum, list_height h add l positive, Nat.prod_primeFactorsList (by omega : 1+p ≠ 0)]
      have sh : h (1+p) = h p := by rw [Nat.add_comm]; exact shift p pr (hp p hs).2
      have gc : g p ≤ d*h p := by
        have cp := cap p pr.ne_zero
        by_cases hflag : flag p
        · have q : L p < d*h p := hflag
          simp [g,mark,hflag]; omega
        · simp [g,mark,hflag]; omega
      rw [sh] at map
      omega
    · have gc : g p ≤ L p + 1 := by simp [g]; split <;> omega
      omega
  let F := S.filter (fun r => flag r ∧ ∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p ∧ flag s)
  have cover : F ⊆ S.biUnion row := by
    intro r hr
    obtain ⟨hs,mr,p,pp,dv,s,sp,lt,sdv,sm⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_biUnion.mpr ⟨p,pp,Finset.mem_filter.mpr
      ⟨hs,dv,by simpa [mark] using mr,s,sp,lt,sdv,by simpa [mark] using sm⟩⟩
  have cards : F.card ≤ ∑ p ∈ S, (row p).card :=
    (Finset.card_le_card cover).trans (Finset.card_biUnion_le ..)
  have cost := Finset.sum_le_sum row_le
  rw [Finset.sum_add_distrib] at cost
  have h2 : w 2 = d := by
    rw [wprime Nat.prime_two]
    simp [g,L,mark,flag,Nat.clog_pow 2 d (by decide),two]
  have hpw (k : ℕ) : w (2^k) = k*d := by
    induction k with
    | zero => simp [wshape]
    | succ n ih =>
      rw [pow_succ,wmul (by positivity) (by decide), h2, ih, Nat.succ_mul]
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
  change ((2^a+1)*C)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p) at bal
  have cc : C ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have ps : ∀ p ∈ S, p ≠ 0 := fun p m => (hp p m).1.ne_zero
  have ss : ∀ p ∈ S, 1+p ≠ 0 := fun p _ => by omega
  have rb := congrArg w bal
  rw [wmul (Nat.mul_ne_zero (by positivity) cc) (Finset.prod_ne_zero_iff.mpr ss),
    wmul (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (by positivity) hc.pos.ne')) (Finset.prod_ne_zero_iff.mpr ps),
    wmul (by positivity) cc, wmul (by decide : 2 ≠ 0) (Nat.mul_ne_zero (by positivity) hc.pos.ne'),
    wmul (by positivity) hc.pos.ne', h2, hpw, wprod S _ ss,
    wprod S (fun p => p) ps] at rb
  have lo : a*d < L (2^a+1) := by
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) hd.ne'
  have rs := rounds (2^a+1) (by positivity)
  have wz := total (2^a+1)
  change F.card + w C + 1 ≤ d+w c
  omega


theorem separated_iff {d h q : ℕ} (hq : q ≠ 0) :
    Nat.clog 2 (q^d) < h ↔ 2*q^d ≤ 2^h := by
  cases h with
  | zero =>
    have pos := Nat.pow_pos (Nat.pos_of_ne_zero hq) (n:=d)
    simp only [Nat.not_lt_zero, pow_zero, false_iff]
    omega
  | succ k =>
    rw [Nat.lt_succ_iff, Nat.clog_le_iff_le_pow (by decide : 1<2), pow_succ, Nat.mul_comm (2^k)]
    exact (Nat.mul_le_mul_left_iff (by decide : 0<2)).symm

/-- Separation is inherited by every ancestor. Hence an unseparated child
has a whole descendant tree with 2^(d h(q)) strictly below 2 q^d. -/
theorem separated_parent (h : ℕ → ℕ)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → h (x*y) = h x+h y)
    (bound : ∀ n, n ≠ 0 → n ≤ 2^(h n))
    (shift : ∀ p, p.Prime → 2 < p → h (p+1)=h p)
    {p q d : ℕ} (pp : p.Prime) (big : 2<p) (factor : q ∣ 1+p) (hq : 0<q)
    (cost : Nat.clog 2 (q^d) < d*h q) : Nat.clog 2 (p^d) < d*h p := by
  obtain ⟨k, eqn⟩ := factor
  have nz : k ≠ 0 := by rintro rfl; simp at eqn
  have hh : h p = h q + h k := by
    rw [← shift p pp big, Nat.add_comm p 1, eqn, add q k hq.ne' nz]
  have kbound : k^d ≤ 2^(d*h k) := by
    simpa only [← pow_mul, Nat.mul_comm (h k)] using Nat.pow_le_pow_left (bound k nz) d
  apply (separated_iff pp.ne_zero).mpr
  calc
    2*p^d ≤ 2*(q*k)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ = (2*q^d)*k^d := by rw [mul_pow,Nat.mul_assoc]
    _ ≤ 2^(d*h q)*2^(d*h k) := Nat.mul_le_mul ((separated_iff hq.ne').mp cost) kbound
    _ = 2^(d*h p) := by rw [hh,Nat.mul_add,pow_add]

end ForkMass
