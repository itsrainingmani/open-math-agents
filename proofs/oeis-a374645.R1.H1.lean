import OMAReductions.R_oeis_a374645_R1

namespace GreedyCoprime
open OMA.S_oeis_a374645

/-- A past term shares a prime with the last term and also has a prime
factor outside the last term. -/
private def Ready (l : List ℕ) : Prop :=
  ∃ t ∈ l.dropLast, 1 < t.gcd (l.getLastD 0) ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ ¬ p ∣ l.getLastD 0

private theorem divide_gcd {a b : ℕ} (h : 1 < a.gcd b) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b := by
  obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd h.ne'
  exact ⟨p, pp, pd.trans (Nat.gcd_dvd_left ..), pd.trans (Nat.gcd_dvd_right ..)⟩

private theorem feasible {l : List ℕ} (ready : Ready l) :
    {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ Ok l m}.Nonempty := by
  obtain ⟨t,tl,tx,p,pp,pt,px⟩ := ready
  let k := l.sum + 1
  let m := p ^ k
  have mp : 0 < m := pow_pos pp.pos _
  have mlarge : l.sum < m := ((Nat.lt_two_pow_self : l.sum < 2 ^ l.sum)).trans_le
    ((Nat.pow_le_pow_left pp.two_le _).trans
      (Nat.pow_le_pow_right pp.pos (show l.sum ≤ k by omega)))
  have pm : p ∣ m := dvd_pow_self _ (by dsimp [k]; omega)
  refine ⟨m,mp,fun h => mlarge.not_ge (List.le_sum_of_mem h),?_,t,tl,tx,?_⟩
  · exact ((pp.coprime_iff_not_dvd.mpr px).symm.pow_right _)
  · exact pp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd pm pt))

private theorem ready_append {l : List ℕ} {m : ℕ} (ok : Ok l m) :
    Ready (l ++ [m]) := by
  obtain ⟨cop,t,tl,tx,mt⟩ := ok
  obtain ⟨p,pp,pt,px⟩ := divide_gcd tx
  have pm : ¬ p ∣ m := by
    intro h
    exact pp.not_dvd_one (cop ▸ Nat.dvd_gcd px h)
  refine ⟨t,?_,?_,p,pp,pt,?_⟩
  · simpa using List.dropLast_subset l tl
  · simpa [Nat.gcd_comm] using mt
  · simpa using pm

private theorem invariant (n : ℕ) : (tab n).Nodup ∧ Ready (tab n) := by
  induction n with
  | zero =>
    refine ⟨by decide,6,by decide,by decide,3,by decide,by decide,by decide⟩
  | succ n ih =>
    let m := sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab n ∧ Ok (tab n) m}
    have hm : 1 ≤ m ∧ m ∉ tab n ∧ Ok (tab n) m := Nat.sInf_mem (feasible ih.2)
    change (tab n ++ [m]).Nodup ∧ Ready (tab n ++ [m])
    exact ⟨List.nodup_append.mpr ⟨ih.1,by simp,by
      intro x hx y hy eq
      have e : y = m := List.mem_singleton.mp hy
      exact hm.2.1 ((eq.trans e) ▸ hx)⟩,
      ready_append hm.2.2⟩

private theorem tab_length (n : ℕ) : (tab n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tab, List.length_append, ih]; simp

private theorem tab_prefix (i j : ℕ) (le : i ≤ j) : tab i <+: tab j := by
  induction j, le using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih =>
    rw [tab]
    exact ih.trans (List.prefix_append _ _)

theorem injective_step (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (eq : a i = a j) : i = j := by
  let n := max i j
  have ilt : i-1 < (tab (i-1)).length := by rw [tab_length]; omega
  have jlt : j-1 < (tab (j-1)).length := by rw [tab_length]; omega
  have ilt' : i-1 < (tab n).length := by rw [tab_length]; dsimp [n]; omega
  have jlt' : j-1 < (tab n).length := by rw [tab_length]; dsimp [n]; omega
  have ip := (tab_prefix (i-1) n (by dsimp [n]; omega)).getElem ilt
  have jp := (tab_prefix (j-1) n (by dsimp [n]; omega)).getElem jlt
  have vals : (tab n)[i-1] = (tab n)[j-1] := by
    rw [←ip,←jp]
    simpa only [a,List.getD_eq_getElem _ _ ilt,List.getD_eq_getElem _ _ jlt] using eq
  have same := (invariant n).1.getElem_inj_iff.mp vals
  omega

end GreedyCoprime

theorem OMA.solution : OMA.R_oeis_a374645_R1.H1 :=
  GreedyCoprime.injective_step
