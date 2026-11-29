import OMAReductions.R_Erdos101_erdos_101_R13
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # A counterexample to the polar incidence step R13.H2 of Erdős 101

The points of P lie on four rays through the origin. An affine line of the form
p · q = 1 meets each ray at most once. Choose Q as the image of a four-dimensional
integer box. Moving coordinate i preserves X + iY and yields distinct points of Q,
so every point of P lies on at least m + 1 of the selected lines. Double counting
then gives |Q| ≥ |P|² / 400 for arbitrarily large |P|. The four rays themselves
are omitted by the polar line condition in H2. -/
namespace PolarCounterexample
open EuclideanGeometry Finset
open scoped Classical

abbrev Box (m : ℕ) := Fin 4 → Fin (m + 1)

def X {m : ℕ} (t : Box m) := 1 + (m - t 1) + 2 * (m - t 2) + 3 * (m - t 3)
def Y {m : ℕ} (t : Box m) : ℕ := (t 0 : ℕ) + t 1 + t 2 + t 3
def level {m : ℕ} (i : Fin 4) (t : Box m) := X t + (i : ℕ) * Y t
noncomputable def dual {m : ℕ} (t : Box m) : ℝ² := !₂[(X t : ℝ), (Y t : ℝ)]
noncomputable def ray (i : Fin 4) (v : ℝ) : ℝ² := !₂[1 / v, (i : ℕ) / v]
def hit (p q : ℝ²) := p 0 * q 0 + p 1 * q 1 = 1

private lemma xpos {m} (t : Box m) : 0 < X t := by simp [X]

private lemma vpos {m} (i : Fin 4) (t : Box m) : 0 < level i t :=
  Nat.add_pos_left (xpos t) _

private lemma vmax {m} (i : Fin 4) (t : Box m) : level i t < 18 * m + 2 := by
  have h0 := (t 0).isLt
  have h1 := (t 1).isLt
  have h2 := (t 2).isLt
  have h3 := (t 3).isLt
  fin_cases i <;> simp [level, X, Y] <;> omega

private lemma line_test (i : Fin 4) {v : ℝ} (hv : v ≠ 0) (q : ℝ²) :
    hit (ray i v) q ↔ q 0 + (i : ℕ) * q 1 = v := by
  simp [hit, ray]
  constructor <;> intro h <;> field_simp [hv] at * <;> linarith

private lemma incident {m} (i : Fin 4) (t : Box m) :
    hit (ray i (level i t)) (dual t) := by
  apply (line_test i (by exact_mod_cast (vpos i t).ne') _).mpr
  simp [dual, level]

private lemma fixed_level {m} (i : Fin 4) (t : Box m) (s : Fin (m + 1)) :
    level i (Function.update t i s) = level i t := by
  have hs := s.isLt
  have h0 := (t 0).isLt
  have h1 := (t 1).isLt
  have h2 := (t 2).isLt
  have h3 := (t 3).isLt
  fin_cases i <;> simp +decide [level, X, Y] <;> omega

private lemma moving {m} (i : Fin 4) (t : Box m) :
    Function.Injective (fun s => dual (Function.update t i s)) := by
  intro x y eq
  have hy := congrArg (fun q : ℝ² => q 1) eq
  change (Y (Function.update t i x) : ℝ) = (Y (Function.update t i y) : ℝ) at hy
  have hn : Y (Function.update t i x) = Y (Function.update t i y) := by exact_mod_cast hy
  apply Fin.ext
  fin_cases i <;> simp +decide [Y] at hn <;> omega

private lemma ray_direction {i j : Fin 4} {u v : ℝ} (hu : u ≠ 0)
    (h : ray i u = ray j v) : i = j := by
  have h0 := congrArg (fun z : ℝ² => z 0) h
  have h1 := congrArg (fun z : ℝ² => z 1) h
  simp [ray] at h0 h1
  subst v
  apply Fin.ext
  field_simp [hu] at h1
  exact_mod_cast h1

end PolarCounterexample

open EuclideanGeometry Finset PolarCounterexample
open scoped Classical

theorem OMA.disproof : ¬ OMA.R_Erdos101_erdos_101_R13.H2 := by
  classical
  intro bound
  obtain ⟨m, apply_bound⟩ := bound (1 / 400) (by norm_num)
  let H := fun it : Fin 4 × Box m => ray it.1 (level it.1 it.2)
  let P := univ.image H
  let Q := univ.image (dual (m := m))
  let seed := fun s : Fin (m + 1) => (![s, 0, 0, 0] : Box m)
  -- Distinct levels on the second ray give arbitrarily large point sets.
  have size_lower : m ≤ P.card := by
    have inj : Function.Injective (fun s => H (1, seed s)) := by
      intro x y he
      have he0 := congrArg (fun p : ℝ² => p 0) he
      simp [H, seed, ray, level, X, Y] at he0
      apply Fin.ext
      exact_mod_cast he0
    have sub : univ.image (fun s => H (1, seed s)) ⊆ P := by
      intro p hp
      obtain ⟨s, _, rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
    have h := card_le_card sub
    rw [card_image_of_injective _ inj] at h
    simp at h
    omega
  have size_upper : P.card ≤ 80 * (m + 1) := by
    let G := fun v : Fin 4 × Fin (18 * m + 2) => ray v.1 (v.2 : ℕ)
    have sub : P ⊆ univ.image G := by
      intro p hp
      obtain ⟨⟨i, t⟩, _, rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨(i, ⟨level i t, vmax i t⟩), mem_univ _, rfl⟩
    have h := (card_le_card sub).trans card_image_le
    simp at h
    omega
  have cap (q : ℝ²) : (P.filter (fun p => hit p q)).card ≤ 4 := by
    let f := fun i : Fin 4 => ray i (q 0 + (i : ℕ) * q 1)
    have sub : P.filter (fun p => hit p q) ⊆ univ.image f := by
      intro p hp
      obtain ⟨hp, hpq⟩ := mem_filter.mp hp
      obtain ⟨⟨i, t⟩, _, rfl⟩ := mem_image.mp hp
      have hv : ((level i t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (vpos i t).ne'
      have ev := (line_test i hv q).mp hpq
      exact mem_image.mpr ⟨i, mem_univ _, by simp [H, f, ev]⟩
    simpa using (card_le_card sub).trans card_image_le
  have exact_four (q : ℝ²) (hq : q ∈ Q) : (P.filter (fun p => hit p q)).card = 4 := by
    apply le_antisymm (cap q)
    obtain ⟨t, _, rfl⟩ := mem_image.mp hq
    let f := fun i : Fin 4 => H (i, t)
    have inj : Function.Injective f := fun i j e =>
      ray_direction (by exact_mod_cast (vpos i t).ne') e
    have sub : univ.image f ⊆ P.filter (fun p => hit p (dual t)) := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(i, t), mem_univ _, rfl⟩, incident i t⟩
    simpa [card_image_of_injective _ inj] using card_le_card sub
  -- Each point is incident with a whole coordinate fiber of the generating box.
  have fibers (p : ℝ²) (hp : p ∈ P) : m + 1 ≤ (Q.filter (hit p)).card := by
    obtain ⟨⟨i, t⟩, _, rfl⟩ := mem_image.mp hp
    have sub : univ.image (fun s => dual (Function.update t i s)) ⊆ Q.filter (hit (H (i, t))) := by
      intro q hq
      obtain ⟨s, _, rfl⟩ := mem_image.mp hq
      refine mem_filter.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, ?_⟩
      simpa [H, fixed_level] using incident i (Function.update t i s)
    simpa [card_image_of_injective _ (moving i t)] using card_le_card sub
  have incidence : P.card * (m + 1) ≤ Q.card * 4 := by
    calc
      _ = ∑ _p ∈ P, (m + 1) := by simp
      _ ≤ ∑ p ∈ P, (Q.filter (hit p)).card := sum_le_sum fibers
      _ = ∑ q ∈ Q, (P.filter fun p => hit p q).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow hit
      _ = _ := by rw [sum_congr rfl exact_four]; simp
  have min_real (p : ℝ²) (hp : p ∈ P) : (1 / 400 : ℝ) * P.card ≤ (Q.filter (hit p)).card := by
    have h : P.card ≤ 400 * (Q.filter (hit p)).card := by
      have := fibers p hp
      omega
    have hr : (P.card : ℝ) ≤ 400 * ((Q.filter (hit p)).card : ℝ) := by exact_mod_cast h
    linarith
  have impossible := apply_bound P Q size_lower cap exact_four min_real
  have hsq : P.card ^ 2 ≤ 400 * Q.card := by
    have h := Nat.mul_le_mul_left P.card size_upper
    nlinarith only [h, incidence, Nat.zero_le Q.card]
  have hr : (P.card : ℝ)^2 ≤ 400 * (Q.card : ℝ) := by exact_mod_cast hsq
  linarith
