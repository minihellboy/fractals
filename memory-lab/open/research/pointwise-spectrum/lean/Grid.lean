/-
Finite cubic grids in `Fin d → ℝ` with the maximum metric.

A grid has a corner `p`, a spacing `s` and `n` points on each axis. This file has the facts about
covers of one grid by closed balls: two upper bounds for the number of balls and one lower bound.
-/
import Fractals.Pointwise.Basic

open Set Filter Topology Metric

namespace Fractals.Pointwise

section Grid

variable {d : ℕ}

/-- The cubic grid with corner `p`, spacing `s` and `n` points on each axis. -/
def grid (p : Fin d → ℝ) (s : ℝ) (n : ℕ) : Set (Fin d → ℝ) :=
  {y | ∃ j : Fin d → ℕ, (∀ i, j i < n) ∧ y = p + s • (fun i => (j i : ℝ))}

/-- The grid is the image of a finite set of index vectors. -/
theorem grid_eq_image (p : Fin d → ℝ) (s : ℝ) (n : ℕ) :
    grid p s n = (fun j : Fin d → ℕ => p + s • (fun i => (j i : ℝ))) ''
      ((Fintype.piFinset fun _ : Fin d => Finset.range n : Finset (Fin d → ℕ)) :
        Set (Fin d → ℕ)) := by
  ext y
  simp only [grid, mem_ofPred_eq, mem_image, Finset.mem_coe, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

/-- A grid is a finite set. -/
theorem grid_finite (p : Fin d → ℝ) (s : ℝ) (n : ℕ) : (grid p s n).Finite := by
  rw [grid_eq_image]
  exact (Finset.finite_toSet _).image _

/-- A grid with `n` points on each axis is covered by `n ^ d` balls of any radius `ρ ≥ 0`: the
centres are the points of the grid. -/
theorem grid_coveredBy_card (p : Fin d → ℝ) (s : ℝ) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    CoveredBy (grid p s n) ρ (n ^ d) := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin d => Finset.range n).image
      (fun j : Fin d → ℕ => p + s • (fun i => (j i : ℝ))), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp [Fintype.card_piFinset]
  · rintro y ⟨j, hj, rfl⟩
    refine mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr ⟨j, ?_, rfl⟩, mem_closedBall_self hρ⟩
    simp [Fintype.mem_piFinset, hj]

/-- Each coordinate of a point of the grid lies between the coordinate of the corner and the
coordinate of the corner plus the side of the grid. -/
theorem grid_coord {p : Fin d → ℝ} {s L : ℝ} {n : ℕ} {y : Fin d → ℝ} (hs : 0 ≤ s)
    (hL : ((n : ℝ) - 1) * s ≤ L) (hy : y ∈ grid p s n) (i : Fin d) :
    p i ≤ y i ∧ y i ≤ p i + L := by
  obtain ⟨j, hj, rfl⟩ := hy
  have h1 : (j i : ℝ) + 1 ≤ n := by exact_mod_cast hj i
  have h2 : 0 ≤ (j i : ℝ) := Nat.cast_nonneg _
  have h3 : s * (j i : ℝ) ≤ s * ((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · nlinarith [mul_nonneg hs h2]
  · nlinarith

/-- A grid lies in the closed ball about its corner with radius the side of the grid. -/
theorem grid_subset_closedBall {p : Fin d → ℝ} {s L : ℝ} {n : ℕ} (hs : 0 ≤ s) (hL0 : 0 ≤ L)
    (hL : ((n : ℝ) - 1) * s ≤ L) : grid p s n ⊆ closedBall p L := by
  intro y hy
  rw [mem_closedBall, dist_pi_le_iff hL0]
  intro i
  have h := grid_coord hs hL hy i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The lower bound for covers of a grid. If the radius `ρ` is at least the spacing `s`, then
every cover of the grid by closed balls of radius `ρ` has at least `(n s / (3 ρ)) ^ d` balls. -/
theorem grid_card_le_of_cover {p : Fin d → ℝ} {s ρ : ℝ} {n : ℕ} (hs : 0 < s) (hsρ : s ≤ ρ)
    {F : Finset (Fin d → ℝ)} (hF : grid p s n ⊆ ⋃ q ∈ F, closedBall q ρ) :
    ((n : ℝ) * s / (3 * ρ)) ^ d ≤ F.card := by
  classical
  have hρ : 0 < ρ := hs.trans_le hsρ
  -- The step `t` between the chosen points, counted in grid points.
  set t : ℕ := ⌊2 * ρ / s⌋₊ + 1 with ht
  have ht1 : 2 * ρ / s < t := by
    rw [ht]
    push_cast
    exact Nat.lt_floor_add_one _
  have ht2 : (t : ℝ) ≤ 3 * ρ / s := by
    have h0 : 0 ≤ 2 * ρ / s := by positivity
    have h1 : (⌊2 * ρ / s⌋₊ : ℝ) ≤ 2 * ρ / s := Nat.floor_le h0
    have h2 : 1 ≤ ρ / s := by
      rw [le_div_iff₀ hs]
      linarith
    have h3 : 3 * ρ / s = 2 * ρ / s + ρ / s := by ring
    rw [ht]
    push_cast
    linarith
  have htpos : (0 : ℝ) < t := by
    rw [ht]
    positivity
  have hts : 2 * ρ < t * s := by rwa [div_lt_iff₀ hs] at ht1
  have hts3 : (t : ℝ) * s ≤ 3 * ρ := by rwa [le_div_iff₀ hs] at ht2
  -- The number `q` of chosen points on each axis.
  set q : ℕ := ⌈(n : ℝ) / t⌉₊ with hq
  have hlq : ∀ l : ℕ, l < q → t * l < n := by
    intro l hl
    have h1 : (l : ℝ) < (n : ℝ) / t := Nat.lt_ceil.mp hl
    rw [lt_div_iff₀ htpos] at h1
    have h2 : ((t * l : ℕ) : ℝ) < n := by
      push_cast
      linarith
    exact_mod_cast h2
  -- The chosen points.
  let P : (Fin d → ℕ) → (Fin d → ℝ) := fun l => p + s • (fun i => ((t * l i : ℕ) : ℝ))
  have hsep : ∀ l l' : Fin d → ℕ, l ≠ l' → 2 * ρ < dist (P l) (P l') := by
    intro l l' hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h1 : dist (P l i) (P l' i) ≤ dist (P l) (P l') := dist_le_pi_dist _ _ i
    have h2 : dist (P l i) (P l' i) = t * s * |(l i : ℝ) - l' i| := by
      simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq]
      push_cast
      rw [show p i + s * ((t : ℝ) * (l i : ℝ)) - (p i + s * ((t : ℝ) * (l' i : ℝ)))
          = (t * s) * ((l i : ℝ) - l' i) by ring, abs_mul, abs_of_pos (by positivity)]
    have h3 : 1 ≤ |(l i : ℝ) - l' i| := by
      have h4 : (l i : ℤ) - (l' i : ℤ) ≠ 0 := by
        intro h0
        apply hi
        have : (l i : ℤ) = (l' i : ℤ) := by linarith
        exact_mod_cast this
      have h5 : (1 : ℤ) ≤ |(l i : ℤ) - (l' i : ℤ)| := Int.one_le_abs h4
      have h6 : ((1 : ℤ) : ℝ) ≤ ((|(l i : ℤ) - (l' i : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h5
      simpa using h6
    calc 2 * ρ < t * s := hts
      _ ≤ t * s * |(l i : ℝ) - l' i| := le_mul_of_one_le_right (by positivity) h3
      _ = dist (P l i) (P l' i) := h2.symm
      _ ≤ dist (P l) (P l') := h1
  have hinj : Function.Injective P := by
    intro l l' h
    by_contra hne
    have h1 := hsep l l' hne
    rw [h, dist_self] at h1
    linarith
  set T : Finset (Fin d → ℝ) := (Fintype.piFinset fun _ : Fin d => Finset.range q).image P
    with hT
  have hTcard : T.card = q ^ d := by
    rw [hT, Finset.card_image_of_injective _ hinj]
    simp [Fintype.card_piFinset]
  have hTsub : (T : Set (Fin d → ℝ)) ⊆ grid p s n := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hl' : ∀ i, l i < q := by simpa [Fintype.mem_piFinset] using hl
    exact ⟨fun i => t * l i, fun i => hlq _ (hl' i), rfl⟩
  have hTsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 * ρ < dist x y := by
    intro x hx y hy hxy
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.mp hy
    exact hsep l l' (fun h => hxy (by rw [h]))
  have hcard : T.card ≤ F.card := card_le_of_separated hTsub hTsep hF
  have hq1 : (n : ℝ) * s / (3 * ρ) ≤ q := by
    have h1 : (n : ℝ) / t ≤ q := Nat.le_ceil _
    have h2 : (n : ℝ) * s / (3 * ρ) ≤ (n : ℝ) / t := by
      rw [div_le_div_iff₀ (by positivity) htpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have h0 : 0 ≤ (n : ℝ) * s / (3 * ρ) := by positivity
  calc ((n : ℝ) * s / (3 * ρ)) ^ d ≤ (q : ℝ) ^ d := pow_le_pow_left₀ h0 hq1 d
    _ = (T.card : ℝ) := by rw [hTcard]; push_cast; rfl
    _ ≤ F.card := by exact_mod_cast hcard

end Grid

end Fractals.Pointwise
