/-
The pointwise Assouad spectrum and the pointwise lower spectrum of a set at a point.
This file has the definitions and the first facts about covers by closed balls.

Käenmäki and Rutar defined the pointwise Assouad spectrum in "Tangents of invariant sets"
(arXiv:2309.11971, Section 1.3). For a set `K`, a point `x` of `K` and `0 < θ < 1` it is

  limsup as r → 0 of  log N_{r^(1/θ)} (B(x, r) ∩ K) / ((1/θ - 1) log (1/r)),

where `N_ρ (E)` is the least number of closed balls of radius `ρ` that cover `E`. With
`r = 2 ^ (-θ u)` the quotient is `logb 2 (N_{2^(-u)} (B(x, 2^(-θ u)) ∩ K)) / (u (1 - θ))`.
This is `scaleExponent K x θ u` below. The pointwise lower spectrum is the lower limit of the
same quotient.
-/
import Mathlib

open Set Filter Topology Metric

namespace Fractals.Pointwise

section Cover

variable {X : Type*} [PseudoMetricSpace X]

/-- `E` is covered by at most `n` closed balls of radius `r`. The centres are any points of the
space. -/
def CoveredBy (E : Set X) (r : ℝ) (n : ℕ) : Prop :=
  ∃ F : Finset X, F.card ≤ n ∧ E ⊆ ⋃ q ∈ F, closedBall q r

/-- The least number of closed balls of radius `r` that cover `E`. The value is `0` when no
finite family of such balls covers `E`. -/
noncomputable def covNum (E : Set X) (r : ℝ) : ℕ := sInf {n | CoveredBy E r n}

/-- The exponent of the two-scale count at the scale `u`: the logarithm to base 2 of the number
of balls of radius `2 ^ (-u)` that cover the part of `K` in the ball of radius `2 ^ (-θ u)`
about `x`, divided by `u (1 - θ)`. -/
noncomputable def scaleExponent (K : Set X) (x : X) (θ u : ℝ) : ℝ :=
  Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) / (u * (1 - θ))

/-- The pointwise Assouad spectrum of `K` at `x`, at the parameter `θ`. -/
noncomputable def assouadSpectrumAt (K : Set X) (x : X) (θ : ℝ) : ℝ :=
  limsup (scaleExponent K x θ) atTop

/-- The pointwise lower spectrum of `K` at `x`, at the parameter `θ`. -/
noncomputable def lowerSpectrumAt (K : Set X) (x : X) (θ : ℝ) : ℝ :=
  liminf (scaleExponent K x θ) atTop

theorem CoveredBy.mono {E : Set X} {r : ℝ} {n m : ℕ} (h : CoveredBy E r n) (hnm : n ≤ m) :
    CoveredBy E r m := by
  obtain ⟨F, hF, hE⟩ := h
  exact ⟨F, hF.trans hnm, hE⟩

theorem CoveredBy.subset {E E' : Set X} {r : ℝ} {n : ℕ} (h : CoveredBy E r n) (hE : E' ⊆ E) :
    CoveredBy E' r n := by
  obtain ⟨F, hF, hEF⟩ := h
  exact ⟨F, hF, hE.trans hEF⟩

theorem CoveredBy.radius_mono {E : Set X} {r r' : ℝ} {n : ℕ} (h : CoveredBy E r n)
    (hr : r ≤ r') : CoveredBy E r' n := by
  obtain ⟨F, hF, hEF⟩ := h
  exact ⟨F, hF, hEF.trans (iUnion₂_mono fun q _ => closedBall_subset_closedBall hr)⟩

theorem CoveredBy.union {A B : Set X} {r : ℝ} {n m : ℕ} (hA : CoveredBy A r n)
    (hB : CoveredBy B r m) : CoveredBy (A ∪ B) r (n + m) := by
  classical
  obtain ⟨F, hF, hAF⟩ := hA
  obtain ⟨G, hG, hBG⟩ := hB
  refine ⟨F ∪ G, (Finset.card_union_le F G).trans (Nat.add_le_add hF hG), ?_⟩
  rintro y (hy | hy)
  · obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp (hAF hy)
    exact mem_iUnion₂.mpr ⟨q, Finset.mem_union_left _ hq, hyq⟩
  · obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp (hBG hy)
    exact mem_iUnion₂.mpr ⟨q, Finset.mem_union_right _ hq, hyq⟩

/-- If each of the sets `A i`, `i ∈ s`, is covered by at most `n` balls, then their union is
covered by at most `s.card * n` balls. -/
theorem CoveredBy.biUnion {ι : Type*} (s : Finset ι) {A : ι → Set X} {r : ℝ} {n : ℕ}
    (h : ∀ i ∈ s, CoveredBy (A i) r n) : CoveredBy (⋃ i ∈ s, A i) r (s.card * n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.card_insert_of_notMem ha, Finset.set_biUnion_insert]
    exact (h1.union h2).mono (by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm])

theorem coveredBy_one_of_subset_closedBall {E : Set X} {p : X} {r : ℝ}
    (h : E ⊆ closedBall p r) : CoveredBy E r 1 :=
  ⟨{p}, by simp, by simpa using h⟩

theorem covNum_le {E : Set X} {r : ℝ} {n : ℕ} (h : CoveredBy E r n) : covNum E r ≤ n :=
  Nat.sInf_le h

theorem coveredBy_covNum {E : Set X} {r : ℝ} {n : ℕ} (h : CoveredBy E r n) :
    CoveredBy E r (covNum E r) :=
  Nat.sInf_mem (s := {n | CoveredBy E r n}) ⟨n, h⟩

/-- A lower bound for the covering number: every finite cover has at least `m` balls. -/
theorem le_covNum {E : Set X} {r : ℝ} {n m : ℕ} (h : CoveredBy E r n)
    (hm : ∀ F : Finset X, E ⊆ ⋃ q ∈ F, closedBall q r → m ≤ F.card) : m ≤ covNum E r := by
  obtain ⟨F, hF, hE⟩ := coveredBy_covNum h
  exact (hm F hE).trans hF

theorem covNum_mono {A B : Set X} {r : ℝ} {n : ℕ} (hAB : A ⊆ B) (hB : CoveredBy B r n) :
    covNum A r ≤ covNum B r :=
  covNum_le ((coveredBy_covNum hB).subset hAB)

theorem covNum_anti_radius {E : Set X} {r r' : ℝ} {n : ℕ} (h : CoveredBy E r n) (hr : r ≤ r') :
    covNum E r' ≤ covNum E r :=
  covNum_le ((coveredBy_covNum h).radius_mono hr)

theorem covNum_pos {E : Set X} {r : ℝ} {n : ℕ} (hE : E.Nonempty) (h : CoveredBy E r n) :
    0 < covNum E r := by
  obtain ⟨F, hF, hEF⟩ := coveredBy_covNum h
  obtain ⟨y, hy⟩ := hE
  obtain ⟨q, hq, -⟩ := mem_iUnion₂.mp (hEF hy)
  exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨q, hq⟩) hF

/-- A set of points with mutual distances greater than `2 r` gives a lower bound for every cover
by balls of radius `r`: each ball contains at most one of the points. -/
theorem card_le_of_separated {E : Set X} {r : ℝ} {S : Finset X} (hS : (S : Set X) ⊆ E)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * r < dist p q) {F : Finset X}
    (hF : E ⊆ ⋃ q ∈ F, closedBall q r) : S.card ≤ F.card := by
  classical
  have hex : ∀ p ∈ S, ∃ q ∈ F, p ∈ closedBall q r := fun p hp => by
    simpa using mem_iUnion₂.mp (hF (hS hp))
  choose! c hcF hc using hex
  refine Finset.card_le_card_of_injOn c (fun p hp => hcF p hp) ?_
  intro p hp q hq hpq
  by_contra hne
  have h1 : dist p (c p) ≤ r := mem_closedBall.mp (hc p hp)
  have h2 : dist q (c q) ≤ r := mem_closedBall.mp (hc q hq)
  have h3 : dist p q ≤ dist p (c p) + dist (c p) q := dist_triangle _ _ _
  have h4 : dist (c p) q = dist q (c q) := by rw [hpq, dist_comm]
  have := hsep p hp q hq hne
  linarith

end Cover

section Cube

variable {d : ℕ}

/-- In `Fin d → ℝ` with the maximum metric a closed ball is a cube. A cube of radius `R` is
covered by `(⌊R / r⌋₊ + 1) ^ d` cubes of radius `r`. -/
theorem closedBall_coveredBy (x : Fin d → ℝ) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    CoveredBy (closedBall x R) r ((⌊R / r⌋₊ + 1) ^ d) := by
  classical
  set q : ℕ := ⌊R / r⌋₊ + 1 with hq
  refine ⟨(Fintype.piFinset fun _ : Fin d => Finset.range q).image
      (fun j : Fin d → ℕ => fun i => x i - R + (2 * (j i : ℝ) + 1) * r), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp [Fintype.card_piFinset]
  · intro y hy
    rw [mem_closedBall, dist_pi_le_iff hR] at hy
    have key : ∀ i, ∃ j : ℕ, j < q ∧ |y i - (x i - R + (2 * (j : ℝ) + 1) * r)| ≤ r := by
      intro i
      have hi := hy i
      rw [Real.dist_eq, abs_le] at hi
      have h0 : 0 ≤ (y i - x i + R) / (2 * r) := div_nonneg (by linarith) (by linarith)
      refine ⟨⌊(y i - x i + R) / (2 * r)⌋₊, ?_, ?_⟩
      · rw [hq, Nat.lt_succ_iff]
        apply Nat.floor_le_floor
        rw [div_le_div_iff₀ (by linarith) hr]
        nlinarith [hi.2]
      · have h1 : (⌊(y i - x i + R) / (2 * r)⌋₊ : ℝ) ≤ (y i - x i + R) / (2 * r) :=
          Nat.floor_le h0
        have h2 : (y i - x i + R) / (2 * r) < ⌊(y i - x i + R) / (2 * r)⌋₊ + 1 :=
          Nat.lt_floor_add_one _
        rw [le_div_iff₀ (by linarith)] at h1
        rw [div_lt_iff₀ (by linarith)] at h2
        rw [abs_le]
        constructor <;> nlinarith
    choose j hj hjr using key
    refine mem_iUnion₂.mpr ⟨fun i => x i - R + (2 * (j i : ℝ) + 1) * r, ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
      simp [Fintype.mem_piFinset, hj]
    · rw [mem_closedBall, dist_pi_le_iff hr.le]
      intro i
      rw [Real.dist_eq]
      exact hjr i

/-- Refinement of a cover in `Fin d → ℝ`: a cover by `n` balls of radius `R` gives a cover by
`n * (⌊R / r⌋₊ + 1) ^ d` balls of radius `r`. -/
theorem CoveredBy.refine {E : Set (Fin d → ℝ)} {r R : ℝ} {n : ℕ} (h : CoveredBy E R n)
    (hr : 0 < r) (hR : 0 ≤ R) : CoveredBy E r (n * (⌊R / r⌋₊ + 1) ^ d) := by
  obtain ⟨F, hF, hE⟩ := h
  have h1 : CoveredBy (⋃ q ∈ F, closedBall q R) r (F.card * (⌊R / r⌋₊ + 1) ^ d) :=
    CoveredBy.biUnion F fun q _ => closedBall_coveredBy q hr hR
  exact (h1.subset hE).mono (Nat.mul_le_mul_right _ hF)

/-- A bounded set in `Fin d → ℝ` has a finite cover by balls of any positive radius. -/
theorem exists_coveredBy_of_isBounded {E : Set (Fin d → ℝ)} (hE : Bornology.IsBounded E)
    {r : ℝ} (hr : 0 < r) : ∃ n, CoveredBy E r n := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall (0 : Fin d → ℝ)
  have hR' : E ⊆ closedBall (0 : Fin d → ℝ) (max R 0) :=
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  exact ⟨_, (closedBall_coveredBy (0 : Fin d → ℝ) hr (le_max_right R 0)).subset hR'⟩

/-- The part of any set in a ball has a finite cover by balls of any positive radius. -/
theorem inter_closedBall_coveredBy (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) {r R : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) : CoveredBy (K ∩ closedBall x R) r ((⌊R / r⌋₊ + 1) ^ d) :=
  (closedBall_coveredBy x hr hR).subset inter_subset_right

end Cube

end Fractals.Pointwise
