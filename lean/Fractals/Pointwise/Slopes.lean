/-
The two conditions of the classification as bounds for two slopes.

Write `G θ = (1 - θ) * φ θ`. For a set with the spectrum `φ` the number of balls of radius
`r = 2 ^ (-u)` that cover the window of radius `R = 2 ^ (-θ u)` is about `2 ^ (u * G θ)`.

* Change the window size and keep the cell size: the count changes with the slope `-G'`.
  Between two parameters `η < θ` this slope is `winSlope φ η θ = (G η - G θ) / (θ - η)`.
* Change the cell size and keep the window size: the count changes with the slope `G - θ G'`.
  Between two parameters `η < θ` this slope is `resSlope φ η θ = (θ G η - η G θ) / (θ - η)`.

The two conditions of `Admissible` say: the first slope is at least `0` and the second slope is
at most `d` (`admissible_iff_slopes`).

The first slope has no upper bound. The estimate `twoRadius` of this slope from two window
sizes at one cell size has the limit `winSlope` when the exponents have limits
(`tendsto_twoRadius`), and this limit can be as large as one likes (`exists_twoRadius_gt`).
-/
import Fractals.Pointwise.Shape
import Fractals.Pointwise.Exact

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-- The slope of the count in the window size, between the parameters `η < θ`. -/
noncomputable def winSlope (φ : ℝ → ℝ) (η θ : ℝ) : ℝ :=
  ((1 - η) * φ η - (1 - θ) * φ θ) / (θ - η)

/-- The slope of the count in the cell size, between the parameters `η < θ`. -/
noncomputable def resSlope (φ : ℝ → ℝ) (η θ : ℝ) : ℝ :=
  (θ * ((1 - η) * φ η) - η * ((1 - θ) * φ θ)) / (θ - η)

/-- The second slope is the value at `η` plus `η` times the first slope. -/
theorem resSlope_eq_left {φ : ℝ → ℝ} {η θ : ℝ} (h : η ≠ θ) :
    resSlope φ η θ = (1 - η) * φ η + η * winSlope φ η θ := by
  have h1 : θ - η ≠ 0 := sub_ne_zero.mpr h.symm
  unfold resSlope winSlope
  field_simp
  ring

/-- The second slope is the value at `θ` plus `θ` times the first slope. -/
theorem resSlope_eq_right {φ : ℝ → ℝ} {η θ : ℝ} (h : η ≠ θ) :
    resSlope φ η θ = (1 - θ) * φ θ + θ * winSlope φ η θ := by
  have h1 : θ - η ≠ 0 := sub_ne_zero.mpr h.symm
  unfold resSlope winSlope
  field_simp
  ring

/-- The two conditions are bounds for the two slopes. -/
theorem admissible_iff_slopes {d : ℕ} {φ : ℝ → ℝ} :
    Admissible d φ ↔ (∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ φ θ ∧ φ θ ≤ d) ∧
      ∀ η ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1, η < θ →
        0 ≤ winSlope φ η θ ∧ resSlope φ η θ ≤ d := by
  constructor
  · intro h
    refine ⟨h.1, fun η hη θ hθ hηθ => ?_⟩
    have hpos : 0 < θ - η := sub_pos.mpr hηθ
    constructor
    · exact div_nonneg (sub_nonneg.mpr (h.first_le hη hθ hηθ.le)) hpos.le
    · unfold resSlope
      rw [div_le_iff₀ hpos]
      linarith [h.second_le hη hθ hηθ.le]
  · rintro ⟨h0, h⟩
    refine admissible_of_forall h0 (fun η hη θ hθ hηθ => ?_) (fun η hη θ hθ hηθ => ?_)
    · rcases hηθ.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hpos : 0 < θ - η := sub_pos.mpr hlt
        have h1 := (h η hη θ hθ hlt).1
        unfold winSlope at h1
        rw [le_div_iff₀ hpos] at h1
        linarith
    · rcases hηθ.eq_or_lt with rfl | hlt
      · linarith
      · have hpos : 0 < θ - η := sub_pos.mpr hlt
        have h1 := (h η hη θ hθ hlt).2
        unfold resSlope at h1
        rw [div_le_iff₀ hpos] at h1
        linarith

/-- The estimate from two window sizes at one cell size. -/
noncomputable def twoRadius {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X)
    (η θ u : ℝ) : ℝ :=
  (Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-u))) -
    Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)))) /
    ((θ - η) * u)

/-! ### Helper lemmas

The helper lemmas are in the namespace `Slopes`, so that their names do not meet the names in
other files. -/

namespace Slopes

/-- For `θ < 1` and `u > 0` the product `(1 - θ) * scaleExponent K x θ u` is the logarithm of
the count divided by `u`. -/
theorem one_sub_mul_scaleExponent {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X)
    {θ : ℝ} (hθ : θ < 1) {u : ℝ} (hu : 0 < u) :
    (1 - θ) * scaleExponent K x θ u =
      Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) / u := by
  have h : (1 - θ) ≠ 0 := by linarith
  unfold scaleExponent
  field_simp

/-- For `u > 0` the estimate from two window sizes is the first slope of the exponents at the
scale `u`. -/
theorem twoRadius_eq {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X) {η θ : ℝ}
    (hη1 : η < 1) (hθ1 : θ < 1) {u : ℝ} (hu : 0 < u) :
    twoRadius K x η θ u =
      ((1 - η) * scaleExponent K x η u - (1 - θ) * scaleExponent K x θ u) / (θ - η) := by
  rw [one_sub_mul_scaleExponent K x hη1 hu, one_sub_mul_scaleExponent K x hθ1 hu]
  unfold twoRadius
  rw [← sub_div, div_div, mul_comm u (θ - η)]

/-- The product `(1 - θ) * φ θ` for the function of `admissible_drop`. -/
theorem one_sub_mul_drop (D θ₀ : ℝ) {θ : ℝ} (hθ : θ < 1) :
    (1 - θ) * (D * max 0 (1 - θ / θ₀) / (1 - θ)) = D * max 0 (1 - θ / θ₀) := by
  have h : (1 - θ) ≠ 0 := by linarith
  field_simp

end Slopes

/-- If the exponents at `η` and `θ` have the limits `a` and `b`, then the estimate from two
window sizes has the limit `((1 - η) a - (1 - θ) b) / (θ - η)`. -/
theorem tendsto_twoRadius {X : Type*} [PseudoMetricSpace X] {K : Set X} {x : X}
    {η θ a b : ℝ} (hη1 : η < 1) (hθ1 : θ < 1) (hne : η ≠ θ)
    (ha : Tendsto (scaleExponent K x η) atTop (𝓝 a))
    (hb : Tendsto (scaleExponent K x θ) atTop (𝓝 b)) :
    Tendsto (twoRadius K x η θ) atTop (𝓝 (((1 - η) * a - (1 - θ) * b) / (θ - η))) := by
  have hden : θ - η ≠ 0 := sub_ne_zero.mpr hne.symm
  have h : Tendsto (fun u => ((1 - η) * scaleExponent K x η u -
      (1 - θ) * scaleExponent K x θ u) / (θ - η)) atTop
      (𝓝 (((1 - η) * a - (1 - θ) * b) / (θ - η))) :=
    ((ha.const_mul (1 - η)).sub (hb.const_mul (1 - θ))).div tendsto_const_nhds hden
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  exact (Slopes.twoRadius_eq K x hη1 hθ1 hu).symm

/-- The limit of the estimate from two window sizes is the first slope of the limit function. -/
theorem tendsto_twoRadius_winSlope {X : Type*} [PseudoMetricSpace X] {K : Set X} {x : X}
    {φ : ℝ → ℝ} {η θ : ℝ} (hη1 : η < 1) (hθ1 : θ < 1) (hne : η ≠ θ)
    (ha : Tendsto (scaleExponent K x η) atTop (𝓝 (φ η)))
    (hb : Tendsto (scaleExponent K x θ) atTop (𝓝 (φ θ))) :
    Tendsto (twoRadius K x η θ) atTop (𝓝 (winSlope φ η θ)) :=
  tendsto_twoRadius hη1 hθ1 hne ha hb

/-- The estimate from two window sizes can be as large as one likes, in every dimension
`d ≥ 1`. -/
theorem exists_twoRadius_gt (d : ℕ) [NeZero d] (M : ℝ) :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K.Countable ∧ (0 : Fin d → ℝ) ∈ K ∧
      ∃ η θ L : ℝ, 0 < η ∧ η < θ ∧ θ < 1 ∧ M < L ∧
        Tendsto (twoRadius K 0 η θ) atTop (𝓝 L) := by
  have hM : 0 < |M| + 2 := by positivity
  set θ₀ : ℝ := 1 / (|M| + 2) with hθ₀def
  have hθ₀pos : 0 < θ₀ := by positivity
  have hθ₀lt : θ₀ < 1 := by
    rw [hθ₀def, div_lt_one hM]
    linarith [abs_nonneg M]
  have hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1 := ⟨hθ₀pos, hθ₀lt⟩
  have hadm := admissible_drop d hθ₀
  obtain ⟨K, hc, hcount, hK0, -, hK⟩ :=
    exists_compact_countable_exact_spectrum d _ hadm.1 hadm.2.1 hadm.2.2
  have hη : θ₀ / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hθ : 2 * θ₀ / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨K, hc, hcount, hK0, θ₀ / 3, 2 * θ₀ / 3, _, hη.1, by linarith, hθ.2, ?_,
    tendsto_twoRadius hη.2 hθ.2 (by linarith) (hK _ hη) (hK _ hθ)⟩
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have e1 : θ₀ / 3 / θ₀ = 1 / 3 := by field_simp
  have e2 : 2 * θ₀ / 3 / θ₀ = 2 / 3 := by field_simp
  have m1 : max (0 : ℝ) (1 - 1 / 3) = 2 / 3 := by norm_num
  have m2 : max (0 : ℝ) (1 - 2 / 3) = 1 / 3 := by norm_num
  rw [Slopes.one_sub_mul_drop _ _ hη.2, Slopes.one_sub_mul_drop _ _ hθ.2, e1, e2, m1, m2]
  have e3 : ((d : ℝ) * (2 / 3) - (d : ℝ) * (1 / 3)) / (2 * θ₀ / 3 - θ₀ / 3) =
      (d : ℝ) * (|M| + 2) := by
    rw [hθ₀def]
    field_simp
  rw [e3]
  nlinarith [le_abs_self M, abs_nonneg M]

end Fractals.Pointwise
