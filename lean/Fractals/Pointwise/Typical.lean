/-
The pointwise Assouad spectrum at almost every point.

Let `K` be a bounded set in `Fin d → ℝ` with at most `C r ^ (-s₀)` balls of radius `r` in its
smallest cover, `s₀ > 0`. Then the set of the points of `K` where the pointwise Assouad spectrum
is greater than `s₀` at some parameter has Hausdorff measure zero in the dimension `s₀`
(`hausdorffMeasure_setOf_box_lt_assouadSpectrumAt`).

The proof uses the bound for the level sets (`LevelSets.lean`) at rational parameters and the
continuity of the spectrum in the parameter (`Shape.lean`).

For a uniformly self-embeddable set with exactly `r ^ (-s₀)` balls (up to constants) the
pointwise Assouad spectrum is the constant `s₀` at almost every point for this measure
(`hausdorffMeasure_setOf_assouadSpectrumAt_ne`).
-/
import Fractals.Pointwise.Shape
import Fractals.Pointwise.LevelSets
import Fractals.Pointwise.Floor

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

namespace Fractals.Pointwise

variable {d : ℕ}

/-- **The spectrum at almost every point is at most the box-counting exponent.** Let `K` be
bounded with `covNum K r ≤ C r ^ (-s₀)` for `0 < r ≤ 1`, and `s₀ > 0`. The set of the points
`x` of `K` with pointwise Assouad spectrum greater than `s₀` at some parameter `θ` has
`s₀`-dimensional Hausdorff measure zero. -/
theorem hausdorffMeasure_setOf_box_lt_assouadSpectrumAt (K : Set (Fin d → ℝ))
    (hK : Bornology.IsBounded K) {s₀ C : ℝ} (hs₀ : 0 < s₀)
    (hbox : ∀ r : ℝ, 0 < r → r ≤ 1 → (covNum K r : ℝ) ≤ C * r ^ (-s₀)) :
    μH[s₀] {x | x ∈ K ∧ ∃ θ ∈ Ioo (0 : ℝ) 1, s₀ < assouadSpectrumAt K x θ} = 0 := by
  -- The set is in a countable union of level sets at rational parameters.
  have hsub : {x | x ∈ K ∧ ∃ θ ∈ Ioo (0 : ℝ) 1, s₀ < assouadSpectrumAt K x θ} ⊆
      ⋃ q : ℚ, ⋃ γ : ℚ, ⋃ (_ : (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ s₀ < (γ : ℝ)),
        {x | x ∈ K ∧ (γ : ℝ) ≤ assouadSpectrumAt K x (q : ℝ)} := by
    rintro x ⟨hx, θ, hθ, hlt⟩
    have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ assouadSpectrumAt K x ⁻¹' Ioi s₀) :=
      (continuousOn_assouadSpectrumAt K hx).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨θ, hθ, hlt⟩
    obtain ⟨γ, hγ1, hγ2⟩ := exists_rat_btwn (show s₀ < assouadSpectrumAt K x (q : ℝ) from hq.2)
    simp only [mem_iUnion]
    exact ⟨q, γ, ⟨hq.1, hγ1⟩, hx, hγ2.le⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun q => measure_iUnion_null fun γ =>
    measure_iUnion_null fun h => ?_
  obtain ⟨hq, hγ⟩ := h
  have h1q : 0 < 1 - (q : ℝ) := by linarith [hq.2]
  have hg : (s₀ + γ) / 2 < (γ : ℝ) := by linarith
  have hτ : (s₀ - (1 - (q : ℝ)) * ((s₀ + γ) / 2)) / (q : ℝ) < s₀ := by
    rw [div_lt_iff₀ hq.1]
    nlinarith [mul_lt_mul_of_pos_left (show s₀ < (s₀ + γ) / 2 by linarith) h1q]
  exact hausdorffMeasure_setOf_le_assouadSpectrumAt_eq_zero K hK hbox hq hg hs₀ hτ

/-- The limit of the pointwise Assouad spectrum at `θ → 0` (it exists by
`exists_tendsto_assouadSpectrumAt_zero`) is at most the box-counting exponent `s₀`. -/
theorem le_box_of_tendsto_zero (K : Set (Fin d → ℝ)) (hK : Bornology.IsBounded K) {s₀ C : ℝ}
    (hbox : ∀ r : ℝ, 0 < r → r ≤ 1 → (covNum K r : ℝ) ≤ C * r ^ (-s₀))
    {x : Fin d → ℝ} (hx : x ∈ K) {L : ℝ}
    (hL : Tendsto (assouadSpectrumAt K x) (𝓝[>] 0) (𝓝 L)) : L ≤ s₀ := by
  have h1 : Tendsto (fun θ : ℝ => s₀ / (1 - θ)) (𝓝[>] 0) (𝓝 s₀) := by
    have h2 : ContinuousAt (fun θ : ℝ => s₀ / (1 - θ)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have h3 : Tendsto (fun θ : ℝ => s₀ / (1 - θ)) (𝓝 0) (𝓝 (s₀ / (1 - 0))) := h2
    rw [sub_zero, div_one] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hL h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
  exact assouadSpectrumAt_le_box K hK hbox hx hθ

/-- For a uniformly self-embeddable set with box-counting exponent exactly `s₀` (an upper bound
at all radii, a lower bound at arbitrarily small radii), the pointwise Assouad spectrum is the
constant `s₀` at almost every point for the `s₀`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_setOf_assouadSpectrumAt_ne {K : Set (Fin d → ℝ)} {a : ℝ}
    (hK : UniformlySelfEmbeddable K a) (hdiam : 0 < Metric.diam K) {s₀ C : ℝ} (hs₀ : 0 < s₀)
    (hbox : ∀ r : ℝ, 0 < r → r ≤ 1 → (covNum K r : ℝ) ≤ C * r ^ (-s₀))
    (hlow : ∃ᶠ δ in 𝓝[>] (0 : ℝ), δ ^ (-s₀) ≤ (covNum K δ : ℝ)) :
    μH[s₀] {x | x ∈ K ∧ ∃ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrumAt K x θ ≠ s₀} = 0 := by
  have hbdd : Bornology.IsBounded K := by
    by_contra hnb
    rw [Metric.diam_eq_zero_of_unbounded hnb] at hdiam
    exact lt_irrefl _ hdiam
  refine measure_mono_null ?_ (hausdorffMeasure_setOf_box_lt_assouadSpectrumAt K hbdd hs₀ hbox)
  rintro x ⟨hx, θ, hθ, hne⟩
  exact ⟨hx, θ, hθ, lt_of_le_of_ne
    (le_assouadSpectrumAt_of_uniformlySelfEmbeddable hK hdiam hx hθ hlow) (Ne.symm hne)⟩

end Fractals.Pointwise
