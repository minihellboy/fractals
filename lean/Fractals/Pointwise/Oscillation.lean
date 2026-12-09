/-
An explicit function that satisfies the two conditions for a pointwise spectrum and has no
limit as `θ → 1`:

  `oscFun d θ = d * (1/2 + sin (log (1 / (1 - θ))) / 4)`.

Its values lie between `d / 4` and `3 d / 4`. This file has only real analysis. The file
`Classification.lean` uses it to show that the limit of the pointwise Assouad spectrum as
`θ → 1` does not always exist.
-/
import Mathlib

open Set Filter Topology

namespace Fractals.Pointwise

/-- The example function `d * (1/2 + sin (-log (1 - θ)) / 4)`. -/
noncomputable def oscFun (d : ℕ) (θ : ℝ) : ℝ :=
  d * (1 / 2 + Real.sin (-Real.log (1 - θ)) / 4)

theorem oscFun_mem (d : ℕ) (θ : ℝ) : 0 ≤ oscFun d θ ∧ oscFun d θ ≤ d := by
  have h1 := Real.neg_one_le_sin (-Real.log (1 - θ))
  have h2 := Real.sin_le_one (-Real.log (1 - θ))
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold oscFun
  constructor
  · exact mul_nonneg hd (by linarith)
  · calc (d : ℝ) * (1 / 2 + Real.sin (-Real.log (1 - θ)) / 4) ≤ d * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hd
      _ = d := mul_one _

/-- The auxiliary function `(1 - θ) * (1/2 + sin (-log (1 - θ)) / 4)` (the case `d = 1`). -/
noncomputable def oscAux (θ : ℝ) : ℝ := (1 - θ) * (1 / 2 + Real.sin (-Real.log (1 - θ)) / 4)

theorem oscAux_hasDerivAt {θ : ℝ} (hθ : θ < 1) :
    HasDerivAt oscAux
      (-(1 / 2 + Real.sin (-Real.log (1 - θ)) / 4) + Real.cos (-Real.log (1 - θ)) / 4) θ := by
  have hne : (1 - θ) ≠ 0 := by linarith
  have h0 : HasDerivAt (fun y : ℝ => 1 - y) (-1) θ := by
    simpa using (hasDerivAt_id θ).const_sub 1
  have hlog : HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (-(-1 / (1 - θ))) θ :=
    (h0.log hne).neg
  have hsin := hlog.sin
  have hF := h0.mul ((hsin.div_const 4).const_add (1 / 2))
  refine hF.congr_deriv ?_
  field_simp

theorem oscAux_antitoneOn : AntitoneOn oscAux (Ioo 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
  · exact fun θ hθ => (oscAux_hasDerivAt hθ.2).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun θ hθ => (oscAux_hasDerivAt hθ.2).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro θ hθ
    rw [(oscAux_hasDerivAt hθ.2).deriv]
    have h1 := Real.neg_one_le_sin (-Real.log (1 - θ))
    have h2 := Real.cos_le_one (-Real.log (1 - θ))
    linarith

theorem oscAux_second_antitoneOn : AntitoneOn (fun θ : ℝ => (1 - oscAux θ) / θ) (Ioo 0 1) := by
  have hd : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun θ : ℝ => (1 - oscAux θ) / θ)
      ((-(-(1 / 2 + Real.sin (-Real.log (1 - θ)) / 4) + Real.cos (-Real.log (1 - θ)) / 4) * θ
        - (1 - oscAux θ) * 1) / θ ^ 2) θ := by
    intro θ hθ
    exact ((oscAux_hasDerivAt hθ.2).const_sub 1).div (hasDerivAt_id θ) hθ.1.ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
  · exact fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun θ hθ => (hd θ hθ).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro θ hθ
    rw [(hd θ hθ).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg θ)
    have h1 := Real.sin_le_one (-Real.log (1 - θ))
    have h2 := Real.neg_one_le_cos (-Real.log (1 - θ))
    have h3 := Real.neg_one_le_sin (-Real.log (1 - θ))
    have h4 := Real.cos_le_one (-Real.log (1 - θ))
    have hθ0 := hθ.1
    have hθ1 := hθ.2
    unfold oscAux
    nlinarith [mul_nonneg hθ0.le (sub_nonneg.mpr h4), mul_nonneg hθ0.le (sub_nonneg.mpr h1),
      mul_nonneg hθ0.le (by linarith : (0 : ℝ) ≤ Real.cos (-Real.log (1 - θ)) + 1),
      mul_nonneg (sub_nonneg.mpr hθ1.le) (by linarith : (0 : ℝ) ≤ Real.cos (-Real.log (1 - θ)) + 1)]

theorem oscFun_eq (d : ℕ) (θ : ℝ) : (1 - θ) * oscFun d θ = d * oscAux θ := by
  unfold oscFun oscAux
  ring

/-- First condition: `θ ↦ (1 - θ) * oscFun d θ` does not increase on `(0, 1)`. -/
theorem oscFun_first (d : ℕ) : AntitoneOn (fun θ : ℝ => (1 - θ) * oscFun d θ) (Ioo 0 1) := by
  intro a ha b hb hab
  simp only [oscFun_eq]
  exact mul_le_mul_of_nonneg_left (oscAux_antitoneOn ha hb hab) (Nat.cast_nonneg d)

/-- Second condition: `θ ↦ (d - (1 - θ) * oscFun d θ) / θ` does not increase on `(0, 1)`. -/
theorem oscFun_second (d : ℕ) :
    AntitoneOn (fun θ : ℝ => ((d : ℝ) - (1 - θ) * oscFun d θ) / θ) (Ioo 0 1) := by
  intro a ha b hb hab
  have h := oscAux_second_antitoneOn ha hb hab
  simp only [oscFun_eq] at h ⊢
  have e : ∀ θ : ℝ, ((d : ℝ) - d * oscAux θ) / θ = d * ((1 - oscAux θ) / θ) := fun θ => by ring
  rw [e a, e b]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)

/-- The points `1 - exp (-(t + n * 2π))` tend to `1` from the left. -/
theorem tendsto_oscPoint (t : ℝ) :
    Tendsto (fun n : ℕ => 1 - Real.exp (-(t + n * (2 * Real.pi)))) atTop (𝓝[<] 1) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : Tendsto (fun n : ℕ => t + (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (Tendsto.atTop_mul_const hpi tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => Real.exp (-(t + n * (2 * Real.pi)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  · have := Real.exp_pos (-(t + n * (2 * Real.pi)))
    simp only [mem_Iio]
    linarith

theorem oscFun_oscPoint (d : ℕ) (t : ℝ) (n : ℕ) :
    oscFun d (1 - Real.exp (-(t + n * (2 * Real.pi)))) = d * (1 / 2 + Real.sin t / 4) := by
  unfold oscFun
  have : (1 : ℝ) - (1 - Real.exp (-(t + n * (2 * Real.pi)))) = Real.exp (-(t + n * (2 * Real.pi))) := by
    ring
  rw [this, Real.log_exp, neg_neg, Real.sin_add_nat_mul_two_pi]

/-- The function `oscFun d` has no limit as `θ → 1` from the left, when `d ≥ 1`. -/
theorem oscFun_not_tendsto (d : ℕ) [NeZero d] : ¬ ∃ L : ℝ, Tendsto (oscFun d) (𝓝[<] 1) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1 := hL.comp (tendsto_oscPoint (Real.pi / 2))
  have h2 := hL.comp (tendsto_oscPoint (-(Real.pi / 2)))
  have e1 : (oscFun d ∘ fun n : ℕ => 1 - Real.exp (-(Real.pi / 2 + n * (2 * Real.pi)))) =
      fun _ => (d : ℝ) * (1 / 2 + 1 / 4) := by
    funext n
    simp only [Function.comp, oscFun_oscPoint, Real.sin_pi_div_two]
  have e2 : (oscFun d ∘ fun n : ℕ => 1 - Real.exp (-(-(Real.pi / 2) + n * (2 * Real.pi)))) =
      fun _ => (d : ℝ) * (1 / 2 + -1 / 4) := by
    funext n
    simp only [Function.comp, oscFun_oscPoint, Real.sin_neg, Real.sin_pi_div_two]
  rw [e1] at h1
  rw [e2] at h2
  have hL1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hL2 := tendsto_nhds_unique h2 tendsto_const_nhds
  nlinarith

end Fractals.Pointwise
