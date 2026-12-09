/-
The limit values of the exponent at a fixed parameter.

For a set `K` in `Fin d → ℝ`, a point `x` of `K` and a parameter `θ` in `(0, 1)`, the set of
the limit values (cluster points for `u → ∞`) of the exponent `scaleExponent K x θ u` is
exactly the closed interval from the pointwise lower spectrum to the pointwise Assouad spectrum
(`mapClusterPt_scaleExponent_iff`).

Reason: when `u` increases by at most `1`, the exponent increases by at most
`2 d / (u (1 - θ))` (`scaleExponent_le_add`). So the exponent cannot jump up over a value.
-/
import Fractals.Pointwise.Necessity

open Set Filter Topology Metric

namespace Fractals.Pointwise

variable {d : ℕ}

/-- When the scale increases from `u` to `v ≤ u + 1`, the exponent increases by at most
`2 d / (u (1 - θ))`. -/
theorem scaleExponent_le_add {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hvu : v ≤ u + 1) :
    scaleExponent K x θ v ≤ scaleExponent K x θ u + 2 * d / (u * (1 - θ)) := by
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ha := Necessity.logb_covNum_mono_ball hx (mul_le_mul_of_nonneg_left huv hθ.1.le) v
  have hb := Necessity.logb_covNum_coarsen hx (θ * u) huv
  have hL0 := Necessity.logb_covNum_nonneg hx (θ * u) u
  have hstep : (d : ℝ) * (v - u + 1) ≤ 2 * d := by nlinarith
  have hpos : 0 < u * (1 - θ) := mul_pos hu h1
  have hle : u * (1 - θ) ≤ v * (1 - θ) := mul_le_mul_of_nonneg_right huv h1.le
  unfold scaleExponent
  calc Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * v)))) ((2 : ℝ) ^ (-v))) /
        (v * (1 - θ))
      ≤ (Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) +
          2 * d) / (v * (1 - θ)) :=
        div_le_div_of_nonneg_right (by linarith) (hpos.le.trans hle)
    _ ≤ (Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) +
          2 * d) / (u * (1 - θ)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hle
    _ = _ := by rw [add_div]

/-- Each value between the pointwise lower spectrum and the pointwise Assouad spectrum is a
limit value of the exponent. -/
theorem mapClusterPt_scaleExponent {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ} (h₁ : lowerSpectrumAt K x θ ≤ c)
    (h₂ : c ≤ assouadSpectrumAt K x θ) : MapClusterPt c atTop (scaleExponent K x θ) := by
  set f := scaleExponent K x θ with hf
  have hbl : IsBoundedUnder (· ≤ ·) atTop f := Necessity.isBoundedUnder_le_scaleExponent hx hθ.2
  have hbg : IsBoundedUnder (· ≥ ·) atTop f := Necessity.isBoundedUnder_ge_scaleExponent hx hθ.2
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- It is enough to find, for each `ε > 0`, arbitrarily large `u` with `|f u - c| < ε`.
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  have key : ∃ᶠ u in atTop, c - ε < f u ∧ f u < c + ε := by
    by_cases hA : ∀ᶠ u in atTop, f u < c
    · -- The exponent is eventually below `c`; then the upper limit is `c`.
      have h3 : limsup f atTop ≤ c := limsup_le_of_le hbg.isCoboundedUnder_le (hA.mono fun _ h => h.le)
      have h4 : c - ε < limsup f atTop := by linarith [show c ≤ limsup f atTop from h₂]
      have h5 := frequently_lt_of_lt_limsup hbg.isCoboundedUnder_le h4
      exact (h5.and_eventually hA).mono fun u hu => ⟨hu.1, by linarith [hu.2]⟩
    by_cases hB : ∀ᶠ u in atTop, c ≤ f u
    · -- The exponent is eventually at least `c`; then the lower limit is `c`.
      have h3 : c ≤ liminf f atTop := le_liminf_of_le hbl.isCoboundedUnder_ge hB
      have h4 : liminf f atTop < c + ε := by linarith [show liminf f atTop ≤ c from h₁]
      have h5 := frequently_lt_of_liminf_lt hbl.isCoboundedUnder_ge h4
      exact (h5.and_eventually hB).mono fun u hu => ⟨by linarith [hu.2], hu.1⟩
    -- The exponent is below `c` at arbitrarily large scales and at least `c` at arbitrarily
    -- large scales. Between such scales it passes `c` with small steps.
    have hA' : ∃ᶠ u in atTop, c ≤ f u := by
      rw [not_eventually] at hA
      exact hA.mono fun _ h => not_lt.mp h
    have hB' : ∃ᶠ u in atTop, f u < c := by
      rw [not_eventually] at hB
      exact hB.mono fun _ h => not_le.mp h
    rw [frequently_atTop] at hA' hB' ⊢
    intro U
    -- A scale `U₀ ≥ U` after which one step changes the exponent by less than `ε`.
    set U₀ : ℝ := max (max U 1) (2 * d / (1 - θ) / ε + 1) with hU₀
    have hU₀1 : 1 ≤ U₀ := (le_max_right U 1).trans (le_max_left _ _)
    have hU₀U : U ≤ U₀ := (le_max_left U 1).trans (le_max_left _ _)
    have hstep : ∀ u : ℝ, U₀ ≤ u → 2 * d / (u * (1 - θ)) < ε := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le one_pos (hU₀1.trans hu)
      have h3 : 2 * d / (1 - θ) / ε + 1 ≤ u := (le_max_right _ _).trans hu
      have h4 : 2 * d / (1 - θ) / ε < u := by linarith
      rw [div_lt_iff₀ hε] at h4
      rw [div_lt_iff₀ (mul_pos hu0 h1)]
      rw [div_lt_iff₀ h1] at h4
      nlinarith
    obtain ⟨u₁, hu₁, hfu₁⟩ := hB' U₀
    obtain ⟨u₂, hu₂, hfu₂⟩ := hA' u₁
    set S : Set ℝ := {u | u ∈ Icc u₁ u₂ ∧ f u < c} with hS
    have hSne : S.Nonempty := ⟨u₁, ⟨le_rfl, hu₂⟩, hfu₁⟩
    have hSbdd : BddAbove S := ⟨u₂, fun u hu => hu.1.2⟩
    set m := sSup S with hm
    have hm2 : m ≤ u₂ := csSup_le hSne fun u hu => hu.1.2
    obtain ⟨u, huS, hum⟩ := exists_lt_of_lt_csSup hSne (show m - 1 / 2 < m by linarith)
    have hule : u ≤ m := le_csSup hSbdd huS
    set v := min (m + 1 / 2) u₂ with hv
    have hvS : v ∉ S := by
      intro hvS
      have h3 : v ≤ m := le_csSup hSbdd hvS
      have h4 : u₂ ≤ m := by
        rcases min_choice (m + 1 / 2) u₂ with h5 | h5
        · rw [← hv] at h5; linarith
        · rw [← hv] at h5; linarith
      have h5 : v = u₂ := by rw [hv]; exact min_eq_right (by linarith)
      rw [h5] at hvS
      exact absurd hvS.2 (not_lt.mpr hfu₂)
    have huv : u ≤ v := le_min (by linarith) huS.1.2
    have hvu : v ≤ u + 1 := (min_le_left _ _).trans (by linarith)
    have hv2 : v ≤ u₂ := min_le_right _ _
    have hfv : c ≤ f v := by
      by_contra hlt
      exact hvS ⟨⟨huS.1.1.trans huv, hv2⟩, not_le.mp hlt⟩
    have hu0 : 0 < u := lt_of_lt_of_le one_pos (hU₀1.trans (hu₁.trans huS.1.1))
    have h6 := scaleExponent_le_add hx hθ hu0 huv hvu
    have h7 := hstep u (hu₁.trans huS.1.1)
    refine ⟨v, hU₀U.trans (hu₁.trans (huS.1.1.trans huv)), by linarith, ?_⟩
    have h8 : f u < c := huS.2
    linarith
  refine key.mono fun u hu => hball ?_
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hu.1, hu.2]

/-- **The limit values of the exponent.** A number `c` is a limit value of the exponent
`scaleExponent K x θ u` for `u → ∞` if and only if it lies between the pointwise lower spectrum
and the pointwise Assouad spectrum. -/
theorem mapClusterPt_scaleExponent_iff {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ} :
    MapClusterPt c atTop (scaleExponent K x θ) ↔
      c ∈ Icc (lowerSpectrumAt K x θ) (assouadSpectrumAt K x θ) := by
  have hbl := Necessity.isBoundedUnder_le_scaleExponent hx hθ.2
  have hbg := Necessity.isBoundedUnder_ge_scaleExponent hx hθ.2
  constructor
  · intro h
    rw [mapClusterPt_iff_frequently] at h
    constructor
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := h (Iio (c + ε)) (Iio_mem_nhds (by linarith))
      exact liminf_le_of_frequently_le (h1.mono fun _ hu => (mem_Iio.mp hu).le) hbg
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := h (Ioi (c - ε)) (Ioi_mem_nhds (by linarith))
      have h2 : c - ε ≤ assouadSpectrumAt K x θ :=
        le_limsup_of_frequently_le (h1.mono fun _ hu => (mem_Ioi.mp hu).le) hbl
      linarith
  · rintro ⟨h1, h2⟩
    exact mapClusterPt_scaleExponent hx hθ h1 h2

end Fractals.Pointwise
