/-
The pointwise Assouad spectrum of a measure at a point.

For a measure `μ` and a point `x`, the exponent at the scale `u` and the parameter `θ` is

  `log₂ (μ(B(x, 2 ^ (-θ u))) / μ(B(x, 2 ^ (-u)))) / (u (1 - θ))`,

and the pointwise Assouad spectrum of `μ` at `x` is its upper limit for `u → ∞`
(`measureSpectrumAt`). It depends only on the one function `ℓ(v) = -log₂ μ(B(x, 2 ^ (-v)))`:
the exponent is `(ℓ(u) - ℓ(θ u)) / (u (1 - θ))` (`windowExponent`).

For such exponents the three scales `2 ^ (-η u) > 2 ^ (-θ u) > 2 ^ (-u)` give an exact identity
(`windowExponent_chain`), because the two steps have the same centre. So the spectrum of a
measure at a point satisfies both inequalities of Rutar's class (Rutar 2022, "Attainable forms
of Assouad spectra"): for `0 < η < θ < 1`,

  `0 ≤ (1 - η) φ(η) - (1 - θ) φ(θ) ≤ (θ - η) φ(η / θ)`

(`measureSpectrumAt_first`, `measureSpectrumAt_chain`). For sets the second inequality fails at
a point (`Classification.lean`, `Chain.lean`): the second step of a cover uses other centres.
-/
import Fractals.Pointwise.Necessity

open Set Filter Topology Metric MeasureTheory

namespace Fractals.Pointwise

section Window

variable {ℓ : ℝ → ℝ} {D : ℝ}

/-- The exponent of a function `ℓ` on the window from `θ u` to `u`. -/
noncomputable def windowExponent (ℓ : ℝ → ℝ) (θ u : ℝ) : ℝ :=
  (ℓ u - ℓ (θ * u)) / (u * (1 - θ))

/-- The upper limit of the exponents of `ℓ` at the parameter `θ`. -/
noncomputable def windowSpectrum (ℓ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  limsup (windowExponent ℓ θ) atTop

/-- The identity of the three scales: the window from `η u` to `u` is the window from `θ u` to
`u` together with the window from `η u` to `θ u`. -/
theorem windowExponent_chain (ℓ : ℝ → ℝ) {η θ u : ℝ} (hηθ : η < θ) (hθ0 : 0 < θ) (hθ : θ < 1)
    (hu : 0 < u) :
    (1 - η) * windowExponent ℓ η u =
      (1 - θ) * windowExponent ℓ θ u + (θ - η) * windowExponent ℓ (η / θ) (θ * u) := by
  have h1 : (1 - η) ≠ 0 := by linarith
  have h2 : (1 - θ) ≠ 0 := by linarith
  have h3 : (θ - η) ≠ 0 := by linarith
  have hu' : u ≠ 0 := hu.ne'
  have hθ' : θ ≠ 0 := hθ0.ne'
  have e1 : η / θ * (θ * u) = η * u := by field_simp
  have e2 : θ * u * (1 - η / θ) = u * (θ - η) := by field_simp
  have a1 : (1 - η) * ((ℓ u - ℓ (η * u)) / (u * (1 - η))) = (ℓ u - ℓ (η * u)) / u := by
    field_simp
  have a2 : (1 - θ) * ((ℓ u - ℓ (θ * u)) / (u * (1 - θ))) = (ℓ u - ℓ (θ * u)) / u := by
    field_simp
  have a3 : (θ - η) * ((ℓ (θ * u) - ℓ (η * u)) / (u * (θ - η))) =
      (ℓ (θ * u) - ℓ (η * u)) / u := by
    field_simp
  unfold windowExponent
  rw [e1, e2, a1, a2, a3]
  ring

/-- The function `ℓ` does not decrease on `[0, ∞)` and grows at most with the slope `D`. -/
structure LinearGrowth (ℓ : ℝ → ℝ) (D : ℝ) : Prop where
  mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → ℓ u ≤ ℓ v
  le : ∀ u v : ℝ, 0 ≤ u → u ≤ v → ℓ v - ℓ u ≤ D * (v - u + 1)

theorem LinearGrowth.nonneg (h : LinearGrowth ℓ D) : 0 ≤ D := by
  have h1 := h.le 0 0 le_rfl le_rfl
  norm_num at h1
  exact h1

theorem LinearGrowth.windowExponent_nonneg (h : LinearGrowth ℓ D) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 < u) : 0 ≤ windowExponent ℓ θ u := by
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h2 : θ * u ≤ u := by nlinarith [hθ.2]
  exact div_nonneg (sub_nonneg.2 (h.mono _ _ (mul_nonneg hθ.1.le hu.le) h2)) (mul_pos hu h1).le

theorem LinearGrowth.windowExponent_le (h : LinearGrowth ℓ D) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 < u) :
    windowExponent ℓ θ u ≤ D + D / (1 - θ) / u := by
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h2 : θ * u ≤ u := by nlinarith [hθ.2]
  have h3 := h.le _ _ (mul_nonneg hθ.1.le hu.le) h2
  unfold windowExponent
  rw [div_le_iff₀ (mul_pos hu h1)]
  have e : (D + D / (1 - θ) / u) * (u * (1 - θ)) = D * (u - θ * u + 1) := by
    field_simp
  rw [e]
  exact h3

theorem LinearGrowth.isBoundedUnder_le (h : LinearGrowth ℓ D) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : IsBoundedUnder (· ≤ ·) atTop (windowExponent ℓ θ) := by
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  refine isBoundedUnder_of_eventually_le (a := D + D / (1 - θ))
    ((eventually_ge_atTop 1).mono fun u hu => ?_)
  have h2 : D / (1 - θ) / u ≤ D / (1 - θ) := div_le_self (div_nonneg h.nonneg h1.le) hu
  linarith [h.windowExponent_le hθ (lt_of_lt_of_le one_pos hu)]

theorem LinearGrowth.isBoundedUnder_ge (h : LinearGrowth ℓ D) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : IsBoundedUnder (· ≥ ·) atTop (windowExponent ℓ θ) :=
  isBoundedUnder_of_eventually_ge (a := 0)
    ((eventually_gt_atTop 0).mono fun _ hu => h.windowExponent_nonneg hθ hu)

/-- The spectrum of `ℓ` lies between `0` and `D`. -/
theorem LinearGrowth.windowSpectrum_mem_Icc (h : LinearGrowth ℓ D) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : windowSpectrum ℓ θ ∈ Icc (0 : ℝ) D := by
  unfold windowSpectrum
  constructor
  · exact le_limsup_of_frequently_le
      ((eventually_gt_atTop 0).mono fun _ hu => h.windowExponent_nonneg hθ hu).frequently
      (h.isBoundedUnder_le hθ)
  · have h1 := Necessity.limsup_le_of_eventually_le (f := fun _ => (0 : ℝ))
      (g := windowExponent ℓ θ) (a := D) (b := D / (1 - θ)) (c := 0) (κ := 1) le_rfl one_pos
      (isBoundedUnder_of_eventually_le (a := 0) (Eventually.of_forall fun _ => le_rfl))
      (h.isBoundedUnder_ge hθ)
      ((eventually_gt_atTop 0).mono fun u hu => by
        have := h.windowExponent_le hθ hu
        linarith)
    linarith

/-- First inequality: `θ ↦ (1 - θ) * (spectrum at θ)` does not increase. -/
theorem LinearGrowth.windowSpectrum_first (h : LinearGrowth ℓ D) {η θ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hηθ : η ≤ θ) :
    (1 - θ) * windowSpectrum ℓ θ ≤ (1 - η) * windowSpectrum ℓ η := by
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h2 : 0 < 1 - η := by linarith [hη.2]
  have h3 := Necessity.limsup_le_of_eventually_le (f := windowExponent ℓ η)
    (g := windowExponent ℓ θ) (a := 0) (b := 0) (c := (1 - η) / (1 - θ)) (κ := 1)
    (div_nonneg h2.le h1.le) one_pos (h.isBoundedUnder_le hη) (h.isBoundedUnder_ge hθ)
    ((eventually_gt_atTop 0).mono fun u hu => by
      have h4 : ℓ (η * u) ≤ ℓ (θ * u) :=
        h.mono _ _ (mul_nonneg hη.1.le hu.le) (mul_le_mul_of_nonneg_right hηθ hu.le)
      rw [one_mul, zero_div, zero_add, zero_add]
      unfold windowExponent
      have e : (1 - η) / (1 - θ) * ((ℓ u - ℓ (η * u)) / (u * (1 - η))) =
          (ℓ u - ℓ (η * u)) / (u * (1 - θ)) := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hu h1).le)
  unfold windowSpectrum
  rw [zero_add, div_mul_eq_mul_div, le_div_iff₀ h1] at h3
  linarith

/-- Second inequality (the inequality of the three scales). -/
theorem LinearGrowth.windowSpectrum_chain (h : LinearGrowth ℓ D) {η θ : ℝ} (hη : 0 < η)
    (hηθ : η < θ) (hθ : θ < 1) :
    (1 - η) * windowSpectrum ℓ η ≤
      (1 - θ) * windowSpectrum ℓ θ + (θ - η) * windowSpectrum ℓ (η / θ) := by
  have hθ0 : 0 < θ := hη.trans hηθ
  have hηI : η ∈ Ioo (0 : ℝ) 1 := ⟨hη, hηθ.trans hθ⟩
  have hθI : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ0, hθ⟩
  have hqI : η / θ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hη hθ0, (div_lt_one hθ0).mpr hηθ⟩
  have h1 : 0 < 1 - η := by linarith [hηI.2]
  have h2 : 0 < 1 - θ := by linarith
  have h3 : 0 < θ - η := by linarith
  set L₁ := windowSpectrum ℓ θ with hL₁
  set L₂ := windowSpectrum ℓ (η / θ) with hL₂
  -- It is enough to prove the bound with `ε` added to both spectra.
  have key : ∀ ε : ℝ, 0 < ε →
      (1 - η) * windowSpectrum ℓ η ≤ (1 - θ) * (L₁ + ε) + (θ - η) * (L₂ + ε) := by
    intro ε hε
    have e1 : ∀ᶠ u in atTop, windowExponent ℓ θ u < L₁ + ε :=
      eventually_lt_of_limsup_lt (by rw [hL₁]; unfold windowSpectrum; linarith)
        (h.isBoundedUnder_le hθI)
    have e2 : ∀ᶠ u in atTop, windowExponent ℓ (η / θ) u < L₂ + ε :=
      eventually_lt_of_limsup_lt (by rw [hL₂]; unfold windowSpectrum; linarith)
        (h.isBoundedUnder_le hqI)
    have e3 : ∀ᶠ u in atTop, windowExponent ℓ (η / θ) (θ * u) < L₂ + ε :=
      (tendsto_id.const_mul_atTop hθ0).eventually e2
    have e4 : ∀ᶠ u in atTop, windowExponent ℓ η u ≤
        ((1 - θ) * (L₁ + ε) + (θ - η) * (L₂ + ε)) / (1 - η) := by
      filter_upwards [e1, e3, eventually_gt_atTop 0] with u hu1 hu3 hu0
      rw [le_div_iff₀ h1, mul_comm, windowExponent_chain ℓ hηθ hθ0 hθ hu0]
      nlinarith [mul_le_mul_of_nonneg_left hu1.le h2.le, mul_le_mul_of_nonneg_left hu3.le h3.le]
    have e5 : windowSpectrum ℓ η ≤ ((1 - θ) * (L₁ + ε) + (θ - η) * (L₂ + ε)) / (1 - η) :=
      limsup_le_of_le (h.isBoundedUnder_ge hηI).isCoboundedUnder_le e4
    rw [le_div_iff₀ h1] at e5
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h4 := key (ε / (1 - η)) (div_pos hε h1)
  have h5 : (1 - θ) * (ε / (1 - η)) + (θ - η) * (ε / (1 - η)) = ε := by
    field_simp
    ring
  nlinarith

/-- A consequence of the inequality of the three scales: the spectrum at `θ ^ 2` is at most the
spectrum at `θ`. -/
theorem LinearGrowth.windowSpectrum_sq_le (h : LinearGrowth ℓ D) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : windowSpectrum ℓ (θ ^ 2) ≤ windowSpectrum ℓ θ := by
  have h1 : θ ^ 2 < θ := by nlinarith [hθ.1, hθ.2]
  have h2 := h.windowSpectrum_chain (η := θ ^ 2) (pow_pos hθ.1 2) h1 hθ.2
  have e : θ ^ 2 / θ = θ := by
    have := hθ.1.ne'
    field_simp
  rw [e] at h2
  have h3 : 0 < 1 - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
  have h4 : (1 - θ ^ 2) * windowSpectrum ℓ (θ ^ 2) ≤ (1 - θ ^ 2) * windowSpectrum ℓ θ := by
    linarith
  exact le_of_mul_le_mul_left h4 h3

end Window

section Measure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The function `v ↦ -log₂ μ(B(x, 2 ^ (-v)))`. -/
noncomputable def logMass (μ : Measure X) (x : X) (v : ℝ) : ℝ :=
  -Real.logb 2 (μ.real (closedBall x ((2 : ℝ) ^ (-v))))

/-- The exponent of the measure `μ` at the point `x`, at the scale `u` and the parameter `θ`. -/
noncomputable def measureExponent (μ : Measure X) (x : X) (θ u : ℝ) : ℝ :=
  Real.logb 2 (μ.real (closedBall x ((2 : ℝ) ^ (-(θ * u)))) /
    μ.real (closedBall x ((2 : ℝ) ^ (-u)))) / (u * (1 - θ))

/-- The pointwise Assouad spectrum of the measure `μ` at the point `x`. -/
noncomputable def measureSpectrumAt (μ : Measure X) (x : X) (θ : ℝ) : ℝ :=
  limsup (measureExponent μ x θ) atTop

/-- The measure `μ` has positive finite mass on the balls about `x`, and the mass of the ball
of radius `2 ^ (-u)` is at most `2 ^ (D (v - u + 1))` times the mass of the ball of radius
`2 ^ (-v)`, for `0 ≤ u ≤ v`. -/
def DoublingAt (μ : Measure X) (x : X) (D : ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → 0 < μ.real (closedBall x r)) ∧
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → μ.real (closedBall x ((2 : ℝ) ^ (-u))) ≤
      (2 : ℝ) ^ (D * (v - u + 1)) * μ.real (closedBall x ((2 : ℝ) ^ (-v)))

variable {μ : Measure X} {x : X} {D : ℝ}

/-- The exponent of the measure is the exponent of the function `logMass μ x`. -/
theorem measureExponent_eq_windowExponent (h : DoublingAt μ x D) (θ u : ℝ) :
    measureExponent μ x θ u = windowExponent (logMass μ x) θ u := by
  have h1 := h.1 ((2 : ℝ) ^ (-(θ * u))) (by positivity)
  have h2 := h.1 ((2 : ℝ) ^ (-u)) (by positivity)
  unfold measureExponent windowExponent logMass
  rw [Real.logb_div h1.ne' h2.ne']
  ring

theorem measureSpectrumAt_eq_windowSpectrum (h : DoublingAt μ x D) (θ : ℝ) :
    measureSpectrumAt μ x θ = windowSpectrum (logMass μ x) θ := by
  unfold measureSpectrumAt windowSpectrum
  congr 1
  funext u
  exact measureExponent_eq_windowExponent h θ u

/-- The function `logMass μ x` does not decrease and grows at most with the slope `D`. -/
theorem DoublingAt.linearGrowth (h : DoublingAt μ x D) : LinearGrowth (logMass μ x) D := by
  constructor
  · intro u v _ huv
    have hv := h.1 ((2 : ℝ) ^ (-v)) (by positivity)
    have hu := h.1 ((2 : ℝ) ^ (-u)) (by positivity)
    have hfin : μ (closedBall x ((2 : ℝ) ^ (-u))) ≠ ⊤ := by
      intro htop
      rw [measureReal_def, htop] at hu
      simp at hu
    have hsub : closedBall x ((2 : ℝ) ^ (-v)) ⊆ closedBall x ((2 : ℝ) ^ (-u)) :=
      closedBall_subset_closedBall
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hle : μ.real (closedBall x ((2 : ℝ) ^ (-v))) ≤ μ.real (closedBall x ((2 : ℝ) ^ (-u))) :=
      ENNReal.toReal_mono hfin (measure_mono hsub)
    unfold logMass
    linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) hv hle]
  · intro u v hu0 huv
    have hv := h.1 ((2 : ℝ) ^ (-v)) (by positivity)
    have hu := h.1 ((2 : ℝ) ^ (-u)) (by positivity)
    have h1 := h.2 u v hu0 huv
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hu h1
    rw [Real.logb_mul (by positivity) hv.ne', Real.logb_rpow (by norm_num) (by norm_num)] at h2
    unfold logMass
    linarith

/-- The pointwise Assouad spectrum of a measure lies between `0` and `D`. -/
theorem measureSpectrumAt_mem_Icc (h : DoublingAt μ x D) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    measureSpectrumAt μ x θ ∈ Icc (0 : ℝ) D := by
  rw [measureSpectrumAt_eq_windowSpectrum h]
  exact h.linearGrowth.windowSpectrum_mem_Icc hθ

/-- First inequality for a measure at a point. -/
theorem measureSpectrumAt_first (h : DoublingAt μ x D) {η θ : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hηθ : η ≤ θ) :
    (1 - θ) * measureSpectrumAt μ x θ ≤ (1 - η) * measureSpectrumAt μ x η := by
  rw [measureSpectrumAt_eq_windowSpectrum h, measureSpectrumAt_eq_windowSpectrum h]
  exact h.linearGrowth.windowSpectrum_first hη hθ hηθ

/-- **The pointwise Assouad spectrum of a measure satisfies the inequality of the three
scales**: for `0 < η < θ < 1`,
`(1 - η) φ(η) ≤ (1 - θ) φ(θ) + (θ - η) φ(η / θ)`. -/
theorem measureSpectrumAt_chain (h : DoublingAt μ x D) {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ)
    (hθ : θ < 1) :
    (1 - η) * measureSpectrumAt μ x η ≤
      (1 - θ) * measureSpectrumAt μ x θ + (θ - η) * measureSpectrumAt μ x (η / θ) := by
  rw [measureSpectrumAt_eq_windowSpectrum h, measureSpectrumAt_eq_windowSpectrum h,
    measureSpectrumAt_eq_windowSpectrum h]
  exact h.linearGrowth.windowSpectrum_chain hη hηθ hθ

/-- The pointwise Assouad spectrum of a measure at `θ ^ 2` is at most its value at `θ`. For
sets this is false at a point: the function `θ ↦ d (1 - θ)` is the pointwise Assouad spectrum
of a set (`admissible_linear` in `Chain.lean`). -/
theorem measureSpectrumAt_sq_le (h : DoublingAt μ x D) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    measureSpectrumAt μ x (θ ^ 2) ≤ measureSpectrumAt μ x θ := by
  rw [measureSpectrumAt_eq_windowSpectrum h, measureSpectrumAt_eq_windowSpectrum h]
  exact h.linearGrowth.windowSpectrum_sq_le hθ

end Measure

end Fractals.Pointwise
