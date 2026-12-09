/-
Three-scale inequalities for the pointwise Assouad spectrum and for the Assouad spectrum of a
set in `Fin d → ℝ`.

Write `φ_x(θ)` for the pointwise Assouad spectrum of `K` at `x` and `Φ(θ)` for the Assouad
spectrum of `K` (the upper limit of the largest exponent over the points of `K`). For
`0 < η < θ < 1` the count at the two scales `2 ^ (-(η u))` and `2 ^ (-u)` is at most the product
of the count at the scales `2 ^ (-(η u))` and `2 ^ (-(θ u))` and the largest count at the scales
`2 ^ (-(θ u))` and `2 ^ (-u)` at the points near `x`. This gives

* `(1 - η) φ_x(η) ≤ (θ - η) φ_x(η / θ) + (1 - θ) Φ(θ)` (`assouadSpectrumAt_chain`),
* `(1 - η) Φ(η) ≤ (θ - η) Φ(η / θ) + (1 - θ) Φ(θ)` (`assouadSpectrum_chain`; this is the
  inequality of Rutar for the Assouad spectrum).

Consequences in this file: the Assouad spectrum of a set satisfies the conditions of the
pointwise classification (`admissible_assouadSpectrum`), so it is a pointwise Assouad spectrum of
another set (`exists_pointwise_of_global`); the function `θ ↦ d (1 - θ)` satisfies the pointwise
conditions but is not the Assouad spectrum of any set (`not_exists_assouadSpectrum_eq_linear`);
and a pointwise spectrum that reaches a bound of the Assouad spectrum stays at this bound
(`assouadSpectrumAt_eq_of_eq_bound`).
-/
import Fractals.Pointwise.Classification
import Fractals.Pointwise.Generic

open Set Filter Topology Metric

namespace Fractals.Pointwise

variable {d : ℕ}

/-- Covers at three scales. Let `n` balls of radius `ρ` cover the part of `K` in a ball of
radius `R`, and let `M` balls of radius `r` cover the part of `K` in each ball of radius `2 * ρ`
about a point of that part. Then `n * M` balls of radius `r` cover the part of `K` in the ball
of radius `R`. -/
theorem coveredBy_inter_of_cover {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} {R ρ r : ℝ} {n M : ℕ}
    (hcov : CoveredBy (K ∩ closedBall x R) ρ n)
    (hM : ∀ y ∈ K ∩ closedBall x R, CoveredBy (K ∩ closedBall y (2 * ρ)) r M) :
    CoveredBy (K ∩ closedBall x R) r (n * M) := by
  obtain ⟨F, hF, hEF⟩ := hcov
  -- The part of the set in one ball of the coarse cover is covered by `M` balls of radius `r`.
  have hA : ∀ q ∈ F, CoveredBy (K ∩ closedBall x R ∩ closedBall q ρ) r M := by
    intro q _
    rcases (K ∩ closedBall x R ∩ closedBall q ρ).eq_empty_or_nonempty with h0 | ⟨y, hy, hyq⟩
    · rw [h0]
      exact ⟨∅, by simp, by simp⟩
    · refine (hM y hy).subset ?_
      rintro z ⟨hz, hzq⟩
      refine ⟨hz.1, ?_⟩
      rw [mem_closedBall] at hyq hzq ⊢
      have h1 := dist_triangle_right z y q
      linarith
  have h1 := CoveredBy.biUnion F hA
  refine (h1.subset ?_).mono (Nat.mul_le_mul_right M hF)
  intro z hz
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp (hEF hz)
  exact mem_iUnion₂.mpr ⟨q, hq, hz, hzq⟩

/-! ### Helper lemmas

The helper lemmas are in the namespace `Chain`, so that their names do not meet the names in
other files. -/

namespace Chain

/-- The three-scale inequality for the logarithms of the counts at one scale `u`. The exponents
at `θ` at the scale `u - 1 / θ` are at most `A` at all points of `K` near `x`. -/
theorem logb_covNum_le_three_scale {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ : θ < 1) {A u : ℝ} (hu : 2 / θ ≤ u)
    (hA : ∀ y ∈ K ∩ closedBall x ((2 : ℝ) ^ (-(η * u))),
      scaleExponent K y θ (u - 1 / θ) ≤ A) :
    Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-u))) ≤
      Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-(θ * u)))) +
        A * ((u - 1 / θ) * (1 - θ)) + (d : ℝ) * (1 / θ + 1) := by
  have hθ0 : 0 < θ := hη.trans hηθ
  have h1θ : 0 < 1 - θ := by linarith
  have hθinv : 0 < 1 / θ := by positivity
  -- The scale `v` of the fine step.
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = u - 1 / θ := ⟨_, rfl⟩
  rw [← hv] at hA ⊢
  have hv0 : 0 < v := by
    have h2 : 2 / θ = 1 / θ + 1 / θ := by ring
    linarith
  have huv : u - v = 1 / θ := by
    rw [hv]
    ring
  -- Two times the middle radius is the radius of the ball at the scale `v`.
  have h2ρ : 2 * (2 : ℝ) ^ (-(θ * u)) = (2 : ℝ) ^ (-(θ * v)) := by
    have h1 : -(θ * v) = 1 + -(θ * u) := by
      rw [hv]
      field_simp
      ring
    rw [h1, Real.rpow_add two_pos, Real.rpow_one]
  -- The coarse cover.
  have hcoarse : CoveredBy (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-(θ * u)))
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-(θ * u)))) :=
    coveredBy_covNum (Necessity.coveredBy_inter K x (η * u) (θ * u))
  -- The fine covers, with one number of balls for all points.
  have hfine : ∀ y ∈ K ∩ closedBall x ((2 : ℝ) ^ (-(η * u))),
      CoveredBy (K ∩ closedBall y (2 * (2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))
        (⌊(2 : ℝ) ^ (A * (v * (1 - θ)))⌋₊ * (⌊(2 : ℝ) ^ (1 / θ)⌋₊ + 1) ^ d) := by
    intro y hy
    rw [h2ρ]
    have hNy1 := Necessity.one_le_covNum hy.1 (θ * v) v
    have hse := hA y hy
    unfold scaleExponent at hse
    rw [div_le_iff₀ (mul_pos hv0 h1θ),
      Real.logb_le_iff_le_rpow one_lt_two (by linarith)] at hse
    have hNy : covNum (K ∩ closedBall y ((2 : ℝ) ^ (-(θ * v)))) ((2 : ℝ) ^ (-v)) ≤
        ⌊(2 : ℝ) ^ (A * (v * (1 - θ)))⌋₊ := Nat.le_floor hse
    have hc := coveredBy_covNum (Necessity.coveredBy_inter K y (θ * v) v)
    have hr := (hc.mono hNy).refine (r := (2 : ℝ) ^ (-u)) (by positivity) (by positivity)
    rw [Necessity.two_rpow_neg_div, huv] at hr
    exact hr
  have hle := covNum_le (coveredBy_inter_of_cover hcoarse hfine)
  -- The same bound in real numbers, with powers of two.
  have hn1 := Necessity.one_le_covNum hx (η * u) (θ * u)
  have hM₀ : ((⌊(2 : ℝ) ^ (A * (v * (1 - θ)))⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (A * (v * (1 - θ))) :=
    Nat.floor_le (by positivity)
  have hC₀ : (((⌊(2 : ℝ) ^ (1 / θ)⌋₊ + 1) ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) * (1 / θ + 1)) :=
    Necessity.floor_two_rpow_add_one_pow_le hθinv.le
  have hreal : (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-(θ * u))) : ℝ) *
        (2 : ℝ) ^ (A * (v * (1 - θ)) + (d : ℝ) * (1 / θ + 1)) := by
    have h1 : (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
        (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-(θ * u))) : ℝ) *
          (((⌊(2 : ℝ) ^ (A * (v * (1 - θ)))⌋₊ : ℕ) : ℝ) *
            (((⌊(2 : ℝ) ^ (1 / θ)⌋₊ + 1) ^ d : ℕ) : ℝ)) := by
      exact_mod_cast hle
    rw [Real.rpow_add two_pos]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact mul_le_mul hM₀ hC₀ (Nat.cast_nonneg _) (by positivity)
  have hpos : (0 : ℝ) <
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-u)) : ℝ) :=
    lt_of_lt_of_le one_pos (Necessity.one_le_covNum hx (η * u) u)
  have h5 := Real.logb_le_logb_of_le one_lt_two hpos hreal
  rw [Real.logb_mul (by linarith) (by positivity), Real.logb_rpow two_pos (by norm_num)] at h5
  linarith

/-- The three-scale inequality for the exponents at one scale `u`. -/
theorem scaleExponent_le_three_scale {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ : θ < 1) {A u : ℝ} (hA0 : 0 ≤ A) (hu : 2 / θ ≤ u)
    (hA : ∀ y ∈ K ∩ closedBall x ((2 : ℝ) ^ (-(η * u))),
      scaleExponent K y θ (u - 1 / θ) ≤ A) :
    scaleExponent K x η u ≤
      (1 - θ) / (1 - η) * A + (d : ℝ) * (1 / θ + 1) / (1 - η) / u +
        (θ - η) / (1 - η) * scaleExponent K x (η / θ) (θ * u) := by
  have hθ0 : 0 < θ := hη.trans hηθ
  have h1θ : 0 < 1 - θ := by linarith
  have h1η : 0 < 1 - η := by linarith
  have hθη : 0 < θ - η := by linarith
  have hθinv : 0 < 1 / θ := by positivity
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hlog := logb_covNum_le_three_scale hx hη hηθ hθ hu hA
  have e1 : η / θ * (θ * u) = η * u := by field_simp
  have e0 : θ * u * (1 - η / θ) = u * (θ - η) := by field_simp
  unfold scaleExponent
  rw [e1, e0]
  -- Names for the two logarithms.
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb 2
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-(θ * u))) : ℝ) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.logb 2
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-u)) : ℝ) := ⟨_, rfl⟩
  rw [← hL, ← hT] at hlog
  rw [← hL, ← hT, div_le_iff₀ (mul_pos hu0 h1η)]
  have e2 : ((1 - θ) / (1 - η) * A + (d : ℝ) * (1 / θ + 1) / (1 - η) / u +
      (θ - η) / (1 - η) * (L / (u * (θ - η)))) * (u * (1 - η)) =
      L + A * (u * (1 - θ)) + (d : ℝ) * (1 / θ + 1) := by
    field_simp
    ring
  rw [e2]
  -- The scale `u - 1 / θ` is at most `u`.
  have h3 : A * ((u - 1 / θ) * (1 - θ)) ≤ A * (u * (1 - θ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) h1θ.le) hA0
  linarith

/-- A comparison of upper limits with two terms. If eventually
`g u ≤ b / u + c₁ * f₁ (κ * u) + c₂ * f₂ (u - s)` with `c₁, c₂ ≥ 0` and `κ > 0`, then the upper
limit of `g` is at most `c₁ * (upper limit of f₁) + c₂ * (upper limit of f₂)`. -/
theorem limsup_le_of_eventually_le_two {f₁ f₂ g : ℝ → ℝ} {b c₁ c₂ κ s : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hκ : 0 < κ) (hf₁ : IsBoundedUnder (· ≤ ·) atTop f₁)
    (hf₂ : IsBoundedUnder (· ≤ ·) atTop f₂) (hg : IsBoundedUnder (· ≥ ·) atTop g)
    (h : ∀ᶠ u in atTop, g u ≤ b / u + c₁ * f₁ (κ * u) + c₂ * f₂ (u - s)) :
    limsup g atTop ≤ c₁ * limsup f₁ atTop + c₂ * limsup f₂ atTop := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (1 + c₁ + c₂) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    positivity
  have hεδ : δ * (1 + c₁ + c₂) = ε := by
    rw [hδdef]
    field_simp
  have h1 : ∀ᶠ v in atTop, f₁ v < limsup f₁ atTop + δ :=
    eventually_lt_of_limsup_lt (by linarith) hf₁
  have hκt : Tendsto (fun u : ℝ => κ * u) atTop atTop := tendsto_id.const_mul_atTop hκ
  have h1' : ∀ᶠ u in atTop, f₁ (κ * u) < limsup f₁ atTop + δ := hκt.eventually h1
  have h2 : ∀ᶠ v in atTop, f₂ v < limsup f₂ atTop + δ :=
    eventually_lt_of_limsup_lt (by linarith) hf₂
  have h2' : ∀ᶠ u in atTop, f₂ (u - s) < limsup f₂ atTop + δ :=
    (Euclid.tendsto_sub_const_atTop s).eventually h2
  have h3 : ∀ᶠ u : ℝ in atTop, b / u < δ := by
    have ht : Tendsto (fun u : ℝ => b / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact ht.eventually (gt_mem_nhds hδ)
  have h4 : ∀ᶠ u in atTop, g u ≤ c₁ * limsup f₁ atTop + c₂ * limsup f₂ atTop + ε := by
    filter_upwards [h, h1', h2', h3] with u hu h1u h2u h3u
    have h5 : c₁ * f₁ (κ * u) ≤ c₁ * (limsup f₁ atTop + δ) :=
      mul_le_mul_of_nonneg_left h1u.le hc₁
    have h6 : c₂ * f₂ (u - s) ≤ c₂ * (limsup f₂ atTop + δ) :=
      mul_le_mul_of_nonneg_left h2u.le hc₂
    nlinarith
  exact limsup_le_of_le hg.isCoboundedUnder_le h4

end Chain

/-! ### The pointwise three-scale inequality -/

/-- Local form. If the exponents at `θ` are at most `A` at all points of `K` near `x` and at
all large scales, then the pointwise spectrum at `x` satisfies the three-scale inequality. -/
theorem assouadSpectrumAt_chain_of_forall_le {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ : θ < 1) {A ρ₀ U₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hA : ∀ y ∈ K ∩ closedBall x ρ₀, ∀ v, U₀ ≤ v → scaleExponent K y θ v ≤ A) :
    (1 - η) * assouadSpectrumAt K x η ≤
      (θ - η) * assouadSpectrumAt K x (η / θ) + (1 - θ) * A := by
  have hθ0 : 0 < θ := hη.trans hηθ
  have h1θ : 0 < 1 - θ := by linarith
  have h1η : 0 < 1 - η := by linarith
  have hηθ1 : η / θ < 1 := (div_lt_one hθ0).mpr hηθ
  -- The bound `A` is not negative, because the exponents are not negative.
  have hA0 : 0 ≤ A := by
    have h1 := hA x ⟨hx, mem_closedBall_self hρ₀.le⟩ (max U₀ 0) (le_max_left _ _)
    exact (Necessity.scaleExponent_nonneg hx hθ (le_max_right _ _)).trans h1
  -- The ball of radius `2 ^ (-(η * u))` is in the ball of radius `ρ₀` for large `u`.
  have hsmall : ∀ᶠ u : ℝ in atTop, (2 : ℝ) ^ (-(η * u)) ≤ ρ₀ := by
    filter_upwards [eventually_ge_atTop (-Real.logb 2 ρ₀ / η)] with u hu
    rw [div_le_iff₀ hη] at hu
    calc (2 : ℝ) ^ (-(η * u)) ≤ (2 : ℝ) ^ (Real.logb 2 ρ₀) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = ρ₀ := Real.rpow_logb two_pos (by norm_num) hρ₀
  have hev : ∀ᶠ u : ℝ in atTop, scaleExponent K x η u ≤
      (1 - θ) / (1 - η) * A + (d : ℝ) * (1 / θ + 1) / (1 - η) / u +
        (θ - η) / (1 - η) * scaleExponent K x (η / θ) (θ * u) := by
    filter_upwards [hsmall, eventually_ge_atTop (2 / θ),
      eventually_ge_atTop (U₀ + 1 / θ)] with u h1 h2 h3
    refine Chain.scaleExponent_le_three_scale hx hη hηθ hθ hA0 h2 fun y hy => ?_
    exact hA y ⟨hy.1, closedBall_subset_closedBall h1 hy.2⟩ _ (by linarith)
  have h := Necessity.limsup_le_of_eventually_le (f := scaleExponent K x (η / θ))
    (g := scaleExponent K x η) (a := (1 - θ) / (1 - η) * A)
    (b := (d : ℝ) * (1 / θ + 1) / (1 - η)) (c := (θ - η) / (1 - η)) (κ := θ)
    (div_nonneg (by linarith) h1η.le) hθ0
    (Necessity.isBoundedUnder_le_scaleExponent hx hηθ1)
    (Necessity.isBoundedUnder_ge_scaleExponent hx (by linarith)) hev
  unfold assouadSpectrumAt
  have h3 := mul_le_mul_of_nonneg_left h h1η.le
  have e : (1 - η) * ((1 - θ) / (1 - η) * A +
      (θ - η) / (1 - η) * limsup (scaleExponent K x (η / θ)) atTop) =
      (θ - η) * limsup (scaleExponent K x (η / θ)) atTop + (1 - θ) * A := by
    field_simp
    ring
  linarith

/-- The mixed three-scale inequality: pointwise spectrum at the coarse step, global spectrum
at the fine step. -/
theorem assouadSpectrumAt_chain {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ : θ < 1) :
    (1 - η) * assouadSpectrumAt K x η ≤
      (θ - η) * assouadSpectrumAt K x (η / θ) + (1 - θ) * assouadSpectrum K θ := by
  have hθ0 : 0 < θ := hη.trans hηθ
  have h1θ : 0 < 1 - θ := by linarith
  have hθI : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ0, hθ⟩
  have hne : K.Nonempty := ⟨x, hx⟩
  -- The inequality with `ε` added to the spectrum of the set.
  have key : ∀ ε : ℝ, 0 < ε → (1 - η) * assouadSpectrumAt K x η ≤
      (θ - η) * assouadSpectrumAt K x (η / θ) + (1 - θ) * (assouadSpectrum K θ + ε) := by
    intro ε hε
    have hlt : limsup (fun v : ℝ => sSup ((fun y => scaleExponent K y θ v) '' K)) atTop <
        assouadSpectrum K θ + ε := lt_add_of_pos_right (assouadSpectrum K θ) hε
    have hev := eventually_lt_of_limsup_lt hlt (Generic.isBoundedUnder_le_sSup hne hθI)
    obtain ⟨U, hU⟩ := eventually_atTop.mp hev
    refine assouadSpectrumAt_chain_of_forall_le hx hη hηθ hθ (ρ₀ := 1) (U₀ := max U 1) one_pos
      fun y hy v hv => ?_
    have hv1 : 1 ≤ v := (le_max_right _ _).trans hv
    exact (Generic.scaleExponent_le_sSup K hy.1 hθI hv1).trans
      (hU v ((le_max_left _ _).trans hv)).le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := key ε hε
  have h2 : (1 - θ) * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith)
  linarith

/-! ### The Assouad spectrum of a set -/

/-- The Assouad spectrum of a nonempty set lies between `0` and `d`. -/
theorem assouadSpectrum_mem_Icc {K : Set (Fin d → ℝ)} (hK : K.Nonempty) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : assouadSpectrum K θ ∈ Icc (0 : ℝ) d := by
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  unfold assouadSpectrum
  constructor
  · exact le_limsup_of_frequently_le
      ((eventually_ge_atTop 1).mono fun u hu => (Generic.sSup_mem_Icc hK hθ hu).1).frequently
      (Generic.isBoundedUnder_le_sSup hK hθ)
  · have hev : ∀ᶠ u : ℝ in atTop, sSup ((fun x => scaleExponent K x θ u) '' K) ≤
        (d : ℝ) + (d : ℝ) / (1 - θ) / u + 0 * 0 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      obtain ⟨x0, hx0⟩ := hK
      refine csSup_le ⟨_, x0, hx0, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 := Necessity.scaleExponent_le hx hθ.2 (lt_of_lt_of_le one_pos hu)
      linarith
    have h := Necessity.limsup_le_of_eventually_le (f := fun _ => (0 : ℝ))
      (g := fun u : ℝ => sSup ((fun x => scaleExponent K x θ u) '' K))
      (a := d) (b := (d : ℝ) / (1 - θ)) (c := 0) (κ := 1) le_rfl one_pos
      (isBoundedUnder_of_eventually_le (a := 0) (Eventually.of_forall fun _ => le_rfl))
      (Generic.isBoundedUnder_ge_sSup hK hθ) hev
    linarith

/-- The three-scale inequality for the Assouad spectrum of a set (the inequality of Rutar). -/
theorem assouadSpectrum_chain {K : Set (Fin d → ℝ)} (hK : K.Nonempty)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ : θ < 1) :
    (1 - η) * assouadSpectrum K η ≤
      (θ - η) * assouadSpectrum K (η / θ) + (1 - θ) * assouadSpectrum K θ := by
  have hθ0 : 0 < θ := hη.trans hηθ
  have h1θ : 0 < 1 - θ := by linarith
  have h1η : 0 < 1 - η := by linarith
  have hθinv : 0 < 1 / θ := by positivity
  have hηI : η ∈ Ioo (0 : ℝ) 1 := ⟨hη, by linarith⟩
  have hθI : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ0, hθ⟩
  have hηθI : η / θ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hη hθ0, (div_lt_one hθ0).mpr hηθ⟩
  have hc₁ : 0 ≤ (θ - η) / (1 - η) := div_nonneg (by linarith) h1η.le
  have hc₂ : 0 ≤ (1 - θ) / (1 - η) := div_nonneg h1θ.le h1η.le
  -- The inequality for the suprema of the exponents at one scale.
  have hev : ∀ᶠ u : ℝ in atTop, sSup ((fun x => scaleExponent K x η u) '' K) ≤
      (d : ℝ) * (1 / θ + 1) / (1 - η) / u +
        (θ - η) / (1 - η) * sSup ((fun x => scaleExponent K x (η / θ) (θ * u)) '' K) +
        (1 - θ) / (1 - η) * sSup ((fun x => scaleExponent K x θ (u - 1 / θ)) '' K) := by
    filter_upwards [eventually_ge_atTop (2 / θ), eventually_ge_atTop (1 + 1 / θ)] with u h2 h3
    have hv1 : 1 ≤ u - 1 / θ := by linarith
    have hθu1 : 1 ≤ θ * u := by
      have h4 := (div_le_iff₀ hθ0).mp h2
      linarith
    obtain ⟨x0, hx0⟩ := hK
    refine csSup_le ⟨_, x0, hx0, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hA0 : 0 ≤ sSup ((fun y => scaleExponent K y θ (u - 1 / θ)) '' K) :=
      (Generic.sSup_mem_Icc ⟨x, hx⟩ hθI hv1).1
    have h := Chain.scaleExponent_le_three_scale hx hη hηθ hθ hA0 h2
      (fun y hy => Generic.scaleExponent_le_sSup K hy.1 hθI hv1)
    have h4 := Generic.scaleExponent_le_sSup K hx hηθI hθu1
    have h5 := mul_le_mul_of_nonneg_left h4 hc₁
    linarith
  have h := Chain.limsup_le_of_eventually_le_two
    (f₁ := fun u : ℝ => sSup ((fun x => scaleExponent K x (η / θ) u) '' K))
    (f₂ := fun u : ℝ => sSup ((fun x => scaleExponent K x θ u) '' K))
    (g := fun u : ℝ => sSup ((fun x => scaleExponent K x η u) '' K))
    (b := (d : ℝ) * (1 / θ + 1) / (1 - η)) (c₁ := (θ - η) / (1 - η))
    (c₂ := (1 - θ) / (1 - η)) (κ := θ) (s := 1 / θ) hc₁ hc₂ hθ0
    (Generic.isBoundedUnder_le_sSup hK hηθI) (Generic.isBoundedUnder_le_sSup hK hθI)
    (Generic.isBoundedUnder_ge_sSup hK hηI) hev
  unfold assouadSpectrum
  have h3 := mul_le_mul_of_nonneg_left h h1η.le
  have e : (1 - η) * ((θ - η) / (1 - η) *
        limsup (fun u : ℝ => sSup ((fun x => scaleExponent K x (η / θ) u) '' K)) atTop +
      (1 - θ) / (1 - η) *
        limsup (fun u : ℝ => sSup ((fun x => scaleExponent K x θ u) '' K)) atTop) =
      (θ - η) * limsup (fun u : ℝ => sSup ((fun x => scaleExponent K x (η / θ) u) '' K)) atTop +
      (1 - θ) * limsup (fun u : ℝ => sSup ((fun x => scaleExponent K x θ u) '' K)) atTop := by
    field_simp
  linarith

/-- The Assouad spectrum at `θ ^ 2` is at most the Assouad spectrum at `θ`. -/
theorem assouadSpectrum_sq_le {K : Set (Fin d → ℝ)} (hK : K.Nonempty) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : assouadSpectrum K (θ ^ 2) ≤ assouadSpectrum K θ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hsq : θ ^ 2 < θ := by nlinarith
  have h := assouadSpectrum_chain hK (η := θ ^ 2) (θ := θ) (by positivity) hsq hθ1
  have e : θ ^ 2 / θ = θ := by field_simp
  rw [e] at h
  have h1 : 0 < 1 - θ ^ 2 := by nlinarith
  have e2 : (θ - θ ^ 2) * assouadSpectrum K θ + (1 - θ) * assouadSpectrum K θ =
      (1 - θ ^ 2) * assouadSpectrum K θ := by ring
  rw [e2] at h
  exact le_of_mul_le_mul_left h h1

/-- Second condition for the Assouad spectrum of a set: `θ ↦ (d - (1 - θ) * (spectrum at θ)) / θ`
does not increase. -/
theorem antitoneOn_assouadSpectrum_second {K : Set (Fin d → ℝ)} (hK : K.Nonempty) :
    AntitoneOn (fun θ : ℝ => ((d : ℝ) - (1 - θ) * assouadSpectrum K θ) / θ) (Ioo 0 1) := by
  intro η hη θ hθ hηθ
  show ((d : ℝ) - (1 - θ) * assouadSpectrum K θ) / θ ≤
    ((d : ℝ) - (1 - η) * assouadSpectrum K η) / η
  rcases hηθ.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hη0 := hη.1
  have hθ0 := hθ.1
  have hθ1 := hθ.2
  have hch := assouadSpectrum_chain hK hη0 hlt hθ1
  have hηθI : η / θ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hη0 hθ0, (div_lt_one hθ0).mpr hlt⟩
  have hd1 := (assouadSpectrum_mem_Icc hK hηθI).2
  have hd2 := (assouadSpectrum_mem_Icc hK hθ).2
  rw [div_le_div_iff₀ hθ0 hη0]
  have h1 : (θ - η) * assouadSpectrum K (η / θ) ≤ (θ - η) * (d : ℝ) :=
    mul_le_mul_of_nonneg_left hd1 (by linarith)
  have h2 : (1 - θ) * assouadSpectrum K θ ≤ (1 - θ) * (d : ℝ) :=
    mul_le_mul_of_nonneg_left hd2 (by linarith)
  have h3 : (1 - η) * assouadSpectrum K η ≤
      (θ - η) * (d : ℝ) + (1 - θ) * assouadSpectrum K θ := by linarith
  have a1 := mul_le_mul_of_nonneg_left h3 hθ0.le
  have a2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ θ - η by linarith)
  linarith

/-- The Assouad spectrum of a nonempty set satisfies the conditions of the pointwise
classification. -/
theorem admissible_assouadSpectrum {K : Set (Fin d → ℝ)} (hK : K.Nonempty) :
    Admissible d (assouadSpectrum K) :=
  ⟨fun _ hθ => assouadSpectrum_mem_Icc hK hθ,
    fun _ hη _ hθ hηθ => Generic.assouadSpectrum_first hK hη hθ hηθ,
    antitoneOn_assouadSpectrum_second hK⟩

/-! ### Consequences -/

/-- Each global Assouad spectrum is a pointwise Assouad spectrum (of another set, at one point,
with a limit). -/
theorem exists_pointwise_of_global (d : ℕ) [NeZero d] {K : Set (Fin d → ℝ)} (hK : K.Nonempty) :
    ∃ K' : Set (Fin d → ℝ), IsCompact K' ∧ K'.Countable ∧ (0 : Fin d → ℝ) ∈ K' ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (scaleExponent K' 0 θ) atTop (𝓝 (assouadSpectrum K θ)) := by
  obtain ⟨h0, h1, h2⟩ := admissible_assouadSpectrum hK
  obtain ⟨K', hc, hcount, hK0, -, hK'⟩ :=
    exists_compact_countable_exact_spectrum d (assouadSpectrum K) h0 h1 h2
  exact ⟨K', hc, hcount, hK0, hK'⟩

/-- The function `θ ↦ d (1 - θ)` satisfies the pointwise conditions. -/
theorem admissible_linear (d : ℕ) : Admissible d (fun θ : ℝ => (d : ℝ) * (1 - θ)) := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  refine ⟨fun θ hθ => ⟨mul_nonneg hd (by linarith [hθ.2]),
    mul_le_of_le_one_right hd (by linarith [hθ.1])⟩, ?_, ?_⟩
  · intro η hη θ hθ hηθ
    show (1 - θ) * ((d : ℝ) * (1 - θ)) ≤ (1 - η) * ((d : ℝ) * (1 - η))
    have h1 : 1 - θ ≤ 1 - η := by linarith
    have h2 : (1 - θ) * (1 - θ) ≤ (1 - η) * (1 - η) :=
      mul_le_mul h1 h1 (by linarith [hθ.2]) (by linarith [hη.2])
    have h3 := mul_le_mul_of_nonneg_left h2 hd
    linarith
  · intro η hη θ hθ hηθ
    show ((d : ℝ) - (1 - θ) * ((d : ℝ) * (1 - θ))) / θ ≤
      ((d : ℝ) - (1 - η) * ((d : ℝ) * (1 - η))) / η
    have hη0 : η ≠ 0 := hη.1.ne'
    have hθ0 : θ ≠ 0 := hθ.1.ne'
    have e1 : ((d : ℝ) - (1 - θ) * ((d : ℝ) * (1 - θ))) / θ = (d : ℝ) * (2 - θ) := by
      field_simp
      ring
    have e2 : ((d : ℝ) - (1 - η) * ((d : ℝ) * (1 - η))) / η = (d : ℝ) * (2 - η) := by
      field_simp
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) hd

/-- It is not the global Assouad spectrum of any nonempty set. -/
theorem not_exists_assouadSpectrum_eq_linear (d : ℕ) [NeZero d] :
    ¬ ∃ K : Set (Fin d → ℝ), K.Nonempty ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrum K θ = (d : ℝ) * (1 - θ) := by
  rintro ⟨K, hK, h⟩
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have h1 := assouadSpectrum_sq_le hK (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [h ((1 / 2) ^ 2) ⟨by norm_num, by norm_num⟩, h (1 / 2) ⟨by norm_num, by norm_num⟩] at h1
  nlinarith

/-- The second condition with a smaller constant: if the global spectrum of `K` is at most `a`,
then `θ ↦ (a - (1 - θ) φ_x(θ)) / θ` does not increase. -/
theorem antitoneOn_assouadSpectrumAt_second_of_le {K : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : x ∈ K) {a : ℝ} (ha : ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrum K θ ≤ a) :
    AntitoneOn (fun θ : ℝ => (a - (1 - θ) * assouadSpectrumAt K x θ) / θ) (Ioo 0 1) := by
  intro η hη τ hτ hητ
  show (a - (1 - τ) * assouadSpectrumAt K x τ) / τ ≤ (a - (1 - η) * assouadSpectrumAt K x η) / η
  rcases hητ.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hη0 := hη.1
  have hτ0 := hτ.1
  have hτ1 := hτ.2
  -- The three-scale inequality with the middle parameter `η / τ`.
  have hθ1 : η / τ < 1 := (div_lt_one hτ0).mpr hlt
  have hηθ : η < η / τ := by
    rw [lt_div_iff₀ hτ0]
    nlinarith
  have hch := assouadSpectrumAt_chain hx hη0 hηθ hθ1
  have e : η / (η / τ) = τ := by field_simp
  rw [e] at hch
  have hΦ := ha (η / τ) ⟨div_pos hη0 hτ0, hθ1⟩
  have h1 : (1 - η / τ) * assouadSpectrum K (η / τ) ≤ (1 - η / τ) * a :=
    mul_le_mul_of_nonneg_left hΦ (by linarith)
  have h2 : (1 - η) * assouadSpectrumAt K x η ≤
      (η / τ - η) * assouadSpectrumAt K x τ + (1 - η / τ) * a := by linarith
  rw [div_le_div_iff₀ hτ0 hη0]
  have h3 := mul_le_mul_of_nonneg_left h2 hτ0.le
  have e2 : τ * ((η / τ - η) * assouadSpectrumAt K x τ + (1 - η / τ) * a) =
      η * (1 - τ) * assouadSpectrumAt K x τ + (τ - η) * a := by
    field_simp
  linarith

/-- If the pointwise spectrum reaches a bound `a` of the global spectrum at `θ₁`, it is equal
to `a` on `[θ₁, 1)`. -/
theorem assouadSpectrumAt_eq_of_eq_bound {K : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : x ∈ K) {a : ℝ} (ha : ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrum K θ ≤ a)
    {θ₁ θ : ℝ} (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (h : assouadSpectrumAt K x θ₁ = a)
    (hθ : θ ∈ Ico θ₁ 1) : assouadSpectrumAt K x θ = a := by
  have hθI : θ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hθ₁.1 hθ.1, hθ.2⟩
  refine le_antisymm ((assouadSpectrumAt_le_assouadSpectrum K hx hθI).trans (ha θ hθI)) ?_
  have hsec : (a - (1 - θ) * assouadSpectrumAt K x θ) / θ ≤
      (a - (1 - θ₁) * assouadSpectrumAt K x θ₁) / θ₁ :=
    antitoneOn_assouadSpectrumAt_second_of_le hx ha hθ₁ hθI hθ.1
  have hθ₁0 : θ₁ ≠ 0 := hθ₁.1.ne'
  have e : (a - (1 - θ₁) * a) / θ₁ = a := by
    field_simp
    ring
  rw [h, e, div_le_iff₀ hθI.1] at hsec
  have h1 : (1 - θ) * a ≤ (1 - θ) * assouadSpectrumAt K x θ := by linarith
  exact le_of_mul_le_mul_left h1 (by linarith [hθ.2])

end Fractals.Pointwise
