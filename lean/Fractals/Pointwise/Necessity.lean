/-
Necessary conditions for the pointwise Assouad spectrum and the pointwise lower spectrum of a
subset `K` of `Fin d → ℝ` at a point `x` of `K`.

For `0 < θ < 1` write `A θ` for the pointwise Assouad spectrum and `L θ` for the pointwise lower
spectrum. This file proves:

* `0 ≤ L θ ≤ A θ ≤ d`;
* `θ ↦ (1 - θ) * A θ` does not increase, and `θ ↦ (d - (1 - θ) * A θ) / θ` does not increase;
* the same two conditions for `L`.

The last section shows that the covering number `covNum` of `Basic.lean` is the external covering
number of Mathlib.
-/
import Fractals.Pointwise.Basic

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-- If the exponent has a limit, the pointwise Assouad spectrum is that limit. -/
theorem assouadSpectrumAt_eq_of_tendsto {X : Type*} [PseudoMetricSpace X] {K : Set X} {x : X}
    {θ a : ℝ} (h : Tendsto (scaleExponent K x θ) atTop (𝓝 a)) : assouadSpectrumAt K x θ = a :=
  h.limsup_eq

/-- If the exponent has a limit, the pointwise lower spectrum is that limit. -/
theorem lowerSpectrumAt_eq_of_tendsto {X : Type*} [PseudoMetricSpace X] {K : Set X} {x : X}
    {θ a : ℝ} (h : Tendsto (scaleExponent K x θ) atTop (𝓝 a)) : lowerSpectrumAt K x θ = a :=
  h.liminf_eq

/-! ### Helper lemmas

The helper lemmas are in the namespace `Necessity`, so that their names do not meet the names in
other files. -/

namespace Necessity

section Limits

/-- A comparison of upper limits. If eventually `g u ≤ a + b / u + c * f (κ * u)` with `c ≥ 0`
and `κ > 0`, then the upper limit of `g` is at most `a + c * (upper limit of f)`. -/
theorem limsup_le_of_eventually_le {f g : ℝ → ℝ} {a b c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 < κ)
    (hf : IsBoundedUnder (· ≤ ·) atTop f) (hg : IsBoundedUnder (· ≥ ·) atTop g)
    (h : ∀ᶠ u in atTop, g u ≤ a + b / u + c * f (κ * u)) :
    limsup g atTop ≤ a + c * limsup f atTop := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set L := limsup f atTop with hL
  set δ := ε / (1 + c) with hδdef
  have hδ : 0 < δ := by positivity
  have hεδ : δ * (1 + c) = ε := by rw [hδdef]; field_simp
  have h1 : ∀ᶠ v in atTop, f v < L + δ := eventually_lt_of_limsup_lt (by linarith) hf
  have hκt : Tendsto (fun u : ℝ => κ * u) atTop atTop := tendsto_id.const_mul_atTop hκ
  have h2 : ∀ᶠ u in atTop, f (κ * u) < L + δ := hκt.eventually h1
  have h3 : ∀ᶠ u : ℝ in atTop, b / u < δ := by
    have ht : Tendsto (fun u : ℝ => b / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact ht.eventually (gt_mem_nhds hδ)
  have h4 : ∀ᶠ u in atTop, g u ≤ a + c * L + ε := by
    filter_upwards [h, h2, h3] with u hu h2u h3u
    have h5 : c * f (κ * u) ≤ c * (L + δ) := mul_le_mul_of_nonneg_left h2u.le hc
    nlinarith
  exact limsup_le_of_le hg.isCoboundedUnder_le h4

/-- A comparison of lower limits. If eventually `g u ≤ a + b / u + c * f (κ * u)` with `c ≥ 0`
and `κ > 0`, then the lower limit of `g` is at most `a + c * (lower limit of f)`. -/
theorem liminf_le_of_eventually_le {f g : ℝ → ℝ} {a b c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 < κ)
    (hf : IsBoundedUnder (· ≤ ·) atTop f) (hg : IsBoundedUnder (· ≥ ·) atTop g)
    (h : ∀ᶠ u in atTop, g u ≤ a + b / u + c * f (κ * u)) :
    liminf g atTop ≤ a + c * liminf f atTop := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set L := liminf f atTop with hL
  set δ := ε / (1 + c) with hδdef
  have hδ : 0 < δ := by positivity
  have hεδ : δ * (1 + c) = ε := by rw [hδdef]; field_simp
  have h1 : ∃ᶠ v in atTop, f v < L + δ :=
    frequently_lt_of_liminf_lt hf.isCoboundedUnder_ge (by linarith)
  have hκt : Tendsto (fun v : ℝ => κ⁻¹ * v) atTop atTop :=
    tendsto_id.const_mul_atTop (inv_pos.mpr hκ)
  have h2 : ∃ᶠ u in atTop, f (κ * u) < L + δ := by
    refine hκt.frequently (p := fun u => f (κ * u) < L + δ) (h1.mono fun v hv => ?_)
    have e : κ * (κ⁻¹ * v) = v := by rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
    simpa only [e] using hv
  have h3 : ∀ᶠ u : ℝ in atTop, b / u < δ := by
    have ht : Tendsto (fun u : ℝ => b / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact ht.eventually (gt_mem_nhds hδ)
  have h4 : ∃ᶠ u in atTop, g u ≤ a + c * L + ε := by
    refine (h2.and_eventually (h.and h3)).mono ?_
    rintro u ⟨h2u, hu, h3u⟩
    have h5 : c * f (κ * u) ≤ c * (L + δ) := mul_le_mul_of_nonneg_left h2u.le hc
    nlinarith
  exact liminf_le_of_frequently_le h4 hg

end Limits

section Count

variable {d : ℕ}

/-- The quotient of two powers of two. -/
theorem two_rpow_neg_div (a b : ℝ) : (2 : ℝ) ^ (-a) / (2 : ℝ) ^ (-b) = (2 : ℝ) ^ (b - a) := by
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- For `t ≥ 0` the number `(⌊2 ^ t⌋₊ + 1) ^ d` is at most `2 ^ (d * (t + 1))`. -/
theorem floor_two_rpow_add_one_pow_le {t : ℝ} (ht : 0 ≤ t) :
    (((⌊(2 : ℝ) ^ t⌋₊ + 1) ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) * (t + 1)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := Real.one_le_rpow (by norm_num) ht
  have h2 : ((⌊(2 : ℝ) ^ t⌋₊ : ℝ)) ≤ (2 : ℝ) ^ t := Nat.floor_le (by positivity)
  have h3 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  have h4 : ((⌊(2 : ℝ) ^ t⌋₊ : ℝ)) + 1 ≤ (2 : ℝ) ^ (t + 1) := by rw [h3]; linarith
  have h5 : (2 : ℝ) ^ ((d : ℝ) * (t + 1)) = ((2 : ℝ) ^ (t + 1)) ^ d := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [h5]
  push_cast
  exact pow_le_pow_left₀ (by positivity) h4 d

/-- The part of `K` in the ball of radius `2 ^ (-s)` about `x` has a finite cover by balls of
radius `2 ^ (-u)`. -/
theorem coveredBy_inter (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) (s u : ℝ) :
    CoveredBy (K ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u))
      ((⌊(2 : ℝ) ^ (u - s)⌋₊ + 1) ^ d) := by
  have h := inter_closedBall_coveredBy K x (r := (2 : ℝ) ^ (-u)) (R := (2 : ℝ) ^ (-s))
    (by positivity) (by positivity)
  rwa [two_rpow_neg_div] at h

/-- Upper bound for the count: at most `2 ^ (d * (u - s + 1))` balls of radius `2 ^ (-u)` cover
the part of `K` in a ball of radius `2 ^ (-s)`, when `s ≤ u`. -/
theorem covNum_le_two_rpow (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) {s u : ℝ} (hsu : s ≤ u) :
    (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
      (2 : ℝ) ^ ((d : ℝ) * (u - s + 1)) := by
  have h1 := covNum_le (coveredBy_inter K x s u)
  have h2 : (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
      (((⌊(2 : ℝ) ^ (u - s)⌋₊ + 1) ^ d : ℕ) : ℝ) := Nat.cast_le.mpr h1
  exact h2.trans (floor_two_rpow_add_one_pow_le (by linarith))

/-- Lower bound for the count: the cover has at least one ball, because `x` is in the set. -/
theorem one_le_covNum {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) (s u : ℝ) :
    (1 : ℝ) ≤ (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u)) : ℝ) := by
  have hne : (K ∩ closedBall x ((2 : ℝ) ^ (-s))).Nonempty :=
    ⟨x, hx, mem_closedBall_self (by positivity)⟩
  have h := covNum_pos hne (coveredBy_inter K x s u)
  exact_mod_cast h

/-- The logarithm of the count is not negative. -/
theorem logb_covNum_nonneg {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) (s u : ℝ) :
    0 ≤ Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u))) :=
  Real.logb_nonneg (by norm_num) (one_le_covNum hx s u)

/-- The logarithm of the count is at most `d * (u - s + 1)` when `s ≤ u`. -/
theorem logb_covNum_le {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {s u : ℝ}
    (hsu : s ≤ u) :
    Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u))) ≤
      (d : ℝ) * (u - s + 1) := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (lt_of_lt_of_le one_pos (one_le_covNum hx s u)) (covNum_le_two_rpow K x hsu)
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h

/-- The count does not decrease when the ball becomes larger. -/
theorem logb_covNum_mono_ball {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {s s' : ℝ}
    (h : s' ≤ s) (u : ℝ) :
    Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u))) ≤
      Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s'))) ((2 : ℝ) ^ (-u))) := by
  have hR : (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s') :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsub : K ∩ closedBall x ((2 : ℝ) ^ (-s)) ⊆ K ∩ closedBall x ((2 : ℝ) ^ (-s')) :=
    inter_subset_inter_right K (closedBall_subset_closedBall hR)
  have h1 := covNum_mono hsub (coveredBy_inter K x s' u)
  have h2 : (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s'))) ((2 : ℝ) ^ (-u)) : ℝ) := Nat.cast_le.mpr h1
  exact Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le one_pos (one_le_covNum hx s u)) h2

/-- Coarsening. A cover by balls of radius `2 ^ (-v)` gives a cover by balls of the smaller
radius `2 ^ (-u)`; each ball is replaced by at most `2 ^ (d * (u - v + 1))` balls. -/
theorem logb_covNum_coarsen {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) (s : ℝ)
    {v u : ℝ} (hvu : v ≤ u) :
    Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-u))) ≤
      Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-s))) ((2 : ℝ) ^ (-v))) +
        (d : ℝ) * (u - v + 1) := by
  set E := K ∩ closedBall x ((2 : ℝ) ^ (-s)) with hE
  have hc : CoveredBy E ((2 : ℝ) ^ (-v)) (covNum E ((2 : ℝ) ^ (-v))) :=
    coveredBy_covNum (coveredBy_inter K x s v)
  have hr := hc.refine (r := (2 : ℝ) ^ (-u)) (by positivity) (by positivity)
  rw [two_rpow_neg_div] at hr
  have h1 := covNum_le hr
  have h2 : (covNum E ((2 : ℝ) ^ (-u)) : ℝ) ≤
      (covNum E ((2 : ℝ) ^ (-v)) : ℝ) * (((⌊(2 : ℝ) ^ (u - v)⌋₊ + 1) ^ d : ℕ) : ℝ) := by
    have h3 : (covNum E ((2 : ℝ) ^ (-u)) : ℝ) ≤
        ((covNum E ((2 : ℝ) ^ (-v)) * (⌊(2 : ℝ) ^ (u - v)⌋₊ + 1) ^ d : ℕ) : ℝ) :=
      Nat.cast_le.mpr h1
    rwa [Nat.cast_mul] at h3
  have hpos : (0 : ℝ) < covNum E ((2 : ℝ) ^ (-v)) :=
    lt_of_lt_of_le one_pos (one_le_covNum hx s v)
  have h4 : (covNum E ((2 : ℝ) ^ (-u)) : ℝ) ≤
      (covNum E ((2 : ℝ) ^ (-v)) : ℝ) * (2 : ℝ) ^ ((d : ℝ) * (u - v + 1)) :=
    h2.trans (mul_le_mul_of_nonneg_left (floor_two_rpow_add_one_pow_le (by linarith)) hpos.le)
  have h5 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (lt_of_lt_of_le one_pos (one_le_covNum hx s u)) h4
  rwa [Real.logb_mul hpos.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)] at h5

end Count

section Exponent

variable {d : ℕ}

/-- The exponent is not negative for `u ≥ 0`. -/
theorem scaleExponent_nonneg {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ < 1) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ scaleExponent K x θ u := by
  unfold scaleExponent
  exact div_nonneg (logb_covNum_nonneg hx _ _) (mul_nonneg hu (by linarith))

/-- The exponent is at most `d + (d / (1 - θ)) / u` for `u > 0`. -/
theorem scaleExponent_le {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ < 1) {u : ℝ} (hu : 0 < u) :
    scaleExponent K x θ u ≤ (d : ℝ) + (d : ℝ) / (1 - θ) / u := by
  have h1 : 0 < 1 - θ := by linarith
  have hsu : θ * u ≤ u := by nlinarith
  have h := logb_covNum_le (d := d) hx hsu
  unfold scaleExponent
  rw [div_le_iff₀ (by positivity)]
  have e : ((d : ℝ) + (d : ℝ) / (1 - θ) / u) * (u * (1 - θ)) = (d : ℝ) * (u - θ * u + 1) := by
    field_simp
  rw [e]
  exact h

/-- The exponent is eventually bounded below. -/
theorem isBoundedUnder_ge_scaleExponent {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ < 1) : IsBoundedUnder (· ≥ ·) atTop (scaleExponent K x θ) :=
  isBoundedUnder_of_eventually_ge (a := 0)
    ((eventually_ge_atTop 0).mono fun _ hu => scaleExponent_nonneg hx hθ hu)

/-- The exponent is eventually bounded above. -/
theorem isBoundedUnder_le_scaleExponent {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ < 1) : IsBoundedUnder (· ≤ ·) atTop (scaleExponent K x θ) := by
  have h1 : 0 < 1 - θ := by linarith
  refine isBoundedUnder_of_eventually_le (a := (d : ℝ) + (d : ℝ) / (1 - θ))
    ((eventually_ge_atTop 1).mono fun u hu => ?_)
  have h2 : (d : ℝ) / (1 - θ) / u ≤ (d : ℝ) / (1 - θ) := div_le_self (by positivity) hu
  linarith [scaleExponent_le hx hθ (lt_of_lt_of_le one_pos hu)]

/-- Comparison of the exponents at `η ≤ θ` at the same scale. The ball for `θ` is in the ball
for `η`. -/
theorem scaleExponent_le_of_le {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {η θ : ℝ}
    (hηθ : η ≤ θ) (hθ : θ < 1) {u : ℝ} (hu : 0 < u) :
    scaleExponent K x θ u ≤
      0 + 0 / u + (1 - η) / (1 - θ) * scaleExponent K x η (1 * u) := by
  have h1 : 0 < 1 - θ := by linarith
  have h2 : 0 < 1 - η := by linarith
  have hs : η * u ≤ θ * u := mul_le_mul_of_nonneg_right hηθ hu.le
  have h := logb_covNum_mono_ball hx hs u
  unfold scaleExponent
  rw [one_mul, zero_div, zero_add, zero_add]
  have e : (1 - η) / (1 - θ) *
      (Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-u))) /
        (u * (1 - η))) =
      Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u)))) ((2 : ℝ) ^ (-u))) /
        (u * (1 - θ)) := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Comparison of the exponent at `η` at the scale `u` with the exponent at `θ ≥ η` at the scale
`(η / θ) * u`. The two balls are equal; the cover is made finer. -/
theorem scaleExponent_le_of_coarsen {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η ≤ θ) (hθ : θ < 1) {u : ℝ} (hu : 0 < u) :
    scaleExponent K x η u ≤
      (d : ℝ) * (1 - η / θ) / (1 - η) + (d : ℝ) / (1 - η) / u +
        η / θ * (1 - θ) / (1 - η) * scaleExponent K x θ (η / θ * u) := by
  have hθ0 : 0 < θ := lt_of_lt_of_le hη hηθ
  have h1 : 0 < 1 - θ := by linarith
  have h2 : 0 < 1 - η := by linarith
  have hκ : η / θ ≤ 1 := (div_le_one hθ0).mpr hηθ
  have hvu : η / θ * u ≤ u := by nlinarith
  have h := logb_covNum_coarsen (d := d) hx (η * u) hvu
  have e1 : θ * (η / θ * u) = η * u := by field_simp
  unfold scaleExponent
  rw [e1]
  have e : (d : ℝ) * (1 - η / θ) / (1 - η) + (d : ℝ) / (1 - η) / u +
      η / θ * (1 - θ) / (1 - η) *
        (Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u))))
          ((2 : ℝ) ^ (-(η / θ * u)))) / (η / θ * u * (1 - θ))) =
      (Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(η * u))))
          ((2 : ℝ) ^ (-(η / θ * u)))) + (d : ℝ) * (u - η / θ * u + 1)) / (u * (1 - η)) := by
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right h (by positivity)

end Exponent

end Necessity

open Necessity

variable {d : ℕ}

/-- For `u ≥ 1` the exponent lies between `0` and `d + d / (1 - θ)`. -/
theorem scaleExponent_mem_Icc (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 1 ≤ u) :
    scaleExponent K x θ u ∈ Icc (0 : ℝ) (d + d / (1 - θ)) := by
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu
  refine ⟨scaleExponent_nonneg hx hθ.2 hu0.le, (scaleExponent_le hx hθ.2 hu0).trans ?_⟩
  have h2 : (d : ℝ) / (1 - θ) / u ≤ (d : ℝ) / (1 - θ) := div_le_self (by positivity) hu
  linarith

/-- The pointwise Assouad spectrum lies between `0` and `d`. -/
theorem assouadSpectrumAt_mem_Icc (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : assouadSpectrumAt K x θ ∈ Icc (0 : ℝ) d := by
  unfold assouadSpectrumAt
  constructor
  · exact le_limsup_of_frequently_le
      ((eventually_ge_atTop 0).mono fun _ hu => scaleExponent_nonneg hx hθ.2 hu).frequently
      (isBoundedUnder_le_scaleExponent hx hθ.2)
  · have h := limsup_le_of_eventually_le (f := fun _ => (0 : ℝ)) (g := scaleExponent K x θ)
      (a := d) (b := (d : ℝ) / (1 - θ)) (c := 0) (κ := 1) le_rfl one_pos
      (isBoundedUnder_of_eventually_le (a := 0) (Eventually.of_forall fun _ => le_rfl))
      (isBoundedUnder_ge_scaleExponent hx hθ.2)
      ((eventually_gt_atTop 0).mono fun u hu => by
        have := scaleExponent_le hx hθ.2 hu
        linarith)
    linarith

/-- The pointwise lower spectrum is at most the pointwise Assouad spectrum. -/
theorem lowerSpectrumAt_le_assouadSpectrumAt (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : lowerSpectrumAt K x θ ≤ assouadSpectrumAt K x θ :=
  liminf_le_limsup (isBoundedUnder_le_scaleExponent hx hθ.2)
    (isBoundedUnder_ge_scaleExponent hx hθ.2)

/-- The pointwise lower spectrum lies between `0` and `d`. -/
theorem lowerSpectrumAt_mem_Icc (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : lowerSpectrumAt K x θ ∈ Icc (0 : ℝ) d := by
  constructor
  · unfold lowerSpectrumAt
    exact le_liminf_of_le (isBoundedUnder_le_scaleExponent hx hθ.2).isCoboundedUnder_ge
      ((eventually_ge_atTop 0).mono fun _ hu => scaleExponent_nonneg hx hθ.2 hu)
  · exact (lowerSpectrumAt_le_assouadSpectrumAt K hx hθ).trans (assouadSpectrumAt_mem_Icc K hx hθ).2

/-- First necessary condition: `θ ↦ (1 - θ) * (spectrum at θ)` does not increase. -/
theorem antitoneOn_assouadSpectrumAt_first (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) :
    AntitoneOn (fun θ : ℝ => (1 - θ) * assouadSpectrumAt K x θ) (Ioo 0 1) := by
  intro η hη θ hθ hηθ
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h2 : 0 < 1 - η := by linarith [hη.2]
  have h := limsup_le_of_eventually_le (f := scaleExponent K x η) (g := scaleExponent K x θ)
    (a := 0) (b := 0) (c := (1 - η) / (1 - θ)) (κ := 1) (by positivity) one_pos
    (isBoundedUnder_le_scaleExponent hx hη.2) (isBoundedUnder_ge_scaleExponent hx hθ.2)
    ((eventually_gt_atTop 0).mono fun u hu => scaleExponent_le_of_le hx hηθ hθ.2 hu)
  show (1 - θ) * assouadSpectrumAt K x θ ≤ (1 - η) * assouadSpectrumAt K x η
  unfold assouadSpectrumAt
  have h3 := mul_le_mul_of_nonneg_left h h1.le
  have e : (1 - θ) * (0 + (1 - η) / (1 - θ) * limsup (scaleExponent K x η) atTop) =
      (1 - η) * limsup (scaleExponent K x η) atTop := by
    field_simp
    ring
  linarith

/-- Second necessary condition: `θ ↦ (d - (1 - θ) * (spectrum at θ)) / θ` does not increase. -/
theorem antitoneOn_assouadSpectrumAt_second (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) :
    AntitoneOn (fun θ : ℝ => ((d : ℝ) - (1 - θ) * assouadSpectrumAt K x θ) / θ) (Ioo 0 1) := by
  intro η hη θ hθ hηθ
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h2 : 0 < 1 - η := by linarith [hη.2]
  have hη0 : 0 < η := hη.1
  have hθ0 : 0 < θ := hθ.1
  have h := limsup_le_of_eventually_le (f := scaleExponent K x θ) (g := scaleExponent K x η)
    (a := (d : ℝ) * (1 - η / θ) / (1 - η)) (b := (d : ℝ) / (1 - η))
    (c := η / θ * (1 - θ) / (1 - η)) (κ := η / θ) (by positivity) (by positivity)
    (isBoundedUnder_le_scaleExponent hx hθ.2) (isBoundedUnder_ge_scaleExponent hx hη.2)
    ((eventually_gt_atTop 0).mono fun u hu => scaleExponent_le_of_coarsen hx hη0 hηθ hθ.2 hu)
  show ((d : ℝ) - (1 - θ) * assouadSpectrumAt K x θ) / θ ≤
    ((d : ℝ) - (1 - η) * assouadSpectrumAt K x η) / η
  unfold assouadSpectrumAt
  have h3 := mul_le_mul_of_nonneg_right h (mul_pos h2 hθ0).le
  have e : ((d : ℝ) * (1 - η / θ) / (1 - η) +
      η / θ * (1 - θ) / (1 - η) * limsup (scaleExponent K x θ) atTop) * ((1 - η) * θ) =
      (d : ℝ) * (θ - η) + η * (1 - θ) * limsup (scaleExponent K x θ) atTop := by
    field_simp
  rw [div_le_div_iff₀ hθ0 hη0]
  nlinarith

/-- First necessary condition for the lower spectrum. -/
theorem antitoneOn_lowerSpectrumAt_first (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) :
    AntitoneOn (fun θ : ℝ => (1 - θ) * lowerSpectrumAt K x θ) (Ioo 0 1) := by
  intro η hη θ hθ hηθ
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h2 : 0 < 1 - η := by linarith [hη.2]
  have h := liminf_le_of_eventually_le (f := scaleExponent K x η) (g := scaleExponent K x θ)
    (a := 0) (b := 0) (c := (1 - η) / (1 - θ)) (κ := 1) (by positivity) one_pos
    (isBoundedUnder_le_scaleExponent hx hη.2) (isBoundedUnder_ge_scaleExponent hx hθ.2)
    ((eventually_gt_atTop 0).mono fun u hu => scaleExponent_le_of_le hx hηθ hθ.2 hu)
  show (1 - θ) * lowerSpectrumAt K x θ ≤ (1 - η) * lowerSpectrumAt K x η
  unfold lowerSpectrumAt
  have h3 := mul_le_mul_of_nonneg_left h h1.le
  have e : (1 - θ) * (0 + (1 - η) / (1 - θ) * liminf (scaleExponent K x η) atTop) =
      (1 - η) * liminf (scaleExponent K x η) atTop := by
    field_simp
    ring
  linarith

/-- Second necessary condition for the lower spectrum. -/
theorem antitoneOn_lowerSpectrumAt_second (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) :
    AntitoneOn (fun θ : ℝ => ((d : ℝ) - (1 - θ) * lowerSpectrumAt K x θ) / θ) (Ioo 0 1) := by
  intro η hη θ hθ hηθ
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h2 : 0 < 1 - η := by linarith [hη.2]
  have hη0 : 0 < η := hη.1
  have hθ0 : 0 < θ := hθ.1
  have h := liminf_le_of_eventually_le (f := scaleExponent K x θ) (g := scaleExponent K x η)
    (a := (d : ℝ) * (1 - η / θ) / (1 - η)) (b := (d : ℝ) / (1 - η))
    (c := η / θ * (1 - θ) / (1 - η)) (κ := η / θ) (by positivity) (by positivity)
    (isBoundedUnder_le_scaleExponent hx hθ.2) (isBoundedUnder_ge_scaleExponent hx hη.2)
    ((eventually_gt_atTop 0).mono fun u hu => scaleExponent_le_of_coarsen hx hη0 hηθ hθ.2 hu)
  show ((d : ℝ) - (1 - θ) * lowerSpectrumAt K x θ) / θ ≤
    ((d : ℝ) - (1 - η) * lowerSpectrumAt K x η) / η
  unfold lowerSpectrumAt
  have h3 := mul_le_mul_of_nonneg_right h (mul_pos h2 hθ0).le
  have e : ((d : ℝ) * (1 - η / θ) / (1 - η) +
      η / θ * (1 - θ) / (1 - η) * liminf (scaleExponent K x θ) atTop) * ((1 - η) * θ) =
      (d : ℝ) * (θ - η) + η * (1 - θ) * liminf (scaleExponent K x θ) atTop := by
    field_simp
  rw [div_le_div_iff₀ hθ0 hη0]
  nlinarith

/-! ### The link to the covering number of Mathlib -/

section Mathlib

/-- The covering number `covNum E r` is the external covering number of Mathlib, changed to a
natural number. When no finite family of balls covers `E`, the two sides are `0`. -/
theorem covNum_eq_toNat_externalCoveringNumber {X : Type*} [PseudoMetricSpace X] (E : Set X)
    {r : ℝ} (hr : 0 ≤ r) :
    covNum E r = (Metric.externalCoveringNumber r.toNNReal E).toNat := by
  classical
  -- A cover in the sense of Mathlib is a cover by closed balls of radius `r`.
  have hcov : ∀ C : Set X, Metric.IsCover r.toNNReal E C ↔ E ⊆ ⋃ q ∈ C, closedBall q r := by
    intro C
    rw [Metric.isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal r hr]
  -- A finite cover in the sense of Mathlib gives a finite family of balls.
  have hfinite : ∀ C : Set X, Metric.IsCover r.toNNReal E C → ∀ hC : C.Finite,
      CoveredBy E r hC.toFinset.card := by
    intro C hC hCf
    refine ⟨hCf.toFinset, le_rfl, ?_⟩
    have h := (hcov C).mp hC
    simpa using h
  by_cases hex : ∃ n, CoveredBy E r n
  · obtain ⟨n, hn⟩ := hex
    have h1 : Metric.externalCoveringNumber r.toNNReal E = (covNum E r : ℕ∞) := by
      apply le_antisymm
      · obtain ⟨F, hF, hEF⟩ := coveredBy_covNum hn
        have hc : Metric.IsCover r.toNNReal E (F : Set X) := (hcov _).mpr (by simpa using hEF)
        calc Metric.externalCoveringNumber r.toNNReal E
            ≤ (F : Set X).encard := hc.externalCoveringNumber_le_encard
          _ = (F.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard F
          _ ≤ (covNum E r : ℕ∞) := by exact_mod_cast hF
      · unfold Metric.externalCoveringNumber
        refine le_iInf₂ fun C hC => ?_
        by_cases hCf : C.Finite
        · rw [hCf.encard_eq_coe_toFinset_card]
          exact_mod_cast covNum_le (hfinite C hC hCf)
        · rw [Set.Infinite.encard_eq hCf]
          exact le_top
    rw [h1, ENat.toNat_natCast]
  · have h0 : covNum E r = 0 := by
      have hempty : {n | CoveredBy E r n} = ∅ :=
        eq_empty_of_forall_notMem fun n hn => hex ⟨n, hn⟩
      unfold covNum
      rw [hempty, Nat.sInf_empty]
    have htop : Metric.externalCoveringNumber r.toNNReal E = ⊤ := by
      unfold Metric.externalCoveringNumber
      simp only [iInf_eq_top]
      intro C hC
      rw [Set.encard_eq_top_iff]
      intro hCf
      exact hex ⟨_, hfinite C hC hCf⟩
    rw [h0, htop, ENat.toNat_top]

end Mathlib

end Fractals.Pointwise
