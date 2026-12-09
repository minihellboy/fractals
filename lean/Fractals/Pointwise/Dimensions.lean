/-
The pointwise Assouad dimension and the pointwise lower dimension of a set at a point.

Käenmäki and Rutar defined the pointwise Assouad dimension in "Tangents of invariant sets"
(arXiv:2309.11971). It is the infimum of the exponents `s` such that, for all small `R` and all
`r ≤ R`, the part of `K` in the ball of radius `R` about `x` is covered by at most
`C * (R / r) ^ s` balls of radius `r`. The pointwise lower dimension is the supremum of the
exponents `s` such that at least `C * (R / r) ^ s` balls are necessary.

This file proves that for a subset `K` of `Fin d → ℝ`, a point `x` of `K` and `0 < θ < 1`

  0 ≤ lower dimension ≤ lower spectrum at θ ≤ Assouad spectrum at θ ≤ Assouad dimension ≤ d.
-/
import Fractals.Pointwise.Necessity

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-- `s` is an upper exponent for the counts of `K` near `x`: for all small `R` and all `r ≤ R`
the part of `K` in the ball of radius `R` about `x` is covered by at most `C * (R / r) ^ s`
balls of radius `r`. -/
def AssouadDimAtLE {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X) (s : ℝ) : Prop :=
  ∃ C ρ : ℝ, 0 < ρ ∧ ∀ r R : ℝ, 0 < r → r ≤ R → R < ρ →
    (covNum (K ∩ closedBall x R) r : ℝ) ≤ C * (R / r) ^ s

/-- The pointwise Assouad dimension of `K` at `x`: the infimum of the upper exponents. -/
noncomputable def assouadDimAt {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ AssouadDimAtLE K x s}

/-- `s` is a lower exponent for the counts of `K` near `x`. -/
def LowerDimAtGE {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X) (s : ℝ) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ r R : ℝ, 0 < r → r ≤ R → R < ρ →
    C * (R / r) ^ s ≤ (covNum (K ∩ closedBall x R) r : ℝ)

/-- The pointwise lower dimension of `K` at `x`: the supremum of the lower exponents. -/
noncomputable def lowerDimAt {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ LowerDimAtGE K x s}

/-! ### Helper lemmas

The helper lemmas are in the namespace `Dimensions`, so that their names do not meet the names in
other files. -/

namespace Dimensions

/-- For large `u` the radius `2 ^ (-(θ * u))` is less than `ρ`. -/
theorem eventually_two_rpow_lt {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∀ᶠ u : ℝ in atTop, (2 : ℝ) ^ (-(θ * u)) < ρ := by
  filter_upwards [eventually_gt_atTop (-(Real.logb 2 ρ) / θ)] with u hu
  have h2 : -(θ * u) < Real.logb 2 ρ := by
    rw [div_lt_iff₀ hθ] at hu
    linarith
  calc (2 : ℝ) ^ (-(θ * u)) < (2 : ℝ) ^ (Real.logb 2 ρ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
    _ = ρ := Real.rpow_logb (by norm_num) (by norm_num) hρ

/-- The radius `2 ^ (-u)` is at most the radius `2 ^ (-(θ * u))` for `θ ≤ 1` and `u ≥ 0`. -/
theorem two_rpow_neg_le {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) :
    (2 : ℝ) ^ (-u) ≤ (2 : ℝ) ^ (-(θ * u)) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg (mul_le_of_le_one_left hu hθ))

/-- The quotient of the two radii to the power `s`. -/
theorem div_rpow_eq (θ u s : ℝ) :
    ((2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u)) ^ s = (2 : ℝ) ^ ((u - θ * u) * s) := by
  rw [Necessity.two_rpow_neg_div, ← Real.rpow_mul (by norm_num)]

/-- An upper bound `C * (R / r) ^ s` for the count at the scale `u` gives the upper bound
`s + (logb 2 C / (1 - θ)) / u` for the exponent. -/
theorem scaleExponent_le_of_count_le {d : ℕ} {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ < 1) {u : ℝ} (hu : 0 < u) {C s : ℝ}
    (h : (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
      C * ((2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u)) ^ s) :
    scaleExponent K x θ u ≤ s + Real.logb 2 C / (1 - θ) / u := by
  have h1 : 0 < 1 - θ := by linarith
  rw [div_rpow_eq] at h
  have hP : (0 : ℝ) < (2 : ℝ) ^ ((u - θ * u) * s) := by positivity
  have hN := Necessity.one_le_covNum hx (θ * u) u
  -- The constant `C` is positive, because the count is at least `1`.
  have hC : 0 < C := by
    by_contra hC
    have h2 := mul_nonneg (neg_nonneg.mpr (not_lt.mp hC)) hP.le
    linarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (lt_of_lt_of_le one_pos hN) h
  rw [Real.logb_mul hC.ne' hP.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  unfold scaleExponent
  rw [div_le_iff₀ (by positivity)]
  have e : (s + Real.logb 2 C / (1 - θ) / u) * (u * (1 - θ)) =
      Real.logb 2 C + (u - θ * u) * s := by
    field_simp
    ring
  rw [e]
  exact hlog

/-- A lower bound `C * (R / r) ^ s` with `C > 0` for the count at the scale `u` gives the lower
bound `s + (logb 2 C / (1 - θ)) / u` for the exponent. -/
theorem le_scaleExponent_of_le_count {X : Type*} [PseudoMetricSpace X] {K : Set X} {x : X}
    {θ : ℝ} (hθ : θ < 1) {u : ℝ} (hu : 0 < u) {C s : ℝ} (hC : 0 < C)
    (h : C * ((2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u)) ^ s ≤
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ)) :
    s + Real.logb 2 C / (1 - θ) / u ≤ scaleExponent K x θ u := by
  have h1 : 0 < 1 - θ := by linarith
  rw [div_rpow_eq] at h
  have hP : (0 : ℝ) < (2 : ℝ) ^ ((u - θ * u) * s) := by positivity
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos hC hP) h
  rw [Real.logb_mul hC.ne' hP.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  unfold scaleExponent
  rw [le_div_iff₀ (by positivity)]
  have e : (s + Real.logb 2 C / (1 - θ) / u) * (u * (1 - θ)) =
      Real.logb 2 C + (u - θ * u) * s := by
    field_simp
    ring
  rw [e]
  exact hlog

/-- The number `0` is a lower exponent at each point of `K`: each cover has at least one ball. -/
theorem lowerDimAtGE_zero {d : ℕ} (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) :
    LowerDimAtGE K x 0 := by
  refine ⟨1, 1, one_pos, one_pos, fun r R hr hrR _ => ?_⟩
  have hR : 0 ≤ R := hr.le.trans hrR
  have hne : (K ∩ closedBall x R).Nonempty := ⟨x, hx, mem_closedBall_self hR⟩
  have hpos := covNum_pos hne (inter_closedBall_coveredBy K x hr hR)
  rw [Real.rpow_zero, mul_one]
  exact Nat.one_le_cast.mpr hpos

end Dimensions

variable {d : ℕ}

/-- In `Fin d → ℝ` the number `d` is an upper exponent at each point. -/
theorem assouadDimAtLE_dim (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) : AssouadDimAtLE K x d := by
  refine ⟨(2 : ℝ) ^ d, 1, one_pos, fun r R hr hrR _ => ?_⟩
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have h1 := covNum_le (inter_closedBall_coveredBy K x hr hR.le)
  have hq : 1 ≤ R / r := (one_le_div hr).mpr hrR
  have h2 : ((⌊R / r⌋₊ : ℝ)) ≤ R / r := Nat.floor_le (by positivity)
  have h3 : (covNum (K ∩ closedBall x R) r : ℝ) ≤ (((⌊R / r⌋₊ + 1) ^ d : ℕ) : ℝ) :=
    Nat.cast_le.mpr h1
  have h4 : (((⌊R / r⌋₊ + 1) ^ d : ℕ) : ℝ) ≤ (2 * (R / r)) ^ d := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  rw [Real.rpow_natCast, ← mul_pow]
  exact h3.trans h4

/-- The pointwise Assouad dimension lies between `0` and `d`. -/
theorem assouadDimAt_mem_Icc (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    assouadDimAt K x ∈ Icc (0 : ℝ) d := by
  have hmem : (d : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ AssouadDimAtLE K x s} :=
    ⟨Nat.cast_nonneg d, assouadDimAtLE_dim K x⟩
  have hbdd : BddBelow {s : ℝ | 0 ≤ s ∧ AssouadDimAtLE K x s} := ⟨0, fun s hs => hs.1⟩
  exact ⟨le_csInf ⟨_, hmem⟩ fun s hs => hs.1, csInf_le hbdd hmem⟩

/-- The pointwise Assouad spectrum is at most each upper exponent. -/
theorem assouadSpectrumAt_le_of_assouadDimAtLE (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : AssouadDimAtLE K x s) :
    assouadSpectrumAt K x θ ≤ s := by
  obtain ⟨C, ρ, hρ, h⟩ := hs
  have hlim := Necessity.limsup_le_of_eventually_le (f := fun _ => (0 : ℝ))
    (g := scaleExponent K x θ) (a := s) (b := Real.logb 2 C / (1 - θ)) (c := 0) (κ := 1)
    le_rfl one_pos
    (isBoundedUnder_of_eventually_le (a := 0) (Eventually.of_forall fun _ => le_rfl))
    (Necessity.isBoundedUnder_ge_scaleExponent hx hθ.2)
    (by
      filter_upwards [eventually_gt_atTop 0, Dimensions.eventually_two_rpow_lt hθ.1 hρ]
        with u hu hR
      have h2 := Dimensions.scaleExponent_le_of_count_le hx hθ.2 hu
        (h _ _ (by positivity) (Dimensions.two_rpow_neg_le hθ.2.le hu.le) hR)
      linarith)
  unfold assouadSpectrumAt
  linarith

/-- The pointwise Assouad spectrum is at most the pointwise Assouad dimension. -/
theorem assouadSpectrumAt_le_assouadDimAt (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : assouadSpectrumAt K x θ ≤ assouadDimAt K x :=
  le_csInf ⟨d, Nat.cast_nonneg d, assouadDimAtLE_dim K x⟩
    fun _ hs => assouadSpectrumAt_le_of_assouadDimAtLE K hx hθ hs.2

/-- Each lower exponent is at most the pointwise lower spectrum. -/
theorem le_lowerSpectrumAt_of_lowerDimAtGE (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : LowerDimAtGE K x s) :
    s ≤ lowerSpectrumAt K x θ := by
  obtain ⟨C, ρ, hC, hρ, h⟩ := hs
  unfold lowerSpectrumAt
  apply le_of_forall_pos_le_add
  intro ε hε
  have hsmall : ∀ᶠ u : ℝ in atTop, -ε < Real.logb 2 C / (1 - θ) / u :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (lt_mem_nhds (neg_neg_of_pos hε))
  have hev : ∀ᶠ u : ℝ in atTop, s - ε ≤ scaleExponent K x θ u := by
    filter_upwards [eventually_gt_atTop 0, Dimensions.eventually_two_rpow_lt hθ.1 hρ, hsmall]
      with u hu hR hsm
    have h2 := Dimensions.le_scaleExponent_of_le_count hθ.2 hu hC
      (h _ _ (by positivity) (Dimensions.two_rpow_neg_le hθ.2.le hu.le) hR)
    linarith
  have hlim := le_liminf_of_le
    (Necessity.isBoundedUnder_le_scaleExponent hx hθ.2).isCoboundedUnder_ge hev
  linarith

/-- The pointwise lower dimension is at most the pointwise lower spectrum. -/
theorem lowerDimAt_le_lowerSpectrumAt (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : lowerDimAt K x ≤ lowerSpectrumAt K x θ :=
  csSup_le ⟨0, le_rfl, Dimensions.lowerDimAtGE_zero K hx⟩
    fun _ hs => le_lowerSpectrumAt_of_lowerDimAtGE K hx hθ hs.2

/-- The pointwise lower dimension is not negative. -/
theorem lowerDimAt_nonneg (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) :
    0 ≤ lowerDimAt K x := by
  have hθ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hbdd : BddAbove {s : ℝ | 0 ≤ s ∧ LowerDimAtGE K x s} :=
    ⟨lowerSpectrumAt K x (1 / 2), fun _ hs => le_lowerSpectrumAt_of_lowerDimAtGE K hx hθ hs.2⟩
  exact le_csSup hbdd ⟨le_rfl, Dimensions.lowerDimAtGE_zero K hx⟩

/-- The chain of the four local numbers. -/
theorem lowerDimAt_le_assouadDimAt_chain (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    0 ≤ lowerDimAt K x ∧ lowerDimAt K x ≤ lowerSpectrumAt K x θ ∧
      lowerSpectrumAt K x θ ≤ assouadSpectrumAt K x θ ∧
      assouadSpectrumAt K x θ ≤ assouadDimAt K x ∧ assouadDimAt K x ≤ d :=
  ⟨lowerDimAt_nonneg K hx, lowerDimAt_le_lowerSpectrumAt K hx hθ,
    lowerSpectrumAt_le_assouadSpectrumAt K hx hθ, assouadSpectrumAt_le_assouadDimAt K hx hθ,
    (assouadDimAt_mem_Icc K x).2⟩

end Fractals.Pointwise
