/-
The rate of a local mean and the pointwise spectra.

Data points are spread evenly over a set `K`, with the spacing `r = 2 ^ (-u)`. Each data point
has a noisy value of a function with the Hölder exponent `α`. To estimate the function at a
point `x` of `K`, take the mean of the values in the window of radius `R = 2 ^ (-θ u)` about
`x`. The squared error of this mean is about `max (R ^ (2 α)) (1 / N)`. Here `N` is the number of
data points in the window, and `N` is about `covNum (K ∩ closedBall x R) r`. The first term is
`2 ^ (-u * (2 α θ))`. The second term is `2 ^ (-u * ((1 - θ) * scaleExponent K x θ u))`. With
the best window the error at the scale `u` is `2 ^ (-u * e)`, where

  `e = sup over θ in (0, 1) of min (2 α θ) ((1 - θ) * scaleExponent K x θ u)`.

This file calls `e` the learning exponent, `learnExponent K x α u`. For a function `G` on
`(0, 1)` the number `crossing α G` is the supremum of `min (2 α θ) (G θ)` over `θ` in `(0, 1)`.
For a function `G` that does not increase, this is the height at which the line `θ ↦ 2 α θ`
crosses `G`.

Results, for a subset `K` of `Fin d → ℝ` and a point `x` of `K`:

* the upper limit of the learning exponent is the crossing value of the profile
  `θ ↦ (1 - θ) * assouadSpectrumAt K x θ` (`limsup_learnExponent`);
* the lower limit is the crossing value of `θ ↦ (1 - θ) * lowerSpectrumAt K x θ`
  (`liminf_learnExponent`);
* a profile `θ ↦ (1 - θ) * s` gives the classical exponent `2 α s / (2 α + s)`
  (`crossing_const`), and no set in `Fin d → ℝ` gives more than `2 α d / (2 α + d)`
  (`crossing_le_classical`);
* the crossing values for all `α > 0` give the spectrum back (`le_profile_iff`,
  `eq_of_crossing_eq`);
* the curves `α ↦ upper limit` that occur are the crossing values of the functions with the
  conditions of the classification (`exists_learnExponent_eq_iff`), and the same for the pairs
  (lower limit, upper limit) (`exists_learnExponents_eq_iff`).

The error bound for the mean itself is in `LocalMean.lean`.
-/
import Fractals.Pointwise.Classification
import Fractals.Pointwise.Shape

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-- The crossing value of the line `θ ↦ 2 α θ` and a profile `G`. -/
noncomputable def crossing (α : ℝ) (G : ℝ → ℝ) : ℝ :=
  sSup ((fun θ : ℝ => min (2 * α * θ) (G θ)) '' Ioo 0 1)

/-- The exponent of the count per unit of `u`: `logb 2 N / u`. -/
noncomputable def countRate {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X) (θ u : ℝ) : ℝ :=
  (1 - θ) * scaleExponent K x θ u

/-- The learning exponent at the scale `u` for the smoothness `α`. -/
noncomputable def learnExponent {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X)
    (α u : ℝ) : ℝ :=
  crossing α (fun θ => countRate K x θ u)

variable {d : ℕ}

/-! ### Helper lemmas

The helper lemmas are in the namespace `Learning`, so that their names do not meet the names in
other files. -/

namespace Learning

/-- The set in the definition of `crossing` is not empty. -/
theorem image_nonempty (α : ℝ) (G : ℝ → ℝ) :
    ((fun θ : ℝ => min (2 * α * θ) (G θ)) '' Ioo 0 1).Nonempty :=
  ⟨_, ⟨1 / 2, by constructor <;> norm_num, rfl⟩⟩

/-- The set in the definition of `crossing` is bounded above by `2 α`, when `0 ≤ α`. -/
theorem image_bddAbove {α : ℝ} (hα : 0 ≤ α) (G : ℝ → ℝ) :
    BddAbove ((fun θ : ℝ => min (2 * α * θ) (G θ)) '' Ioo 0 1) := by
  refine ⟨2 * α, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  refine (min_le_left _ _).trans ?_
  nlinarith [hθ.1, hθ.2]

/-- The two functions `2 α θ` and `(1 - θ) D` are equal at `θ = D / (2 α + D)`. At each `θ` the
smaller one is at most the common value `2 α D / (2 α + D)`. -/
theorem min_le_classical {α D : ℝ} (hα : 0 < α) (hD : 0 ≤ D) (θ : ℝ) :
    min (2 * α * θ) ((1 - θ) * D) ≤ 2 * α * D / (2 * α + D) := by
  have hpos : 0 < 2 * α + D := by positivity
  rcases le_total θ (D / (2 * α + D)) with h | h
  · refine (min_le_left _ _).trans ?_
    have h1 : 2 * α * θ ≤ 2 * α * (D / (2 * α + D)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have e : 2 * α * (D / (2 * α + D)) = 2 * α * D / (2 * α + D) := by ring
    linarith
  · refine (min_le_right _ _).trans ?_
    have h1 : (1 - θ) * D ≤ (1 - D / (2 * α + D)) * D :=
      mul_le_mul_of_nonneg_right (by linarith) hD
    have e : (1 - D / (2 * α + D)) * D = 2 * α * D / (2 * α + D) := by
      field_simp
      ring
    linarith

end Learning

/-! ### The crossing value -/

/-- For `u > 0` the count per unit of `u` does not increase in `θ`: a smaller window has fewer
points. -/
theorem countRate_antitoneOn {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {u : ℝ}
    (hu : 0 < u) : AntitoneOn (fun θ => countRate K x θ u) (Ioo 0 1) := by
  intro η hη θ hθ hηθ
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h := Necessity.scaleExponent_le_of_le hx hηθ hθ.2 hu
  rw [one_mul, zero_div, zero_add, zero_add] at h
  have h3 := mul_le_mul_of_nonneg_left h h1.le
  have e : (1 - θ) * ((1 - η) / (1 - θ) * scaleExponent K x η u) =
      (1 - η) * scaleExponent K x η u := by
    field_simp
  show (1 - θ) * scaleExponent K x θ u ≤ (1 - η) * scaleExponent K x η u
  linarith

/-- `min (2 α θ) (G θ) ≤ crossing α G` for `θ` in `(0, 1)`, when `0 ≤ α`. -/
theorem le_crossing {α : ℝ} (hα : 0 ≤ α) (G : ℝ → ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    min (2 * α * θ) (G θ) ≤ crossing α G :=
  le_csSup (Learning.image_bddAbove hα G) ⟨θ, hθ, rfl⟩

/-- A common upper bound for the numbers `min (2 α θ) (G θ)` is an upper bound for the crossing
value. -/
theorem crossing_le {α c : ℝ} {G : ℝ → ℝ}
    (h : ∀ θ ∈ Ioo (0 : ℝ) 1, min (2 * α * θ) (G θ) ≤ c) : crossing α G ≤ c := by
  refine csSup_le (Learning.image_nonempty α G) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact h θ hθ

/-- The crossing value depends only on the values of `G` on `(0, 1)`. -/
theorem crossing_congr {α : ℝ} {G H : ℝ → ℝ} (h : ∀ θ ∈ Ioo (0 : ℝ) 1, G θ = H θ) :
    crossing α G = crossing α H := by
  unfold crossing
  congr 1
  refine image_congr fun θ hθ => ?_
  simp only [h θ hθ]

/-- The crossing value is at most `2 α`, when `0 ≤ α`. -/
theorem crossing_le_two_mul {α : ℝ} (hα : 0 ≤ α) (G : ℝ → ℝ) : crossing α G ≤ 2 * α := by
  refine crossing_le fun θ hθ => (min_le_left _ _).trans ?_
  nlinarith [hθ.1, hθ.2]

/-- The crossing value of a profile `G ≥ 0` is not negative, when `0 ≤ α`. -/
theorem crossing_nonneg {α : ℝ} (hα : 0 ≤ α) {G : ℝ → ℝ} (hG : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ G θ) :
    0 ≤ crossing α G := by
  have hθ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  exact (le_min (by positivity) (hG _ hθ)).trans (le_crossing hα G hθ)

/-- Key step. For an antitone profile, `c < crossing α G` gives `c < G (c / (2 α))`. -/
theorem lt_of_lt_crossing {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {G : ℝ → ℝ}
    (hG : AntitoneOn G (Ioo 0 1)) (h : c < crossing α G) :
    c / (2 * α) ∈ Ioo (0 : ℝ) 1 ∧ c < G (c / (2 * α)) := by
  obtain ⟨_, ⟨θ, hθ, rfl⟩, h1⟩ := exists_lt_of_lt_csSup (Learning.image_nonempty α G) h
  have h2 : c < 2 * α * θ := h1.trans_le (min_le_left _ _)
  have h3 : c < G θ := h1.trans_le (min_le_right _ _)
  have h4 : c / (2 * α) < θ := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hmem : c / (2 * α) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, h4.trans hθ.2⟩
  exact ⟨hmem, h3.trans_le (hG hmem hθ h4.le)⟩

/-- If `c ≤ G (c / (2 α))`, then `c` is at most the crossing value. -/
theorem le_crossing_of_le {α c : ℝ} (hα : 0 < α) {G : ℝ → ℝ}
    (hθ : c / (2 * α) ∈ Ioo (0 : ℝ) 1) (h : c ≤ G (c / (2 * α))) : c ≤ crossing α G := by
  have h1 := le_crossing hα.le G hθ
  have e : 2 * α * (c / (2 * α)) = c := by field_simp
  rw [e, min_eq_left h] at h1
  exact h1

/-! ### The learning exponent and the spectra -/

namespace Learning

/-- For `u ≥ 0` the count per unit of `u` is not negative. -/
theorem countRate_nonneg {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ < 1) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ countRate K x θ u :=
  mul_nonneg (by linarith) (Necessity.scaleExponent_nonneg hx hθ hu)

/-- For `u ≥ 0` the learning exponent is not negative. -/
theorem learnExponent_nonneg {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {α : ℝ}
    (hα : 0 ≤ α) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ learnExponent K x α u :=
  crossing_nonneg hα fun _ hθ => countRate_nonneg hx hθ.2 hu

/-- The learning exponent is at most `2 α`. -/
theorem learnExponent_le {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X) {α : ℝ}
    (hα : 0 ≤ α) (u : ℝ) : learnExponent K x α u ≤ 2 * α :=
  crossing_le_two_mul hα _

/-- The learning exponent is bounded above. -/
theorem isBoundedUnder_le_learnExponent {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X)
    {α : ℝ} (hα : 0 ≤ α) : IsBoundedUnder (· ≤ ·) atTop (learnExponent K x α) :=
  isBoundedUnder_of_eventually_le (a := 2 * α)
    (Eventually.of_forall fun u => learnExponent_le K x hα u)

/-- The learning exponent is eventually bounded below. -/
theorem isBoundedUnder_ge_learnExponent {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {α : ℝ} (hα : 0 ≤ α) : IsBoundedUnder (· ≥ ·) atTop (learnExponent K x α) :=
  isBoundedUnder_of_eventually_ge (a := 0)
    ((eventually_ge_atTop 0).mono fun _ hu => learnExponent_nonneg hx hα hu)

/-- At one scale `u > 0`: if `0 < c < learning exponent`, then the exponent of the count at the
parameter `c / (2 α)` is more than `c / (1 - c / (2 α))`. -/
theorem lt_scaleExponent_of_lt_learnExponent {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {u : ℝ} (hu : 0 < u)
    (h : c < learnExponent K x α u) :
    c / (2 * α) ∈ Ioo (0 : ℝ) 1 ∧
      c / (1 - c / (2 * α)) < scaleExponent K x (c / (2 * α)) u := by
  obtain ⟨hmem, h1⟩ := lt_of_lt_crossing hα hc (countRate_antitoneOn hx hu) h
  refine ⟨hmem, ?_⟩
  have h2 : 0 < 1 - c / (2 * α) := by linarith [hmem.2]
  have h3 : c < (1 - c / (2 * α)) * scaleExponent K x (c / (2 * α)) u := h1
  rw [div_lt_iff₀ h2]
  linarith

/-- At one scale: if `c < 2 α θ` and the exponent of the count at `θ` is more than
`c / (1 - θ)`, then `c < learning exponent`. -/
theorem lt_learnExponent_of_lt {X : Type*} [PseudoMetricSpace X] (K : Set X) (x : X)
    {α c θ : ℝ} (hα : 0 ≤ α) (hθ : θ ∈ Ioo (0 : ℝ) 1) (h1 : c < 2 * α * θ) {u : ℝ}
    (h2 : c / (1 - θ) < scaleExponent K x θ u) : c < learnExponent K x α u := by
  have h3 : 0 < 1 - θ := by linarith [hθ.2]
  rw [div_lt_iff₀ h3] at h2
  have h4 : c < (1 - θ) * scaleExponent K x θ u := by linarith
  exact lt_of_lt_of_le (lt_min h1 h4) (le_crossing hα (fun θ => countRate K x θ u) hθ)

end Learning

/-- **The best rate and the spectrum.** The upper limit of the learning exponent is the
crossing value of the profile `θ ↦ (1 - θ) * assouadSpectrumAt K x θ`. -/
theorem limsup_learnExponent {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {α : ℝ}
    (hα : 0 < α) :
    limsup (learnExponent K x α) atTop =
      crossing α (fun θ => (1 - θ) * assouadSpectrumAt K x θ) := by
  have hbl := Learning.isBoundedUnder_le_learnExponent K x hα.le
  have hbg := Learning.isBoundedUnder_ge_learnExponent hx hα.le
  apply le_antisymm
  · refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    rcases le_or_gt c 0 with hc0 | hc0
    · exact hc0.trans (crossing_nonneg hα.le fun θ hθ =>
        mul_nonneg (by linarith [hθ.2]) (assouadSpectrumAt_mem_Icc K hx hθ).1)
    · have hfreq : ∃ᶠ u in atTop, c < learnExponent K x α u :=
        frequently_lt_of_lt_limsup hbg.isCoboundedUnder_le hc
      have hfreq2 : ∃ᶠ u in atTop, c / (2 * α) ∈ Ioo (0 : ℝ) 1 ∧
          c / (1 - c / (2 * α)) < scaleExponent K x (c / (2 * α)) u :=
        (hfreq.and_eventually (eventually_gt_atTop 0)).mono fun u hu =>
          Learning.lt_scaleExponent_of_lt_learnExponent hx hα hc0 hu.2 hu.1
      obtain ⟨u, hmem, -⟩ := hfreq2.exists
      have h2 : 0 < 1 - c / (2 * α) := by linarith [hmem.2]
      have h3 : c / (1 - c / (2 * α)) ≤ assouadSpectrumAt K x (c / (2 * α)) :=
        le_limsup_of_frequently_le (hfreq2.mono fun u hu => hu.2.le)
          (Necessity.isBoundedUnder_le_scaleExponent hx hmem.2)
      rw [div_le_iff₀ h2] at h3
      refine le_crossing_of_le hα hmem ?_
      show c ≤ (1 - c / (2 * α)) * assouadSpectrumAt K x (c / (2 * α))
      linarith
  · refine crossing_le fun θ hθ => ?_
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have h1 : c < 2 * α * θ := hc.trans_le (min_le_left _ _)
    have h2 : c < (1 - θ) * assouadSpectrumAt K x θ := hc.trans_le (min_le_right _ _)
    have h3 : 0 < 1 - θ := by linarith [hθ.2]
    have h4 : c / (1 - θ) < limsup (scaleExponent K x θ) atTop := by
      rw [div_lt_iff₀ h3]
      unfold assouadSpectrumAt at h2
      linarith
    have hfreq : ∃ᶠ u in atTop, c / (1 - θ) < scaleExponent K x θ u :=
      frequently_lt_of_lt_limsup
        (Necessity.isBoundedUnder_ge_scaleExponent hx hθ.2).isCoboundedUnder_le h4
    exact le_limsup_of_frequently_le
      (hfreq.mono fun u hu => (Learning.lt_learnExponent_of_lt K x hα.le hθ h1 hu).le) hbl

/-- **The guaranteed rate and the lower spectrum.** The lower limit of the learning exponent is
the crossing value of the profile `θ ↦ (1 - θ) * lowerSpectrumAt K x θ`. -/
theorem liminf_learnExponent {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K) {α : ℝ}
    (hα : 0 < α) :
    liminf (learnExponent K x α) atTop =
      crossing α (fun θ => (1 - θ) * lowerSpectrumAt K x θ) := by
  have hbl := Learning.isBoundedUnder_le_learnExponent K x hα.le
  have hbg := Learning.isBoundedUnder_ge_learnExponent hx hα.le
  apply le_antisymm
  · refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    rcases le_or_gt c 0 with hc0 | hc0
    · exact hc0.trans (crossing_nonneg hα.le fun θ hθ =>
        mul_nonneg (by linarith [hθ.2]) (lowerSpectrumAt_mem_Icc K hx hθ).1)
    · have hev : ∀ᶠ u in atTop, c < learnExponent K x α u :=
        eventually_lt_of_lt_liminf hc hbg
      have hev2 : ∀ᶠ u in atTop, c / (2 * α) ∈ Ioo (0 : ℝ) 1 ∧
          c / (1 - c / (2 * α)) < scaleExponent K x (c / (2 * α)) u :=
        (hev.and (eventually_gt_atTop 0)).mono fun u hu =>
          Learning.lt_scaleExponent_of_lt_learnExponent hx hα hc0 hu.2 hu.1
      obtain ⟨u, hmem, -⟩ := hev2.exists
      have h2 : 0 < 1 - c / (2 * α) := by linarith [hmem.2]
      have h3 : c / (1 - c / (2 * α)) ≤ lowerSpectrumAt K x (c / (2 * α)) :=
        le_liminf_of_le
          (Necessity.isBoundedUnder_le_scaleExponent hx hmem.2).isCoboundedUnder_ge
          (hev2.mono fun u hu => hu.2.le)
      rw [div_le_iff₀ h2] at h3
      refine le_crossing_of_le hα hmem ?_
      show c ≤ (1 - c / (2 * α)) * lowerSpectrumAt K x (c / (2 * α))
      linarith
  · refine crossing_le fun θ hθ => ?_
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have h1 : c < 2 * α * θ := hc.trans_le (min_le_left _ _)
    have h2 : c < (1 - θ) * lowerSpectrumAt K x θ := hc.trans_le (min_le_right _ _)
    have h3 : 0 < 1 - θ := by linarith [hθ.2]
    have h4 : c / (1 - θ) < liminf (scaleExponent K x θ) atTop := by
      rw [div_lt_iff₀ h3]
      unfold lowerSpectrumAt at h2
      linarith
    have hev : ∀ᶠ u in atTop, c / (1 - θ) < scaleExponent K x θ u :=
      eventually_lt_of_lt_liminf h4 (Necessity.isBoundedUnder_ge_scaleExponent hx hθ.2)
    exact le_liminf_of_le hbl.isCoboundedUnder_ge
      (hev.mono fun u hu => (Learning.lt_learnExponent_of_lt K x hα.le hθ h1 hu).le)

/-! ### The classical exponent and monotonicity in `α` -/

/-- A set of dimension `s` at all scales gives the classical exponent `2 α s / (2 α + s)`. -/
theorem crossing_const {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    crossing α (fun θ => (1 - θ) * s) = 2 * α * s / (2 * α + s) := by
  have hpos : 0 < 2 * α + s := by positivity
  apply le_antisymm
  · exact crossing_le fun θ _ => Learning.min_le_classical hα hs.le θ
  · have e : 2 * α * s / (2 * α + s) / (2 * α) = s / (2 * α + s) := by field_simp
    have hmem : 2 * α * s / (2 * α + s) / (2 * α) ∈ Ioo (0 : ℝ) 1 := by
      rw [e]
      exact ⟨by positivity, by rw [div_lt_one hpos]; linarith⟩
    refine le_crossing_of_le hα hmem ?_
    rw [e]
    show 2 * α * s / (2 * α + s) ≤ (1 - s / (2 * α + s)) * s
    apply le_of_eq
    field_simp
    ring

/-- The classical exponent of the space of dimension `d` is the largest possible. -/
theorem crossing_le_classical {φ : ℝ → ℝ} (h : Admissible d φ) {α : ℝ} (hα : 0 < α) :
    crossing α (fun θ => (1 - θ) * φ θ) ≤ 2 * α * d / (2 * α + d) := by
  refine crossing_le fun θ hθ => ?_
  have h1 : (1 - θ) * φ θ ≤ (1 - θ) * d :=
    mul_le_mul_of_nonneg_left (h.1 θ hθ).2 (by linarith [hθ.2])
  exact (min_le_min le_rfl h1).trans (Learning.min_le_classical hα (Nat.cast_nonneg d) θ)

/-- If the pointwise Assouad spectrum of `K` at `x` is the constant `s > 0`, then the upper limit
of the learning exponent is the classical exponent `2 α s / (2 α + s)`. -/
theorem limsup_learnExponent_of_const {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (h : ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrumAt K x θ = s) :
    limsup (learnExponent K x α) atTop = 2 * α * s / (2 * α + s) := by
  rw [limsup_learnExponent hx hα, ← crossing_const hα hs]
  exact crossing_congr fun θ hθ => by rw [h θ hθ]

/-- For each set in `Fin d → ℝ` the upper limit of the learning exponent is at most the
classical exponent `2 α d / (2 α + d)`. -/
theorem limsup_learnExponent_le_classical {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {α : ℝ} (hα : 0 < α) :
    limsup (learnExponent K x α) atTop ≤ 2 * α * d / (2 * α + d) := by
  rw [limsup_learnExponent hx hα]
  exact crossing_le_classical (admissible_assouadSpectrumAt K hx) hα

/-- The crossing value does not decrease in `α`. -/
theorem crossing_mono {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (G : ℝ → ℝ) :
    crossing α G ≤ crossing β G := by
  refine crossing_le fun θ hθ => ?_
  have h1 : 2 * α * θ ≤ 2 * β * θ := by nlinarith [hθ.1]
  exact (min_le_min h1 le_rfl).trans (le_crossing (hα.trans hαβ) G hθ)

/-- `crossing α G / α` does not increase in `α`, for `G ≥ 0`. -/
theorem crossing_div_antitone {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {G : ℝ → ℝ}
    (hG : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ G θ) : crossing β G / β ≤ crossing α G / α := by
  have hβ : 0 < β := hα.trans_le hαβ
  rw [div_le_div_iff₀ hβ hα]
  have h1 : crossing β G ≤ β / α * crossing α G := by
    refine crossing_le fun θ hθ => ?_
    have h2 : (1 : ℝ) ≤ β / α := (one_le_div hα).mpr hαβ
    have h3 := mul_le_mul_of_nonneg_left (le_crossing hα.le G hθ) (by positivity : 0 ≤ β / α)
    refine le_trans ?_ h3
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ β / α)]
    refine min_le_min (le_of_eq ?_) ?_
    · field_simp
    · nlinarith [hG θ hθ]
  have h4 := mul_le_mul_of_nonneg_right h1 hα.le
  have e : β / α * crossing α G * α = crossing α G * β := by field_simp
  linarith

/-! ### The crossing values give the spectrum back -/

/-- The spectrum can be read from the crossing values. -/
theorem le_profile_iff {φ : ℝ → ℝ} (h : Admissible d φ) {θ c : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hc : 0 < c) :
    c ≤ (1 - θ) * φ θ ↔ c ≤ crossing (c / (2 * θ)) (fun η => (1 - η) * φ η) := by
  have hθ0 : 0 < θ := hθ.1
  have hα : 0 < c / (2 * θ) := by positivity
  have e : c / (2 * (c / (2 * θ))) = θ := by field_simp
  constructor
  · intro hle
    refine le_crossing_of_le hα (by rw [e]; exact hθ) ?_
    rw [e]
    exact hle
  · intro hle
    have hcφ : ContinuousAt φ θ := h.continuousOn.continuousAt (Ioo_mem_nhds hθ.1 hθ.2)
    have hcG : ContinuousAt (fun η : ℝ => (1 - η) * φ η) θ :=
      (continuousAt_const.sub continuousAt_id).mul hcφ
    have hmap : ContinuousAt (fun c' : ℝ => c' / (2 * (c / (2 * θ)))) c :=
      continuousAt_id.div_const _
    have hcomp : Tendsto (fun c' : ℝ => (1 - c' / (2 * (c / (2 * θ)))) *
        φ (c' / (2 * (c / (2 * θ))))) (𝓝 c) (𝓝 ((1 - θ) * φ θ)) := by
      have h1 : ContinuousAt (fun η : ℝ => (1 - η) * φ η) (c / (2 * (c / (2 * θ)))) := by
        rw [e]
        exact hcG
      have h2 := (ContinuousAt.comp (f := fun c' : ℝ => c' / (2 * (c / (2 * θ))))
        (g := fun η : ℝ => (1 - η) * φ η) h1 hmap).tendsto
      simp only [Function.comp_def, e] at h2
      exact h2
    have hev : ∀ᶠ c' in 𝓝[<] c, c' ≤ (1 - c' / (2 * (c / (2 * θ)))) *
        φ (c' / (2 * (c / (2 * θ)))) := by
      filter_upwards [Ioo_mem_nhdsLT hc] with c' hc'
      exact (lt_of_lt_crossing hα hc'.1 h.2.1 (hc'.2.trans_le hle)).2.le
    exact le_of_tendsto_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hcomp.mono_left nhdsWithin_le_nhds) hev

namespace Learning

/-- One half of `eq_of_crossing_eq`. -/
theorem profile_le_of_crossing_eq {φ ψ : ℝ → ℝ} (hφ : Admissible d φ) (hψ : Admissible d ψ)
    (h : ∀ α : ℝ, 0 < α →
      crossing α (fun θ => (1 - θ) * φ θ) = crossing α (fun θ => (1 - θ) * ψ θ))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : (1 - θ) * φ θ ≤ (1 - θ) * ψ θ := by
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  rcases (mul_nonneg h1.le (hφ.1 θ hθ).1).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg h1.le (hψ.1 θ hθ).1
  · have h2 := (le_profile_iff hφ hθ h0).mp le_rfl
    rw [h _ (div_pos h0 (mul_pos two_pos hθ.1))] at h2
    exact (le_profile_iff hψ hθ h0).mpr h2

end Learning

/-- Two admissible functions with the same crossing values for every `α > 0` are equal on
`(0, 1)`. -/
theorem eq_of_crossing_eq {φ ψ : ℝ → ℝ} (hφ : Admissible d φ) (hψ : Admissible d ψ)
    (h : ∀ α : ℝ, 0 < α →
      crossing α (fun θ => (1 - θ) * φ θ) = crossing α (fun θ => (1 - θ) * ψ θ)) :
    ∀ θ ∈ Ioo (0 : ℝ) 1, φ θ = ψ θ := by
  intro θ hθ
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h2 := le_antisymm (Learning.profile_le_of_crossing_eq hφ hψ h hθ)
    (Learning.profile_le_of_crossing_eq hψ hφ (fun α hα => (h α hα).symm) hθ)
  exact mul_left_cancel₀ h1.ne' h2

/-! ### Which rate curves occur -/

/-- **Which rate curves occur.** A function `Λ` of `α > 0` is the upper limit of the learning
exponent of some set in `Fin d → ℝ` at one of its points if and only if `Λ α` is the crossing
value of one function with the conditions of the classification. -/
theorem exists_learnExponent_eq_iff (d : ℕ) [NeZero d] (Λ : ℝ → ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K, ∀ α : ℝ, 0 < α →
        limsup (learnExponent K x α) atTop = Λ α) ↔
      ∃ φ : ℝ → ℝ, Admissible d φ ∧
        ∀ α : ℝ, 0 < α → Λ α = crossing α (fun θ => (1 - θ) * φ θ) := by
  constructor
  · rintro ⟨K, x, hx, h⟩
    exact ⟨assouadSpectrumAt K x, admissible_assouadSpectrumAt K hx, fun α hα => by
      rw [← h α hα, limsup_learnExponent hx hα]⟩
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨K, x, hx, hK⟩ := (exists_assouadSpectrumAt_eq_iff d φ).mpr hφ
    refine ⟨K, x, hx, fun α hα => ?_⟩
    rw [limsup_learnExponent hx hα, h α hα]
    exact crossing_congr fun θ hθ => by rw [hK θ hθ]

/-- **Which pairs of rate curves occur.** A pair of functions of `α > 0` is the pair (lower
limit, upper limit) of the learning exponent of some set in `Fin d → ℝ` at one of its points if
and only if the two functions are the crossing values of two functions `ψ ≤ φ` with the
conditions of the classification. -/
theorem exists_learnExponents_eq_iff (d : ℕ) [NeZero d] (Λ₁ Λ₂ : ℝ → ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K, ∀ α : ℝ, 0 < α →
        liminf (learnExponent K x α) atTop = Λ₁ α ∧
          limsup (learnExponent K x α) atTop = Λ₂ α) ↔
      ∃ ψ φ : ℝ → ℝ, Admissible d ψ ∧ Admissible d φ ∧ (∀ θ ∈ Ioo (0 : ℝ) 1, ψ θ ≤ φ θ) ∧
        ∀ α : ℝ, 0 < α → Λ₁ α = crossing α (fun θ => (1 - θ) * ψ θ) ∧
          Λ₂ α = crossing α (fun θ => (1 - θ) * φ θ) := by
  constructor
  · rintro ⟨K, x, hx, h⟩
    refine ⟨lowerSpectrumAt K x, assouadSpectrumAt K x, admissible_lowerSpectrumAt K hx,
      admissible_assouadSpectrumAt K hx,
      fun θ hθ => lowerSpectrumAt_le_assouadSpectrumAt K hx hθ, fun α hα => ⟨?_, ?_⟩⟩
    · rw [← (h α hα).1, liminf_learnExponent hx hα]
    · rw [← (h α hα).2, limsup_learnExponent hx hα]
  · rintro ⟨ψ, φ, hψ, hφ, hle, h⟩
    obtain ⟨K, x, hx, hK⟩ := (exists_spectra_eq_iff d ψ φ).mpr ⟨hψ, hφ, hle⟩
    refine ⟨K, x, hx, fun α hα => ⟨?_, ?_⟩⟩
    · rw [liminf_learnExponent hx hα, (h α hα).1]
      exact crossing_congr fun θ hθ => by rw [(hK θ hθ).1]
    · rw [limsup_learnExponent hx hα, (h α hα).2]
      exact crossing_congr fun θ hθ => by rw [(hK θ hθ).2]

end Fractals.Pointwise
