/-
The pointwise spectra do not depend on the metric.

All main theorems of this project are stated in `Fin d → ℝ` with the maximum metric. This file
shows that the pointwise Assouad spectrum and the pointwise lower spectrum do not change under a
surjective map onto `Fin d → ℝ` that changes distances by at most a constant factor in both
directions. A special case is the map from `EuclideanSpace ℝ (Fin d)` with the Euclidean metric
onto `Fin d → ℝ` with the maximum metric.

The idea of the proof. Let the factor be `c = 2 ^ κ` and let `τ = κ / θ`. A cover of the part of
the image set in a ball gives a cover of the part of the set in a ball, and the reverse. The
radii change by the factor `c`. In `Fin d → ℝ` a change of the small radius by a constant factor
changes the count by a constant factor. So the logarithm of the count at the scale `u` on one
side is at most the logarithm of the count at the scale `u - τ` on the other side plus a
constant. The upper limit and the lower limit of the exponent do not see the constant and the
shift.
-/
import Fractals.Pointwise.Necessity

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-! ### Helper lemmas

The helper lemmas are in the namespace `Euclid`, so that their names do not meet the names in
other files. -/

namespace Euclid

section Limits

/-- The map `u ↦ u - τ` tends to infinity. -/
theorem tendsto_sub_const_atTop (τ : ℝ) : Tendsto (fun u : ℝ => u - τ) atTop atTop := by
  have h : Tendsto (fun u : ℝ => u + -τ) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-τ) tendsto_id
  simpa only [sub_eq_add_neg] using h

/-- If eventually `g u ≤ b / u + f (u - τ)` and `f` is eventually bounded above, then `g` is
eventually bounded above. -/
theorem isBoundedUnder_le_of_eventually_le_shift {f g : ℝ → ℝ} {b τ : ℝ}
    (hf : IsBoundedUnder (· ≤ ·) atTop f)
    (h : ∀ᶠ u in atTop, g u ≤ b / u + f (u - τ)) : IsBoundedUnder (· ≤ ·) atTop g := by
  obtain ⟨M, hM⟩ := hf.eventually_le
  have h2 : ∀ᶠ u in atTop, f (u - τ) ≤ M := (tendsto_sub_const_atTop τ).eventually hM
  have h3 : ∀ᶠ u : ℝ in atTop, b / u < 1 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds one_pos)
  refine isBoundedUnder_of_eventually_le (a := 1 + M) ?_
  filter_upwards [h, h2, h3] with u hu h2u h3u
  linarith

/-- A comparison of upper limits with a shift. If eventually `g u ≤ b / u + f (u - τ)`, then the
upper limit of `g` is at most the upper limit of `f`. -/
theorem limsup_le_of_eventually_le_shift {f g : ℝ → ℝ} {b τ : ℝ}
    (hf : IsBoundedUnder (· ≤ ·) atTop f) (hg : IsBoundedUnder (· ≥ ·) atTop g)
    (h : ∀ᶠ u in atTop, g u ≤ b / u + f (u - τ)) :
    limsup g atTop ≤ limsup f atTop := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set L := limsup f atTop with hL
  have h1 : ∀ᶠ v in atTop, f v < L + ε / 2 := eventually_lt_of_limsup_lt (by linarith) hf
  have h2 : ∀ᶠ u in atTop, f (u - τ) < L + ε / 2 := (tendsto_sub_const_atTop τ).eventually h1
  have h3 : ∀ᶠ u : ℝ in atTop, b / u < ε / 2 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds (half_pos hε))
  have h4 : ∀ᶠ u in atTop, g u ≤ L + ε := by
    filter_upwards [h, h2, h3] with u hu h2u h3u
    linarith
  exact limsup_le_of_le hg.isCoboundedUnder_le h4

/-- A comparison of lower limits with a shift. If eventually `g u ≤ b / u + f (u - τ)`, then the
lower limit of `g` is at most the lower limit of `f`. -/
theorem liminf_le_of_eventually_le_shift {f g : ℝ → ℝ} {b τ : ℝ}
    (hf : IsBoundedUnder (· ≤ ·) atTop f) (hg : IsBoundedUnder (· ≥ ·) atTop g)
    (h : ∀ᶠ u in atTop, g u ≤ b / u + f (u - τ)) :
    liminf g atTop ≤ liminf f atTop := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set L := liminf f atTop with hL
  have h1 : ∃ᶠ v in atTop, f v < L + ε / 2 :=
    frequently_lt_of_liminf_lt hf.isCoboundedUnder_ge (by linarith)
  have hτ : Tendsto (fun v : ℝ => v + τ) atTop atTop :=
    tendsto_atTop_add_const_right atTop τ tendsto_id
  have h2 : ∃ᶠ u in atTop, f (u - τ) < L + ε / 2 := by
    refine hτ.frequently (p := fun u => f (u - τ) < L + ε / 2) (h1.mono fun v hv => ?_)
    have e : v + τ - τ = v := by ring
    simpa only [e] using hv
  have h3 : ∀ᶠ u : ℝ in atTop, b / u < ε / 2 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds (half_pos hε))
  have h4 : ∃ᶠ u in atTop, g u ≤ L + ε := by
    refine (h2.and_eventually (h.and h3)).mono ?_
    rintro u ⟨h2u, hu, h3u⟩
    linarith
  exact liminf_le_of_frequently_le h4 hg

/-- The step from the logarithms of the counts to the exponents. -/
theorem div_le_shift {A B C u τ θ : ℝ} (hAB : A ≤ B + C) (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hu : τ < u)
    (hθ : θ < 1) :
    A / (u * (1 - θ)) ≤ C / (1 - θ) / u + B / ((u - τ) * (1 - θ)) := by
  have h1 : 0 < 1 - θ := by linarith
  have hu0 : 0 < u := by linarith
  have hu' : 0 < u - τ := by linarith
  have e : C / (1 - θ) / u + B / (u * (1 - θ)) = (B + C) / (u * (1 - θ)) := by
    field_simp
    ring
  have h2 : A / (u * (1 - θ)) ≤ (B + C) / (u * (1 - θ)) :=
    div_le_div_of_nonneg_right hAB (by positivity)
  have h3 : B / (u * (1 - θ)) ≤ B / ((u - τ) * (1 - θ)) :=
    div_le_div_of_nonneg_left hB (by positivity) (by nlinarith)
  linarith

/-- The logarithm to base 2 of a natural number is not negative. -/
theorem logb_natCast_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, Nat.cast_zero, Real.logb_zero]
  · exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr h)

end Limits

section Cover

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} {c : ℝ}

/-- A cover is pushed forward: the images of the centres are the new centres, and the radius is
multiplied by `c`. -/
theorem coveredBy_image (h1 : ∀ p q, dist (f p) (f q) ≤ c * dist p q) (hc : 0 ≤ c) {E : Set X}
    {r : ℝ} {n : ℕ} (h : CoveredBy E r n) : CoveredBy (f '' E) (c * r) n := by
  classical
  obtain ⟨F, hF, hEF⟩ := h
  refine ⟨F.image f, Finset.card_image_le.trans hF, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hEF hp)
  refine mem_iUnion₂.mpr ⟨f q, Finset.mem_image_of_mem f hq, ?_⟩
  rw [mem_closedBall] at hpq ⊢
  exact (h1 p q).trans (mul_le_mul_of_nonneg_left hpq hc)

/-- A cover of the image is pulled back: for each centre choose a point that `f` maps to it. The
radius is multiplied by `c`. -/
theorem coveredBy_of_image (hf : Function.Surjective f)
    (h2 : ∀ p q, dist p q ≤ c * dist (f p) (f q)) (hc : 0 ≤ c) {E : Set X} {r : ℝ} {n : ℕ}
    (h : CoveredBy (f '' E) r n) : CoveredBy E (c * r) n := by
  classical
  obtain ⟨F, hF, hEF⟩ := h
  refine ⟨F.image (Function.surjInv hf), Finset.card_image_le.trans hF, ?_⟩
  intro p hp
  obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.mp (hEF (mem_image_of_mem f hp))
  refine mem_iUnion₂.mpr ⟨Function.surjInv hf y, Finset.mem_image_of_mem _ hy, ?_⟩
  rw [mem_closedBall] at hpy ⊢
  have h := h2 p (Function.surjInv hf y)
  rw [Function.surjInv_eq hf y] at h
  exact h.trans (mul_le_mul_of_nonneg_left hpy hc)

/-- The image of the part of `K` in a ball of radius `R` is in the ball of radius `c * R`. -/
theorem image_inter_closedBall_subset (h1 : ∀ p q, dist (f p) (f q) ≤ c * dist p q) (hc : 0 ≤ c)
    (K : Set X) (x : X) (R : ℝ) :
    f '' (K ∩ closedBall x R) ⊆ f '' K ∩ closedBall (f x) (c * R) := by
  rintro _ ⟨p, ⟨hpK, hpx⟩, rfl⟩
  exact ⟨mem_image_of_mem f hpK, mem_closedBall.mpr
    ((h1 p x).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hpx) hc))⟩

/-- The part of the image of `K` in a ball of radius `R` is in the image of the part of `K` in
the ball of radius `c * R`. -/
theorem inter_closedBall_subset_image (h2 : ∀ p q, dist p q ≤ c * dist (f p) (f q)) (hc : 0 ≤ c)
    (K : Set X) (x : X) (R : ℝ) :
    f '' K ∩ closedBall (f x) R ⊆ f '' (K ∩ closedBall x (c * R)) := by
  rintro _ ⟨⟨p, hpK, rfl⟩, hpx⟩
  exact ⟨p, ⟨hpK, mem_closedBall.mpr
    ((h2 p x).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hpx) hc))⟩, rfl⟩

/-- From the image to the set: a cover of the part of `f '' K` in the ball of radius `c * R` by
balls of radius `r` gives a cover of the part of `K` in the ball of radius `R` by balls of radius
`c * r`. -/
theorem coveredBy_inter_of_image (hf : Function.Surjective f) (hc : 0 ≤ c)
    (h1 : ∀ p q, dist (f p) (f q) ≤ c * dist p q) (h2 : ∀ p q, dist p q ≤ c * dist (f p) (f q))
    {K : Set X} {x : X} {R r : ℝ} {n : ℕ}
    (h : CoveredBy (f '' K ∩ closedBall (f x) (c * R)) r n) :
    CoveredBy (K ∩ closedBall x R) (c * r) n :=
  coveredBy_of_image hf h2 hc (h.subset (image_inter_closedBall_subset h1 hc K x R))

/-- From the set to the image: a cover of the part of `K` in the ball of radius `c * R` by balls
of radius `r` gives a cover of the part of `f '' K` in the ball of radius `R` by balls of radius
`c * r`. -/
theorem coveredBy_image_inter (hc : 0 ≤ c) (h1 : ∀ p q, dist (f p) (f q) ≤ c * dist p q)
    (h2 : ∀ p q, dist p q ≤ c * dist (f p) (f q)) {K : Set X} {x : X} {R r : ℝ} {n : ℕ}
    (h : CoveredBy (K ∩ closedBall x (c * R)) r n) :
    CoveredBy (f '' K ∩ closedBall (f x) R) (c * r) n :=
  (coveredBy_image h1 hc h).subset (inter_closedBall_subset_image h2 hc K x R)

end Cover

section Count

variable {X : Type*} [PseudoMetricSpace X] {d : ℕ} {f : X → Fin d → ℝ}

/-- The part of `K` in a ball has a finite cover by balls of any positive radius, because this
is true for the image in `Fin d → ℝ`. -/
theorem exists_coveredBy_inter (hf : Function.Surjective f) {c : ℝ} (hc : 0 < c)
    (h1 : ∀ p q, dist (f p) (f q) ≤ c * dist p q) (h2 : ∀ p q, dist p q ≤ c * dist (f p) (f q))
    (K : Set X) (x : X) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ n, CoveredBy (K ∩ closedBall x R) r n := by
  have hb : Bornology.IsBounded (f '' K ∩ closedBall (f x) (c * R)) :=
    isBounded_closedBall.subset inter_subset_right
  obtain ⟨n, hn⟩ := exists_coveredBy_of_isBounded hb (div_pos hr hc)
  have h3 := coveredBy_inter_of_image hf hc.le h1 h2 hn
  have e : c * (r / c) = r := by field_simp
  rw [e] at h3
  exact ⟨n, h3⟩

variable {κ : ℝ}

/-- The logarithm of the count for `K` at the scale `u` is at most the logarithm of the count
for `f '' K` at the scale `u - κ / θ` plus a constant. -/
theorem logb_covNum_le_image (hf : Function.Surjective f) (hκ : 0 ≤ κ)
    (h1 : ∀ p q, dist (f p) (f q) ≤ (2 : ℝ) ^ κ * dist p q)
    (h2 : ∀ p q, dist p q ≤ (2 : ℝ) ^ κ * dist (f p) (f q))
    {K : Set X} {x : X} (hx : x ∈ K) {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) ≤
      Real.logb 2 (covNum (f '' K ∩ closedBall (f x) ((2 : ℝ) ^ (-(θ * (u - κ / θ)))))
        ((2 : ℝ) ^ (-(u - κ / θ)))) + (d : ℝ) * (κ / θ + κ + 1) := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ κ := by positivity
  have hfx : f x ∈ f '' K := mem_image_of_mem f hx
  have hτ : 0 ≤ κ / θ := by positivity
  -- A cover of the part of `f '' K` by balls of the small radius `2 ^ (-(u + κ))`.
  have hY := coveredBy_covNum
    (Necessity.coveredBy_inter (f '' K) (f x) (θ * (u - κ / θ)) (u + κ))
  have eR : (2 : ℝ) ^ (-(θ * (u - κ / θ))) = (2 : ℝ) ^ κ * (2 : ℝ) ^ (-(θ * u)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    field_simp
    ring
  have er : (2 : ℝ) ^ κ * (2 : ℝ) ^ (-(u + κ)) = (2 : ℝ) ^ (-u) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [eR] at hY
  have hX := coveredBy_inter_of_image hf hc.le h1 h2 hY
  rw [er] at hX
  have hN := covNum_le hX
  rw [← eR] at hN
  obtain ⟨n, hn⟩ := exists_coveredBy_inter hf hc h1 h2 K x ((2 : ℝ) ^ (-(θ * u)))
    (r := (2 : ℝ) ^ (-u)) (by positivity)
  have hpos : (0 : ℝ) < covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) :=
    Nat.cast_pos.mpr (covNum_pos ⟨x, hx, mem_closedBall_self (by positivity)⟩ hn)
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos (Nat.cast_le.mpr hN)
  have h4 := Necessity.logb_covNum_coarsen (d := d) hfx (θ * (u - κ / θ)) (v := u - κ / θ)
    (u := u + κ) (by linarith)
  have e : u + κ - (u - κ / θ) + 1 = κ / θ + κ + 1 := by ring
  rw [e] at h4
  linarith

/-- The logarithm of the count for `f '' K` at the scale `u` is at most the logarithm of the
count for `K` at the scale `u - κ / θ` plus a constant. -/
theorem logb_covNum_image_le (hf : Function.Surjective f) (hκ : 0 ≤ κ)
    (h1 : ∀ p q, dist (f p) (f q) ≤ (2 : ℝ) ^ κ * dist p q)
    (h2 : ∀ p q, dist p q ≤ (2 : ℝ) ^ κ * dist (f p) (f q))
    {K : Set X} {x : X} (hx : x ∈ K) {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    Real.logb 2 (covNum (f '' K ∩ closedBall (f x) ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) ≤
      Real.logb 2 (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * (u - κ / θ)))))
        ((2 : ℝ) ^ (-(u - κ / θ)))) + (d : ℝ) * (κ / θ + κ + 1) := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ κ := by positivity
  have hfx : f x ∈ f '' K := mem_image_of_mem f hx
  have hτ : 0 ≤ κ / θ := by positivity
  -- A cover of the part of `K` by balls of the radius `2 ^ (-(u - κ / θ))`.
  obtain ⟨n, hn⟩ := exists_coveredBy_inter hf hc h1 h2 K x ((2 : ℝ) ^ (-(θ * (u - κ / θ))))
    (r := (2 : ℝ) ^ (-(u - κ / θ))) (by positivity)
  have hXc := coveredBy_covNum hn
  have eR : (2 : ℝ) ^ (-(θ * (u - κ / θ))) = (2 : ℝ) ^ κ * (2 : ℝ) ^ (-(θ * u)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    field_simp
    ring
  have er : (2 : ℝ) ^ κ * (2 : ℝ) ^ (-(u - κ / θ)) = (2 : ℝ) ^ (-(u - κ / θ - κ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [eR] at hXc
  have hYc := coveredBy_image_inter hc.le h1 h2 hXc
  rw [er] at hYc
  have hN := covNum_le hYc
  rw [← eR] at hN
  have hpos : (0 : ℝ) < covNum (f '' K ∩ closedBall (f x) ((2 : ℝ) ^ (-(θ * u))))
      ((2 : ℝ) ^ (-(u - κ / θ - κ))) :=
    lt_of_lt_of_le one_pos (Necessity.one_le_covNum hfx _ _)
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos (Nat.cast_le.mpr hN)
  have h4 := Necessity.logb_covNum_coarsen (d := d) hfx (θ * u) (v := u - κ / θ - κ) (u := u)
    (by linarith)
  have e : u - (u - κ / θ - κ) + 1 = κ / θ + κ + 1 := by ring
  rw [e] at h4
  linarith

/-- The exponent for `K` at the scale `u` is at most the exponent for `f '' K` at the scale
`u - κ / θ` plus a term that tends to zero. -/
theorem scaleExponent_le_image (hf : Function.Surjective f) (hκ : 0 ≤ κ)
    (h1 : ∀ p q, dist (f p) (f q) ≤ (2 : ℝ) ^ κ * dist p q)
    (h2 : ∀ p q, dist p q ≤ (2 : ℝ) ^ κ * dist (f p) (f q))
    {K : Set X} {x : X} (hx : x ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : κ / θ < u) :
    scaleExponent K x θ u ≤
      (d : ℝ) * (κ / θ + κ + 1) / (1 - θ) / u + scaleExponent (f '' K) (f x) θ (u - κ / θ) := by
  unfold scaleExponent
  exact div_le_shift (logb_covNum_le_image hf hκ h1 h2 hx hθ.1 u)
    (Necessity.logb_covNum_nonneg (mem_image_of_mem f hx) _ _) (div_nonneg hκ hθ.1.le) hu hθ.2

/-- The exponent for `f '' K` at the scale `u` is at most the exponent for `K` at the scale
`u - κ / θ` plus a term that tends to zero. -/
theorem scaleExponent_image_le (hf : Function.Surjective f) (hκ : 0 ≤ κ)
    (h1 : ∀ p q, dist (f p) (f q) ≤ (2 : ℝ) ^ κ * dist p q)
    (h2 : ∀ p q, dist p q ≤ (2 : ℝ) ^ κ * dist (f p) (f q))
    {K : Set X} {x : X} (hx : x ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : κ / θ < u) :
    scaleExponent (f '' K) (f x) θ u ≤
      (d : ℝ) * (κ / θ + κ + 1) / (1 - θ) / u + scaleExponent K x θ (u - κ / θ) := by
  unfold scaleExponent
  exact div_le_shift (logb_covNum_image_le hf hκ h1 h2 hx hθ.1 u)
    (logb_natCast_nonneg _) (div_nonneg hκ hθ.1.le) hu hθ.2

/-- The upper limits of the two exponents are equal, and the lower limits are equal. -/
theorem limsup_liminf_image (f : X → Fin d → ℝ) (hf : Function.Surjective f) {c : ℝ}
    (hc : 1 ≤ c) (h1 : ∀ p q, dist (f p) (f q) ≤ c * dist p q)
    (h2 : ∀ p q, dist p q ≤ c * dist (f p) (f q)) (K : Set X) {x : X} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    limsup (scaleExponent (f '' K) (f x) θ) atTop = limsup (scaleExponent K x θ) atTop ∧
      liminf (scaleExponent (f '' K) (f x) θ) atTop = liminf (scaleExponent K x θ) atTop := by
  -- Write `c = 2 ^ κ`.
  have hκ : 0 ≤ Real.logb 2 c := Real.logb_nonneg (by norm_num) hc
  have hcκ : (2 : ℝ) ^ Real.logb 2 c = c :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  rw [← hcκ] at h1 h2
  set κ := Real.logb 2 c with hκdef
  have hfx : f x ∈ f '' K := mem_image_of_mem f hx
  -- The two comparisons of the exponents.
  have hXY : ∀ᶠ u in atTop, scaleExponent K x θ u ≤
      (d : ℝ) * (κ / θ + κ + 1) / (1 - θ) / u + scaleExponent (f '' K) (f x) θ (u - κ / θ) :=
    (eventually_gt_atTop (κ / θ)).mono fun u hu => scaleExponent_le_image hf hκ h1 h2 hx hθ hu
  have hYX : ∀ᶠ u in atTop, scaleExponent (f '' K) (f x) θ u ≤
      (d : ℝ) * (κ / θ + κ + 1) / (1 - θ) / u + scaleExponent K x θ (u - κ / θ) :=
    (eventually_gt_atTop (κ / θ)).mono fun u hu => scaleExponent_image_le hf hκ h1 h2 hx hθ hu
  -- The bounds for the two exponents.
  have hY_le := Necessity.isBoundedUnder_le_scaleExponent hfx hθ.2
  have hY_ge := Necessity.isBoundedUnder_ge_scaleExponent hfx hθ.2
  have hX_ge : IsBoundedUnder (· ≥ ·) atTop (scaleExponent K x θ) :=
    isBoundedUnder_of_eventually_ge (a := 0) ((eventually_ge_atTop 0).mono fun u hu =>
      div_nonneg (logb_natCast_nonneg _) (mul_nonneg hu (by linarith [hθ.2])))
  have hX_le : IsBoundedUnder (· ≤ ·) atTop (scaleExponent K x θ) :=
    isBoundedUnder_le_of_eventually_le_shift hY_le hXY
  exact ⟨le_antisymm (limsup_le_of_eventually_le_shift hX_le hY_ge hYX)
      (limsup_le_of_eventually_le_shift hY_le hX_ge hXY),
    le_antisymm (liminf_le_of_eventually_le_shift hX_le hY_ge hYX)
      (liminf_le_of_eventually_le_shift hY_le hX_ge hXY)⟩

end Count

section Euclidean

open scoped NNReal ENNReal

/-- The map from the Euclidean space onto `Fin d → ℝ` changes distances by at most a constant
factor in both directions. -/
theorem exists_dist_bounds_ofLp (d : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    (∀ p q : EuclideanSpace ℝ (Fin d),
      dist (WithLp.ofLp p : Fin d → ℝ) (WithLp.ofLp q) ≤ c * dist p q) ∧
    (∀ p q : EuclideanSpace ℝ (Fin d),
      dist p q ≤ c * dist (WithLp.ofLp p : Fin d → ℝ) (WithLp.ofLp q)) := by
  have hL := PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)
  have hA := PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)
  refine ⟨max 1 (((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ≥0) : ℝ),
    le_max_left _ _, fun p q => ?_, fun p q => ?_⟩
  · have h := hL.dist_le_mul p q
    rw [NNReal.coe_one, one_mul] at h
    exact h.trans (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
  · have h := hA.le_mul_dist p q
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end Euclidean

end Euclid

/-- A surjective map onto `Fin d → ℝ` that changes distances by at most a factor `c` in both
directions does not change the pointwise Assouad spectrum. -/
theorem assouadSpectrumAt_image {X : Type*} [PseudoMetricSpace X] {d : ℕ} (f : X → Fin d → ℝ)
    (hf : Function.Surjective f) {c : ℝ} (hc : 1 ≤ c)
    (h1 : ∀ p q, dist (f p) (f q) ≤ c * dist p q) (h2 : ∀ p q, dist p q ≤ c * dist (f p) (f q))
    (K : Set X) {x : X} (hx : x ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrumAt (f '' K) (f x) θ = assouadSpectrumAt K x θ :=
  (Euclid.limsup_liminf_image f hf hc h1 h2 K hx hθ).1

/-- The same for the pointwise lower spectrum. -/
theorem lowerSpectrumAt_image {X : Type*} [PseudoMetricSpace X] {d : ℕ} (f : X → Fin d → ℝ)
    (hf : Function.Surjective f) {c : ℝ} (hc : 1 ≤ c)
    (h1 : ∀ p q, dist (f p) (f q) ≤ c * dist p q) (h2 : ∀ p q, dist p q ≤ c * dist (f p) (f q))
    (K : Set X) {x : X} (hx : x ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    lowerSpectrumAt (f '' K) (f x) θ = lowerSpectrumAt K x θ :=
  (Euclid.limsup_liminf_image f hf hc h1 h2 K hx hθ).2

/-- Euclidean metric against maximum metric. -/
theorem assouadSpectrumAt_euclidean {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrumAt (WithLp.ofLp '' K) (WithLp.ofLp x) θ = assouadSpectrumAt K x θ := by
  obtain ⟨c, hc, h1, h2⟩ := Euclid.exists_dist_bounds_ofLp d
  exact assouadSpectrumAt_image (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (WithLp.ofLp_surjective 2) hc h1 h2 K hx hθ

/-- Euclidean metric against maximum metric, for the pointwise lower spectrum. -/
theorem lowerSpectrumAt_euclidean {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    lowerSpectrumAt (WithLp.ofLp '' K) (WithLp.ofLp x) θ = lowerSpectrumAt K x θ := by
  obtain ⟨c, hc, h1, h2⟩ := Euclid.exists_dist_bounds_ofLp d
  exact lowerSpectrumAt_image (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (WithLp.ofLp_surjective 2) hc h1 h2 K hx hθ

end Fractals.Pointwise
