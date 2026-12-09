/-
The box dimension is a floor for the pointwise Assouad spectrum of a uniformly self-embeddable
set.

Käenmäki and Rutar ("Tangents of invariant sets", arXiv:2309.11971, Definition 1.1) call a set
`K` uniformly self-embeddable when each ball about a point of `K` contains a copy of `K` under a
map that changes distances by a controlled factor. For such a set a cover of the part of `K` in a
ball gives a cover of all of `K` at a larger scale. So the count of `K` at small radii is a lower
bound for the two-scale count at each point.
-/
import Fractals.Pointwise.Necessity

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-- `K` is uniformly self-embeddable with the constant `a` (Käenmäki and Rutar, arXiv:2309.11971,
Definition 1.1): each ball about a point of `K` contains a copy of `K` under a map that changes
distances by a factor between `a * r` and `r / a`. -/
def UniformlySelfEmbeddable {X : Type*} [PseudoMetricSpace X] (K : Set X) (a : ℝ) : Prop :=
  0 < a ∧ ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ Metric.diam K → ∃ f : X → X,
    (∀ p ∈ K, f p ∈ K ∩ closedBall z r) ∧
    ∀ p ∈ K, ∀ q ∈ K, a * r * dist p q ≤ dist (f p) (f q) ∧ dist (f p) (f q) ≤ a⁻¹ * r * dist p q

namespace Floor

/-- A cover is pulled back along a map that expands distances. Let `f` map `K` into `E` and let
`c * dist p q ≤ dist (f p) (f q)` on `K`. Then a cover of `E` by `n` balls of radius `ρ` gives a
cover of `K` by `n` balls of radius `2 * ρ / c`. -/
theorem coveredBy_of_expanding {X : Type*} [PseudoMetricSpace X] {K E : Set X} {f : X → X}
    {c ρ : ℝ} (hc : 0 < c) (hf : ∀ p ∈ K, f p ∈ E)
    (hlow : ∀ p ∈ K, ∀ q ∈ K, c * dist p q ≤ dist (f p) (f q)) {n : ℕ} (hE : CoveredBy E ρ n) :
    CoveredBy K (2 * ρ / c) n := by
  classical
  obtain ⟨F, hF, hEF⟩ := hE
  -- For each centre `q` choose a point of `K` whose image is in the ball about `q`, if one exists.
  let g : X → X := fun q => if h : ∃ p ∈ K, f p ∈ closedBall q ρ then h.choose else q
  refine ⟨F.image g, Finset.card_image_le.trans hF, ?_⟩
  intro p hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hEF (hf p hp))
  have hex : ∃ p ∈ K, f p ∈ closedBall q ρ := ⟨p, hp, hpq⟩
  have hg : g q = hex.choose := dite_eq_left hex
  obtain ⟨hp'K, hp'q⟩ := hex.choose_spec
  refine mem_iUnion₂.mpr ⟨g q, Finset.mem_image_of_mem g hq, ?_⟩
  rw [hg, mem_closedBall, le_div_iff₀ hc]
  have h1 := hlow p hp _ hp'K
  have h2 : dist (f p) (f hex.choose) ≤ dist (f p) q + dist q (f hex.choose) :=
    dist_triangle _ _ _
  have h3 : dist (f p) q ≤ ρ := mem_closedBall.mp hpq
  have h4 : dist q (f hex.choose) ≤ ρ := by
    rw [dist_comm]
    exact mem_closedBall.mp hp'q
  linarith

end Floor

/-- If `K` has a positive diameter, is uniformly self-embeddable and has at least `δ ^ (-s)`
balls in its optimal cover for arbitrarily small radii `δ` (so its upper box dimension is at
least `s`), then the pointwise Assouad spectrum is at least `s` at every point and every `θ`.
A positive diameter means that `K` is bounded. -/
theorem le_assouadSpectrumAt_of_uniformlySelfEmbeddable {d : ℕ} {K : Set (Fin d → ℝ)} {a : ℝ}
    (hK : UniformlySelfEmbeddable K a) (hdiam : 0 < Metric.diam K)
    {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : ∃ᶠ δ in 𝓝[>] (0 : ℝ), δ ^ (-s) ≤ (covNum K δ : ℝ)) :
    s ≤ assouadSpectrumAt K x θ := by
  obtain ⟨ha, hemb⟩ := hK
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  -- The radius `2 * ρ / (a * R)` with `ρ = 2 ^ (-u)` and `R = 2 ^ (-(θ * u))`.
  have hδ_eq : ∀ u : ℝ, 2 * (2 : ℝ) ^ (-u) / (a * (2 : ℝ) ^ (-(θ * u))) =
      2 / a * (2 : ℝ) ^ (-((1 - θ) * u)) := by
    intro u
    have e : (2 : ℝ) ^ (-u) = (2 : ℝ) ^ (-((1 - θ) * u)) * (2 : ℝ) ^ (-(θ * u)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [e]
    field_simp
  -- A cover of the part of `K` in the ball gives a cover of `K` with the same number of balls.
  have hcount : ∀ u : ℝ, (2 : ℝ) ^ (-(θ * u)) ≤ Metric.diam K →
      covNum K (2 * (2 : ℝ) ^ (-u) / (a * (2 : ℝ) ^ (-(θ * u)))) ≤
        covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) := by
    intro u hu
    obtain ⟨f, hfK, hfd⟩ := hemb x hx _ (by positivity) hu
    have hcov := coveredBy_covNum (Necessity.coveredBy_inter K x (θ * u) u)
    exact covNum_le (Floor.coveredBy_of_expanding (by positivity) hfK
      (fun p hp q hq => (hfd p hp q hq).1) hcov)
  -- Each small radius `δ` is the radius at the scale `u = logb 2 (2 / (a * δ)) / (1 - θ)`.
  have hφ : Tendsto (fun δ : ℝ => Real.logb 2 (2 / a * δ⁻¹) / (1 - θ)) (𝓝[>] 0) atTop := by
    have t1 : Tendsto (fun δ : ℝ => 2 / a * δ⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
    have t2 := (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp t1
    exact t2.atTop_div_const h1
  have hfreq : ∃ᶠ u in atTop, (2 / a * (2 : ℝ) ^ (-((1 - θ) * u))) ^ (-s) ≤
      (covNum K (2 / a * (2 : ℝ) ^ (-((1 - θ) * u))) : ℝ) := by
    refine hφ.frequently (p := fun u => (2 / a * (2 : ℝ) ^ (-((1 - θ) * u))) ^ (-s) ≤
      (covNum K (2 / a * (2 : ℝ) ^ (-((1 - θ) * u))) : ℝ)) ?_
    refine (hs.and_eventually eventually_mem_nhdsWithin).mono ?_
    rintro δ ⟨hδ, hδ0⟩
    have hδ0' : 0 < δ := hδ0
    have e : 2 / a * (2 : ℝ) ^ (-((1 - θ) * (Real.logb 2 (2 / a * δ⁻¹) / (1 - θ)))) = δ := by
      have e1 : (1 - θ) * (Real.logb 2 (2 / a * δ⁻¹) / (1 - θ)) = Real.logb 2 (2 / a * δ⁻¹) := by
        field_simp
      rw [e1, Real.rpow_neg (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      field_simp
    simp only [e]
    exact hδ
  unfold assouadSpectrumAt
  apply le_of_forall_pos_le_add
  intro ε hε
  have hbdd := Necessity.isBoundedUnder_le_scaleExponent hx hθ.2
  have hsmall : ∀ᶠ u : ℝ in atTop, s * Real.logb 2 (2 / a) / (1 - θ) / u < ε :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hε)
  have hdiam' : ∀ᶠ u : ℝ in atTop, (2 : ℝ) ^ (-(θ * u)) ≤ Metric.diam K := by
    filter_upwards [eventually_ge_atTop (-(Real.logb 2 (Metric.diam K)) / θ)] with u hu
    have h2 : -(θ * u) ≤ Real.logb 2 (Metric.diam K) := by
      rw [div_le_iff₀ hθ.1] at hu
      linarith
    calc (2 : ℝ) ^ (-(θ * u)) ≤ (2 : ℝ) ^ (Real.logb 2 (Metric.diam K)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      _ = Metric.diam K := Real.rpow_logb (by norm_num) (by norm_num) hdiam
  have hfinal : ∃ᶠ u in atTop, s - ε ≤ scaleExponent K x θ u := by
    refine (hfreq.and_eventually (hsmall.and (hdiam'.and (eventually_gt_atTop 0)))).mono ?_
    rintro u ⟨hfu, hsu, hdu, hu0⟩
    have hN := hcount u hdu
    rw [hδ_eq] at hN
    have hδpos : 0 < 2 / a * (2 : ℝ) ^ (-((1 - θ) * u)) := by positivity
    have hle : (2 / a * (2 : ℝ) ^ (-((1 - θ) * u))) ^ (-s) ≤
        (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) :=
      hfu.trans (Nat.cast_le.mpr hN)
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (Real.rpow_pos_of_pos hδpos _) hle
    have hlogδ : Real.logb 2 ((2 / a * (2 : ℝ) ^ (-((1 - θ) * u))) ^ (-s)) =
        s * ((1 - θ) * u - Real.logb 2 (2 / a)) := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos hδpos,
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    rw [hlogδ] at hlog
    have h5 : s * Real.logb 2 (2 / a) / (1 - θ) / u * (u * (1 - θ)) =
        s * Real.logb 2 (2 / a) := by
      field_simp
    have h6 : s * Real.logb 2 (2 / a) ≤ ε * (u * (1 - θ)) := by
      rw [← h5]
      exact mul_le_mul_of_nonneg_right hsu.le (by positivity)
    unfold scaleExponent
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlim := le_limsup_of_frequently_le hfinal hbdd
  linarith

end Fractals.Pointwise
