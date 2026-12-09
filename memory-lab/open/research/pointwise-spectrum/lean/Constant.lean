/-
A pointwise Assouad spectrum that is the same at every point of a closed set satisfies the
inequality of Rutar.

Let `K` be a closed nonempty set in `Fin d → ℝ`. If the pointwise Assouad spectrum at `θ` is at
most `A` at every point of `K`, the Baire category theorem in `K` gives a ball in which the
exponents at `θ` are at most `A + ε` at all points and at all large scales
(`exists_ball_forall_scaleExponent_le`). At the centre of this ball the three-scale inequality of
`Chain.lean` holds with `A + ε` (`exists_assouadSpectrumAt_chain`). So, if the pointwise spectrum
is the same function `φ` at every point of `K`, then for `0 < η < θ < 1`

  `0 ≤ (1 - η) φ(η) - (1 - θ) φ(θ) ≤ (θ - η) φ(η / θ)`

(`rutar_of_forall_assouadSpectrumAt_eq`).
-/
import Fractals.Pointwise.Chain

open Set Filter Topology Metric

namespace Fractals.Pointwise

variable {d : ℕ}

/-! ### Helper lemma

The helper lemma is in the namespace `Constant`, so that its name does not meet the names in
other files. -/

namespace Constant

/-- The exponent at a point `y` is controlled by the exponent at a near point `y'` at a scale
that is smaller by `1 / θ`. The ball about `y` is in the ball of two times the radius about
`y'`. -/
theorem scaleExponent_le_of_near {K : Set (Fin d → ℝ)} {y y' : Fin d → ℝ} (hy : y ∈ K)
    (hy' : y' ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {B v : ℝ} (hv : 1 + 1 / θ ≤ v)
    (hdist : dist y y' ≤ (2 : ℝ) ^ (-(θ * v)))
    (hB : scaleExponent K y' θ (v - 1 / θ) ≤ B) :
    scaleExponent K y θ v ≤ B + (d : ℝ) * (1 / θ + 1) / (v * (1 - θ)) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ : 0 < 1 - θ := by linarith
  have hθinv : 0 < 1 / θ := by positivity
  -- The smaller scale `v'`.
  obtain ⟨v', hv'⟩ : ∃ v' : ℝ, v' = v - 1 / θ := ⟨_, rfl⟩
  rw [← hv'] at hB
  have hv'1 : 1 ≤ v' := by
    rw [hv']
    linarith
  have hv0 : 0 < v := by linarith
  have hvv' : v' ≤ v := by
    rw [hv']
    linarith
  have hvv : v - v' = 1 / θ := by
    rw [hv']
    ring
  have hB0 : 0 ≤ B := (Necessity.scaleExponent_nonneg hy' hθ1 (by linarith)).trans hB
  -- The radius at the scale `v'` is two times the radius at the scale `v`.
  have hrad : (2 : ℝ) ^ (-(θ * v')) = 2 * (2 : ℝ) ^ (-(θ * v)) := by
    have h1 : -(θ * v') = 1 + -(θ * v) := by
      rw [hv']
      field_simp
      ring
    rw [h1, Real.rpow_add two_pos, Real.rpow_one]
  have hsub : K ∩ closedBall y ((2 : ℝ) ^ (-(θ * v))) ⊆
      K ∩ closedBall y' ((2 : ℝ) ^ (-(θ * v'))) := by
    rintro z ⟨hzK, hz⟩
    refine ⟨hzK, ?_⟩
    rw [mem_closedBall] at hz ⊢
    rw [hrad]
    have h1 := dist_triangle z y y'
    linarith
  -- The count about `y` is at most the count about `y'` in the larger ball.
  have n1 := covNum_mono hsub (Necessity.coveredBy_inter K y' (θ * v') v)
  have hpos : (0 : ℝ) <
      (covNum (K ∩ closedBall y ((2 : ℝ) ^ (-(θ * v)))) ((2 : ℝ) ^ (-v)) : ℝ) :=
    lt_of_lt_of_le one_pos (Necessity.one_le_covNum hy (θ * v) v)
  have l1 : Real.logb 2 (covNum (K ∩ closedBall y ((2 : ℝ) ^ (-(θ * v)))) ((2 : ℝ) ^ (-v))) ≤
      Real.logb 2 (covNum (K ∩ closedBall y' ((2 : ℝ) ^ (-(θ * v')))) ((2 : ℝ) ^ (-v))) :=
    Real.logb_le_logb_of_le one_lt_two hpos (Nat.cast_le.mpr n1)
  -- The step from the radius `2 ^ (-v')` to the radius `2 ^ (-v)`.
  have l2 := Necessity.logb_covNum_coarsen (d := d) hy' (θ * v') hvv'
  rw [hvv] at l2
  have l3 := hB
  unfold scaleExponent at l3
  rw [div_le_iff₀ (mul_pos (by linarith) h1θ)] at l3
  have l4 : B * (v' * (1 - θ)) ≤ B * (v * (1 - θ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvv' h1θ.le) hB0
  unfold scaleExponent
  rw [div_le_iff₀ (mul_pos hv0 h1θ)]
  have e2 : (B + (d : ℝ) * (1 / θ + 1) / (v * (1 - θ))) * (v * (1 - θ)) =
      B * (v * (1 - θ)) + (d : ℝ) * (1 / θ + 1) := by
    field_simp
  rw [e2]
  linarith

end Constant

/-- Local uniform bound. Let `K` be closed and nonempty. If the pointwise spectrum at `θ` is at
most `A` at every point of `K`, then for each `ε > 0` there are a point `x₀` of `K` and a
radius `ρ₀ > 0` such that the exponents at `θ` are at most `A + ε` at all points of `K` in the
ball about `x₀`, at all large scales. -/
theorem exists_ball_forall_scaleExponent_le {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    (hne : K.Nonempty) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {A : ℝ}
    (hA : ∀ x ∈ K, assouadSpectrumAt K x θ ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ ∈ K, ∃ ρ₀ > 0, ∃ U₀ : ℝ, ∀ y ∈ K ∩ closedBall x₀ ρ₀, ∀ v, U₀ ≤ v →
      scaleExponent K y θ v ≤ A + ε := by
  have hθ0 : 0 < θ := hθ.1
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  have hθinv : 0 < 1 / θ := by positivity
  -- The points of `K` at which the exponents are at most `A + ε / 2` from the scale `N` on.
  let F : ℕ → Set ↥K := fun N =>
    {y | ∀ v : ℝ, (N : ℝ) ≤ v → scaleExponent K (y : Fin d → ℝ) θ v ≤ A + ε / 2}
  -- Each point of `K` is in one of these sets.
  have hcover : ⋃ N, closure (F N) = univ := by
    rw [eq_univ_iff_forall]
    intro y
    have hlt : limsup (scaleExponent K (y : Fin d → ℝ) θ) atTop < A + ε / 2 :=
      lt_of_le_of_lt (hA y y.2) (by linarith)
    have hev := eventually_lt_of_limsup_lt hlt
      (Necessity.isBoundedUnder_le_scaleExponent y.2 hθ.2)
    obtain ⟨a, ha⟩ := eventually_atTop.mp hev
    exact mem_iUnion.mpr ⟨⌈a⌉₊, subset_closure fun v hv => (ha v ((Nat.le_ceil a).trans hv)).le⟩
  -- The Baire category theorem in the complete space `K`: one closure has an interior point.
  have hcomplete : CompleteSpace ↥K := IsClosed.completeSpace_coe (hs := hK)
  have hnonempty : Nonempty ↥K := hne.to_subtype
  obtain ⟨N, w, hw⟩ := nonempty_interior_of_iUnion_of_closed
    (fun N => (isClosed_closure : IsClosed (closure (F N)))) hcover
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  refine ⟨w.1, w.2, ρ₁ / 2, by linarith,
    max ((N : ℝ) + 1 + 1 / θ) (2 * ((d : ℝ) * (1 / θ + 1)) / (ε * (1 - θ))), ?_⟩
  rintro y ⟨hyK, hyball⟩ v hv
  have hv1 : (N : ℝ) + 1 + 1 / θ ≤ v := (le_max_left _ _).trans hv
  have hv2 : 2 * ((d : ℝ) * (1 / θ + 1)) / (ε * (1 - θ)) ≤ v := (le_max_right _ _).trans hv
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hv0 : 0 < v := by linarith
  -- The point `y` is in the closure. So a point `y'` of the set is very near to `y`.
  have hycl : (⟨y, hyK⟩ : ↥K) ∈ closure (F N) := by
    apply hball
    rw [mem_closedBall] at hyball
    rw [mem_ball]
    exact lt_of_le_of_lt hyball (by linarith)
  obtain ⟨y', hy'F, hy'dist⟩ :=
    Metric.mem_closure_iff.mp hycl ((2 : ℝ) ^ (-(θ * v))) (by positivity)
  have hB := hy'F (v - 1 / θ) (by linarith)
  have h := Constant.scaleExponent_le_of_near hyK y'.2 hθ (by linarith) hy'dist.le hB
  -- The last term is at most `ε / 2` for large `v`.
  have hsmall : (d : ℝ) * (1 / θ + 1) / (v * (1 - θ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hv0 h1θ)]
    rw [div_le_iff₀ (mul_pos hε h1θ)] at hv2
    nlinarith
  linarith

/-- If the pointwise spectrum at `θ` is at most `A` at every point of a closed set `K`, then
some point `x` of `K` satisfies the three-scale inequality with `A + ε`, for all `η < θ`. -/
theorem exists_assouadSpectrumAt_chain {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    (hne : K.Nonempty) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {A : ℝ}
    (hA : ∀ x ∈ K, assouadSpectrumAt K x θ ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ K, ∀ η, 0 < η → η < θ →
      (1 - η) * assouadSpectrumAt K x η ≤
        (θ - η) * assouadSpectrumAt K x (η / θ) + (1 - θ) * (A + ε) := by
  obtain ⟨x₀, hx₀, ρ₀, hρ₀, U₀, hU⟩ := exists_ball_forall_scaleExponent_le hK hne hθ hA hε
  exact ⟨x₀, hx₀, fun η hη hηθ =>
    assouadSpectrumAt_chain_of_forall_le hx₀ hη hηθ hθ.2 hρ₀ hU⟩

/-- **A spectrum that is the same at every point satisfies Rutar's inequality.** Let `K` be
closed and nonempty, and let the pointwise Assouad spectrum of `K` be the same function `φ` at
every point of `K`. Then for `0 < η < θ < 1`:
`0 ≤ (1 - η) φ(η) - (1 - θ) φ(θ) ≤ (θ - η) φ(η / θ)`. -/
theorem rutar_of_forall_assouadSpectrumAt_eq {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    (hne : K.Nonempty) {φ : ℝ → ℝ}
    (h : ∀ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrumAt K x θ = φ θ)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ : θ < 1) :
    0 ≤ (1 - η) * φ η - (1 - θ) * φ θ ∧
      (1 - η) * φ η - (1 - θ) * φ θ ≤ (θ - η) * φ (η / θ) := by
  have hθ0 : 0 < θ := hη.trans hηθ
  have hηI : η ∈ Ioo (0 : ℝ) 1 := ⟨hη, hηθ.trans hθ⟩
  have hθI : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ0, hθ⟩
  have hηθI : η / θ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hη hθ0, (div_lt_one hθ0).mpr hηθ⟩
  constructor
  · -- The first condition for the pointwise spectrum at any point of `K`.
    obtain ⟨x, hx⟩ := hne
    have h1 : (1 - θ) * assouadSpectrumAt K x θ ≤ (1 - η) * assouadSpectrumAt K x η :=
      antitoneOn_assouadSpectrumAt_first K hx hηI hθI hηθ.le
    rw [h x hx θ hθI, h x hx η hηI] at h1
    linarith
  · -- The three-scale inequality at a point given by the Baire category theorem.
    have key : ∀ ε : ℝ, 0 < ε →
        (1 - η) * φ η ≤ (θ - η) * φ (η / θ) + (1 - θ) * φ θ + ε := by
      intro ε hε
      obtain ⟨x, hx, hch⟩ := exists_assouadSpectrumAt_chain hK hne hθI (A := φ θ)
        (fun x hx => (h x hx θ hθI).le) hε
      have h1 := hch η hη hηθ
      rw [h x hx η hηI, h x hx (η / θ) hηθI] at h1
      have h2 : (1 - θ) * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith)
      linarith
    have h2 := le_of_forall_pos_le_add key
    linarith

/-- **From the points to a part of the set.** Let `K` be closed and nonempty, and let the
pointwise Assouad spectrum at `θ` be at most `A` at every point of `K`. Then for each `ε > 0`
some ball about a point of `K` cuts out a part of `K` whose (global) Assouad spectrum at `θ` is
at most `A + ε`. -/
theorem exists_ball_assouadSpectrum_le {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    (hne : K.Nonempty) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {A : ℝ}
    (hA : ∀ x ∈ K, assouadSpectrumAt K x θ ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ ∈ K, ∃ ρ₀ > 0, assouadSpectrum (K ∩ closedBall x₀ ρ₀) θ ≤ A + ε := by
  obtain ⟨x₀, hx₀, ρ₀, hρ₀, U₀, hU⟩ := exists_ball_forall_scaleExponent_le hK hne hθ hA hε
  refine ⟨x₀, hx₀, ρ₀, hρ₀, ?_⟩
  have hne' : (K ∩ closedBall x₀ ρ₀).Nonempty := ⟨x₀, hx₀, mem_closedBall_self hρ₀.le⟩
  unfold assouadSpectrum
  refine limsup_le_of_le (Generic.isBoundedUnder_ge_sSup hne' hθ).isCoboundedUnder_le ?_
  filter_upwards [eventually_ge_atTop (max U₀ 1)] with v hv
  refine csSup_le (hne'.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hv0 : (0 : ℝ) ≤ v := by linarith [le_max_right U₀ 1]
  exact (Joint.scaleExponent_mono inter_subset_left hy hθ.2 hv0).trans
    (hU y hy v ((le_max_left _ _).trans hv))

end Fractals.Pointwise
