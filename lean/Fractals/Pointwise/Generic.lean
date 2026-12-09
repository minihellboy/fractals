/-
At typical points of a compact self-embeddable set the pointwise Assouad spectrum is the Assouad
spectrum of the set.

Käenmäki and Rutar ("Tangents of invariant sets", arXiv:2309.11971, Definition 1.1) call a set
`K` self-embeddable when each ball about a point of `K` contains a copy of `K` under a map that
changes distances by a controlled factor. The Assouad spectrum of `K` at `θ` is here the upper
limit of the largest exponent `scaleExponent K x θ u` over the points `x` of `K`.

The main theorem `exists_dense_Gδ_assouadSpectrumAt_eq` states: for a compact self-embeddable
set `K` in `Fin d → ℝ` there is a dense `Gδ` subset of `K` such that at each of its points the
pointwise Assouad spectrum is equal to the Assouad spectrum of `K`, for all `θ` at the same time.

The proof has these steps.
1. The pointwise spectrum is at most the spectrum of the set.
2. A point `x` is good at the scale `u` when a large finite set of points of `K` near `x` has
   large mutual distances. The good points make an open set, and at a good point the exponent is
   large.
3. The self-embedding moves a place where the count is large into any ball about a point of `K`.
   So the good points at arbitrarily large scales are dense in `K`.
4. The Baire category theorem in `K` gives a dense `Gδ` set of points that are good at arbitrarily
   large scales, for every rational `θ`.
5. The two necessary conditions for the spectra carry the equality from the rational `θ` to all
   `θ`.
-/
import Fractals.Pointwise.Necessity
import Fractals.Pointwise.Floor
import Fractals.Pointwise.LevelSets

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-- `K` is self-embeddable (Käenmäki and Rutar, arXiv:2309.11971, Definition 1.1): each ball
about a point of `K` contains a copy of `K` under a map that changes distances by a factor
between `a * r` and `r / a`. The constant `a` may depend on the ball. -/
def SelfEmbeddable {X : Type*} [PseudoMetricSpace X] (K : Set X) : Prop :=
  ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ Metric.diam K → ∃ a : ℝ, 0 < a ∧ ∃ f : X → X,
    (∀ p ∈ K, f p ∈ K ∩ closedBall z r) ∧
    ∀ p ∈ K, ∀ q ∈ K, a * r * dist p q ≤ dist (f p) (f q) ∧ dist (f p) (f q) ≤ a⁻¹ * r * dist p q

/-- The Assouad spectrum of `K` at the parameter `θ`: the upper limit, as `u → ∞`, of the
supremum over the points `x` of `K` of the exponent `scaleExponent K x θ u`. -/
noncomputable def assouadSpectrum {X : Type*} [PseudoMetricSpace X] (K : Set X) (θ : ℝ) : ℝ :=
  limsup (fun u : ℝ => sSup ((fun x => scaleExponent K x θ u) '' K)) atTop

/-! ### Bounds for the supremum of the exponents

The helper lemmas are in the namespace `Generic`, so that their names do not meet the names in
other files. -/

namespace Generic

variable {d : ℕ}

/-- For `u ≥ 1` the set of the exponents at the points of `K` is bounded above. -/
theorem bddAbove_image_scaleExponent (K : Set (Fin d → ℝ)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {u : ℝ} (hu : 1 ≤ u) : BddAbove ((fun x => scaleExponent K x θ u) '' K) := by
  refine ⟨(d : ℝ) + (d : ℝ) / (1 - θ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (scaleExponent_mem_Icc K hx hθ hu).2

/-- For `u ≥ 1` the exponent at a point of `K` is at most the supremum of the exponents. -/
theorem scaleExponent_le_sSup (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 1 ≤ u) :
    scaleExponent K x θ u ≤ sSup ((fun x => scaleExponent K x θ u) '' K) :=
  le_csSup (bddAbove_image_scaleExponent K hθ hu) ⟨x, hx, rfl⟩

/-- For `u ≥ 1` the supremum of the exponents lies between `0` and `d + d / (1 - θ)`. -/
theorem sSup_mem_Icc {K : Set (Fin d → ℝ)} (hK : K.Nonempty) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {u : ℝ} (hu : 1 ≤ u) :
    sSup ((fun x => scaleExponent K x θ u) '' K) ∈ Icc (0 : ℝ) (d + d / (1 - θ)) := by
  obtain ⟨x, hx⟩ := hK
  constructor
  · exact (scaleExponent_mem_Icc K hx hθ hu).1.trans (scaleExponent_le_sSup K hx hθ hu)
  · refine csSup_le ⟨_, x, hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (scaleExponent_mem_Icc K hy hθ hu).2

/-- The supremum of the exponents is eventually bounded above. -/
theorem isBoundedUnder_le_sSup {K : Set (Fin d → ℝ)} (hK : K.Nonempty) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : IsBoundedUnder (· ≤ ·) atTop
      (fun u : ℝ => sSup ((fun x => scaleExponent K x θ u) '' K)) :=
  isBoundedUnder_of_eventually_le (a := (d : ℝ) + (d : ℝ) / (1 - θ))
    ((eventually_ge_atTop 1).mono fun _ hu => (sSup_mem_Icc hK hθ hu).2)

/-- The supremum of the exponents is eventually bounded below. -/
theorem isBoundedUnder_ge_sSup {K : Set (Fin d → ℝ)} (hK : K.Nonempty) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : IsBoundedUnder (· ≥ ·) atTop
      (fun u : ℝ => sSup ((fun x => scaleExponent K x θ u) '' K)) :=
  isBoundedUnder_of_eventually_ge (a := 0)
    ((eventually_ge_atTop 1).mono fun _ hu => (sSup_mem_Icc hK hθ hu).1)

end Generic

/-- The pointwise Assouad spectrum is at most the Assouad spectrum. -/
theorem assouadSpectrumAt_le_assouadSpectrum {d : ℕ} (K : Set (Fin d → ℝ)) {x : Fin d → ℝ}
    (hx : x ∈ K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrumAt K x θ ≤ assouadSpectrum K θ := by
  unfold assouadSpectrumAt assouadSpectrum
  exact limsup_le_limsup
    ((eventually_ge_atTop 1).mono fun u hu => Generic.scaleExponent_le_sSup K hx hθ hu)
    (Necessity.isBoundedUnder_ge_scaleExponent hx hθ.2).isCoboundedUnder_le
    (Generic.isBoundedUnder_le_sSup ⟨x, hx⟩ hθ)

namespace Generic

variable {d : ℕ}

/-- First condition for the Assouad spectrum of the set: `θ ↦ (1 - θ) * (spectrum at θ)` does
not increase. -/
theorem assouadSpectrum_first {K : Set (Fin d → ℝ)} (hK : K.Nonempty) {η θ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hηθ : η ≤ θ) :
    (1 - θ) * assouadSpectrum K θ ≤ (1 - η) * assouadSpectrum K η := by
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h2 : 0 < 1 - η := by linarith [hη.2]
  have hc : 0 ≤ (1 - η) / (1 - θ) := by positivity
  -- The comparison of the suprema at one scale.
  have hev : ∀ᶠ u : ℝ in atTop, sSup ((fun x => scaleExponent K x θ u) '' K) ≤
      0 + 0 / u + (1 - η) / (1 - θ) * sSup ((fun x => scaleExponent K x η (1 * u)) '' K) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := by linarith
    obtain ⟨x0, hx0⟩ := hK
    refine csSup_le ⟨_, x0, hx0, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine (Necessity.scaleExponent_le_of_le hx hηθ hθ.2 hu0).trans ?_
    have h3 : scaleExponent K x η (1 * u) ≤
        sSup ((fun x => scaleExponent K x η (1 * u)) '' K) := by
      rw [one_mul]
      exact scaleExponent_le_sSup K hx hη hu
    have h4 := mul_le_mul_of_nonneg_left h3 hc
    linarith
  have h := Necessity.limsup_le_of_eventually_le
    (f := fun u : ℝ => sSup ((fun x => scaleExponent K x η u) '' K))
    (g := fun u : ℝ => sSup ((fun x => scaleExponent K x θ u) '' K))
    (a := 0) (b := 0) (c := (1 - η) / (1 - θ)) (κ := 1) hc one_pos
    (isBoundedUnder_le_sSup hK hη) (isBoundedUnder_ge_sSup hK hθ) hev
  unfold assouadSpectrum
  have h3 := mul_le_mul_of_nonneg_left h h1.le
  have e : (1 - θ) * (0 + (1 - η) / (1 - θ) *
      limsup (fun u : ℝ => sSup ((fun x => scaleExponent K x η u) '' K)) atTop) =
      (1 - η) * limsup (fun u : ℝ => sSup ((fun x => scaleExponent K x η u) '' K)) atTop := by
    field_simp
    ring
  linarith

/-- If `K` has at most one point, its Assouad spectrum is the pointwise Assouad spectrum at
that point. -/
theorem assouadSpectrum_eq_of_subsingleton {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : K.Subsingleton) {x : X} (hx : x ∈ K) (θ : ℝ) :
    assouadSpectrum K θ = assouadSpectrumAt K x θ := by
  -- The set of the exponents has one element.
  have himg : ∀ u : ℝ, (fun y => scaleExponent K y θ u) '' K = {scaleExponent K x θ u} := by
    intro u
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hK hy hx]
      exact mem_singleton _
    · intro ht
      rw [mem_singleton_iff] at ht
      exact ⟨x, hx, ht.symm⟩
  unfold assouadSpectrum assouadSpectrumAt
  simp_rw [himg, csSup_singleton]

/-! ### Good points -/

/-- The point `x` is good for `(θ, u, t)`: there is a finite set of more than `2 ^ t` points of
`K` in the open ball of radius `2 ^ (-(θ * u))` about `x`, with mutual distances greater than
`2 * 2 ^ (-u)`. -/
def Good (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) (θ u t : ℝ) : Prop :=
  ∃ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ K ∩ ball x ((2 : ℝ) ^ (-(θ * u))) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * (2 : ℝ) ^ (-u) < dist p q) ∧ (2 : ℝ) ^ t < (S.card : ℝ)

/-- The good points for `(θ, u, t)` make an open set. -/
theorem isOpen_setOf_good (K : Set (Fin d → ℝ)) (θ u t : ℝ) : IsOpen {x | Good K x θ u t} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨S, hS, hsep, hcard⟩
  -- The same finite set works for all points near `x`.
  refine ⟨⋂ p ∈ S, ball p ((2 : ℝ) ^ (-(θ * u))), ?_,
    isOpen_biInter_finset fun p _ => isOpen_ball, ?_⟩
  · intro x' hx'
    refine ⟨S, fun p hp => ⟨(hS hp).1, ?_⟩, hsep, hcard⟩
    have h1 := mem_iInter₂.mp hx' p hp
    rw [mem_ball] at h1 ⊢
    rwa [dist_comm]
  · refine mem_iInter₂.mpr fun p hp => ?_
    have h1 := (hS hp).2
    rw [mem_ball] at h1 ⊢
    rwa [dist_comm]

/-- At a good point for `(θ, u, t)` the two-scale count is greater than `2 ^ t`. -/
theorem Good.lt_covNum {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} {θ u t : ℝ} (h : Good K x θ u t) :
    (2 : ℝ) ^ t <
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) := by
  obtain ⟨S, hS, hsep, hcard⟩ := h
  have hr : (0 : ℝ) < 2 ^ (-u) := Real.rpow_pos_of_pos two_pos _
  have hR : (0 : ℝ) ≤ 2 ^ (-(θ * u)) := (Real.rpow_pos_of_pos two_pos _).le
  have hS' : (S : Set (Fin d → ℝ)) ⊆ K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u))) :=
    fun p hp => ⟨(hS hp).1, ball_subset_closedBall (hS hp).2⟩
  -- Each ball of a cover contains at most one point of `S`.
  have hle : S.card ≤ covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) :=
    le_covNum (inter_closedBall_coveredBy K x hr hR)
      fun F hF => card_le_of_separated hS' hsep hF
  exact lt_of_lt_of_le hcard (by exact_mod_cast hle)

/-- At a good point for `(θ, u, t)` the exponent is greater than `t / (u * (1 - θ))`. -/
theorem Good.lt_scaleExponent {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} {θ u t : ℝ}
    (h : Good K x θ u t) (hθ : θ < 1) (hu : 0 < u) :
    t / (u * (1 - θ)) < scaleExponent K x θ u := by
  have h1 := h.lt_covNum
  have hpos : (0 : ℝ) <
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) :=
    lt_trans (Real.rpow_pos_of_pos two_pos _) h1
  have h2 : t < Real.logb 2
      (covNum (K ∩ closedBall x ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) :=
    (Real.lt_logb_iff_rpow_lt one_lt_two hpos).mpr h1
  unfold scaleExponent
  exact div_lt_div_of_pos_right h2 (mul_pos hu (by linarith))

/-- The set of the points that are good at some scale `u > n`, `u ≥ 1`, with an exponent greater
than the Assouad spectrum of `K` minus `1 / (m + 1)`. -/
def openSet (K : Set (Fin d → ℝ)) (θ : ℝ) (m n : ℕ) : Set (Fin d → ℝ) :=
  {x | ∃ u : ℝ, (n : ℝ) < u ∧ 1 ≤ u ∧
    Good K x θ u (u * (1 - θ) * (assouadSpectrum K θ - 1 / ((m : ℝ) + 1)))}

theorem isOpen_openSet (K : Set (Fin d → ℝ)) (θ : ℝ) (m n : ℕ) : IsOpen (openSet K θ m n) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨u, hnu, hu1, hgood⟩
  exact ⟨{x' | Good K x' θ u (u * (1 - θ) * (assouadSpectrum K θ - 1 / ((m : ℝ) + 1)))},
    fun x' hx' => ⟨u, hnu, hu1, hx'⟩, isOpen_setOf_good K θ u _, hgood⟩

/-- A point of `K` that is in `openSet K θ m n` for all `n` has pointwise Assouad spectrum at
least the Assouad spectrum of `K` minus `1 / (m + 1)`. -/
theorem sub_le_assouadSpectrumAt_of_mem {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {m : ℕ} (h : ∀ n, x ∈ openSet K θ m n) :
    assouadSpectrum K θ - 1 / ((m : ℝ) + 1) ≤ assouadSpectrumAt K x θ := by
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  unfold assouadSpectrumAt
  refine le_limsup_of_frequently_le ?_ (Necessity.isBoundedUnder_le_scaleExponent hx hθ.2)
  rw [frequently_atTop]
  intro a
  obtain ⟨u, hnu, hu1, hgood⟩ := h ⌈a⌉₊
  refine ⟨u, (Nat.le_ceil a).trans hnu.le, ?_⟩
  have hu0 : 0 < u := by linarith
  have h2 := hgood.lt_scaleExponent hθ.2 hu0
  have e : u * (1 - θ) * (assouadSpectrum K θ - 1 / ((m : ℝ) + 1)) / (u * (1 - θ)) =
      assouadSpectrum K θ - 1 / ((m : ℝ) + 1) := by
    field_simp
  rw [e] at h2
  exact h2.le

/-- A point of `K` that is in `openSet K θ m n` for all `m` and `n` has pointwise Assouad
spectrum equal to the Assouad spectrum of `K`. -/
theorem assouadSpectrumAt_eq_of_mem {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (h : ∀ m n, x ∈ openSet K θ m n) :
    assouadSpectrumAt K x θ = assouadSpectrum K θ := by
  refine le_antisymm (assouadSpectrumAt_le_assouadSpectrum K hx hθ) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have h1 := sub_le_assouadSpectrumAt_of_mem hx hθ (h m)
  linarith

/-! ### The good points are dense -/

/-- Let `f` change distances on `K` by a factor between `c` and `b`. Then the image of the part
of `K` in a ball about `y` contains a finite set `S` with mutual distances greater than `r'`,
such that the count of that part of `K` at the radius `r` is at most a constant times the number
of points of `S`. -/
theorem exists_separated_image_of_expanding {K : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hf : ∀ p ∈ K, ∀ q ∈ K, c * dist p q ≤ dist (f p) (f q) ∧ dist (f p) (f q) ≤ b * dist p q)
    {y : Fin d → ℝ} (hy : y ∈ K) {R r' r : ℝ} (hR : 0 ≤ R) (hr' : 0 < r') (hr : 0 < r) :
    ∃ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ f '' (K ∩ closedBall y R) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → r' < dist p q) ∧
      covNum (K ∩ closedBall y R) r ≤ S.card * (⌊2 * r' / c / r⌋₊ + 1) ^ d := by
  -- The image is in a ball. So its subsets with large mutual distances have a bounded number of
  -- points.
  have hsub : f '' (K ∩ closedBall y R) ⊆ closedBall (f y) (b * R) := by
    rintro _ ⟨p, ⟨hpK, hpy⟩, rfl⟩
    rw [mem_closedBall] at hpy ⊢
    exact ((hf p hpK y hy).2).trans (mul_le_mul_of_nonneg_left hpy hb)
  have hr2 : 0 < r' / 2 := by linarith
  obtain ⟨F, hFcard, hFcov⟩ := closedBall_coveredBy (f y) hr2 (mul_nonneg hb hR)
  have hB : ∀ S : Finset (Fin d → ℝ), (S : Set (Fin d → ℝ)) ⊆ f '' (K ∩ closedBall y R) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → r' < dist p q) → S.card ≤ (⌊b * R / (r' / 2)⌋₊ + 1) ^ d := by
    intro S hS hsep
    refine (card_le_of_separated (hS.trans hsub) (fun p hp q hq hpq => ?_) hFcov).trans hFcard
    have h1 := hsep p hp q hq hpq
    linarith
  -- A set with large mutual distances whose balls of radius `r'` cover the image.
  obtain ⟨S, hSA, hsep, hcov⟩ := exists_separated_net hr'.le hB
  refine ⟨S, hSA, hsep, ?_⟩
  have c1 : CoveredBy (f '' (K ∩ closedBall y R)) r' S.card := ⟨S, le_rfl, hcov⟩
  -- The cover of the image gives a cover of the source.
  have c2 : CoveredBy (K ∩ closedBall y R) (2 * r' / c) S.card :=
    Floor.coveredBy_of_expanding hc (fun p hp => mem_image_of_mem f hp)
      (fun p hp q hq => (hf p hp.1 q hq.1).1) c1
  exact covNum_le (c2.refine hr (by positivity))

/-- For an exponent `e` below the Assouad spectrum of `K` there are arbitrarily large scales `v`
and points `y` of `K` at which the two-scale count is greater than `2 ^ (v * (1 - θ) * e)`. -/
theorem frequently_exists_lt_covNum {K : Set (Fin d → ℝ)} (hK : K.Nonempty) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {e : ℝ} (he : e < assouadSpectrum K θ) :
    ∃ᶠ v : ℝ in atTop, ∃ y ∈ K, (2 : ℝ) ^ (v * (1 - θ) * e) <
      (covNum (K ∩ closedBall y ((2 : ℝ) ^ (-(θ * v)))) ((2 : ℝ) ^ (-v)) : ℝ) := by
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  have hcob := (isBoundedUnder_ge_sSup hK hθ).isCoboundedUnder_le
  have hfreq : ∃ᶠ v : ℝ in atTop, e < sSup ((fun x => scaleExponent K x θ v) '' K) :=
    frequently_lt_of_lt_limsup hcob he
  refine (hfreq.and_eventually (eventually_ge_atTop (1 : ℝ))).mono ?_
  rintro v ⟨hv, hv1⟩
  obtain ⟨x0, hx0⟩ := hK
  -- The supremum is over the points of `K`. So one point has a large exponent.
  have hne' : ((fun x => scaleExponent K x θ v) '' K).Nonempty := ⟨_, x0, hx0, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne' hv
  refine ⟨y, hy, ?_⟩
  have hv0 : 0 < v := by linarith
  have hpos : (0 : ℝ) <
      (covNum (K ∩ closedBall y ((2 : ℝ) ^ (-(θ * v)))) ((2 : ℝ) ^ (-v)) : ℝ) :=
    Nat.cast_pos.mpr (covNum_inter_closedBall_pos K hy θ v)
  have hlt' : e < scaleExponent K y θ v := hlt
  unfold scaleExponent at hlt'
  rw [lt_div_iff₀ (mul_pos hv0 h1θ)] at hlt'
  have h2 := (Real.lt_logb_iff_rpow_lt one_lt_two hpos).mp hlt'
  have e2 : v * (1 - θ) * e = e * (v * (1 - θ)) := by ring
  rw [e2]
  exact h2

/-- For a self-embeddable set `K` of positive diameter, each ball about a point of `K` contains
a point of `K` that is in `openSet K θ m n`. -/
theorem exists_mem_openSet_near {K : Set (Fin d → ℝ)} (hse : SelfEmbeddable K)
    (hdiam : 0 < Metric.diam K) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (m n : ℕ) {z : Fin d → ℝ}
    (hz : z ∈ K) {δ : ℝ} (hδ : 0 < δ) : ∃ x ∈ K, x ∈ openSet K θ m n ∧ dist x z < δ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ : 0 < 1 - θ := by linarith
  have hne : K.Nonempty := ⟨z, hz⟩
  -- The embedding of `K` into the ball of radius `ρ` about `z`.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (δ / 2) (Metric.diam K) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact lt_min (by linarith) hdiam
  have hρδ : ρ < δ := by
    rw [hρ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρdiam : ρ ≤ Metric.diam K := by
    rw [hρ]
    exact min_le_right _ _
  obtain ⟨a, ha, f, hfK, hfd⟩ := hse z hz ρ hρ0 hρdiam
  -- The shift `c₁` of the scale and the constant `Cn` of the refinement.
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.logb 2 (2 * ρ / a) / θ := ⟨_, rfl⟩
  have hc₁' : (2 : ℝ) ^ (θ * c₁) = 2 * ρ / a := by
    rw [hc₁, mul_div_cancel₀ _ hθ0.ne', Real.rpow_logb two_pos (by norm_num) (by positivity)]
  obtain ⟨Cn, hCn⟩ : ∃ Cn : ℕ, Cn = (⌊4 / (a * ρ) * (2 : ℝ) ^ c₁⌋₊ + 1) ^ d := ⟨_, rfl⟩
  have hCn1 : 1 ≤ Cn := by
    rw [hCn]
    exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hCnpos : (0 : ℝ) < (Cn : ℝ) := by exact_mod_cast hCn1
  -- The two exponents below the spectrum of `K`.
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = assouadSpectrum K θ - 1 / ((m : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : ℝ, e₂ = assouadSpectrum K θ - 1 / (2 * ((m : ℝ) + 1)) := ⟨_, rfl⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have he₂D : e₂ < assouadSpectrum K θ := by
    have h1 : 0 < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    linarith
  -- There are arbitrarily large scales `v` with a large count at some point `y` of `K`.
  have hfreq := frequently_exists_lt_covNum hne ⟨hθ0, hθ1⟩ he₂D
  have hα : 0 < (1 - θ) / (2 * ((m : ℝ) + 1)) := by positivity
  have hev : ∀ᶠ v : ℝ in atTop, (n : ℝ) < v - c₁ ∧ 1 ≤ v - c₁ ∧
      Real.logb 2 (Cn : ℝ) ≤ v * ((1 - θ) / (2 * ((m : ℝ) + 1))) + c₁ * (1 - θ) * e₁ := by
    filter_upwards [eventually_gt_atTop ((n : ℝ) + c₁), eventually_ge_atTop (1 + c₁),
      eventually_ge_atTop ((Real.logb 2 (Cn : ℝ) - c₁ * (1 - θ) * e₁) /
        ((1 - θ) / (2 * ((m : ℝ) + 1))))] with v h1 h2 h3
    refine ⟨by linarith, by linarith, ?_⟩
    rw [div_le_iff₀ hα] at h3
    linarith
  obtain ⟨v, ⟨y, hy, hN⟩, hnu, hu1, hlog⟩ := (hfreq.and_eventually hev).exists
  -- The scale `u` for the image point `f y`.
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = v - c₁ := ⟨_, rfl⟩
  rw [← hu] at hnu hu1
  have hRu : (2 : ℝ) ^ (-(θ * u)) = 2 * ρ / a * (2 : ℝ) ^ (-(θ * v)) := by
    have h1 : -(θ * u) = θ * c₁ + -(θ * v) := by
      rw [hu]
      ring
    rw [h1, Real.rpow_add two_pos, hc₁']
  have hru : (2 : ℝ) ^ (-u) = (2 : ℝ) ^ c₁ * (2 : ℝ) ^ (-v) := by
    have h1 : -u = c₁ + -v := by
      rw [hu]
      ring
    rw [h1, Real.rpow_add two_pos]
  have hRv0 : (0 : ℝ) < (2 : ℝ) ^ (-(θ * v)) := Real.rpow_pos_of_pos two_pos _
  have hrv0 : (0 : ℝ) < (2 : ℝ) ^ (-v) := Real.rpow_pos_of_pos two_pos _
  have hru0 : (0 : ℝ) < (2 : ℝ) ^ (-u) := Real.rpow_pos_of_pos two_pos _
  -- A set with large mutual distances in the image of the part of `K` near `y`.
  obtain ⟨S, hSimg, hsep, hcov⟩ := exists_separated_image_of_expanding (K := K) (f := f)
    (c := a * ρ) (b := a⁻¹ * ρ) (by positivity) (by positivity) hfd hy hRv0.le
    (r' := 2 * (2 : ℝ) ^ (-u)) (by positivity) hrv0
  have hratio : 2 * (2 * (2 : ℝ) ^ (-u)) / (a * ρ) / (2 : ℝ) ^ (-v) =
      4 / (a * ρ) * (2 : ℝ) ^ c₁ := by
    rw [hru]
    field_simp
    ring
  rw [hratio, ← hCn] at hcov
  refine ⟨f y, (hfK y hy).1, ⟨u, hnu, hu1, S, ?_, hsep, ?_⟩, ?_⟩
  · -- The set `S` is in the open ball about `f y`.
    intro p hp
    obtain ⟨p', ⟨hp'K, hp'y⟩, rfl⟩ := hSimg hp
    refine ⟨(hfK p' hp'K).1, ?_⟩
    rw [mem_ball, hRu]
    rw [mem_closedBall] at hp'y
    have h1 := (hfd p' hp'K y hy).2
    have h2 : a⁻¹ * ρ * dist p' y ≤ a⁻¹ * ρ * (2 : ℝ) ^ (-(θ * v)) :=
      mul_le_mul_of_nonneg_left hp'y (by positivity)
    have h3 : a⁻¹ * ρ * (2 : ℝ) ^ (-(θ * v)) < 2 * ρ / a * (2 : ℝ) ^ (-(θ * v)) := by
      have h4 : a⁻¹ * ρ < 2 * ρ / a := by
        rw [inv_mul_eq_div]
        exact div_lt_div_of_pos_right (by linarith) ha
      exact mul_lt_mul_of_pos_right h4 hRv0
    linarith
  · -- The set `S` has more than `2 ^ (u * (1 - θ) * e₁)` points.
    rw [← he₁]
    have hN' : (covNum (K ∩ closedBall y ((2 : ℝ) ^ (-(θ * v)))) ((2 : ℝ) ^ (-v)) : ℝ) ≤
        (S.card : ℝ) * (Cn : ℝ) := by exact_mod_cast hcov
    have hexp : u * (1 - θ) * e₁ + Real.logb 2 (Cn : ℝ) ≤ v * (1 - θ) * e₂ := by
      have h1 : v * (1 - θ) * e₂ - u * (1 - θ) * e₁ =
          v * ((1 - θ) / (2 * ((m : ℝ) + 1))) + c₁ * (1 - θ) * e₁ := by
        rw [hu, he₁, he₂]
        field_simp
        ring
      linarith
    have h4 : (2 : ℝ) ^ (u * (1 - θ) * e₁) * (Cn : ℝ) ≤ (2 : ℝ) ^ (v * (1 - θ) * e₂) := by
      have h5 : (2 : ℝ) ^ (u * (1 - θ) * e₁) * (Cn : ℝ) =
          (2 : ℝ) ^ (u * (1 - θ) * e₁ + Real.logb 2 (Cn : ℝ)) := by
        rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hCnpos]
      rw [h5]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    have h6 : (2 : ℝ) ^ (u * (1 - θ) * e₁) * (Cn : ℝ) < (S.card : ℝ) * (Cn : ℝ) :=
      lt_of_le_of_lt h4 (lt_of_lt_of_le hN hN')
    exact lt_of_mul_lt_mul_right h6 hCnpos.le
  · -- The point `f y` is near `z`.
    have h1 := (hfK y hy).2
    rw [mem_closedBall] at h1
    linarith

/-! ### From the rational parameters to all parameters -/

/-- If the pointwise Assouad spectrum at a point of `K` is equal to the Assouad spectrum of `K`
for every rational parameter in `(0, 1)`, then it is equal for every parameter in `(0, 1)`. -/
theorem assouadSpectrumAt_eq_of_rat {K : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ K)
    (hrat : ∀ q : ℚ, 0 < q → q < 1 →
      assouadSpectrumAt K x (q : ℝ) = assouadSpectrum K (q : ℝ))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : assouadSpectrumAt K x θ = assouadSpectrum K θ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ : 0 < 1 - θ := by linarith
  refine le_antisymm (assouadSpectrumAt_le_assouadSpectrum K hx ⟨hθ0, hθ1⟩) ?_
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (d : ℝ) - (1 - θ) * assouadSpectrum K θ := ⟨_, rfl⟩
  have key : ∀ ε : ℝ, 0 < ε →
      (1 - θ) * assouadSpectrum K θ ≤ (1 - θ) * assouadSpectrumAt K x θ + ε := by
    intro ε hε
    have hW1 : 0 < |W| + 1 := by positivity
    obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = ε / (|W| + 1) := ⟨_, rfl⟩
    have hε₁0 : 0 < ε₁ := by
      rw [hε₁]
      exact div_pos hε hW1
    have hε₁W : ε₁ * (|W| + 1) = ε := by
      rw [hε₁]
      field_simp
    -- A rational number `q` a little below `θ`.
    have hlt : θ / (1 + ε₁) < θ := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq0 : (0 : ℝ) < (q : ℝ) := lt_trans (by positivity) hq1
    have hq1' : (q : ℝ) < 1 := by linarith
    have hqI : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hq0, hq1'⟩
    have hA := hrat q (by exact_mod_cast hq0) (by exact_mod_cast hq1')
    -- The second condition for the pointwise spectrum, between `q` and `θ`.
    have hsec : ((d : ℝ) - (1 - θ) * assouadSpectrumAt K x θ) / θ ≤
        ((d : ℝ) - (1 - (q : ℝ)) * assouadSpectrumAt K x (q : ℝ)) / (q : ℝ) :=
      antitoneOn_assouadSpectrumAt_second K hx hqI ⟨hθ0, hθ1⟩ hq2.le
    -- The first condition for the spectrum of the set, between `q` and `θ`.
    have hfirst := assouadSpectrum_first ⟨x, hx⟩ hqI ⟨hθ0, hθ1⟩ hq2.le
    rw [hA, div_le_div_iff₀ hθ0 hq0] at hsec
    have h1 : ((d : ℝ) - (1 - θ) * assouadSpectrumAt K x θ) * (q : ℝ) ≤ W * θ := by
      have h0 : ((d : ℝ) - (1 - (q : ℝ)) * assouadSpectrum K (q : ℝ)) * θ ≤ W * θ := by
        apply mul_le_mul_of_nonneg_right _ hθ0.le
        rw [hW]
        linarith
      linarith
    have h2 : W * θ ≤ (W + ε) * (q : ℝ) := by
      have h3 : θ < (q : ℝ) * (1 + ε₁) := by
        rw [div_lt_iff₀ (by linarith)] at hq1
        exact hq1
      have h4 : W * (θ - (q : ℝ)) ≤ |W| * (θ - (q : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self W) (by linarith)
      have h5 : |W| * (θ - (q : ℝ)) ≤ |W| * (ε₁ * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg W)
      have h6 : |W| * ε₁ ≤ ε := by linarith
      have h7 : |W| * ε₁ * (q : ℝ) ≤ ε * (q : ℝ) := mul_le_mul_of_nonneg_right h6 hq0.le
      linarith
    have h8 : (d : ℝ) - (1 - θ) * assouadSpectrumAt K x θ ≤ W + ε :=
      le_of_mul_le_mul_right (h1.trans h2) hq0
    rw [hW] at h8
    linarith
  have h9 : (1 - θ) * assouadSpectrum K θ ≤ (1 - θ) * assouadSpectrumAt K x θ :=
    le_of_forall_pos_le_add key
  exact le_of_mul_le_mul_left h9 h1θ

end Generic

/-- For a compact self-embeddable set `K` the pointwise Assouad spectrum is equal to the
Assouad spectrum of `K`, for all `θ` at the same time, at every point of a dense `Gδ` subset
of `K`. -/
theorem exists_dense_Gδ_assouadSpectrumAt_eq {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hse : SelfEmbeddable K) :
    ∃ G : Set (Fin d → ℝ), IsGδ G ∧ K ⊆ closure (G ∩ K) ∧
      ∀ x ∈ G ∩ K, ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrumAt K x θ = assouadSpectrum K θ := by
  rcases (Metric.diam_nonneg (s := K)).eq_or_lt with h0 | hpos
  · -- The diameter is zero. Then `K` has at most one point, and all points of `K` are good.
    have hsub : K.Subsingleton := by
      intro p hp q hq
      have h1 := Metric.dist_le_diam_of_mem hK.isBounded hp hq
      rw [← h0] at h1
      exact dist_le_zero.mp h1
    refine ⟨univ, IsGδ.univ, ?_, ?_⟩
    · rw [univ_inter]
      exact subset_closure
    · rintro x ⟨-, hx⟩ θ -
      exact (Generic.assouadSpectrum_eq_of_subsingleton hsub hx θ).symm
  · -- The diameter is positive. The open sets, for the rational `θ` and all `m` and `n`.
    let U : ({q : ℚ // 0 < q ∧ q < 1} × ℕ × ℕ) → Set (Fin d → ℝ) :=
      fun i => Generic.openSet K ((i.1 : ℚ) : ℝ) i.2.1 i.2.2
    have hUopen : ∀ i, IsOpen (U i) := fun i => Generic.isOpen_openSet K _ _ _
    refine ⟨⋂ i, U i, IsGδ.iInter_of_isOpen hUopen, ?_, ?_⟩
    · -- The Baire category theorem in the compact space `K`.
      have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
      have hopen : ∀ i, IsOpen (Subtype.val ⁻¹' U i : Set ↥K) :=
        fun i => (hUopen i).preimage continuous_subtype_val
      have hdense : ∀ i, Dense (Subtype.val ⁻¹' U i : Set ↥K) := by
        intro i
        rw [Metric.dense_iff]
        intro z r hr
        have hq : ((i.1 : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨by exact_mod_cast i.1.2.1, by exact_mod_cast i.1.2.2⟩
        obtain ⟨x, hxK, hxU, hxz⟩ :=
          Generic.exists_mem_openSet_near hse hpos hq i.2.1 i.2.2 z.2 hr
        exact ⟨⟨x, hxK⟩, mem_ball.mpr hxz, hxU⟩
      have hd : Dense (⋂ i, (Subtype.val ⁻¹' U i : Set ↥K)) :=
        dense_iInter_of_isOpen hopen hdense
      intro z hz
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w, hw1, hw2⟩ := Metric.dense_iff.mp hd ⟨z, hz⟩ ε hε
      refine ⟨w.1, ⟨mem_iInter.mpr fun i => mem_iInter.mp hw2 i, w.2⟩, ?_⟩
      rw [mem_ball] at hw1
      rw [dist_comm]
      exact hw1
    · -- At a point of all the open sets the two spectra are equal.
      rintro x ⟨hxG, hxK⟩ θ hθ
      refine Generic.assouadSpectrumAt_eq_of_rat hxK (fun q hq0 hq1 => ?_) hθ
      refine Generic.assouadSpectrumAt_eq_of_mem hxK
        ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩ fun m n => ?_
      exact mem_iInter.mp hxG (⟨q, hq0, hq1⟩, m, n)

end Fractals.Pointwise
