/-
The classification of the pointwise Assouad spectrum and of the pointwise lower spectrum of
sets in `Fin d → ℝ` (maximum metric).

A function `φ` on `(0, 1)` is the pointwise Assouad spectrum of some set at some point if and
only if its values lie in `[0, d]` and the two functions

  `θ ↦ (1 - θ) * φ θ`   and   `θ ↦ (d - (1 - θ) * φ θ) / θ`

do not increase. The same holds for the pointwise lower spectrum. The set can be taken compact
and countable, and then the exponent has a limit.

The necessary part is in `Necessity.lean`, the construction is in `Exact.lean`. A pair
`(ψ, φ)` is the pair (lower spectrum, Assouad spectrum) of one set at one point if and only if
both functions satisfy the conditions and `ψ ≤ φ`; the construction is in `Joint.lean`. The last
section states the same results for the Euclidean metric, with `Euclid.lean`.
-/
import Fractals.Pointwise.Necessity
import Fractals.Pointwise.Exact
import Fractals.Pointwise.Joint
import Fractals.Pointwise.Oscillation
import Fractals.Pointwise.Euclid

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-- The conditions on a function `φ` on `(0, 1)`: the values lie in `[0, d]`, and the functions
`θ ↦ (1 - θ) * φ θ` and `θ ↦ (d - (1 - θ) * φ θ) / θ` do not increase on `(0, 1)`. -/
def Admissible (d : ℕ) (φ : ℝ → ℝ) : Prop :=
  (∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ φ θ ∧ φ θ ≤ d) ∧
    AntitoneOn (fun θ : ℝ => (1 - θ) * φ θ) (Ioo 0 1) ∧
    AntitoneOn (fun θ : ℝ => ((d : ℝ) - (1 - θ) * φ θ) / θ) (Ioo 0 1)

variable {d : ℕ}

/-- The conditions depend only on the values of the function on `(0, 1)`. -/
theorem Admissible.congr {φ ψ : ℝ → ℝ} (h : Admissible d φ)
    (he : ∀ θ ∈ Ioo (0 : ℝ) 1, φ θ = ψ θ) : Admissible d ψ := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨fun θ hθ => he θ hθ ▸ h0 θ hθ, ?_, ?_⟩
  · exact h1.congr fun θ hθ => by simp only [he θ hθ]
  · exact h2.congr fun θ hθ => by simp only [he θ hθ]

/-- The pointwise Assouad spectrum of any set at any of its points satisfies the conditions. -/
theorem admissible_assouadSpectrumAt (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) :
    Admissible d (assouadSpectrumAt K x) :=
  ⟨fun _ hθ => assouadSpectrumAt_mem_Icc K hx hθ, antitoneOn_assouadSpectrumAt_first K hx,
    antitoneOn_assouadSpectrumAt_second K hx⟩

/-- The pointwise lower spectrum of any set at any of its points satisfies the conditions. -/
theorem admissible_lowerSpectrumAt (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) :
    Admissible d (lowerSpectrumAt K x) :=
  ⟨fun _ hθ => lowerSpectrumAt_mem_Icc K hx hθ, antitoneOn_lowerSpectrumAt_first K hx,
    antitoneOn_lowerSpectrumAt_second K hx⟩

/-- Each function that satisfies the conditions is, at the point `0`, the pointwise lower
spectrum and the pointwise Assouad spectrum of one compact countable set. -/
theorem Admissible.exists_compact_countable (d : ℕ) [NeZero d] {φ : ℝ → ℝ}
    (h : Admissible d φ) :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K.Countable ∧ (0 : Fin d → ℝ) ∈ K ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, lowerSpectrumAt K 0 θ = φ θ ∧ assouadSpectrumAt K 0 θ = φ θ := by
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨K, hc, hcount, hK0, -, hK⟩ := exists_compact_countable_exact_spectrum d φ h0 h1 h2
  exact ⟨K, hc, hcount, hK0, fun θ hθ =>
    ⟨lowerSpectrumAt_eq_of_tendsto (hK θ hθ), assouadSpectrumAt_eq_of_tendsto (hK θ hθ)⟩⟩

/-- **Classification of the pointwise Assouad spectrum.** A function `φ` agrees on `(0, 1)` with
the pointwise Assouad spectrum of some set in `Fin d → ℝ` at one of its points if and only if
`φ` satisfies the conditions. -/
theorem exists_assouadSpectrumAt_eq_iff (d : ℕ) [NeZero d] (φ : ℝ → ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrumAt K x θ = φ θ) ↔
      Admissible d φ := by
  constructor
  · rintro ⟨K, x, hx, h⟩
    exact (admissible_assouadSpectrumAt K hx).congr h
  · intro h
    obtain ⟨K, -, -, hK0, hK⟩ := h.exists_compact_countable d
    exact ⟨K, 0, hK0, fun θ hθ => (hK θ hθ).2⟩

/-- **Classification of the pointwise lower spectrum.** The class is the same as for the
pointwise Assouad spectrum. -/
theorem exists_lowerSpectrumAt_eq_iff (d : ℕ) [NeZero d] (φ : ℝ → ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1, lowerSpectrumAt K x θ = φ θ) ↔
      Admissible d φ := by
  constructor
  · rintro ⟨K, x, hx, h⟩
    exact (admissible_lowerSpectrumAt K hx).congr h
  · intro h
    obtain ⟨K, -, -, hK0, hK⟩ := h.exists_compact_countable d
    exact ⟨K, 0, hK0, fun θ hθ => (hK θ hθ).1⟩

/-- The example function of `Oscillation.lean` satisfies the conditions. -/
theorem admissible_oscFun (d : ℕ) : Admissible d (oscFun d) :=
  ⟨fun θ _ => oscFun_mem d θ, oscFun_first d, oscFun_second d⟩

/-- The pointwise Assouad spectrum does not always have a limit as `θ → 1`: there is a compact
countable set in `Fin d → ℝ` for which the limit at the point `0` does not exist. For this set
the pointwise lower spectrum is the same function, so it has no limit either. -/
theorem exists_assouadSpectrumAt_not_tendsto (d : ℕ) [NeZero d] :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K.Countable ∧ (0 : Fin d → ℝ) ∈ K ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, lowerSpectrumAt K 0 θ = assouadSpectrumAt K 0 θ) ∧
      ¬ ∃ L : ℝ, Tendsto (assouadSpectrumAt K 0) (𝓝[<] 1) (𝓝 L) := by
  obtain ⟨K, hc, hcount, hK0, hK⟩ := (admissible_oscFun d).exists_compact_countable d
  refine ⟨K, hc, hcount, hK0, fun θ hθ => (hK θ hθ).1.trans (hK θ hθ).2.symm, ?_⟩
  rintro ⟨L, hL⟩
  refine oscFun_not_tendsto d ⟨L, hL.congr' ?_⟩
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
  filter_upwards [hmem] with θ hθ using (hK θ hθ).2

/-- **Joint classification.** A pair of functions `(ψ, φ)` agrees on `(0, 1)` with the pair
(pointwise lower spectrum, pointwise Assouad spectrum) of some set in `Fin d → ℝ` at one of its
points if and only if both functions satisfy the conditions and `ψ ≤ φ`. -/
theorem exists_spectra_eq_iff (d : ℕ) [NeZero d] (ψ φ : ℝ → ℝ) :
    (∃ K : Set (Fin d → ℝ), ∃ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1,
        lowerSpectrumAt K x θ = ψ θ ∧ assouadSpectrumAt K x θ = φ θ) ↔
      Admissible d ψ ∧ Admissible d φ ∧ ∀ θ ∈ Ioo (0 : ℝ) 1, ψ θ ≤ φ θ := by
  constructor
  · rintro ⟨K, x, hx, h⟩
    refine ⟨(admissible_lowerSpectrumAt K hx).congr fun θ hθ => (h θ hθ).1,
      (admissible_assouadSpectrumAt K hx).congr fun θ hθ => (h θ hθ).2, fun θ hθ => ?_⟩
    rw [← (h θ hθ).1, ← (h θ hθ).2]
    exact lowerSpectrumAt_le_assouadSpectrumAt K hx hθ
  · rintro ⟨⟨hψ, hψ1, hψ2⟩, ⟨hφ, hφ1, hφ2⟩, hle⟩
    obtain ⟨K, -, -, hK0, hK⟩ :=
      exists_compact_countable_joint_spectrum d ψ φ hψ hψ1 hψ2 hφ hφ1 hφ2 hle
    exact ⟨K, 0, hK0, hK⟩

section Euclidean

/-- The pointwise spectra of the image of a set of `Fin d → ℝ` in the Euclidean space are the
spectra of the set. -/
theorem spectra_toLp_image (K : Set (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ K) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    lowerSpectrumAt (WithLp.toLp 2 '' K : Set (EuclideanSpace ℝ (Fin d))) (WithLp.toLp 2 x) θ =
        lowerSpectrumAt K x θ ∧
      assouadSpectrumAt (WithLp.toLp 2 '' K : Set (EuclideanSpace ℝ (Fin d))) (WithLp.toLp 2 x) θ =
        assouadSpectrumAt K x θ := by
  have hx' : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ∈
      (WithLp.toLp 2 '' K : Set (EuclideanSpace ℝ (Fin d))) := mem_image_of_mem _ hx
  have himg : (WithLp.ofLp '' (WithLp.toLp 2 '' K : Set (EuclideanSpace ℝ (Fin d)))) = K := by
    rw [image_image]
    simp
  have h1 := lowerSpectrumAt_euclidean _ hx' hθ
  have h2 := assouadSpectrumAt_euclidean _ hx' hθ
  rw [himg] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- The construction in the Euclidean space: each function that satisfies the conditions is the
pointwise lower spectrum and the pointwise Assouad spectrum, at the point `0`, of one compact
countable set of `EuclideanSpace ℝ (Fin d)`. -/
theorem Admissible.exists_compact_countable_euclidean (d : ℕ) [NeZero d] {φ : ℝ → ℝ}
    (h : Admissible d φ) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ K.Countable ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ K ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, lowerSpectrumAt K 0 θ = φ θ ∧ assouadSpectrumAt K 0 θ = φ θ := by
  obtain ⟨K, hc, hcount, hK0, hK⟩ := h.exists_compact_countable d
  refine ⟨WithLp.toLp 2 '' K, hc.image (PiLp.continuous_toLp 2 _), hcount.image _,
    ⟨0, hK0, rfl⟩, fun θ hθ => ?_⟩
  have h := spectra_toLp_image K hK0 hθ
  have h0 : (WithLp.toLp 2 (0 : Fin d → ℝ) : EuclideanSpace ℝ (Fin d)) = 0 := rfl
  rw [h0] at h
  exact ⟨h.1.trans (hK θ hθ).1, h.2.trans (hK θ hθ).2⟩

/-- **Classification of the pointwise Assouad spectrum, Euclidean metric.** -/
theorem exists_assouadSpectrumAt_eq_iff_euclidean (d : ℕ) [NeZero d] (φ : ℝ → ℝ) :
    (∃ K : Set (EuclideanSpace ℝ (Fin d)), ∃ x ∈ K,
        ∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrumAt K x θ = φ θ) ↔ Admissible d φ := by
  constructor
  · rintro ⟨K, x, hx, h⟩
    have hx' : WithLp.ofLp x ∈ (WithLp.ofLp '' K : Set (Fin d → ℝ)) := mem_image_of_mem _ hx
    refine (admissible_assouadSpectrumAt _ hx').congr fun θ hθ => ?_
    rw [assouadSpectrumAt_euclidean K hx hθ, h θ hθ]
  · intro h
    obtain ⟨K, -, -, hK0, hK⟩ := h.exists_compact_countable_euclidean d
    exact ⟨K, 0, hK0, fun θ hθ => (hK θ hθ).2⟩

/-- **Classification of the pointwise lower spectrum, Euclidean metric.** -/
theorem exists_lowerSpectrumAt_eq_iff_euclidean (d : ℕ) [NeZero d] (φ : ℝ → ℝ) :
    (∃ K : Set (EuclideanSpace ℝ (Fin d)), ∃ x ∈ K,
        ∀ θ ∈ Ioo (0 : ℝ) 1, lowerSpectrumAt K x θ = φ θ) ↔ Admissible d φ := by
  constructor
  · rintro ⟨K, x, hx, h⟩
    have hx' : WithLp.ofLp x ∈ (WithLp.ofLp '' K : Set (Fin d → ℝ)) := mem_image_of_mem _ hx
    refine (admissible_lowerSpectrumAt _ hx').congr fun θ hθ => ?_
    rw [lowerSpectrumAt_euclidean K hx hθ, h θ hθ]
  · intro h
    obtain ⟨K, -, -, hK0, hK⟩ := h.exists_compact_countable_euclidean d
    exact ⟨K, 0, hK0, fun θ hθ => (hK θ hθ).1⟩

/-- **Joint classification, Euclidean metric.** -/
theorem exists_spectra_eq_iff_euclidean (d : ℕ) [NeZero d] (ψ φ : ℝ → ℝ) :
    (∃ K : Set (EuclideanSpace ℝ (Fin d)), ∃ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1,
        lowerSpectrumAt K x θ = ψ θ ∧ assouadSpectrumAt K x θ = φ θ) ↔
      Admissible d ψ ∧ Admissible d φ ∧ ∀ θ ∈ Ioo (0 : ℝ) 1, ψ θ ≤ φ θ := by
  rw [← exists_spectra_eq_iff]
  constructor
  · rintro ⟨K, x, hx, h⟩
    refine ⟨WithLp.ofLp '' K, WithLp.ofLp x, mem_image_of_mem _ hx, fun θ hθ => ?_⟩
    rw [lowerSpectrumAt_euclidean K hx hθ, assouadSpectrumAt_euclidean K hx hθ]
    exact h θ hθ
  · rintro ⟨K, x, hx, h⟩
    refine ⟨WithLp.toLp 2 '' K, WithLp.toLp 2 x, mem_image_of_mem _ hx, fun θ hθ => ?_⟩
    have h' := spectra_toLp_image K hx hθ
    rw [h'.1, h'.2]
    exact h θ hθ

end Euclidean

end Fractals.Pointwise
