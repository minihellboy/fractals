/-
An obstruction to prescribing the ambient Assouad dimension of a projection profile.
Two coordinate projections control the dimension of the original set. In particular,
two zero-dimensional coordinate shadows force ambient dimension zero.

This uses the existing covering definition, not an abstract dimension axiom.
-/
import Fractals.Profile.Classification

open Set Metric

namespace Fractals

/-- Multiply coordinate covering bounds in the maximum metric on the plane. -/
theorem assouadDimLE_of_coordinate_images {E : Set (ℝ × ℝ)} {s t : ℝ}
    (hx : AssouadDimLE (Prod.fst '' E) s) (hy : AssouadDimLE (Prod.snd '' E) t) :
    AssouadDimLE E (s + t) := by
  classical
  obtain ⟨Cx, hx⟩ := hx
  obtain ⟨Cy, hy⟩ := hy
  refine ⟨max Cx 0 * max Cy 0, fun p hp r R hr hrR => ?_⟩
  obtain ⟨X, hX, hcovX⟩ := hx p.1 ⟨p, hp, rfl⟩ r R hr hrR
  obtain ⟨Y, hY, hcovY⟩ := hy p.2 ⟨p, hp, rfl⟩ r R hr hrR
  have hu : 0 < R / r := div_pos (lt_of_lt_of_le hr hrR) hr
  have hXs : (X.card : ℝ) ≤ max Cx 0 * (R / r) ^ s :=
    hX.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.le _))
  have hYt : (Y.card : ℝ) ≤ max Cy 0 * (R / r) ^ t :=
    hY.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.le _))
  refine ⟨X ×ˢ Y, ?_, ?_⟩
  · rw [Finset.card_product, Nat.cast_mul]
    calc (X.card : ℝ) * Y.card ≤ (max Cx 0 * (R / r) ^ s) * (max Cy 0 * (R / r) ^ t) :=
        mul_le_mul hXs hYt (Nat.cast_nonneg _) (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hu.le _))
      _ = (max Cx 0 * max Cy 0) * (R / r) ^ (s + t) := by
        rw [Real.rpow_add hu]
        ring
  · rintro q ⟨hq, hqp⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hqp
    obtain ⟨x, hxX, hqx⟩ := mem_iUnion₂.mp (hcovX ⟨⟨q, hq, rfl⟩, hqp.1⟩)
    obtain ⟨y, hyY, hqy⟩ := mem_iUnion₂.mp (hcovY ⟨⟨q, hq, rfl⟩, hqp.2⟩)
    refine mem_iUnion₂.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxX, hyY⟩, ?_⟩
    simpa only [mem_closedBall, Prod.dist_eq, max_le_iff] using And.intro hqx hqy

/-- Two zero-dimensional orthogonal shadows force zero ambient Assouad dimension. -/
theorem assouadDimLE_of_zero_coordinate_shadows {E : Set (ℝ × ℝ)}
    (hx : ∀ ε > 0, AssouadDimLE (shadow 0 '' E) ε)
    (hy : ∀ ε > 0, AssouadDimLE (shadow (Real.pi / 2) '' E) ε) :
    ∀ ε > 0, AssouadDimLE E ε := by
  have h0 : shadow 0 = Prod.fst := by funext p; simp [shadow]
  have h90 : shadow (Real.pi / 2) = Prod.snd := by funext p; simp [shadow]
  rw [h0] at hx
  rw [h90] at hy
  intro ε hε
  have h := assouadDimLE_of_coordinate_images (hx (ε / 2) (by linarith))
    (hy (ε / 2) (by linarith))
  convert h using 1
  ring

/-- Countability of exceptional directions alone cannot characterize positive-dimensional
realizations: a profile zero at both coordinate directions has no such realization. -/
theorem no_positive_dimension_with_two_zero_shadows {E : Set (ℝ × ℝ)} {φ : ℝ → ℝ} {a : ℝ}
    (hprofile : IsProfile E φ) (h0 : φ 0 = 0) (h90 : φ (Real.pi / 2) = 0)
    (ha : 0 < a) (hlower : ∀ t, t < a → ¬ AssouadDimLE E t) : False := by
  have hzero : ∀ ε > 0, AssouadDimLE E ε := assouadDimLE_of_zero_coordinate_shadows
    (fun ε hε => (hprofile 0).1 ε (by simpa [h0] using hε))
    (fun ε hε => (hprofile (Real.pi / 2)).1 ε (by simpa [h90] using hε))
  exact hlower (a / 2) (by linarith) (hzero (a / 2) (by linarith))

#print axioms assouadDimLE_of_coordinate_images
#print axioms assouadDimLE_of_zero_coordinate_shadows
#print axioms no_positive_dimension_with_two_zero_shadows

end Fractals
