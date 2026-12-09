/-
The squared error of a mean of noisy values.

This is the error bound behind the learning exponent of `Learning.lean`. A window has the data
points `i ∈ S`. The value at the point `i` differs from the wanted value by a fixed error `b i`
with `|b i| ≤ B`, plus a noise `ξ i` with mean `0` and variance at most `σ2`. The noises are
independent in pairs. Then the mean of the `|S|` values has mean squared error at most
`B ^ 2 + σ2 / |S|`.

For a function with the Hölder exponent `α` and a window of radius `R`, the number `B` is a
constant times `R ^ α`. So the bound is about `R ^ (2 α) + 1 / N` with `N = |S|`.
-/
import Mathlib

open MeasureTheory ProbabilityTheory

namespace Fractals.Pointwise

/-- The mean of `|S|` values with errors `b i` and independent noise `ξ i` of mean `0` and
variance at most `σ2` has mean squared error at most `B ^ 2 + σ2 / |S|`. -/
theorem mse_localMean_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (b : ι → ℝ) (ξ : ι → Ω → ℝ) {B σ2 : ℝ}
    (hb : ∀ i ∈ S, |b i| ≤ B) (hξ : ∀ i ∈ S, MemLp (ξ i) 2 P)
    (hmean : ∀ i ∈ S, ∫ ω, ξ i ω ∂P = 0) (hvar : ∀ i ∈ S, variance (ξ i) P ≤ σ2)
    (hind : (S : Set ι).Pairwise fun i j => IndepFun (ξ i) (ξ j) P) :
    ∫ ω, ((∑ i ∈ S, (b i + ξ i ω)) / S.card) ^ 2 ∂P ≤ B ^ 2 + σ2 / S.card := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  -- `Y` is the sum of the noises. It has mean `0`, and its second moment is its variance.
  have hYapply : ∀ ω, (∑ i ∈ S, ξ i) ω = ∑ i ∈ S, ξ i ω := fun ω => Finset.sum_apply ω S ξ
  have hYmem : MemLp (∑ i ∈ S, ξ i) 2 P := memLp_finsetSum' S hξ
  have hYint : Integrable (∑ i ∈ S, ξ i) P := hYmem.integrable (by norm_num)
  have hYsq : Integrable (fun ω => (∑ i ∈ S, ξ i) ω ^ 2) P := hYmem.integrable_sq
  have hYmean : ∫ ω, (∑ i ∈ S, ξ i) ω ∂P = 0 := by
    simp only [hYapply]
    rw [integral_finsetSum S fun i hi => (hξ i hi).integrable (by norm_num)]
    exact Finset.sum_eq_zero hmean
  have hYvar : ∫ ω, (∑ i ∈ S, ξ i) ω ^ 2 ∂P = ∑ i ∈ S, variance (ξ i) P := by
    rw [← variance_of_integral_eq_zero hYmem.aemeasurable hYmean]
    exact IndepFun.variance_sum hξ hind
  have hsum : ∑ i ∈ S, variance (ξ i) P ≤ S.card * σ2 := by
    have h := Finset.sum_le_card_nsmul S (fun i => variance (ξ i) P) σ2 hvar
    rwa [nsmul_eq_mul] at h
  -- `m` is the mean of the fixed errors.
  have hm : ((∑ i ∈ S, b i) / S.card) ^ 2 ≤ B ^ 2 := by
    have h1 : |∑ i ∈ S, b i| ≤ S.card * B := by
      calc |∑ i ∈ S, b i| ≤ ∑ i ∈ S, |b i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum hb
        _ = S.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : |(∑ i ∈ S, b i) / S.card| ≤ B := by
      rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
      linarith
    exact sq_le_sq' (by linarith [neg_abs_le ((∑ i ∈ S, b i) / S.card)])
      ((le_abs_self _).trans h2)
  -- The square of the mean is `m ^ 2 + 2 m Z + Z ^ 2` with `Z = Y / |S|`.
  have hinteg : ∀ ω, ((∑ i ∈ S, (b i + ξ i ω)) / S.card) ^ 2 =
      ((∑ i ∈ S, b i) / S.card) ^ 2 + 2 * ((∑ i ∈ S, b i) / S.card) / S.card * (∑ i ∈ S, ξ i) ω +
        1 / (S.card : ℝ) ^ 2 * (∑ i ∈ S, ξ i) ω ^ 2 := by
    intro ω
    rw [Finset.sum_add_distrib, hYapply]
    field_simp
    ring
  have hcalc : ∫ ω, ((∑ i ∈ S, (b i + ξ i ω)) / S.card) ^ 2 ∂P =
      ((∑ i ∈ S, b i) / S.card) ^ 2 + 1 / (S.card : ℝ) ^ 2 * ∑ i ∈ S, variance (ξ i) P := by
    have I0 : Integrable (fun _ : Ω => ((∑ i ∈ S, b i) / S.card) ^ 2) P := integrable_const _
    have I1 : Integrable
        (fun ω => 2 * ((∑ i ∈ S, b i) / S.card) / S.card * (∑ i ∈ S, ξ i) ω) P :=
      hYint.const_mul _
    have I01 : Integrable (fun ω => ((∑ i ∈ S, b i) / S.card) ^ 2 +
        2 * ((∑ i ∈ S, b i) / S.card) / S.card * (∑ i ∈ S, ξ i) ω) P := I0.add I1
    have I2 : Integrable (fun ω => 1 / (S.card : ℝ) ^ 2 * (∑ i ∈ S, ξ i) ω ^ 2) P :=
      hYsq.const_mul _
    simp only [hinteg]
    rw [integral_add I01 I2, integral_add I0 I1, integral_const_mul, integral_const_mul, hYmean,
      hYvar, integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  rw [hcalc]
  have h3 : 1 / (S.card : ℝ) ^ 2 * ∑ i ∈ S, variance (ξ i) P ≤
      1 / (S.card : ℝ) ^ 2 * (S.card * σ2) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have e : 1 / (S.card : ℝ) ^ 2 * (S.card * σ2) = σ2 / S.card := by
    field_simp
  linarith

end Fractals.Pointwise
