/-
Ten transitions with six maps: the sign pattern.

Banaji, Fraser, Kolossváry and Rutar (arXiv:2401.07168) describe the Assouad spectrum of a
Gatzouras–Lalley carpet by the column pressures. For a column with width `exp (-A)` and heights
`exp (-b)`, `b` in a list `B`, the pressure is `ψ(t) = -log (∑ exp (-b t)) / A`. The spectrum has
two points of non-analyticity for every part of the interval `[t_min, t_max]` on which one
(non-homogeneous) column has the lowest pressure.

This file checks, for the columns `A = 9/10, B = [1, 1001]` and `A = 36/25, B = [2, 902, 1402]`,
that the lower of the two pressures changes four times: at five points `t₀ < t₁ < t₂ < t₃ < t₄`
the difference has the signs `-, +, -, +, -`, and both pressures are negative there. So the
interval has at least five parts. With one more column of one map this is a carpet with six maps
and ten points of non-analyticity (`scripts/research/carpets/certify_ten.py` checks the rest:
`t_min`, `t_max`, the separation, and that there are no further changes).

How the signs are checked: the points are `t = -log x` for rational `x`. Then `exp (-b t) = x ^ b`
for a whole number `b`, and `ψ₁ t < ψ₂ t` is the inequality `(x² + x⁹⁰² + x¹⁴⁰²)⁵ < (x + x¹⁰⁰¹)⁸`
between rational numbers.
-/
import Mathlib

namespace Fractals

/-- The pressure of a column: width `exp (-A)`, heights `exp (-b)` for `b` in `B`. -/
noncomputable def columnPressure (A : ℝ) (B : List ℝ) (t : ℝ) : ℝ :=
  -Real.log ((B.map fun b => Real.exp (-b * t)).sum) / A

/-- The column with two maps. -/
noncomputable def psiTwo (t : ℝ) : ℝ := columnPressure (9 / 10) [1, 1001] t

/-- The column with three maps. -/
noncomputable def psiThree (t : ℝ) : ℝ := columnPressure (36 / 25) [2, 902, 1402] t

namespace TenTransitions

theorem exp_neg_nat_mul_neg_log {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp (-(n : ℝ) * -Real.log x) = x ^ n := by
  rw [show -(n : ℝ) * -Real.log x = (n : ℝ) * Real.log x by ring, Real.exp_nat_mul,
    Real.exp_log hx]

theorem psiTwo_neg_log {x : ℝ} (hx : 0 < x) :
    psiTwo (-Real.log x) = -Real.log (x + x ^ 1001) / (9 / 10) := by
  have h1 := exp_neg_nat_mul_neg_log hx 1
  have h2 := exp_neg_nat_mul_neg_log hx 1001
  norm_num at h1 h2
  simp [psiTwo, columnPressure, h1, h2]

theorem psiThree_neg_log {x : ℝ} (hx : 0 < x) :
    psiThree (-Real.log x) = -Real.log (x ^ 2 + x ^ 902 + x ^ 1402) / (36 / 25) := by
  have h1 := exp_neg_nat_mul_neg_log hx 2
  have h2 := exp_neg_nat_mul_neg_log hx 902
  have h3 := exp_neg_nat_mul_neg_log hx 1402
  norm_num at h1 h2 h3
  simp [psiThree, columnPressure, h1, h2, h3, add_assoc]

/-- The two-map column is the lower one when `S₃ ^ 5 < S₂ ^ 8`. -/
theorem psiTwo_lt_psiThree {x : ℝ} (hx : 0 < x)
    (h : (x ^ 2 + x ^ 902 + x ^ 1402) ^ 5 < (x + x ^ 1001) ^ 8) :
    psiTwo (-Real.log x) < psiThree (-Real.log x) := by
  rw [psiTwo_neg_log hx, psiThree_neg_log hx]
  have h3 : 0 < x ^ 2 + x ^ 902 + x ^ 1402 := by positivity
  have hl := Real.log_lt_log (pow_pos h3 5) h
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  linarith

/-- The three-map column is the lower one when `S₂ ^ 8 < S₃ ^ 5`. -/
theorem psiThree_lt_psiTwo {x : ℝ} (hx : 0 < x)
    (h : (x + x ^ 1001) ^ 8 < (x ^ 2 + x ^ 902 + x ^ 1402) ^ 5) :
    psiThree (-Real.log x) < psiTwo (-Real.log x) := by
  rw [psiTwo_neg_log hx, psiThree_neg_log hx]
  have h2 : 0 < x + x ^ 1001 := by positivity
  have hl := Real.log_lt_log (pow_pos h2 8) h
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  linarith

/-- The two-map pressure is negative when its sum is above 1. -/
theorem psiTwo_neg {x : ℝ} (hx : 0 < x) (h : 1 < x + x ^ 1001) : psiTwo (-Real.log x) < 0 := by
  rw [psiTwo_neg_log hx]
  have := Real.log_pos h
  apply div_neg_of_neg_of_pos <;> [linarith; norm_num]

theorem neg_log_lt_neg_log {x y : ℝ} (hy : 0 < y) (h : y < x) : -Real.log x < -Real.log y := by
  have := Real.log_lt_log hy h
  linarith

end TenTransitions

set_option exponentiation.threshold 1500 in
open TenTransitions in
/-- The lower of the two pressures changes four times between five points, and both pressures are
negative at all five. (At a point where the three-map column is the lower one, it is below the
two-map pressure; the two-map pressure is increasing in `t` and negative at the last point.) -/
theorem exists_four_changes :
    ∃ t₀ t₁ t₂ t₃ t₄ : ℝ, 0 < t₀ ∧ t₀ < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧
      psiTwo t₀ < psiThree t₀ ∧ psiThree t₁ < psiTwo t₁ ∧ psiTwo t₂ < psiThree t₂ ∧
      psiThree t₃ < psiTwo t₃ ∧ psiTwo t₄ < psiThree t₄ ∧ psiTwo t₄ < 0 := by
  refine ⟨-Real.log (9999 / 10000), -Real.log (799 / 800), -Real.log (9977 / 10000),
    -Real.log (9967 / 10000), -Real.log (1991 / 2000), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Real.log_neg (by norm_num : (0 : ℝ) < 9999 / 10000) (by norm_num)
    linarith
  · exact neg_log_lt_neg_log (by norm_num) (by norm_num)
  · exact neg_log_lt_neg_log (by norm_num) (by norm_num)
  · exact neg_log_lt_neg_log (by norm_num) (by norm_num)
  · exact neg_log_lt_neg_log (by norm_num) (by norm_num)
  · exact psiTwo_lt_psiThree (by norm_num) (by norm_num)
  · exact psiThree_lt_psiTwo (by norm_num) (by norm_num)
  · exact psiTwo_lt_psiThree (by norm_num) (by norm_num)
  · exact psiThree_lt_psiTwo (by norm_num) (by norm_num)
  · exact psiTwo_lt_psiThree (by norm_num) (by norm_num)
  · exact psiTwo_neg (by norm_num) (by norm_num)

end Fractals

#print axioms Fractals.exists_four_changes
