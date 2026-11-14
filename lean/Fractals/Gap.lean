/-
A ratio for which the Assouad dimension of the Takagi graph is larger than its upper box
dimension. This file joins the results of `Copies.lean` and `AssouadLower.lean`.
-/
import Mathlib
import Fractals.Takagi
import Fractals.Assouad
import Fractals.Copies
import Fractals.AssouadLower

namespace Fractals

/-- There is a ratio `a` between 0.54 and 0.545 for which the Takagi graph has upper box
dimension below `8 / 7`, and no number below `8 / 7` bounds its Assouad dimension. -/
theorem exists_takagi_assouad_gt_box :
    ∃ a : ℝ, 27 / 50 < a ∧ a < 109 / 200 ∧
      (∃ d : ℝ, d < 8 / 7 ∧ BoxDimLE (graphOn (takagi a)) d) ∧
      ∀ s : ℝ, s < 8 / 7 → ¬ AssouadDimLE (graphOn (takagi a)) s := by
  obtain ⟨a, ha1, ha2, hroot⟩ := exists_ratio_seven
  have ha : 1 / 2 < a := by linarith
  have ha' : a < 1 := by linarith
  have ha0 : 0 < a := by linarith
  refine ⟨a, ha1, ha2, ⟨2 + Real.logb 2 a, ?_, boxDimLE_graph_takagi ha ha'⟩, ?_⟩
  · -- `a ^ 7 < 2 ^ (-6)`, so `log₂ a < -6 / 7`.
    have h7 : a ^ 7 < (2 : ℝ)⁻¹ ^ 6 :=
      calc a ^ 7 < (109 / 200 : ℝ) ^ 7 := pow_lt_pow_left₀ ha2 ha0.le (by norm_num)
        _ < (2 : ℝ)⁻¹ ^ 6 := by norm_num
    have hl : Real.log (a ^ 7) < Real.log ((2 : ℝ)⁻¹ ^ 6) :=
      Real.log_lt_log (by positivity) h7
    rw [Real.log_pow, Real.log_pow, Real.log_inv] at hl
    push_cast at hl
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb : Real.logb 2 a < -6 / 7 := by
      rw [Real.logb, div_lt_iff₀ hlog2]
      linarith
    linarith
  · intro s hs
    obtain ⟨c, hc⟩ := isCopy_seven ha0 ha' hroot
    refine not_assouadDimLE_of_isCopy ha ha' (k := 7) (i := 120) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) hc ?_
    norm_num
    linarith

end Fractals
