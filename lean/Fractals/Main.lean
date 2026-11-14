/-
The result: a bound for the Assouad dimension of the graph of the Takagi function.

`Fractals/Takagi.lean` proves how the count of columns on a slice passes from one level to the
next. `Fractals/Slices.lean` proves that the fattest slice has a rate of growth. `Fractals/Certificate.lean` proves that a table on a grid which passes its checker bounds
that count at every level. `Fractals/Assouad.lean` turns the bound on the count into a bound on
the Assouad dimension. This file joins the three and applies them to the table of
`Fractals/CertData.lean`.
-/
import Fractals.Takagi
import Fractals.Assouad
import Fractals.Slices
import Fractals.Certificate
import Fractals.CertData

namespace Fractals

/-- The count of columns on a slice of a zoomed column obeys the three rules of a `SliceSystem`. -/
theorem sliceSystem_sliceCount {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    SliceSystem a (sliceCount a) :=
  ⟨sliceCount_succ ha0 ha1, sliceCount_zero_le a, sliceCount_eq_zero ha0.le ha1⟩

/-- A larger exponent is also a bound. -/
theorem AssouadDimLE.mono {X : Type*} [PseudoMetricSpace X] {E : Set X} {s s' : ℝ}
    (h : AssouadDimLE E s) (hs : s ≤ s') : AssouadDimLE E s' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun p hp r R hr hrR => ?_⟩
  obtain ⟨F, hF, hcov⟩ := hC p hp r R hr hrR
  refine ⟨F, ?_, hcov⟩
  have h1 : (1 : ℝ) ≤ R / r := by rw [le_div_iff₀ hr]; simpa using hrR
  have h2 : (R / r) ^ s ≤ (R / r) ^ s' := Real.rpow_le_rpow_of_exponent_le h1 hs
  have h3 : 0 ≤ (R / r) ^ s := Real.rpow_nonneg (by linarith) s
  calc (F.card : ℝ) ≤ C * (R / r) ^ s := hF
    _ ≤ max C 0 * (R / r) ^ s := mul_le_mul_of_nonneg_right (le_max_left _ _) h3
    _ ≤ max C 0 * (R / r) ^ s' := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

/-- A table that passes the checker bounds every slice of every column of the Takagi graph. -/
theorem graphSliceCount_le_of_cert (c : Cert) (h : c.check = true) (m i n : ℕ) (hi : i < 2 ^ m)
    (y : ℝ) : (graphSliceCount (c.a : ℝ) m i n y : ℝ) ≤ (c.uMax : ℝ) * (c.rho : ℝ) ^ n := by
  obtain ⟨ha, ha1, -⟩ := c.check_facts h
  have ha' : (1 / 2 : ℝ) < (c.a : ℝ) := by
    have : ((1 / 2 : ℚ) : ℝ) < (c.a : ℝ) := by exact_mod_cast ha
    simpa using this
  have ha1' : (c.a : ℝ) < 1 := by exact_mod_cast ha1
  have ha0 : (0 : ℝ) < (c.a : ℝ) := by linarith
  obtain ⟨t, z, ht, hcount⟩ := graphSliceCount_eq_sliceCount ha' ha1' m i n hi y
  rw [hcount]
  have hT : |t| ≤ ((c.tiltMax : ℚ) : ℝ) := by
    have : ((c.tiltMax : ℚ) : ℝ) = 1 / (2 * (c.a : ℝ) - 1) := by
      unfold Cert.tiltMax; push_cast; ring
    rw [this]; exact ht
  exact c.sound h (sliceSystem_sliceCount ha0 ha1') n t z hT

/-- A table that passes the checker bounds the Assouad dimension of the graph of the Takagi
function with the ratio of the table: the dimension is at most `1 + log₂ ρ`, where `ρ` is the rate
of the table. -/
theorem assouadDimLE_of_cert (c : Cert) (h : c.check = true) :
    AssouadDimLE (graphOn (takagi (c.a : ℝ))) (1 + Real.logb 2 (c.rho : ℝ)) := by
  obtain ⟨ha, ha1, hρ⟩ := c.check_facts h
  have ha' : (1 / 2 : ℝ) < (c.a : ℝ) := by
    have : ((1 / 2 : ℚ) : ℝ) < (c.a : ℝ) := by exact_mod_cast ha
    simpa using this
  have ha1' : (c.a : ℝ) < 1 := by exact_mod_cast ha1
  have hρ' : (1 : ℝ) ≤ (c.rho : ℝ) := by exact_mod_cast hρ
  exact assouadDimLE_graph_takagi ha' ha1' (C₀ := (c.uMax : ℝ)) (Nat.cast_nonneg _) hρ'
    (fun m i n hi y => graphSliceCount_le_of_cert c h m i n hi y)

/-- A table that passes the checker bounds the rate of growth of the fattest slice: the limit of
`log (fattestSlice a n) / n`, which exists by `exists_rate_fattestSlice`, is at most `log ρ`. -/
theorem rate_le_of_cert (c : Cert) (h : c.check = true) {L : ℝ}
    (hL : Filter.Tendsto (fun n : ℕ => Real.log (fattestSlice (c.a : ℝ) n) / n) Filter.atTop
      (nhds L)) : L ≤ Real.log (c.rho : ℝ) := by
  obtain ⟨-, -, hρ⟩ := c.check_facts h
  have hρ' : (1 : ℝ) ≤ (c.rho : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (c.rho : ℝ) := by linarith
  refine rate_le_log_of_bound (c.a : ℝ) (C := (c.uMax : ℝ) + 1) (by positivity) hρ0 ?_ hL
  intro m i n hi y
  refine (graphSliceCount_le_of_cert c h m i n hi y).trans ?_
  have : (0 : ℝ) ≤ (c.rho : ℝ) ^ n := by positivity
  nlinarith

/-- The table of `Fractals/CertData.lean` passes the checker. Lean runs the checker as a compiled
program (`native_decide`). -/
theorem takagiCert_check : takagiCert.check = true := by native_decide

/-- The Assouad dimension of the graph of the Takagi function with ratio 7/10 is at most
`1 + log₂ (14882 / 10000)`. -/
theorem assouadDimLE_takagi_seven_tenths_rate :
    AssouadDimLE (graphOn (takagi (7 / 10))) (1 + Real.logb 2 (14882 / 10000)) := by
  have h := assouadDimLE_of_cert takagiCert takagiCert_check
  have ha : ((takagiCert.a : ℚ) : ℝ) = 7 / 10 := by
    simp [takagiCert, Cert.a]
  have hr : ((takagiCert.rho : ℚ) : ℝ) = 14882 / 10000 := by
    simp [takagiCert, Cert.rho]
  rw [ha, hr] at h
  exact h

/-- The Assouad dimension of the graph of the Takagi function with ratio 7/10 is at most 1.58. -/
theorem assouadDimLE_takagi_seven_tenths :
    AssouadDimLE (graphOn (takagi (7 / 10))) (158 / 100) := by
  refine assouadDimLE_takagi_seven_tenths_rate.mono ?_
  have h1 : (14882 / 10000 : ℝ) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (58 : ℕ) := by norm_num
  have h2 : (14882 / 10000 : ℝ) = ((14882 / 10000 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h3 : (2 : ℝ) ^ ((58 : ℝ) / 100) = ((2 : ℝ) ^ (58 : ℕ)) ^ ((1 : ℝ) / 100) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : Real.logb 2 (14882 / 10000) ≤ 58 / 100 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num), h2, h3]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  linarith

end Fractals

open Fractals in
#print axioms exists_rate_fattestSlice
open Fractals in
#print axioms rate_le_of_cert
open Fractals in
#print axioms assouadDimLE_of_cert
open Fractals in
#print axioms assouadDimLE_takagi_seven_tenths
