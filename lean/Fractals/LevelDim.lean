/-
The Hausdorff dimension of a level set of the Takagi function. If column `i` of level `k` is an
exact copy of the whole graph, the copy and its mirror image define a Cantor set on one level
line, and that Cantor set has Hausdorff dimension at least `1 / k`.
-/
import Mathlib
import Fractals.Takagi
import Fractals.Copies
import Fractals.AssouadLower

open Set
open scoped NNReal ENNReal

namespace Fractals

/-! The helper lemmas are in the namespace `Fractals.LevelDim`. -/

namespace LevelDim

/-- The digit in base `2 ^ k` for the binary choice `e`: the mirror column for `0`, the copy for
`1`. -/
def code (k i : ℕ) (hi : i < 2 ^ k) (e : Fin 2) : Fin (2 ^ k) :=
  if e = 0 then ⟨2 ^ k - 1 - i, by have := Nat.one_le_two_pow (n := k); omega⟩ else ⟨i, hi⟩

/-- The point of the Cantor set with the binary address `d`. -/
noncomputable def point (k i : ℕ) (hi : i < 2 ^ k) (d : ℕ → Fin 2) : ℝ :=
  Real.ofDigits (fun n => code k i hi (d n))

/-- The Cantor set: all points with a binary address. -/
def cantor (k i : ℕ) (hi : i < 2 ^ k) : Set ℝ := range (point k i hi)

/-- The address of a point of the Cantor set. -/
noncomputable def address (k i : ℕ) (hi : i < 2 ^ k) : ℝ → (ℕ → Fin 2) :=
  Function.invFun (point k i hi)

/-- The address of a point, read as a binary number. -/
noncomputable def reading (k i : ℕ) (hi : i < 2 ^ k) (x : ℝ) : ℝ :=
  Real.ofDigits (address k i hi x)

variable {k i : ℕ} {hi : i < 2 ^ k}

theorem point_mem_Icc (d : ℕ → Fin 2) : point k i hi d ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

theorem code_zero : ((code k i hi 0 : Fin (2 ^ k)) : ℕ) = 2 ^ k - 1 - i := by
  simp [code]

theorem code_one : ((code k i hi 1 : Fin (2 ^ k)) : ℕ) = i := by
  simp [code]

/-- Split a number in base `b` at place `n`. -/
theorem ofDigits_split {b : ℕ} (f : ℕ → Fin b) (n : ℕ) :
    Real.ofDigits f = ∑ j ∈ Finset.range n, Real.ofDigitsTerm f j +
      ((b : ℝ) ^ (n + 1))⁻¹ * (((f n : ℕ) : ℝ) + Real.ofDigits (fun j => f (j + (n + 1)))) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits f (n + 1), Finset.sum_range_succ]
  simp only [Real.ofDigitsTerm]
  ring

theorem two_le_abs_code_sub (hsep : i + 2 ≤ 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 2 ≤ i)
    {e e' : Fin 2} (h : e ≠ e') :
    (2 : ℝ) ≤ |((code k i hi e : ℕ) : ℝ) - ((code k i hi e' : ℕ) : ℝ)| := by
  have hs : (i : ℝ) + 2 ≤ ((2 ^ k - 1 - i : ℕ) : ℝ) ∨ ((2 ^ k - 1 - i : ℕ) : ℝ) + 2 ≤ i := by
    rcases hsep with hs | hs
    · left
      exact_mod_cast hs
    · right
      exact_mod_cast hs
  have he : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases he e with rfl | rfl <;> rcases he e' with rfl | rfl
  · exact absurd rfl h
  · rw [code_zero, code_one, le_abs]
    rcases hs with hs | hs
    · left
      linarith
    · right
      linarith
  · rw [code_zero, code_one, le_abs]
    rcases hs with hs | hs
    · right
      linarith
    · left
      linarith
  · exact absurd rfl h

/-- The first digit and the rest. -/
theorem point_eq_shift (d : ℕ → Fin 2) :
    point k i hi d =
      (((code k i hi (d 0) : ℕ) : ℝ) + point k i hi (fun n => d (n + 1))) / 2 ^ k := by
  unfold point
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, zero_add, pow_one, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

/-- Every point of the Cantor set lies on the level line of the copy. -/
theorem takagi_point {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hk : 0 < k) (h : IsCopy a k i c)
    (d : ℕ → Fin 2) :
    takagi a (point k i hi d) = c / (1 - a ^ k) := by
  have hak : a ^ k < 1 := pow_lt_one₀ ha0 ha1 hk.ne'
  have hak0 : 0 ≤ a ^ k := pow_nonneg ha0 k
  have hne : 1 - a ^ k ≠ 0 := (sub_pos.mpr hak).ne'
  obtain ⟨y, hy⟩ : ∃ y, y = c / (1 - a ^ k) := ⟨_, rfl⟩
  rw [← hy]
  have h1 : y * (1 - a ^ k) = c := by
    rw [hy]
    exact div_mul_cancel₀ c hne
  have hfix : c + a ^ k * y = y := by linear_combination -h1
  have hstep : ∀ d : ℕ → Fin 2, takagi a (point k i hi d) - y =
      a ^ k * (takagi a (point k i hi (fun n => d (n + 1))) - y) := by
    intro d
    have hu := point_mem_Icc (k := k) (i := i) (hi := hi) (fun n => d (n + 1))
    have hT : takagi a (point k i hi d) =
        c + a ^ k * takagi a (point k i hi (fun n => d (n + 1))) := by
      rw [point_eq_shift d]
      by_cases h0 : d 0 = 0
      · have hc : ((code k i hi (d 0) : ℕ)) = 2 ^ k - 1 - i := by
          rw [h0]
          exact code_zero
        rw [hc]
        exact (h.mirror hi) _ hu
      · have h1' : d 0 = 1 := by
          have he : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
          exact (he (d 0)).resolve_left h0
        have hc : ((code k i hi (d 0) : ℕ)) = i := by
          rw [h1']
          exact code_one
        rw [hc]
        exact h _ hu
    rw [hT]
    linear_combination hfix
  obtain ⟨B, hB⟩ : ∃ B, B = 1 / (2 * (1 - a)) + |y| := ⟨_, rfl⟩
  have hbound : ∀ n : ℕ, ∀ d : ℕ → Fin 2,
      |takagi a (point k i hi d) - y| ≤ (a ^ k) ^ n * B := by
    intro n
    induction n with
    | zero =>
      intro d
      have h1 := takagi_nonneg ha0 ha1 (point k i hi d)
      have h2 := takagi_le ha0 ha1 (point k i hi d)
      rw [pow_zero, one_mul, hB]
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
      · linarith [le_abs_self y, neg_abs_le y]
      · linarith [le_abs_self y, neg_abs_le y]
    | succ n ih =>
      intro d
      rw [hstep d, abs_mul, abs_of_nonneg hak0, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih _) hak0
  have ht : Filter.Tendsto (fun n : ℕ => (a ^ k) ^ n * B) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hak0 hak).mul_const B
    rwa [zero_mul] at this
  have h0 : |takagi a (point k i hi d) - y| ≤ 0 := ge_of_tendsto' ht (fun n => hbound n d)
  have := abs_nonpos_iff.mp h0
  linarith

/-- Two addresses that first differ at place `n` give points at least `2 ^ (-k (n + 1))` apart,
when the copy and its mirror image are not neighbours. -/
theorem le_abs_point_sub (hsep : i + 2 ≤ 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 2 ≤ i)
    {d d' : ℕ → Fin 2} {n : ℕ} (hagree : ∀ j < n, d j = d' j) (hne : d n ≠ d' n) :
    (((2 : ℝ) ^ k) ^ (n + 1))⁻¹ ≤ |point k i hi d - point k i hi d'| := by
  have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_num
  have ef := ofDigits_split (fun j => code k i hi (d j)) n
  have eg := ofDigits_split (fun j => code k i hi (d' j)) n
  rw [hcast] at ef eg
  have hsum : ∑ j ∈ Finset.range n, Real.ofDigitsTerm (fun j => code k i hi (d j)) j =
      ∑ j ∈ Finset.range n, Real.ofDigitsTerm (fun j => code k i hi (d' j)) j :=
    Finset.sum_congr rfl fun j hj => by
      simp only [Real.ofDigitsTerm, hagree j (Finset.mem_range.mp hj)]
  have hP : point k i hi d - point k i hi d' = (((2 : ℝ) ^ k) ^ (n + 1))⁻¹ *
      ((((code k i hi (d n) : ℕ) : ℝ) - ((code k i hi (d' n) : ℕ) : ℝ)) +
       (Real.ofDigits (fun j => code k i hi (d (j + (n + 1)))) -
        Real.ofDigits (fun j => code k i hi (d' (j + (n + 1)))))) := by
    unfold point
    rw [ef, eg, hsum]
    ring
  have hq : (0 : ℝ) < (((2 : ℝ) ^ k) ^ (n + 1))⁻¹ := by positivity
  have hX := two_le_abs_code_sub (hi := hi) hsep hne
  have t1 := Real.ofDigits_nonneg (fun j => code k i hi (d (j + (n + 1))))
  have t2 := Real.ofDigits_le_one (fun j => code k i hi (d (j + (n + 1))))
  have t3 := Real.ofDigits_nonneg (fun j => code k i hi (d' (j + (n + 1))))
  have t4 := Real.ofDigits_le_one (fun j => code k i hi (d' (j + (n + 1))))
  rw [hP, abs_mul, abs_of_pos hq]
  refine le_mul_of_one_le_right hq.le ?_
  rw [le_abs]
  rcases le_abs.mp hX with h | h
  · left
    linarith
  · right
    linarith

theorem point_injective (hsep : i + 2 ≤ 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 2 ≤ i) :
    Function.Injective (point k i hi) := by
  classical
  intro d d' heq
  by_contra hne
  have hex : ∃ n, d n ≠ d' n := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have h1 := le_abs_point_sub (hi := hi) hsep (n := Nat.find hex)
    (fun j hj => by
      by_contra h
      exact Nat.find_min hex hj h) (Nat.find_spec hex)
  rw [heq, sub_self, abs_zero] at h1
  have : (0 : ℝ) < (((2 : ℝ) ^ k) ^ (Nat.find hex + 1))⁻¹ := by positivity
  linarith

theorem address_point (hsep : i + 2 ≤ 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 2 ≤ i)
    (d : ℕ → Fin 2) : address k i hi (point k i hi d) = d :=
  Function.leftInverse_invFun (point_injective hsep) d

theorem reading_point (hsep : i + 2 ≤ 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 2 ≤ i)
    (d : ℕ → Fin 2) : reading k i hi (point k i hi d) = Real.ofDigits d := by
  unfold reading
  rw [address_point hsep]

/-- Reading the address as a binary number is Hölder with exponent `1 / k` on the Cantor set. -/
theorem holderOnWith_reading (hk : 0 < k)
    (hsep : i + 2 ≤ 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 2 ≤ i) :
    HolderOnWith 2 ((k : ℝ≥0)⁻¹) (reading k i hi) (cantor k i hi) := by
  classical
  intro x hx y hy
  obtain ⟨d, rfl⟩ := hx
  obtain ⟨d', rfl⟩ := hy
  have hexp : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by simp
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [reading_point hsep, reading_point hsep, edist_dist, edist_dist, Real.dist_eq,
    Real.dist_eq, hexp,
    ENNReal.ofReal_rpow_of_nonneg (p := (k : ℝ)⁻¹) (abs_nonneg _) (by positivity), h2,
    ← ENNReal.ofReal_mul (p := 2) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hdd : d = d'
  · subst hdd
    rw [sub_self, abs_zero]
    positivity
  · have hex : ∃ n, d n ≠ d' n := by
      by_contra h
      push Not at h
      exact hdd (funext h)
    have hagree : ∀ j < Nat.find hex, d j = d' j := fun j hj => by
      by_contra h
      exact Nat.find_min hex hj h
    have h1 := Real.abs_ofDigits_sub_ofDigits_le hagree
    have h3 := le_abs_point_sub (hi := hi) hsep hagree (Nat.find_spec hex)
    have hkey : ((2 : ℝ) ^ (Nat.find hex + 1))⁻¹ ≤
        |point k i hi d - point k i hi d'| ^ (k : ℝ)⁻¹ := by
      have e : (((2 : ℝ) ^ k) ^ (Nat.find hex + 1))⁻¹ =
          (((2 : ℝ) ^ (Nat.find hex + 1))⁻¹) ^ k := by
        rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
      rw [e] at h3
      calc ((2 : ℝ) ^ (Nat.find hex + 1))⁻¹
          = ((((2 : ℝ) ^ (Nat.find hex + 1))⁻¹) ^ k) ^ (k : ℝ)⁻¹ := by
            rw [Real.pow_rpow_inv_natCast (by positivity) hk.ne']
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by positivity)
    have h1' : |Real.ofDigits d - Real.ofDigits d'| ≤ ((2 : ℝ) ^ Nat.find hex)⁻¹ := by
      simpa using h1
    calc _ ≤ ((2 : ℝ) ^ Nat.find hex)⁻¹ := h1'
      _ = 2 * ((2 : ℝ) ^ (Nat.find hex + 1))⁻¹ := by
        rw [pow_succ, mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hkey (by norm_num)

/-- The readings fill the unit interval. -/
theorem Icc_subset_image_reading (hsep : i + 2 ≤ 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 2 ≤ i) :
    Icc (0 : ℝ) 1 ⊆ reading k i hi '' cantor k i hi := by
  intro y hy
  obtain ⟨e, -, he⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) hy
  exact ⟨point k i hi e, ⟨e, rfl⟩, by rw [reading_point hsep]; exact he⟩

theorem dimH_cantor (hk : 0 < k) (hsep : i + 2 ≤ 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 2 ≤ i) :
    ((k : ℝ≥0∞))⁻¹ ≤ dimH (cantor k i hi) := by
  have hI : dimH (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · rw [interior_Icc]
      exact ⟨1 / 2, by norm_num, by norm_num⟩
  have hk0 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  have hr : (0 : ℝ≥0) < (k : ℝ≥0)⁻¹ := inv_pos.mpr (pos_iff_ne_zero.mpr hk0)
  have h1 := (holderOnWith_reading (hi := hi) hk hsep).dimH_image_le hr
  have h2 := dimH_mono (Icc_subset_image_reading (hi := hi) hsep)
  rw [hI] at h2
  have h3 := h2.trans h1
  rw [ENNReal.coe_inv hk0, ENNReal.coe_natCast,
    ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp [hk.ne'])), one_mul] at h3
  exact h3

theorem cantor_subset_levelSet {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hk : 0 < k)
    (h : IsCopy a k i c) :
    cantor k i hi ⊆ {x ∈ Icc (0 : ℝ) 1 | takagi a x = c / (1 - a ^ k)} := by
  rintro _ ⟨d, rfl⟩
  exact ⟨point_mem_Icc d, takagi_point ha0 ha1 hk h d⟩

end LevelDim

/-- If column `i` of level `k` is an exact copy, and the copy and its mirror image are not
neighbours, then the level set of the Takagi function at the height of the copy has Hausdorff
dimension at least `1 / k`. -/
theorem le_dimH_levelSet_of_isCopy {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {k i : ℕ} (hk : 0 < k)
    (hi : i < 2 ^ k) (hsep : i + 2 ≤ 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 2 ≤ i)
    (h : IsCopy a k i c) :
    ((k : ℝ≥0∞))⁻¹ ≤ dimH {x ∈ Icc (0 : ℝ) 1 | takagi a x = c / (1 - a ^ k)} :=
  (LevelDim.dimH_cantor (hi := hi) hk hsep).trans
    (dimH_mono (LevelDim.cantor_subset_levelSet ha0 ha1 hk h))

/-- There is a ratio `a` between 0.54 and 0.545 for which the Takagi graph has upper box dimension
`d` below `8 / 7`, and one horizontal slice of the graph has Hausdorff dimension at least `1 / 7`,
more than `d - 1`. -/
theorem exists_takagi_fat_levelSet :
    ∃ a : ℝ, 27 / 50 < a ∧ a < 109 / 200 ∧
      ∃ d : ℝ, d < 8 / 7 ∧ BoxDimLE (graphOn (takagi a)) d ∧
        ∃ y : ℝ, ENNReal.ofReal (d - 1) < dimH {x ∈ Icc (0 : ℝ) 1 | takagi a x = y} := by
  obtain ⟨a, ha1, ha2, hroot⟩ := exists_ratio_seven
  have ha : 1 / 2 < a := by linarith
  have ha' : a < 1 := by linarith
  have ha0 : 0 < a := by linarith
  have hd : 2 + Real.logb 2 a < 8 / 7 := by
    -- `a ^ 7 < 2 ^ (-6)`, so `log₂ a < -6 / 7`.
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
  obtain ⟨c, hc⟩ := isCopy_seven ha0 ha' hroot
  refine ⟨a, ha1, ha2, 2 + Real.logb 2 a, hd, boxDimLE_graph_takagi ha ha',
    c / (1 - a ^ 7), ?_⟩
  have hdim := le_dimH_levelSet_of_isCopy ha0.le ha' (k := 7) (i := 120) (by norm_num)
    (by norm_num) (Or.inr (by norm_num)) hc
  refine lt_of_lt_of_le ?_ hdim
  have h7 : (((7 : ℕ) : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / 7) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [h7, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  linarith

end Fractals
