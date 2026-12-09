/-
The construction of a compact countable set with a given pointwise spectrum at the point `0`.

The set is the point `0` together with finite cubic grids ("gadgets") in the dyadic shells
`2 ^ (-m) / 2 ≤ ‖y‖ < 2 ^ (-m)`. A gadget has an index `k` and a level `m`. Two sequences
`a b : ℕ → ℝ` give the parameters: the gadget `(k, m)` has the spacing `2 ^ (-m / a k)` and the
side `2 ^ (-m / b k) / 4`. A relation `S k m` says which gadgets are present.

The first part of the file has the facts for general `a`, `b` and `S`: the shell bound, the
compactness, the countability, a lower bound and an upper bound for the two-scale count. The
second part chooses `b` from a function `h` and proves the limit of the exponent.
-/
import Fractals.Pointwise.Grid

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-! ### Facts about real numbers -/

section Numbers

/-- If `x ≤ 2 ^ w` and `d w ≤ E` then `x ^ d ≤ 2 ^ E`. -/
private theorem pow_le_two_rpow {x w E : ℝ} (d : ℕ) (hx : 0 ≤ x) (hxw : x ≤ (2 : ℝ) ^ w)
    (hE : (d : ℝ) * w ≤ E) : x ^ d ≤ (2 : ℝ) ^ E := by
  calc x ^ d ≤ ((2 : ℝ) ^ w) ^ d := pow_le_pow_left₀ hx hxw d
    _ = (2 : ℝ) ^ (w * d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ E :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [mul_comm w (d : ℝ)])

/-- The exponent estimate for a gadget that is covered by balls of a radius between its spacing
and its side. -/
private theorem exponent_case_side {A B θ u m : ℝ} (hA : 0 < A) (hAB : A < B) (hθ : 0 < θ)
    (hu1 : 1 ≤ u) (hu2 : 2 / θ ≤ u) (h3 : A * u ≤ m) (hm1 : θ * u - 1 ≤ m)
    (hρ : m / B + 2 < u) :
    u - m / B ≤ u * (1 - max A θ / B) + 2 / θ ∨ u - m / B ≤ 2 / θ := by
  have hB : 0 < B := hA.trans hAB
  have hu0 : 0 < u := by linarith
  have hθu : 2 ≤ u * θ := (div_le_iff₀ hθ).mp hu2
  have h1θ : 0 < 1 / θ := by positivity
  have e2 : 2 / θ = 1 / θ + 1 / θ := by ring
  rcases le_or_gt (max A θ) B with hμ | hμ
  · left
    have hθB : θ ≤ B := (le_max_right A θ).trans hμ
    have h1 : max A θ * u - 1 ≤ m := by
      rcases le_total A θ with h | h
      · rw [max_eq_right h]
        exact hm1
      · rw [max_eq_left h]
        linarith
    have h2 : 1 / B ≤ 1 / θ := one_div_le_one_div_of_le hθ hθB
    have h4 : (max A θ * u - 1) / B ≤ m / B := div_le_div_of_nonneg_right h1 hB.le
    have h5 : u * (1 - max A θ / B) = u - (max A θ * u - 1) / B - 1 / B := by
      field_simp
      ring
    linarith
  · right
    have hθB : B < θ := by
      by_contra hcon
      exact absurd (max_le hAB.le (not_lt.mp hcon)) (not_le.mpr hμ)
    have h0 : m < (u - 2) * B := (div_lt_iff₀ hB).mp (by linarith)
    have h4 : θ / 2 < B := by nlinarith
    have h5 : u - m / B = (u * B - m) / B := by
      field_simp
    have h6 : (u * B - m) / B < 1 / B :=
      div_lt_div_of_pos_right (by nlinarith [mul_lt_mul_of_pos_left hθB hu0]) hB
    have h7 : 1 / B < 2 / θ := by
      rw [div_lt_div_iff₀ hB hθ]
      linarith
    linarith

/-- The exponent estimate for a gadget that is covered by balls of a radius below its
spacing. -/
private theorem exponent_case_count {A B θ u m : ℝ} (hA : 0 < A) (hAB : A < B) (hθ : 0 < θ)
    (hu1 : 1 ≤ u) (hu2 : 2 / θ ≤ u) (h3 : m < A * u) (hm1 : θ * u - 1 ≤ m) :
    m * (1 / A - 1 / B) ≤ u * (1 - max A θ / B) + 2 / θ ∨ m * (1 / A - 1 / B) ≤ 2 / θ := by
  have hB : 0 < B := hA.trans hAB
  have hu0 : 0 < u := by linarith
  have hθu : 2 ≤ u * θ := (div_le_iff₀ hθ).mp hu2
  have h1θ : 0 < 1 / θ := by positivity
  have e2 : 2 / θ = 1 / θ + 1 / θ := by ring
  have hc : 0 < 1 / A - 1 / B := sub_pos.mpr (one_div_lt_one_div_of_lt hA hAB)
  have h0 : m * (1 / A - 1 / B) ≤ u * (1 - A / B) := by
    have h : m * (1 / A - 1 / B) ≤ (A * u) * (1 / A - 1 / B) :=
      mul_le_mul_of_nonneg_right h3.le hc.le
    have h' : (A * u) * (1 / A - 1 / B) = u * (1 - A / B) := by
      field_simp
    linarith
  rcases le_total θ A with h | h
  · left
    rw [max_eq_left h]
    linarith
  · have h1 : u * (θ - A) < 1 := by nlinarith
    rcases le_or_gt θ B with hθB | hθB
    · left
      rw [max_eq_right h]
      have h2 : u * (1 - A / B) = u * (1 - θ / B) + u * (θ - A) / B := by
        field_simp
        ring
      have h4 : u * (θ - A) / B ≤ 1 / B := div_le_div_of_nonneg_right h1.le hB.le
      have h5 : 1 / B ≤ 1 / θ := one_div_le_one_div_of_le hθ hθB
      linarith
    · right
      have h4 : θ / 2 < A := by nlinarith
      have h5 : u * (1 - A / B) = u * (B - A) / B := by
        field_simp
      have h6 : u * (B - A) / B < 1 / B :=
        div_lt_div_of_pos_right (by nlinarith [mul_lt_mul_of_pos_left hθB hu0]) hB
      have h7 : 1 / B < 2 / θ := by
        rw [div_lt_div_iff₀ hB hθ]
        linarith
      linarith

/-- The error term of the upper bound tends to `0`. -/
private theorem tendsto_const_add_logb_div (C : ℝ) :
    Tendsto (fun u : ℝ => (C + 2 * Real.logb 2 u) / u) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => C / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 : Tendsto (fun u : ℝ => C / u + 2 / Real.log 2 * (Real.log u / u)) atTop
      (𝓝 (0 + 2 / Real.log 2 * 0)) := h1.add (h2.const_mul _)
  have e : (fun u : ℝ => (C + 2 * Real.logb 2 u) / u) =
      fun u => C / u + 2 / Real.log 2 * (Real.log u / u) := by
    funext u
    unfold Real.logb
    ring
  rw [e]
  simpa using h3

end Numbers

/-! ### The definitions -/

noncomputable section Defs

/-- The index `k` is active: `0 < a k < b k ≤ 1`. Only active indices have gadgets. -/
def GadgetActive (a b : ℕ → ℝ) (k : ℕ) : Prop := 0 < a k ∧ a k < b k ∧ b k ≤ 1

/-- The number `1 / a k - 1 / b k`. The quotient of the side and the spacing of the gadget
`(k, m)` is `2 ^ (m * gadgetGap a b k) / 4`. -/
def gadgetGap (a b : ℕ → ℝ) (k : ℕ) : ℝ := 1 / a k - 1 / b k

/-- The first level `m` at which the index `k` has a gadget. -/
def gadgetLevel (a b : ℕ → ℝ) (k : ℕ) : ℕ := max k ⌈3 / gadgetGap a b k⌉₊

/-- The side of the gadget `(k, m)`: `2 ^ (-m / b k) / 4`. -/
def gadgetSide (b : ℕ → ℝ) (m k : ℕ) : ℝ := (2 : ℝ) ^ (-((m : ℝ) / b k)) / 4

/-- The spacing of the gadget `(k, m)`: `2 ^ (-m / a k)`. -/
def gadgetStep (a : ℕ → ℝ) (m k : ℕ) : ℝ := (2 : ℝ) ^ (-((m : ℝ) / a k))

/-- The number of points of the gadget `(k, m)` on each axis. -/
def gadgetCount (a b : ℕ → ℝ) (m k : ℕ) : ℕ := ⌊gadgetSide b m k / gadgetStep a m k⌋₊ + 1

/-- The corner of the gadgets of the level `m`: the point `(2 ^ (-m) / 2, 0, …, 0)`. -/
def gadgetAnchor (d : ℕ) [NeZero d] (m : ℕ) : Fin d → ℝ :=
  Pi.single 0 ((2 : ℝ) ^ (-(m : ℝ)) / 2)

/-- The gadget `(k, m)`: a cubic grid in the shell `2 ^ (-m) / 2 ≤ ‖y‖ < 2 ^ (-m)`. -/
def gadget (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (m k : ℕ) : Set (Fin d → ℝ) :=
  grid (gadgetAnchor d m) (gadgetStep a m k) (gadgetCount a b m k)

/-- The set: the point `0` and the gadgets `(k, m)` for the active indices `k` and the levels
`m ≥ gadgetLevel a b k` with `S k m`. -/
def gadgetSet (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (S : ℕ → ℕ → Prop) : Set (Fin d → ℝ) :=
  {0} ∪ {y | ∃ k m, GadgetActive a b k ∧ gadgetLevel a b k ≤ m ∧ S k m ∧ y ∈ gadget d a b m k}

/-- The profile of the index `k`: the exponent that the gadgets of the index `k` give to the
two-scale count at the parameter `θ`. -/
def gadgetProfile (d : ℕ) (a b : ℕ → ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  max 0 ((d : ℝ) * (1 - max (a k) θ / b k))

/-- The choice of `b` from a function `h`: `b k = d a k / (d - h (a k))`. -/
def gadgetB (d : ℕ) (h : ℝ → ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ := (d : ℝ) * a k / ((d : ℝ) - h (a k))

end Defs

/-! ### The parameters of one gadget -/

section Parameters

variable {a b : ℕ → ℝ} {k m : ℕ}

theorem GadgetActive.b_pos (hk : GadgetActive a b k) : 0 < b k := hk.1.trans hk.2.1

theorem gadgetGap_pos (hk : GadgetActive a b k) : 0 < gadgetGap a b k :=
  sub_pos.mpr (one_div_lt_one_div_of_lt hk.1 hk.2.1)

theorem le_gadgetLevel (a b : ℕ → ℝ) (k : ℕ) : k ≤ gadgetLevel a b k := le_max_left _ _

/-- From the first level on, `m * gadgetGap a b k ≥ 3`. -/
theorem three_le_mul_gadgetGap (hk : GadgetActive a b k) (hm : gadgetLevel a b k ≤ m) :
    3 ≤ (m : ℝ) * gadgetGap a b k := by
  have hc := gadgetGap_pos hk
  have h1 : 3 / gadgetGap a b k ≤ (⌈3 / gadgetGap a b k⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈3 / gadgetGap a b k⌉₊ : ℝ) ≤ m := by
    exact_mod_cast (le_max_right _ _).trans hm
  exact (div_le_iff₀ hc).mp (h1.trans h2)

theorem gadgetSide_pos (b : ℕ → ℝ) (m k : ℕ) : 0 < gadgetSide b m k := by
  unfold gadgetSide
  positivity

theorem gadgetStep_pos (a : ℕ → ℝ) (m k : ℕ) : 0 < gadgetStep a m k := by
  unfold gadgetStep
  positivity

/-- The quotient of the side and the spacing. -/
theorem gadgetSide_div_gadgetStep (a b : ℕ → ℝ) (m k : ℕ) :
    gadgetSide b m k / gadgetStep a m k = (2 : ℝ) ^ ((m : ℝ) * gadgetGap a b k) / 4 := by
  unfold gadgetSide gadgetStep gadgetGap
  rw [div_right_comm, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

/-- The quotient of the side and a radius `2 ^ (-u)`. -/
theorem gadgetSide_div_rpow (b : ℕ → ℝ) (m k : ℕ) (u : ℝ) :
    gadgetSide b m k / (2 : ℝ) ^ (-u) = (2 : ℝ) ^ (u - (m : ℝ) / b k) / 4 := by
  unfold gadgetSide
  rw [div_right_comm, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

theorem two_le_gadgetSide_div_gadgetStep (hk : GadgetActive a b k)
    (hm : gadgetLevel a b k ≤ m) : 2 ≤ gadgetSide b m k / gadgetStep a m k := by
  rw [gadgetSide_div_gadgetStep]
  have h3 := three_le_mul_gadgetGap hk hm
  have h8 : (2 : ℝ) ^ (3 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * gadgetGap a b k) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  have e : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  linarith

/-- The side of the grid, `(n - 1) s`, is at most the number `gadgetSide`. -/
theorem gadgetCount_sub_one_mul_le (a b : ℕ → ℝ) (m k : ℕ) :
    ((gadgetCount a b m k : ℝ) - 1) * gadgetStep a m k ≤ gadgetSide b m k := by
  have hs := gadgetStep_pos a m k
  have h0 : 0 ≤ gadgetSide b m k / gadgetStep a m k := (div_pos (gadgetSide_pos b m k) hs).le
  have h1 : (⌊gadgetSide b m k / gadgetStep a m k⌋₊ : ℝ) ≤ gadgetSide b m k / gadgetStep a m k :=
    Nat.floor_le h0
  rw [le_div_iff₀ hs] at h1
  unfold gadgetCount
  push_cast
  linarith

theorem gadgetSide_lt_gadgetCount_mul (a b : ℕ → ℝ) (m k : ℕ) :
    gadgetSide b m k < gadgetCount a b m k * gadgetStep a m k := by
  have hs := gadgetStep_pos a m k
  have h1 : gadgetSide b m k / gadgetStep a m k <
      ⌊gadgetSide b m k / gadgetStep a m k⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hs] at h1
  unfold gadgetCount
  push_cast
  linarith

/-- From the first level on, the number of points on an axis is at most
`2 ^ (m * gadgetGap a b k) / 2`. -/
theorem gadgetCount_le (hk : GadgetActive a b k) (hm : gadgetLevel a b k ≤ m) :
    (gadgetCount a b m k : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * gadgetGap a b k) / 2 := by
  have h2 := two_le_gadgetSide_div_gadgetStep hk hm
  have h1 : (⌊gadgetSide b m k / gadgetStep a m k⌋₊ : ℝ) ≤ gadgetSide b m k / gadgetStep a m k :=
    Nat.floor_le (by linarith)
  have h3 := gadgetSide_div_gadgetStep a b m k
  unfold gadgetCount
  push_cast
  linarith

/-- The side is at most a quarter of `2 ^ (-m)`. -/
theorem gadgetSide_le (hk : GadgetActive a b k) (m : ℕ) :
    gadgetSide b m k ≤ (2 : ℝ) ^ (-(m : ℝ)) / 4 := by
  have hb := hk.b_pos
  have h1 : (m : ℝ) ≤ (m : ℝ) / b k := by
    rw [le_div_iff₀ hb]
    exact mul_le_of_le_one_right (Nat.cast_nonneg m) hk.2.2
  have h2 : (2 : ℝ) ^ (-((m : ℝ) / b k)) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  unfold gadgetSide
  linarith

theorem gadgetProfile_nonneg (d : ℕ) (a b : ℕ → ℝ) (k : ℕ) (θ : ℝ) :
    0 ≤ gadgetProfile d a b k θ := le_max_left _ _

/-- The step from an estimate of an exponent `w` to the estimate with the profile. -/
private theorem profile_exponent_le (d : ℕ) {θ u w : ℝ} (hu : 0 ≤ u)
    (hw : w ≤ u * (1 - max (a k) θ / b k) + 2 / θ ∨ w ≤ 2 / θ) :
    (d : ℝ) * w ≤ 2 * (d : ℝ) / θ + u * gadgetProfile d a b k θ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have e : 2 * (d : ℝ) / θ = d * (2 / θ) := by ring
  rcases hw with hw | hw
  · have h1 : (d : ℝ) * (1 - max (a k) θ / b k) ≤ gadgetProfile d a b k θ := le_max_right _ _
    have h2 : (d : ℝ) * w ≤ d * (u * (1 - max (a k) θ / b k) + 2 / θ) :=
      mul_le_mul_of_nonneg_left hw hd
    have h3 : u * ((d : ℝ) * (1 - max (a k) θ / b k)) ≤ u * gadgetProfile d a b k θ :=
      mul_le_mul_of_nonneg_left h1 hu
    have h4 : (d : ℝ) * (u * (1 - max (a k) θ / b k) + 2 / θ) =
        u * ((d : ℝ) * (1 - max (a k) θ / b k)) + d * (2 / θ) := by ring
    rw [e]
    linarith
  · have h1 : 0 ≤ u * gadgetProfile d a b k θ := mul_nonneg hu (gadgetProfile_nonneg d a b k θ)
    have h2 : (d : ℝ) * w ≤ d * (2 / θ) := mul_le_mul_of_nonneg_left hw hd
    rw [e]
    linarith

end Parameters

/-! ### One gadget -/

section Gadget

variable {d : ℕ} [NeZero d] {a b : ℕ → ℝ} {S : ℕ → ℕ → Prop} {k m : ℕ}

theorem gadgetAnchor_zero (d : ℕ) [NeZero d] (m : ℕ) :
    gadgetAnchor d m 0 = (2 : ℝ) ^ (-(m : ℝ)) / 2 := by
  simp [gadgetAnchor]

theorem gadgetAnchor_nonneg (d : ℕ) [NeZero d] (m : ℕ) (i : Fin d) : 0 ≤ gadgetAnchor d m i := by
  unfold gadgetAnchor
  rw [Pi.single_apply]
  split_ifs <;> positivity

theorem gadgetAnchor_le (d : ℕ) [NeZero d] (m : ℕ) (i : Fin d) :
    gadgetAnchor d m i ≤ (2 : ℝ) ^ (-(m : ℝ)) / 2 := by
  unfold gadgetAnchor
  rw [Pi.single_apply]
  split_ifs
  · exact le_rfl
  · positivity

/-- A gadget is a finite set. -/
theorem gadget_finite (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (m k : ℕ) : (gadget d a b m k).Finite :=
  grid_finite _ _ _

/-- The coordinates of a point of a gadget are between `0` and `(3/4) 2 ^ (-m)`. -/
theorem gadget_coord (hk : GadgetActive a b k) {y : Fin d → ℝ} (hy : y ∈ gadget d a b m k)
    (i : Fin d) : 0 ≤ y i ∧ y i ≤ 3 / 4 * (2 : ℝ) ^ (-(m : ℝ)) := by
  have h := grid_coord (gadgetStep_pos a m k).le (gadgetCount_sub_one_mul_le a b m k) hy i
  have h1 := gadgetAnchor_nonneg d m i
  have h2 := gadgetAnchor_le d m i
  have h3 := gadgetSide_le hk m
  constructor <;> linarith [h.1, h.2]

/-- The shell bound from below: a point of the gadget `(k, m)` has norm at least
`2 ^ (-m) / 2`. -/
theorem gadget_le_norm {y : Fin d → ℝ} (hy : y ∈ gadget d a b m k) :
    (2 : ℝ) ^ (-(m : ℝ)) / 2 ≤ ‖y‖ := by
  have h := grid_coord (gadgetStep_pos a m k).le (gadgetCount_sub_one_mul_le a b m k) hy 0
  rw [gadgetAnchor_zero] at h
  have h1 : ‖y 0‖ ≤ ‖y‖ := norm_le_pi_norm y 0
  rw [Real.norm_eq_abs] at h1
  have h2 : y 0 ≤ |y 0| := le_abs_self _
  linarith [h.1]

/-- The shell bound from above: a point of the gadget `(k, m)` has norm at most
`(3/4) 2 ^ (-m)`. -/
theorem gadget_norm_le (hk : GadgetActive a b k) {y : Fin d → ℝ} (hy : y ∈ gadget d a b m k) :
    ‖y‖ ≤ 3 / 4 * (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h := gadget_coord hk hy i
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem gadget_norm_lt (hk : GadgetActive a b k) {y : Fin d → ℝ} (hy : y ∈ gadget d a b m k) :
    ‖y‖ < (2 : ℝ) ^ (-(m : ℝ)) := by
  have h1 := gadget_norm_le hk hy
  have h2 : 0 < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
  linarith

/-- A gadget lies in the ball about its corner with radius `gadgetSide`. -/
theorem gadget_subset_closedBall (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (m k : ℕ) :
    gadget d a b m k ⊆ closedBall (gadgetAnchor d m) (gadgetSide b m k) :=
  grid_subset_closedBall (gadgetStep_pos a m k).le (gadgetSide_pos b m k).le
    (gadgetCount_sub_one_mul_le a b m k)

/-- The cover of a gadget by balls of a radius below its side. -/
theorem gadget_coveredBy_side (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (m k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    CoveredBy (gadget d a b m k) ρ ((⌊gadgetSide b m k / ρ⌋₊ + 1) ^ d) :=
  (closedBall_coveredBy _ hρ (gadgetSide_pos b m k).le).subset (gadget_subset_closedBall d a b m k)

/-- The cover of a gadget by one ball about each of its points. -/
theorem gadget_coveredBy_count (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (m k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    CoveredBy (gadget d a b m k) ρ (gadgetCount a b m k ^ d) :=
  grid_coveredBy_card _ _ _ hρ

/-- The lower bound for one gadget: if the radius `ρ` is at least the spacing, then every cover
of the gadget by balls of radius `ρ` has at least `(gadgetSide / (3 ρ)) ^ d` balls. -/
theorem gadget_card_le_of_cover {ρ : ℝ} (hρ : gadgetStep a m k ≤ ρ) {F : Finset (Fin d → ℝ)}
    (hF : gadget d a b m k ⊆ ⋃ q ∈ F, closedBall q ρ) :
    (gadgetSide b m k / (3 * ρ)) ^ d ≤ F.card := by
  have hs := gadgetStep_pos a m k
  have hρ0 : 0 < ρ := hs.trans_le hρ
  have h1 := grid_card_le_of_cover hs hρ hF
  have h2 := gadgetSide_lt_gadgetCount_mul a b m k
  have h3 : gadgetSide b m k / (3 * ρ) ≤ gadgetCount a b m k * gadgetStep a m k / (3 * ρ) :=
    div_le_div_of_nonneg_right h2.le (by positivity)
  exact (pow_le_pow_left₀ (div_nonneg (gadgetSide_pos b m k).le (by positivity)) h3 d).trans h1

/-- The cover of one gadget at the scale `u`. A gadget `(k, m)` with `θ u - 1 ≤ m` is
covered by at most `2 ^ (2 d / θ) * 2 ^ (u * gadgetProfile d a b k θ)` balls of radius
`2 ^ (-u)`. -/
theorem gadget_coveredBy_profile {θ u : ℝ} (hθ : 0 < θ) (hu1 : 1 ≤ u) (hu2 : 2 / θ ≤ u)
    (hk : GadgetActive a b k) (hm : gadgetLevel a b k ≤ m) (hm1 : θ * u - 1 ≤ m) :
    ∃ N : ℕ, CoveredBy (gadget d a b m k) ((2 : ℝ) ^ (-u)) N ∧
      (N : ℝ) ≤ (2 : ℝ) ^ (2 * (d : ℝ) / θ) * (2 : ℝ) ^ (u * gadgetProfile d a b k θ) := by
  have hA := hk.1
  have hAB := hk.2.1
  have hB := hk.b_pos
  have hu0 : 0 < u := by linarith
  have hρ : 0 < (2 : ℝ) ^ (-u) := by positivity
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  by_cases h3 : (m : ℝ) < a k * u
  · -- The radius is below the spacing: one ball for each point.
    refine ⟨gadgetCount a b m k ^ d, gadget_coveredBy_count d a b m k hρ.le, ?_⟩
    push_cast
    refine pow_le_two_rpow d (Nat.cast_nonneg _) ?_
      (profile_exponent_le d hu0.le (exponent_case_count hA hAB hθ hu1 hu2 h3 hm1))
    have hc := gadgetCount_le hk hm
    unfold gadgetGap at hc
    have hpos : 0 < (2 : ℝ) ^ ((m : ℝ) * (1 / a k - 1 / b k)) := by positivity
    linarith
  · have h3' : a k * u ≤ m := not_lt.mp h3
    by_cases h2 : (m : ℝ) / b k + 2 < u
    · -- The radius is between the spacing and the side.
      refine ⟨(⌊gadgetSide b m k / (2 : ℝ) ^ (-u)⌋₊ + 1) ^ d,
        gadget_coveredBy_side d a b m k hρ, ?_⟩
      push_cast
      refine pow_le_two_rpow d (by positivity) ?_
        (profile_exponent_le d hu0.le (exponent_case_side hA hAB hθ hu1 hu2 h3' hm1 h2))
      have e := gadgetSide_div_rpow b m k u
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (u - (m : ℝ) / b k) := by
        have h5 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (u - (m : ℝ) / b k) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        linarith
      have h5 : (⌊gadgetSide b m k / (2 : ℝ) ^ (-u)⌋₊ : ℝ) ≤ gadgetSide b m k / (2 : ℝ) ^ (-u) :=
        Nat.floor_le (div_pos (gadgetSide_pos b m k) hρ).le
      linarith
    · -- The radius is at least the side: one ball.
      have h2' : u ≤ (m : ℝ) / b k + 2 := not_lt.mp h2
      refine ⟨1, coveredBy_one_of_subset_closedBall ((gadget_subset_closedBall d a b m k).trans
        (closedBall_subset_closedBall ?_)), ?_⟩
      · unfold gadgetSide
        have h4 : (2 : ℝ) ^ (-((m : ℝ) / b k)) ≤ (2 : ℝ) ^ (-u + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at h4
        linarith
      · rw [Nat.cast_one]
        exact Real.one_le_rpow (by norm_num)
          (add_nonneg (by positivity) (mul_nonneg hu0.le (gadgetProfile_nonneg d a b k θ)))

end Gadget

/-! ### The set -/

section GadgetSet

variable {d : ℕ} [NeZero d] {a b : ℕ → ℝ} {S : ℕ → ℕ → Prop} {k m : ℕ}

theorem zero_mem_gadgetSet (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (S : ℕ → ℕ → Prop) :
    (0 : Fin d → ℝ) ∈ gadgetSet d a b S :=
  Or.inl rfl

theorem gadget_subset_gadgetSet (hk : GadgetActive a b k) (hm : gadgetLevel a b k ≤ m)
    (hS : S k m) : gadget d a b m k ⊆ gadgetSet d a b S :=
  fun _ hy => Or.inr ⟨k, m, hk, hm, hS, hy⟩

/-- The set grows with the relation `S`. -/
theorem gadgetSet_mono {S' : ℕ → ℕ → Prop} (hS : ∀ k m, S k m → S' k m) :
    gadgetSet d a b S ⊆ gadgetSet d a b S' := by
  rintro y (hy | ⟨k, m, hk, hm, hkm, hy⟩)
  · exact Or.inl hy
  · exact Or.inr ⟨k, m, hk, hm, hS k m hkm, hy⟩

/-- The shell bound. A point of the set other than `0` lies in a gadget `(k, m)` of the set, and
its norm is between `2 ^ (-m) / 2` and `(3/4) 2 ^ (-m)`. -/
theorem gadgetSet_shell {y : Fin d → ℝ} (hy : y ∈ gadgetSet d a b S) (hy0 : y ≠ 0) :
    ∃ k m, GadgetActive a b k ∧ gadgetLevel a b k ≤ m ∧ S k m ∧ y ∈ gadget d a b m k ∧
      (2 : ℝ) ^ (-(m : ℝ)) / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 4 * (2 : ℝ) ^ (-(m : ℝ)) := by
  rcases hy with hy | ⟨k, m, hk, hm, hkm, hy⟩
  · exact absurd (mem_singleton_iff.mp hy) hy0
  · exact ⟨k, m, hk, hm, hkm, hy, gadget_le_norm hy, gadget_norm_le hk hy⟩

/-- The set lies in the closed unit ball. -/
theorem gadgetSet_subset_closedBall (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (S : ℕ → ℕ → Prop) :
    gadgetSet d a b S ⊆ closedBall 0 1 := by
  rintro y (hy | ⟨k, m, hk, hm, hkm, hy⟩)
  · rw [mem_singleton_iff.mp hy]
    exact mem_closedBall_self zero_le_one
  · rw [mem_closedBall_zero_iff]
    have h1 := gadget_norm_lt hk hy
    have h2 : (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
    linarith

/-- The set is countable. -/
theorem gadgetSet_countable (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (S : ℕ → ℕ → Prop) :
    (gadgetSet d a b S).Countable := by
  refine (countable_singleton 0).union ?_
  refine Set.Countable.mono (s₂ := ⋃ k : ℕ, ⋃ m : ℕ, gadget d a b m k) ?_ ?_
  · rintro y ⟨k, m, -, -, -, hy⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨m, hy⟩⟩
  · exact countable_iUnion fun k => countable_iUnion fun m => (gadget_finite d a b m k).countable

/-- The set is closed. -/
theorem gadgetSet_isClosed (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (S : ℕ → ℕ → Prop) :
    IsClosed (gadgetSet d a b S) := by
  -- The gadgets of the set with a level below `N` form a finite set.
  let Fn : ℕ → Set (Fin d → ℝ) := fun N =>
    {y | ∃ k m, GadgetActive a b k ∧ gadgetLevel a b k ≤ m ∧ S k m ∧ m < N ∧ y ∈ gadget d a b m k}
  have hfin : ∀ N, (Fn N).Finite := by
    intro N
    refine Set.Finite.subset
      (s := ⋃ x ∈ (Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)), gadget d a b x.2 x.1) ?_ ?_
    · exact Set.Finite.biUnion (Finset.finite_toSet _) (fun x _ => gadget_finite d a b x.2 x.1)
    · rintro y ⟨k, m, hk, hm, -, hmN, hy⟩
      refine mem_iUnion₂.mpr ⟨(k, m), ?_, hy⟩
      have hkN : k < N := lt_of_le_of_lt ((le_gadgetLevel a b k).trans hm) hmN
      simp [hmN, hkN]
  -- The set is the intersection of the closed sets `Fn N ∪ closedBall 0 (2 ^ (-N))`.
  have heq : gadgetSet d a b S = ⋂ N : ℕ, (Fn N ∪ closedBall 0 ((2 : ℝ) ^ (-(N : ℝ)))) := by
    ext y
    constructor
    · intro hy
      rw [mem_iInter]
      intro N
      rcases hy with hy | ⟨k, m, hk, hm, hkm, hy⟩
      · right
        rw [mem_singleton_iff.mp hy]
        exact mem_closedBall_self (by positivity)
      · by_cases hmN : m < N
        · left
          exact ⟨k, m, hk, hm, hkm, hmN, hy⟩
        · right
          rw [mem_closedBall_zero_iff]
          have h1 := gadget_norm_lt hk hy
          have h2 : (N : ℝ) ≤ m := by exact_mod_cast not_lt.mp hmN
          have h3 : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          linarith
    · intro hy
      rw [mem_iInter] at hy
      by_cases h0 : y = 0
      · left
        exact h0
      · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr h0
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
        rcases hy N with ⟨k, m, hk, hm, hkm, -, hyG⟩ | hball
        · exact Or.inr ⟨k, m, hk, hm, hkm, hyG⟩
        · exfalso
          rw [mem_closedBall_zero_iff] at hball
          have e : (2 : ℝ) ^ (-(N : ℝ)) = (1 / 2) ^ N := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
          linarith
  rw [heq]
  exact isClosed_iInter fun N => (hfin N).isClosed.union isClosed_closedBall

/-- The set is compact. -/
theorem gadgetSet_isCompact (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (S : ℕ → ℕ → Prop) :
    IsCompact (gadgetSet d a b S) :=
  isCompact_of_isClosed_isBounded (gadgetSet_isClosed d a b S)
    (isBounded_closedBall.subset (gadgetSet_subset_closedBall d a b S))

/-- The part of the set in a ball about `0` is not empty: its covering number is at least 1. -/
theorem one_le_covNum_gadgetSet (d : ℕ) [NeZero d] (a b : ℕ → ℝ) (S : ℕ → ℕ → Prop) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 < ρ) : 1 ≤ covNum (gadgetSet d a b S ∩ closedBall 0 r) ρ :=
  covNum_pos ⟨0, zero_mem_gadgetSet d a b S, mem_closedBall_self hr⟩
    (inter_closedBall_coveredBy _ _ hρ hr)

/-! ### The lower bound for the two-scale count -/

/-- The lower bound. Let `k` be active, `μ = max (a k) θ`, `u > 0` and `m = ⌈μ u⌉₊`. If the
gadget `(k, m)` is in the set, then the two-scale count at the scale `u` is at least
`(2 ^ (u (1 - μ / b k)) * 2 ^ (-1 / b k) / 12) ^ d`. -/
theorem le_covNum_gadgetSet {θ u : ℝ} (hk : GadgetActive a b k) (hu : 0 < u)
    (hm : gadgetLevel a b k ≤ ⌈max (a k) θ * u⌉₊) (hS : S k ⌈max (a k) θ * u⌉₊) :
    ((2 : ℝ) ^ (u * (1 - max (a k) θ / b k)) * (2 : ℝ) ^ (-(1 / b k)) / 12) ^ d ≤
      ((covNum (gadgetSet d a b S ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℕ) :
        ℝ) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = max (a k) θ := ⟨_, rfl⟩
  rw [← hμ] at hm hS ⊢
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌈μ * u⌉₊ := ⟨_, rfl⟩
  rw [← hmdef] at hm hS
  have ha := hk.1
  have hb := hk.b_pos
  have hμa : a k ≤ μ := by
    rw [hμ]
    exact le_max_left _ _
  have hμθ : θ ≤ μ := by
    rw [hμ]
    exact le_max_right _ _
  have hμpos : 0 < μ := ha.trans_le hμa
  have hm1 : μ * u ≤ m := by
    rw [hmdef]
    exact Nat.le_ceil _
  have hm2 : (m : ℝ) < μ * u + 1 := by
    rw [hmdef]
    exact Nat.ceil_lt_add_one (by positivity)
  have hρ : 0 < (2 : ℝ) ^ (-u) := by positivity
  -- The gadget `(k, m)` lies in the part of the set in the ball.
  have hsub : gadget d a b m k ⊆ gadgetSet d a b S ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))) := by
    intro y hy
    refine ⟨gadget_subset_gadgetSet hk hm hS hy, ?_⟩
    rw [mem_closedBall_zero_iff]
    have h1 := gadget_norm_lt hk hy
    have h2 : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(θ * u)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [mul_le_mul_of_nonneg_right hμθ hu.le])
    linarith
  -- The spacing of the gadget is at most the radius of the balls.
  have hstep : gadgetStep a m k ≤ (2 : ℝ) ^ (-u) := by
    unfold gadgetStep
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 : u ≤ (m : ℝ) / a k := by
      rw [le_div_iff₀ ha]
      linarith [mul_le_mul_of_nonneg_right hμa hu.le]
    linarith
  obtain ⟨F, hFcard, hF⟩ := coveredBy_covNum (inter_closedBall_coveredBy (gadgetSet d a b S)
    (0 : Fin d → ℝ) hρ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(θ * u))))
  have h5 := gadget_card_le_of_cover hstep (hsub.trans hF)
  have h6 : (2 : ℝ) ^ (u * (1 - μ / b k)) * (2 : ℝ) ^ (-(1 / b k)) / 12 ≤
      gadgetSide b m k / (3 * (2 : ℝ) ^ (-u)) := by
    have e1 : gadgetSide b m k / (3 * (2 : ℝ) ^ (-u)) = (2 : ℝ) ^ (u - (m : ℝ) / b k) / 12 := by
      rw [show (3 : ℝ) * (2 : ℝ) ^ (-u) = (2 : ℝ) ^ (-u) * 3 from mul_comm _ _, ← div_div,
        gadgetSide_div_rpow, div_div]
      norm_num
    rw [e1, ← Real.rpow_add (by norm_num)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h7 : (m : ℝ) / b k ≤ (μ * u + 1) / b k := div_le_div_of_nonneg_right hm2.le hb.le
    have h8 : (μ * u + 1) / b k = u * (μ / b k) + 1 / b k := by ring
    linarith
  calc ((2 : ℝ) ^ (u * (1 - μ / b k)) * (2 : ℝ) ^ (-(1 / b k)) / 12) ^ d
      ≤ (gadgetSide b m k / (3 * (2 : ℝ) ^ (-u))) ^ d := pow_le_pow_left₀ (by positivity) h6 d
    _ ≤ F.card := h5
    _ ≤ _ := by exact_mod_cast hFcard

/-- The lower bound for the logarithm of the two-scale count. -/
theorem le_logb_covNum_gadgetSet {θ u : ℝ} (hk : GadgetActive a b k) (hu : 0 < u)
    (hm : gadgetLevel a b k ≤ ⌈max (a k) θ * u⌉₊) (hS : S k ⌈max (a k) θ * u⌉₊) :
    (d : ℝ) * (u * (1 - max (a k) θ / b k) - 1 / b k - 4) ≤
      Real.logb 2 (covNum (gadgetSet d a b S ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))))
        ((2 : ℝ) ^ (-u))) := by
  have h1 := le_covNum_gadgetSet (d := d) (θ := θ) hk hu hm hS
  have hpos : (0 : ℝ) < covNum (gadgetSet d a b S ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))))
      ((2 : ℝ) ^ (-u)) :=
    Nat.cast_pos.mpr (one_le_covNum_gadgetSet d a b S (by positivity) (by positivity))
  rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
  have e : (2 : ℝ) ^ (u * (1 - max (a k) θ / b k) - 1 / b k - 4) =
      (2 : ℝ) ^ (u * (1 - max (a k) θ / b k)) * (2 : ℝ) ^ (-(1 / b k)) / 16 := by
    rw [show u * (1 - max (a k) θ / b k) - 1 / b k - 4 =
        u * (1 - max (a k) θ / b k) + -(1 / b k) - 4 by ring,
      Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num)]
    norm_num
  have hP : 0 < (2 : ℝ) ^ (u * (1 - max (a k) θ / b k)) * (2 : ℝ) ^ (-(1 / b k)) := by
    positivity
  have hW : (2 : ℝ) ^ (u * (1 - max (a k) θ / b k) - 1 / b k - 4) ≤
      (2 : ℝ) ^ (u * (1 - max (a k) θ / b k)) * (2 : ℝ) ^ (-(1 / b k)) / 12 := by
    rw [e]
    linarith
  calc (2 : ℝ) ^ ((d : ℝ) * (u * (1 - max (a k) θ / b k) - 1 / b k - 4))
      = ((2 : ℝ) ^ (u * (1 - max (a k) θ / b k) - 1 / b k - 4)) ^ d := by
        rw [mul_comm (d : ℝ) _, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ ((2 : ℝ) ^ (u * (1 - max (a k) θ / b k)) * (2 : ℝ) ^ (-(1 / b k)) / 12) ^ d :=
        pow_le_pow_left₀ (by positivity) hW d
    _ ≤ _ := h1

/-! ### The upper bound for the two-scale count -/

/-- The upper bound. Let `u ≥ max 1 (2 / θ)`. If `H` is an upper bound for the profiles at
`θ` of all gadgets `(k, m)` of the set with `θ u - 1 ≤ m < u`, then the two-scale count at the
scale `u` is at most `1 + (u + 1) ^ 2 * (2 ^ (2 d / θ) * 2 ^ (u H) + 1)`. -/
theorem covNum_gadgetSet_le_of_profile_le {θ u H : ℝ} (hθ : 0 < θ) (hu : max 1 (2 / θ) ≤ u)
    (hprof : ∀ k m, GadgetActive a b k → gadgetLevel a b k ≤ m → S k m → θ * u - 1 ≤ m →
      (m : ℝ) < u → gadgetProfile d a b k θ ≤ H) :
    ((covNum (gadgetSet d a b S ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℕ) : ℝ)
      ≤ 1 + (u + 1) ^ 2 * ((2 : ℝ) ^ (2 * (d : ℝ) / θ) * (2 : ℝ) ^ (u * H) + 1) := by
  classical
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu2 : 2 / θ ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hρ : 0 < (2 : ℝ) ^ (-u) := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 : ℝ) ^ (2 * (d : ℝ) / θ) * (2 : ℝ) ^ (u * H) := ⟨_, rfl⟩
  have hXpos : 0 < X := by
    rw [hX]
    positivity
  rw [← hX]
  -- The finite set of the gadgets that matter at the scale `u`.
  let A : Finset (ℕ × ℕ) := (Finset.range ⌈u⌉₊ ×ˢ Finset.range ⌈u⌉₊).filter
    (fun x => GadgetActive a b x.1 ∧ gadgetLevel a b x.1 ≤ x.2 ∧ S x.1 x.2 ∧
      θ * u - 1 ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) < u)
  have hAmem : ∀ x : ℕ × ℕ, x ∈ A ↔ (x.1 < ⌈u⌉₊ ∧ x.2 < ⌈u⌉₊) ∧ GadgetActive a b x.1 ∧
      gadgetLevel a b x.1 ≤ x.2 ∧ S x.1 x.2 ∧ θ * u - 1 ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) < u := by
    intro x
    simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  -- Step 1: the part of the set in the ball lies in one small ball and these gadgets.
  have hsub : gadgetSet d a b S ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))) ⊆
      closedBall 0 ((2 : ℝ) ^ (-u)) ∪ ⋃ x ∈ A, gadget d a b x.2 x.1 := by
    rintro y ⟨hy, hyball⟩
    rw [mem_closedBall_zero_iff] at hyball
    rcases hy with hy0 | ⟨k, m, hk, hm, hkm, hyG⟩
    · left
      rw [mem_singleton_iff.mp hy0]
      exact mem_closedBall_self hρ.le
    · by_cases hmu : (m : ℝ) < u
      · right
        refine mem_iUnion₂.mpr ⟨(k, m), ?_, hyG⟩
        have h1 := gadget_le_norm hyG
        have h2 : θ * u - 1 ≤ m := by
          have h3 : (2 : ℝ) ^ (-(m : ℝ) - 1) ≤ (2 : ℝ) ^ (-(θ * u)) := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_one]
            linarith
          have h4 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h3
          linarith
        have hmN : m < ⌈u⌉₊ := Nat.lt_ceil.mpr hmu
        have hkN : k < ⌈u⌉₊ := lt_of_le_of_lt ((le_gadgetLevel a b k).trans hm) hmN
        exact (hAmem (k, m)).mpr ⟨⟨hkN, hmN⟩, hk, hm, hkm, h2, hmu⟩
      · left
        rw [mem_closedBall_zero_iff]
        have h1 := gadget_norm_lt hk hyG
        have h2 : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-u) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [not_lt.mp hmu])
        linarith
  -- Step 2: each of these gadgets is covered by `⌈X⌉₊` balls.
  have hone : ∀ x ∈ A, CoveredBy (gadget d a b x.2 x.1) ((2 : ℝ) ^ (-u)) ⌈X⌉₊ := by
    rintro ⟨k, m⟩ hx
    obtain ⟨-, hk, hm, hkm, hm1, hm2⟩ := (hAmem (k, m)).mp hx
    obtain ⟨N', hcov, hN'⟩ := gadget_coveredBy_profile (d := d) hθ hu1 hu2 hk hm hm1
    refine hcov.mono ?_
    have hg := hprof k m hk hm hkm hm1 hm2
    have h1 : (2 : ℝ) ^ (u * gadgetProfile d a b k θ) ≤ (2 : ℝ) ^ (u * H) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hg hu0.le)
    have h2 : (N' : ℝ) ≤ X := by
      rw [hX]
      exact hN'.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    exact_mod_cast h2.trans (Nat.le_ceil X)
  -- Step 3: the count.
  have hcov : CoveredBy (closedBall (0 : Fin d → ℝ) ((2 : ℝ) ^ (-u)) ∪
      ⋃ x ∈ A, gadget d a b x.2 x.1) ((2 : ℝ) ^ (-u)) (1 + A.card * ⌈X⌉₊) :=
    (coveredBy_one_of_subset_closedBall (subset_refl _)).union (CoveredBy.biUnion A hone)
  have hle : covNum (gadgetSet d a b S ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) ≤
      1 + A.card * ⌈X⌉₊ := covNum_le (hcov.subset hsub)
  have hA : (A.card : ℝ) ≤ (u + 1) ^ 2 := by
    have h1 : A.card ≤ ⌈u⌉₊ * ⌈u⌉₊ := by
      calc A.card ≤ (Finset.range ⌈u⌉₊ ×ˢ Finset.range ⌈u⌉₊).card := Finset.card_filter_le _ _
        _ = ⌈u⌉₊ * ⌈u⌉₊ := by rw [Finset.card_product, Finset.card_range]
    have h2 : (⌈u⌉₊ : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one hu0.le).le
    have h3 : (A.card : ℝ) ≤ (⌈u⌉₊ : ℝ) * ⌈u⌉₊ := by exact_mod_cast h1
    nlinarith [Nat.cast_nonneg (α := ℝ) ⌈u⌉₊]
  have hn₀ : (⌈X⌉₊ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hXpos.le).le
  have hfin : ((1 + A.card * ⌈X⌉₊ : ℕ) : ℝ) ≤ 1 + (u + 1) ^ 2 * (X + 1) := by
    push_cast
    have h1 : (A.card : ℝ) * ⌈X⌉₊ ≤ (u + 1) ^ 2 * (X + 1) :=
      mul_le_mul hA hn₀ (Nat.cast_nonneg _) (by positivity)
    linarith
  exact (Nat.cast_le.mpr hle).trans hfin

/-- The upper bound for the logarithm of the two-scale count. -/
theorem logb_covNum_gadgetSet_le_of_profile_le {θ u H : ℝ} (hθ : 0 < θ)
    (hu : max 1 (2 / θ) ≤ u) (hH : 0 ≤ H)
    (hprof : ∀ k m, GadgetActive a b k → gadgetLevel a b k ≤ m → S k m → θ * u - 1 ≤ m →
      (m : ℝ) < u → gadgetProfile d a b k θ ≤ H) :
    Real.logb 2 (covNum (gadgetSet d a b S ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))))
        ((2 : ℝ) ^ (-u))) ≤ u * H + (2 * (d : ℝ) / θ + 4 + 2 * Real.logb 2 u) := by
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have h1 := covNum_gadgetSet_le_of_profile_le hθ hu hprof
  have hpos : (0 : ℝ) < covNum (gadgetSet d a b S ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))))
      ((2 : ℝ) ^ (-u)) :=
    Nat.cast_pos.mpr (one_le_covNum_gadgetSet d a b S (by positivity) (by positivity))
  rw [Real.logb_le_iff_le_rpow (by norm_num) hpos]
  refine h1.trans ?_
  have hX : 1 ≤ (2 : ℝ) ^ (2 * (d : ℝ) / θ) * (2 : ℝ) ^ (u * H) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (Real.one_le_rpow (by norm_num) (by positivity))
  have e : (2 : ℝ) ^ (u * H + (2 * (d : ℝ) / θ + 4 + 2 * Real.logb 2 u)) =
      16 * u ^ 2 * ((2 : ℝ) ^ (2 * (d : ℝ) / θ) * (2 : ℝ) ^ (u * H)) := by
    rw [show u * H + (2 * (d : ℝ) / θ + 4 + 2 * Real.logb 2 u) =
        4 + Real.logb 2 u + Real.logb 2 u + 2 * (d : ℝ) / θ + u * H by ring,
      Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hu0,
      show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]
    ring
  rw [e]
  generalize (2 : ℝ) ^ (2 * (d : ℝ) / θ) * (2 : ℝ) ^ (u * H) = X at hX
  have ha : (u + 1) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
  have hb : (u + 1) ^ 2 * (X + 1) ≤ 4 * u ^ 2 * (2 * X) :=
    mul_le_mul ha (by linarith) (by linarith) (by positivity)
  have hc : 1 ≤ u ^ 2 * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hX
  linarith

end GadgetSet

/-! ### The choice of `b` from a function `h` -/

section Spectrum

variable {d : ℕ} [NeZero d] {h : ℝ → ℝ} {a : ℕ → ℝ} {S : ℕ → ℕ → Prop}

/-- With `b` chosen from `h`, the index `k` is active exactly when `a k` lies in `(0, 1)` and
`h (a k) > 0`. -/
theorem gadgetActive_gadgetB_iff (hh : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ h θ ∧ h θ ≤ d * (1 - θ))
    {k : ℕ} : GadgetActive a (gadgetB d h a) k ↔ a k ∈ Ioo (0 : ℝ) 1 ∧ 0 < h (a k) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hb : gadgetB d h a k = (d : ℝ) * a k / ((d : ℝ) - h (a k)) := rfl
  constructor
  · rintro ⟨h0, hlt, hle⟩
    have hα : a k ∈ Ioo (0 : ℝ) 1 := ⟨h0, lt_of_lt_of_le hlt hle⟩
    have hhα := hh (a k) hα
    have hden : 0 < (d : ℝ) - h (a k) := by nlinarith [mul_pos hd h0]
    rw [hb, lt_div_iff₀ hden] at hlt
    refine ⟨hα, ?_⟩
    by_contra hcon
    have h3 := mul_nonpos_of_nonneg_of_nonpos h0.le (not_lt.mp hcon)
    nlinarith
  · rintro ⟨hα, hpos⟩
    have hhα := hh (a k) hα
    have hden : 0 < (d : ℝ) - h (a k) := by nlinarith [mul_pos hd hα.1]
    refine ⟨hα.1, ?_, ?_⟩
    · rw [hb, lt_div_iff₀ hden]
      nlinarith [mul_pos hα.1 hpos]
    · rw [hb, div_le_one hden]
      nlinarith [hhα.2]

/-- The profile of every index is at most `h`. -/
theorem gadgetProfile_le (hh : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ h θ ∧ h θ ≤ d * (1 - θ))
    (h1 : AntitoneOn h (Ioo 0 1))
    (h2 : AntitoneOn (fun θ : ℝ => ((d : ℝ) - h θ) / θ) (Ioo 0 1)) {k : ℕ}
    (hk : a k ∈ Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    gadgetProfile d a (gadgetB d h a) k θ ≤ h θ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨hα0, hα1⟩ := hk
  have hhα := hh (a k) ⟨hα0, hα1⟩
  have hden : 0 < (d : ℝ) - h (a k) := by nlinarith [mul_pos hd hα0]
  unfold gadgetProfile gadgetB
  apply max_le (hh θ hθ).1
  rcases le_total θ (a k) with hle | hle
  · rw [max_eq_left hle]
    have e : (d : ℝ) * (1 - a k / ((d : ℝ) * a k / ((d : ℝ) - h (a k)))) = h (a k) := by
      field_simp
      ring
    rw [e]
    exact h1 hθ ⟨hα0, hα1⟩ hle
  · rw [max_eq_right hle]
    have e : (d : ℝ) * (1 - θ / ((d : ℝ) * a k / ((d : ℝ) - h (a k)))) =
        d - θ * (((d : ℝ) - h (a k)) / a k) := by
      field_simp
    rw [e]
    have h3 : ((d : ℝ) - h θ) / θ ≤ ((d : ℝ) - h (a k)) / a k := h2 ⟨hα0, hα1⟩ hθ hle
    have h4 : (d : ℝ) - h θ = θ * (((d : ℝ) - h θ) / θ) := by
      field_simp [hθ.1.ne']
    have h5 : θ * (((d : ℝ) - h θ) / θ) ≤ θ * (((d : ℝ) - h (a k)) / a k) :=
      mul_le_mul_of_nonneg_left h3 hθ.1.le
    linarith

/-- The profiles come close to `h`: if `h θ > 0` and `ε > 0`, then there is an active index `k`
with `a k < θ` and with a profile at `θ` of at least `h θ - ε`. -/
theorem exists_gadgetProfile_ge (ha : ∀ q : ℚ, ∃ k, a k = (q : ℝ))
    (hh : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ h θ ∧ h θ ≤ d * (1 - θ)) (h1 : AntitoneOn h (Ioo 0 1))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hpos : 0 < h θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, GadgetActive a (gadgetB d h a) k ∧ a k < θ ∧
      h θ - ε ≤ (d : ℝ) * (1 - θ / gadgetB d h a k) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hεd : 0 < ε / d := div_pos hε hd
  have h0 : θ / (1 + ε / d) < θ := div_lt_self hθ.1 (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h0
  obtain ⟨k, hk⟩ := ha q
  rw [← hk] at hq1 hq2
  have hα0 : 0 < a k := lt_trans (div_pos hθ.1 (by linarith)) hq1
  have hα1 : a k < 1 := hq2.trans hθ.2
  have hhα := hh (a k) ⟨hα0, hα1⟩
  have hhθ := hh θ hθ
  have hmono : h θ ≤ h (a k) := h1 ⟨hα0, hα1⟩ hθ hq2.le
  have hden : 0 < (d : ℝ) - h (a k) := by nlinarith [mul_pos hd hα0]
  have hb : gadgetB d h a k = (d : ℝ) * a k / ((d : ℝ) - h (a k)) := rfl
  refine ⟨k, (gadgetActive_gadgetB_iff hh).mpr ⟨⟨hα0, hα1⟩, lt_of_lt_of_le hpos hmono⟩, hq2, ?_⟩
  rw [hb]
  have e : (d : ℝ) * (1 - θ / ((d : ℝ) * a k / ((d : ℝ) - h (a k)))) =
      d - θ / a k * ((d : ℝ) - h (a k)) := by
    field_simp
  rw [e]
  have h3 : θ / a k < 1 + ε / d := by
    rw [div_lt_iff₀ hα0]
    have h4 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + ε / d)).mp hq1
    linarith
  have h5 : 0 < θ / a k := div_pos hθ.1 hα0
  have h6 : 0 ≤ (d : ℝ) - h θ := by nlinarith [hhθ.2, hθ.1]
  have h7 : θ / a k * ((d : ℝ) - h (a k)) ≤ θ / a k * ((d : ℝ) - h θ) :=
    mul_le_mul_of_nonneg_left (by linarith) h5.le
  have h8 : θ / a k * ((d : ℝ) - h θ) ≤ (1 + ε / d) * ((d : ℝ) - h θ) :=
    mul_le_mul_of_nonneg_right h3.le h6
  have h9 : ε / d * ((d : ℝ) - h θ) ≤ ε := by
    have h10 : ε / d * ((d : ℝ) - h θ) ≤ ε / d * d :=
      mul_le_mul_of_nonneg_left (by linarith [hhθ.1]) hεd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at h10
  have h11 : (1 + ε / d) * ((d : ℝ) - h θ) = (d : ℝ) - h θ + ε / d * ((d : ℝ) - h θ) := by ring
  linarith

/-- The upper bound with the function `h`, for every relation `S`. -/
theorem covNum_gadgetSet_le (hh : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ h θ ∧ h θ ≤ d * (1 - θ))
    (h1 : AntitoneOn h (Ioo 0 1))
    (h2 : AntitoneOn (fun θ : ℝ => ((d : ℝ) - h θ) / θ) (Ioo 0 1)) {θ u : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hu : max 1 (2 / θ) ≤ u) :
    ((covNum (gadgetSet d a (gadgetB d h a) S ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))))
        ((2 : ℝ) ^ (-u)) : ℕ) : ℝ)
      ≤ 1 + (u + 1) ^ 2 * ((2 : ℝ) ^ (2 * (d : ℝ) / θ) * (2 : ℝ) ^ (u * h θ) + 1) :=
  covNum_gadgetSet_le_of_profile_le hθ.1 hu fun _ _ hk _ _ _ _ =>
    gadgetProfile_le hh h1 h2 ⟨hk.1, lt_of_lt_of_le hk.2.1 hk.2.2⟩ hθ

/-- The upper half of the limit, for every relation `S`: the quotient is eventually below every
number above `h θ`. -/
theorem eventually_logb_covNum_gadgetSet_div_lt
    (hh : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ h θ ∧ h θ ≤ d * (1 - θ)) (h1 : AntitoneOn h (Ioo 0 1))
    (h2 : AntitoneOn (fun θ : ℝ => ((d : ℝ) - h θ) / θ) (Ioo 0 1)) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : h θ < c) :
    ∀ᶠ u : ℝ in atTop,
      Real.logb 2 (covNum (gadgetSet d a (gadgetB d h a) S ∩
        closedBall 0 ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) / u < c := by
  have hlim := tendsto_const_add_logb_div (2 * (d : ℝ) / θ + 4)
  have hev := hlim.eventually_lt_const (sub_pos.mpr hc)
  filter_upwards [hev, eventually_ge_atTop (max 1 (2 / θ))] with u hu1 hu2
  have hu0 : 0 < u := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hu2)
  have hle := logb_covNum_gadgetSet_le_of_profile_le (d := d) (a := a) (b := gadgetB d h a)
    (S := S) hθ.1 hu2 (hh θ hθ).1 (fun k _ hk _ _ _ _ =>
      gadgetProfile_le hh h1 h2 ⟨hk.1, lt_of_lt_of_le hk.2.1 hk.2.2⟩ hθ)
  have h3 := div_le_div_of_nonneg_right hle hu0.le
  have h4 : (u * h θ + (2 * (d : ℝ) / θ + 4 + 2 * Real.logb 2 u)) / u =
      h θ + (2 * (d : ℝ) / θ + 4 + 2 * Real.logb 2 u) / u := by
    field_simp
  linarith

/-- The lower half of the limit, when every index has all its gadgets from some level on: the
quotient is eventually above every number below `h θ`. -/
theorem eventually_lt_logb_covNum_gadgetSet_div (ha : ∀ q : ℚ, ∃ k, a k = (q : ℝ))
    (hh : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ h θ ∧ h θ ≤ d * (1 - θ)) (h1 : AntitoneOn h (Ioo 0 1))
    (hS : ∀ k, ∀ᶠ m in atTop, S k m) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : c < h θ) :
    ∀ᶠ u : ℝ in atTop,
      c < Real.logb 2 (covNum (gadgetSet d a (gadgetB d h a) S ∩
        closedBall 0 ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) / u := by
  by_cases hc0 : c < 0
  · -- The count is at least 1, so the quotient is not negative.
    filter_upwards [eventually_gt_atTop 0] with u hu
    have h3 : (1 : ℝ) ≤ covNum (gadgetSet d a (gadgetB d h a) S ∩
        closedBall 0 ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) := by
      exact_mod_cast one_le_covNum_gadgetSet d a (gadgetB d h a) S
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(θ * u))) (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-u))
    have h4 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h3
    have h5 := div_nonneg h4 hu.le
    linarith
  · have hpos : 0 < h θ := lt_of_le_of_lt (not_lt.mp hc0) hc
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (h θ - c) / 2 := ⟨_, rfl⟩
    have hεpos : 0 < ε := by
      rw [hε]
      linarith
    obtain ⟨k, hk, hkθ, hprof⟩ := exists_gadgetProfile_ge ha hh h1 hθ hpos hεpos
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hS k)
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (d : ℝ) * (1 / gadgetB d h a k + 4) := ⟨_, rfl⟩
    have hlimC : Tendsto (fun u : ℝ => C / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hev := hlimC.eventually_lt_const hεpos
    filter_upwards [hev, eventually_gt_atTop 0,
      eventually_ge_atTop ((gadgetLevel a (gadgetB d h a) k : ℝ) / a k),
      eventually_ge_atTop ((m₀ : ℝ) / θ)] with u hu1 hu0 hu2 hu3
    have hmax : max (a k) θ = θ := max_eq_right hkθ.le
    have hSk : S k ⌈max (a k) θ * u⌉₊ := by
      rw [hmax]
      apply hm₀
      have h3 : (m₀ : ℝ) ≤ u * θ := (div_le_iff₀ hθ.1).mp hu3
      have h5 : θ * u ≤ ⌈θ * u⌉₊ := Nat.le_ceil _
      have h6 : (m₀ : ℝ) ≤ ⌈θ * u⌉₊ := by linarith
      exact_mod_cast h6
    have hm : gadgetLevel a (gadgetB d h a) k ≤ ⌈max (a k) θ * u⌉₊ := by
      rw [hmax]
      have h3 : (gadgetLevel a (gadgetB d h a) k : ℝ) ≤ u * a k := (div_le_iff₀ hk.1).mp hu2
      have h4 : a k * u ≤ θ * u := mul_le_mul_of_nonneg_right hkθ.le hu0.le
      have h5 : θ * u ≤ ⌈θ * u⌉₊ := Nat.le_ceil _
      have h6 : (gadgetLevel a (gadgetB d h a) k : ℝ) ≤ ⌈θ * u⌉₊ := by linarith
      exact_mod_cast h6
    have hlb := le_logb_covNum_gadgetSet (d := d) (S := S) (θ := θ) hk hu0 hm hSk
    rw [hmax] at hlb
    have h6 : u * (h θ - ε) - C ≤
        (d : ℝ) * (u * (1 - θ / gadgetB d h a k) - 1 / gadgetB d h a k - 4) := by
      have h7 : u * (h θ - ε) ≤ u * ((d : ℝ) * (1 - θ / gadgetB d h a k)) :=
        mul_le_mul_of_nonneg_left hprof hu0.le
      rw [hC]
      linarith
    have h8 : (h θ - ε - C / u) * u = u * (h θ - ε) - C := by
      field_simp
    have h9 : h θ - ε - C / u ≤ Real.logb 2 (covNum (gadgetSet d a (gadgetB d h a) S ∩
        closedBall 0 ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) / u := by
      rw [le_div_iff₀ hu0]
      linarith
    have h10 : c = h θ - 2 * ε := by
      rw [hε]
      ring
    linarith

/-- The limit: when every index has all its gadgets from some level on, the logarithm of the
two-scale count divided by `u` tends to `h θ`. -/
theorem tendsto_logb_covNum_gadgetSet_div (ha : ∀ q : ℚ, ∃ k, a k = (q : ℝ))
    (hh : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ h θ ∧ h θ ≤ d * (1 - θ)) (h1 : AntitoneOn h (Ioo 0 1))
    (h2 : AntitoneOn (fun θ : ℝ => ((d : ℝ) - h θ) / θ) (Ioo 0 1))
    (hS : ∀ k, ∀ᶠ m in atTop, S k m) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun u : ℝ => Real.logb 2 (covNum (gadgetSet d a (gadgetB d h a) S ∩
        closedBall 0 ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u))) / u) atTop (𝓝 (h θ)) :=
  tendsto_order.2
    ⟨fun _ hc => eventually_lt_logb_covNum_gadgetSet_div ha hh h1 hS hθ hc,
     fun _ hc => eventually_logb_covNum_gadgetSet_div_lt hh h1 h2 hθ hc⟩

end Spectrum

/-! ### The theorem -/

/-- Every function `φ` with values in `[0, d]` for which `θ ↦ (1 - θ) φ θ` and
`θ ↦ (d - (1 - θ) φ θ) / θ` do not increase on `(0, 1)` is the pointwise Assouad spectrum and
the pointwise lower spectrum, at the point `0`, of a compact countable set: the exponent has the
limit `φ θ` for every `θ`. -/
theorem exists_compact_countable_exact_spectrum (d : ℕ) [NeZero d] (φ : ℝ → ℝ)
    (hφ : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 ≤ φ θ ∧ φ θ ≤ d)
    (h1 : AntitoneOn (fun θ : ℝ => (1 - θ) * φ θ) (Ioo 0 1))
    (h2 : AntitoneOn (fun θ : ℝ => ((d : ℝ) - (1 - θ) * φ θ) / θ) (Ioo 0 1)) :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K.Countable ∧ (0 : Fin d → ℝ) ∈ K ∧
      K ⊆ closedBall 0 1 ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (scaleExponent K 0 θ) atTop (𝓝 (φ θ)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have ha : ∀ q : ℚ, ∃ k, (fun k : ℕ => ((e k : ℚ) : ℝ)) k = (q : ℝ) := by
    intro q
    obtain ⟨k, hk⟩ := he q
    exact ⟨k, by simp [hk]⟩
  have hh : ∀ θ ∈ Ioo (0 : ℝ) 1,
      0 ≤ (fun θ : ℝ => (1 - θ) * φ θ) θ ∧ (fun θ : ℝ => (1 - θ) * φ θ) θ ≤ d * (1 - θ) := by
    intro θ hθ
    have h3 := hφ θ hθ
    have h4 : 0 < 1 - θ := by linarith [hθ.2]
    exact ⟨mul_nonneg h4.le h3.1, by nlinarith [h3.2]⟩
  refine ⟨gadgetSet d (fun k : ℕ => ((e k : ℚ) : ℝ))
      (gadgetB d (fun θ : ℝ => (1 - θ) * φ θ) (fun k : ℕ => ((e k : ℚ) : ℝ))) (fun _ _ => True),
    gadgetSet_isCompact _ _ _ _, gadgetSet_countable _ _ _ _, zero_mem_gadgetSet _ _ _ _,
    gadgetSet_subset_closedBall _ _ _ _, ?_⟩
  intro θ hθ
  have hlim := tendsto_logb_covNum_gadgetSet_div (S := fun _ _ => True) ha hh h1 h2
    (fun _ => Eventually.of_forall fun _ => trivial) hθ
  have h4 : 0 < 1 - θ := by linarith [hθ.2]
  have hlim2 := hlim.div_const (1 - θ)
  have e1 : (1 - θ) * φ θ / (1 - θ) = φ θ := by
    field_simp
  simp only [e1] at hlim2
  refine hlim2.congr (fun u => ?_)
  unfold scaleExponent
  rw [div_div]

end Fractals.Pointwise
