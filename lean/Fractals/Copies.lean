/-
Exact copies of the Takagi graph inside itself.

For most ratios `a` a column of the graph is a copy of the whole graph plus a tilt. For special
ratios the tilt of some column is zero. Then the column is an exact copy, scaled by `a ^ k` and
lifted, and so is its mirror image, at the same height.
-/
import Mathlib
import Fractals.Takagi

namespace Fractals

/-- The tent is an even function. -/
theorem tent_neg (x : ℝ) : tent (-x) = tent x := by
  unfold tent
  apply le_antisymm
  · calc |-x - round (-x)| ≤ |-x - ((-round x : ℤ) : ℝ)| := round_le (-x) (-round x)
      _ = |x - round x| := by
        push_cast
        rw [← abs_neg]
        congr 1
        ring
  · calc |x - round x| ≤ |x - ((-round (-x) : ℤ) : ℝ)| := round_le x (-round (-x))
      _ = |-x - round (-x)| := by
        push_cast
        rw [← abs_neg]
        congr 1
        ring

/-- The tent is symmetric about every half of a whole number: `tent (n - x) = tent x`. -/
theorem tent_intCast_sub (n : ℤ) (x : ℝ) : tent ((n : ℝ) - x) = tent x := by
  have h : (n : ℝ) - x = -x + (n : ℝ) := by ring
  rw [h, tent_add_intCast, tent_neg]

/-- The Takagi function is symmetric about 1/2. -/
theorem takagi_one_sub (a x : ℝ) : takagi a (1 - x) = takagi a x := by
  unfold takagi
  refine tsum_congr fun j => ?_
  have h : (2 : ℝ) ^ j * (1 - x) = ((2 ^ j : ℤ) : ℝ) - 2 ^ j * x := by
    push_cast
    ring
  rw [h, tent_intCast_sub]

/-- Column `i` of level `k` carries an exact copy of the whole graph: scaled by `a ^ k` and lifted
by `c`, with no tilt. -/
def IsCopy (a : ℝ) (k i : ℕ) (c : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1, takagi a (((i : ℝ) + u) / 2 ^ k) = c + a ^ k * takagi a u

/-- The mirror image of a copy is a copy at the same height. -/
theorem IsCopy.mirror {a : ℝ} {k i : ℕ} {c : ℝ} (hi : i < 2 ^ k) (h : IsCopy a k i c) :
    IsCopy a k (2 ^ k - 1 - i) c := by
  intro u hu
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hcast : ((2 ^ k - 1 - i : ℕ) : ℝ) = 2 ^ k - 1 - i := by
    have h1 : i ≤ 2 ^ k - 1 := by omega
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast
    ring
  have hx : (((2 ^ k - 1 - i : ℕ) : ℝ) + u) / 2 ^ k = 1 - ((i : ℝ) + (1 - u)) / 2 ^ k := by
    rw [hcast]
    field_simp
    ring
  rw [hx, takagi_one_sub, h _ hu', takagi_one_sub]

/-- The height that a copy maps to itself is a value of the function: it is the value at the
point `i / (2 ^ k - 1)`, which the copy maps to itself. -/
theorem IsCopy.fixed_height {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {k i : ℕ} {c : ℝ} (hk : 0 < k)
    (hi : i < 2 ^ k) (h : IsCopy a k i c) :
    takagi a ((i : ℝ) / (2 ^ k - 1)) = c / (1 - a ^ k) := by
  have h2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hd : (0 : ℝ) < 2 ^ k - 1 := by linarith
  have hi' : (i : ℝ) ≤ 2 ^ k - 1 := by
    have h3 : ((i + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hi
    push_cast at h3
    linarith
  have hx : (i : ℝ) / (2 ^ k - 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg i) hd.le, (div_le_one hd).mpr hi'⟩
  have hfix : ((i : ℝ) + i / (2 ^ k - 1)) / 2 ^ k = i / (2 ^ k - 1) := by
    field_simp
    ring
  have hak : a ^ k < 1 := pow_lt_one₀ ha0 ha1 hk.ne'
  have key := h _ hx
  rw [hfix] at key
  rw [eq_div_iff (by linarith)]
  linear_combination key

/-- If `2 a` is a root of `x⁶ + x⁵ + x⁴ - x³ - x² - x - 1`, then column 120 of level 7 (binary
digits 1111000) is an exact copy of the whole graph. -/
theorem isCopy_seven {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hroot : (2 * a) ^ 6 + (2 * a) ^ 5 + (2 * a) ^ 4 - (2 * a) ^ 3 - (2 * a) ^ 2 - 2 * a - 1 = 0) :
    ∃ c : ℝ, IsCopy a 7 120 c := by
  refine ⟨1 / 16 + a / 8 + a ^ 2 / 4 + a ^ 3 / 2, fun u hu => ?_⟩
  have hu0 := hu.1
  have hu1 := hu.2
  have m6 : u / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m5 : u / 2 / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m4 : u / 2 / 2 / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m3 : (1 + u / 2 / 2 / 2) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m2 : (1 + (1 + u / 2 / 2 / 2) / 2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have m1 : (1 + (1 + (1 + u / 2 / 2 / 2) / 2) / 2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have e : (((120 : ℕ) : ℝ) + u) / 2 ^ 7 =
      (1 + (1 + (1 + (1 + u / 2 / 2 / 2) / 2) / 2) / 2) / 2 := by
    push_cast
    ring
  rw [e, takagi_half_right ha0.le ha1 m1, takagi_half_right ha0.le ha1 m2,
    takagi_half_right ha0.le ha1 m3, takagi_half_right ha0.le ha1 m4,
    takagi_half_left ha0.le ha1 m5, takagi_half_left ha0.le ha1 m6,
    takagi_half_left ha0.le ha1 hu]
  linear_combination (u / 128) * hroot

/-- Such a ratio exists between 0.54 and 0.545. -/
theorem exists_ratio_seven :
    ∃ a : ℝ, 27 / 50 < a ∧ a < 109 / 200 ∧
      (2 * a) ^ 6 + (2 * a) ^ 5 + (2 * a) ^ 4 - (2 * a) ^ 3 - (2 * a) ^ 2 - 2 * a - 1 = 0 := by
  have hp : Continuous fun x : ℝ => x ^ 6 + x ^ 5 + x ^ 4 - x ^ 3 - x ^ 2 - x - 1 := by
    fun_prop
  have h0 : (0 : ℝ) ∈ Set.Ioo
      ((fun x : ℝ => x ^ 6 + x ^ 5 + x ^ 4 - x ^ 3 - x ^ 2 - x - 1) (27 / 25))
      ((fun x : ℝ => x ^ 6 + x ^ 5 + x ^ 4 - x ^ 3 - x ^ 2 - x - 1) (109 / 100)) := by
    constructor <;> norm_num
  obtain ⟨β, hβ, hβ0⟩ :=
    intermediate_value_Ioo (by norm_num : (27 / 25 : ℝ) ≤ 109 / 100) hp.continuousOn h0
  refine ⟨β / 2, by linarith [hβ.1], by linarith [hβ.2], ?_⟩
  have h2 : 2 * (β / 2) = β := by ring
  rw [h2]
  exact hβ0

end Fractals
