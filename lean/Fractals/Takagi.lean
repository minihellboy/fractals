/-
The Takagi function with a ratio `a`, its two halves, and the count of columns on a slice.

Everything here is about the function
  `takagi a x = ∑ a ^ j * tent (2 ^ j * x)`,
where `tent x` is the distance from `x` to the nearest whole number.
-/
import Mathlib

namespace Fractals

noncomputable section

/-- The distance from `x` to the nearest whole number. -/
def tent (x : ℝ) : ℝ := |x - round x|

/-- The Takagi function with ratio `a`. -/
def takagi (a x : ℝ) : ℝ := ∑' j : ℕ, a ^ j * tent (2 ^ j * x)

/-- A zoomed column of the Takagi graph: the function plus a tilt about the centre of `[0, 1]`. -/
def tilted (a t u : ℝ) : ℝ := takagi a u + t * (u - 1 / 2)

/-- The closed column number `k` of level `n`: the interval `[k / 2 ^ n, (k + 1) / 2 ^ n]`. -/
def column (n k : ℕ) : Set ℝ := Set.Icc ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n)

open Classical in
/-- The number of columns of level `n` on which `tilted a t` takes the value `z`. -/
def sliceCount (a : ℝ) (n : ℕ) (t z : ℝ) : ℕ :=
  ((Finset.range (2 ^ n)).filter fun k => z ∈ tilted a t '' column n k).card

open Classical in
/-- The number of columns of level `m + n` inside column `i` of level `m` on which the Takagi
function takes the value `y`. -/
def graphSliceCount (a : ℝ) (m i n : ℕ) (y : ℝ) : ℕ :=
  ((Finset.range (2 ^ n)).filter fun k => y ∈ takagi a '' column (m + n) (2 ^ n * i + k)).card

/-! ### The tent -/

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := abs_nonneg _

theorem tent_le_half (x : ℝ) : tent x ≤ 1 / 2 := abs_sub_round x

theorem tent_add_intCast (x : ℝ) (n : ℤ) : tent (x + n) = tent x := by
  unfold tent
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

/-- The tent is zero at every whole number. -/
theorem tent_intCast (n : ℤ) : tent (n : ℝ) = 0 := by
  simp [tent]

/-- The tent is zero at every power of two. -/
theorem tent_two_pow (j : ℕ) : tent (2 ^ j) = 0 := by
  have h := tent_intCast (2 ^ j)
  push_cast at h
  exact h

theorem tent_of_le_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : tent x = x := by
  unfold tent
  rw [abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨h0, by linarith⟩]
  exact min_eq_left (by linarith)

theorem tent_of_half_le {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) : tent x = 1 - x := by
  rcases h1.lt_or_eq with h | rfl
  · unfold tent
    rw [abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨by linarith, h⟩]
    exact min_eq_right (by linarith)
  · have h := tent_intCast 1
    push_cast at h
    rw [h]
    ring

/-- The tent changes by at most the distance between the two points. -/
theorem tent_le_add_abs (x y : ℝ) : tent x ≤ tent y + |x - y| := by
  unfold tent
  calc |x - round x| ≤ |x - round y| := round_le x (round y)
    _ = |(y - round y) + (x - y)| := by ring_nf
    _ ≤ |y - round y| + |x - y| := abs_add_le _ _

theorem continuous_tent : Continuous tent :=
  (LipschitzWith.of_le_add fun x y => by
    rw [Real.dist_eq]
    exact tent_le_add_abs x y).continuous

/-! ### The Takagi function -/

theorem takagi_term_nonneg {a : ℝ} (ha0 : 0 ≤ a) (x : ℝ) (j : ℕ) :
    0 ≤ a ^ j * tent (2 ^ j * x) :=
  mul_nonneg (pow_nonneg ha0 j) (tent_nonneg _)

theorem takagi_term_le {a : ℝ} (ha0 : 0 ≤ a) (x : ℝ) (j : ℕ) :
    a ^ j * tent (2 ^ j * x) ≤ a ^ j * (1 / 2) :=
  mul_le_mul_of_nonneg_left (tent_le_half _) (pow_nonneg ha0 j)

/-- The series that defines the Takagi function converges when `0 ≤ a < 1`. -/
theorem summable_takagi {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (x : ℝ) :
    Summable fun j : ℕ => a ^ j * tent (2 ^ j * x) :=
  Summable.of_nonneg_of_le (takagi_term_nonneg ha0 x) (takagi_term_le ha0 x)
    ((summable_geometric_of_lt_one ha0 ha1).mul_right _)

theorem continuous_takagi {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : Continuous (takagi a) := by
  show Continuous fun x => ∑' j : ℕ, a ^ j * tent (2 ^ j * x)
  refine continuous_tsum (u := fun j : ℕ => a ^ j * (1 / 2)) (fun j => ?_)
    ((summable_geometric_of_lt_one ha0 ha1).mul_right _) (fun j x => ?_)
  · exact continuous_const.mul (continuous_tent.comp (continuous_const.mul continuous_id))
  · rw [Real.norm_of_nonneg (takagi_term_nonneg ha0 x j)]
    exact takagi_term_le ha0 x j

theorem takagi_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (x : ℝ) : 0 ≤ takagi a x := by
  have _ := ha1
  exact tsum_nonneg (takagi_term_nonneg ha0 x)

theorem takagi_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (x : ℝ) :
    takagi a x ≤ 1 / (2 * (1 - a)) := by
  have h := (summable_takagi ha0 ha1 x).tsum_le_tsum (takagi_term_le ha0 x)
    ((summable_geometric_of_lt_one ha0 ha1).mul_right _)
  rw [tsum_mul_right, tsum_geometric_of_lt_one ha0 ha1] at h
  have h1a : (1 - a) ≠ 0 := by linarith
  calc takagi a x ≤ (1 - a)⁻¹ * (1 / 2) := h
    _ = 1 / (2 * (1 - a)) := by
      field_simp

theorem takagi_zero (a : ℝ) : takagi a 0 = 0 := by
  simp [takagi, tent]

theorem takagi_one (a : ℝ) : takagi a 1 = 0 := by
  simp [takagi, tent_two_pow]

theorem takagi_half {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : takagi a (1 / 2) = 1 / 2 := by
  have _ := ha0
  have _ := ha1
  unfold takagi
  rw [tsum_eq_single 0]
  · rw [pow_zero, pow_zero, one_mul, one_mul]
    exact tent_of_le_half (by norm_num) le_rfl
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have h : (2 : ℝ) ^ (k + 1) * (1 / 2) = 2 ^ k := by
      rw [pow_succ]
      ring
    rw [Nat.succ_eq_add_one, h, tent_two_pow, mul_zero]

/-- The left half of the graph is a copy of the whole graph, scaled by `a`, plus a line. -/
theorem takagi_half_left {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    takagi a (v / 2) = v / 2 + a * takagi a v := by
  unfold takagi
  rw [(summable_takagi ha0 ha1 (v / 2)).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · rw [pow_zero, pow_zero, one_mul, one_mul]
    exact tent_of_le_half (by linarith [hv.1]) (by linarith [hv.2])
  · congr 1
    funext j
    have h : (2 : ℝ) ^ (j + 1) * (v / 2) = 2 ^ j * v := by
      rw [pow_succ]
      ring
    rw [h, pow_succ]
    ring

/-- The right half of the graph is a copy of the whole graph, scaled by `a`, plus a line. -/
theorem takagi_half_right {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    takagi a ((1 + v) / 2) = (1 - v) / 2 + a * takagi a v := by
  unfold takagi
  rw [(summable_takagi ha0 ha1 ((1 + v) / 2)).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · rw [pow_zero, pow_zero, one_mul, one_mul,
      tent_of_half_le (by linarith [hv.1]) (by linarith [hv.2])]
    ring
  · congr 1
    funext j
    have h : (2 : ℝ) ^ (j + 1) * ((1 + v) / 2) = 2 ^ j * v + ((2 ^ j : ℤ) : ℝ) := by
      push_cast
      rw [pow_succ]
      ring
    rw [h, tent_add_intCast, pow_succ]
    ring

/-! ### Zoomed columns -/

theorem tilted_half_left {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    tilted a t (v / 2) = a * tilted a ((t + 1) / (2 * a)) v + (1 - t) / 4 := by
  unfold tilted
  rw [takagi_half_left ha0.le ha1 hv]
  field_simp
  ring

theorem tilted_half_right {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    tilted a t ((1 + v) / 2) = a * tilted a ((t - 1) / (2 * a)) v + (1 + t) / 4 := by
  unfold tilted
  rw [takagi_half_right ha0.le ha1 hv]
  field_simp
  ring

/-- On `[0, 1]` a zoomed column stays between `-|t| / 2` and `1 / (2 (1 - a)) + |t| / 2`. -/
theorem abs_tilted_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (t : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : |tilted a t u| ≤ 1 / (2 * (1 - a)) + |t| / 2 := by
  unfold tilted
  have h1 : |takagi a u| ≤ 1 / (2 * (1 - a)) := by
    rw [abs_of_nonneg (takagi_nonneg ha0 ha1 u)]
    exact takagi_le ha0 ha1 u
  have h2 : |t * (u - 1 / 2)| ≤ |t| / 2 := by
    rw [abs_mul]
    have h3 : |u - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    calc |t| * |u - 1 / 2| ≤ |t| * (1 / 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg t)
      _ = |t| / 2 := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- One step of the zoom keeps the tilt inside the bound `1 / (2 a - 1)`. -/
theorem abs_tilt_step_le {a t : ℝ} (ha : 1 / 2 < a) (ht : |t| ≤ 1 / (2 * a - 1)) {s : ℝ}
    (hs : |s| ≤ 1) : |(t + s) / (2 * a)| ≤ 1 / (2 * a - 1) := by
  have h2a : 0 < 2 * a := by linarith
  have hT : 0 < 2 * a - 1 := by linarith
  rw [abs_div, abs_of_pos h2a, div_le_iff₀ h2a]
  calc |t + s| ≤ |t| + |s| := abs_add_le _ _
    _ ≤ 1 / (2 * a - 1) + 1 := add_le_add ht hs
    _ = 1 / (2 * a - 1) * (2 * a) := by
      field_simp
      ring

/-- Every column of the graph is a zoomed column, scaled by `a ^ m` and moved up or down. -/
theorem exists_tilt {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) (m i : ℕ) (hi : i < 2 ^ m) :
    ∃ t c : ℝ, |t| ≤ 1 / (2 * a - 1) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, takagi a ((i + u) / 2 ^ m) = c + a ^ m * tilted a t u := by
  have ha0 : 0 < a := by linarith
  have hT : 0 < 2 * a - 1 := by linarith
  induction m generalizing i with
  | zero =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    refine ⟨0, 0, ?_, fun u _ => ?_⟩
    · rw [abs_zero]
      positivity
    · simp [tilted]
  | succ m ih =>
    have hi' : i / 2 < 2 ^ m := by
      rw [pow_succ] at hi
      omega
    obtain ⟨t, c, ht, h⟩ := ih (i / 2) hi'
    rcases Nat.mod_two_eq_zero_or_one i with he | he
    · refine ⟨(t + 1) / (2 * a), c + a ^ m * ((1 - t) / 4), ?_, fun u hu => ?_⟩
      · exact abs_tilt_step_le ha ht (by simp)
      · have hu' : u / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hi2 : (i : ℝ) = 2 * ((i / 2 : ℕ) : ℝ) := by
          have h2 : i = 2 * (i / 2) := by omega
          exact_mod_cast h2
        have hx : ((i : ℝ) + u) / 2 ^ (m + 1) = (((i / 2 : ℕ) : ℝ) + u / 2) / 2 ^ m := by
          rw [hi2, pow_succ]
          field_simp
        rw [hx, h _ hu', tilted_half_left ha0 ha1 t hu, pow_succ]
        ring
    · refine ⟨(t - 1) / (2 * a), c + a ^ m * ((1 + t) / 4), ?_, fun u hu => ?_⟩
      · rw [sub_eq_add_neg]
        exact abs_tilt_step_le ha ht (by simp)
      · have hu' : (1 + u) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hi2 : (i : ℝ) = 2 * ((i / 2 : ℕ) : ℝ) + 1 := by
          have h2 : i = 2 * (i / 2) + 1 := by omega
          exact_mod_cast h2
        have hx : ((i : ℝ) + u) / 2 ^ (m + 1) = (((i / 2 : ℕ) : ℝ) + (1 + u) / 2) / 2 ^ m := by
          rw [hi2, pow_succ]
          field_simp
          ring
        rw [hx, h _ hu', tilted_half_right ha0 ha1 t hu, pow_succ]
        ring

/-! ### Columns -/

/-- A point lies in column `k` of level `n` when `2 ^ n` times the point lies in `[k, k + 1]`. -/
theorem mem_column_iff {n k : ℕ} {x : ℝ} :
    x ∈ column n k ↔ (k : ℝ) ≤ 2 ^ n * x ∧ 2 ^ n * x ≤ k + 1 := by
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  unfold column
  rw [Set.mem_Icc, div_le_iff₀' hpow, le_div_iff₀' hpow]

/-- The columns of level `n` with number below `2 ^ n` lie in `[0, 1]`. -/
theorem column_subset_Icc {n k : ℕ} (hk : k < 2 ^ n) : column n k ⊆ Set.Icc (0 : ℝ) 1 := by
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have hk' : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  intro x hx
  rw [mem_column_iff] at hx
  constructor
  · by_contra hneg
    have : 2 ^ n * x < 0 := mul_neg_of_pos_of_neg hpow (not_le.mp hneg)
    linarith [hx.1]
  · by_contra hneg
    have : 2 ^ n * 1 < 2 ^ n * x := mul_lt_mul_of_pos_left (not_le.mp hneg) hpow
    linarith [hx.2]

/-- The point `(i + u) / 2 ^ m` lies in column `i` of level `m` when `u` lies in `[0, 1]`. -/
theorem add_div_mem_column {m i : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ((i : ℝ) + u) / 2 ^ m ∈ column m i := by
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  rw [mem_column_iff, mul_div_cancel₀ _ hpow.ne']
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Every point of column `i` of level `m` is `(i + u) / 2 ^ m` for some `u` in `[0, 1]`. -/
theorem exists_of_mem_column {m i : ℕ} {x : ℝ} (hx : x ∈ column m i) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, x = ((i : ℝ) + u) / 2 ^ m := by
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  rw [mem_column_iff] at hx
  refine ⟨2 ^ m * x - i, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  rw [eq_div_iff hpow.ne']
  ring

/-- The left half of column `k` of level `n` is column `k` of level `n + 1`. -/
theorem half_mem_column_succ {n k : ℕ} {v : ℝ} : v / 2 ∈ column (n + 1) k ↔ v ∈ column n k := by
  have h : (2 : ℝ) ^ (n + 1) * (v / 2) = 2 ^ n * v := by
    rw [pow_succ]
    ring
  rw [mem_column_iff, mem_column_iff, h]

/-- The right half copy of column `k` of level `n` is column `2 ^ n + k` of level `n + 1`. -/
theorem half_add_mem_column_succ {n k : ℕ} {v : ℝ} :
    (1 + v) / 2 ∈ column (n + 1) (2 ^ n + k) ↔ v ∈ column n k := by
  have h : (2 : ℝ) ^ (n + 1) * ((1 + v) / 2) = 2 ^ n + 2 ^ n * v := by
    rw [pow_succ]
    ring
  rw [mem_column_iff, mem_column_iff, h]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The Takagi function rises or falls by at least `a ^ m / 2` on each column of level `m`. -/
theorem takagi_column_osc_ge {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) (m i : ℕ) (hi : i < 2 ^ m) :
    ∃ x ∈ column m i, ∃ x' ∈ column m i, a ^ m / 2 ≤ takagi a x' - takagi a x := by
  have ha0 : 0 < a := by linarith
  obtain ⟨t, c, -, h⟩ := exists_tilt ha ha1 m i hi
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have mh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 := h 0 m0
  have hh := h (1 / 2) mh
  have h1 := h 1 m1
  have t0 : tilted a t 0 = -t / 2 := by
    unfold tilted
    rw [takagi_zero]
    ring
  have th : tilted a t (1 / 2) = 1 / 2 := by
    unfold tilted
    rw [takagi_half ha0.le ha1]
    ring
  have t1 : tilted a t 1 = t / 2 := by
    unfold tilted
    rw [takagi_one]
    ring
  rw [t0] at h0
  rw [th] at hh
  rw [t1] at h1
  have hapow : 0 < a ^ m := pow_pos ha0 m
  rcases le_total 0 t with ht | ht
  · refine ⟨_, add_div_mem_column m0, _, add_div_mem_column mh, ?_⟩
    rw [hh, h0]
    nlinarith [mul_nonneg hapow.le ht]
  · refine ⟨_, add_div_mem_column m1, _, add_div_mem_column mh, ?_⟩
    rw [hh, h1]
    nlinarith [mul_nonneg hapow.le (neg_nonneg.mpr ht)]

/-- The Takagi function changes by at most a fixed multiple of `a ^ m` on each column of
level `m`. -/
theorem takagi_column_osc_le {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) (m i : ℕ) (hi : i < 2 ^ m)
    {x x' : ℝ} (hx : x ∈ column m i) (hx' : x' ∈ column m i) :
    |takagi a x' - takagi a x| ≤ (1 / (1 - a) + 1 / (2 * a - 1)) * a ^ m := by
  have ha0 : 0 < a := by linarith
  obtain ⟨t, c, ht, h⟩ := exists_tilt ha ha1 m i hi
  obtain ⟨u, hu, rfl⟩ := exists_of_mem_column hx
  obtain ⟨u', hu', rfl⟩ := exists_of_mem_column hx'
  rw [h u hu, h u' hu']
  have e : c + a ^ m * tilted a t u' - (c + a ^ m * tilted a t u) =
      (tilted a t u' - tilted a t u) * a ^ m := by ring
  rw [e, abs_mul, abs_of_pos (pow_pos ha0 m)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos ha0 m).le
  have b1 := abs_le.mp (abs_tilted_le ha0.le ha1 t hu)
  have b2 := abs_le.mp (abs_tilted_le ha0.le ha1 t hu')
  have h1a : (1 - a) ≠ 0 := by linarith
  have e2 : 1 / (2 * (1 - a)) = 1 / (1 - a) / 2 := by
    field_simp
  rw [e2] at b1 b2
  exact abs_le.mpr ⟨by linarith [b1.1, b1.2, b2.1, b2.2], by linarith [b1.1, b1.2, b2.1, b2.2]⟩

/-! ### The count of columns on a slice -/

/-- A value on a left column of level `n + 1` is a value on a column of level `n`. -/
theorem mem_image_column_left {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) (t z : ℝ) {k : ℕ}
    (hk : k < 2 ^ n) :
    z ∈ tilted a t '' column (n + 1) k ↔
      (z - (1 - t) / 4) / a ∈ tilted a ((t + 1) / (2 * a)) '' column n k := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v, x = v / 2 := ⟨2 * x, by ring⟩
    rw [half_mem_column_succ] at hx
    refine ⟨v, hx, ?_⟩
    rw [tilted_half_left ha0 ha1 t (column_subset_Icc hk hx)]
    field_simp
    ring
  · rintro ⟨v, hv, hz⟩
    refine ⟨v / 2, half_mem_column_succ.mpr hv, ?_⟩
    rw [tilted_half_left ha0 ha1 t (column_subset_Icc hk hv), hz]
    field_simp
    ring

/-- A value on a right column of level `n + 1` is a value on a column of level `n`. -/
theorem mem_image_column_right {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) (t z : ℝ) {k : ℕ}
    (hk : k < 2 ^ n) :
    z ∈ tilted a t '' column (n + 1) (2 ^ n + k) ↔
      (z - (1 + t) / 4) / a ∈ tilted a ((t - 1) / (2 * a)) '' column n k := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v, x = (1 + v) / 2 := ⟨2 * x - 1, by ring⟩
    rw [half_add_mem_column_succ] at hx
    refine ⟨v, hx, ?_⟩
    rw [tilted_half_right ha0 ha1 t (column_subset_Icc hk hx)]
    field_simp
    ring
  · rintro ⟨v, hv, hz⟩
    refine ⟨(1 + v) / 2, half_add_mem_column_succ.mpr hv, ?_⟩
    rw [tilted_half_right ha0 ha1 t (column_subset_Icc hk hv), hz]
    field_simp
    ring

/-- The count at level `n + 1` is the sum of the counts at level `n` in the two halves. -/
theorem sliceCount_succ {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) (t z : ℝ) :
    sliceCount a (n + 1) t z =
      sliceCount a n ((t + 1) / (2 * a)) ((z - (1 - t) / 4) / a) +
        sliceCount a n ((t - 1) / (2 * a)) ((z - (1 + t) / 4) / a) := by
  classical
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  unfold sliceCount
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, h2, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact if_congr (mem_image_column_left ha0 ha1 n t z hk) rfl rfl
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact if_congr (mem_image_column_right ha0 ha1 n t z hk) rfl rfl

theorem sliceCount_zero_le (a t z : ℝ) : sliceCount a 0 t z ≤ 1 := by
  classical
  unfold sliceCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- A value outside the range of the zoomed column lies on no column. -/
theorem sliceCount_eq_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ) (t z : ℝ)
    (h : 1 / (2 * (1 - a)) + |t| / 2 < |z|) : sliceCount a n t z = 0 := by
  classical
  unfold sliceCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro k hk ⟨x, hx, rfl⟩
  rw [Finset.mem_range] at hk
  exact absurd (abs_tilted_le ha0 ha1 t (column_subset_Icc hk hx)) (not_le.mpr h)

/-- A slice of a column of the graph is a slice of a zoomed column. -/
theorem graphSliceCount_eq_sliceCount {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) (m i n : ℕ)
    (hi : i < 2 ^ m) (y : ℝ) :
    ∃ t z : ℝ, |t| ≤ 1 / (2 * a - 1) ∧ graphSliceCount a m i n y = sliceCount a n t z := by
  classical
  have ha0 : 0 < a := by linarith
  obtain ⟨t, c, ht, h⟩ := exists_tilt ha ha1 m i hi
  refine ⟨t, (y - c) / a ^ m, ht, ?_⟩
  unfold graphSliceCount sliceCount
  congr 1
  refine Finset.filter_congr fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hapow : a ^ m ≠ 0 := (pow_pos ha0 m).ne'
  have hpm : (0 : ℝ) < 2 ^ m := by positivity
  have key : ∀ u : ℝ, ((i : ℝ) + u) / 2 ^ m ∈ column (m + n) (2 ^ n * i + k) ↔ u ∈ column n k := by
    intro u
    have e : (2 : ℝ) ^ (m + n) * (((i : ℝ) + u) / 2 ^ m) = 2 ^ n * i + 2 ^ n * u := by
      rw [pow_add]
      field_simp
    rw [mem_column_iff, mem_column_iff, e]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, rfl⟩ : ∃ u, x = ((i : ℝ) + u) / 2 ^ m :=
      ⟨2 ^ m * x - i, by rw [eq_div_iff hpm.ne']; ring⟩
    rw [key] at hx
    refine ⟨u, hx, ?_⟩
    rw [h u (column_subset_Icc hk hx)]
    field_simp
    ring
  · rintro ⟨u, hu, hz⟩
    refine ⟨((i : ℝ) + u) / 2 ^ m, (key u).mpr hu, ?_⟩
    rw [h u (column_subset_Icc hk hu), hz]
    field_simp
    ring

end

end Fractals
