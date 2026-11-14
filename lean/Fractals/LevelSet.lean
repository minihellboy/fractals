/-
A large level set: with an exact copy and its mirror image, one height lies on `2 ^ j` columns
of level `j * k`, for every `j`. So the fattest slice grows at least like `2 ^ (n / k)`.
-/
import Mathlib
import Fractals.Takagi
import Fractals.Slices
import Fractals.Copies

namespace Fractals

open Filter Topology

/-! ### Copies of copies -/

/-- The numbers of the columns of level `j * k` that we get when we go `j` times into column `i`
of level `k` or into its mirror image, column `2 ^ k - 1 - i`. -/
def specialIndices (k i : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | j + 1 => ((specialIndices k i j).image fun idx => 2 ^ k * idx + i) ∪
      ((specialIndices k i j).image fun idx => 2 ^ k * idx + (2 ^ k - 1 - i))

@[simp]
theorem specialIndices_zero (k i : ℕ) : specialIndices k i 0 = {0} := rfl

theorem specialIndices_succ (k i j : ℕ) :
    specialIndices k i (j + 1) =
      ((specialIndices k i j).image fun idx => 2 ^ k * idx + i) ∪
        ((specialIndices k i j).image fun idx => 2 ^ k * idx + (2 ^ k - 1 - i)) := rfl

/-- A special index of step `j + 1` is `2 ^ k * p + i` or `2 ^ k * p + (2 ^ k - 1 - i)` for a
special index `p` of step `j`. -/
theorem mem_specialIndices_succ {k i j idx : ℕ} :
    idx ∈ specialIndices k i (j + 1) ↔
      (∃ p ∈ specialIndices k i j, 2 ^ k * p + i = idx) ∨
        (∃ p ∈ specialIndices k i j, 2 ^ k * p + (2 ^ k - 1 - i) = idx) := by
  rw [specialIndices_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image]

/-- The special indices of step `j` are numbers of columns of level `j * k`. -/
theorem specialIndices_lt {k i : ℕ} (hi : i < 2 ^ k) (j : ℕ) :
    ∀ idx ∈ specialIndices k i j, idx < 2 ^ (j * k) := by
  induction j with
  | zero =>
    intro idx hidx
    rw [specialIndices_zero, Finset.mem_singleton] at hidx
    subst hidx
    positivity
  | succ j ih =>
    have key : ∀ e : ℕ, e < 2 ^ k → ∀ p ∈ specialIndices k i j,
        2 ^ k * p + e < 2 ^ ((j + 1) * k) := by
      intro e he p hp
      have hp' := ih p hp
      calc 2 ^ k * p + e < 2 ^ k * p + 2 ^ k := Nat.add_lt_add_left he _
        _ = 2 ^ k * (p + 1) := by ring
        _ ≤ 2 ^ k * 2 ^ (j * k) := Nat.mul_le_mul_left _ hp'
        _ = 2 ^ ((j + 1) * k) := by rw [add_one_mul, pow_add, mul_comm]
    intro idx hidx
    rw [mem_specialIndices_succ] at hidx
    rcases hidx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact key i hi p hp
    · exact key _ (by omega) p hp

/-- There are `2 ^ j` special indices of step `j`. -/
theorem card_specialIndices {k i : ℕ} (hk : 0 < k) (hi : i < 2 ^ k) (j : ℕ) :
    (specialIndices k i j).card = 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hpos : 0 < 2 ^ k := by positivity
    have inj : ∀ e : ℕ, Function.Injective fun idx : ℕ => 2 ^ k * idx + e := by
      intro e p q hpq
      have hpq' : 2 ^ k * p = 2 ^ k * q := Nat.add_right_cancel hpq
      exact Nat.eq_of_mul_eq_mul_left hpos hpq'
    have hdisj : Disjoint ((specialIndices k i j).image fun idx => 2 ^ k * idx + i)
        ((specialIndices k i j).image fun idx => 2 ^ k * idx + (2 ^ k - 1 - i)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_image] at hx hx'
      obtain ⟨p, -, rfl⟩ := hx
      obtain ⟨q, -, hq⟩ := hx'
      have e1 : (2 ^ k * p + i) % 2 ^ k = i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have e2 : (2 ^ k * q + (2 ^ k - 1 - i)) % 2 ^ k = 2 ^ k - 1 - i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq, e1] at e2
      omega
    rw [specialIndices_succ, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (inj _), Finset.card_image_of_injective _ (inj _), ih,
      pow_succ]
    ring

/-- On a column with a special index of step `j`, the graph is a copy of the whole graph, scaled
by `a ^ (j * k)`, and the copy keeps the height `c / (1 - a ^ k)` in its place. -/
theorem takagi_specialIndices {a : ℝ} {k i : ℕ} {c : ℝ} (hak : a ^ k ≠ 1) (hi : i < 2 ^ k)
    (h : IsCopy a k i c) (j : ℕ) :
    ∀ idx ∈ specialIndices k i j, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      takagi a (((idx : ℝ) + u) / 2 ^ (j * k)) =
        c / (1 - a ^ k) * (1 - a ^ (j * k)) + a ^ (j * k) * takagi a u := by
  have h1 : (1 - a ^ k) ≠ 0 := sub_ne_zero.mpr (Ne.symm hak)
  induction j with
  | zero =>
    intro idx hidx u _
    rw [specialIndices_zero, Finset.mem_singleton] at hidx
    subst hidx
    simp
  | succ j ih =>
    have key : ∀ e : ℕ, e < 2 ^ k → IsCopy a k e c → ∀ p ∈ specialIndices k i j,
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          takagi a ((((2 ^ k * p + e : ℕ) : ℝ) + u) / 2 ^ ((j + 1) * k)) =
            c / (1 - a ^ k) * (1 - a ^ ((j + 1) * k)) + a ^ ((j + 1) * k) * takagi a u := by
      intro e he hE p hp u hu
      have hpk : (0 : ℝ) < 2 ^ k := by positivity
      have he' : (e : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast he
      have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
      have hv : ((e : ℝ) + u) / 2 ^ k ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith [hu.1]) hpk.le
        · rw [div_le_one hpk]
          linarith [hu.2]
      have hx : (((2 ^ k * p + e : ℕ) : ℝ) + u) / 2 ^ ((j + 1) * k) =
          ((p : ℝ) + ((e : ℝ) + u) / 2 ^ k) / 2 ^ (j * k) := by
        rw [add_one_mul, pow_add]
        push_cast
        field_simp
        ring
      rw [hx, ih p hp _ hv, hE u hu, add_one_mul, pow_add]
      field_simp
      ring
    intro idx hidx u hu
    rw [mem_specialIndices_succ] at hidx
    rcases hidx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact key i hi h p hp u hu
    · exact key _ (by omega) (h.mirror hi) p hp u hu

/-- The height `c / (1 - a ^ k)` is a value of the function on every column with a special
index. -/
theorem mem_image_column_specialIndices {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {k i : ℕ} {c : ℝ}
    (hk : 0 < k) (hi : i < 2 ^ k) (h : IsCopy a k i c) (j : ℕ) {idx : ℕ}
    (hidx : idx ∈ specialIndices k i j) :
    c / (1 - a ^ k) ∈ takagi a '' column (j * k) idx := by
  have hak : a ^ k < 1 := pow_lt_one₀ ha0 ha1 hk.ne'
  have hpk : (1 : ℝ) < 2 ^ k := one_lt_pow₀ (by norm_num) hk.ne'
  have hi' : (i : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hu0 : (i : ℝ) / (2 ^ k - 1) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hi0 (by linarith)
    · rw [div_le_one (by linarith)]
      linarith
  refine ⟨((idx : ℝ) + (i : ℝ) / (2 ^ k - 1)) / 2 ^ (j * k), add_div_mem_column hu0, ?_⟩
  rw [takagi_specialIndices hak.ne hi h j idx hidx _ hu0, h.fixed_height ha0 ha1 hk hi]
  ring

/-! ### The count -/

/-- The height `c / (1 - a ^ k)` lies on at least `2 ^ j` columns of level `j * k`. -/
theorem two_pow_le_graphSliceCount {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {k i : ℕ} {c : ℝ}
    (hk : 0 < k) (hi : i < 2 ^ k) (h : IsCopy a k i c) (j : ℕ) :
    2 ^ j ≤ graphSliceCount a 0 0 (j * k) (c / (1 - a ^ k)) := by
  classical
  unfold graphSliceCount
  rw [← card_specialIndices hk hi j]
  refine Finset.card_le_card fun idx hidx => ?_
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨specialIndices_lt hi j idx hidx, ?_⟩
  rw [column_congr (Nat.zero_add (j * k)) (show 2 ^ (j * k) * 0 + idx = idx by simp)]
  exact mem_image_column_specialIndices ha0 ha1 hk hi h j hidx

theorem two_pow_le_fattestSlice {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {k i : ℕ} {c : ℝ}
    (hk : 0 < k) (hi : i < 2 ^ k) (h : IsCopy a k i c) (j : ℕ) :
    2 ^ j ≤ fattestSlice a (j * k) :=
  (two_pow_le_graphSliceCount ha0 ha1 hk hi h j).trans
    (graphSliceCount_le_fattestSlice a (m := 0) (i := 0) (by simp) (j * k) _)

/-- The rate of growth of the fattest slice is at least `log 2 / k`. -/
theorem log_two_div_le_rate {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {k i : ℕ} {c : ℝ}
    (hk : 0 < k) (hi : i < 2 ^ k) (h : IsCopy a k i c) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => Real.log (fattestSlice a n) / n) atTop (𝓝 L)) :
    Real.log 2 / k ≤ L := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsub : Tendsto (fun j : ℕ => j * k) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hk) tendsto_id
  refine ge_of_tendsto (hL.comp hsub) ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : (2 : ℝ) ^ j ≤ fattestSlice a (j * k) := by
    exact_mod_cast two_pow_le_fattestSlice ha0 ha1 hk hi h j
  have h2 : Real.log ((2 : ℝ) ^ j) ≤ Real.log (fattestSlice a (j * k)) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  show Real.log 2 / k ≤ Real.log (fattestSlice a (j * k)) / ((j * k : ℕ) : ℝ)
  rw [Nat.cast_mul, div_le_div_iff₀ hk' (mul_pos hj' hk')]
  calc Real.log 2 * ((j : ℝ) * k) = (j : ℝ) * Real.log 2 * k := by ring
    _ ≤ Real.log (fattestSlice a (j * k)) * k := mul_le_mul_of_nonneg_right h2 hk'.le

end Fractals
