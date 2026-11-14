/-
The fattest slice of the Takagi graph and its rate of growth.

`fattestSlice a n` is the largest number of columns of level `m + n`, inside one column of level
`m`, on which the Takagi function takes one common value. The maximum is over every level `m`,
every column and every value. This file proves that `fattestSlice a (n + k)` is at most
`fattestSlice a n * fattestSlice a k`, and that `log (fattestSlice a n) / n` therefore has a
limit, which is also its infimum.
-/
import Mathlib
import Fractals.Takagi

namespace Fractals

open Filter Topology

/-- The fattest slice of level `n`. -/
noncomputable def fattestSlice (a : ℝ) (n : ℕ) : ℕ :=
  sSup {c | ∃ m i : ℕ, ∃ y : ℝ, i < 2 ^ m ∧ c = graphSliceCount a m i n y}

/-- The set of counts of which `fattestSlice a n` is the supremum is bounded above. -/
theorem bddAbove_sliceCounts (a : ℝ) (n : ℕ) :
    BddAbove {c | ∃ m i : ℕ, ∃ y : ℝ, i < 2 ^ m ∧ c = graphSliceCount a m i n y} := by
  classical
  refine ⟨2 ^ n, ?_⟩
  rintro c ⟨m, i, y, -, rfl⟩
  unfold graphSliceCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The set of counts of which `fattestSlice a n` is the supremum is not empty. -/
theorem nonempty_sliceCounts (a : ℝ) (n : ℕ) :
    {c | ∃ m i : ℕ, ∃ y : ℝ, i < 2 ^ m ∧ c = graphSliceCount a m i n y}.Nonempty :=
  ⟨_, 0, 0, 0, by simp, rfl⟩

/-- A column does not change when its level and its number are written in another way. -/
theorem column_congr {N N' j j' : ℕ} (hN : N = N') (hj : j = j') : column N j = column N' j' := by
  subst hN hj
  rfl

/-- Column `2 ^ k * J + l` of level `N + k` lies inside column `J` of level `N`. -/
theorem column_add_subset {N k J l : ℕ} (hl : l < 2 ^ k) :
    column (N + k) (2 ^ k * J + l) ⊆ column N J := by
  intro x hx
  rw [mem_column_iff] at hx ⊢
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hl' : (l : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  push_cast at hx
  rw [pow_add] at hx
  obtain ⟨h1, h2⟩ := hx
  constructor
  · refine le_of_mul_le_mul_left ?_ hpow
    linarith
  · refine le_of_mul_le_mul_left ?_ hpow
    linarith

/-- A sum over `range (p * q)` is a double sum. -/
theorem sum_range_mul_eq (f : ℕ → ℕ) (p q : ℕ) :
    ∑ x ∈ Finset.range (p * q), f x =
      ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range q, f (j * q + l) := by
  induction p with
  | zero => simp
  | succ p ih => rw [add_mul, one_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- A value that is not taken on a column is not taken on a column inside it. -/
theorem graphSliceCount_eq_zero_of_notMem (a : ℝ) (N J k : ℕ) (y : ℝ)
    (hy : y ∉ takagi a '' column N J) : graphSliceCount a N J k y = 0 := by
  classical
  unfold graphSliceCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l hl hmem
  rw [Finset.mem_range] at hl
  exact hy (Set.image_mono (column_add_subset hl) hmem)

/-- The number of a column of level `m + n` inside column `i` of level `m` is below `2 ^ (m + n)`. -/
theorem index_lt_two_pow {m n i j : ℕ} (hi : i < 2 ^ m) (hj : j < 2 ^ n) :
    2 ^ n * i + j < 2 ^ (m + n) :=
  calc 2 ^ n * i + j < 2 ^ n * i + 2 ^ n := Nat.add_lt_add_left hj _
    _ = 2 ^ n * (i + 1) := by ring
    _ ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_left _ hi
    _ = 2 ^ (m + n) := by rw [pow_add, mul_comm]

theorem graphSliceCount_le_two_pow (a : ℝ) (m i n : ℕ) (y : ℝ) :
    graphSliceCount a m i n y ≤ 2 ^ n := by
  classical
  unfold graphSliceCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem graphSliceCount_le_fattestSlice (a : ℝ) {m i : ℕ} (hi : i < 2 ^ m) (n : ℕ) (y : ℝ) :
    graphSliceCount a m i n y ≤ fattestSlice a n :=
  le_csSup (bddAbove_sliceCounts a n) ⟨m, i, y, hi, rfl⟩

theorem fattestSlice_le_two_pow (a : ℝ) (n : ℕ) : fattestSlice a n ≤ 2 ^ n := by
  refine csSup_le (nonempty_sliceCounts a n) ?_
  rintro c ⟨m, i, y, -, rfl⟩
  exact graphSliceCount_le_two_pow a m i n y

theorem one_le_fattestSlice (a : ℝ) (n : ℕ) : 1 ≤ fattestSlice a n := by
  classical
  have h : 1 ≤ graphSliceCount a 0 0 n 0 := by
    unfold graphSliceCount
    refine Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨0, ?_⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by positivity), 0, ?_, takagi_zero a⟩
    rw [mem_column_iff]
    simp
  exact h.trans (graphSliceCount_le_fattestSlice a (by simp) n 0)

/-- A slice of level `n + k` is cut into its parts in the columns of level `n`. -/
theorem graphSliceCount_add (a : ℝ) (m i n k : ℕ) (y : ℝ) :
    graphSliceCount a m i (n + k) y =
      ∑ j ∈ Finset.range (2 ^ n), graphSliceCount a (m + n) (2 ^ n * i + j) k y := by
  classical
  unfold graphSliceCount
  simp only [Finset.card_filter]
  rw [pow_add, sum_range_mul_eq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  have e : column (m + (n + k)) (2 ^ n * 2 ^ k * i + (j * 2 ^ k + l)) =
      column (m + n + k) (2 ^ k * (2 ^ n * i + j) + l) :=
    column_congr (Nat.add_assoc m n k).symm (by ring)
  rw [e]

/-- The fattest slice is submultiplicative. -/
theorem fattestSlice_add_le (a : ℝ) (n k : ℕ) :
    fattestSlice a (n + k) ≤ fattestSlice a n * fattestSlice a k := by
  classical
  refine csSup_le (nonempty_sliceCounts a (n + k)) ?_
  rintro c ⟨m, i, y, hi, rfl⟩
  rw [graphSliceCount_add]
  calc ∑ j ∈ Finset.range (2 ^ n), graphSliceCount a (m + n) (2 ^ n * i + j) k y
      ≤ ∑ j ∈ Finset.range (2 ^ n),
          if y ∈ takagi a '' column (m + n) (2 ^ n * i + j) then fattestSlice a k else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        split_ifs with hy
        · exact graphSliceCount_le_fattestSlice a (index_lt_two_pow hi hj) k y
        · exact (graphSliceCount_eq_zero_of_notMem a _ _ k y hy).le
    _ = graphSliceCount a m i n y * fattestSlice a k := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        rfl
    _ ≤ fattestSlice a n * fattestSlice a k :=
        Nat.mul_le_mul_right _ (graphSliceCount_le_fattestSlice a hi n y)

/-- The rate of growth of the fattest slice exists, and it is the infimum of
`log (fattestSlice a n) / n`. -/
theorem exists_rate_fattestSlice (a : ℝ) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => Real.log (fattestSlice a n) / n) atTop (𝓝 L) ∧
      ∀ n : ℕ, 0 < n → L ≤ Real.log (fattestSlice a n) / n := by
  have hpos : ∀ n, (1 : ℝ) ≤ fattestSlice a n := fun n => by
    exact_mod_cast one_le_fattestSlice a n
  have hsub : Subadditive fun n : ℕ => Real.log (fattestSlice a n) := by
    intro p q
    show Real.log (fattestSlice a (p + q)) ≤
      Real.log (fattestSlice a p) + Real.log (fattestSlice a q)
    have h : (fattestSlice a (p + q) : ℝ) ≤ fattestSlice a p * fattestSlice a q := by
      exact_mod_cast fattestSlice_add_le a p q
    calc Real.log (fattestSlice a (p + q))
        ≤ Real.log (fattestSlice a p * fattestSlice a q) :=
          Real.log_le_log (zero_lt_one.trans_le (hpos (p + q))) h
      _ = Real.log (fattestSlice a p) + Real.log (fattestSlice a q) :=
          Real.log_mul (zero_lt_one.trans_le (hpos p)).ne' (zero_lt_one.trans_le (hpos q)).ne'
  have hbdd : BddBelow (Set.range fun n : ℕ => Real.log (fattestSlice a n) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (hpos n)) (Nat.cast_nonneg n)
  exact ⟨hsub.lim, hsub.tendsto_lim hbdd, fun n hn => hsub.lim_le_div hbdd hn.ne'⟩

/-- A bound `C * ρ ^ n` for every slice bounds the rate by `log ρ`. -/
theorem rate_le_log_of_bound (a : ℝ) {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (h : ∀ m i n : ℕ, i < 2 ^ m → ∀ y : ℝ, (graphSliceCount a m i n y : ℝ) ≤ C * ρ ^ n) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => Real.log (fattestSlice a n) / n) atTop (𝓝 L)) :
    L ≤ Real.log ρ := by
  have hpos : ∀ n, (1 : ℝ) ≤ fattestSlice a n := fun n => by
    exact_mod_cast one_le_fattestSlice a n
  have hbound : ∀ n, (fattestSlice a n : ℝ) ≤ C * ρ ^ n := by
    intro n
    obtain ⟨m, i, y, hi, hc⟩ := Nat.sSup_mem (nonempty_sliceCounts a n) (bddAbove_sliceCounts a n)
    have hc' : fattestSlice a n = graphSliceCount a m i n y := hc
    rw [hc']
    exact h m i n hi y
  have hlim : Tendsto (fun n : ℕ => Real.log C / n + Real.log ρ) atTop (𝓝 (0 + Real.log ρ)) :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).add tendsto_const_nhds
  rw [zero_add] at hlim
  refine le_of_tendsto_of_tendsto hL hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (fattestSlice a n) ≤ Real.log (C * ρ ^ n) :=
    Real.log_le_log (zero_lt_one.trans_le (hpos n)) (hbound n)
  rw [Real.log_mul hC.ne' (pow_pos hρ n).ne', Real.log_pow] at h1
  rw [div_le_iff₀ hn']
  have e : (Real.log C / n + Real.log ρ) * n = Real.log C + n * Real.log ρ := by
    field_simp
  rw [e]
  exact h1

end Fractals
