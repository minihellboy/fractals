/-
The formula of chapter 2 for the Takagi function with b = 2: the Assouad dimension of the graph
is `1 + L / log 2`, where `L` is the rate of growth of the fattest slice,
`L = lim log (fattestSlice a n) / n`.
-/
import Mathlib
import Fractals.Takagi
import Fractals.Slices
import Fractals.Assouad
import Fractals.FormulaCover

open Filter Topology

namespace Fractals

/-! The helper lemmas are in the namespace `Fractals.Formula`. -/

namespace Formula

/-- A slice of level `n` is cut into windows `j` levels down. At most `fattestSlice a j` windows
meet the line, so one of them holds a share of at least `1 / fattestSlice a j` of the count. -/
theorem exists_window (a : ℝ) {m i : ℕ} (hi : i < 2 ^ m) {j n : ℕ} (hjn : j ≤ n) (y : ℝ) :
    ∃ w < 2 ^ j, graphSliceCount a m i n y ≤
      fattestSlice a j * graphSliceCount a (m + j) (2 ^ j * i + w) (n - j) y := by
  classical
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (Finset.range (2 ^ j))
    (fun v => graphSliceCount a (m + j) (2 ^ j * i + v) (n - j) y)
    ⟨0, Finset.mem_range.mpr (by positivity)⟩
  refine ⟨w, Finset.mem_range.mp hw, ?_⟩
  have hn : j + (n - j) = n := Nat.add_sub_cancel' hjn
  calc graphSliceCount a m i n y = graphSliceCount a m i (j + (n - j)) y := by rw [hn]
    _ = ∑ v ∈ Finset.range (2 ^ j), graphSliceCount a (m + j) (2 ^ j * i + v) (n - j) y :=
        graphSliceCount_add a m i j (n - j) y
    _ ≤ ∑ v ∈ Finset.range (2 ^ j),
          if y ∈ takagi a '' column (m + j) (2 ^ j * i + v) then
            graphSliceCount a (m + j) (2 ^ j * i + w) (n - j) y else 0 := by
        refine Finset.sum_le_sum fun v hv => ?_
        split_ifs with hy
        · exact hmax v hv
        · exact (graphSliceCount_eq_zero_of_notMem a _ _ _ y hy).le
    _ = graphSliceCount a m i j y * graphSliceCount a (m + j) (2 ^ j * i + w) (n - j) y := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        rfl
    _ ≤ fattestSlice a j * graphSliceCount a (m + j) (2 ^ j * i + w) (n - j) y :=
        Nat.mul_le_mul_right _ (graphSliceCount_le_fattestSlice a hi j y)

/-- The fattest slice of level `n`, cut into windows `j` levels down. The window has level `m` at
least `j`. -/
theorem exists_fat_window (a : ℝ) {j n : ℕ} (hjn : j ≤ n) :
    ∃ m i : ℕ, ∃ y : ℝ, i < 2 ^ m ∧ j ≤ m ∧
      fattestSlice a n ≤ fattestSlice a j * graphSliceCount a m i (n - j) y := by
  obtain ⟨m, i, y, hi, hc⟩ := Nat.sSup_mem (nonempty_sliceCounts a n) (bddAbove_sliceCounts a n)
  have hc' : fattestSlice a n = graphSliceCount a m i n y := hc
  obtain ⟨w, hw, hle⟩ := exists_window a hi hjn y
  refine ⟨m + j, 2 ^ j * i + w, y, index_lt_two_pow hi hw, Nat.le_add_left j m, ?_⟩
  rw [hc']
  exact hle

/-- A linear function with a positive slope is not bounded above on the large whole numbers. -/
theorem false_of_linear_le {c D : ℝ} (hc : 0 < c) (N : ℕ) (h : ∀ u : ℕ, N ≤ u → c * u ≤ D) :
    False := by
  obtain ⟨k, hk⟩ := exists_nat_gt (D / c)
  have h1 := h (max N k) (le_max_left _ _)
  have h2 : (k : ℝ) ≤ (max N k : ℕ) := by exact_mod_cast le_max_right N k
  have h3 : D < c * k := by rwa [div_lt_iff₀ hc, mul_comm] at hk
  have h4 := mul_le_mul_of_nonneg_left h2 hc.le
  linarith

end Formula

/-- Below `1 + L / log 2` no number bounds the Assouad dimension of the Takagi graph. -/
theorem not_assouadDimLE_of_lt_rate {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => Real.log (fattestSlice a n) / n) atTop (𝓝 L))
    {s : ℝ} (hs : s < 1 + L / Real.log 2) :
    ¬ AssouadDimLE (graphOn (takagi a)) s := by
  rintro ⟨C, hC⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : ∀ n, (1 : ℝ) ≤ fattestSlice a n := fun n => by
    exact_mod_cast one_le_fattestSlice a n
  -- The constant is not negative.
  have hC0 : 0 ≤ C := by
    obtain ⟨F, hF, -⟩ := hC (0, takagi a 0) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ 1 1 one_pos le_rfl
    have hF' : (F.card : ℝ) ≤ C := by simpa using hF
    exact (Nat.cast_nonneg _).trans hF'
  -- The gap between the two sides.
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = L + Real.log 2 - s * Real.log 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    have h1 : s - 1 < L / Real.log 2 := by linarith
    rw [lt_div_iff₀ hlog2] at h1
    rw [hδ]
    linarith
  -- A number `p ≥ 1` with `(2 a) ^ (p + 1) ≥ 2`.
  have h2a : 1 < 2 * a := by linarith
  obtain ⟨p, hp1, hp2⟩ : ∃ p : ℕ, 1 ≤ p ∧ 2 ≤ (2 * a) ^ p :=
    ((eventually_ge_atTop 1).and
      ((tendsto_pow_atTop_atTop_of_one_lt h2a).eventually_ge_atTop 2)).exists
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hb : 1 ≤ (2 : ℝ) ^ p * a ^ (p + 1) := by
    have e : (2 * a) ^ (p + 1) = 2 * ((2 : ℝ) ^ p * a ^ (p + 1)) := by ring
    have h3 : 2 ≤ (2 * a) ^ (p + 1) := hp2.trans (pow_le_pow_right₀ h2a.le (Nat.le_succ p))
    linarith
  obtain ⟨ε, hε0, hεp⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * p = δ / 2 :=
    ⟨δ / (2 * p), by positivity, by field_simp⟩
  -- The rate is a lower bound, and eventually `L + ε` is an upper bound.
  obtain ⟨L', hL', hinf⟩ := exists_rate_fattestSlice a
  rw [tendsto_nhds_unique hL' hL] at hinf
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (show L < L + ε by linarith)))
  refine Formula.false_of_linear_le (c := δ / 2)
    (D := ε * (2 * p + 2) + Real.log 2 + Real.log C + s * Real.log 3) (by linarith) N
    fun u hu => ?_
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = p * (u + 2) + 2 := ⟨_, rfl⟩
  have hjN : N ≤ j := by
    have : u + 2 ≤ p * (u + 2) := Nat.le_mul_of_pos_left (u + 2) hp1
    omega
  have hjR : (j : ℝ) = p * (u + 2) + 2 := by rw [hj]; push_cast; ring
  obtain ⟨m, i, y, hi, hjm, hfat⟩ := Formula.exists_fat_window a (Nat.le_add_right j u)
  rw [Nat.add_sub_cancel_left] at hfat
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
  have htall : 4 ≤ (2 : ℝ) ^ (j + d) * a ^ (j + d + u) := by
    have e : (2 : ℝ) ^ (j + d) * a ^ (j + d + u) =
        4 * ((2 * a) ^ d * ((2 : ℝ) ^ p * a ^ (p + 1)) ^ (u + 2)) := by
      rw [hj]; ring
    rw [e]
    have h1 : 1 ≤ (2 * a) ^ d := one_le_pow₀ h2a.le
    have h2 : 1 ≤ ((2 : ℝ) ^ p * a ^ (p + 1)) ^ (u + 2) := one_le_pow₀ hb
    nlinarith
  have hcov := graphSliceCount_mul_le ha ha1 hC0 hC hi htall y
  -- The count in the window is positive.
  have hcnt : 0 < graphSliceCount a (j + d) i u y := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, mul_zero] at hfat
    have := one_le_fattestSlice a (j + u)
    omega
  have hcntR : (0 : ℝ) < graphSliceCount a (j + d) i u y := Nat.cast_pos.mpr hcnt
  have hfatR : (fattestSlice a (j + u) : ℝ) ≤
      fattestSlice a j * (graphSliceCount a (j + d) i u y : ℝ) := by exact_mod_cast hfat
  -- The four inequalities, in logarithms.
  have hA : L * ((j : ℝ) + u) ≤ Real.log (fattestSlice a (j + u)) := by
    have hn0 : (0 : ℝ) < ((j + u : ℕ) : ℝ) := by
      have : 0 < j + u := by omega
      exact_mod_cast this
    have h1 := hinf (j + u) (by omega)
    rw [le_div_iff₀ hn0] at h1
    push_cast at h1
    linarith
  have hB : Real.log (fattestSlice a (j + u)) ≤
      Real.log (fattestSlice a j) + Real.log (graphSliceCount a (j + d) i u y) := by
    rw [← Real.log_mul (zero_lt_one.trans_le (hpos j)).ne' hcntR.ne']
    exact Real.log_le_log (zero_lt_one.trans_le (hpos _)) hfatR
  have hB' : Real.log (fattestSlice a j) ≤ (L + ε) * j := by
    have hj0 : (0 : ℝ) < j := by
      have : 0 < j := by omega
      exact_mod_cast this
    have h1 := hN j hjN
    rw [div_lt_iff₀ hj0] at h1
    exact h1.le
  have hX : (0 : ℝ) < 3 * 2 ^ u := by positivity
  have hL0 : (0 : ℝ) < (graphSliceCount a (j + d) i u y : ℝ) * 2 ^ u := by positivity
  have hCpos : 0 < C := by
    rcases hC0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul, mul_zero] at hcov
      linarith
  have hD : Real.log (graphSliceCount a (j + d) i u y) + u * Real.log 2 ≤
      Real.log 2 + Real.log C + s * (Real.log 3 + u * Real.log 2) := by
    have h1 := Real.log_le_log hL0 hcov
    rw [Real.log_mul hcntR.ne' (by positivity), Real.log_pow,
      Real.log_mul two_ne_zero (by positivity), Real.log_mul hCpos.ne' (by positivity),
      Real.log_rpow hX, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    linarith
  rw [hjR] at hA hB'
  have e1 : ε * p * u = δ / 2 * u := by rw [hεp]
  have e2 : δ * u = (L + Real.log 2 - s * Real.log 2) * u := by rw [hδ]
  linarith

/-- Above `1 + L / log 2` every number bounds the Assouad dimension of the Takagi graph. -/
theorem assouadDimLE_of_rate_lt {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => Real.log (fattestSlice a n) / n) atTop (𝓝 L))
    {s : ℝ} (hs : 1 + L / Real.log 2 < s) :
    AssouadDimLE (graphOn (takagi a)) s := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL0 : 0 ≤ L := ge_of_tendsto' hL fun n =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast one_le_fattestSlice a n)) (Nat.cast_nonneg n)
  have hsL : L < (s - 1) * Real.log 2 := by
    have h1 : L / Real.log 2 < s - 1 := by linarith
    rwa [div_lt_iff₀ hlog2] at h1
  have hs1 : 0 ≤ s - 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (2 : ℝ) ^ (s - 1) := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ := by rw [hρ]; exact Real.one_le_rpow (by norm_num) hs1
  have hlogρ : Real.log ρ = (s - 1) * Real.log 2 := by rw [hρ]; exact Real.log_rpow two_pos _
  have hsρ : s = 1 + Real.logb 2 ρ := by
    rw [hρ, Real.logb_rpow two_pos (by norm_num)]
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hL.eventually (gt_mem_nhds (show L < Real.log ρ by linarith)))
  rw [hsρ]
  refine assouadDimLE_graph_takagi ha ha1 (C₀ := 2 ^ N) (by positivity) hρ1
    fun m i n hi y => ?_
  have h1 : (graphSliceCount a m i n y : ℝ) ≤ fattestSlice a n := by
    exact_mod_cast graphSliceCount_le_fattestSlice a hi n y
  refine h1.trans ?_
  have h4 : (1 : ℝ) ≤ ρ ^ n := one_le_pow₀ hρ1
  rcases le_or_gt n N with hn | hn
  · have h2 : (fattestSlice a n : ℝ) ≤ 2 ^ n := by exact_mod_cast fattestSlice_le_two_pow a n
    have h3 : (2 : ℝ) ^ n ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hn
    have h5 : (0 : ℝ) ≤ 2 ^ N := by positivity
    nlinarith
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
    have h2 := hN n hn.le
    rw [div_lt_iff₀ hn0] at h2
    have hS : (0 : ℝ) < fattestSlice a n :=
      zero_lt_one.trans_le (by exact_mod_cast one_le_fattestSlice a n)
    have h3 : (fattestSlice a n : ℝ) ≤ ρ ^ n := by
      rw [← Real.log_le_log_iff hS (by positivity), Real.log_pow]
      linarith
    have h5 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    nlinarith

/-- The formula of chapter 2 for the Takagi function with b = 2. The rate of growth `L` of the
fattest slice exists, and the Assouad dimension of the graph is `1 + L / log 2`: every larger
number bounds it, and no smaller number does. -/
theorem assouadDim_takagi_eq_rate {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => Real.log (fattestSlice a n) / n) atTop (𝓝 L) ∧
      (∀ s : ℝ, 1 + L / Real.log 2 < s → AssouadDimLE (graphOn (takagi a)) s) ∧
      (∀ s : ℝ, s < 1 + L / Real.log 2 → ¬ AssouadDimLE (graphOn (takagi a)) s) := by
  obtain ⟨L, hL, -⟩ := exists_rate_fattestSlice a
  exact ⟨L, hL, fun s hs => assouadDimLE_of_rate_lt ha ha1 hL hs,
    fun s hs => not_assouadDimLE_of_lt_rate ha ha1 hL hs⟩

end Fractals
