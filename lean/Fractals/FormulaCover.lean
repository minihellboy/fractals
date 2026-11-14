/-
Many points of the Takagi graph in one ball. In a column of level `m` whose subcolumns of level
`m + n` are tall, every subcolumn that meets a horizontal line crosses the ball from the line up
or down, and gives `2 ^ n` points of the graph that are far from each other.
-/
import Mathlib
import Fractals.Takagi
import Fractals.Assouad
import Fractals.Copies
import Fractals.AssouadLower

namespace Fractals

/-! The helper lemmas are in the namespace `Fractals.FormulaCover`. -/

namespace FormulaCover

/-- Subcolumn `k` of column `i` has a number below `2 ^ (m + n)`. -/
theorem sub_lt {m i n k : ℕ} (hi : i < 2 ^ m) (hk : k < 2 ^ n) : 2 ^ n * i + k < 2 ^ (m + n) := by
  calc 2 ^ n * i + k < 2 ^ n * i + 2 ^ n := by omega
    _ = 2 ^ n * (i + 1) := by ring
    _ ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_left _ hi
    _ = 2 ^ (m + n) := by rw [pow_add, mul_comm]

/-- A subcolumn of column `i` of level `m` lies in column `i`. -/
theorem sub_mem {m i n k : ℕ} {x : ℝ} (hk : k < 2 ^ n) (hx : x ∈ column (m + n) (2 ^ n * i + k)) :
    x ∈ column m i := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hkR : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [mem_column_iff] at hx ⊢
  push_cast at hx
  rw [pow_add] at hx
  have e : (2 : ℝ) ^ m * 2 ^ n * x = 2 ^ n * (2 ^ m * x) := by ring
  rw [e] at hx
  constructor
  · have h1 : (2 : ℝ) ^ n * i ≤ 2 ^ n * (2 ^ m * x) := by linarith [hx.1]
    exact le_of_mul_le_mul_left h1 h2n
  · have h1 : (2 : ℝ) ^ n * (2 ^ m * x) ≤ 2 ^ n * ((i : ℝ) + 1) := by
      have e2 : (2 : ℝ) ^ n * ((i : ℝ) + 1) = 2 ^ n * i + 2 ^ n := by ring
      rw [e2]
      linarith [hx.2]
    exact le_of_mul_le_mul_left h1 h2n

/-- Two points of one column of level `N` are at most `1 / 2 ^ N` apart. -/
theorem abs_sub_le_of_mem_column {N j : ℕ} {x x' : ℝ} (hx : x ∈ column N j)
    (hx' : x' ∈ column N j) : |x - x'| ≤ 1 / 2 ^ N := by
  unfold column at hx hx'
  rw [Set.mem_Icc] at hx hx'
  have e : ((j : ℝ) + 1) / 2 ^ N = (j : ℝ) / 2 ^ N + 1 / 2 ^ N := by ring
  rw [e] at hx hx'
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]

/-- Points of two columns of level `N` that are not neighbours are at least `1 / 2 ^ N` apart. -/
theorem le_abs_sub_of_mem_column {N j j' : ℕ} {x x' : ℝ} (hx : x ∈ column N j)
    (hx' : x' ∈ column N j') (h : j + 2 ≤ j') : 1 / 2 ^ N ≤ |x - x'| := by
  rw [mem_column_iff] at hx hx'
  have h' : (j : ℝ) + 2 ≤ j' := by exact_mod_cast h
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  rw [div_le_iff₀ h2]
  have e : (x' - x) * 2 ^ N = 2 ^ N * x' - 2 ^ N * x := by ring
  rw [e]
  linarith [hx.2, hx'.1]

/-- If a tall subcolumn meets the line at height `y`, then all heights from `y` up to
`y + 1 / 2 ^ m`, or all heights from `y` down to `y - 1 / 2 ^ m`, are values on the subcolumn. -/
theorem exists_sign_column {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {m i n k : ℕ}
    (hi : i < 2 ^ m) (hk : k < 2 ^ n) (htall : 4 ≤ 2 ^ m * a ^ (m + n)) {y : ℝ}
    (hy : y ∈ takagi a '' column (m + n) (2 ^ n * i + k)) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ v ∈ Set.Icc (0 : ℝ) (1 / 2 ^ m),
      ∃ x ∈ column (m + n) (2 ^ n * i + k), takagi a x = y + σ * v := by
  have ha0 : 0 < a := by linarith
  have hf : Continuous (takagi a) := continuous_takagi ha0.le ha1
  obtain ⟨x1, hx1, x2, hx2, hosc⟩ := takagi_column_osc_ge ha ha1 (m + n) _ (sub_lt hi hk)
  obtain ⟨x0, hx0, rfl⟩ := hy
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have h2R : 2 * (1 / 2 ^ m) ≤ a ^ (m + n) / 2 := by
    rw [show 2 * (1 / (2 : ℝ) ^ m) = 2 / 2 ^ m by ring, div_le_div_iff₀ h2m (by norm_num)]
    linarith
  rcases le_or_gt (takagi a x0 + 1 / 2 ^ m) (takagi a x2) with hup | hdown
  · refine ⟨1, by simp, fun v hv => ?_⟩
    have hmem : takagi a x0 + 1 * v ∈ Set.uIcc (takagi a x0) (takagi a x2) := by
      rw [Set.mem_uIcc]
      left
      constructor <;> linarith [hv.1, hv.2]
    obtain ⟨u, hu, hfu⟩ := intermediate_value_uIcc hf.continuousOn hmem
    exact ⟨u, Set.uIcc_subset_Icc hx0 hx2 hu, hfu⟩
  · refine ⟨-1, by simp, fun v hv => ?_⟩
    have hmem : takagi a x0 + -1 * v ∈ Set.uIcc (takagi a x0) (takagi a x1) := by
      rw [Set.mem_uIcc]
      right
      constructor <;> linarith [hv.1, hv.2]
    obtain ⟨u, hu, hfu⟩ := intermediate_value_uIcc hf.continuousOn hmem
    exact ⟨u, Set.uIcc_subset_Icc hx0 hx1 hu, hfu⟩

/-- The bound for a set of subcolumns that meet the line and are not neighbours. -/
theorem card_mul_le {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {s C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ graphOn (takagi a), ∀ r R : ℝ, 0 < r → r ≤ R →
      ∃ F : Finset (ℝ × ℝ), (F.card : ℝ) ≤ C * (R / r) ^ s ∧
        graphOn (takagi a) ∩ Metric.closedBall p R ⊆ ⋃ q ∈ F, Metric.closedBall q r)
    {m i n : ℕ} (hi : i < 2 ^ m) (htall : 4 ≤ 2 ^ m * a ^ (m + n)) (y : ℝ) (P : Finset ℕ)
    (hP : ∀ k ∈ P, k < 2 ^ n ∧ y ∈ takagi a '' column (m + n) (2 ^ n * i + k))
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, k ≠ k' → k + 2 ≤ k' ∨ k' + 2 ≤ k) :
    (P.card : ℝ) * 2 ^ n ≤ C * (3 * 2 ^ n) ^ s := by
  rcases P.eq_empty_or_nonempty with hPe | ⟨k0, hk0⟩
  · rw [hPe, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg hC0 (Real.rpow_nonneg (by positivity) s)
  obtain ⟨hk0lt, x0, hx0, hfx0⟩ := hP k0 hk0
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  -- the signs
  have hσ : ∀ k : ℕ, ∃ σ : ℝ, |σ| = 1 ∧ (k ∈ P → ∀ v ∈ Set.Icc (0 : ℝ) (1 / 2 ^ m),
      ∃ x ∈ column (m + n) (2 ^ n * i + k), takagi a x = y + σ * v) := by
    intro k
    by_cases hk : k ∈ P
    · obtain ⟨σ, h1, h2⟩ := exists_sign_column ha ha1 hi (hP k hk).1 htall (hP k hk).2
      exact ⟨σ, h1, fun _ => h2⟩
    · exact ⟨1, by simp, fun h => absurd h hk⟩
  choose σ hσ1 hσ2 using hσ
  -- the step in height
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 2 ^ (m + n) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]
    positivity
  have hlε : ∀ l : ℕ, l < 2 ^ n → (l : ℝ) * ε ≤ 1 / 2 ^ m := by
    intro l hl
    have hlR : (l : ℝ) ≤ 2 ^ n := by exact_mod_cast hl.le
    calc (l : ℝ) * ε ≤ 2 ^ n * ε := mul_le_mul_of_nonneg_right hlR hεpos.le
      _ = 1 / 2 ^ m := by
        rw [hε, pow_add]
        field_simp
  -- the points
  have hpt : ∀ k l : ℕ, ∃ x : ℝ, k ∈ P → l < 2 ^ n →
      x ∈ column (m + n) (2 ^ n * i + k) ∧ takagi a x = y + σ k * (l * ε) := by
    intro k l
    by_cases hk : k ∈ P
    · by_cases hl : l < 2 ^ n
      · obtain ⟨x, hx, hfx⟩ :=
          hσ2 k hk ((l : ℝ) * ε) ⟨mul_nonneg (Nat.cast_nonneg l) hεpos.le, hlε l hl⟩
        exact ⟨x, fun _ _ => ⟨hx, hfx⟩⟩
      · exact ⟨0, fun _ h => absurd h hl⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose z hz using hpt
  -- the centre and the radii
  have hp : ((x0, y) : ℝ × ℝ) ∈ graphOn (takagi a) := by
    refine ⟨x0, column_subset_Icc (sub_lt hi hk0lt) hx0, ?_⟩
    show (x0, takagi a x0) = (x0, y)
    rw [hfx0]
  have hr : (0 : ℝ) < 1 / (3 * 2 ^ (m + n)) := by positivity
  have hrR : 1 / (3 * 2 ^ (m + n)) ≤ 1 / (2 : ℝ) ^ m := by
    rw [pow_add]
    apply one_div_le_one_div_of_le h2m
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h1 h2m.le]
  obtain ⟨F, hF1, hF2⟩ := hC (x0, y) hp _ _ hr hrR
  -- the points are on the graph and in the ball
  have hmem : ∀ t ∈ P ×ˢ Finset.range (2 ^ n),
      (fun t : ℕ × ℕ => (z t.1 t.2, takagi a (z t.1 t.2))) t ∈
        graphOn (takagi a) ∩ Metric.closedBall (x0, y) (1 / 2 ^ m) := by
    rintro ⟨k, l⟩ hs
    rw [Finset.mem_product, Finset.mem_range] at hs
    obtain ⟨hzc, hfz⟩ := hz k l hs.1 hs.2
    have hkl := (hP k hs.1).1
    refine ⟨⟨z k l, column_subset_Icc (sub_lt hi hkl) hzc, rfl⟩, ?_⟩
    show (z k l, takagi a (z k l)) ∈ Metric.closedBall (x0, y) (1 / 2 ^ m)
    rw [Metric.mem_closedBall]
    refine AssouadLower.dist_pair_le ?_ ?_
    · exact abs_sub_le_of_mem_column (sub_mem hkl hzc) (sub_mem hk0lt hx0)
    · rw [hfz, show y + σ k * ((l : ℝ) * ε) - y = σ k * ((l : ℝ) * ε) by ring, abs_mul,
        hσ1, one_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg l) hεpos.le)]
      exact hlε l hs.2
  -- two different points are far from each other
  have hr2 : 2 * (1 / (3 * 2 ^ (m + n))) < ε := by
    have e : 2 * (1 / (3 * (2 : ℝ) ^ (m + n))) = 2 / 3 * ε := by
      rw [hε]
      ring
    rw [e]
    linarith
  have hsepq : ∀ t ∈ P ×ˢ Finset.range (2 ^ n), ∀ t' ∈ P ×ˢ Finset.range (2 ^ n), t ≠ t' →
      2 * (1 / (3 * 2 ^ (m + n))) <
        dist ((fun t : ℕ × ℕ => (z t.1 t.2, takagi a (z t.1 t.2))) t)
          ((fun t : ℕ × ℕ => (z t.1 t.2, takagi a (z t.1 t.2))) t') := by
    rintro ⟨k, l⟩ hs ⟨k', l'⟩ hs' hne
    rw [Finset.mem_product, Finset.mem_range] at hs hs'
    obtain ⟨hzc, hfz⟩ := hz k l hs.1 hs.2
    obtain ⟨hzc', hfz'⟩ := hz k' l' hs'.1 hs'.2
    show 2 * (1 / (3 * 2 ^ (m + n))) <
      dist (z k l, takagi a (z k l)) (z k' l', takagi a (z k' l'))
    by_cases hkk : k = k'
    · subst hkk
      have hll : l ≠ l' := fun h => hne (by rw [h])
      refine AssouadLower.lt_dist_pair_right (hr2.trans_le ?_)
      have e : y + σ k * ((l : ℝ) * ε) - (y + σ k * ((l' : ℝ) * ε)) =
          σ k * (((l : ℝ) - l') * ε) := by ring
      rw [hfz, hfz', e, abs_mul, hσ1, one_mul, abs_mul, abs_of_pos hεpos]
      have h1 : (1 : ℝ) ≤ |(l : ℝ) - l'| := by
        rcases Nat.lt_or_gt_of_ne hll with h | h
        · have h2 : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have h2 : (l' : ℝ) + 1 ≤ l := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
      exact le_mul_of_one_le_left hεpos.le h1
    · refine AssouadLower.lt_dist_pair_left (hr2.trans_le ?_)
      rw [hε]
      rcases hsep k hs.1 k' hs'.1 hkk with h | h
      · exact le_abs_sub_of_mem_column hzc hzc' (by omega)
      · rw [abs_sub_comm]
        exact le_abs_sub_of_mem_column hzc' hzc (by omega)
  have hcard := AssouadLower.card_le_of_separated _ _ _ F hsepq (fun t ht => by
    have h3 := hF2 (hmem t ht)
    rw [Set.mem_iUnion₂] at h3
    obtain ⟨b, hb, hqb⟩ := h3
    exact ⟨b, hb, hqb⟩)
  rw [Finset.card_product, Finset.card_range] at hcard
  have hcardR : (P.card : ℝ) * 2 ^ n ≤ F.card := by exact_mod_cast hcard
  have hratio : 1 / (2 : ℝ) ^ m / (1 / (3 * 2 ^ (m + n))) = 3 * 2 ^ n := by
    rw [pow_add]
    field_simp
  rw [hratio] at hF1
  linarith

end FormulaCover

/-- Let the subcolumns of level `m + n` of column `i` of level `m` be taller than four times the
width of that column. If the part of the graph in every ball of radius `R` about a point of the
graph is covered by at most `C * (R / r) ^ s` balls of radius `r`, then every horizontal line meets
at most `2 * C * (3 * 2 ^ n) ^ s / 2 ^ n` of these subcolumns. -/
theorem graphSliceCount_mul_le {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {s C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ graphOn (takagi a), ∀ r R : ℝ, 0 < r → r ≤ R →
      ∃ F : Finset (ℝ × ℝ), (F.card : ℝ) ≤ C * (R / r) ^ s ∧
        graphOn (takagi a) ∩ Metric.closedBall p R ⊆ ⋃ q ∈ F, Metric.closedBall q r)
    {m i n : ℕ} (hi : i < 2 ^ m) (htall : 4 ≤ 2 ^ m * a ^ (m + n)) (y : ℝ) :
    (graphSliceCount a m i n y : ℝ) * 2 ^ n ≤ 2 * (C * (3 * 2 ^ n) ^ s) := by
  classical
  unfold graphSliceCount
  obtain ⟨S, hS, hSdef⟩ : ∃ S : Finset ℕ, (∀ k ∈ S, k < 2 ^ n ∧
      y ∈ takagi a '' column (m + n) (2 ^ n * i + k)) ∧
      S = (Finset.range (2 ^ n)).filter
        fun k => y ∈ takagi a '' column (m + n) (2 ^ n * i + k) :=
    ⟨_, fun k hk => by
      rw [Finset.mem_filter, Finset.mem_range] at hk
      exact hk, rfl⟩
  rw [← hSdef]
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun k => k % 2 = 0)
  have hsub : ∀ (p : ℕ → Prop) [DecidablePred p], ∀ k ∈ S.filter p,
      k < 2 ^ n ∧ y ∈ takagi a '' column (m + n) (2 ^ n * i + k) := by
    intro p _ k hk
    exact hS k (Finset.mem_of_mem_filter k hk)
  have h0 := FormulaCover.card_mul_le ha ha1 hC0 hC hi htall y (S.filter fun k => k % 2 = 0)
    (hsub _) (by
      intro k hk k' hk' hne
      rw [Finset.mem_filter] at hk hk'
      omega)
  have h1 := FormulaCover.card_mul_le ha ha1 hC0 hC hi htall y (S.filter fun k => ¬ k % 2 = 0)
    (hsub _) (by
      intro k hk k' hk' hne
      rw [Finset.mem_filter] at hk hk'
      omega)
  have hsplitR : ((S.filter fun k => k % 2 = 0).card : ℝ) +
      ((S.filter fun k => ¬ k % 2 = 0).card : ℝ) = S.card := by exact_mod_cast hsplit
  rw [← hsplitR]
  linarith

end Fractals
