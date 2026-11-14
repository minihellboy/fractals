/-
A lower bound for the Assouad dimension of the Takagi graph from an exact copy, and an upper
bound for its box dimension.
-/
import Mathlib
import Fractals.Takagi
import Fractals.Assouad
import Fractals.Copies

namespace Fractals

/-- The set `E` has upper box dimension at most `d`: there is a constant `C` such that `E` is
covered by at most `C * (1 / r) ^ d` balls of radius `r`, for all `0 < r ≤ 1`. -/
def BoxDimLE {X : Type*} [PseudoMetricSpace X] (E : Set X) (d : ℝ) : Prop :=
  ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ F : Finset X, (F.card : ℝ) ≤ C * (1 / r) ^ d ∧ E ⊆ ⋃ q ∈ F, Metric.closedBall q r

/-! The helper lemmas are in the namespace `Fractals.AssouadLower`, so that their names cannot be
the same as names in the other files. -/

namespace AssouadLower

/-! ### The maximum metric on the plane -/

theorem dist_pair (x y x' y' : ℝ) : dist (x, y) (x', y') = max |x - x'| |y - y'| := by
  simp only [Prod.dist_eq, Real.dist_eq]

theorem dist_pair_le {x y x' y' r : ℝ} (h1 : |x - x'| ≤ r) (h2 : |y - y'| ≤ r) :
    dist (x, y) (x', y') ≤ r := by
  rw [dist_pair]
  exact max_le h1 h2

theorem lt_dist_pair_left {x y x' y' r : ℝ} (h : r < |x - x'|) : r < dist (x, y) (x', y') := by
  rw [dist_pair]
  exact lt_max_of_lt_left h

theorem lt_dist_pair_right {x y x' y' r : ℝ} (h : r < |y - y'|) : r < dist (x, y) (x', y') := by
  rw [dist_pair]
  exact lt_max_of_lt_right h

/-! ### The exponent of the box dimension -/

theorem two_rpow_dim {a : ℝ} (ha0 : 0 < a) : (2 : ℝ) ^ (2 + Real.logb 2 a) = 4 * a := by
  rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) ha0, Real.rpow_two]
  norm_num

/-! ### The special columns

Column `sp k e₁ e₂ j t` of level `j * k` is made from `j` steps. Each step goes to column `e₁` or
to column `e₂` of level `k` inside the column before. The binary digits of `t` give the steps. -/

/-- The number of the special column of level `j * k` with the steps `t`. -/
def sp (k e₁ e₂ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, t => 2 ^ k * sp k e₁ e₂ j (t / 2) + if t % 2 = 0 then e₁ else e₂

theorem sp_zero (k e₁ e₂ t : ℕ) : sp k e₁ e₂ 0 t = 0 := rfl

theorem sp_succ (k e₁ e₂ j t : ℕ) :
    sp k e₁ e₂ (j + 1) t = 2 ^ k * sp k e₁ e₂ j (t / 2) + if t % 2 = 0 then e₁ else e₂ := rfl

theorem sp_lt {k e₁ e₂ : ℕ} (he₁ : e₁ < 2 ^ k) (he₂ : e₂ < 2 ^ k) (j t : ℕ) :
    sp k e₁ e₂ j t < 2 ^ (j * k) := by
  induction j generalizing t with
  | zero => simp [sp_zero]
  | succ j ih =>
    rw [sp_succ]
    have h1 := ih (t / 2)
    have h2 : (if t % 2 = 0 then e₁ else e₂) < 2 ^ k := by split_ifs <;> assumption
    have h3 : 2 ^ ((j + 1) * k) = 2 ^ k * 2 ^ (j * k) := by
      rw [← pow_add]
      congr 1
      ring
    rw [h3]
    calc 2 ^ k * sp k e₁ e₂ j (t / 2) + (if t % 2 = 0 then e₁ else e₂)
        < 2 ^ k * sp k e₁ e₂ j (t / 2) + 2 ^ k := by omega
      _ = 2 ^ k * (sp k e₁ e₂ j (t / 2) + 1) := by ring
      _ ≤ 2 ^ k * 2 ^ (j * k) := Nat.mul_le_mul_left _ h1

/-- Two different special columns of the same level are not neighbours. -/
theorem sp_sep {k e₁ e₂ : ℕ} (he₁ : e₁ < 2 ^ k) (he₂ : e₂ < 2 ^ k)
    (hsep : e₁ + 2 ≤ e₂ ∨ e₂ + 2 ≤ e₁) (j : ℕ) :
    ∀ t t' : ℕ, t < 2 ^ j → t' < 2 ^ j → t ≠ t' →
      sp k e₁ e₂ j t + 2 ≤ sp k e₁ e₂ j t' ∨ sp k e₁ e₂ j t' + 2 ≤ sp k e₁ e₂ j t := by
  induction j with
  | zero =>
    intro t t' ht ht' hne
    rw [pow_zero] at ht ht'
    omega
  | succ j ih =>
    intro t t' ht ht' hne
    rw [sp_succ, sp_succ]
    have hb : ∀ s : ℕ, (if s % 2 = 0 then e₁ else e₂) < 2 ^ k := by
      intro s
      split_ifs <;> assumption
    by_cases hq : t / 2 = t' / 2
    · rw [hq]
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h0 <;>
        rcases Nat.mod_two_eq_zero_or_one t' with h0' | h0'
      · omega
      · have h1 : ¬ t' % 2 = 0 := by omega
        rw [ite_eq_left h0, ite_eq_right h1]
        omega
      · have h1 : ¬ t % 2 = 0 := by omega
        rw [ite_eq_right h1, ite_eq_left h0']
        omega
      · omega
    · have ht2 : t / 2 < 2 ^ j := by
        rw [pow_succ] at ht
        omega
      have ht2' : t' / 2 < 2 ^ j := by
        rw [pow_succ] at ht'
        omega
      have hbt := hb t
      have hbt' := hb t'
      rcases ih (t / 2) (t' / 2) ht2 ht2' hq with h | h
      · left
        have h' := Nat.mul_le_mul_left (2 ^ k) h
        rw [Nat.mul_add] at h'
        omega
      · right
        have h' := Nat.mul_le_mul_left (2 ^ k) h
        rw [Nat.mul_add] at h'
        omega

/-- Every special column carries an exact copy of the whole graph, and the copy maps the height
`Y` to itself. -/
theorem sp_copy {a : ℝ} {k e₁ e₂ : ℕ} {c Y : ℝ} (he₁ : e₁ < 2 ^ k) (he₂ : e₂ < 2 ^ k)
    (hc : c = Y * (1 - a ^ k)) (h₁ : IsCopy a k e₁ c) (h₂ : IsCopy a k e₂ c) (j t : ℕ) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, takagi a (((sp k e₁ e₂ j t : ℕ) + u) / 2 ^ (j * k)) =
      Y * (1 - a ^ (j * k)) + a ^ (j * k) * takagi a u := by
  induction j generalizing t with
  | zero =>
    intro u _
    simp [sp_zero]
  | succ j ih =>
    intro u hu
    have hpk : (0 : ℝ) < 2 ^ k := by positivity
    obtain ⟨e, he, hlt, hcopy⟩ : ∃ e : ℕ,
        sp k e₁ e₂ (j + 1) t = 2 ^ k * sp k e₁ e₂ j (t / 2) + e ∧ e < 2 ^ k ∧ IsCopy a k e c := by
      rw [sp_succ]
      by_cases h0 : t % 2 = 0
      · exact ⟨e₁, by rw [ite_eq_left h0], he₁, h₁⟩
      · exact ⟨e₂, by rw [ite_eq_right h0], he₂, h₂⟩
    have hlt' : (e : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hlt
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    have hu' : ((e : ℝ) + u) / 2 ^ k ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hu.1]) hpk.le
      · rw [div_le_one hpk]
        linarith [hu.2]
    have hx : ((sp k e₁ e₂ (j + 1) t : ℕ) + u) / 2 ^ ((j + 1) * k) =
        ((sp k e₁ e₂ j (t / 2) : ℕ) + ((e : ℝ) + u) / 2 ^ k) / 2 ^ (j * k) := by
      rw [he, show (j + 1) * k = j * k + k by ring, pow_add]
      push_cast
      field_simp
      ring
    rw [hx, ih (t / 2) _ hu', hcopy u hu, hc, show (j + 1) * k = j * k + k by ring, pow_add]
    ring

/-! ### Values near a value of the function -/

/-- From a value of the function, all values up to `1 / 4` higher are values of the function, or
all values up to `1 / 4` lower are. -/
theorem exists_sign {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ v ∈ Set.Icc (0 : ℝ) (1 / 4),
      ∃ u ∈ Set.Icc (0 : ℝ) 1, takagi a u = takagi a x₀ + σ * v := by
  have hf : Continuous (takagi a) := continuous_takagi ha0 ha1
  rcases le_or_gt (1 / 4) (takagi a x₀) with hy | hy
  · refine ⟨-1, by simp, fun v hv => ?_⟩
    have hmem : takagi a x₀ + -1 * v ∈ Set.Icc (takagi a 0) (takagi a x₀) := by
      rw [takagi_zero]
      constructor <;> linarith [hv.1, hv.2]
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hx₀.1 hf.continuousOn hmem
    exact ⟨u, ⟨hu.1, hu.2.trans hx₀.2⟩, hfu⟩
  · refine ⟨1, by simp, fun v hv => ?_⟩
    have hmem : takagi a x₀ + 1 * v ∈ Set.uIcc (takagi a x₀) (takagi a (1 / 2)) := by
      rw [takagi_half ha0 ha1, Set.uIcc_of_le (by linarith)]
      constructor <;> linarith [hv.1, hv.2]
    obtain ⟨u, hu, hfu⟩ := intermediate_value_uIcc hf.continuousOn hmem
    have hsub : Set.uIcc x₀ (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_subset_Icc hx₀ ⟨by norm_num, by norm_num⟩
    exact ⟨u, hsub hu, hfu⟩

/-! ### Many points of the graph in one ball, far from each other -/

theorem exists_points {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {k e₁ e₂ : ℕ} {c : ℝ} (hk : 0 < k)
    (he₁ : e₁ < 2 ^ k) (he₂ : e₂ < 2 ^ k) (hsep : e₁ + 2 ≤ e₂ ∨ e₂ + 2 ≤ e₁)
    (h₁ : IsCopy a k e₁ c) (h₂ : IsCopy a k e₂ c) (j' j₁ : ℕ)
    (htall : 4 * (1 / 2 : ℝ) ^ (j₁ * k) ≤ a ^ (j₁ * k + j' * k)) :
    ∃ p ∈ graphOn (takagi a), ∃ q : ℕ × ℕ → ℝ × ℝ,
      (∀ s ∈ Finset.range (2 ^ j') ×ˢ Finset.range (2 ^ (j' * k)),
        q s ∈ graphOn (takagi a) ∩ Metric.closedBall p (1 / 2 ^ (j₁ * k))) ∧
      (∀ s ∈ Finset.range (2 ^ j') ×ˢ Finset.range (2 ^ (j' * k)),
        ∀ s' ∈ Finset.range (2 ^ j') ×ˢ Finset.range (2 ^ (j' * k)), s ≠ s' →
          2 * (1 / (3 * 2 ^ (j₁ * k + j' * k))) < dist (q s) (q s')) := by
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ha0.ne'
  have hak : a ^ k < 1 := pow_lt_one₀ ha0.le ha1 hk.ne'
  have h1ak : (1 - a ^ k) ≠ 0 := (sub_pos.mpr hak).ne'
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = c / (1 - a ^ k) := ⟨_, rfl⟩
  have hc : c = Y * (1 - a ^ k) := ((eq_div_iff h1ak).mp hY).symm
  have hfix : takagi a ((e₁ : ℝ) / (2 ^ k - 1)) = Y := by
    rw [hY]
    exact h₁.fixed_height ha0.le ha1 hk he₁
  have h2k : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have he₁R : (e₁ : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast he₁
  have hxs : (e₁ : ℝ) / (2 ^ k - 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg e₁) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  obtain ⟨σ, hσ, hval⟩ := exists_sign ha0.le ha1 hxs
  rw [hfix] at hval
  have hcopy := sp_copy he₁ he₂ hc h₁ h₂
  -- the two levels
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = j₁ * k := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = j' * k := ⟨_, rfl⟩
  rw [← hm, ← hn'] at htall ⊢
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have h2n : (0 : ℝ) < 2 ^ n' := by positivity
  have ham : 0 < a ^ m := pow_pos ha0 m
  have han : 0 < a ^ n' := pow_pos ha0 n'
  -- the column of the ball
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℕ, A₀ = sp k e₁ e₂ j₁ 0 := ⟨_, rfl⟩
  have hA₀lt : A₀ < 2 ^ m := by
    rw [hA₀, hm]
    exact sp_lt he₁ he₂ j₁ 0
  have hcopy₀ : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      takagi a (((A₀ : ℝ) + u) / 2 ^ m) = Y * (1 - a ^ m) + a ^ m * takagi a u := by
    rw [hA₀, hm]
    exact hcopy j₁ 0
  -- the columns of the points
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℕ, B = sp k e₁ e₂ j' := ⟨_, rfl⟩
  have hBlt : ∀ t, B t < 2 ^ n' := by
    intro t
    rw [hB, hn']
    exact sp_lt he₁ he₂ j' t
  have hBsep : ∀ t t' : ℕ, t < 2 ^ j' → t' < 2 ^ j' → t ≠ t' →
      B t + 2 ≤ B t' ∨ B t' + 2 ≤ B t := by
    rw [hB]
    exact sp_sep he₁ he₂ hsep j'
  have hcopyB : ∀ t : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      takagi a (((B t : ℝ) + u) / 2 ^ n') = Y * (1 - a ^ n') + a ^ n' * takagi a u := by
    intro t
    rw [hB, hn']
    exact hcopy j' t
  -- the step in height
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 2 ^ (m + n') := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]
    positivity
  have hlε : ∀ l : ℕ, l < 2 ^ n' → (l : ℝ) * ε ≤ 1 / 2 ^ m := by
    intro l hl
    have hlR : (l : ℝ) ≤ 2 ^ n' := by exact_mod_cast hl.le
    calc (l : ℝ) * ε ≤ 2 ^ n' * ε := mul_le_mul_of_nonneg_right hlR hεpos.le
      _ = 1 / 2 ^ m := by
        rw [hε, pow_add]
        field_simp
  -- the points
  have hpt : ∀ t l : ℕ, ∃ w ∈ Set.Icc (0 : ℝ) 1, l < 2 ^ n' →
      takagi a (((A₀ : ℝ) + ((B t : ℝ) + w) / 2 ^ n') / 2 ^ m) = Y + σ * (l * ε) := by
    intro t l
    by_cases hl : l < 2 ^ n'
    · have hv : (l : ℝ) * ε / a ^ (m + n') ∈ Set.Icc (0 : ℝ) (1 / 4) := by
        constructor
        · exact div_nonneg (mul_nonneg (Nat.cast_nonneg l) hεpos.le) (pow_pos ha0 _).le
        · rw [div_le_iff₀ (pow_pos ha0 _)]
          have h1 := hlε l hl
          rw [one_div_pow] at htall
          linarith
      obtain ⟨u, hu, hfu⟩ := hval _ hv
      refine ⟨u, hu, fun _ => ?_⟩
      have hw : ((B t : ℝ) + u) / 2 ^ n' ∈ Set.Icc (0 : ℝ) 1 :=
        column_subset_Icc (hBlt t) (add_div_mem_column hu)
      rw [hcopy₀ _ hw, hcopyB t u hu, hfu, pow_add]
      field_simp
      ring
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h => absurd h hl⟩
  choose w hw hfw using hpt
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℕ → ℝ,
      ∀ t l, z t l = ((A₀ : ℝ) + ((B t : ℝ) + w t l) / 2 ^ n') / 2 ^ m := ⟨_, fun _ _ => rfl⟩
  have hwI : ∀ t l, ((B t : ℝ) + w t l) / 2 ^ n' ∈ Set.Icc (0 : ℝ) 1 := fun t l =>
    column_subset_Icc (hBlt t) (add_div_mem_column (hw t l))
  have hzI : ∀ t l, z t l ∈ Set.Icc (0 : ℝ) 1 := by
    intro t l
    rw [hz]
    exact column_subset_Icc hA₀lt (add_div_mem_column (hwI t l))
  have hfz : ∀ t l, l < 2 ^ n' → takagi a (z t l) = Y + σ * (l * ε) := by
    intro t l hl
    rw [hz]
    exact hfw t l hl
  -- the centre of the ball
  obtain ⟨zp, hzp⟩ : ∃ zp : ℝ, zp = ((A₀ : ℝ) + (e₁ : ℝ) / (2 ^ k - 1)) / 2 ^ m := ⟨_, rfl⟩
  have hzpI : zp ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hzp]
    exact column_subset_Icc hA₀lt (add_div_mem_column hxs)
  have hfzp : takagi a zp = Y := by
    rw [hzp, hcopy₀ _ hxs, hfix]
    ring
  refine ⟨(zp, takagi a zp), ⟨zp, hzpI, rfl⟩,
    fun s => (z s.1 s.2, takagi a (z s.1 s.2)), ?_, ?_⟩
  · -- the points are on the graph and in the ball
    rintro ⟨t, l⟩ hs
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hs
    have hl : l < 2 ^ n' := hs.2
    refine ⟨⟨z t l, hzI t l, rfl⟩, ?_⟩
    show (z t l, takagi a (z t l)) ∈ Metric.closedBall (zp, takagi a zp) (1 / 2 ^ m)
    rw [Metric.mem_closedBall]
    refine dist_pair_le ?_ ?_
    · have hW := hwI t l
      have e : z t l - zp =
          (((B t : ℝ) + w t l) / 2 ^ n' - (e₁ : ℝ) / (2 ^ k - 1)) / 2 ^ m := by
        rw [hz, hzp]
        ring
      rw [e, abs_div, abs_of_pos h2m]
      exact div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hW.1, hxs.2], by linarith [hW.2, hxs.1]⟩) h2m.le
    · have e : Y + σ * ((l : ℝ) * ε) - Y = σ * ((l : ℝ) * ε) := by ring
      rw [hfz t l hl, hfzp, e, abs_mul, hσ, one_mul,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg l) hεpos.le)]
      exact hlε l hl
  · -- two different points are far from each other
    rintro ⟨t, l⟩ hs ⟨t', l'⟩ hs' hne
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hs hs'
    have ht : t < 2 ^ j' := hs.1
    have hl : l < 2 ^ n' := hs.2
    have ht' : t' < 2 ^ j' := hs'.1
    have hl' : l' < 2 ^ n' := hs'.2
    show 2 * (1 / (3 * 2 ^ (m + n'))) <
      dist (z t l, takagi a (z t l)) (z t' l', takagi a (z t' l'))
    have hr : 2 * (1 / (3 * 2 ^ (m + n'))) < ε := by
      have e : 2 * (1 / (3 * (2 : ℝ) ^ (m + n'))) = 2 / 3 * ε := by
        rw [hε]
        ring
      rw [e]
      linarith
    by_cases htt : t = t'
    · subst htt
      have hll : l ≠ l' := fun h => hne (by rw [h])
      refine lt_dist_pair_right (hr.trans_le ?_)
      have e : Y + σ * ((l : ℝ) * ε) - (Y + σ * ((l' : ℝ) * ε)) =
          σ * (((l : ℝ) - l') * ε) := by ring
      rw [hfz t l hl, hfz t l' hl', e, abs_mul, hσ, one_mul, abs_mul, abs_of_pos hεpos]
      have h1 : (1 : ℝ) ≤ |(l : ℝ) - l'| := by
        rcases Nat.lt_or_gt_of_ne hll with h | h
        · have h2 : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have h2 : (l' : ℝ) + 1 ≤ l := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
      exact le_mul_of_one_le_left hεpos.le h1
    · refine lt_dist_pair_left (hr.trans_le ?_)
      have e : z t l - z t' l' =
          (((B t : ℝ) + w t l) / 2 ^ n' - ((B t' : ℝ) + w t' l') / 2 ^ n') / 2 ^ m := by
        rw [hz, hz]
        ring
      rw [e, abs_div, abs_of_pos h2m]
      have h1 : 1 / 2 ^ n' ≤
          |((B t : ℝ) + w t l) / 2 ^ n' - ((B t' : ℝ) + w t' l') / 2 ^ n'| := by
        rcases hBsep t t' ht ht' htt with h | h
        · have h2 : (B t : ℝ) + 2 ≤ B t' := by exact_mod_cast h
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          have e2 : ((B t' : ℝ) + w t' l') / 2 ^ n' - ((B t : ℝ) + w t l) / 2 ^ n' =
              ((B t' : ℝ) + w t' l' - (B t : ℝ) - w t l) / 2 ^ n' := by ring
          rw [e2]
          exact div_le_div_of_nonneg_right (by linarith [(hw t l).2, (hw t' l').1]) h2n.le
        · have h2 : (B t' : ℝ) + 2 ≤ B t := by exact_mod_cast h
          refine le_trans ?_ (le_abs_self _)
          have e2 : ((B t : ℝ) + w t l) / 2 ^ n' - ((B t' : ℝ) + w t' l') / 2 ^ n' =
              ((B t : ℝ) + w t l - (B t' : ℝ) - w t' l') / 2 ^ n' := by ring
          rw [e2]
          exact div_le_div_of_nonneg_right (by linarith [(hw t l).1, (hw t' l').2]) h2n.le
      calc ε = 1 / 2 ^ n' / 2 ^ m := by
            rw [hε, pow_add]
            field_simp
        _ ≤ _ := div_le_div_of_nonneg_right h1 h2m.le

/-! ### The count -/

/-- Points that are more than `2 * r` from each other need one ball of radius `r` each. -/
theorem card_le_of_separated {ι : Type*} (I : Finset ι) (q : ι → ℝ × ℝ) (r : ℝ)
    (F : Finset (ℝ × ℝ))
    (hsep : ∀ s ∈ I, ∀ s' ∈ I, s ≠ s' → 2 * r < dist (q s) (q s'))
    (hcov : ∀ s ∈ I, ∃ b ∈ F, q s ∈ Metric.closedBall b r) : I.card ≤ F.card := by
  classical
  choose! g hg1 hg2 using hcov
  refine Finset.card_le_card_of_injOn g (fun s hs => hg1 s hs) ?_
  intro s hs s' hs' hgs
  by_contra hne
  have h1 : dist (q s) (g s') ≤ r := by
    rw [← hgs]
    exact Metric.mem_closedBall.mp (hg2 s hs)
  have h2 : dist (q s') (g s') ≤ r := Metric.mem_closedBall.mp (hg2 s' hs')
  have h3 := hsep s hs s' hs' hne
  have h4 : dist (q s) (q s') ≤ dist (q s) (g s') + dist (g s') (q s') := dist_triangle _ _ _
  rw [dist_comm (g s') (q s')] at h4
  linarith

/-! ### The two choices of a level -/

/-- Below the exponent `1 + 1 / k` the count of the points wins against the bound. -/
theorem exists_large (C s : ℝ) {k : ℕ} (hk : 0 < k) (hs : s < 1 + 1 / (k : ℝ)) :
    ∃ j : ℕ, C * (3 * 2 ^ (j * k)) ^ s < 2 ^ j * 2 ^ (j * k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := hkR.ne'
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (2 : ℝ) ^ s := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hD]
    exact Real.rpow_pos_of_pos (by norm_num) s
  have hDk : D ^ k < 2 ^ (k + 1) := by
    have h1 : s * k < ((k + 1 : ℕ) : ℝ) := by
      have h2 : s * k < (1 + 1 / (k : ℝ)) * k := mul_lt_mul_of_pos_right hs hkR
      have e : (1 + 1 / (k : ℝ)) * k = k + 1 := by
        rw [add_mul, one_mul, one_div, inv_mul_cancel₀ hk0]
      push_cast
      linarith
    calc D ^ k = (2 : ℝ) ^ (s * k) := by
          rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ < (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
      _ = 2 ^ (k + 1) := Real.rpow_natCast 2 (k + 1)
  have hDkpos : 0 < D ^ k := pow_pos hDpos k
  have hb : 1 < 2 ^ (k + 1) / D ^ k := by
    rw [lt_div_iff₀ hDkpos]
    linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C * 3 ^ s) hb
  refine ⟨j, ?_⟩
  have hpow : ((2 : ℝ) ^ (j * k)) ^ s = (D ^ k) ^ j := by
    rw [← Real.rpow_natCast 2 (j * k), ← Real.rpow_mul (by norm_num),
      mul_comm ((j * k : ℕ) : ℝ) s, Real.rpow_mul (by norm_num), ← hD, Real.rpow_natCast,
      mul_comm j k, pow_mul]
  have hDkj : 0 < (D ^ k) ^ j := pow_pos hDkpos j
  have e1 : 2 ^ (k + 1) / D ^ k * D ^ k = 2 ^ (k + 1) := by
    field_simp
  have e : (2 : ℝ) ^ j * 2 ^ (j * k) = (2 ^ (k + 1) / D ^ k) ^ j * (D ^ k) ^ j := by
    rw [← mul_pow, e1, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [Real.mul_rpow (by norm_num) (by positivity), hpow, e, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hj hDkj

/-- A column of a high level is much taller than it is wide. -/
theorem exists_tall {a : ℝ} (ha : 1 / 2 < a) {k : ℕ} (hk : 0 < k) (n' : ℕ) :
    ∃ j : ℕ, 4 * (1 / 2 : ℝ) ^ (j * k) ≤ a ^ (j * k + n') := by
  have ha0 : 0 < a := by linarith
  have h2a : 1 < (2 * a) ^ k := one_lt_pow₀ (by linarith) hk.ne'
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (4 / a ^ n') h2a
  refine ⟨j, ?_⟩
  rw [div_lt_iff₀ (pow_pos ha0 n')] at hj
  have e : ((2 * a) ^ k) ^ j = 2 ^ (j * k) * a ^ (j * k) := by
    rw [← pow_mul, mul_comm k j, mul_pow]
  rw [e] at hj
  rw [one_div_pow, pow_add, mul_one_div, div_le_iff₀ (by positivity)]
  linarith

end AssouadLower

/-- The upper box dimension of the Takagi graph is at most `2 + log₂ a`. -/
theorem boxDimLE_graph_takagi {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) :
    BoxDimLE (graphOn (takagi a)) (2 + Real.logb 2 a) := by
  classical
  have ha0 : 0 < a := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (1 - a) + 1 / (2 * a - 1) := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    have h1 : 0 < 1 / (1 - a) := one_div_pos.mpr (by linarith)
    have h2 : 0 < 1 / (2 * a - 1) := one_div_pos.mpr (by linarith)
    rw [hK]
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 + Real.logb 2 a := ⟨_, rfl⟩
  rw [← hd]
  have h2d : (2 : ℝ) ^ d = 4 * a := by
    rw [hd]
    exact AssouadLower.two_rpow_dim ha0
  have hd0 : 0 ≤ d := by
    have h1 : Real.logb 2 (1 / 2) ≤ Real.logb 2 a :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) ha.le
    have h2 : Real.logb 2 (1 / 2) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    rw [hd]
    linarith
  refine ⟨4 * (2 * K + 1), ?_⟩
  intro r hr hr1
  -- the level: `1 / 2 ^ N < r ≤ 2 / 2 ^ N`
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one hr hr1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [one_div_pow] at hm1 hm2
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = m + 1 := ⟨_, rfl⟩
  rw [← hN] at hm1
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have haN : 0 < a ^ N := pow_pos ha0 N
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 2 * (K * a ^ N) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊W / r⌋₊ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (ℝ × ℝ), F = (Finset.range (2 ^ N)).biUnion fun i =>
      (Finset.range (M + 1)).image fun l : ℕ =>
        ((i : ℝ) / 2 ^ N, takagi a ((i : ℝ) / 2 ^ N) - K * a ^ N + l * r) := ⟨_, rfl⟩
  refine ⟨F, ?_, ?_⟩
  · -- the count
    have hcard : F.card ≤ 2 ^ N * (M + 1) := by
      rw [hF]
      calc _ ≤ (Finset.range (2 ^ N)).card * (M + 1) := by
            apply Finset.card_biUnion_le_card_mul
            intro i _
            exact Finset.card_image_le.trans (by simp)
        _ = 2 ^ N * (M + 1) := by rw [Finset.card_range]
    have hcardR : (F.card : ℝ) ≤ 2 ^ N * ((M : ℝ) + 1) := by exact_mod_cast hcard
    have h1 : 1 ≤ 2 ^ N * r := by
      have h := (div_lt_iff₀ h2N).mp hm1
      linarith
    have hMle : (M : ℝ) ≤ W * 2 ^ N := by
      have h2 : (M : ℝ) ≤ W / r := by
        rw [hM]
        exact Nat.floor_le (div_nonneg hW0 hr.le)
      have h3 : W / r ≤ W * 2 ^ N := by
        rw [div_le_iff₀ hr]
        calc W = W * 1 := by ring
          _ ≤ W * (2 ^ N * r) := mul_le_mul_of_nonneg_left h1 hW0
          _ = W * 2 ^ N * r := by ring
      linarith
    have h4a : (4 * a) ^ N = 2 ^ N * 2 ^ N * a ^ N := by
      rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    have h2N4 : (2 : ℝ) ^ N ≤ (4 * a) ^ N := pow_le_pow_left₀ (by norm_num) (by linarith) N
    have hpm : ((2 : ℝ) ^ m) ^ d = (4 * a) ^ m := by
      rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) d,
        Real.rpow_mul (by norm_num), h2d, Real.rpow_natCast]
    have hle : (2 : ℝ) ^ m ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      have h := (le_div_iff₀ h2m).mp hm2
      linarith
    have hrd : (4 * a) ^ m ≤ (1 / r) ^ d := by
      rw [← hpm]
      exact Real.rpow_le_rpow h2m.le hle hd0
    have h4am : 0 < (4 * a) ^ m := by positivity
    have hN4 : (4 * a) ^ N ≤ 4 * (1 / r) ^ d := by
      rw [hN, pow_succ]
      nlinarith [mul_pos h4am (sub_pos.mpr ha1)]
    calc (F.card : ℝ) ≤ 2 ^ N * ((M : ℝ) + 1) := hcardR
      _ ≤ 2 ^ N * (W * 2 ^ N + 1) := mul_le_mul_of_nonneg_left (by linarith) h2N.le
      _ = 2 * K * (4 * a) ^ N + 2 ^ N := by
          rw [h4a, hW]
          ring
      _ ≤ (2 * K + 1) * (4 * a) ^ N := by linarith
      _ ≤ (2 * K + 1) * (4 * (1 / r) ^ d) := mul_le_mul_of_nonneg_left hN4 (by linarith)
      _ = 4 * (2 * K + 1) * (1 / r) ^ d := by ring
  · -- the cover
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨i, -, hi, hxi⟩ := Assouad.exists_column_of_mem N 0 (2 ^ N) (by positivity) (x := x)
      (by simpa using hx.1)
      (by
        push_cast
        rw [div_self h2N.ne']
        exact hx.2)
    have hci : (i : ℝ) / 2 ^ N ∈ column N i :=
      Assouad.mem_column_iff_div.mpr
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) h2N.le⟩
    have hosc := takagi_column_osc_le ha ha1 N i hi hci hxi
    rw [← hK, abs_le] at hosc
    obtain ⟨l, hl, hl2⟩ := Assouad.exists_near_multiple
      (u := takagi a ((i : ℝ) / 2 ^ N) - K * a ^ N) (W := W) (y := takagi a x) hr
      (by linarith [hosc.1])
      (by
        rw [hW]
        linarith [hosc.2])
    rw [← hM] at hl
    refine Set.mem_iUnion₂.mpr
      ⟨((i : ℝ) / 2 ^ N, takagi a ((i : ℝ) / 2 ^ N) - K * a ^ N + l * r), ?_, ?_⟩
    · rw [hF]
      simp only [Finset.mem_biUnion, Finset.mem_image]
      exact ⟨i, Finset.mem_range.mpr hi, l, hl, rfl⟩
    · rw [Assouad.mem_column_iff_div] at hxi
      have e : ((i : ℝ) + 1) / 2 ^ N = (i : ℝ) / 2 ^ N + 1 / 2 ^ N := by ring
      rw [e] at hxi
      rw [Metric.mem_closedBall]
      exact AssouadLower.dist_pair_le
        (abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2, hm1]⟩) hl2

/-- If column `i` of level `k` is an exact copy, and the copy and its mirror image are not
neighbours, then no number below `1 + 1 / k` bounds the Assouad dimension of the graph. -/
theorem not_assouadDimLE_of_isCopy {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {k i : ℕ} {c : ℝ}
    (hk : 0 < k) (hi : i < 2 ^ k)
    (hsep : i + 1 < 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 1 < i)
    (h : IsCopy a k i c) {s : ℝ} (hs : s < 1 + 1 / (k : ℝ)) :
    ¬ AssouadDimLE (graphOn (takagi a)) s := by
  rintro ⟨C, hC⟩
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hi' : 2 ^ k - 1 - i < 2 ^ k := by omega
  have hsep' : i + 2 ≤ 2 ^ k - 1 - i ∨ (2 ^ k - 1 - i) + 2 ≤ i := by omega
  -- the levels
  obtain ⟨j', hj'⟩ := AssouadLower.exists_large C s hk hs
  obtain ⟨j₁, hj₁⟩ := AssouadLower.exists_tall ha hk (j' * k)
  -- the points
  obtain ⟨p, hp, q, hq1, hq2⟩ :=
    AssouadLower.exists_points ha ha1 hk hi hi' hsep' h (h.mirror hi) j' j₁ hj₁
  have h2m : (0 : ℝ) < 2 ^ (j₁ * k) := by positivity
  have hZ : (1 : ℝ) ≤ 2 ^ (j' * k) := one_le_pow₀ (by norm_num)
  have hr : (0 : ℝ) < 1 / (3 * 2 ^ (j₁ * k + j' * k)) := by positivity
  have hrR : 1 / (3 * 2 ^ (j₁ * k + j' * k)) ≤ 1 / (2 : ℝ) ^ (j₁ * k) := by
    rw [pow_add]
    apply one_div_le_one_div_of_le h2m
    linarith [mul_le_mul_of_nonneg_left hZ h2m.le]
  -- the cover that the bound gives
  obtain ⟨F, hF1, hF2⟩ := hC p hp _ _ hr hrR
  have hcard := AssouadLower.card_le_of_separated _ q _ F hq2 (fun s hs => by
    have h3 := hF2 (hq1 s hs)
    rw [Set.mem_iUnion₂] at h3
    obtain ⟨b, hb, hqb⟩ := h3
    exact ⟨b, hb, hqb⟩)
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  have hcardR : (2 : ℝ) ^ j' * 2 ^ (j' * k) ≤ F.card := by exact_mod_cast hcard
  have hratio : 1 / (2 : ℝ) ^ (j₁ * k) / (1 / (3 * 2 ^ (j₁ * k + j' * k))) =
      3 * 2 ^ (j' * k) := by
    rw [pow_add]
    field_simp
  rw [hratio] at hF1
  linarith

end Fractals
