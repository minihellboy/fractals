/-
From a bound on the count of columns on a slice to a bound on the Assouad dimension of the graph.
-/
import Mathlib
import Fractals.Takagi

namespace Fractals

/-- The graph of `f` over the unit interval. The plane `ℝ × ℝ` carries the maximum metric, so a
closed ball is a square. -/
def graphOn (f : ℝ → ℝ) : Set (ℝ × ℝ) := (fun x => (x, f x)) '' Set.Icc (0 : ℝ) 1

/-- The set `E` has Assouad dimension at most `s`: there is a constant `C` such that the part of
`E` in any ball of radius `R` about a point of `E` is covered by at most `C * (R / r) ^ s` balls of
radius `r`, for all `0 < r ≤ R`. The Assouad dimension of `E` is the infimum of these `s`. -/
def AssouadDimLE {X : Type*} [PseudoMetricSpace X] (E : Set X) (s : ℝ) : Prop :=
  ∃ C : ℝ, ∀ p ∈ E, ∀ r R : ℝ, 0 < r → r ≤ R →
    ∃ F : Finset X, (F.card : ℝ) ≤ C * (R / r) ^ s ∧
      E ∩ Metric.closedBall p R ⊆ ⋃ q ∈ F, Metric.closedBall q r

/-! The helper lemmas are in the namespace `Fractals.Assouad`, so that their names cannot be the
same as names in `Fractals/Takagi.lean`. -/

namespace Assouad

/-! ### Columns and nets on the line -/

theorem mem_column_iff_div {N j : ℕ} {x : ℝ} :
    x ∈ column N j ↔ (j : ℝ) / 2 ^ N ≤ x ∧ x ≤ ((j : ℝ) + 1) / 2 ^ N := Iff.rfl

/-- A point between `A / 2 ^ N` and `B / 2 ^ N` lies in a column of level `N` with a number
from `A` to `B - 1`. -/
theorem exists_column_of_mem (N A B : ℕ) (hAB : A < B) {x : ℝ}
    (hx : (A : ℝ) / 2 ^ N ≤ x) (hx' : x ≤ (B : ℝ) / 2 ^ N) :
    ∃ j, A ≤ j ∧ j < B ∧ x ∈ column N j := by
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hx2 : 0 ≤ x * 2 ^ N := mul_nonneg hx0 h2.le
  have hA : (A : ℝ) ≤ x * 2 ^ N := (div_le_iff₀ h2).mp hx
  have hB : x * 2 ^ N ≤ B := (le_div_iff₀ h2).mp hx'
  by_cases hlt : ⌊x * 2 ^ N⌋₊ < B
  · refine ⟨⌊x * 2 ^ N⌋₊, Nat.le_floor hA, hlt, ?_⟩
    rw [mem_column_iff_div, div_le_iff₀ h2, le_div_iff₀ h2]
    exact ⟨Nat.floor_le hx2, (Nat.lt_floor_add_one _).le⟩
  · rw [not_lt] at hlt
    have hB' : (B : ℝ) ≤ x * 2 ^ N := le_trans (Nat.cast_le.mpr hlt) (Nat.floor_le hx2)
    have hxB : x * 2 ^ N = B := le_antisymm hB hB'
    have hB1 : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    refine ⟨B - 1, by omega, by omega, ?_⟩
    rw [mem_column_iff_div, div_le_iff₀ h2, le_div_iff₀ h2, hxB, hB1]
    constructor <;> linarith

/-- The part of `[0, 1]` within `1 / 2 ^ m` of a point `x₀` lies in at most three columns of
level `m`. -/
theorem exists_three_columns (m : ℕ) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ I : Finset ℕ, I.card ≤ 3 ∧ (∀ i ∈ I, i < 2 ^ m) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - x₀| ≤ 1 / 2 ^ m → ∃ i ∈ I, x ∈ column m i := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℕ, i₀ = ⌊x₀ * 2 ^ m⌋₊ := ⟨_, rfl⟩
  have hx₀' : 0 ≤ x₀ * 2 ^ m := mul_nonneg hx₀.1 h2.le
  have h1 : (i₀ : ℝ) ≤ x₀ * 2 ^ m := by rw [hi₀]; exact Nat.floor_le hx₀'
  have h3 : x₀ * 2 ^ m < i₀ + 1 := by rw [hi₀]; exact Nat.lt_floor_add_one _
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ m := ⟨_, rfl⟩
  have hPr : (P : ℝ) = 2 ^ m := by rw [hP]; push_cast; rfl
  have h4 : i₀ ≤ P := by
    have : (i₀ : ℝ) ≤ P := by rw [hPr]; nlinarith [hx₀.2]
    exact_mod_cast this
  have hpos : 0 < P := by rw [hP]; positivity
  rw [← hP]
  refine ⟨(Finset.Icc (i₀ - 1) (i₀ + 1)).filter (· < P), ?_, ?_, ?_⟩
  · refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]; omega
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro x hx hxx
    rw [abs_le] at hxx
    have h5 : x₀ * 2 ^ m - 1 ≤ x * 2 ^ m := by
      have h6 : (x₀ - 1 / 2 ^ m) * 2 ^ m ≤ x * 2 ^ m :=
        mul_le_mul_of_nonneg_right (by linarith [hxx.1]) h2.le
      have h7 : (x₀ - 1 / 2 ^ m) * 2 ^ m = x₀ * 2 ^ m - 1 := by field_simp
      linarith
    have h8 : x * 2 ^ m ≤ x₀ * 2 ^ m + 1 := by
      have h6 : x * 2 ^ m ≤ (x₀ + 1 / 2 ^ m) * 2 ^ m :=
        mul_le_mul_of_nonneg_right (by linarith [hxx.2]) h2.le
      have h7 : (x₀ + 1 / 2 ^ m) * 2 ^ m = x₀ * 2 ^ m + 1 := by field_simp
      linarith
    have hA : ((i₀ - 1 : ℕ) : ℝ) / 2 ^ m ≤ x := by
      rw [div_le_iff₀ h2]
      rcases Nat.eq_zero_or_pos i₀ with h0 | h0
      · rw [h0]; simpa using mul_nonneg hx.1 h2.le
      · rw [Nat.cast_sub h0]; push_cast; linarith
    have hB : x ≤ ((min (i₀ + 2) P : ℕ) : ℝ) / 2 ^ m := by
      rw [le_div_iff₀ h2, Nat.cast_min]
      apply le_min
      · push_cast; linarith
      · rw [hPr]; nlinarith [hx.2]
    obtain ⟨j, hj1, hj2, hj3⟩ :=
      exists_column_of_mem m (i₀ - 1) (min (i₀ + 2) P) (by omega) hA hB
    refine ⟨j, ?_, hj3⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    omega

/-- A point of `[u, u + W]` is within `r` of one of the points `u + j * r`. -/
theorem exists_near_multiple {u W r y : ℝ} (hr : 0 < r) (hy : u ≤ y) (hy' : y ≤ u + W) :
    ∃ j ∈ Finset.range (⌊W / r⌋₊ + 1), |y - (u + j * r)| ≤ r := by
  refine ⟨⌊(y - u) / r⌋₊, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  · have h0 : 0 ≤ (y - u) / r := div_nonneg (by linarith) hr.le
    have h1 : (⌊(y - u) / r⌋₊ : ℝ) ≤ (y - u) / r := Nat.floor_le h0
    have h2 : (y - u) / r < ⌊(y - u) / r⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hr] at h1
    rw [div_lt_iff₀ hr] at h2
    rw [abs_le]; constructor <;> nlinarith

/-- An interval `[lo, hi]` of length at least `δ` that meets `[y, y + L * δ]` contains one of the
points `y + l * δ` with `l ≤ L`. -/
theorem exists_net_point {y δ lo hi v : ℝ} {L : ℕ} (hδ : 0 < δ) (hlo : lo ≤ v) (hhi : v ≤ hi)
    (hd : δ ≤ hi - lo) (hv1 : y ≤ v) (hv2 : v ≤ y + L * δ) :
    ∃ l ∈ Finset.range (L + 1), lo ≤ y + l * δ ∧ y + l * δ ≤ hi := by
  refine ⟨⌈(lo - y) / δ⌉₊, ?_, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.lt_succ_iff, Nat.ceil_le, div_le_iff₀ hδ]; linarith
  · have := Nat.le_ceil ((lo - y) / δ)
    rw [div_le_iff₀ hδ] at this; linarith
  · rcases le_or_gt (lo - y) 0 with h0 | h0
    · have : ⌈(lo - y) / δ⌉₊ = 0 :=
        Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg h0 hδ.le)
      rw [this]; simp; linarith
    · have := Nat.ceil_lt_add_one (div_nonneg h0.le hδ.le)
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
      nlinarith

/-! ### The cover of one column -/

/-- The part of the graph over one column of level `m` and inside a horizontal strip of half
height `1 / 2 ^ m` is covered by a fixed multiple of `2 ^ n * ρ ^ n` balls of radius
`1 / 2 ^ (m + n)`. -/
theorem column_piece_cover {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {C₀ ρ : ℝ}
    (hC : 0 ≤ C₀) (hρ : 1 ≤ ρ)
    (h : ∀ m i n : ℕ, i < 2 ^ m → ∀ y : ℝ, (graphSliceCount a m i n y : ℝ) ≤ C₀ * ρ ^ n) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ m i n : ℕ, i < 2 ^ m → ∀ y₀ : ℝ,
      ∃ F : Finset (ℝ × ℝ), (F.card : ℝ) ≤ C₁ * (2 ^ n * ρ ^ n) ∧
        ∀ x ∈ column m i, |takagi a x - y₀| ≤ 1 / 2 ^ m →
          ∃ q ∈ F, (x, takagi a x) ∈ Metric.closedBall q (1 / 2 ^ (m + n)) := by
  classical
  have ha0 : 0 ≤ a := by linarith
  have hapos : 0 < a := by linarith
  have hf : Continuous (takagi a) := continuous_takagi ha0 ha1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (1 - a) + 1 / (2 * a - 1) := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    have h1 : 0 < 1 / (1 - a) := one_div_pos.mpr (by linarith)
    have h2 : 0 < 1 / (2 * a - 1) := one_div_pos.mpr (by linarith)
    rw [hK]; linarith
  have hρ0 : 0 ≤ ρ := by linarith
  refine ⟨(8 * K + 10) * C₀, by positivity, ?_⟩
  intro m i n hi y₀
  -- the scales
  have h2N : (0 : ℝ) < 2 ^ (m + n) := by positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 / 2 ^ m := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 2 ^ (m + n) := ⟨_, rfl⟩
  obtain ⟨hh, hhh⟩ : ∃ hh : ℝ, hh = a ^ (m + n) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 ^ n := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hr]; positivity
  have hRpos : 0 < R := by rw [hR]; positivity
  have hD1 : 1 ≤ D := by rw [hD]; exact one_le_pow₀ (by norm_num)
  have hRr : R = D * r := by rw [hR, hr, hD, pow_add]; field_simp
  have hhpos : 0 < hh := by rw [hhh]; exact pow_pos hapos _
  have hrh : r ≤ hh := by
    rw [hr, hhh, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by rw [← one_div]; linarith) _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = hh / 2 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈2 * R / δ⌉₊ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = min (2 * R) (2 * K * hh) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact le_min (by positivity) (by positivity)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊W / r⌋₊ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = ((2 ^ n * i + k : ℕ) : ℝ) / 2 ^ (m + n) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ k, u k = max (y₀ - R) (takagi a (c k) - K * hh) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset ℕ, ∀ l, S l = (Finset.range (2 ^ n)).filter
      fun k => (y₀ - R + l * δ) ∈ takagi a '' column (m + n) (2 ^ n * i + k) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌊C₀ * ρ ^ n⌋₊ := ⟨_, rfl⟩
  have hCρ : 0 ≤ C₀ * ρ ^ n := mul_nonneg hC (pow_nonneg hρ0 _)
  have hSle : ∀ l, (S l).card ≤ Q := by
    intro l
    rw [hQ]
    apply Nat.le_floor
    have := h m i n hi (y₀ - R + l * δ)
    unfold graphSliceCount at this
    rw [hS]
    convert this
  refine ⟨(Finset.range (L + 1)).biUnion fun l => (S l).biUnion fun k =>
      (Finset.range (M + 1)).image fun j : ℕ => (c k, u k + j * r), ?_, ?_⟩
  · -- the count
    have hcard : ((Finset.range (L + 1)).biUnion fun l => (S l).biUnion fun k =>
        (Finset.range (M + 1)).image fun j : ℕ => (c k, u k + j * r)).card
          ≤ (L + 1) * (Q * (M + 1)) := by
      calc _ ≤ (Finset.range (L + 1)).card * (Q * (M + 1)) := by
            apply Finset.card_biUnion_le_card_mul
            intro l _
            calc _ ≤ (S l).card * (M + 1) := by
                  apply Finset.card_biUnion_le_card_mul
                  intro k _
                  exact Finset.card_image_le.trans (by simp)
              _ ≤ Q * (M + 1) := Nat.mul_le_mul_right _ (hSle l)
        _ = (L + 1) * (Q * (M + 1)) := by rw [Finset.card_range]
    have hcardR : (((Finset.range (L + 1)).biUnion fun l => (S l).biUnion fun k =>
        (Finset.range (M + 1)).image fun j : ℕ => (c k, u k + j * r)).card : ℝ)
          ≤ ((L : ℝ) + 1) * ((Q : ℝ) * ((M : ℝ) + 1)) := by
      exact_mod_cast hcard
    have hQle : (Q : ℝ) ≤ C₀ * ρ ^ n := by rw [hQ]; exact Nat.floor_le hCρ
    have hX : (L : ℝ) + 1 ≤ 4 * (R / hh) + 2 := by
      have h1 : (L : ℝ) < 2 * R / δ + 1 := by
        rw [hL]; exact Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 * R / δ = 4 * (R / hh) := by rw [hδ]; field_simp; ring
      linarith
    have hY : (M : ℝ) + 1 ≤ W / r + 1 := by
      have : (M : ℝ) ≤ W / r := by rw [hM]; exact Nat.floor_le (by positivity)
      linarith
    have e3 : R / hh * (W / r) ≤ 2 * K * D := by
      have h1 : R / hh * (W / r) = D * (W / hh) := by rw [hRr]; field_simp
      have h2 : W / hh ≤ 2 * K := by
        rw [div_le_iff₀ hhpos, hW]; exact min_le_right _ _
      rw [h1]; nlinarith
    have e4 : R / hh ≤ D := by
      have h1 : R / hh ≤ R / r := div_le_div_of_nonneg_left hRpos.le hrpos hrh
      have h2 : R / r = D := by rw [hRr]; field_simp
      linarith
    have e5 : W / r ≤ 2 * D := by
      have h1 : W / r ≤ 2 * R / r :=
        div_le_div_of_nonneg_right (by rw [hW]; exact min_le_left _ _) hrpos.le
      have h2 : 2 * R / r = 2 * D := by rw [hRr]; field_simp
      linarith
    have hLM : ((L : ℝ) + 1) * ((M : ℝ) + 1) ≤ (8 * K + 10) * D := by
      calc ((L : ℝ) + 1) * ((M : ℝ) + 1) ≤ (4 * (R / hh) + 2) * (W / r + 1) :=
            mul_le_mul hX hY (by positivity) (by positivity)
        _ = 4 * (R / hh * (W / r)) + 4 * (R / hh) + 2 * (W / r) + 2 := by ring
        _ ≤ (8 * K + 10) * D := by linarith
    calc _ ≤ ((L : ℝ) + 1) * ((Q : ℝ) * ((M : ℝ) + 1)) := hcardR
      _ = ((L : ℝ) + 1) * ((M : ℝ) + 1) * (Q : ℝ) := by ring
      _ ≤ (8 * K + 10) * D * (C₀ * ρ ^ n) :=
          mul_le_mul hLM hQle (Nat.cast_nonneg _) (by positivity)
      _ = (8 * K + 10) * C₀ * (2 ^ n * ρ ^ n) := by rw [hD]; ring
  · -- the cover
    intro x hx hxy
    rw [← hR, abs_le] at hxy
    rw [← hr]
    rw [mem_column_iff_div] at hx
    have e1 : ((2 ^ n * i : ℕ) : ℝ) / 2 ^ (m + n) = (i : ℝ) / 2 ^ m := by
      push_cast; rw [pow_add]; field_simp
    have e2 : ((2 ^ n * i + 2 ^ n : ℕ) : ℝ) / 2 ^ (m + n) = ((i : ℝ) + 1) / 2 ^ m := by
      push_cast; rw [pow_add]; field_simp
    obtain ⟨j, hj1, hj2, hj3⟩ := exists_column_of_mem (m + n) (2 ^ n * i) (2 ^ n * i + 2 ^ n)
      (Nat.lt_add_of_pos_right (by positivity)) (x := x) (by rw [e1]; exact hx.1)
      (by rw [e2]; exact hx.2)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj1
    have hk : k < 2 ^ n := by omega
    have hidx : 2 ^ n * i + k < 2 ^ (m + n) := by
      calc 2 ^ n * i + k < 2 ^ n * i + 2 ^ n := hj2
        _ = 2 ^ n * (i + 1) := by ring
        _ ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_left _ hi
        _ = 2 ^ (m + n) := by ring
    -- a net point on the sub-column
    obtain ⟨x₁, hx₁, x₂, hx₂, hosc⟩ := takagi_column_osc_ge ha ha1 (m + n) (2 ^ n * i + k) hidx
    rw [← hhh, ← hδ] at hosc
    have hLδ : 2 * R ≤ L * δ := by
      have := Nat.le_ceil (2 * R / δ)
      rw [← hL, div_le_iff₀ hδpos] at this
      exact this
    obtain ⟨l, hl, hl1, hl2⟩ := exists_net_point (y := y₀ - R) (δ := δ)
      (lo := min (takagi a x₁) (takagi a x)) (hi := max (takagi a x₂) (takagi a x))
      (v := takagi a x) (L := L) hδpos (min_le_right _ _) (le_max_right _ _)
      (by
        have := le_max_left (takagi a x₂) (takagi a x)
        have := min_le_left (takagi a x₁) (takagi a x)
        linarith)
      (by linarith [hxy.1]) (by linarith [hxy.2])
    have hconn : IsPreconnected (takagi a '' column (m + n) (2 ^ n * i + k)) :=
      isPreconnected_Icc.image _ hf.continuousOn
    have hlo : min (takagi a x₁) (takagi a x) ∈ takagi a '' column (m + n) (2 ^ n * i + k) := by
      rcases min_choice (takagi a x₁) (takagi a x) with e | e <;> rw [e]
      · exact Set.mem_image_of_mem _ hx₁
      · exact Set.mem_image_of_mem _ hj3
    have hhi : max (takagi a x₂) (takagi a x) ∈ takagi a '' column (m + n) (2 ^ n * i + k) := by
      rcases max_choice (takagi a x₂) (takagi a x) with e | e <;> rw [e]
      · exact Set.mem_image_of_mem _ hx₂
      · exact Set.mem_image_of_mem _ hj3
    have hmem : y₀ - R + l * δ ∈ takagi a '' column (m + n) (2 ^ n * i + k) :=
      hconn.Icc_subset hlo hhi ⟨hl1, hl2⟩
    have hkS : k ∈ S l := by
      rw [hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hmem⟩
    -- the height
    have hj3' := hj3
    rw [mem_column_iff_div, ← hc] at hj3'
    have hck : c k ∈ column (m + n) (2 ^ n * i + k) := by
      rw [mem_column_iff_div, ← hc]
      exact ⟨le_rfl, hj3'.1.trans hj3'.2⟩
    have hosc2 := takagi_column_osc_le ha ha1 (m + n) (2 ^ n * i + k) hidx hck hj3
    rw [← hK, ← hhh, abs_le] at hosc2
    have hu1 : u k ≤ takagi a x := by
      rw [hu]; exact max_le (by linarith [hxy.1]) (by linarith [hosc2.1])
    have hu2 : takagi a x ≤ u k + W := by
      rw [hu, hW]
      rcases le_total (2 * R) (2 * K * hh) with hc' | hc'
      · rw [min_eq_left hc']
        have := le_max_left (y₀ - R) (takagi a (c k) - K * hh)
        linarith [hxy.2]
      · rw [min_eq_right hc']
        have := le_max_right (y₀ - R) (takagi a (c k) - K * hh)
        linarith [hosc2.2]
    obtain ⟨j', hj', hj'2⟩ := exists_near_multiple hrpos hu1 hu2
    rw [← hM] at hj'
    refine ⟨(c k, u k + j' * r), ?_, ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_image]
      exact ⟨l, hl, k, hkS, j', hj', rfl⟩
    · rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨?_, hj'2⟩
      have h3 : (c k * 2 ^ (m + n) + 1) / 2 ^ (m + n) = c k + r := by
        rw [hr]; field_simp
      have h4 : ((2 ^ n * i + k : ℕ) : ℝ) = c k * 2 ^ (m + n) := by
        rw [hc]; field_simp
      rw [h4, h3] at hj3'
      rw [abs_le]; constructor <;> linarith [hj3'.1, hj3'.2]

/-! ### The cover of a ball, for radii that are powers of `1 / 2` -/

theorem dyadic_cover {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {C₀ ρ : ℝ}
    (hC : 0 ≤ C₀) (hρ : 1 ≤ ρ)
    (h : ∀ m i n : ℕ, i < 2 ^ m → ∀ y : ℝ, (graphSliceCount a m i n y : ℝ) ≤ C₀ * ρ ^ n) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ p ∈ graphOn (takagi a), ∀ m n : ℕ,
      ∃ F : Finset (ℝ × ℝ), (F.card : ℝ) ≤ C₂ * (2 ^ n * ρ ^ n) ∧
        graphOn (takagi a) ∩ Metric.closedBall p (1 / 2 ^ m) ⊆
          ⋃ q ∈ F, Metric.closedBall q (1 / 2 ^ (m + n)) := by
  classical
  obtain ⟨C₁, hC₁, hcol⟩ := column_piece_cover ha ha1 hC hρ h
  have hρ0 : 0 ≤ ρ := by linarith
  refine ⟨3 * C₁, by positivity, ?_⟩
  rintro p ⟨x₀, hx₀, rfl⟩ m n
  obtain ⟨I, hI3, hIlt, hIcov⟩ := exists_three_columns m hx₀
  choose D hD1 hD2 using fun (i : ℕ) (hi : i < 2 ^ m) => hcol m i n hi (takagi a x₀)
  refine ⟨I.attach.biUnion fun i => D i.1 (hIlt i.1 i.2), ?_, ?_⟩
  · have hB0 : 0 ≤ C₁ * (2 ^ n * ρ ^ n) := by positivity
    have hI3' : (I.card : ℝ) ≤ 3 := by exact_mod_cast hI3
    calc ((I.attach.biUnion fun i => D i.1 (hIlt i.1 i.2)).card : ℝ)
        ≤ ∑ i ∈ I.attach, ((D i.1 (hIlt i.1 i.2)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I.attach, C₁ * (2 ^ n * ρ ^ n) := Finset.sum_le_sum fun i _ => hD1 i.1 _
      _ = I.card * (C₁ * (2 ^ n * ρ ^ n)) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ 3 * (C₁ * (2 ^ n * ρ ^ n)) := mul_le_mul_of_nonneg_right hI3' hB0
      _ = 3 * C₁ * (2 ^ n * ρ ^ n) := by ring
  · rintro z ⟨⟨x, hx, rfl⟩, hz⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hz
    obtain ⟨i, hiI, hxi⟩ := hIcov x hx hz.1
    obtain ⟨q, hq, hqz⟩ := hD2 i (hIlt i hiI) x hxi hz.2
    refine Set.mem_iUnion₂.mpr ⟨q, ?_, hqz⟩
    rw [Finset.mem_biUnion]
    exact ⟨⟨i, hiI⟩, Finset.mem_attach _ _, hq⟩

/-! ### The cover of a ball of radius at most `1` -/

theorem small_cover {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {C₀ ρ : ℝ}
    (hC : 0 ≤ C₀) (hρ : 1 ≤ ρ)
    (h : ∀ m i n : ℕ, i < 2 ^ m → ∀ y : ℝ, (graphSliceCount a m i n y : ℝ) ≤ C₀ * ρ ^ n) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ p ∈ graphOn (takagi a), ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
      ∃ F : Finset (ℝ × ℝ), (F.card : ℝ) ≤ C₃ * (R / r) ^ (1 + Real.logb 2 ρ) ∧
        graphOn (takagi a) ∩ Metric.closedBall p R ⊆ ⋃ q ∈ F, Metric.closedBall q r := by
  obtain ⟨C₂, hC₂, hdy⟩ := dyadic_cover ha ha1 hC hρ h
  have ht : 0 ≤ Real.logb 2 ρ := Real.logb_nonneg (by norm_num) hρ
  have hs0 : 0 ≤ 1 + Real.logb 2 ρ := by linarith
  refine ⟨C₂ * 4 ^ (1 + Real.logb 2 ρ), by positivity, ?_⟩
  intro p hp r R hr hrR hR1
  have hRpos : 0 < R := hr.trans_le hrR
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one hRpos hR1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near_of_lt_one hr (hrR.trans hR1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmN : m ≤ N + 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ (N + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon.le
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hmN
  rw [one_div_pow] at hm1 hm2 hN1 hN2
  obtain ⟨F, hF1, hF2⟩ := hdy p hp m n
  refine ⟨F, ?_, ?_⟩
  · have h2n : (2 : ℝ) ^ n ≤ 4 * (R / r) := by
      have e : (2 : ℝ) ^ m * 2 ^ n = 2 * 2 ^ N := by rw [← pow_add, ← hn, pow_succ]; ring
      have a1 : 2 ^ N * r ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hN2; linarith
      have a2 : 1 < R * 2 ^ (m + 1) := by
        rw [div_lt_iff₀ (by positivity)] at hm1; exact hm1
      rw [show 4 * (R / r) = 4 * R / r by ring, le_div_iff₀ hr]
      have h3 : (2 : ℝ) ^ m * (2 ^ n * r) ≤ 2 ^ m * (4 * R) := by
        calc (2 : ℝ) ^ m * (2 ^ n * r) = 2 * (2 ^ N * r) := by rw [← mul_assoc, e]; ring
          _ ≤ 2 := by linarith
          _ ≤ 2 ^ m * (4 * R) := by rw [pow_succ] at a2; linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have hρ2 : (2 : ℝ) ^ Real.logb 2 ρ = ρ :=
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    have hρn : ((2 : ℝ) ^ n) ^ Real.logb 2 ρ = ρ ^ n := by
      rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), hρ2, Real.rpow_natCast]
    have hρn' : (2 : ℝ) ^ n * ρ ^ n = ((2 : ℝ) ^ n) ^ (1 + Real.logb 2 ρ) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, hρn]
    calc (F.card : ℝ) ≤ C₂ * (2 ^ n * ρ ^ n) := hF1
      _ = C₂ * ((2 : ℝ) ^ n) ^ (1 + Real.logb 2 ρ) := by rw [hρn']
      _ ≤ C₂ * (4 * (R / r)) ^ (1 + Real.logb 2 ρ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2n hs0) hC₂
      _ = C₂ * 4 ^ (1 + Real.logb 2 ρ) * (R / r) ^ (1 + Real.logb 2 ρ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  · intro z hz
    have hz' : z ∈ graphOn (takagi a) ∩ Metric.closedBall p (1 / 2 ^ m) :=
      ⟨hz.1, Metric.closedBall_subset_closedBall hm2 hz.2⟩
    have hz'' := hF2 hz'
    rw [Set.mem_iUnion₂] at hz'' ⊢
    obtain ⟨q, hq, hqz⟩ := hz''
    refine ⟨q, hq, Metric.closedBall_subset_closedBall ?_ hqz⟩
    rw [← hn]; exact hN1.le

end Assouad

/-! ### The Assouad dimension of the graph -/

/-- If every slice of every column of the Takagi graph meets at most `C₀ * ρ ^ n` columns that are
`n` levels finer, then the Assouad dimension of the graph is at most `1 + log₂ ρ`. -/
theorem assouadDimLE_graph_takagi {a : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) {C₀ ρ : ℝ}
    (hC : 0 ≤ C₀) (hρ : 1 ≤ ρ)
    (h : ∀ m i n : ℕ, i < 2 ^ m → ∀ y : ℝ, (graphSliceCount a m i n y : ℝ) ≤ C₀ * ρ ^ n) :
    AssouadDimLE (graphOn (takagi a)) (1 + Real.logb 2 ρ) := by
  classical
  have ha0 : 0 ≤ a := by linarith
  have hf : Continuous (takagi a) := continuous_takagi ha0 ha1
  obtain ⟨C₃, hC₃, hsmall⟩ := Assouad.small_cover ha ha1 hC hρ h
  have hcomp : IsCompact (graphOn (takagi a)) :=
    isCompact_Icc.image (continuous_id.prodMk hf)
  obtain ⟨t, htG, htfin, htcov⟩ := hcomp.finite_cover_balls (e := 1) one_pos
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℝ × ℝ), ∀ q, q ∈ T ↔ q ∈ t :=
    ⟨htfin.toFinset, fun q => htfin.mem_toFinset⟩
  have ht0 : 0 ≤ Real.logb 2 ρ := Real.logb_nonneg (by norm_num) hρ
  have hs0 : 0 ≤ 1 + Real.logb 2 ρ := by linarith
  have hTc : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  refine ⟨(T.card + 1) * (C₃ + 1), ?_⟩
  intro p hp r R hr hrR
  have hRr : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
  have hpow : 1 ≤ (R / r) ^ (1 + Real.logb 2 ρ) := Real.one_le_rpow hRr hs0
  by_cases hR1 : R ≤ 1
  · obtain ⟨F, hF1, hF2⟩ := hsmall p hp r R hr hrR hR1
    refine ⟨F, hF1.trans ?_, hF2⟩
    have h1 : C₃ ≤ ((T.card : ℝ) + 1) * (C₃ + 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  · rw [not_le] at hR1
    have hr'pos : 0 < min r 1 := lt_min hr one_pos
    choose Fq hFq1 hFq2 using fun (q : ℝ × ℝ) (hq : q ∈ graphOn (takagi a)) =>
      hsmall q hq (min r 1) 1 hr'pos (min_le_right _ _) le_rfl
    have hTG : ∀ q ∈ T, q ∈ graphOn (takagi a) := fun q hq => htG ((hT q).mp hq)
    refine ⟨T.attach.biUnion fun q => Fq q.1 (hTG q.1 q.2), ?_, ?_⟩
    · have hle : (1 / min r 1) ^ (1 + Real.logb 2 ρ) ≤ (R / r) ^ (1 + Real.logb 2 ρ) := by
        apply Real.rpow_le_rpow (by positivity) _ hs0
        rcases le_total r 1 with h1 | h1
        · rw [min_eq_left h1]
          exact div_le_div_of_nonneg_right hR1.le hr.le
        · rw [min_eq_right h1]; simpa using hRr
      have hX : 0 ≤ (R / r) ^ (1 + Real.logb 2 ρ) := by linarith
      calc ((T.attach.biUnion fun q => Fq q.1 (hTG q.1 q.2)).card : ℝ)
          ≤ ∑ q ∈ T.attach, ((Fq q.1 (hTG q.1 q.2)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ T.attach, C₃ * (R / r) ^ (1 + Real.logb 2 ρ) :=
            Finset.sum_le_sum fun q _ =>
              (hFq1 q.1 _).trans (mul_le_mul_of_nonneg_left hle hC₃)
        _ = T.card * (C₃ * (R / r) ^ (1 + Real.logb 2 ρ)) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        _ ≤ (T.card + 1) * (C₃ + 1) * (R / r) ^ (1 + Real.logb 2 ρ) := by
            nlinarith [mul_nonneg hTc hX, mul_nonneg hC₃ hX, mul_nonneg (mul_nonneg hTc hC₃) hX]
    · rintro z ⟨hzG, -⟩
      have hz1 := htcov hzG
      rw [Set.mem_iUnion₂] at hz1
      obtain ⟨q, hqt, hzq⟩ := hz1
      have hqT : q ∈ T := (hT q).mpr hqt
      have hz2 : z ∈ graphOn (takagi a) ∩ Metric.closedBall q 1 :=
        ⟨hzG, Metric.ball_subset_closedBall hzq⟩
      have hz3 := hFq2 q (hTG q hqT) hz2
      rw [Set.mem_iUnion₂] at hz3 ⊢
      obtain ⟨w, hw, hzw⟩ := hz3
      refine ⟨w, ?_, Metric.closedBall_subset_closedBall (min_le_left _ _) hzw⟩
      rw [Finset.mem_biUnion]
      exact ⟨⟨q, hqT⟩, Finset.mem_attach _ _, hw⟩

end Fractals
