/-
Blocks (Lemma L and Lemma B of `research/2026-11-15-deeper/proofs.md`, Part I).

A block of value `s` and level `n` has `2 ^ n` points. The point number `j` has the two
coordinates `yy s n j` (a finite Cantor set of dimension `s`) and `zz s n j = rho ^ (j + 1)`
(a sequence that falls very fast). Every linear image `d + a * yy + b * zz` of the block has
gauge `(s, 2000, 1)`, with one constant for all `s, n, d, a, b`.
-/
import Mathlib
import Fractals.Shadows
import Fractals.Profile.Gauge
import Fractals.Profile.Cantor

open Set Metric

namespace Fractals.Profile

/-- The ratio of the Cantor set of dimension `s`. -/
noncomputable def lam (s : ℝ) : ℝ := (2 : ℝ) ^ (-(1 / s))

/-- The ratio of the heights of a block of value `s` and level `n`. -/
noncomputable def rho (s : ℝ) (n : ℕ) : ℝ := lam s ^ n / 1000

/-- The height of the point number `j` of a block. -/
noncomputable def zz (s : ℝ) (n j : ℕ) : ℝ := rho s n ^ (j + 1)

/-- The Cantor coordinate of the point number `j` of a block. -/
noncomputable def yy (s : ℝ) (n j : ℕ) : ℝ := cantorPt (lam s) n j

/-- The width of a block whose direction is protected up to `η`. -/
noncomputable def epsB (s : ℝ) (n : ℕ) (η : ℝ) : ℝ := η * zz s n (2 ^ n - 1) / 100

/-- The block is seen in full from the directions `θ` with `|sin (θ - c)| < omegaB s n η`. -/
noncomputable def omegaB (s : ℝ) (n : ℕ) (η : ℝ) : ℝ := epsB s n η * lam s ^ n / 20

/-- The point number `j` of the block with direction `c`, moved to `t` and scaled by `v`. -/
noncomputable def blockPt (s : ℝ) (n : ℕ) (c η : ℝ) (t : ℝ × ℝ) (v : ℝ) (j : ℕ) : ℝ × ℝ :=
  (t.1 + v * (epsB s n η * yy s n j * Real.cos c - zz s n j * Real.sin c),
   t.2 + v * (epsB s n η * yy s n j * Real.sin c + zz s n j * Real.cos c))

theorem lam_pos (s : ℝ) : 0 < lam s := Real.rpow_pos_of_pos (by norm_num) _

theorem lam_le_one {s : ℝ} (hs : 0 < s) : lam s ≤ 1 := by
  unfold lam
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  have : 0 < 1 / s := by positivity
  linarith

theorem lam_le_half {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : lam s ≤ 1 / 2 := by
  unfold lam
  have h : -(1 / s) ≤ -1 := by
    have : 1 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
    linarith
  calc (2 : ℝ) ^ (-(1 / s)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num

theorem lam_rpow {s : ℝ} (hs : 0 < s) : lam s ^ s = 1 / 2 := by
  unfold lam
  rw [← Real.rpow_mul (by norm_num)]
  have : -(1 / s) * s = -1 := by field_simp
  rw [this, Real.rpow_neg_one]; norm_num

theorem lam_pow_pos (s : ℝ) (n : ℕ) : 0 < lam s ^ n := pow_pos (lam_pos s) n

theorem lam_pow_le_one {s : ℝ} (hs : 0 < s) (n : ℕ) : lam s ^ n ≤ 1 :=
  pow_le_one₀ (lam_pos s).le (lam_le_one hs)

theorem rho_pos (s : ℝ) (n : ℕ) : 0 < rho s n := div_pos (lam_pow_pos s n) (by norm_num)

theorem rho_le {s : ℝ} (hs : 0 < s) (n : ℕ) : rho s n ≤ 1 / 1000 := by
  unfold rho
  have := lam_pow_le_one hs n
  linarith

theorem zz_pos (s : ℝ) (n j : ℕ) : 0 < zz s n j := pow_pos (rho_pos s n) _

theorem zz_succ (s : ℝ) (n j : ℕ) : zz s n (j + 1) = rho s n * zz s n j := by
  unfold zz; ring

theorem zz_anti {s : ℝ} (hs : 0 < s) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) : zz s n k ≤ zz s n j := by
  unfold zz
  exact pow_le_pow_of_le_one (rho_pos s n).le ((rho_le hs n).trans (by norm_num)) (by omega)

theorem zz_le_rho_mul {s : ℝ} (hs : 0 < s) (n : ℕ) {j k : ℕ} (hjk : j < k) :
    zz s n k ≤ rho s n * zz s n j := by
  rw [← zz_succ]
  exact zz_anti hs n hjk

theorem zz_le {s : ℝ} (hs : 0 < s) (n j : ℕ) : zz s n j ≤ 1 / 1000 := by
  have h := zz_anti hs n (Nat.zero_le j)
  have h0 : zz s n 0 = rho s n := by unfold zz; simp
  rw [h0] at h
  exact h.trans (rho_le hs n)

/-- For `j < k` the height number `k` is at most a thousandth of the height number `j`. -/
theorem zz_lt_small {s : ℝ} (hs : 0 < s) (n : ℕ) {j k : ℕ} (hjk : j < k) :
    1000 * zz s n k ≤ zz s n j := by
  have h1 := zz_le_rho_mul hs n hjk
  have h2 := rho_le hs n
  have h3 := zz_pos s n j
  nlinarith

theorem yy_nonneg {s : ℝ} (hs : 0 < s) (n j : ℕ) : 0 ≤ yy s n j :=
  cantorPt_nonneg (lam_pos s).le (lam_le_one hs) n j

theorem yy_le_one {s : ℝ} (hs : 0 < s) (n j : ℕ) : yy s n j ≤ 1 :=
  cantorPt_le_one (lam_pos s).le (lam_le_one hs) n j

theorem abs_yy_sub_le {s : ℝ} (hs : 0 < s) (n j k : ℕ) : |yy s n j - yy s n k| ≤ 1 := by
  have h1 := yy_nonneg hs n j
  have h2 := yy_le_one hs n j
  have h3 := yy_nonneg hs n k
  have h4 := yy_le_one hs n k
  rw [abs_le]; constructor <;> linarith

theorem yy_sep {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (n : ℕ) {j k : ℕ} (hj : j < 2 ^ n)
    (hk : k < 2 ^ n) (hjk : j ≠ k) : lam s ^ n ≤ |yy s n j - yy s n k| :=
  cantorPt_sep (lam_pos s) (lam_le_half hs hs1) n hj hk hjk

theorem epsB_pos (s : ℝ) (n : ℕ) {η : ℝ} (hη : 0 < η) : 0 < epsB s n η :=
  div_pos (mul_pos hη (zz_pos s n _)) (by norm_num)

theorem omegaB_pos (s : ℝ) (n : ℕ) {η : ℝ} (hη : 0 < η) : 0 < omegaB s n η :=
  div_pos (mul_pos (epsB_pos s n hη) (lam_pow_pos s n)) (by norm_num)

theorem epsB_le {s : ℝ} (n : ℕ) {η : ℝ} (hη1 : η ≤ 1) :
    epsB s n η ≤ zz s n (2 ^ n - 1) / 100 := by
  unfold epsB
  have := zz_pos s n (2 ^ n - 1)
  have : η * zz s n (2 ^ n - 1) ≤ 1 * zz s n (2 ^ n - 1) :=
    mul_le_mul_of_nonneg_right hη1 this.le
  linarith

/-- The sum of a small term and a main term. -/
theorem abs_add_bounds {X Y δ : ℝ} (hX : |X| ≤ δ) : |Y| - δ ≤ |X + Y| ∧ |X + Y| ≤ |Y| + δ := by
  obtain ⟨h1, h2⟩ := abs_le.mp hX
  constructor
  · rcases le_total 0 Y with hY | hY
    · rw [abs_of_nonneg hY]; linarith [le_abs_self (X + Y)]
    · rw [abs_of_nonpos hY]; linarith [neg_abs_le (X + Y)]
  · rw [abs_le]; constructor <;> linarith [neg_abs_le Y, le_abs_self Y]

/-- It is enough to compare the distances of two families for pairs of indices `i < j`. -/
theorem bilip_of_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {S : Set ℕ}
    {f : ℕ → X} {g : ℕ → Y} {α β : ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → α * dist (f i) (f j) ≤ dist (g i) (g j) ∧
      dist (g i) (g j) ≤ β * dist (f i) (f j)) :
    ∀ i ∈ S, ∀ j ∈ S, α * dist (f i) (f j) ≤ dist (g i) (g j) ∧
      dist (g i) (g j) ≤ β * dist (f i) (f j) := by
  intro i hi j hj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact h i hi j hj hij
  · subst hij; simp
  · have := h j hj i hi hij
    rwa [dist_comm (f j), dist_comm (g j)] at this

/-- **Lemma L.** The heights of a block have gauge `(0, 13, 1)`. -/
theorem hasGauge_zz {s : ℝ} (hs : 0 < s) (n : ℕ) (S : Set ℕ) : HasGauge (zz s n '' S) 0 13 1 := by
  have h := HasGauge.glue (X := ℝ) (0 : ℝ) (a := zz s n) (E := fun j => {zz s n j}) (σ := 0)
    (K := 1) (d := 0) le_rfl (fun j => zz_pos s n j) ?_ ?_ ?_
  · refine (h.mono le_rfl (by norm_num) (by norm_num)).subset ?_
    rintro _ ⟨j, -, rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨j, rfl⟩)
  · intro m
    rw [zz_succ]
    have h1 := rho_le hs n
    have h2 := zz_pos s n m
    nlinarith
  · intro m p hp
    rw [mem_singleton_iff] at hp
    subst hp
    rw [Real.dist_eq, sub_zero, abs_of_pos (zz_pos s n m)]
    constructor <;> linarith [zz_pos s n m]
  · intro m
    exact hasGauge_of_subsingleton subsingleton_singleton

/-- **Lemma B (iii), far from aligned.** On a set of indices where the term `b * zz` is at least
ten times `|a|`, the linear image has gauge `(0, 1000, 1)`. -/
theorem hasGauge_lin_far {s : ℝ} (hs : 0 < s) (n : ℕ) (d a b : ℝ) (S : Set ℕ)
    (hS : ∀ j ∈ S, 10 * |a| ≤ |b| * zz s n j) :
    HasGauge ((fun j => d + a * yy s n j + b * zz s n j) '' S) 0 1000 1 := by
  rcases eq_or_ne b 0 with hb | hb
  · have hsub : ((fun j => d + a * yy s n j + b * zz s n j) '' S).Subsingleton := by
      rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
      have ha : a = 0 := by
        have h := hS j hj
        rw [hb, abs_zero, zero_mul] at h
        exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg a))
      simp [ha, hb]
    exact (hasGauge_of_subsingleton hsub).mono le_rfl (by norm_num) (by norm_num)
  · have hb' : 0 < |b| := abs_pos.mpr hb
    have h := (hasGauge_zz hs n S).image_bilip
      (g := fun j => d + a * yy s n j + b * zz s n j) le_rfl zero_le_one
      (α := 9 / 10 * |b|) (β := 11 / 10 * |b|) (Λ := 2) (by positivity) (by linarith)
      (by linarith) (bilip_of_lt ?_)
    · exact h.mono le_rfl (by norm_num) le_rfl
    · intro j hj k hk hjk
      have hZ := zz_lt_small hs n hjk
      have hZk := zz_pos s n k
      have hD : 0 ≤ zz s n j - zz s n k := by linarith
      have hX : |a * (yy s n j - yy s n k)| ≤ |a| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg a) (abs_yy_sub_le hs n j k)
      have hY : |b * (zz s n j - zz s n k)| = |b| * (zz s n j - zz s n k) := by
        rw [abs_mul, abs_of_nonneg hD]
      have ha : 10 * |a| ≤ |b| * (zz s n j - zz s n k) :=
        (hS k hk).trans (mul_le_mul_of_nonneg_left (by linarith) hb'.le)
      obtain ⟨h1, h2⟩ := abs_add_bounds (Y := b * (zz s n j - zz s n k)) hX
      rw [hY] at h1 h2
      have e : d + a * yy s n j + b * zz s n j - (d + a * yy s n k + b * zz s n k)
          = a * (yy s n j - yy s n k) + b * (zz s n j - zz s n k) := by ring
      simp only [Real.dist_eq]
      rw [e, abs_of_nonneg hD]
      constructor <;> linarith

/-- **Lemma B (i), the aligned part.** On a set of indices where the term `b * zz` is at most
`|a| lam ^ n / 10`, the linear image has gauge `(s, 128, 0)`. -/
theorem hasGauge_lin_near {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (n : ℕ) (d a b : ℝ) (S : Set ℕ)
    (hS : ∀ j ∈ S, j < 2 ^ n ∧ |b| * zz s n j ≤ |a| * lam s ^ n / 10) :
    HasGauge ((fun j => d + a * yy s n j + b * zz s n j) '' S) s 128 0 := by
  rcases eq_or_ne a 0 with ha | ha
  · have hsub : ((fun j => d + a * yy s n j + b * zz s n j) '' S).Subsingleton := by
      rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
      have hb : b = 0 := by
        have h := (hS j hj).2
        rw [ha, abs_zero, zero_mul, zero_div] at h
        have hz := zz_pos s n j
        have : |b| ≤ 0 := by
          by_contra hcon
          have : 0 < |b| * zz s n j := mul_pos (not_le.mp hcon) hz
          linarith
        exact abs_eq_zero.mp (le_antisymm this (abs_nonneg b))
      simp [ha, hb]
    exact (hasGauge_of_subsingleton hsub).mono hs.le (by norm_num) le_rfl
  · have ha' : 0 < |a| := abs_pos.mpr ha
    have hY : HasGauge (yy s n '' S) s 16 0 :=
      (hasGauge_cantor (lam_pos s) (lam_le_half hs hs1) hs (lam_rpow hs) n).subset
        (image_mono fun j hj => (hS j hj).1)
    have h := hY.image_bilip
      (g := fun j => d + a * yy s n j + b * zz s n j) hs.le hs1
      (α := 9 / 10 * |a|) (β := 11 / 10 * |a|) (Λ := 2) (by positivity) (by linarith)
      (by linarith) (bilip_of_lt ?_)
    · exact h.mono le_rfl (by norm_num) le_rfl
    · intro j hj k hk hjk
      have hZ := zz_lt_small hs n hjk
      have hZk := zz_pos s n k
      have hD : 0 ≤ zz s n j - zz s n k := by linarith
      have hsep := yy_sep hs hs1 n (hS j hj).1 (hS k hk).1 hjk.ne
      have hX : |b * (zz s n j - zz s n k)| ≤ |a| * |yy s n j - yy s n k| / 10 := by
        rw [abs_mul, abs_of_nonneg hD]
        have h1 : |b| * (zz s n j - zz s n k) ≤ |b| * zz s n j :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg b)
        have h2 := (hS j hj).2
        have h3 : |a| * lam s ^ n ≤ |a| * |yy s n j - yy s n k| :=
          mul_le_mul_of_nonneg_left hsep ha'.le
        linarith
      obtain ⟨h1, h2⟩ := abs_add_bounds (Y := a * (yy s n j - yy s n k)) hX
      rw [abs_mul] at h1 h2
      have e : d + a * yy s n j + b * zz s n j - (d + a * yy s n k + b * zz s n k)
          = b * (zz s n j - zz s n k) + a * (yy s n j - yy s n k) := by ring
      simp only [Real.dist_eq]
      rw [e]
      constructor <;> linarith

/-- **Lemma B (i), every direction.** Every linear image of a block has gauge `(s, 2000, 1)`. -/
theorem hasGauge_lin {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (n : ℕ) (d a b : ℝ) :
    HasGauge ((fun j => d + a * yy s n j + b * zz s n j) '' {j | j < 2 ^ n}) s 2000 1 := by
  set g : ℕ → ℝ := fun j => d + a * yy s n j + b * zz s n j with hg
  set S1 : Set ℕ := {j | j < 2 ^ n ∧ |b| * zz s n j ≤ |a| * lam s ^ n / 10} with hS1
  set S3 : Set ℕ := {j | 10 * |a| ≤ |b| * zz s n j} with hS3
  set S2 : Set ℕ := {j | |a| * lam s ^ n / 10 < |b| * zz s n j ∧ |b| * zz s n j < 10 * |a|}
    with hS2
  have hcover : {j | j < 2 ^ n} ⊆ S1 ∪ S3 ∪ S2 := by
    intro j hj
    by_cases h1 : |b| * zz s n j ≤ |a| * lam s ^ n / 10
    · exact Or.inl (Or.inl ⟨hj, h1⟩)
    · by_cases h3 : 10 * |a| ≤ |b| * zz s n j
      · exact Or.inl (Or.inr h3)
      · exact Or.inr ⟨not_le.mp h1, not_le.mp h3⟩
  have h1 : HasGauge (g '' S1) s 128 0 := hasGauge_lin_near hs hs1 n d a b S1 (fun j hj => hj)
  have h3 : HasGauge (g '' S3) 0 1000 1 := hasGauge_lin_far hs n d a b S3 (fun j hj => hj)
  have hno : ∀ j ∈ S2, ∀ k ∈ S2, j < k → False := by
    intro j hj k hk hjk
    have hz := zz_le_rho_mul hs n hjk
    have hρ : rho s n = lam s ^ n / 1000 := rfl
    have hl := lam_pow_pos s n
    have e1 : |b| * zz s n k ≤ rho s n * (|b| * zz s n j) := by
      have := mul_le_mul_of_nonneg_left hz (abs_nonneg b)
      linarith [this, mul_comm (rho s n) (|b| * zz s n j), mul_assoc |b| (rho s n) (zz s n j),
        mul_left_comm |b| (rho s n) (zz s n j)]
    have e2 : rho s n * (|b| * zz s n j) ≤ rho s n * (10 * |a|) :=
      mul_le_mul_of_nonneg_left hj.2.le (rho_pos s n).le
    have e3 : rho s n * (10 * |a|) = |a| * lam s ^ n / 100 := by rw [hρ]; ring
    have e4 : 0 ≤ |a| * lam s ^ n := mul_nonneg (abs_nonneg a) hl.le
    have := hk.1
    linarith
  have h2 : HasGauge (g '' S2) 0 1 0 := by
    apply hasGauge_of_subsingleton
    rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
    rcases lt_trichotomy j k with h | h | h
    · exact (hno j hj k hk h).elim
    · rw [h]
    · exact (hno k hk j hj h).elim
  have h := ((h1.mono le_rfl le_rfl (Nat.zero_le 1)).union (h3.mono hs.le le_rfl le_rfl)).union
    (h2.mono hs.le le_rfl (Nat.zero_le 1))
  refine (h.subset ?_).mono le_rfl (by norm_num) le_rfl
  rw [← image_union, ← image_union]
  exact image_mono hcover

theorem abs_zz_sub_le {s : ℝ} (hs : 0 < s) (n j k : ℕ) : |zz s n j - zz s n k| ≤ zz s n 0 := by
  have h1 := zz_anti hs n (Nat.zero_le j)
  have h2 := zz_anti hs n (Nat.zero_le k)
  have h3 := zz_pos s n j
  have h4 := zz_pos s n k
  rw [abs_le]; constructor <;> linarith

/-- **Lemma B (ii), aligned, first half.** If `|b| zz 0 ≤ |a| lam ^ n / 10`, then different
points of the linear image are at least `0.9 |a| lam ^ n` apart. -/
theorem lin_separated {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (n : ℕ) (d a b : ℝ)
    (hab : |b| * zz s n 0 ≤ |a| * lam s ^ n / 10) {j k : ℕ} (hj : j < 2 ^ n) (hk : k < 2 ^ n)
    (hjk : j ≠ k) :
    9 / 10 * |a| * lam s ^ n ≤
      |(d + a * yy s n j + b * zz s n j) - (d + a * yy s n k + b * zz s n k)| := by
  have hsep := yy_sep hs hs1 n hj hk hjk
  have hX : |b * (zz s n j - zz s n k)| ≤ |a| * lam s ^ n / 10 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_zz_sub_le hs n j k) (abs_nonneg b)).trans hab
  obtain ⟨h1, -⟩ := abs_add_bounds (Y := a * (yy s n j - yy s n k)) hX
  rw [abs_mul] at h1
  have e : d + a * yy s n j + b * zz s n j - (d + a * yy s n k + b * zz s n k)
      = b * (zz s n j - zz s n k) + a * (yy s n j - yy s n k) := by ring
  rw [e]
  have h3 : |a| * lam s ^ n ≤ |a| * |yy s n j - yy s n k| :=
    mul_le_mul_of_nonneg_left hsep (abs_nonneg a)
  linarith

/-- **Lemma B (ii), aligned, second half.** All points of the linear image lie within `1.1 |a|`
of each other. -/
theorem lin_close {s : ℝ} (hs : 0 < s) (n : ℕ) (d a b : ℝ)
    (hab : |b| * zz s n 0 ≤ |a| * lam s ^ n / 10) (j k : ℕ) :
    |(d + a * yy s n j + b * zz s n j) - (d + a * yy s n k + b * zz s n k)| ≤ 11 / 10 * |a| := by
  have hX : |b * (zz s n j - zz s n k)| ≤ |a| * lam s ^ n / 10 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_zz_sub_le hs n j k) (abs_nonneg b)).trans hab
  obtain ⟨-, h2⟩ := abs_add_bounds (Y := a * (yy s n j - yy s n k)) hX
  rw [abs_mul] at h2
  have e : d + a * yy s n j + b * zz s n j - (d + a * yy s n k + b * zz s n k)
      = b * (zz s n j - zz s n k) + a * (yy s n j - yy s n k) := by ring
  rw [e]
  have h3 : |a| * |yy s n j - yy s n k| ≤ |a| * 1 :=
    mul_le_mul_of_nonneg_left (abs_yy_sub_le hs n j k) (abs_nonneg a)
  have h4 : |a| * lam s ^ n ≤ |a| * 1 :=
    mul_le_mul_of_nonneg_left (lam_pow_le_one hs n) (abs_nonneg a)
  linarith

/-- The shadow of a point of a block is a linear image as in Lemma B. -/
theorem shadow_blockPt (θ s : ℝ) (n : ℕ) (c η : ℝ) (t : ℝ × ℝ) (v : ℝ) (j : ℕ) :
    shadow θ (blockPt s n c η t v j) =
      shadow θ t + (v * epsB s n η * Real.cos (θ - c)) * yy s n j
        + (v * Real.sin (θ - c)) * zz s n j := by
  simp only [shadow, blockPt]
  rw [Real.cos_sub, Real.sin_sub]
  ring

/-- The two coordinates of a point of the unscaled block are small. -/
theorem block_coord_le {s : ℝ} (hs : 0 < s) (n : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (j : ℕ) (p q : ℝ) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    |epsB s n η * yy s n j * p + zz s n j * q| ≤ 1 := by
  have hε := epsB_pos s n hη
  have hε1 : epsB s n η ≤ 1 / 100000 := by
    have := epsB_le (s := s) n hη1
    have := zz_le hs n (2 ^ n - 1)
    linarith
  have hz := zz_pos s n j
  have hz1 := zz_le hs n j
  have hy0 := yy_nonneg hs n j
  have hy1 := yy_le_one hs n j
  have h1 : |epsB s n η * yy s n j * p| ≤ epsB s n η := by
    rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_nonneg hy0]
    calc epsB s n η * yy s n j * |p| ≤ epsB s n η * 1 * 1 := by gcongr
      _ = epsB s n η := by ring
  have h2 : |zz s n j * q| ≤ zz s n j := by
    rw [abs_mul, abs_of_pos hz]
    exact mul_le_of_le_one_right hz.le hq
  have := (abs_add_bounds (Y := zz s n j * q) h1).2
  linarith

/-- A block lies within `v` of its place `t`, in each coordinate. -/
theorem blockPt_near {s : ℝ} (hs : 0 < s) (n : ℕ) (c : ℝ) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (t : ℝ × ℝ) {v : ℝ} (hv : 0 ≤ v) (j : ℕ) :
    |(blockPt s n c η t v j).1 - t.1| ≤ v ∧ |(blockPt s n c η t v j).2 - t.2| ≤ v := by
  simp only [blockPt]
  constructor
  · have h := block_coord_le hs n hη hη1 j (Real.cos c) (-Real.sin c) (Real.abs_cos_le_one c)
      (by rw [abs_neg]; exact Real.abs_sin_le_one c)
    have e : t.1 + v * (epsB s n η * yy s n j * Real.cos c - zz s n j * Real.sin c) - t.1
        = v * (epsB s n η * yy s n j * Real.cos c + zz s n j * -Real.sin c) := by ring
    rw [e, abs_mul, abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv h
  · have h := block_coord_le hs n hη hη1 j (Real.sin c) (Real.cos c) (Real.abs_sin_le_one c)
      (Real.abs_cos_le_one c)
    have e : t.2 + v * (epsB s n η * yy s n j * Real.sin c + zz s n j * Real.cos c) - t.2
        = v * (epsB s n η * yy s n j * Real.sin c + zz s n j * Real.cos c) := by ring
    rw [e, abs_mul, abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv h

/-- **Lemma B (iv), in the plane.** A block has gauge `(0, 2000, 1)` in the plane. -/
theorem hasGauge_blockPt {s : ℝ} (hs : 0 < s) (n : ℕ) (c : ℝ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (t : ℝ × ℝ) {v : ℝ} (hv : 0 < v) :
    HasGauge (blockPt s n c η t v '' {j | j < 2 ^ n}) 0 2000 1 := by
  have h := (hasGauge_zz hs n {j | j < 2 ^ n}).image_bilip
    (g := blockPt s n c η t v) le_rfl zero_le_one
    (α := 49 / 100 * v) (β := 101 / 100 * v) (Λ := 3) (by positivity) (by linarith)
    (by linarith) (bilip_of_lt ?_)
  · exact h.mono le_rfl (by norm_num) le_rfl
  · intro j hj k hk hjk
    have hk' : k ≤ 2 ^ n - 1 := by
      have : k < 2 ^ n := hk
      omega
    have hZ := zz_lt_small hs n hjk
    have hZk := zz_pos s n k
    set D := zz s n j - zz s n k with hDdef
    have hD : 0 ≤ D := by linarith
    have hDk : zz s n k ≤ D := by linarith
    have hε := epsB_pos s n hη
    have hεD : epsB s n η ≤ D / 100 := by
      have h1 := epsB_le (s := s) n hη1
      have h2 := zz_anti hs n hk'
      linarith
    have hy := abs_yy_sub_le hs n j k
    -- the two coordinates of the difference
    have key : ∀ p q : ℝ, |p| ≤ 1 → |q| ≤ 1 →
        |q| * D - epsB s n η ≤ |epsB s n η * (yy s n j - yy s n k) * p + D * q| ∧
        |epsB s n η * (yy s n j - yy s n k) * p + D * q| ≤ D + epsB s n η := by
      intro p q hp hq
      have h1 : |epsB s n η * (yy s n j - yy s n k) * p| ≤ epsB s n η := by
        rw [abs_mul, abs_mul, abs_of_pos hε]
        calc epsB s n η * |yy s n j - yy s n k| * |p| ≤ epsB s n η * 1 * 1 := by gcongr
          _ = epsB s n η := by ring
      obtain ⟨h2, h3⟩ := abs_add_bounds (Y := D * q) h1
      rw [abs_mul, abs_of_nonneg hD] at h2 h3
      have h4 : D * |q| ≤ D * 1 := mul_le_mul_of_nonneg_left hq hD
      constructor <;> linarith
    have e1 : (blockPt s n c η t v j).1 - (blockPt s n c η t v k).1
        = v * (epsB s n η * (yy s n j - yy s n k) * Real.cos c + D * -Real.sin c) := by
      simp only [blockPt, hDdef]; ring
    have e2 : (blockPt s n c η t v j).2 - (blockPt s n c η t v k).2
        = v * (epsB s n η * (yy s n j - yy s n k) * Real.sin c + D * Real.cos c) := by
      simp only [blockPt, hDdef]; ring
    obtain ⟨k1, k2⟩ := key (Real.cos c) (-Real.sin c) (Real.abs_cos_le_one c)
      (by rw [abs_neg]; exact Real.abs_sin_le_one c)
    obtain ⟨k3, k4⟩ := key (Real.sin c) (Real.cos c) (Real.abs_sin_le_one c)
      (Real.abs_cos_le_one c)
    rw [abs_neg] at k1
    have hdz : dist (zz s n j) (zz s n k) = D := by
      rw [Real.dist_eq, abs_of_nonneg hD]
    rw [hdz, Prod.dist_eq, Real.dist_eq, Real.dist_eq, e1, e2, abs_mul, abs_mul, abs_of_pos hv]
    constructor
    · -- one of the two coordinates is large
      have htrig : 1 / 2 ≤ |Real.sin c| ∨ 1 / 2 ≤ |Real.cos c| := by
        by_contra hcon
        rw [not_or, not_le, not_le] at hcon
        obtain ⟨hs', hc'⟩ := hcon
        have h1 : Real.sin c ^ 2 < 1 / 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin c)]
        have h2 : Real.cos c ^ 2 < 1 / 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos c)]
        have := Real.sin_sq_add_cos_sq c
        linarith
      rcases htrig with ht | ht
      · refine le_trans ?_ (le_max_left _ _)
        have h5 : D * (1 / 2) ≤ |Real.sin c| * D := by nlinarith
        have h6 : 49 / 100 * D ≤
            |epsB s n η * (yy s n j - yy s n k) * Real.cos c + D * -Real.sin c| := by linarith
        calc 49 / 100 * v * D = v * (49 / 100 * D) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h6 hv.le
      · refine le_trans ?_ (le_max_right _ _)
        have h5 : D * (1 / 2) ≤ |Real.cos c| * D := by nlinarith
        have h6 : 49 / 100 * D ≤
            |epsB s n η * (yy s n j - yy s n k) * Real.sin c + D * Real.cos c| := by linarith
        calc 49 / 100 * v * D = v * (49 / 100 * D) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h6 hv.le
    · apply max_le
      · calc v * |epsB s n η * (yy s n j - yy s n k) * Real.cos c + D * -Real.sin c|
            ≤ v * (D + epsB s n η) := mul_le_mul_of_nonneg_left k2 hv.le
          _ ≤ 101 / 100 * v * D := by nlinarith
      · calc v * |epsB s n η * (yy s n j - yy s n k) * Real.sin c + D * Real.cos c|
            ≤ v * (D + epsB s n η) := mul_le_mul_of_nonneg_left k4 hv.le
          _ ≤ 101 / 100 * v * D := by nlinarith

/-- The lower bound from aligned blocks: if a set on the line holds, for arbitrarily large `n`,
`2 ^ n` points that are `0.9 A lam ^ n` apart and within `1.1 A` of each other, then no `t < s`
bounds its Assouad dimension. -/
theorem not_assouadDimLE_of_blocks {E : Set ℝ} {s t : ℝ} (hs : 0 < s) (hts : t < s)
    (h : ∀ n₀ : ℕ, ∃ n, n₀ ≤ n ∧ ∃ (A : ℝ) (q : ℕ → ℝ), 0 < A ∧ (∀ j < 2 ^ n, q j ∈ E) ∧
      (∀ j < 2 ^ n, ∀ k < 2 ^ n, j ≠ k → 9 / 10 * A * lam s ^ n ≤ |q j - q k|) ∧
      (∀ j < 2 ^ n, ∀ k < 2 ^ n, |q j - q k| ≤ 11 / 10 * A)) :
    ¬ AssouadDimLE E t := by
  classical
  rintro ⟨C, hC⟩
  set γ : ℝ := 1 - t / s with hγ
  have hγpos : 0 < γ := by
    rw [hγ, sub_pos, div_lt_one hs]; exact hts
  have hbase : (1 : ℝ) < 2 ^ γ := Real.one_lt_rpow (by norm_num) hγpos
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (C * 8 ^ t) hbase
  obtain ⟨n, hn, A, q, hA, hqE, hsep, hclose⟩ := h n₀
  have hln : 0 < lam s ^ n := lam_pow_pos s n
  have hl1 : lam s ^ n ≤ 1 := lam_pow_le_one hs n
  have h2n : 0 < 2 ^ n := by positivity
  have hr : 0 < A * lam s ^ n / 4 := by positivity
  have hrR : A * lam s ^ n / 4 ≤ 2 * A := by nlinarith
  obtain ⟨F, hF, hcov⟩ := hC (q 0) (hqE 0 h2n) _ _ hr hrR
  have hex : ∀ j ∈ Finset.range (2 ^ n), ∃ f ∈ F, |q j - f| ≤ A * lam s ^ n / 4 := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hmem : q j ∈ E ∩ closedBall (q 0) (2 * A) := ⟨hqE j hj', by
      rw [mem_closedBall, Real.dist_eq]
      have := hclose j hj' 0 h2n
      linarith⟩
    have h1 := hcov hmem
    simp only [mem_iUnion, mem_closedBall, Real.dist_eq, exists_prop] at h1
    exact h1
  choose! f hfF hfd using hex
  have hcard : 2 ^ n ≤ F.card := by
    have h1 := Finset.card_le_card_of_injOn (s := Finset.range (2 ^ n)) (t := F) f
      (fun j hj => hfF j hj) ?_
    · simpa using h1
    · intro j hj k hk hjk
      by_contra hne
      have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
      have h1 := hsep j hj' k hk' hne
      have h2 := hfd j (Finset.mem_coe.mp hj)
      have h3 := hfd k (Finset.mem_coe.mp hk)
      rw [hjk] at h2
      have h4 : |q j - q k| ≤ A * lam s ^ n / 4 + A * lam s ^ n / 4 := by
        have e : q j - q k = (q j - f k) - (q k - f k) := by ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add h2 h3)
      have : 0 < A * lam s ^ n := by positivity
      linarith
  have hR : 2 * A / (A * lam s ^ n / 4) = 8 / lam s ^ n := by
    field_simp
    ring
  rw [hR] at hF
  have e1 : lam s ^ n = (2 : ℝ) ^ (-((n : ℝ) / s)) := by
    unfold lam
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  have e2 : ((lam s ^ n) ^ t)⁻¹ = (2 : ℝ) ^ ((n : ℝ) * (t / s)) := by
    rw [e1, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    field_simp
  have hpow : (8 / lam s ^ n) ^ t = 8 ^ t * (2 : ℝ) ^ ((n : ℝ) * (t / s)) := by
    rw [Real.div_rpow (by norm_num) hln.le, div_eq_mul_inv, e2]
  have h2n' : (2 : ℝ) ^ n = (2 ^ γ) ^ n * 2 ^ ((n : ℝ) * (t / s)) := by
    rw [← Real.rpow_natCast (2 ^ γ), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_natCast 2 n]
    congr 1
    rw [hγ]; ring
  have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * (t / s)) := Real.rpow_pos_of_pos (by norm_num) _
  have hfinal : ((2 : ℝ) ^ γ) ^ n ≤ C * 8 ^ t := by
    have h1 : ((2 : ℝ) ^ γ) ^ n * 2 ^ ((n : ℝ) * (t / s))
        ≤ (C * 8 ^ t) * 2 ^ ((n : ℝ) * (t / s)) := by
      calc ((2 : ℝ) ^ γ) ^ n * 2 ^ ((n : ℝ) * (t / s)) = (2 : ℝ) ^ n := h2n'.symm
        _ ≤ (F.card : ℝ) := by exact_mod_cast hcard
        _ ≤ C * (8 / lam s ^ n) ^ t := hF
        _ = (C * 8 ^ t) * 2 ^ ((n : ℝ) * (t / s)) := by rw [hpow]; ring
    exact le_of_mul_le_mul_right h1 hpos
  have hmono : ((2 : ℝ) ^ γ) ^ n₀ ≤ ((2 : ℝ) ^ γ) ^ n := pow_le_pow_right₀ hbase.le hn
  linarith

end Fractals.Profile
