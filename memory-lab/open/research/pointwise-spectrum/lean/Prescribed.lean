/-
The pointwise Assouad dimension can be prescribed at every point of a flat compact set.

Let `X` be a compact set in the plane `p 0 = 0` of `Fin D → ℝ` and let `ψ` be a function on `X`.
There is a compact set `K ⊇ X` with `assouadDimAt K x = ψ x` for each `x ∈ X` exactly when

* `assouadDimAt X x ≤ ψ x ≤ D` on `X`, and
* each upper level set `{x ∈ X | s ≤ ψ x}` is a Gδ set in `X`.

The set `K` is the set `NetSystem.carrier` of `PrescribedSet.lean`. That file has the lower bound.
This file has the upper bound (`NetSystem.assouadDimAtLE_carrier`), the theorem
(`exists_compact_assouadDimAt_eq_iff`) and one example (`exists_compact_irrational_two`).
-/
import Fractals.Pointwise.PrescribedSet

open Set Filter Topology Metric

namespace Fractals.Pointwise

variable {D : ℕ} [NeZero D] {X : Set (Fin D → ℝ)} {U : ℕ → ℕ → Set (Fin D → ℝ)}

/-! ### Estimates with real numbers and small tools

The helper lemmas are in the namespace `Prescribed`, so that their names do not meet the names in
other files. -/

namespace Prescribed

/-- A scale `ρ` in the window `r / 4 < ρ ≤ R`: the count `(R / ρ) ^ τ` of the bases times the
count `max 1 ((ρ / r) ^ s)` of one block is at most `(R / r) ^ t` times the small factor
`(ρ / R) ^ (t - τ)`. -/
theorem rpow_window_le {r ρ R s τ t : ℝ} (hr : 0 < r) (hρ : r / 4 < ρ) (hρR : ρ ≤ R)
    (hs : 0 ≤ s) (hsτ : s ≤ τ) (hτt : τ ≤ t) :
    (R / ρ) ^ τ * max 1 ((ρ / r) ^ s) ≤ 4 ^ t * (R / r) ^ t * (ρ / R) ^ (t - τ) := by
  have hρ0 : 0 < ρ := by linarith
  have hR0 : 0 < R := hρ0.trans_le hρR
  have ht : 0 ≤ t := (hs.trans hsτ).trans hτt
  have h4 : 1 ≤ 4 * ρ / r := by
    rw [one_le_div hr]
    linarith
  have h1 : max 1 ((ρ / r) ^ s) ≤ (4 * ρ / r) ^ t := by
    refine max_le (Real.one_le_rpow h4 ht) ?_
    rcases le_total 1 (ρ / r) with h | h
    · have h5 : ρ / r ≤ 4 * ρ / r := by
        rw [div_le_div_iff_of_pos_right hr]
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le h (hsτ.trans hτt)).trans
        (Real.rpow_le_rpow (by positivity) h5 ht)
    · exact (Real.rpow_le_one (by positivity) h hs).trans (Real.one_le_rpow h4 ht)
  have h2 : (R / ρ) ^ τ * (4 * ρ / r) ^ t = 4 ^ t * (R / r) ^ t * (ρ / R) ^ (t - τ) := by
    have e1 : (0 : ℝ) < ρ ^ τ := Real.rpow_pos_of_pos hρ0 τ
    have e2 : (0 : ℝ) < R ^ τ := Real.rpow_pos_of_pos hR0 τ
    have e3 : (0 : ℝ) < ρ ^ t := Real.rpow_pos_of_pos hρ0 t
    have e4 : (0 : ℝ) < R ^ t := Real.rpow_pos_of_pos hR0 t
    have e5 : (0 : ℝ) < r ^ t := Real.rpow_pos_of_pos hr t
    have e6 : (4 * ρ / r) ^ t = 4 ^ t * ρ ^ t / r ^ t := by
      rw [Real.div_rpow (by positivity) hr.le, Real.mul_rpow (by norm_num) hρ0.le]
    have e7 : (R / ρ) ^ τ = R ^ τ / ρ ^ τ := Real.div_rpow hR0.le hρ0.le τ
    have e8 : (R / r) ^ t = R ^ t / r ^ t := Real.div_rpow hR0.le hr.le t
    have e9 : (ρ / R) ^ (t - τ) = ρ ^ t / R ^ t / (ρ ^ τ / R ^ τ) := by
      rw [Real.rpow_sub (div_pos hρ0 hR0), Real.div_rpow hρ0.le hR0.le,
        Real.div_rpow hρ0.le hR0.le]
    rw [e6, e7, e8, e9]
    field_simp
  calc (R / ρ) ^ τ * max 1 ((ρ / r) ^ s) ≤ (R / ρ) ^ τ * (4 * ρ / r) ^ t :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 ^ t * (R / r) ^ t * (ρ / R) ^ (t - τ) := h2

/-- The estimate `rpow_window_le` for a block with a bounded number of points. -/
theorem rpow_window_le' {r ρ R τ t : ℝ} (hr : 0 < r) (hρ : r / 4 < ρ) (hρR : ρ ≤ R)
    (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    (R / ρ) ^ τ ≤ 4 ^ t * (R / r) ^ t * (ρ / R) ^ (t - τ) := by
  have h := rpow_window_le hr hρ hρR le_rfl hτ hτt
  rwa [Real.rpow_zero, max_self, mul_one] at h

/-- The scale of a level is so small that it pays for all points of a block: if the distance
`1 / j` of the level is at most `3 R` and `1 ≤ (m + 1) ε`, then `(ρ / R) ^ ε` times the number
`2 ^ ((n + 1) D)` is at most `(1 / 2) ^ m`. -/
theorem lvRho_rpow_mul_le (D m : ℕ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hj : 1 / (lvJ m : ℝ) ≤ 3 * R) (hm : 1 ≤ ((m : ℝ) + 1) * ε) :
    (lvRho D m / R) ^ ε * 2 ^ ((lvN m + 1) * D) ≤ (1 / 2 : ℝ) ^ m := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = (lvN m + 1) * D + m := ⟨_, rfl⟩
  have hJ : (0 : ℝ) < lvJ m := Nat.cast_pos.mpr (lvJ_pos m)
  have hB : lvJ m + 4 + E * (m + 1) ≤ lvA D m := by
    rw [hE]
    exact lvB_le_lvA D m
  have h1 : lvRho D m ≤ (1 / 2 : ℝ) ^ (lvJ m + 4 + E * (m + 1)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hB
  have h2 : 1 / R ≤ 3 * (2 : ℝ) ^ lvJ m := by
    have h3 : (lvJ m : ℝ) ≤ (2 : ℝ) ^ lvJ m := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h4 : 1 ≤ 3 * R * lvJ m := by rwa [div_le_iff₀ hJ] at hj
    rw [div_le_iff₀ hR]
    nlinarith
  have hb0 : (0 : ℝ) < (1 / 2 : ℝ) ^ E := by positivity
  have hb1 : (1 / 2 : ℝ) ^ E ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h5 : lvRho D m / R ≤ ((1 / 2 : ℝ) ^ E) ^ (m + 1) := by
    rw [div_eq_mul_one_div]
    calc lvRho D m * (1 / R)
        ≤ (1 / 2 : ℝ) ^ (lvJ m + 4 + E * (m + 1)) * (3 * (2 : ℝ) ^ lvJ m) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ lvJ m * (2 : ℝ) ^ lvJ m * (3 / 16) * ((1 / 2 : ℝ) ^ E) ^ (m + 1) := by
          rw [pow_add, pow_add, pow_mul]
          ring
      _ = 3 / 16 * ((1 / 2 : ℝ) ^ E) ^ (m + 1) := by
          rw [← mul_pow]
          norm_num
      _ ≤ ((1 / 2 : ℝ) ^ E) ^ (m + 1) := by
          nlinarith [pow_pos hb0 (m + 1)]
  have h7 : (lvRho D m / R) ^ ε ≤ (1 / 2 : ℝ) ^ E := by
    calc (lvRho D m / R) ^ ε ≤ (((1 / 2 : ℝ) ^ E) ^ (m + 1)) ^ ε :=
          Real.rpow_le_rpow (div_nonneg (lvRho_pos D m).le hR.le) h5 hε.le
      _ = ((1 / 2 : ℝ) ^ E) ^ (((m : ℝ) + 1) * ε) := by
          rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ E) (m + 1), ← Real.rpow_mul hb0.le,
            Nat.cast_add_one]
      _ ≤ ((1 / 2 : ℝ) ^ E) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb0 hb1 hm
      _ = (1 / 2 : ℝ) ^ E := Real.rpow_one _
  calc (lvRho D m / R) ^ ε * 2 ^ ((lvN m + 1) * D)
      ≤ (1 / 2 : ℝ) ^ E * 2 ^ ((lvN m + 1) * D) :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = (1 / 2 : ℝ) ^ m := by
        rw [hE, pow_add, mul_right_comm, ← mul_pow]
        norm_num

/-- The sum of `(ρ / R) ^ ε` over distinct levels with scale `ρ ≤ R` is at most the geometric
series. -/
theorem sum_lvRho_div_rpow_le (D : ℕ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (S : Finset ℕ)
    (hS : ∀ m ∈ S, lvRho D m ≤ R) :
    ∑ m ∈ S, (lvRho D m / R) ^ ε ≤ 1 / (1 - (2 : ℝ) ^ (-ε)) := by
  rcases S.eq_empty_or_nonempty with he | hne
  · have h2 : (2 : ℝ) ^ (-ε) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [he, Finset.sum_empty]
    exact div_nonneg zero_le_one (by linarith)
  have hm₀ : S.min' hne ∈ S := S.min'_mem hne
  have hA : ∀ m ∈ S, lvA D (S.min' hne) ≤ lvA D m := fun m hm =>
    (lvA_strictMono D).monotone (S.min'_le m hm)
  refine le_trans (Finset.sum_le_sum fun m hm => ?_)
    (sum_two_rpow_le hε (lvA_strictMono D) S (lvA D (S.min' hne)) hA)
  have h3 : lvRho D m / R ≤ lvRho D m / lvRho D (S.min' hne) :=
    div_le_div_of_nonneg_left (lvRho_pos D m).le (lvRho_pos D _) (hS _ hm₀)
  have h4 : lvRho D m / lvRho D (S.min' hne) =
      (2 : ℝ) ^ ((lvA D (S.min' hne) : ℝ) - lvA D m) := by
    rw [lvRho_eq_rpow, lvRho_eq_rpow, Necessity.two_rpow_neg_div]
  calc (lvRho D m / R) ^ ε ≤ (lvRho D m / lvRho D (S.min' hne)) ^ ε :=
        Real.rpow_le_rpow (div_nonneg (lvRho_pos D m).le hR.le) h3 hε.le
    _ = (2 : ℝ) ^ (-(ε * ((lvA D m : ℝ) - lvA D (S.min' hne)))) := by
        rw [h4, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring

/-- A sum of distinct powers of `1 / 2` is at most `2`. -/
theorem sum_half_pow_le_two (S : Finset ℕ) : ∑ m ∈ S, (1 / 2 : ℝ) ^ m ≤ 2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg S.subset_range_sup_succ
    fun _ _ _ => by positivity).trans (sum_geometric_two_le _)

/-- The levels with scale in the window `r / 4 < ρ ≤ R` are a finite set. -/
theorem exists_level_finset (D : ℕ) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ S : Finset ℕ, ∀ m : ℕ, m ∈ S ↔ r / 4 < lvRho D m ∧ lvRho D m ≤ R := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / 4)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(Finset.range M).filter fun m => r / 4 < lvRho D m ∧ lvRho D m ≤ R, fun m => ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hmM
  rw [not_lt] at hmM
  have h1 : lvRho D m ≤ (1 / 2 : ℝ) ^ (m + 1) := lvRho_le D m
  have h2 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [h.1]

/-- The points within `r / 2` of a set are covered by balls of radius `r` about the centres of
a cover of the set by balls of radius `r / 2`. -/
theorem coveredBy_thicken {E : Type*} [PseudoMetricSpace E] {A : Set E} {r : ℝ} {n : ℕ}
    (h : CoveredBy A (r / 2) n) : CoveredBy {z | ∃ y ∈ A, dist z y ≤ r / 2} r n := by
  obtain ⟨F, hF, hA⟩ := h
  refine ⟨F, hF, ?_⟩
  rintro z ⟨y, hy, hzy⟩
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp (hA hy)
  rw [mem_closedBall] at hyq
  refine mem_iUnion₂.mpr ⟨q, hq, mem_closedBall.mpr ?_⟩
  have := dist_triangle z y q
  linarith

end Prescribed

/-! ### The upper bound -/

/-- The points of the net of the level `m` within `3 R` of `x`. -/
noncomputable def NetSystem.window (N : NetSystem D X U) (x : Fin D → ℝ) (R : ℝ) (m : ℕ) :
    Finset (Fin D → ℝ) :=
  (N.Y m).filter fun y => dist y x ≤ 3 * R

/-- A point is in the window when it is in the net of the level and within `3 R` of `x`. -/
theorem NetSystem.mem_window (N : NetSystem D X U) {x : Fin D → ℝ} {R : ℝ} {m : ℕ}
    {y : Fin D → ℝ} : y ∈ N.window x R m ↔ y ∈ N.Y m ∧ dist y x ≤ 3 * R :=
  Finset.mem_filter

/-- The set near `x` is in three parts. The part of the set in the ball of radius `R` about `x`
is in the union of the points within `r / 2` of `X ∩ closedBall x (2 R)` and the blocks of the
levels with scale in the window `r / 4 < ρ ≤ R` above the bases within `3 R` of `x`. -/
theorem NetSystem.carrier_inter_subset (N : NetSystem D X U) (hflat : ∀ p ∈ X, p 0 = 0)
    {x : Fin D → ℝ} (hx : x ∈ X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {S : Finset ℕ}
    (hS : ∀ m : ℕ, r / 4 < lvRho D m → lvRho D m ≤ R → m ∈ S) :
    N.carrier ∩ closedBall x R ⊆
      {z | ∃ y ∈ X ∩ closedBall x (2 * R), dist z y ≤ r / 2} ∪
        ⋃ m ∈ S, ⋃ y ∈ N.window x R m, block D m y := by
  rintro z ⟨hz, hzx⟩
  rw [mem_closedBall] at hzx
  rcases hz with hz | hz
  · refine mem_union_left _ ⟨z, ⟨hz, mem_closedBall.mpr (by linarith)⟩, ?_⟩
    rw [dist_self]
    linarith
  · obtain ⟨m, hz⟩ := mem_iUnion.mp hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz
    have hv := N.lvValid_of_mem hy
    have hyX := N.mem_of_mem hy
    have h1 : lvRho D m ≤ dist z x := le_dist_of_mem_block hv (hflat x hx) (hflat y hyX) hzy
    have h2 : dist z y ≤ 2 * lvRho D m := dist_le_of_mem_block hv hzy
    have h3 : dist y x ≤ dist z y + dist z x := dist_triangle_left y x z
    by_cases hm : lvRho D m ≤ r / 4
    · exact mem_union_left _ ⟨y, ⟨hyX, mem_closedBall.mpr (by linarith)⟩, by linarith⟩
    · refine mem_union_right _ (mem_iUnion₂.mpr ⟨m, hS m (not_le.mp hm) (h1.trans hzx),
        mem_iUnion₂.mpr ⟨y, N.mem_window.mpr ⟨hy, by linarith⟩, hzy⟩⟩)

omit [NeZero D] in
/-- The count for the first part: the part of `X` in the ball of radius `2 R` at the radius
`r / 2`. -/
theorem Prescribed.covNum_first_le {x : Fin D → ℝ} {CX ρ₁ τ t : ℝ} (hCX : 0 ≤ CX)
    (hτt : τ ≤ t)
    (hX : ∀ r R : ℝ, 0 < r → r ≤ R → R < ρ₁ →
      (covNum (X ∩ closedBall x R) r : ℝ) ≤ CX * (R / r) ^ τ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : 4 * R < ρ₁) :
    (covNum (X ∩ closedBall x (2 * R)) (r / 2) : ℝ) ≤ CX * 4 ^ τ * (R / r) ^ t := by
  have hR0 : 0 < R := hr.trans_le hrR
  have h1 := hX (r / 2) (2 * R) (by positivity) (by linarith) (by linarith)
  have h2 : 2 * R / (r / 2) = 4 * (R / r) := by
    field_simp
    ring
  have h3 : 1 ≤ R / r := (one_le_div hr).mpr hrR
  have h4 : (R / r) ^ τ ≤ (R / r) ^ t := Real.rpow_le_rpow_of_exponent_le h3 hτt
  rw [h2, Real.mul_rpow (by norm_num) (by positivity)] at h1
  calc (covNum (X ∩ closedBall x (2 * R)) (r / 2) : ℝ) ≤ CX * ((4 : ℝ) ^ τ * (R / r) ^ τ) := h1
    _ ≤ CX * ((4 : ℝ) ^ τ * (R / r) ^ t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) hCX
    _ = CX * 4 ^ τ * (R / r) ^ t := by ring

/-- The number of the bases of a level within `3 R` of `x`: at most `C (9 R / ρ) ^ τ`. -/
theorem NetSystem.card_window_le (N : NetSystem D X U) {x : Fin D → ℝ} {CX ρ₁ τ : ℝ}
    (hX : ∀ r R : ℝ, 0 < r → r ≤ R → R < ρ₁ →
      (covNum (X ∩ closedBall x R) r : ℝ) ≤ CX * (R / r) ^ τ)
    {R : ℝ} (hR : 4 * R < ρ₁) {m : ℕ} (hm : lvRho D m ≤ R) :
    ((N.window x R m).card : ℝ) ≤ CX * 9 ^ τ * (R / lvRho D m) ^ τ := by
  have hρ := lvRho_pos D m
  have hR0 : 0 < R := hρ.trans_le hm
  have hsub : ((N.window x R m : Finset (Fin D → ℝ)) : Set (Fin D → ℝ)) ⊆
      X ∩ closedBall x (3 * R) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := N.mem_window.mp (Finset.mem_coe.mp hy)
    exact ⟨N.mem_of_mem hy1, mem_closedBall.mpr hy2⟩
  have hsep : ∀ p ∈ N.window x R m, ∀ q ∈ N.window x R m, p ≠ q → lvRho D m ≤ dist p q :=
    fun p hp q hq hpq => N.sep m p (N.mem_window.mp hp).1 q (N.mem_window.mp hq).1 hpq
  have h1 := card_le_covNum_of_separated hρ hsub hsep
    (inter_closedBall_coveredBy X x (div_pos hρ (by norm_num : (0 : ℝ) < 3))
      (by positivity : 0 ≤ 3 * R))
  have h2 := hX (lvRho D m / 3) (3 * R) (div_pos hρ (by norm_num)) (by linarith) (by linarith)
  have h3 : 3 * R / (lvRho D m / 3) = 9 * (R / lvRho D m) := by
    field_simp
    ring
  rw [h3, Real.mul_rpow (by norm_num) (div_nonneg hR0.le hρ.le)] at h2
  calc ((N.window x R m).card : ℝ)
      ≤ (covNum (X ∩ closedBall x (3 * R)) (lvRho D m / 3) : ℝ) := Nat.cast_le.mpr h1
    _ ≤ CX * ((9 : ℝ) ^ τ * (R / lvRho D m) ^ τ) := h2
    _ = CX * 9 ^ τ * (R / lvRho D m) ^ τ := by ring

/-- The count for one level. The blocks of a level with scale `ρ` in the window `r / 4 < ρ ≤ R`
above the bases within `3 R` of `x` have together a count of at most `(R / r) ^ t` times a term
of a convergent sum. -/
theorem NetSystem.level_count_le (N : NetSystem D X U) {x : Fin D → ℝ} (hx : x ∈ X)
    {CX ρ₁ τ t : ℝ} (hCX : 0 ≤ CX) (hτ : 0 ≤ τ) (hτt : τ < t)
    (hX : ∀ r R : ℝ, 0 < r → r ≤ R → R < ρ₁ →
      (covNum (X ∩ closedBall x R) r : ℝ) ≤ CX * (R / r) ^ τ)
    {n₀ : ℕ} (hn₀ : ∀ n : ℕ, n₀ ≤ n → ∀ k : ℕ, τ ≤ (k : ℝ) / n → x ∉ U k n)
    {r R : ℝ} (hr : 0 < r) (hR1 : 4 * R < ρ₁) (hR2 : 3 * R < t - τ)
    {m : ℕ} (hm1 : r / 4 < lvRho D m) (hm2 : lvRho D m ≤ R) :
    ((∑ y ∈ N.window x R m, covNum (block D m y) r : ℕ) : ℝ) ≤
      CX * 9 ^ τ * 4 ^ t * (R / r) ^ t *
        (((4 : ℝ) ^ D + 2 ^ (n₀ * D)) * (lvRho D m / R) ^ (t - τ) + (1 / 2) ^ m) := by
  have hρ := lvRho_pos D m
  have hR0 : 0 < R := hρ.trans_le hm2
  have hε : 0 < t - τ := by linarith
  -- Short names for the factors.
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 4 ^ t * (R / r) ^ t := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (lvRho D m / R) ^ (t - τ) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (4 : ℝ) ^ D := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (2 : ℝ) ^ (n₀ * D) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (1 / 2 : ℝ) ^ m := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hPQ : (R / lvRho D m) ^ τ ≤ P * Q := by
    rw [hP, hQ]
    exact Prescribed.rpow_window_le' hr hm1 hm2 hτ hτt.le
  rw [← ha, ← hb, ← hQ, ← hg]
  rcases (N.window x R m).eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · rw [he, Finset.sum_empty, Nat.cast_zero]
    positivity
  have hy₀Y : y₀ ∈ N.Y m := (N.mem_window.mp hy₀).1
  have hv : LvValid D m := N.lvValid_of_mem hy₀Y
  -- A bound `c` for the count of each block, with `(R / ρ) ^ τ * c` small.
  have key : ∃ c : ℝ, (∀ y ∈ N.window x R m, (covNum (block D m y) r : ℝ) ≤ c) ∧
      (R / lvRho D m) ^ τ * c ≤ P * ((a + b) * Q + g) := by
    by_cases hA : (lvK m : ℝ) / lvN m < τ
    · -- The value of the level is less than `τ`.
      refine ⟨4 ^ D * max 1 ((lvRho D m / r) ^ ((lvK m : ℝ) / lvN m)),
        fun y _ => covNum_block_le hv y hr, ?_⟩
      have h1 := Prescribed.rpow_window_le hr hm1 hm2
        (by positivity : (0 : ℝ) ≤ (lvK m : ℝ) / lvN m) hA.le hτt.le
      rw [← hP, ← hQ] at h1
      rw [← ha]
      have h2 := mul_le_mul_of_nonneg_left h1 ha0
      have h3 : 0 ≤ P * (b * Q + g) := by positivity
      linarith
    · rw [not_lt] at hA
      by_cases hB : lvN m < n₀
      · -- The value is at least `τ`, and the denominator is small.
        refine ⟨b, fun y _ => ?_, ?_⟩
        · have h1 := covNum_block_le_card m y hr.le
          have h2 : lvK m + D ≤ n₀ * D := by
            have h3 : lvK m ≤ lvN m * D := hv
            calc lvK m + D ≤ lvN m * D + D := by omega
              _ = (lvN m + 1) * D := by ring
              _ ≤ n₀ * D := Nat.mul_le_mul_right D hB
          calc (covNum (block D m y) r : ℝ) ≤ ((2 ^ (lvK m + D) : ℕ) : ℝ) := Nat.cast_le.mpr h1
            _ = (2 : ℝ) ^ (lvK m + D) := by norm_cast
            _ ≤ (2 : ℝ) ^ (n₀ * D) := pow_le_pow_right₀ (by norm_num) h2
            _ = b := hb.symm
        · have h2 := mul_le_mul_of_nonneg_right hPQ hb0
          have h3 : 0 ≤ P * (a * Q + g) := by positivity
          linarith
      · -- The value is at least `τ`, and the denominator is large: `x` is outside `U k n`.
        rw [not_lt] at hB
        have hxU : x ∉ U (lvK m) (lvN m) := hn₀ (lvN m) hB (lvK m) hA
        obtain ⟨-, hfar⟩ := N.sub m y₀ hy₀Y
        have hj : 1 / (lvJ m : ℝ) ≤ 3 * R := (hfar x hx hxU).trans (N.mem_window.mp hy₀).2
        have hm : 1 ≤ ((m : ℝ) + 1) * (t - τ) := by
          have hJ : (0 : ℝ) < lvJ m := Nat.cast_pos.mpr (lvJ_pos m)
          have h1 : 1 ≤ 3 * R * lvJ m := by rwa [div_le_iff₀ hJ] at hj
          have h2 : (lvJ m : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast lvJ_le m
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) hε.le,
            mul_nonneg hJ.le (sub_nonneg.mpr hR2.le)]
        have h3 := Prescribed.lvRho_rpow_mul_le D m hε hR0 hj hm
        rw [← hQ, ← hg] at h3
        refine ⟨2 ^ ((lvN m + 1) * D), fun y _ => ?_, ?_⟩
        · have h1 := covNum_block_le_card m y hr.le
          have h2 : lvK m + D ≤ (lvN m + 1) * D := by
            have h3 : lvK m ≤ lvN m * D := hv
            calc lvK m + D ≤ lvN m * D + D := by omega
              _ = (lvN m + 1) * D := by ring
          calc (covNum (block D m y) r : ℝ) ≤ ((2 ^ (lvK m + D) : ℕ) : ℝ) := Nat.cast_le.mpr h1
            _ = (2 : ℝ) ^ (lvK m + D) := by norm_cast
            _ ≤ (2 : ℝ) ^ ((lvN m + 1) * D) := pow_le_pow_right₀ (by norm_num) h2
        · have h4 := mul_le_mul_of_nonneg_right hPQ
            (by positivity : (0 : ℝ) ≤ 2 ^ ((lvN m + 1) * D))
          have h5 := mul_le_mul_of_nonneg_left h3 hP0
          have h6 : 0 ≤ P * ((a + b) * Q) := by positivity
          linarith
  obtain ⟨c, hc1, hc2⟩ := key
  have hcard := N.card_window_le hX hR1 hm2
  have hc0 : 0 ≤ c := (Nat.cast_nonneg _).trans (hc1 y₀ hy₀)
  calc ((∑ y ∈ N.window x R m, covNum (block D m y) r : ℕ) : ℝ)
      = ∑ y ∈ N.window x R m, (covNum (block D m y) r : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _y ∈ N.window x R m, c := Finset.sum_le_sum hc1
    _ = (N.window x R m).card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ CX * 9 ^ τ * (R / lvRho D m) ^ τ * c := mul_le_mul_of_nonneg_right hcard hc0
    _ = CX * 9 ^ τ * ((R / lvRho D m) ^ τ * c) := by ring
    _ ≤ CX * 9 ^ τ * (P * ((a + b) * Q + g)) :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
    _ = CX * 9 ^ τ * 4 ^ t * (R / r) ^ t * ((a + b) * Q + g) := by
        rw [hP]
        ring

/-- **The upper bound.** Let `x` be a point of the flat set `X`. If `τ` is an upper exponent of
`X` at `x`, and `x` is outside the open sets `U k n` for all large `n` and all `k` with
`τ ≤ k / n`, then each `t > τ` is an upper exponent of the set at `x`. -/
theorem NetSystem.assouadDimAtLE_carrier (N : NetSystem D X U) (hflat : ∀ p ∈ X, p 0 = 0)
    {x : Fin D → ℝ} (hx : x ∈ X) {τ t : ℝ} (hτ : 0 ≤ τ) (hτt : τ < t)
    (hXdim : AssouadDimAtLE X x τ)
    (hU2 : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ k : ℕ, τ ≤ (k : ℝ) / n → x ∉ U k n) :
    AssouadDimAtLE N.carrier x t := by
  obtain ⟨C₁, ρ₁, hρ₁, h₁⟩ := hXdim
  obtain ⟨n₀, hn₀⟩ := hU2
  have hε : 0 < t - τ := by linarith
  have h2 : (2 : ℝ) ^ (-(t - τ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  -- The constant of `X`, made at least `1`.
  obtain ⟨CX, hCX, hX⟩ : ∃ CX : ℝ, 0 ≤ CX ∧ ∀ r R : ℝ, 0 < r → r ≤ R → R < ρ₁ →
      (covNum (X ∩ closedBall x R) r : ℝ) ≤ CX * (R / r) ^ τ :=
    ⟨max C₁ 1, zero_le_one.trans (le_max_right _ _), fun r R hr hrR hR =>
      (h₁ r R hr hrR hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (div_nonneg (hr.le.trans hrR) hr.le) _))⟩
  refine ⟨CX * 4 ^ τ + CX * 9 ^ τ * 4 ^ t *
      (((4 : ℝ) ^ D + 2 ^ (n₀ * D)) / (1 - (2 : ℝ) ^ (-(t - τ))) + 2),
    min (ρ₁ / 4) ((t - τ) / 3), lt_min (by linarith) (by linarith), fun r R hr hrR hR => ?_⟩
  have hR0 : 0 < R := hr.trans_le hrR
  have hR1 : 4 * R < ρ₁ := by
    have := hR.trans_le (min_le_left _ _)
    linarith
  have hR2 : 3 * R < t - τ := by
    have := hR.trans_le (min_le_right _ _)
    linarith
  obtain ⟨S, hS⟩ := Prescribed.exists_level_finset D hr R
  -- The cover of the three parts.
  have hfirst : CoveredBy {z | ∃ y ∈ X ∩ closedBall x (2 * R), dist z y ≤ r / 2} r
      (covNum (X ∩ closedBall x (2 * R)) (r / 2)) :=
    Prescribed.coveredBy_thicken (coveredBy_covNum
      (inter_closedBall_coveredBy X x (by positivity : 0 < r / 2) (by positivity : 0 ≤ 2 * R)))
  have hblocks : ∀ m ∈ S, CoveredBy (⋃ y ∈ N.window x R m, block D m y) r
      (∑ y ∈ N.window x R m, covNum (block D m y) r) := fun m _ =>
    CoveredBy.biUnion_sum (N.window x R m) fun y _ =>
      coveredBy_covNum (grid_coveredBy_card _ _ _ hr.le)
  have hcov := (hfirst.union (CoveredBy.biUnion_sum S hblocks)).subset
    (N.carrier_inter_subset hflat hx hr hrR fun m h1 h2 => (hS m).mpr ⟨h1, h2⟩)
  have h3 : (covNum (N.carrier ∩ closedBall x R) r : ℝ) ≤
      (covNum (X ∩ closedBall x (2 * R)) (r / 2) : ℝ) +
        ∑ m ∈ S, ((∑ y ∈ N.window x R m, covNum (block D m y) r : ℕ) : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr (covNum_le hcov)
    rwa [Nat.cast_add, Nat.cast_sum] at h
  have h4 := Prescribed.covNum_first_le hCX hτt.le hX hr hrR hR1
  have h5 : ∑ m ∈ S, ((∑ y ∈ N.window x R m, covNum (block D m y) r : ℕ) : ℝ) ≤
      ∑ m ∈ S, CX * 9 ^ τ * 4 ^ t * (R / r) ^ t *
        (((4 : ℝ) ^ D + 2 ^ (n₀ * D)) * (lvRho D m / R) ^ (t - τ) + (1 / 2) ^ m) :=
    Finset.sum_le_sum fun m hm =>
      N.level_count_le hx hCX hτ hτt hX hn₀ hr hR1 hR2 ((hS m).mp hm).1 ((hS m).mp hm).2
  have h6 := Prescribed.sum_lvRho_div_rpow_le D hε hR0 S fun m hm => ((hS m).mp hm).2
  have h7 := Prescribed.sum_half_pow_le_two S
  have h8 : ∑ m ∈ S, CX * 9 ^ τ * 4 ^ t * (R / r) ^ t *
        (((4 : ℝ) ^ D + 2 ^ (n₀ * D)) * (lvRho D m / R) ^ (t - τ) + (1 / 2) ^ m) =
      CX * 9 ^ τ * 4 ^ t * (R / r) ^ t * (((4 : ℝ) ^ D + 2 ^ (n₀ * D)) *
        ∑ m ∈ S, (lvRho D m / R) ^ (t - τ) + ∑ m ∈ S, (1 / 2 : ℝ) ^ m) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h9 : ((4 : ℝ) ^ D + 2 ^ (n₀ * D)) * ∑ m ∈ S, (lvRho D m / R) ^ (t - τ) +
      ∑ m ∈ S, (1 / 2 : ℝ) ^ m ≤
        ((4 : ℝ) ^ D + 2 ^ (n₀ * D)) / (1 - (2 : ℝ) ^ (-(t - τ))) + 2 := by
    have h := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ D + 2 ^ (n₀ * D))
    rw [mul_one_div] at h
    linarith
  have hK : 0 ≤ CX * 9 ^ τ * 4 ^ t * (R / r) ^ t := by positivity
  have h10 := mul_le_mul_of_nonneg_left h9 hK
  rw [h8] at h5
  calc (covNum (N.carrier ∩ closedBall x R) r : ℝ)
      ≤ CX * 4 ^ τ * (R / r) ^ t + CX * 9 ^ τ * 4 ^ t * (R / r) ^ t *
          (((4 : ℝ) ^ D + 2 ^ (n₀ * D)) / (1 - (2 : ℝ) ^ (-(t - τ))) + 2) := by linarith
    _ = (CX * 4 ^ τ + CX * 9 ^ τ * 4 ^ t *
          (((4 : ℝ) ^ D + 2 ^ (n₀ * D)) / (1 - (2 : ℝ) ^ (-(t - τ))) + 2)) * (R / r) ^ t := by
        ring

/-! ### The theorem -/

/-- **Prescribed pointwise Assouad dimension.** Let `X` be a compact set in the plane `p 0 = 0`.
Let `ψ` be a function with `assouadDimAt X x ≤ ψ x ≤ D` on `X` and with Gδ upper level sets in
`X`. Then `X` and countably many more points make a compact set `K` with
`assouadDimAt K x = ψ x` for each `x ∈ X`. -/
theorem exists_compact_assouadDimAt_eq (D : ℕ) [NeZero D] {X : Set (Fin D → ℝ)}
    (hX : IsCompact X) (hflat : ∀ p ∈ X, p 0 = 0) (ψ : (Fin D → ℝ) → ℝ)
    (hlow : ∀ x ∈ X, assouadDimAt X x ≤ ψ x) (hup : ∀ x ∈ X, ψ x ≤ D)
    (hG : ∀ s : ℝ, ∃ G : Set (Fin D → ℝ), IsGδ G ∧ G ∩ X = {x | x ∈ X ∧ s ≤ ψ x}) :
    ∃ K : Set (Fin D → ℝ), IsCompact K ∧ X ⊆ K ∧ (K \ X).Countable ∧
      ∀ x ∈ X, assouadDimAt K x = ψ x := by
  obtain ⟨U, hUo, hU1, hU2⟩ := exists_open_system_of_isGδ X ψ hG
  obtain ⟨N⟩ := exists_netSystem hX U
  refine ⟨N.carrier, N.isCompact_carrier hX, N.subset_carrier, N.countable_diff, fun x hx =>
    le_antisymm ?_ (N.le_assouadDimAt_carrier hUo hU1 hx (hup x hx))⟩
  have h0 : 0 ≤ ψ x := (assouadDimAt_mem_Icc X x).1.trans (hlow x hx)
  refine assouadDimAt_le_of_forall h0 fun t ht => ?_
  have h1 : assouadDimAt X x < (ψ x + t) / 2 := by linarith [hlow x hx]
  exact N.assouadDimAtLE_carrier hflat hx (by linarith) (by linarith)
    (assouadDimAtLE_of_assouadDimAt_lt h1) (hU2 x hx _ (by linarith))

/-- The three conditions are necessary. If `X ⊆ K`, the pointwise Assouad dimension of `K` is at
least that of `X` and at most `D`, and its upper level sets are Gδ sets in `X`. -/
theorem assouadDimAt_conditions {D : ℕ} {X K : Set (Fin D → ℝ)} (hXK : X ⊆ K) :
    (∀ x ∈ X, assouadDimAt X x ≤ assouadDimAt K x) ∧ (∀ x ∈ X, assouadDimAt K x ≤ D) ∧
      ∀ s : ℝ, ∃ G : Set (Fin D → ℝ), IsGδ G ∧ G ∩ X = {x | x ∈ X ∧ s ≤ assouadDimAt K x} := by
  refine ⟨fun x _ => assouadDimAt_mono_set hXK x, fun x _ => (assouadDimAt_mem_Icc K x).2,
    fun s => ⟨{x | s ≤ assouadDimAt K x}, isGδ_setOf_le_assouadDimAt K s, ?_⟩⟩
  ext x
  exact and_comm

/-- **Which functions are the pointwise Assouad dimension of a larger compact set.** Let `X` be
a compact set in the plane `p 0 = 0`. A function `ψ` is on `X` the pointwise Assouad dimension
of a compact set `K ⊇ X` exactly when `assouadDimAt X x ≤ ψ x ≤ D` on `X` and the upper level
sets of `ψ` are Gδ sets in `X`. -/
theorem exists_compact_assouadDimAt_eq_iff (D : ℕ) [NeZero D] {X : Set (Fin D → ℝ)}
    (hX : IsCompact X) (hflat : ∀ p ∈ X, p 0 = 0) (ψ : (Fin D → ℝ) → ℝ) :
    (∃ K : Set (Fin D → ℝ), IsCompact K ∧ X ⊆ K ∧ ∀ x ∈ X, assouadDimAt K x = ψ x) ↔
      (∀ x ∈ X, assouadDimAt X x ≤ ψ x) ∧ (∀ x ∈ X, ψ x ≤ D) ∧
        ∀ s : ℝ, ∃ G : Set (Fin D → ℝ), IsGδ G ∧ G ∩ X = {x | x ∈ X ∧ s ≤ ψ x} := by
  constructor
  · rintro ⟨K, -, hXK, hψ⟩
    obtain ⟨h1, h2, h3⟩ := assouadDimAt_conditions hXK
    refine ⟨fun x hx => hψ x hx ▸ h1 x hx, fun x hx => hψ x hx ▸ h2 x hx, fun s => ?_⟩
    obtain ⟨G, hG, hGX⟩ := h3 s
    refine ⟨G, hG, hGX.trans ?_⟩
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, hψ x hx ▸ h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, (hψ x hx).symm ▸ h⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨K, hK, hXK, -, h⟩ := exists_compact_assouadDimAt_eq D hX hflat ψ h1 h2 h3
    exact ⟨K, hK, hXK, h⟩

/-! ### An example -/

/-- A flat set in the plane has the upper exponent `1` at each point: the part of the set in a
ball of radius `R` is covered by `⌊R / r⌋₊ + 1` balls of radius `r` with centres on a line. -/
theorem Prescribed.assouadDimAtLE_one_of_flat {X : Set (Fin 2 → ℝ)} (hflat : ∀ p ∈ X, p 0 = 0)
    (x : Fin 2 → ℝ) : AssouadDimAtLE X x 1 := by
  classical
  refine ⟨2, 1, one_pos, fun r R hr hrR _ => ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  have hcov : CoveredBy (X ∩ closedBall x R) r (⌊R / r⌋₊ + 1) := by
    refine ⟨(Finset.range (⌊R / r⌋₊ + 1)).image
      fun j : ℕ => (![0, x 1 - R + (2 * (j : ℝ) + 1) * r] : Fin 2 → ℝ),
      Finset.card_image_le.trans (by simp), ?_⟩
    rintro y ⟨hyX, hy⟩
    rw [mem_closedBall, dist_pi_le_iff hR.le] at hy
    have hi := hy 1
    rw [Real.dist_eq, abs_le] at hi
    have h0 : 0 ≤ (y 1 - x 1 + R) / (2 * r) := div_nonneg (by linarith) (by linarith)
    have hj : ⌊(y 1 - x 1 + R) / (2 * r)⌋₊ < ⌊R / r⌋₊ + 1 := by
      rw [Nat.lt_add_one_iff]
      apply Nat.floor_le_floor
      rw [div_le_div_iff₀ (by linarith) hr]
      nlinarith [hi.2]
    have h1 : (⌊(y 1 - x 1 + R) / (2 * r)⌋₊ : ℝ) ≤ (y 1 - x 1 + R) / (2 * r) := Nat.floor_le h0
    have h2 : (y 1 - x 1 + R) / (2 * r) < ⌊(y 1 - x 1 + R) / (2 * r)⌋₊ + 1 :=
      Nat.lt_floor_add_one _
    rw [le_div_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ (by linarith)] at h2
    refine mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hj, rfl⟩, ?_⟩
    rw [mem_closedBall, dist_pi_le_iff hr.le, Fin.forall_fin_two]
    constructor
    · show dist (y 0) 0 ≤ r
      rw [hflat y hyX, dist_self]
      exact hr.le
    · show dist (y 1) (x 1 - R + (2 * (⌊(y 1 - x 1 + R) / (2 * r)⌋₊ : ℝ) + 1) * r) ≤ r
      rw [Real.dist_eq, abs_le]
      constructor <;> nlinarith
  have h1 : (covNum (X ∩ closedBall x R) r : ℝ) ≤ ((⌊R / r⌋₊ + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (covNum_le hcov)
  have h2 : ((⌊R / r⌋₊ : ℝ)) ≤ R / r := Nat.floor_le (by positivity)
  have h3 : 1 ≤ R / r := (one_le_div hr).mpr hrR
  rw [Real.rpow_one]
  push_cast at h1
  linarith

/-- A compact set in the plane that contains a segment, with pointwise Assouad dimension `2`
at the points of the segment with an irrational coordinate and `1` at the other points of the
segment. -/
theorem exists_compact_irrational_two :
    ∃ K : Set (Fin 2 → ℝ), IsCompact K ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ![0, a] ∈ K) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, Irrational a → assouadDimAt K ![0, a] = 2) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ¬ Irrational a → assouadDimAt K ![0, a] = 1) := by
  classical
  -- The segment.
  obtain ⟨X, hXdef⟩ : ∃ X : Set (Fin 2 → ℝ),
      X = (fun a : ℝ => (![0, a] : Fin 2 → ℝ)) '' Icc 0 1 := ⟨_, rfl⟩
  have hcont : Continuous fun a : ℝ => (![0, a] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hX : IsCompact X := hXdef ▸ isCompact_Icc.image hcont
  have hmem : ∀ a ∈ Icc (0 : ℝ) 1, (![0, a] : Fin 2 → ℝ) ∈ X := fun a ha =>
    hXdef ▸ mem_image_of_mem _ ha
  have hflat : ∀ p ∈ X, p 0 = 0 := by
    rw [hXdef]
    rintro p ⟨a, -, rfl⟩
    rfl
  -- The function: `2` at the irrational heights and `1` at the other heights.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin 2 → ℝ) → ℝ, ∀ p, ψ p = if Irrational (p 1) then 2 else 1 :=
    ⟨_, fun _ => rfl⟩
  have hψ1 : ∀ p, 1 ≤ ψ p := fun p => by
    rw [hψ]
    split_ifs <;> norm_num
  have hψ2 : ∀ p, ψ p ≤ 2 := fun p => by
    rw [hψ]
    split_ifs <;> norm_num
  have hlow : ∀ x ∈ X, assouadDimAt X x ≤ ψ x := fun x _ => by
    have hmem : (1 : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ AssouadDimAtLE X x s} :=
      ⟨zero_le_one, Prescribed.assouadDimAtLE_one_of_flat hflat x⟩
    have hbdd : BddBelow {s : ℝ | 0 ≤ s ∧ AssouadDimAtLE X x s} := ⟨0, fun _ hs => hs.1⟩
    exact (csInf_le hbdd hmem).trans (hψ1 x)
  have hup : ∀ x ∈ X, ψ x ≤ ((2 : ℕ) : ℝ) := fun x _ => by exact_mod_cast hψ2 x
  have hG : ∀ s : ℝ, ∃ G : Set (Fin 2 → ℝ), IsGδ G ∧ G ∩ X = {x | x ∈ X ∧ s ≤ ψ x} := by
    intro s
    rcases le_or_gt s 1 with hs | hs
    · refine ⟨univ, IsGδ.univ, ?_⟩
      ext p
      constructor
      · rintro ⟨-, hpX⟩
        exact ⟨hpX, hs.trans (hψ1 p)⟩
      · rintro ⟨hpX, -⟩
        exact ⟨mem_univ p, hpX⟩
    rcases le_or_gt s 2 with hs2 | hs2
    · refine ⟨(fun p : Fin 2 → ℝ => p 1) ⁻¹' {a | Irrational a},
        IsGδ.setOfPred_irrational.preimage (continuous_apply 1), ?_⟩
      ext p
      constructor
      · rintro ⟨hp, hpX⟩
        have hp' : Irrational (p 1) := hp
        refine ⟨hpX, ?_⟩
        rw [hψ, ite_eq_left hp']
        exact hs2
      · rintro ⟨hpX, hp⟩
        refine ⟨?_, hpX⟩
        show Irrational (p 1)
        by_contra hirr
        rw [hψ, ite_eq_right hirr] at hp
        linarith
    · refine ⟨∅, IsGδ.empty, ?_⟩
      ext p
      constructor
      · rintro ⟨hp, -⟩
        exact hp.elim
      · rintro ⟨-, hp⟩
        exact absurd (hp.trans (hψ2 p)) (not_le.mpr hs2)
  obtain ⟨K, hK, hXK, -, hKψ⟩ := exists_compact_assouadDimAt_eq 2 hX hflat ψ hlow hup hG
  refine ⟨K, hK, fun a ha => hXK (hmem a ha), fun a ha hirr => ?_, fun a ha hirr => ?_⟩
  · rw [hKψ _ (hmem a ha), hψ]
    exact ite_eq_left hirr
  · rw [hKψ _ (hmem a ha), hψ]
    exact ite_eq_right hirr

end Fractals.Pointwise
