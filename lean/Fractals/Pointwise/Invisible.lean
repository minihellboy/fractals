/-
A compact countable set whose pointwise Assouad spectrum is `0` at every point, and whose
(global) Assouad spectrum is `d` at every `θ`.

The set is the point `0` together with finite cubic grids `piece d k`, `k = 0, 1, 2, …`. The
grid `k` has its corner at the point `(2 ^ (-k), 0, …, 0)`, a side of `2 ^ (-(k ^ 2 + 2))` and a
step of `2 ^ (-(k + 2) (k ^ 2 + 2))`.

* At the point `0`: a ball of radius `2 ^ (-θ u)` about `0` meets few grids that are not in the
  ball of radius `2 ^ (-u)`, and each of these grids lies in one ball of radius `2 ^ (-u)`. So
  the count is at most `u + 3` and the exponent tends to `0`.
* At a point of a grid: the point is isolated in the set, so the count is `1` at large scales.
* The grids are very fine. At the scale `u` of the step of the grid `k`, the ball of radius
  `2 ^ (-θ u)` about the corner of the grid has about `2 ^ (d u (1 - θ))` points of the grid. So
  the largest exponent over all points of the set has the upper limit `d`.

The helper lemmas are in the namespace `Invisible`.
-/
import Fractals.Pointwise.Generic
import Fractals.Pointwise.Grid

open Set Filter Topology Metric

namespace Fractals.Pointwise

namespace Invisible

/-! ### General facts -/

section General

variable {d : ℕ}

/-- The quotient `logb 2 u / u` tends to `0`. -/
theorem tendsto_logb_div : Tendsto (fun u : ℝ => Real.logb 2 u / u) atTop (𝓝 0) := by
  have h2 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 := h2.div_const (Real.log 2)
  have e : (fun u : ℝ => Real.logb 2 u / u) = fun u => Real.log u / u / Real.log 2 := by
    funext u
    unfold Real.logb
    ring
  rw [e]
  simpa using h3

/-- A grid with fewer points on each axis is a part of the grid. -/
theorem grid_mono {p : Fin d → ℝ} {s : ℝ} {n n' : ℕ} (h : n' ≤ n) : grid p s n' ⊆ grid p s n := by
  rintro y ⟨j, hj, rfl⟩
  exact ⟨j, fun i => lt_of_lt_of_le (hj i) h, rfl⟩

/-- The corner of a grid is a point of the grid. -/
theorem self_mem_grid (p : Fin d → ℝ) (s : ℝ) {n : ℕ} (hn : 0 < n) : p ∈ grid p s n := by
  refine ⟨fun _ => 0, fun _ => hn, ?_⟩
  ext i
  simp

/-- The point `0` together with finite sets `F j` in the balls of radius `(5/4) 2 ^ (-j)` about
`0` is a closed set. -/
theorem isClosed_zero_union (F : ℕ → Set (Fin d → ℝ)) (hfin : ∀ j, (F j).Finite)
    (hnorm : ∀ j, ∀ y ∈ F j, ‖y‖ ≤ 5 / 4 * (2 : ℝ) ^ (-(j : ℝ))) :
    IsClosed ({0} ∪ ⋃ j, F j) := by
  have heq : ({0} ∪ ⋃ j, F j : Set (Fin d → ℝ)) = ⋂ N : ℕ,
      ((⋃ j ∈ Finset.range N, F j) ∪ closedBall 0 (5 / 4 * (2 : ℝ) ^ (-(N : ℝ)))) := by
    ext y
    constructor
    · intro hy
      rw [mem_iInter]
      intro N
      rcases hy with hy | hy
      · right
        rw [mem_singleton_iff.mp hy]
        exact mem_closedBall_self (by positivity)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
        by_cases hjN : j < N
        · left
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjN, hj⟩
        · right
          rw [mem_closedBall_zero_iff]
          have h1 := hnorm j y hj
          have h2 : (N : ℝ) ≤ j := by exact_mod_cast not_lt.mp hjN
          have h3 : (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          linarith
    · intro hy
      rw [mem_iInter] at hy
      by_cases h0 : y = 0
      · left
        exact h0
      · right
        have hpos : 0 < ‖y‖ := norm_pos_iff.mpr h0
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ‖y‖ * (4 / 5) by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)
        rcases hy N with h | hball
        · obtain ⟨j, -, hj⟩ := mem_iUnion₂.mp h
          exact mem_iUnion.mpr ⟨j, hj⟩
        · exfalso
          rw [mem_closedBall_zero_iff] at hball
          have e : (2 : ℝ) ^ (-(N : ℝ)) = (1 / 2) ^ N := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
          rw [e] at hball
          linarith
  rw [heq]
  exact isClosed_iInter fun N =>
    ((Finset.finite_toSet (Finset.range N)).biUnion fun j _ => hfin j).isClosed.union
      isClosed_closedBall

/-- The Assouad spectrum of a set in `Fin d → ℝ` that is not empty is at most `d`. -/
theorem assouadSpectrum_le (K : Set (Fin d → ℝ)) (hK : K.Nonempty) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : assouadSpectrum K θ ≤ d := by
  apply le_of_forall_pos_le_add
  intro ε hε
  unfold assouadSpectrum
  refine limsup_le_of_le (Generic.isBoundedUnder_ge_sSup hK hθ).isCoboundedUnder_le ?_
  have hlim : Tendsto (fun u : ℝ => (d : ℝ) / (1 - θ) / u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hlim.eventually_lt_const hε, eventually_gt_atTop 0] with u hu1 hu0
  obtain ⟨x0, hx0⟩ := hK
  refine csSup_le ⟨_, x0, hx0, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have h := Necessity.scaleExponent_le (d := d) hx hθ.2 hu0
  linarith

end General

/-! ### The parameters of the grids -/

section Parameters

/-- The exponent of the side of the grid `k`: `k ^ 2 + 2`. -/
def sideExp (k : ℕ) : ℕ := k ^ 2 + 2

/-- The exponent of the step of the grid `k`: `(k + 2) * (k ^ 2 + 2)`. -/
def stepExp (k : ℕ) : ℕ := (k + 2) * sideExp k

/-- The side of the grid `k`: `2 ^ (-(k ^ 2 + 2))`. -/
noncomputable def side (k : ℕ) : ℝ := (2 : ℝ) ^ (-((sideExp k : ℕ) : ℝ))

/-- The step of the grid `k`: `2 ^ (-(k + 2) (k ^ 2 + 2))`. -/
noncomputable def step (k : ℕ) : ℝ := (2 : ℝ) ^ (-((stepExp k : ℕ) : ℝ))

/-- The number of points of the grid `k` on each axis: `2 ^ ((k + 1) (k ^ 2 + 2))`. -/
def count (k : ℕ) : ℕ := 2 ^ ((k + 1) * sideExp k)

theorem side_pos (k : ℕ) : 0 < side k := by
  unfold side
  positivity

theorem step_pos (k : ℕ) : 0 < step k := by
  unfold step
  positivity

theorem count_pos (k : ℕ) : 0 < count k := by
  unfold count
  positivity

theorem stepExp_pos (k : ℕ) : 0 < stepExp k :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem le_stepExp (k : ℕ) : k ≤ stepExp k :=
  (Nat.le_add_right k 2).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem stepExp_cast (k : ℕ) : (stepExp k : ℝ) = ((k : ℝ) + 2) * (sideExp k : ℝ) := by
  unfold stepExp
  push_cast
  ring

/-- The number of points times the step is the side. -/
theorem count_mul_step (k : ℕ) : (count k : ℝ) * step k = side k := by
  unfold count step side stepExp
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

/-- The side is at most a quarter of `2 ^ (-k)`. -/
theorem side_le (k : ℕ) : side k ≤ (2 : ℝ) ^ (-(k : ℝ)) / 4 := by
  have h1 : (k : ℝ) + 2 ≤ (sideExp k : ℝ) := by
    have h : k + 2 ≤ sideExp k := Nat.add_le_add_right (Nat.le_self_pow (by norm_num) k) 2
    exact_mod_cast h
  unfold side
  have h2 : (2 : ℝ) ^ (-((sideExp k : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ) - 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_sub (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at h2
  exact h2

end Parameters

/-! ### The set -/

section TheSet

variable {d : ℕ} [NeZero d] {k : ℕ}

/-- The corner of the grid `k`: the point `(2 ^ (-k), 0, …, 0)`. -/
noncomputable def anchor (d : ℕ) [NeZero d] (k : ℕ) : Fin d → ℝ :=
  Pi.single 0 ((2 : ℝ) ^ (-(k : ℝ)))

/-- The grid `k`. -/
noncomputable def piece (d : ℕ) [NeZero d] (k : ℕ) : Set (Fin d → ℝ) :=
  grid (anchor d k) (step k) (count k)

/-- The set: the point `0` and all the grids. -/
noncomputable def invisibleSet (d : ℕ) [NeZero d] : Set (Fin d → ℝ) :=
  {0} ∪ ⋃ k, piece d k

theorem anchor_zero (d : ℕ) [NeZero d] (k : ℕ) : anchor d k 0 = (2 : ℝ) ^ (-(k : ℝ)) := by
  simp [anchor]

theorem anchor_nonneg (d : ℕ) [NeZero d] (k : ℕ) (i : Fin d) : 0 ≤ anchor d k i := by
  unfold anchor
  rw [Pi.single_apply]
  split_ifs <;> positivity

theorem anchor_le (d : ℕ) [NeZero d] (k : ℕ) (i : Fin d) :
    anchor d k i ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
  unfold anchor
  rw [Pi.single_apply]
  split_ifs
  · exact le_rfl
  · positivity

theorem piece_finite (d : ℕ) [NeZero d] (k : ℕ) : (piece d k).Finite := grid_finite _ _ _

/-- The coordinates of a point of the grid `k`. -/
theorem piece_coord {y : Fin d → ℝ} (hy : y ∈ piece d k) (i : Fin d) :
    anchor d k i ≤ y i ∧ y i ≤ anchor d k i + side k := by
  refine grid_coord (step_pos k).le ?_ hy i
  have h := count_mul_step k
  have hs := step_pos k
  have e : ((count k : ℝ) - 1) * step k = side k - step k := by
    rw [← h]
    ring
  linarith

/-- A point of the grid `k` has norm at least `2 ^ (-k)`. -/
theorem piece_le_norm {y : Fin d → ℝ} (hy : y ∈ piece d k) : (2 : ℝ) ^ (-(k : ℝ)) ≤ ‖y‖ := by
  have h := (piece_coord hy 0).1
  rw [anchor_zero] at h
  have h1 : ‖y 0‖ ≤ ‖y‖ := norm_le_pi_norm y 0
  rw [Real.norm_eq_abs] at h1
  linarith [le_abs_self (y 0)]

/-- A point of the grid `k` has norm at most `(5/4) 2 ^ (-k)`. -/
theorem piece_norm_le {y : Fin d → ℝ} (hy : y ∈ piece d k) :
    ‖y‖ ≤ 5 / 4 * (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h := piece_coord hy i
  have h1 := anchor_nonneg d k i
  have h2 := anchor_le d k i
  have h3 := side_le k
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-- The grid `k` lies in the ball about its corner with radius `side k`. -/
theorem piece_subset_closedBall (d : ℕ) [NeZero d] (k : ℕ) :
    piece d k ⊆ closedBall (anchor d k) (side k) := by
  refine grid_subset_closedBall (step_pos k).le (side_pos k).le ?_
  have h := count_mul_step k
  have hs := step_pos k
  have e : ((count k : ℝ) - 1) * step k = side k - step k := by
    rw [← h]
    ring
  linarith

theorem zero_mem_invisibleSet (d : ℕ) [NeZero d] : (0 : Fin d → ℝ) ∈ invisibleSet d :=
  Or.inl rfl

theorem piece_subset_invisibleSet (d : ℕ) [NeZero d] (k : ℕ) : piece d k ⊆ invisibleSet d :=
  fun _ hy => Or.inr (mem_iUnion.mpr ⟨k, hy⟩)

theorem anchor_mem_invisibleSet (d : ℕ) [NeZero d] (k : ℕ) : anchor d k ∈ invisibleSet d :=
  piece_subset_invisibleSet d k (self_mem_grid _ _ (count_pos k))

/-- The set is closed. -/
theorem isClosed_invisibleSet (d : ℕ) [NeZero d] : IsClosed (invisibleSet d) :=
  isClosed_zero_union _ (fun k => piece_finite d k) (fun _ _ hy => piece_norm_le hy)

theorem invisibleSet_subset_closedBall (d : ℕ) [NeZero d] : invisibleSet d ⊆ closedBall 0 2 := by
  rintro y (hy | hy)
  · rw [mem_singleton_iff.mp hy]
    exact mem_closedBall_self (by norm_num)
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    rw [mem_closedBall_zero_iff]
    have h1 := piece_norm_le hk
    have h2 : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
    linarith

/-- The set is compact. -/
theorem isCompact_invisibleSet (d : ℕ) [NeZero d] : IsCompact (invisibleSet d) :=
  isCompact_of_isClosed_isBounded (isClosed_invisibleSet d)
    (isBounded_closedBall.subset (invisibleSet_subset_closedBall d))

/-- The set is countable. -/
theorem countable_invisibleSet (d : ℕ) [NeZero d] : (invisibleSet d).Countable :=
  (countable_singleton 0).union (countable_iUnion fun k => (piece_finite d k).countable)

/-! ### The pointwise spectrum at the point `0` -/

/-- For `u ≥ 1 / θ ^ 2` the part of the set in the ball of radius `2 ^ (-θ u)` about `0` is
covered by `⌈u⌉₊ + 2` balls of radius `2 ^ (-u)`. -/
theorem covNum_zero_le {θ u : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hu : 1 / θ ^ 2 ≤ u) :
    covNum (invisibleSet d ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) ≤
      ⌈u⌉₊ + 2 := by
  have hθ0 := hθ.1
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hθu : 1 ≤ u * θ ^ 2 := (div_le_iff₀ hθ2).mp hu
  have hρ : 0 < (2 : ℝ) ^ (-u) := by positivity
  have hsub : invisibleSet d ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))) ⊆
      closedBall 0 ((2 : ℝ) ^ (-u)) ∪
        ⋃ k ∈ Finset.range (⌈u⌉₊ + 1), closedBall (anchor d k) ((2 : ℝ) ^ (-u)) := by
    rintro y ⟨hy, hyball⟩
    rw [mem_closedBall_zero_iff] at hyball
    rcases hy with hy0 | hy
    · left
      rw [mem_singleton_iff.mp hy0]
      exact mem_closedBall_self hρ.le
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      by_cases hku : (k : ℝ) < u + 1
      · -- The grid `k` lies in one ball about its corner.
        right
        refine mem_iUnion₂.mpr ⟨k, ?_, ?_⟩
        · rw [Finset.mem_range]
          have h1 : (k : ℝ) < (⌈u⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil u]
          exact_mod_cast h1
        · have h1 := piece_le_norm hk
          have h2 : θ * u ≤ k := by
            have h3 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
              (h1.trans hyball)
            linarith
          have h3 : (θ * u) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
          have h4 : u ≤ (θ * u) ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_right hθu hu0.le]
          have h5 : side k ≤ (2 : ℝ) ^ (-u) := by
            unfold side sideExp
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            push_cast
            linarith
          exact closedBall_subset_closedBall h5 (piece_subset_closedBall d k hk)
      · -- The grid `k` lies in the small ball about `0`.
        left
        rw [mem_closedBall_zero_iff]
        have h1 := piece_norm_le hk
        have h2 : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-u - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [not_lt.mp hku])
        rw [Real.rpow_sub (by norm_num), Real.rpow_one] at h2
        linarith
  have hcov := (coveredBy_one_of_subset_closedBall
      (subset_refl (closedBall (0 : Fin d → ℝ) ((2 : ℝ) ^ (-u))))).union
    (CoveredBy.biUnion (Finset.range (⌈u⌉₊ + 1)) (fun k _ => coveredBy_one_of_subset_closedBall
      (subset_refl (closedBall (anchor d k) ((2 : ℝ) ^ (-u))))))
  have h := covNum_le (hcov.subset hsub)
  rw [Finset.card_range] at h
  omega

/-- The exponent at the point `0` tends to `0`. -/
theorem tendsto_scaleExponent_zero {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (scaleExponent (invisibleSet d) 0 θ) atTop (𝓝 0) := by
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  have hg : Tendsto (fun u : ℝ => (1 / u + Real.logb 2 u / u) / (1 - θ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => 1 / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 := (h1.add tendsto_logb_div).div_const (1 - θ)
    simpa using h3
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [eventually_ge_atTop 0] with u hu
    exact Necessity.scaleExponent_nonneg (zero_mem_invisibleSet d) hθ.2 hu
  · filter_upwards [eventually_ge_atTop (1 / θ ^ 2), eventually_ge_atTop 3] with u hu1 hu3
    have hu0 : 0 < u := by linarith
    have hN1 := Necessity.one_le_covNum (zero_mem_invisibleSet d) (θ * u) u
    have hN := (Nat.cast_le (α := ℝ)).mpr (covNum_zero_le (d := d) hθ hu1)
    push_cast at hN
    have hceil := (Nat.ceil_lt_add_one hu0.le).le
    have hN' : (covNum (invisibleSet d ∩ closedBall 0 ((2 : ℝ) ^ (-(θ * u))))
        ((2 : ℝ) ^ (-u)) : ℝ) ≤ 2 * u := by linarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (lt_of_lt_of_le one_pos hN1) hN'
    rw [Real.logb_mul (by norm_num) hu0.ne', Real.logb_self_eq_one (by norm_num)] at hlog
    unfold scaleExponent
    have e : (1 / u + Real.logb 2 u / u) / (1 - θ) = (1 + Real.logb 2 u) / (u * (1 - θ)) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hlog (mul_pos hu0 h1θ).le

/-! ### The pointwise spectrum at a point of a grid -/

/-- A point of a grid is isolated in the set. -/
theorem exists_inter_closedBall_subset {q : Fin d → ℝ} (hq : q ∈ piece d k) :
    ∃ ρ : ℝ, 0 < ρ ∧ invisibleSet d ∩ closedBall q ρ ⊆ {q} := by
  have hq0 : q ≠ 0 := by
    intro h
    have h1 := piece_le_norm hq
    rw [h, norm_zero] at h1
    have h2 : 0 < (2 : ℝ) ^ (-(k : ℝ)) := by positivity
    linarith
  -- The set without the point `q` is closed.
  have hclosed : IsClosed ({0} ∪ ⋃ j, (piece d j \ {q}) : Set (Fin d → ℝ)) :=
    isClosed_zero_union _ (fun j => (piece_finite d j).subset sdiff_subset)
      (fun _ _ hy => piece_norm_le hy.1)
  have hqn : q ∉ ({0} ∪ ⋃ j, (piece d j \ {q}) : Set (Fin d → ℝ)) := by
    rintro (h | h)
    · exact hq0 (mem_singleton_iff.mp h)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact hj.2 (mem_singleton q)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl q hqn
  refine ⟨ε / 2, by positivity, ?_⟩
  rintro y ⟨hy, hyball⟩
  rw [mem_singleton_iff]
  by_contra hne
  have hyb : y ∈ ball q ε := closedBall_subset_ball (by linarith) hyball
  apply hball hyb
  rcases hy with hy0 | hy
  · exact Or.inl hy0
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact Or.inr (mem_iUnion.mpr ⟨j, hj, hne⟩)

/-- The exponent at a point of a grid tends to `0`: it is `0` at all large scales. -/
theorem tendsto_scaleExponent_piece {q : Fin d → ℝ} (hq : q ∈ piece d k) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : Tendsto (scaleExponent (invisibleSet d) q θ) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, hiso⟩ := exists_inter_closedBall_subset hq
  have hqK : q ∈ invisibleSet d := piece_subset_invisibleSet d k hq
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (-(Real.logb 2 ρ) / θ)] with u hu
  have h1 : (2 : ℝ) ^ (-(θ * u)) ≤ ρ := by
    have h2 : -(θ * u) ≤ Real.logb 2 ρ := by
      have h3 := (div_le_iff₀ hθ.1).mp hu
      linarith
    calc (2 : ℝ) ^ (-(θ * u)) ≤ (2 : ℝ) ^ (Real.logb 2 ρ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      _ = ρ := Real.rpow_logb (by norm_num) (by norm_num) hρ
  have hsub : invisibleSet d ∩ closedBall q ((2 : ℝ) ^ (-(θ * u))) ⊆
      closedBall q ((2 : ℝ) ^ (-u)) := by
    intro y hy
    have h2 := hiso ⟨hy.1, closedBall_subset_closedBall h1 hy.2⟩
    rw [mem_singleton_iff.mp h2]
    exact mem_closedBall_self (by positivity)
  have hle := (Nat.cast_le (α := ℝ)).mpr (covNum_le (coveredBy_one_of_subset_closedBall hsub))
  have hge := Necessity.one_le_covNum hqK (θ * u) u
  have heq : (covNum (invisibleSet d ∩ closedBall q ((2 : ℝ) ^ (-(θ * u))))
      ((2 : ℝ) ^ (-u)) : ℝ) = 1 := le_antisymm (by exact_mod_cast hle) hge
  unfold scaleExponent
  rw [heq, Real.logb_one, zero_div]

/-! ### The Assouad spectrum of the set -/

/-- The count at the corner of the grid `k`, at the scale of the step of the grid. -/
theorem le_covNum_anchor {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hk : 1 ≤ θ * ((k : ℝ) + 2)) :
    ((2 : ℝ) ^ ((stepExp k : ℝ) * (1 - θ) - 3)) ^ d ≤
      (covNum (invisibleSet d ∩ closedBall (anchor d k) ((2 : ℝ) ^ (-(θ * (stepExp k : ℝ)))))
        ((2 : ℝ) ^ (-(stepExp k : ℝ))) : ℝ) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (stepExp k : ℝ) := ⟨_, rfl⟩
  have hstep : step k = (2 : ℝ) ^ (-u) := by
    rw [hu]
    rfl
  rw [← hu]
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  have hu0 : 0 < u := by
    rw [hu]
    exact_mod_cast stepExp_pos k
  have hτ : 0 < (2 : ℝ) ^ (-u) := by positivity
  -- The quotient of the two radii.
  have hq : (2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u) = (2 : ℝ) ^ (u * (1 - θ)) := by
    rw [← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  have hq1 : 1 ≤ (2 : ℝ) ^ (u * (1 - θ)) :=
    Real.one_le_rpow (by norm_num) (mul_pos hu0 h1θ).le
  -- The number of points of the smaller grid on each axis.
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = ⌊(2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u)⌋₊ := ⟨_, rfl⟩
  have hn1 : (n' : ℝ) ≤ (2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u) := by
    rw [hn']
    exact Nat.floor_le (by positivity)
  have hn2 : (2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u) < n' + 1 := by
    rw [hn']
    exact Nat.lt_floor_add_one _
  have hn3 : (1 : ℝ) ≤ n' := by
    have h3 : 0 < n' := by
      rw [hn']
      exact Nat.floor_pos.mpr (by rw [hq]; exact hq1)
    exact_mod_cast h3
  -- The large radius is at most the side of the grid.
  have hRside : (2 : ℝ) ^ (-(θ * u)) ≤ side k := by
    unfold side
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h3 : (sideExp k : ℝ) ≤ θ * u := by
      rw [hu, stepExp_cast]
      have h4 : (0 : ℝ) ≤ sideExp k := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hk h4]
    linarith
  have hncount : n' ≤ count k := by
    have h3 : (n' : ℝ) ≤ count k := by
      have h4 : (2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u) ≤ side k / (2 : ℝ) ^ (-u) :=
        div_le_div_of_nonneg_right hRside hτ.le
      have h5 : side k / (2 : ℝ) ^ (-u) = count k := by
        rw [← count_mul_step k, hstep]
        field_simp
      linarith
    exact_mod_cast h3
  -- The smaller grid lies in the part of the set in the large ball.
  have hsub : grid (anchor d k) ((2 : ℝ) ^ (-u)) n' ⊆
      invisibleSet d ∩ closedBall (anchor d k) ((2 : ℝ) ^ (-(θ * u))) := by
    intro y hy
    constructor
    · refine piece_subset_invisibleSet d k ?_
      unfold piece
      rw [hstep]
      exact grid_mono hncount hy
    · refine grid_subset_closedBall hτ.le (by positivity) ?_ hy
      have h3 := (le_div_iff₀ hτ).mp hn1
      nlinarith
  obtain ⟨F, hFcard, hF⟩ := coveredBy_covNum
    (Necessity.coveredBy_inter (invisibleSet d) (anchor d k) (θ * u) u)
  have h5 := grid_card_le_of_cover hτ le_rfl (hsub.trans hF)
  have h6 : (2 : ℝ) ^ (u * (1 - θ) - 3) ≤
      (n' : ℝ) * (2 : ℝ) ^ (-u) / (3 * (2 : ℝ) ^ (-u)) := by
    have e1 : (n' : ℝ) * (2 : ℝ) ^ (-u) / (3 * (2 : ℝ) ^ (-u)) = n' / 3 := by
      field_simp
    have e2 : (2 : ℝ) ^ (u * (1 - θ) - 3) = (2 : ℝ) ^ (u * (1 - θ)) / 8 := by
      rw [Real.rpow_sub (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
    rw [e1, e2]
    rw [hq] at hn2
    linarith
  calc ((2 : ℝ) ^ (u * (1 - θ) - 3)) ^ d
      ≤ ((n' : ℝ) * (2 : ℝ) ^ (-u) / (3 * (2 : ℝ) ^ (-u))) ^ d :=
        pow_le_pow_left₀ (by positivity) h6 d
    _ ≤ F.card := h5
    _ ≤ _ := by exact_mod_cast hFcard

/-- The exponent at the corner of the grid `k`, at the scale of the step of the grid, is at
least `d - 3 d / (u (1 - θ))`. -/
theorem le_scaleExponent_anchor {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hk : 1 ≤ θ * ((k : ℝ) + 2)) :
    (d : ℝ) - 3 * d / ((stepExp k : ℝ) * (1 - θ)) ≤
      scaleExponent (invisibleSet d) (anchor d k) θ (stepExp k : ℝ) := by
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  have hu0 : (0 : ℝ) < stepExp k := by exact_mod_cast stepExp_pos k
  have hpos : 0 < (stepExp k : ℝ) * (1 - θ) := mul_pos hu0 h1θ
  have h1 := le_covNum_anchor (d := d) hθ hk
  have hN := Necessity.one_le_covNum (anchor_mem_invisibleSet d k) (θ * (stepExp k : ℝ))
    (stepExp k : ℝ)
  have h2 := (Real.le_logb_iff_rpow_le (b := 2)
    (x := (d : ℝ) * ((stepExp k : ℝ) * (1 - θ) - 3)) (by norm_num)
    (lt_of_lt_of_le one_pos hN)).mpr (by
      rw [mul_comm (d : ℝ) _, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact h1)
  unfold scaleExponent
  rw [le_div_iff₀ hpos]
  have e : ((d : ℝ) - 3 * d / ((stepExp k : ℝ) * (1 - θ))) * ((stepExp k : ℝ) * (1 - θ)) =
      (d : ℝ) * ((stepExp k : ℝ) * (1 - θ) - 3) := by
    field_simp
  rw [e]
  exact h2

/-- The Assouad spectrum of the set is at least `d`. -/
theorem le_assouadSpectrum_invisibleSet {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (d : ℝ) ≤ assouadSpectrum (invisibleSet d) θ := by
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  have hK : (invisibleSet d).Nonempty := ⟨0, zero_mem_invisibleSet d⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε1 : 0 < ε * (1 - θ) := mul_pos hε h1θ
  have hfreq : ∃ᶠ u : ℝ in atTop, (d : ℝ) - ε ≤
      sSup ((fun x => scaleExponent (invisibleSet d) x θ u) '' invisibleSet d) := by
    rw [frequently_atTop]
    intro U
    obtain ⟨k, hk⟩ := exists_nat_ge (max U (max (1 / θ) (3 * d / (ε * (1 - θ)))))
    have hkU : U ≤ k := (le_max_left _ _).trans hk
    have hkθ : 1 / θ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have hkε : 3 * d / (ε * (1 - θ)) ≤ k :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    have hku : (k : ℝ) ≤ stepExp k := by exact_mod_cast le_stepExp k
    have hu1 : (1 : ℝ) ≤ stepExp k := by exact_mod_cast stepExp_pos k
    have hu0 : (0 : ℝ) < stepExp k := lt_of_lt_of_le one_pos hu1
    refine ⟨(stepExp k : ℝ), hkU.trans hku, ?_⟩
    have hk' : 1 ≤ θ * ((k : ℝ) + 2) := by
      have h3 := (div_le_iff₀ hθ.1).mp hkθ
      nlinarith [hθ.1]
    have h1 := le_scaleExponent_anchor (d := d) hθ hk'
    have h2 := Generic.scaleExponent_le_sSup (invisibleSet d) (anchor_mem_invisibleSet d k) hθ
      hu1
    have h3 : 3 * (d : ℝ) / ((stepExp k : ℝ) * (1 - θ)) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hu0 h1θ)]
      have h4 := (div_le_iff₀ hε1).mp hkε
      nlinarith [mul_le_mul_of_nonneg_right hku hε1.le]
    linarith
  have h := le_limsup_of_frequently_le hfreq (Generic.isBoundedUnder_le_sSup hK hθ)
  unfold assouadSpectrum
  linarith

end TheSet

end Invisible

/-! ### The theorem -/

/-- There is a compact countable set whose pointwise Assouad spectrum is `0` at every point
(with a limit), and whose (global) Assouad spectrum is `d` at every `θ`. -/
theorem exists_compact_countable_invisible (d : ℕ) [NeZero d] :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K.Countable ∧
      (∀ x ∈ K, ∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (scaleExponent K x θ) atTop (𝓝 0)) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, assouadSpectrum K θ = d) := by
  refine ⟨Invisible.invisibleSet d, Invisible.isCompact_invisibleSet d,
    Invisible.countable_invisibleSet d, ?_, ?_⟩
  · rintro x (hx | hx) θ hθ
    · rw [mem_singleton_iff.mp hx]
      exact Invisible.tendsto_scaleExponent_zero hθ
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact Invisible.tendsto_scaleExponent_piece hk hθ
  · intro θ hθ
    exact le_antisymm
      (Invisible.assouadSpectrum_le _ ⟨0, Invisible.zero_mem_invisibleSet d⟩ hθ)
      (Invisible.le_assouadSpectrum_invisibleSet hθ)

end Fractals.Pointwise
