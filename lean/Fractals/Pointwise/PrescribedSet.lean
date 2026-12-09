/-
The set for the theorem that prescribes the pointwise Assouad dimension at every point of a
flat compact set `X` (`Prescribed.lean`).

`X` lies in the plane `p 0 = 0` of `Fin D → ℝ`. Each level `m` has three numbers: a denominator
`n`, a numerator `k` and a distance index `j`. The level has a scale `ρ = lvRho D m`. On this
level we take a finite net `Y m` of the points of `X` that are at distance at least `1 / j` from
the part of `X` outside an open set `U k n`. Above each point `y` of the net, at the height `ρ`,
we put a small grid (`block`) of side at most `ρ`. The grid has about `2 ^ k` points and spacing
`ρ / 2 ^ n`, so between the scales `ρ / 2 ^ n` and `ρ` it looks like a set of dimension `k / n`.

This file has the definitions, the facts about one block, the compactness of the set and the
lower bound for its pointwise Assouad dimension.
-/
import Fractals.Pointwise.PrescribedTools

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-! ### Levels -/

/-- The denominator of the level `m`. It is at least `1`. -/
def lvN (m : ℕ) : ℕ := (Nat.unpair (Nat.unpair m).1).1 + 1

/-- The numerator of the level `m`. -/
def lvK (m : ℕ) : ℕ := (Nat.unpair (Nat.unpair m).1).2

/-- The distance index of the level `m`. It is at least `1`. -/
def lvJ (m : ℕ) : ℕ := (Nat.unpair m).2 + 1

theorem lvN_pos (m : ℕ) : 0 < lvN m := by
  exact Nat.succ_pos _

theorem lvJ_pos (m : ℕ) : 0 < lvJ m := by
  exact Nat.succ_pos _

theorem lvN_le (m : ℕ) : lvN m ≤ m + 1 := by
  unfold lvN
  have h1 := Nat.unpair_left_le (Nat.unpair m).1
  have h2 := Nat.unpair_left_le m
  omega

theorem lvJ_le (m : ℕ) : lvJ m ≤ m + 1 := by
  unfold lvJ
  have h2 := Nat.unpair_right_le m
  omega

/-- Each triple `(n, k, j)` with `n ≥ 1` and `j ≥ 1` is the triple of a level. -/
theorem exists_level {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (k : ℕ) :
    ∃ m : ℕ, lvN m = n ∧ lvK m = k ∧ lvJ m = j := by
  refine ⟨Nat.pair (Nat.pair (n - 1) k) (j - 1), ?_, ?_, ?_⟩
  · simp only [lvN, Nat.unpair_pair]
    omega
  · simp only [lvK, Nat.unpair_pair]
  · simp only [lvJ, Nat.unpair_pair]
    omega

/-- The level is used only when its value `k / n` is at most `D`. -/
def LvValid (D m : ℕ) : Prop := lvK m ≤ lvN m * D

/-- The number of binary digits on each axis of a block: the least `c` with `k ≤ D c`. -/
def lvC (D m : ℕ) : ℕ := (lvK m + D - 1) / D

theorem lvK_le_mul_lvC (D m : ℕ) [NeZero D] : lvK m ≤ D * lvC D m := by
  unfold lvC
  have hD : 0 < D := NeZero.pos D
  have h1 := Nat.div_add_mod (lvK m + D - 1) D
  have h2 := Nat.mod_lt (lvK m + D - 1) hD
  omega

theorem mul_lvC_le (D m : ℕ) [NeZero D] : D * lvC D m ≤ lvK m + D := by
  unfold lvC
  have h1 := Nat.mul_div_le (lvK m + D - 1) D
  omega

theorem lvC_le {D m : ℕ} [NeZero D] (h : LvValid D m) : lvC D m ≤ lvN m := by
  unfold lvC
  unfold LvValid at h
  have hD : 0 < D := NeZero.pos D
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hD, Nat.succ_mul]
  omega

/-- The step of the exponent at the level `m`. -/
def lvB (D m : ℕ) : ℕ := lvJ m + 4 + ((lvN m + 1) * D + m) * (m + 1)

/-- The exponent of the scale of the level `m`. -/
def lvA (D m : ℕ) : ℕ := ∑ i ∈ Finset.range (m + 1), lvB D i

/-- The scale of the level `m`. -/
noncomputable def lvRho (D m : ℕ) : ℝ := (1 / 2 : ℝ) ^ lvA D m

/-- The spacing of the blocks of the level `m`. -/
noncomputable def lvSigma (D m : ℕ) : ℝ := lvRho D m * (1 / 2 : ℝ) ^ lvN m

theorem four_le_lvB (D m : ℕ) : 4 ≤ lvB D m := by
  unfold lvB
  omega

theorem lvA_succ (D m : ℕ) : lvA D (m + 1) = lvA D m + lvB D (m + 1) :=
  Finset.sum_range_succ (lvB D) (m + 1)

theorem lvA_strictMono (D : ℕ) : StrictMono (lvA D) := by
  apply strictMono_nat_of_lt_succ
  intro m
  have h1 := lvA_succ D m
  have h2 := four_le_lvB D (m + 1)
  omega

theorem lvB_le_lvA (D m : ℕ) : lvB D m ≤ lvA D m := by
  unfold lvA
  rw [Finset.sum_range_succ]
  omega

theorem succ_le_lvA (D m : ℕ) : m + 1 ≤ lvA D m := by
  induction m with
  | zero =>
    have h1 := lvB_le_lvA D 0
    have h2 := four_le_lvB D 0
    omega
  | succ m ih =>
    have h1 := lvA_succ D m
    have h2 := four_le_lvB D (m + 1)
    omega

theorem lvRho_pos (D m : ℕ) : 0 < lvRho D m := by
  unfold lvRho
  positivity

theorem lvRho_le (D m : ℕ) : lvRho D m ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  unfold lvRho
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (succ_le_lvA D m)

theorem lvRho_le_one (D m : ℕ) : lvRho D m ≤ 1 := by
  unfold lvRho
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem lvRho_eq_rpow (D m : ℕ) : lvRho D m = (2 : ℝ) ^ (-(lvA D m : ℝ)) := by
  unfold lvRho
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

theorem lvRho_le_of_le (D : ℕ) {m m' : ℕ} (h : m ≤ m') : lvRho D m' ≤ lvRho D m := by
  unfold lvRho
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((lvA_strictMono D).monotone h)

theorem tendsto_lvRho (D : ℕ) : Tendsto (lvRho D) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact squeeze_zero (fun m => (lvRho_pos D m).le) (lvRho_le D) h1

theorem lvSigma_pos (D m : ℕ) : 0 < lvSigma D m := by
  unfold lvSigma
  have := lvRho_pos D m
  positivity

theorem lvSigma_le (D m : ℕ) : lvSigma D m ≤ lvRho D m := by
  unfold lvSigma
  exact mul_le_of_le_one_right (lvRho_pos D m).le (pow_le_one₀ (by norm_num) (by norm_num))

/-! ### One block -/

section Block

variable {D : ℕ} [NeZero D]

/-- The block of the level `m` above the base point `y`: a grid at the height `lvRho D m`. -/
noncomputable def block (D : ℕ) [NeZero D] (m : ℕ) (y : Fin D → ℝ) : Set (Fin D → ℝ) :=
  grid (y + lvRho D m • Pi.single (0 : Fin D) (1 : ℝ)) (lvSigma D m) (2 ^ lvC D m)

theorem block_finite (m : ℕ) (y : Fin D → ℝ) : (block D m y).Finite := by
  exact grid_finite _ _ _

/-- The side of a block of a valid level is at most the scale. -/
theorem block_side_le {m : ℕ} (hm : LvValid D m) :
    (((2 ^ lvC D m : ℕ) : ℝ) - 1) * lvSigma D m ≤ lvRho D m := by
  have hc := lvC_le hm
  have h1 : ((2 ^ lvC D m : ℕ) : ℝ) ≤ (2 : ℝ) ^ lvN m := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hc
  have h2 : (2 : ℝ) ^ lvN m * (1 / 2 : ℝ) ^ lvN m = 1 := by
    rw [← mul_pow]
    norm_num
  have hρ := lvRho_pos D m
  unfold lvSigma
  calc (((2 ^ lvC D m : ℕ) : ℝ) - 1) * (lvRho D m * (1 / 2 : ℝ) ^ lvN m)
      ≤ (2 : ℝ) ^ lvN m * (lvRho D m * (1 / 2 : ℝ) ^ lvN m) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = lvRho D m * ((2 : ℝ) ^ lvN m * (1 / 2 : ℝ) ^ lvN m) := by ring
    _ = lvRho D m := by rw [h2, mul_one]

/-- A coordinate of a point of a block is between the coordinate of the base point and the
coordinate of the base point plus twice the scale. -/
theorem block_coord {m : ℕ} (hm : LvValid D m) {y z : Fin D → ℝ} (hz : z ∈ block D m y)
    (i : Fin D) : y i ≤ z i ∧ z i ≤ y i + 2 * lvRho D m := by
  have hρ := lvRho_pos D m
  have h := grid_coord (lvSigma_pos D m).le (block_side_le hm) hz i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  by_cases hi : i = 0
  · subst hi
    rw [Pi.single_eq_same, mul_one] at h
    constructor <;> linarith [h.1, h.2]
  · rw [Pi.single_eq_of_ne hi, mul_zero, add_zero] at h
    constructor <;> linarith [h.1, h.2]

/-- The first coordinate of a point of a block is between the scale and twice the scale. -/
theorem block_coord_zero {m : ℕ} (hm : LvValid D m) {y z : Fin D → ℝ} (hy : y 0 = 0)
    (hz : z ∈ block D m y) : lvRho D m ≤ z 0 ∧ z 0 ≤ 2 * lvRho D m := by
  have h := grid_coord (lvSigma_pos D m).le (block_side_le hm) hz 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, hy,
    zero_add] at h
  constructor <;> linarith [h.1, h.2]

/-- A point of a block is within twice the scale of the base point. -/
theorem dist_le_of_mem_block {m : ℕ} (hm : LvValid D m) {y z : Fin D → ℝ}
    (hz : z ∈ block D m y) : dist z y ≤ 2 * lvRho D m := by
  have hρ := lvRho_pos D m
  rw [dist_pi_le_iff (by linarith)]
  intro i
  have h := block_coord hm hz i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- A point of a block is at least the scale away from each point of the plane `p 0 = 0`. -/
theorem le_dist_of_mem_block {m : ℕ} (hm : LvValid D m) {x y z : Fin D → ℝ} (hx : x 0 = 0)
    (hy : y 0 = 0) (hz : z ∈ block D m y) : lvRho D m ≤ dist z x := by
  have h := (block_coord_zero hm hy hz).1
  have h1 : dist (z 0) (x 0) ≤ dist z x := dist_le_pi_dist z x 0
  rw [Real.dist_eq, hx, sub_zero] at h1
  exact h.trans ((le_abs_self _).trans h1)

/-- A block has the counts of a set of dimension `k / n`. -/
theorem covNum_block_le {m : ℕ} (hm : LvValid D m) (y : Fin D → ℝ) {r : ℝ} (hr : 0 < r) :
    (covNum (block D m y) r : ℝ) ≤
      4 ^ D * max 1 ((lvRho D m / r) ^ ((lvK m : ℝ) / lvN m)) := by
  exact covNum_grid_le _ (lvN_pos m) hm (lvK_le_mul_lvC D m) (mul_lvC_le D m) (lvC_le hm)
    (lvRho_pos D m) hr

/-- A block has at most `2 ^ (k + D)` points. -/
theorem covNum_block_le_card (m : ℕ) (y : Fin D → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    covNum (block D m y) r ≤ 2 ^ (lvK m + D) := by
  have h := covNum_le (grid_coveredBy_card (y + lvRho D m • Pi.single (0 : Fin D) (1 : ℝ))
    (lvSigma D m) (2 ^ lvC D m) hr)
  refine h.trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm]; exact mul_lvC_le D m)

/-- At the radius of its spacing a block needs at least `2 ^ k / 3 ^ D` balls. -/
theorem le_covNum_block (m : ℕ) (y : Fin D → ℝ) :
    (2 : ℝ) ^ lvK m / 3 ^ D ≤ (covNum (block D m y) (lvSigma D m) : ℝ) := by
  exact le_covNum_grid _ (lvK_le_mul_lvC D m) (lvSigma_pos D m)

end Block

/-! ### Two facts about real numbers -/

/-- A power of `2` with a positive rate is above each number for all large `n`. -/
theorem exists_forall_lt_two_rpow {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → B < (2 : ℝ) ^ (a * n) := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ a := Real.one_lt_rpow (by norm_num) ha
  have h2 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ a) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h1
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (h2.eventually_gt_atTop B)
  refine ⟨n₁, fun n hn => ?_⟩
  have h3 := hn₁ n hn
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h3

/-- The lower count `2 ^ k / 3 ^ D` and the upper count `C * (3 ρ / σ) ^ s` with
`σ = ρ / 2 ^ n` and `p n < k + 1` give a bound for `2 ^ ((p - s) n)`. -/
theorem two_rpow_le_of_counts {D n k : ℕ} {p s C ρ cov : ℝ} (hρ : 0 < ρ)
    (hk : p * n < k + 1) (h1 : (2 : ℝ) ^ k / 3 ^ D ≤ cov)
    (h2 : cov ≤ C * (3 * ρ / (ρ * (1 / 2 : ℝ) ^ n)) ^ s) :
    (2 : ℝ) ^ ((p - s) * n) ≤ 2 * 3 ^ D * (3 : ℝ) ^ s * C := by
  have e1 : 3 * ρ / (ρ * (1 / 2 : ℝ) ^ n) = 3 * (2 : ℝ) ^ n := by
    rw [one_div, inv_pow]
    field_simp
  rw [e1, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast 2 n,
    ← Real.rpow_mul (by norm_num)] at h2
  have h3 : (2 : ℝ) ^ (p * n - 1) ≤ (2 : ℝ) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_natCast, Real.rpow_sub (by norm_num), Real.rpow_one] at h3
  have h5 : (2 : ℝ) ^ ((p - s) * n) = (2 : ℝ) ^ (p * n) / (2 : ℝ) ^ ((n : ℝ) * s) := by
    rw [← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  have hE : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * s) := by positivity
  have hT : (0 : ℝ) < (3 : ℝ) ^ D := by positivity
  have h6 : (2 : ℝ) ^ k ≤ cov * 3 ^ D := by rwa [div_le_iff₀ hT] at h1
  have h7 : cov * 3 ^ D ≤ C * ((3 : ℝ) ^ s * (2 : ℝ) ^ ((n : ℝ) * s)) * 3 ^ D :=
    mul_le_mul_of_nonneg_right h2 hT.le
  rw [h5, div_le_iff₀ hE]
  linarith

/-! ### The nets and the set -/

section Carrier

variable {D : ℕ} [NeZero D]

/-- The points of `X` at distance at least `1 / j` from the part of `X` outside `U`. -/
def farSet (X U : Set (Fin D → ℝ)) (j : ℕ) : Set (Fin D → ℝ) :=
  {y | y ∈ X ∧ ∀ z ∈ X, z ∉ U → 1 / (j : ℝ) ≤ dist y z}

/-- A choice of a finite net on each level. The points of the net of the level `m` have mutual
distances at least `lvRho D m`, and the net comes within `lvRho D m` of each point of the far
set of the level. Levels that are not valid have the empty net. -/
structure NetSystem (D : ℕ) [NeZero D] (X : Set (Fin D → ℝ))
    (U : ℕ → ℕ → Set (Fin D → ℝ)) where
  /-- The net of the level `m`. -/
  Y : ℕ → Finset (Fin D → ℝ)
  sub : ∀ m, ∀ y ∈ Y m, y ∈ farSet X (U (lvK m) (lvN m)) (lvJ m)
  sep : ∀ m, ∀ y ∈ Y m, ∀ y' ∈ Y m, y ≠ y' → lvRho D m ≤ dist y y'
  net : ∀ m, LvValid D m → ∀ v ∈ farSet X (U (lvK m) (lvN m)) (lvJ m),
    ∃ y ∈ Y m, dist v y < lvRho D m
  valid : ∀ m, ¬ LvValid D m → Y m = ∅

variable {X : Set (Fin D → ℝ)} {U : ℕ → ℕ → Set (Fin D → ℝ)}

/-- A compact set has a system of nets. -/
theorem exists_netSystem (hX : IsCompact X) (U : ℕ → ℕ → Set (Fin D → ℝ)) :
    Nonempty (NetSystem D X U) := by
  have key : ∀ m : ℕ, ∃ Y : Finset (Fin D → ℝ),
      (∀ y ∈ Y, y ∈ farSet X (U (lvK m) (lvN m)) (lvJ m)) ∧
      (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → lvRho D m ≤ dist y y') ∧
      (LvValid D m → ∀ v ∈ farSet X (U (lvK m) (lvN m)) (lvJ m),
        ∃ y ∈ Y, dist v y < lvRho D m) ∧
      (¬ LvValid D m → Y = ∅) := by
    intro m
    by_cases hm : LvValid D m
    · have hV : TotallyBounded (farSet X (U (lvK m) (lvN m)) (lvJ m)) :=
        hX.totallyBounded.subset fun y hy => hy.1
      obtain ⟨Y, hY1, hY2, hY3⟩ := exists_separated_net_of_totallyBounded hV (lvRho_pos D m)
      exact ⟨Y, fun y hy => hY1 (Finset.mem_coe.mpr hy), hY2, fun _ => hY3,
        fun h => absurd hm h⟩
    · exact ⟨∅, by simp, by simp, fun h => absurd h hm, fun _ => rfl⟩
  choose Y h1 h2 h3 h4 using key
  exact ⟨⟨Y, h1, h2, h3, h4⟩⟩

/-- The set: `X` and all blocks above the points of the nets. -/
def NetSystem.carrier (N : NetSystem D X U) : Set (Fin D → ℝ) :=
  X ∪ ⋃ m, ⋃ y ∈ N.Y m, block D m y

theorem NetSystem.subset_carrier (N : NetSystem D X U) : X ⊆ N.carrier := by
  exact subset_union_left

theorem NetSystem.lvValid_of_mem (N : NetSystem D X U) {m : ℕ} {y : Fin D → ℝ}
    (hy : y ∈ N.Y m) : LvValid D m := by
  by_contra h
  rw [N.valid m h] at hy
  exact absurd hy (Finset.notMem_empty y)

theorem NetSystem.mem_of_mem (N : NetSystem D X U) {m : ℕ} {y : Fin D → ℝ}
    (hy : y ∈ N.Y m) : y ∈ X := by
  exact (N.sub m y hy).1

/-- The blocks of one level are a finite set. -/
theorem NetSystem.finite_level (N : NetSystem D X U) (m : ℕ) :
    (⋃ y ∈ N.Y m, block D m y).Finite :=
  Set.Finite.biUnion (N.Y m).finite_toSet fun y _ => block_finite m y

/-- The set has only countably many points outside `X`. -/
theorem NetSystem.countable_diff (N : NetSystem D X U) : (N.carrier \ X).Countable := by
  have h : (⋃ m, ⋃ y ∈ N.Y m, block D m y).Countable :=
    countable_iUnion fun m => (N.finite_level m).countable
  refine h.mono ?_
  rintro z ⟨hz | hz, hzX⟩
  · exact absurd hz hzX
  · exact hz

/-- The set is compact. -/
theorem NetSystem.isCompact_carrier (N : NetSystem D X U) (hX : IsCompact X) :
    IsCompact N.carrier := by
  have hbdd : Bornology.IsBounded N.carrier := by
    obtain ⟨R, hR⟩ := hX.isBounded.subset_closedBall (0 : Fin D → ℝ)
    refine (Metric.isBounded_closedBall (x := (0 : Fin D → ℝ)) (r := R + 2)).subset ?_
    rintro z (hz | hz)
    · exact closedBall_subset_closedBall (by linarith) (hR hz)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hz
      obtain ⟨y, hy, hzb⟩ := mem_iUnion₂.mp hm
      have h1 := dist_le_of_mem_block (N.lvValid_of_mem hy) hzb
      have h2 := mem_closedBall.mp (hR (N.mem_of_mem hy))
      rw [mem_closedBall]
      calc dist z 0 ≤ dist z y + dist y 0 := dist_triangle _ _ _
        _ ≤ 2 * lvRho D m + R := add_le_add h1 h2
        _ ≤ R + 2 := by linarith [lvRho_le_one D m]
  have hclosed : IsClosed N.carrier := by
    have heq : N.carrier = ⋂ M : ℕ, (cthickening (2 * lvRho D M) X ∪
        ⋃ m ∈ Finset.range M, ⋃ y ∈ N.Y m, block D m y) := by
      ext p
      simp only [mem_iInter]
      constructor
      · rintro (hp | hp) M
        · exact Or.inl (self_subset_cthickening X hp)
        · obtain ⟨m, hm⟩ := mem_iUnion.mp hp
          by_cases hmM : m < M
          · exact Or.inr (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hmM, hm⟩)
          · obtain ⟨y, hy, hpb⟩ := mem_iUnion₂.mp hm
            refine Or.inl (mem_cthickening_of_dist_le p y _ X (N.mem_of_mem hy) ?_)
            have h1 := dist_le_of_mem_block (N.lvValid_of_mem hy) hpb
            have h2 := lvRho_le_of_le D (not_lt.mp hmM)
            linarith
      · intro h
        by_cases hpX : p ∈ X
        · exact Or.inl hpX
        · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hX.isClosed.isOpen_compl p hpX
          obtain ⟨M, hM⟩ := ((tendsto_lvRho D).eventually
            (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))).exists
          rcases h M with h1 | h1
          · exfalso
            have h2 : p ∈ thickening ε X :=
              cthickening_subset_thickening' hε (by linarith) X h1
            obtain ⟨z, hzX, hz⟩ := mem_thickening_iff.mp h2
            exact hball (mem_ball.mpr (by rwa [dist_comm])) hzX
          · obtain ⟨m, -, hm⟩ := mem_iUnion₂.mp h1
            exact Or.inr (mem_iUnion.mpr ⟨m, hm⟩)
    rw [heq]
    refine isClosed_iInter fun M => isClosed_cthickening.union ?_
    exact isClosed_biUnion_finset fun m _ => (N.finite_level m).isClosed
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- A point `x` of `X` in the open set `U k n` has a level `m` with the numbers `n` and `k`
whose block near `x` gives at least `2 ^ k / 3 ^ D` balls of radius `lvSigma D m` in the ball of
radius `3 * lvRho D m` about `x`. -/
theorem NetSystem.exists_level_count (N : NetSystem D X U) (hU : ∀ k n : ℕ, IsOpen (U k n))
    {x : Fin D → ℝ} (hx : x ∈ X) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n * D) (hxU : x ∈ U k n) :
    ∃ m : ℕ, lvN m = n ∧ lvK m = k ∧
      (2 : ℝ) ^ k / 3 ^ D ≤
        (covNum (N.carrier ∩ closedBall x (3 * lvRho D m)) (lvSigma D m) : ℝ) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU k n) x hxU
  obtain ⟨j0, hj0⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m, hmn, hmk, hmj⟩ := exists_level hn (Nat.succ_pos j0) k
  have hvalid : LvValid D m := by
    unfold LvValid
    rw [hmn, hmk]
    exact hk
  have hfar : x ∈ farSet X (U (lvK m) (lvN m)) (lvJ m) := by
    rw [hmn, hmk, hmj]
    refine ⟨hx, fun z _ hzU => ?_⟩
    have h1 : z ∉ ball x δ := fun h => hzU (hball h)
    rw [mem_ball, not_lt, dist_comm] at h1
    push_cast
    linarith
  obtain ⟨y, hy, hxy⟩ := N.net m hvalid x hfar
  have hρ := lvRho_pos D m
  have hsub : block D m y ⊆ N.carrier ∩ closedBall x (3 * lvRho D m) := by
    intro z hz
    refine ⟨Or.inr (mem_iUnion.mpr ⟨m, mem_iUnion₂.mpr ⟨y, hy, hz⟩⟩), ?_⟩
    rw [mem_closedBall]
    have h1 := dist_le_of_mem_block hvalid hz
    have h2 : dist y x < lvRho D m := by rwa [dist_comm]
    linarith [dist_triangle z y x]
  have h1 := le_covNum_block (D := D) m y
  have h2 : covNum (block D m y) (lvSigma D m) ≤
      covNum (N.carrier ∩ closedBall x (3 * lvRho D m)) (lvSigma D m) :=
    covNum_mono hsub (inter_closedBall_coveredBy N.carrier x (lvSigma_pos D m) (by linarith))
  refine ⟨m, hmn, hmk, ?_⟩
  rw [← hmk]
  exact h1.trans (Nat.cast_le.mpr h2)

/-- **The lower bound.** If the open sets `U k n` contain each point of `X` where the value is
at least `k / n`, then the pointwise Assouad dimension of the set is at least the value. -/
theorem NetSystem.le_assouadDimAt_carrier (N : NetSystem D X U)
    (hU : ∀ k n : ℕ, IsOpen (U k n)) {ψ : (Fin D → ℝ) → ℝ}
    (hU1 : ∀ k n : ℕ, ∀ x ∈ X, 0 < n → (k : ℝ) / n ≤ ψ x → x ∈ U k n)
    {x : Fin D → ℝ} (hx : x ∈ X) (hup : ψ x ≤ D) : ψ x ≤ assouadDimAt N.carrier x := by
  apply le_assouadDimAt_of_forall
  rintro s hs0 hsψ ⟨C, ρ₀, hρ₀, hC⟩
  have hψ0 : 0 < ψ x := lt_of_le_of_lt hs0 hsψ
  obtain ⟨n₁, hn₁⟩ := exists_forall_lt_two_rpow (sub_pos.mpr hsψ) (2 * 3 ^ D * (3 : ℝ) ^ s * C)
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ρ₀ / 3 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  -- A denominator `n` that is large enough.
  obtain ⟨n, hn1, hn2, hnpos⟩ : ∃ n : ℕ, n₁ ≤ n ∧ n₂ ≤ n ∧ 0 < n :=
    ⟨max (max n₁ n₂) 1, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), lt_of_lt_of_le one_pos (le_max_right _ _)⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  -- The numerator `k`: the largest with `k / n ≤ ψ x`.
  have hk1 : ((⌊ψ x * n⌋₊ : ℕ) : ℝ) ≤ ψ x * n := Nat.floor_le (by positivity)
  have hk2 : ψ x * n < (⌊ψ x * n⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  have hk3 : ⌊ψ x * n⌋₊ ≤ n * D := by
    have h : ((⌊ψ x * n⌋₊ : ℕ) : ℝ) ≤ ((n * D : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h
  have hxU : x ∈ U ⌊ψ x * n⌋₊ n :=
    hU1 _ n x hx hnpos (by rw [div_le_iff₀ hnR]; exact hk1)
  obtain ⟨m, hmn, -, hcount⟩ := N.exists_level_count hU hx hnpos hk3 hxU
  have hρ := lvRho_pos D m
  have hR : 3 * lvRho D m < ρ₀ := by
    have h1 : lvRho D m ≤ (1 / 2 : ℝ) ^ (m + 1) := lvRho_le D m
    have h2 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ n₂ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := lvN_le m; omega)
    linarith
  have hupper := hC (lvSigma D m) (3 * lvRho D m) (lvSigma_pos D m)
    (by linarith [lvSigma_le D m]) hR
  have hσ : lvSigma D m = lvRho D m * (1 / 2 : ℝ) ^ n := by rw [← hmn]; rfl
  rw [hσ] at hupper hcount
  have hfinal := two_rpow_le_of_counts (D := D) hρ hk2 hcount hupper
  have hlt := hn₁ n hn1
  linarith

end Carrier

end Fractals.Pointwise
