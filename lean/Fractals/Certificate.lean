/-
A certificate for the growth of a count of columns, and a checker for it.

The count `N n t z` is any function that obeys the three rules of `SliceSystem`. The file
`Fractals/Takagi.lean` proves these rules for the count of columns of the Takagi function on a
slice. A certificate is a table of whole numbers on a grid of cells of tilt `t` and height `z`.
If the table passes `Cert.check`, the count is at most `uMax * rho ^ n` for every `n`.
-/
import Mathlib

namespace Fractals

/-- The rules that the certificate needs from a count. -/
structure SliceSystem (a : ℝ) (N : ℕ → ℝ → ℝ → ℕ) : Prop where
  succ : ∀ n t z, N (n + 1) t z =
    N n ((t + 1) / (2 * a)) ((z - (1 - t) / 4) / a) +
      N n ((t - 1) / (2 * a)) ((z - (1 + t) / 4) / a)
  zero_le : ∀ t z, N 0 t z ≤ 1
  eq_zero : ∀ n t z, 1 / (2 * (1 - a)) + |t| / 2 < |z| → N n t z = 0

/-- A table of whole numbers on a grid, with the ratio `p / q` and the claimed rate
`rhoNum / rhoDen`. The tilts `[-tiltMax, tiltMax]` are cut into `kt` equal cells and the heights
`[-zMax, zMax]` into `kz` equal cells. The entry of cell `(i, j)` is `u[i * kz + j]`. -/
structure Cert where
  p : ℕ
  q : ℕ
  kt : ℕ
  kz : ℕ
  rhoNum : ℕ
  rhoDen : ℕ
  u : Array ℕ

/-! ### The loops of the checker -/

/-- `allBelow n f` is true when `f i` is true for every `i < n`. -/
@[specialize] def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

theorem allBelow_eq_true {n : ℕ} {f : ℕ → Bool} :
    allBelow n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h2 i h
      · exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The largest value of `f k` for `lo ≤ k < lo + len`. It is `0` when `len = 0`. -/
@[specialize] def maxFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => max (f (lo + len)) (maxFrom f lo len)

theorem le_maxFrom (f : ℕ → ℕ) {lo len k : ℕ} (h1 : lo ≤ k) (h2 : k < lo + len) :
    f k ≤ maxFrom f lo len := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [maxFrom]
    rcases Nat.lt_or_ge k (lo + len) with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · have hk : k = lo + len := by omega
      subst hk
      exact le_max_left _ _

/-- The largest value of `f k` over the whole numbers `k` with `lo ≤ k ≤ hi` and `k < n`.
It is `0` when there is no such `k`. -/
@[inline] def maxIdx (f : ℕ → ℕ) (lo hi : ℤ) (n : ℕ) : ℕ :=
  maxFrom f lo.toNat ((min (hi + 1) n).toNat - lo.toNat)

theorem le_maxIdx (f : ℕ → ℕ) {lo hi : ℤ} {n k : ℕ} (h1 : lo ≤ k) (h2 : (k : ℤ) ≤ hi)
    (h3 : k < n) : f k ≤ maxIdx f lo hi n := by
  unfold maxIdx
  apply le_maxFrom <;> omega

theorem le_foldl_max (l : List ℕ) (m : ℕ) :
    m ≤ l.foldl max m ∧ ∀ x ∈ l, x ≤ l.foldl max m := by
  induction l generalizing m with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨le_trans (le_max_left m y) (ih (max m y)).1, ?_⟩
    rintro x (rfl | hx)
    · exact le_trans (le_max_right m x) (ih (max m x)).1
    · exact (ih (max m y)).2 x hx

/-! ### Division of whole numbers and the floor -/

theorem intCast_ediv_le (A : ℤ) {B : ℤ} (hB : 0 < B) :
    ((A / B : ℤ) : ℝ) ≤ (A : ℝ) / (B : ℝ) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [le_div_iff₀ hB']
  exact_mod_cast Int.ediv_mul_le A hB.ne'

theorem lt_intCast_ediv_add_one (A : ℤ) {B : ℤ} (hB : 0 < B) :
    (A : ℝ) / (B : ℝ) < ((A / B : ℤ) : ℝ) + 1 := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [div_lt_iff₀ hB']
  exact_mod_cast Int.lt_ediv_add_one_mul_self A hB

/-! ### The cell of a grid coordinate -/

/-- The index of the cell of the grid coordinate `x` on an axis with `k` cells. The cell `i` is
`[i, i + 1]`, and the top end `k` belongs to the last cell. -/
noncomputable def cellIdx (k : ℕ) (x : ℝ) : ℕ := min ⌊x⌋₊ (k - 1)

theorem cellIdx_lt {k : ℕ} (hk : 0 < k) (x : ℝ) : cellIdx k x < k := by
  have h : cellIdx k x ≤ k - 1 := min_le_right _ _
  omega

theorem cellIdx_le {k : ℕ} {x : ℝ} (h0 : 0 ≤ x) : (cellIdx k x : ℝ) ≤ x :=
  le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le h0)

theorem le_cellIdx_add_one {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ≤ k) :
    x ≤ (cellIdx k x : ℝ) + 1 := by
  have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have h6 : cellIdx k x = ⌊x⌋₊ ∨ cellIdx k x = k - 1 := by unfold cellIdx; omega
  rcases h6 with h | h
  · rw [h]; exact h1.le
  · have h1k : 1 ≤ k := hk
    rw [h, Nat.cast_sub h1k, Nat.cast_one]; linarith

/-- The cell of a point lies between the whole-number bounds of an interval that contains the
point. -/
theorem cellIdx_mem {k : ℕ} (hk : 0 < k) {w lo hi : ℝ} {L H : ℤ} (hL : (L : ℝ) ≤ lo)
    (hH : hi < H + 1) (hlo : lo ≤ w) (hhi : w ≤ hi) (h0 : 0 ≤ w) (hlt : lo < k) :
    L ≤ (cellIdx k w : ℤ) ∧ (cellIdx k w : ℤ) ≤ H := by
  have h1 : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le h0
  have h2 : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
  have h3 : L < (⌊w⌋₊ : ℤ) + 1 := by
    have : (L : ℝ) < (⌊w⌋₊ : ℝ) + 1 := by linarith
    exact_mod_cast this
  have h4 : L < (k : ℤ) := by
    have : (L : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  have h5 : (⌊w⌋₊ : ℤ) < H + 1 := by
    have : (⌊w⌋₊ : ℝ) < (H : ℝ) + 1 := by linarith
    exact_mod_cast this
  have h6 : cellIdx k w = ⌊w⌋₊ ∨ cellIdx k w = k - 1 := by unfold cellIdx; omega
  have h7 : cellIdx k w ≤ ⌊w⌋₊ := min_le_left _ _
  constructor <;> omega

/-! ### Identities between the two sets of coordinates -/

private theorem abs_scale_le {T r : ℝ} (hT : 0 ≤ T) (h1 : -1 ≤ r) (h2 : r ≤ 1) :
    |T * r| ≤ T := by
  rw [abs_mul, abs_of_nonneg hT]
  exact mul_le_of_le_one_right hT (abs_le.mpr ⟨h1, h2⟩)

private theorem abs_scale_lt {T r : ℝ} (hT : 0 < T) (h1 : -1 < r) (h2 : r < 1) :
    |T * r| < T := by
  rw [abs_mul, abs_of_pos hT]
  exact mul_lt_of_lt_one_right hT (abs_lt.mpr ⟨h1, h2⟩)

private theorem alg_T {p q : ℝ} (hq : 0 < q) (hD : 0 < 2 * p - q) :
    1 / (2 * (p / q) - 1) = q / (2 * p - q) := by
  have h : 2 * (p / q) - 1 = (2 * p - q) / q := by field_simp
  rw [h, one_div_div]

private theorem alg_Z {p q : ℝ} (hq : 0 < q) (hD : 0 < 2 * p - q) (hE : 0 < q - p) :
    1 / (2 * (1 - p / q)) + q / (2 * p - q) / 2 = q * p / (2 * (2 * p - q) * (q - p)) := by
  have h : 1 - p / q = (q - p) / q := by field_simp
  rw [h]
  obtain ⟨D, hD'⟩ : ∃ D, D = 2 * p - q := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = q - p := ⟨_, rfl⟩
  rw [← hD'] at hD ⊢
  rw [← hE'] at hE ⊢
  field_simp
  subst hD' hE'
  ring

private theorem alg_plus_t {p q kt x : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < 2 * p - q)
    (hkt : 0 < kt) :
    (q / (2 * p - q) * (2 * x / kt - 1) + 1) / (2 * (p / q)) =
      q / (2 * p - q) * (2 * ((q * x + kt * (2 * p - q)) / (2 * p)) / kt - 1) := by
  obtain ⟨D, hD'⟩ : ∃ D, D = 2 * p - q := ⟨_, rfl⟩
  rw [← hD'] at hD ⊢
  field_simp
  subst hD'
  ring

private theorem alg_minus_t {p q kt x : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < 2 * p - q)
    (hkt : 0 < kt) :
    (q / (2 * p - q) * (2 * x / kt - 1) - 1) / (2 * (p / q)) =
      q / (2 * p - q) * (2 * (q * x / (2 * p)) / kt - 1) := by
  obtain ⟨D, hD'⟩ : ∃ D, D = 2 * p - q := ⟨_, rfl⟩
  rw [← hD'] at hD ⊢
  field_simp
  subst hD'
  ring

private theorem alg_plus_z {p q kt kz x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < 2 * p - q)
    (hE : 0 < q - p) (hkt : 0 < kt) (hkz : 0 < kz) :
    (q * p / (2 * (2 * p - q) * (q - p)) * (2 * y / kz - 1) -
        (1 - q / (2 * p - q) * (2 * x / kt - 1)) / 4) / (p / q) =
      q * p / (2 * (2 * p - q) * (q - p)) *
        (2 * ((2 * kt * p * q * y + (q - p) * q * kz * x - 2 * kt * p * (q - p) * kz) /
          (2 * kt * p * p)) / kz - 1) := by
  obtain ⟨D, hD'⟩ : ∃ D, D = 2 * p - q := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = q - p := ⟨_, rfl⟩
  rw [← hD'] at hD ⊢
  rw [← hE'] at hE ⊢
  field_simp
  subst hD' hE'
  ring

private theorem alg_minus_z {p q kt kz x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < 2 * p - q)
    (hE : 0 < q - p) (hkt : 0 < kt) (hkz : 0 < kz) :
    (q * p / (2 * (2 * p - q) * (q - p)) * (2 * y / kz - 1) -
        (1 + q / (2 * p - q) * (2 * x / kt - 1)) / 4) / (p / q) =
      q * p / (2 * (2 * p - q) * (q - p)) *
        (2 * ((2 * kt * p * q * y - (q - p) * q * kz * x -
          kt * kz * (q - p) * (2 * p - q)) / (2 * kt * p * p)) / kz - 1) := by
  obtain ⟨D, hD'⟩ : ∃ D, D = 2 * p - q := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = q - p := ⟨_, rfl⟩
  rw [← hD'] at hD ⊢
  rw [← hE'] at hE ⊢
  field_simp
  subst hD' hE'
  ring

namespace Cert

/-- The ratio of the Takagi function. -/
def a (c : Cert) : ℚ := (c.p : ℚ) / c.q

/-- The largest tilt of a zoomed column. -/
def tiltMax (c : Cert) : ℚ := 1 / (2 * c.a - 1)

/-- A height that no zoomed column passes. -/
def zMax (c : Cert) : ℚ := 1 / (2 * (1 - c.a)) + c.tiltMax / 2

/-- The claimed rate of growth. -/
def rho (c : Cert) : ℚ := (c.rhoNum : ℚ) / c.rhoDen

/-- The largest entry of the table. -/
def uMax (c : Cert) : ℕ := c.u.foldl max 0

/-- The entry of cell `(i, j)`. It is `0` when the index is outside the table. -/
def entry (c : Cert) (i j : ℕ) : ℕ := c.u.getD (i * c.kz + j) 0

/-- The largest entry over the cells `(i, j)` with `tlo ≤ i ≤ thi`, `i < kt`, `zlo ≤ j ≤ zhi` and
`j < kz`. It is `0` when there is no such cell. -/
def rectMax (c : Cert) (tlo thi zlo zhi : ℤ) : ℕ :=
  let z0 := zlo.toNat
  let zlen := (min (zhi + 1) c.kz).toNat - z0
  maxIdx (fun i => maxFrom (fun k => c.u.getD k 0) (i * c.kz + z0) zlen) tlo thi c.kt

/-- The largest entry over the cells that the plus branch of cell `(i, j)` can reach. With
`D = 2 * p - q`, `E = q - p` and `B = 2 * kt * p ^ 2`, these are the cells `(i', j')` with
`i' < kt`, `0 ≤ j' < kz` and
* `⌊(q * i + kt * D) / (2 * p)⌋ ≤ i' ≤ ⌊(q * (i + 1) + kt * D) / (2 * p)⌋`,
* `⌊(2 * kt * p * q * j + E * q * kz * i - 2 * kt * p * E * kz) / B⌋ ≤ j'`,
* `j' ≤ ⌊(2 * kt * p * q * (j + 1) + E * q * kz * (i + 1) - 2 * kt * p * E * kz) / B⌋`.
The value is `0` when there is no such cell. -/
def maxPlus (c : Cert) (i j : ℕ) : ℕ :=
  let p : ℤ := c.p
  let q : ℤ := c.q
  let kt : ℤ := c.kt
  let kz : ℤ := c.kz
  c.rectMax ((q * i + kt * (2 * p - q)) / (2 * p)) ((q * (i + 1) + kt * (2 * p - q)) / (2 * p))
    ((2 * kt * p * q * j + ((q - p) * q * kz * i - 2 * kt * p * (q - p) * kz)) /
      (2 * kt * p * p))
    ((2 * kt * p * q * j +
        (2 * kt * p * q + (q - p) * q * kz * (i + 1) - 2 * kt * p * (q - p) * kz)) /
      (2 * kt * p * p))

/-- The largest entry over the cells that the minus branch of cell `(i, j)` can reach. With
`D = 2 * p - q`, `E = q - p` and `B = 2 * kt * p ^ 2`, these are the cells `(i', j')` with
`i' < kt`, `0 ≤ j' < kz` and
* `⌊q * i / (2 * p)⌋ ≤ i' ≤ ⌊q * (i + 1) / (2 * p)⌋`,
* `⌊(2 * kt * p * q * j - E * q * kz * (i + 1) - kt * kz * E * D) / B⌋ ≤ j'`,
* `j' ≤ ⌊(2 * kt * p * q * (j + 1) - E * q * kz * i - kt * kz * E * D) / B⌋`.
The value is `0` when there is no such cell. -/
def maxMinus (c : Cert) (i j : ℕ) : ℕ :=
  let p : ℤ := c.p
  let q : ℤ := c.q
  let kt : ℤ := c.kt
  let kz : ℤ := c.kz
  c.rectMax (q * i / (2 * p)) (q * (i + 1) / (2 * p))
    ((2 * kt * p * q * j - ((q - p) * q * kz * (i + 1) + kt * kz * (q - p) * (2 * p - q))) /
      (2 * kt * p * p))
    ((2 * kt * p * q * j +
        (2 * kt * p * q - (q - p) * q * kz * i - kt * kz * (q - p) * (2 * p - q))) /
      (2 * kt * p * p))

/-- The checker. It must be computable.

It is true when `0 < q < 2 * p`, `p < q`, `0 < kt`, `0 < kz`, `0 < rhoDen ≤ rhoNum`, the table has
`kt * kz` entries, and for every cell `(i, j)` the entry is at least `1` and
`rhoDen * (maxPlus i j + maxMinus i j) ≤ rhoNum * entry i j`.

The loop computes the same numbers as `maxPlus i j` and `maxMinus i j`. It computes the parts
that do not change along a row one time for each row. -/
def check (c : Cert) : Bool :=
  decide (0 < c.q) && decide (c.q < 2 * c.p) && decide (c.p < c.q) && decide (0 < c.kt) &&
    decide (0 < c.kz) && decide (0 < c.rhoDen) && decide (c.rhoDen ≤ c.rhoNum) &&
    decide (c.u.size = c.kt * c.kz) &&
    (let p : ℤ := c.p
     let q : ℤ := c.q
     let kt : ℤ := c.kt
     let kz : ℤ := c.kz
     let c1 := 2 * kt * p * q
     let c2 := (q - p) * q * kz
     let c3 := 2 * kt * p * (q - p) * kz
     let c4 := kt * kz * (q - p) * (2 * p - q)
     let b := 2 * kt * p * p
     let p2 := 2 * p
     let d := kt * (2 * p - q)
     allBelow c.kt fun i =>
       let tloP := (q * i + d) / p2
       let thiP := (q * (i + 1) + d) / p2
       let tloM := q * i / p2
       let thiM := q * (i + 1) / p2
       let aP := c2 * i - c3
       let bP := c1 + c2 * (i + 1) - c3
       let aM := c2 * (i + 1) + c4
       let bM := c1 - c2 * i - c4
       allBelow c.kz fun j =>
         let w := c1 * j
         let e := c.entry i j
         decide (1 ≤ e) &&
           decide (c.rhoDen * (c.rectMax tloP thiP ((w + aP) / b) ((w + bP) / b) +
             c.rectMax tloM thiM ((w - aM) / b) ((w + bM) / b)) ≤ c.rhoNum * e))

/-! ### What the checker gives -/

/-- The facts that a table has when it passes the checker. -/
structure Good (c : Cert) : Prop where
  q_pos : 0 < c.q
  q_lt : c.q < 2 * c.p
  p_lt : c.p < c.q
  kt_pos : 0 < c.kt
  kz_pos : 0 < c.kz
  rhoDen_pos : 0 < c.rhoDen
  rho_ge : c.rhoDen ≤ c.rhoNum
  entry_pos : ∀ i < c.kt, ∀ j < c.kz, 1 ≤ c.entry i j
  ineq : ∀ i < c.kt, ∀ j < c.kz,
    c.rhoDen * (c.maxPlus i j + c.maxMinus i j) ≤ c.rhoNum * c.entry i j

theorem good_of_check (c : Cert) (h : c.check = true) : c.Good := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, allBelow_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, -⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun i hi j hj => (h9 i hi j hj).1,
    fun i hi j hj => (h9 i hi j hj).2⟩

theorem entry_le_rectMax (c : Cert) {tlo thi zlo zhi : ℤ} {i j : ℕ}
    (h1 : tlo ≤ i) (h2 : (i : ℤ) ≤ thi) (h3 : i < c.kt)
    (h4 : zlo ≤ j) (h5 : (j : ℤ) ≤ zhi) (h6 : j < c.kz) :
    c.entry i j ≤ c.rectMax tlo thi zlo zhi := by
  have h := le_maxFrom (fun k => c.u.getD k 0) (lo := i * c.kz + zlo.toNat)
    (len := (min (zhi + 1) c.kz).toNat - zlo.toNat) (k := i * c.kz + j) (by omega) (by omega)
  exact le_trans h (le_maxIdx (fun i => maxFrom (fun k => c.u.getD k 0) (i * c.kz + zlo.toNat)
    ((min (zhi + 1) c.kz).toNat - zlo.toNat)) h1 h2 h3)

theorem entry_le_uMax (c : Cert) (i j : ℕ) : c.entry i j ≤ c.uMax := by
  unfold entry uMax
  rw [← Array.foldl_toList]
  by_cases hk : i * c.kz + j < c.u.size
  · have hmem : c.u[i * c.kz + j] ∈ c.u.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hk)
    have h : c.u.getD (i * c.kz + j) 0 = c.u[i * c.kz + j] := by
      simp [Array.getD_eq_getD_getElem?, hk]
    rw [h]
    exact (le_foldl_max c.u.toList 0).2 _ hmem
  · have h : c.u.getD (i * c.kz + j) 0 = 0 := by
      simp [Array.getD_eq_getD_getElem?, hk]
    rw [h]
    exact Nat.zero_le _

theorem cast_rho (c : Cert) : (c.rho : ℝ) = (c.rhoNum : ℝ) / c.rhoDen := by
  simp [rho]

theorem rho_nonneg (c : Cert) : 0 ≤ (c.rho : ℝ) := by
  rw [cast_rho]; positivity

theorem cast_a (c : Cert) : (c.a : ℝ) = (c.p : ℝ) / c.q := by
  simp [a]

theorem cast_zMax (c : Cert) :
    (c.zMax : ℝ) = 1 / (2 * (1 - (c.a : ℝ))) + (c.tiltMax : ℝ) / 2 := by
  simp [zMax]

theorem Good.reals {c : Cert} (hc : c.Good) :
    (0 : ℝ) < c.p ∧ (0 : ℝ) < c.q ∧ (0 : ℝ) < 2 * c.p - c.q ∧ (0 : ℝ) < (c.q : ℝ) - c.p ∧
      (0 : ℝ) < c.kt ∧ (0 : ℝ) < c.kz := by
  have h1 : (0 : ℝ) < c.q := by exact_mod_cast hc.q_pos
  have h2 : (c.q : ℝ) < 2 * c.p := by exact_mod_cast hc.q_lt
  have h3 : (c.p : ℝ) < c.q := by exact_mod_cast hc.p_lt
  have h4 : (0 : ℝ) < c.kt := by exact_mod_cast hc.kt_pos
  have h5 : (0 : ℝ) < c.kz := by exact_mod_cast hc.kz_pos
  exact ⟨by linarith, h1, by linarith, by linarith, h4, h5⟩

theorem Good.cast_tiltMax {c : Cert} (hc : c.Good) :
    (c.tiltMax : ℝ) = (c.q : ℝ) / (2 * c.p - c.q) := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  have h : (c.tiltMax : ℝ) = 1 / (2 * (c.a : ℝ) - 1) := by simp [tiltMax]
  rw [h, cast_a, alg_T hq hD]

theorem Good.cast_zMax {c : Cert} (hc : c.Good) :
    (c.zMax : ℝ) = (c.q : ℝ) * c.p / (2 * (2 * c.p - c.q) * (c.q - c.p)) := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  rw [c.cast_zMax, hc.cast_tiltMax, cast_a, alg_Z hq hD hE]

theorem Good.tiltMax_pos {c : Cert} (hc : c.Good) : 0 < (c.tiltMax : ℝ) := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  rw [hc.cast_tiltMax]
  exact div_pos hq hD

theorem Good.zMax_pos {c : Cert} (hc : c.Good) : 0 < (c.zMax : ℝ) := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  rw [hc.cast_zMax]
  exact div_pos (mul_pos hq hp) (mul_pos (mul_pos two_pos hD) hE)

/-! ### The two branches in grid coordinates

The grid coordinate of a tilt `t` is `x = (t + tiltMax) * kt / (2 * tiltMax)`, and the grid
coordinate of a height `z` is `y = (z + zMax) * kz / (2 * zMax)`. The cell `(i, j)` is the square
`i ≤ x ≤ i + 1`, `j ≤ y ≤ j + 1`. -/

/-- The tilt of the plus branch in grid coordinates. -/
noncomputable def xPlus (c : Cert) (x : ℝ) : ℝ :=
  ((c.q : ℝ) * x + c.kt * (2 * c.p - c.q)) / (2 * c.p)

/-- The height of the plus branch in grid coordinates. -/
noncomputable def yPlus (c : Cert) (x y : ℝ) : ℝ :=
  (2 * (c.kt : ℝ) * c.p * c.q * y + ((c.q : ℝ) - c.p) * c.q * c.kz * x -
    2 * c.kt * c.p * ((c.q : ℝ) - c.p) * c.kz) / (2 * c.kt * c.p * c.p)

/-- The tilt of the minus branch in grid coordinates. -/
noncomputable def xMinus (c : Cert) (x : ℝ) : ℝ := (c.q : ℝ) * x / (2 * c.p)

/-- The height of the minus branch in grid coordinates. -/
noncomputable def yMinus (c : Cert) (x y : ℝ) : ℝ :=
  (2 * (c.kt : ℝ) * c.p * c.q * y - ((c.q : ℝ) - c.p) * c.q * c.kz * x -
    c.kt * c.kz * ((c.q : ℝ) - c.p) * (2 * c.p - c.q)) / (2 * c.kt * c.p * c.p)

theorem xPlus_pos (c : Cert) (hc : c.Good) {x : ℝ} (hx : 0 ≤ x) : 0 < c.xPlus x := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold xPlus
  apply div_pos _ (by linarith)
  have h1 : 0 ≤ (c.q : ℝ) * x := mul_nonneg hq.le hx
  have h2 : 0 < (c.kt : ℝ) * (2 * c.p - c.q) := mul_pos hkt hD
  linarith

theorem xPlus_mono (c : Cert) (hc : c.Good) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    c.xPlus x₁ ≤ c.xPlus x₂ := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold xPlus
  apply div_le_div_of_nonneg_right _ (by linarith)
  have h1 := mul_le_mul_of_nonneg_left h hq.le
  linarith

theorem xPlus_le (c : Cert) (hc : c.Good) {x : ℝ} (h : x ≤ c.kt) : c.xPlus x ≤ c.kt := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold xPlus
  rw [div_le_iff₀ (by linarith)]
  have h1 := mul_le_mul_of_nonneg_left h hq.le
  linarith

theorem xPlus_lt (c : Cert) (hc : c.Good) {x : ℝ} (h : x < c.kt) : c.xPlus x < c.kt := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold xPlus
  rw [div_lt_iff₀ (by linarith)]
  have h1 := mul_lt_mul_of_pos_left h hq
  linarith

theorem yPlus_mono (c : Cert) (hc : c.Good) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    c.yPlus x₁ y₁ ≤ c.yPlus x₂ y₂ := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold yPlus
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : 2 * (c.kt : ℝ) * c.p * c.q * y₁ ≤ 2 * (c.kt : ℝ) * c.p * c.q * y₂ :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  have h2 : ((c.q : ℝ) - c.p) * c.q * c.kz * x₁ ≤ ((c.q : ℝ) - c.p) * c.q * c.kz * x₂ :=
    mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hE.le hq.le) hkz.le)
  linarith

theorem yPlus_lt (c : Cert) (hc : c.Good) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ ≤ y₂) :
    c.yPlus x₁ y₁ < c.yPlus x₂ y₂ := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold yPlus
  apply div_lt_div_of_pos_right _ (by positivity)
  have h1 : 2 * (c.kt : ℝ) * c.p * c.q * y₁ ≤ 2 * (c.kt : ℝ) * c.p * c.q * y₂ :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  have h2 : ((c.q : ℝ) - c.p) * c.q * c.kz * x₁ < ((c.q : ℝ) - c.p) * c.q * c.kz * x₂ :=
    mul_lt_mul_of_pos_left hx (mul_pos (mul_pos hE hq) hkz)
  linarith

theorem xMinus_nonneg (c : Cert) (hc : c.Good) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ c.xMinus x := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold xMinus
  exact div_nonneg (mul_nonneg hq.le hx) (by linarith)

theorem xMinus_pos (c : Cert) (hc : c.Good) {x : ℝ} (hx : 0 < x) : 0 < c.xMinus x := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold xMinus
  exact div_pos (mul_pos hq hx) (by linarith)

theorem xMinus_mono (c : Cert) (hc : c.Good) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    c.xMinus x₁ ≤ c.xMinus x₂ := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold xMinus
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hq.le) (by linarith)

theorem xMinus_lt (c : Cert) (hc : c.Good) {x : ℝ} (h : x ≤ c.kt) : c.xMinus x < c.kt := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold xMinus
  rw [div_lt_iff₀ (by linarith)]
  have h1 := mul_le_mul_of_nonneg_left h hq.le
  have h2 : (c.q : ℝ) * c.kt < 2 * c.p * c.kt := mul_lt_mul_of_pos_right (by linarith) hkt
  linarith

theorem yMinus_mono (c : Cert) (hc : c.Good) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    c.yMinus x₂ y₁ ≤ c.yMinus x₁ y₂ := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold yMinus
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : 2 * (c.kt : ℝ) * c.p * c.q * y₁ ≤ 2 * (c.kt : ℝ) * c.p * c.q * y₂ :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  have h2 : ((c.q : ℝ) - c.p) * c.q * c.kz * x₁ ≤ ((c.q : ℝ) - c.p) * c.q * c.kz * x₂ :=
    mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hE.le hq.le) hkz.le)
  linarith

theorem yMinus_lt (c : Cert) (hc : c.Good) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ ≤ y₂) :
    c.yMinus x₂ y₁ < c.yMinus x₁ y₂ := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  unfold yMinus
  apply div_lt_div_of_pos_right _ (by positivity)
  have h1 : 2 * (c.kt : ℝ) * c.p * c.q * y₁ ≤ 2 * (c.kt : ℝ) * c.p * c.q * y₂ :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  have h2 : ((c.q : ℝ) - c.p) * c.q * c.kz * x₁ < ((c.q : ℝ) - c.p) * c.q * c.kz * x₂ :=
    mul_lt_mul_of_pos_left hx (mul_pos (mul_pos hE hq) hkz)
  linarith

/-! ### The count in grid coordinates -/

/-- The rules of a count in grid coordinates. -/
structure GridSystem (c : Cert) (G : ℕ → ℝ → ℝ → ℕ) : Prop where
  succ : ∀ (n : ℕ) (x y : ℝ), G (n + 1) x y =
    G n (c.xPlus x) (c.yPlus x y) + G n (c.xMinus x) (c.yMinus x y)
  zero_le : ∀ x y : ℝ, G 0 x y ≤ 1
  out : ∀ (n : ℕ) (x y : ℝ), 0 ≤ x → x ≤ c.kt → (y < 0 ∨ (c.kz : ℝ) < y) → G n x y = 0
  top : ∀ (n : ℕ) (x y : ℝ), 0 < x → x < c.kt → (c.kz : ℝ) ≤ y → G n x y = 0

/-- The count of a child is at most the largest entry over a rectangle of cells, when the
rectangle has all cells that the child can lie in. -/
theorem child_bound (c : Cert) (hc : c.Good) {G : ℕ → ℝ → ℝ → ℕ} (hG : c.GridSystem G) (n : ℕ)
    (ih : ∀ x y : ℝ, 0 ≤ x → x ≤ c.kt → 0 ≤ y → y ≤ c.kz →
      (G n x y : ℝ) ≤ c.entry (cellIdx c.kt x) (cellIdx c.kz y) * (c.rho : ℝ) ^ n)
    {x' y' xlo xhi ylo yhi : ℝ} {Lx Hx Ly Hy : ℤ}
    (hx0 : 0 ≤ x') (hxk : x' ≤ c.kt)
    (hxlo : xlo ≤ x') (hxhi : x' ≤ xhi) (hylo : ylo ≤ y') (hyhi : y' ≤ yhi)
    (hLx : (Lx : ℝ) ≤ xlo) (hHx : xhi < Hx + 1) (hLy : (Ly : ℝ) ≤ ylo) (hHy : yhi < Hy + 1)
    (hxlt : xlo < c.kt)
    (hcorner : (c.kz : ℝ) ≤ ylo → y' ≤ c.kz → 0 < x' ∧ x' < c.kt) :
    (G n x' y' : ℝ) ≤ c.rectMax Lx Hx Ly Hy * (c.rho : ℝ) ^ n := by
  have hρ : 0 ≤ (c.rho : ℝ) ^ n := pow_nonneg c.rho_nonneg n
  have hnn : (0 : ℝ) ≤ c.rectMax Lx Hx Ly Hy * (c.rho : ℝ) ^ n :=
    mul_nonneg (Nat.cast_nonneg _) hρ
  by_cases hy : y' < 0 ∨ (c.kz : ℝ) < y'
  · rw [hG.out n x' y' hx0 hxk hy, Nat.cast_zero]
    exact hnn
  · rw [not_or, not_lt, not_lt] at hy
    obtain ⟨hy0, hyk⟩ := hy
    by_cases hyl : (c.kz : ℝ) ≤ ylo
    · obtain ⟨h1, h2⟩ := hcorner hyl hyk
      rw [hG.top n x' y' h1 h2 (le_trans hyl hylo), Nat.cast_zero]
      exact hnn
    · rw [not_le] at hyl
      obtain ⟨a1, a2⟩ := cellIdx_mem hc.kt_pos hLx hHx hxlo hxhi hx0 hxlt
      obtain ⟨b1, b2⟩ := cellIdx_mem hc.kz_pos hLy hHy hylo hyhi hy0 hyl
      refine le_trans (ih x' y' hx0 hxk hy0 hyk) ?_
      apply mul_le_mul_of_nonneg_right _ hρ
      exact_mod_cast c.entry_le_rectMax a1 a2 (cellIdx_lt hc.kt_pos _) b1 b2
        (cellIdx_lt hc.kz_pos _)

theorem plus_bound (c : Cert) (hc : c.Good) {G : ℕ → ℝ → ℝ → ℕ} (hG : c.GridSystem G) (n : ℕ)
    (ih : ∀ x y : ℝ, 0 ≤ x → x ≤ c.kt → 0 ≤ y → y ≤ c.kz →
      (G n x y : ℝ) ≤ c.entry (cellIdx c.kt x) (cellIdx c.kz y) * (c.rho : ℝ) ^ n)
    {x y : ℝ} (hx0 : 0 ≤ x) (hxk : x ≤ c.kt) (hy0 : 0 ≤ y) (hyk : y ≤ c.kz) :
    (G n (c.xPlus x) (c.yPlus x y) : ℝ) ≤
      c.maxPlus (cellIdx c.kt x) (cellIdx c.kz y) * (c.rho : ℝ) ^ n := by
  have hi1 := cellIdx_lt hc.kt_pos x
  have hi2 := cellIdx_le (k := c.kt) hx0
  have hi3 := le_cellIdx_add_one hc.kt_pos hxk
  have hj2 := cellIdx_le (k := c.kz) hy0
  have hj3 := le_cellIdx_add_one hc.kz_pos hyk
  generalize cellIdx c.kt x = i at hi1 hi2 hi3 ⊢
  generalize cellIdx c.kz y = j at hj2 hj3 ⊢
  have hkt := hc.kt_pos
  have hp : 0 < c.p := by have := hc.q_lt; have := hc.q_pos; omega
  have hB1 : (0 : ℤ) < 2 * (c.p : ℤ) := by omega
  have hB2 : (0 : ℤ) < 2 * (c.kt : ℤ) * c.p * c.p := by positivity
  simp only [maxPlus]
  refine child_bound c hc hG n ih (xlo := c.xPlus i) (xhi := c.xPlus (i + 1))
    (ylo := c.yPlus i j) (yhi := c.yPlus (i + 1) (j + 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (c.xPlus_pos hc hx0).le
  · exact c.xPlus_le hc hxk
  · exact c.xPlus_mono hc hi2
  · exact c.xPlus_mono hc hi3
  · exact c.yPlus_mono hc hi2 hj2
  · exact c.yPlus_mono hc hi3 hj3
  · refine le_of_le_of_eq (intCast_ediv_le _ hB1) ?_
    unfold xPlus; push_cast; ring
  · refine lt_of_eq_of_lt ?_ (lt_intCast_ediv_add_one _ hB1)
    unfold xPlus; push_cast; ring
  · refine le_of_le_of_eq (intCast_ediv_le _ hB2) ?_
    unfold yPlus; push_cast; ring
  · refine lt_of_eq_of_lt ?_ (lt_intCast_ediv_add_one _ hB2)
    unfold yPlus; push_cast; ring
  · exact c.xPlus_lt hc (by exact_mod_cast hi1)
  · intro h1 h2
    refine ⟨c.xPlus_pos hc hx0, c.xPlus_lt hc ?_⟩
    by_contra hx
    rw [not_lt] at hx
    have h3 : (i : ℝ) + 1 ≤ c.kt := by exact_mod_cast hi1
    have h4 := c.yPlus_lt hc (show (i : ℝ) < x by linarith) hj2
    linarith

theorem minus_bound (c : Cert) (hc : c.Good) {G : ℕ → ℝ → ℝ → ℕ} (hG : c.GridSystem G) (n : ℕ)
    (ih : ∀ x y : ℝ, 0 ≤ x → x ≤ c.kt → 0 ≤ y → y ≤ c.kz →
      (G n x y : ℝ) ≤ c.entry (cellIdx c.kt x) (cellIdx c.kz y) * (c.rho : ℝ) ^ n)
    {x y : ℝ} (hx0 : 0 ≤ x) (hxk : x ≤ c.kt) (hy0 : 0 ≤ y) (hyk : y ≤ c.kz) :
    (G n (c.xMinus x) (c.yMinus x y) : ℝ) ≤
      c.maxMinus (cellIdx c.kt x) (cellIdx c.kz y) * (c.rho : ℝ) ^ n := by
  have hi1 := cellIdx_lt hc.kt_pos x
  have hi2 := cellIdx_le (k := c.kt) hx0
  have hi3 := le_cellIdx_add_one hc.kt_pos hxk
  have hj2 := cellIdx_le (k := c.kz) hy0
  have hj3 := le_cellIdx_add_one hc.kz_pos hyk
  generalize cellIdx c.kt x = i at hi1 hi2 hi3 ⊢
  generalize cellIdx c.kz y = j at hj2 hj3 ⊢
  have hkt := hc.kt_pos
  have hp : 0 < c.p := by have := hc.q_lt; have := hc.q_pos; omega
  have hB1 : (0 : ℤ) < 2 * (c.p : ℤ) := by omega
  have hB2 : (0 : ℤ) < 2 * (c.kt : ℤ) * c.p * c.p := by positivity
  have hi4 : (i : ℝ) ≤ c.kt := by exact_mod_cast hi1.le
  simp only [maxMinus]
  refine child_bound c hc hG n ih (xlo := c.xMinus i) (xhi := c.xMinus (i + 1))
    (ylo := c.yMinus (i + 1) j) (yhi := c.yMinus i (j + 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact c.xMinus_nonneg hc hx0
  · exact (c.xMinus_lt hc hxk).le
  · exact c.xMinus_mono hc hi2
  · exact c.xMinus_mono hc hi3
  · exact c.yMinus_mono hc hi3 hj2
  · exact c.yMinus_mono hc hi2 hj3
  · refine le_of_le_of_eq (intCast_ediv_le _ hB1) ?_
    unfold xMinus; push_cast; ring
  · refine lt_of_eq_of_lt ?_ (lt_intCast_ediv_add_one _ hB1)
    unfold xMinus; push_cast; ring
  · refine le_of_le_of_eq (intCast_ediv_le _ hB2) ?_
    unfold yMinus; push_cast; ring
  · refine lt_of_eq_of_lt ?_ (lt_intCast_ediv_add_one _ hB2)
    unfold yMinus; push_cast; ring
  · exact c.xMinus_lt hc hi4
  · intro h1 h2
    refine ⟨c.xMinus_pos hc ?_, c.xMinus_lt hc hxk⟩
    by_contra hx
    rw [not_lt] at hx
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h4 := c.yMinus_lt hc (show x < (i : ℝ) + 1 by linarith) hj2
    linarith

/-- The bound in grid coordinates, with the entry of the cell of the point. -/
theorem grid_bound (c : Cert) (hc : c.Good) {G : ℕ → ℝ → ℝ → ℕ} (hG : c.GridSystem G) (n : ℕ) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ c.kt → 0 ≤ y → y ≤ c.kz →
      (G n x y : ℝ) ≤ c.entry (cellIdx c.kt x) (cellIdx c.kz y) * (c.rho : ℝ) ^ n := by
  induction n with
  | zero =>
    intro x y _ _ _ _
    have h1 := hG.zero_le x y
    have h2 := hc.entry_pos _ (cellIdx_lt hc.kt_pos x) _ (cellIdx_lt hc.kz_pos y)
    rw [pow_zero, mul_one]
    exact_mod_cast le_trans h1 h2
  | succ n ih =>
    intro x y hx0 hxk hy0 hyk
    have hp := c.plus_bound hc hG n ih hx0 hxk hy0 hyk
    have hm := c.minus_bound hc hG n ih hx0 hxk hy0 hyk
    have hi := hc.ineq _ (cellIdx_lt hc.kt_pos x) _ (cellIdx_lt hc.kz_pos y)
    have hd : (0 : ℝ) < c.rhoDen := by exact_mod_cast hc.rhoDen_pos
    generalize cellIdx c.kt x = i at hp hm hi ⊢
    generalize cellIdx c.kz y = j at hp hm hi ⊢
    have hi' : (c.rhoDen : ℝ) * ((c.maxPlus i j : ℝ) + c.maxMinus i j) ≤
        c.rhoNum * c.entry i j := by exact_mod_cast hi
    have hρ : (c.maxPlus i j : ℝ) + c.maxMinus i j ≤ c.rho * c.entry i j := by
      rw [cast_rho, div_mul_eq_mul_div, le_div_iff₀ hd]
      linarith
    rw [hG.succ, Nat.cast_add]
    calc (G n (c.xPlus x) (c.yPlus x y) : ℝ) + G n (c.xMinus x) (c.yMinus x y)
        ≤ c.maxPlus i j * (c.rho : ℝ) ^ n + c.maxMinus i j * (c.rho : ℝ) ^ n :=
          add_le_add hp hm
      _ = ((c.maxPlus i j : ℝ) + c.maxMinus i j) * (c.rho : ℝ) ^ n := by ring
      _ ≤ (c.rho * c.entry i j) * (c.rho : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hρ (pow_nonneg c.rho_nonneg n)
      _ = c.entry i j * (c.rho : ℝ) ^ (n + 1) := by ring

/-- The bound in grid coordinates, with the largest entry of the table. -/
theorem grid_bound_uMax (c : Cert) (hc : c.Good) {G : ℕ → ℝ → ℝ → ℕ} (hG : c.GridSystem G)
    (n : ℕ) {x y : ℝ} (hx0 : 0 ≤ x) (hxk : x ≤ c.kt) :
    (G n x y : ℝ) ≤ c.uMax * (c.rho : ℝ) ^ n := by
  have hρ : 0 ≤ (c.rho : ℝ) ^ n := pow_nonneg c.rho_nonneg n
  by_cases hy : y < 0 ∨ (c.kz : ℝ) < y
  · rw [hG.out n x y hx0 hxk hy, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hρ
  · rw [not_or, not_lt, not_lt] at hy
    refine le_trans (c.grid_bound hc hG n x y hx0 hxk hy.1 hy.2) ?_
    apply mul_le_mul_of_nonneg_right _ hρ
    exact_mod_cast c.entry_le_uMax _ _

/-- A count that obeys the rules of `SliceSystem` obeys the rules of `GridSystem` in grid
coordinates. -/
theorem gridSystem_of_sliceSystem (c : Cert) (hc : c.Good) {N : ℕ → ℝ → ℝ → ℕ}
    (hN : SliceSystem (c.a : ℝ) N) :
    c.GridSystem fun n x y =>
      N n ((c.tiltMax : ℝ) * (2 * x / c.kt - 1)) ((c.zMax : ℝ) * (2 * y / c.kz - 1)) := by
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  have hT := hc.cast_tiltMax
  have hZ := hc.cast_zMax
  have hZ' := c.cast_zMax
  have hTpos := hc.tiltMax_pos
  have hZpos := hc.zMax_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x y
    show N (n + 1) _ _ = N n _ _ + N n _ _
    rw [hN.succ]
    simp only [cast_a, hT, hZ, xPlus, yPlus, xMinus, yMinus]
    rw [alg_plus_t hp hq hD hkt, alg_plus_z hp hq hD hE hkt hkz, alg_minus_t hp hq hD hkt,
      alg_minus_z hp hq hD hE hkt hkz]
  · intro x y
    exact hN.zero_le _ _
  · intro n x y hx0 hxk hy
    show N n _ _ = 0
    apply hN.eq_zero
    have h1 : |(c.tiltMax : ℝ) * (2 * x / c.kt - 1)| ≤ c.tiltMax := by
      have h3 : 0 ≤ 2 * x / c.kt := div_nonneg (by linarith) hkt.le
      have h4 : 2 * x / c.kt ≤ 2 := by rw [div_le_iff₀ hkt]; linarith
      exact abs_scale_le hTpos.le (by linarith) (by linarith)
    have h2 : (c.zMax : ℝ) < |(c.zMax : ℝ) * (2 * y / c.kz - 1)| := by
      rw [abs_mul, abs_of_pos hZpos]
      apply lt_mul_of_one_lt_right hZpos
      rcases hy with hy | hy
      · have h3 : 2 * y / c.kz < 0 := div_neg_of_neg_of_pos (by linarith) hkz
        rw [lt_abs]; right; linarith
      · have h3 : 2 < 2 * y / c.kz := by rw [lt_div_iff₀ hkz]; linarith
        rw [lt_abs]; left; linarith
    linarith
  · intro n x y hx0 hxk hy
    show N n _ _ = 0
    apply hN.eq_zero
    have h1 : |(c.tiltMax : ℝ) * (2 * x / c.kt - 1)| < c.tiltMax := by
      have h3 : 0 < 2 * x / c.kt := div_pos (by linarith) hkt
      have h4 : 2 * x / c.kt < 2 := by rw [div_lt_iff₀ hkt]; linarith
      exact abs_scale_lt hTpos (by linarith) (by linarith)
    have h2 : (c.zMax : ℝ) ≤ |(c.zMax : ℝ) * (2 * y / c.kz - 1)| := by
      have h3 : 2 ≤ 2 * y / c.kz := by rw [le_div_iff₀ hkz]; linarith
      have h4 : (c.zMax : ℝ) * 1 ≤ (c.zMax : ℝ) * (2 * y / c.kz - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hZpos.le
      have h5 := le_abs_self ((c.zMax : ℝ) * (2 * y / c.kz - 1))
      linarith
    linarith

/-- A table that passes the checker bounds the count at every level. -/
theorem sound (c : Cert) (h : c.check = true) {N : ℕ → ℝ → ℝ → ℕ}
    (hN : SliceSystem (c.a : ℝ) N) (n : ℕ) (t z : ℝ) (ht : |t| ≤ (c.tiltMax : ℝ)) :
    (N n t z : ℝ) ≤ c.uMax * (c.rho : ℝ) ^ n := by
  have hc := c.good_of_check h
  have hG := c.gridSystem_of_sliceSystem hc hN
  obtain ⟨hp, hq, hD, hE, hkt, hkz⟩ := hc.reals
  have hTpos := hc.tiltMax_pos
  have hZpos := hc.zMax_pos
  have hT0 := hTpos.ne'
  have hZ0 := hZpos.ne'
  have hkt0 := hkt.ne'
  have hkz0 := hkz.ne'
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  have hx0 : 0 ≤ (t + c.tiltMax) * c.kt / (2 * c.tiltMax) :=
    div_nonneg (mul_nonneg (by linarith) hkt.le) (by linarith)
  have hxk : (t + c.tiltMax) * c.kt / (2 * c.tiltMax) ≤ c.kt := by
    rw [div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_right (show t + c.tiltMax ≤ 2 * c.tiltMax by linarith) hkt.le
    linarith
  have key := c.grid_bound_uMax hc hG n (y := (z + c.zMax) * c.kz / (2 * c.zMax)) hx0 hxk
  have e1 : (c.tiltMax : ℝ) * (2 * ((t + c.tiltMax) * c.kt / (2 * c.tiltMax)) / c.kt - 1) = t := by
    field_simp
    ring
  have e2 : (c.zMax : ℝ) * (2 * ((z + c.zMax) * c.kz / (2 * c.zMax)) / c.kz - 1) = z := by
    field_simp
    ring
  simp only [e1, e2] at key
  exact key

/-- A table that passes the checker has a ratio between 1/2 and 1 and a rate of at least 1. -/
theorem check_facts (c : Cert) (h : c.check = true) :
    (1 : ℚ) / 2 < c.a ∧ c.a < 1 ∧ 1 ≤ c.rho := by
  have hc := c.good_of_check h
  have hq : (0 : ℚ) < c.q := by exact_mod_cast hc.q_pos
  have h1 : (c.q : ℚ) < 2 * c.p := by exact_mod_cast hc.q_lt
  have h2 : (c.p : ℚ) < c.q := by exact_mod_cast hc.p_lt
  have hd : (0 : ℚ) < c.rhoDen := by exact_mod_cast hc.rhoDen_pos
  have h3 : (c.rhoDen : ℚ) ≤ c.rhoNum := by exact_mod_cast hc.rho_ge
  refine ⟨?_, ?_, ?_⟩
  · unfold a; rw [lt_div_iff₀ hq]; linarith
  · unfold a; rw [div_lt_one hq]; exact h2
  · unfold rho; rw [one_le_div hd]; exact h3

end Cert

/-- Read whole numbers, separated by single spaces, from a string. A piece that is not a whole
number in decimal digits is left out. -/
def parseNats (s : String) : Array ℕ :=
  ((s.splitOn " ").filterMap String.toNat?).toArray

end Fractals
