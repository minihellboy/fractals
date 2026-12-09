/-
A carpet with two columns and three rows.

The carpet is the set fixed by the three maps

  T₁ (x, y) = (x / 2, y / 3),
  T₂ (x, y) = (x / 2, y / 3 + 2 / 3),
  T₃ (x, y) = (x / 2 + 1 / 2, y / 3).

It is defined here as the intersection of the levels of the construction: the level `0` is the
unit square, and the level `n + 1` is the union of the images of the level `n` under the three
maps.

This file proves:

* the carpet is compact, and it is the union of its images under the three maps;
* the carpet is self-embeddable (Käenmäki and Rutar, arXiv:2309.11971);
* its covering numbers are at least `c * r ^ (-s)` with `s = 1 + logb 3 (3 / 2) > 1`;
* at the corner `(1, 0)` the pointwise Assouad spectrum is `1` for all `θ ≥ logb 3 2`;
* the carpet is not uniformly self-embeddable.

So the lower bound of `Floor.lean` fails without uniformity.
-/
import Fractals.Pointwise.Generic
import Fractals.Pointwise.Dimensions

open Set Filter Topology Metric

namespace Fractals.Pointwise

/-- The three digits (column, row) of the carpet. -/
def carpetDigits : Finset (ℕ × ℕ) := {(0, 0), (0, 2), (1, 0)}

/-- The map of the digit `e = (i, j)`: it sends `(x, y)` to `((x + i) / 2, (y + j) / 3)`. -/
noncomputable def carpetMap (e : ℕ × ℕ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(p 0 + (e.1 : ℝ)) / 2, (p 1 + (e.2 : ℝ)) / 3]

/-- One step of the construction: the union of the images of `S` under the three maps. -/
def carpetStep (S : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  ⋃ e ∈ carpetDigits, carpetMap e '' S

/-- The levels of the construction. The level `0` is the unit square. The level `n + 1` is the
union of the images of the level `n` under the three maps. -/
def carpetLevel : ℕ → Set (Fin 2 → ℝ)
  | 0 => Icc 0 1
  | n + 1 => carpetStep (carpetLevel n)

/-- The carpet with two columns and three rows and the digits `(0,0)`, `(0,2)`, `(1,0)`: the
intersection of all levels of the construction. -/
def carpet : Set (Fin 2 → ℝ) := ⋂ n, carpetLevel n

/-- The corner point `(1, 0)`. -/
def carpetCorner : Fin 2 → ℝ := ![1, 0]

/-! ### Helper lemmas

The helper lemmas are in the namespace `Carpet`, so that their names do not meet the names in
other files. -/

namespace Carpet

section Plane

theorem vec_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl

theorem vec_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

/-- Two points of the plane with the same coordinates are equal. -/
theorem vec_ext {p q : Fin 2 → ℝ} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- Each coordinate difference is at most the distance. -/
theorem abs_sub_le_dist (p q : Fin 2 → ℝ) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  rw [← Real.dist_eq]
  exact dist_le_pi_dist p q i

/-- The distance is at most a bound for the two coordinate differences. -/
theorem dist_le_of_abs {p q : Fin 2 → ℝ} {c : ℝ} (h0 : |p 0 - q 0| ≤ c)
    (h1 : |p 1 - q 1| ≤ c) : dist p q ≤ c := by
  rw [dist_pi_le_iff ((abs_nonneg _).trans h0), Fin.forall_fin_two]
  exact ⟨by rwa [Real.dist_eq], by rwa [Real.dist_eq]⟩

/-- The unit square in coordinates. -/
theorem mem_square {p : Fin 2 → ℝ} :
    p ∈ Icc (0 : Fin 2 → ℝ) 1 ↔ (0 ≤ p 0 ∧ 0 ≤ p 1) ∧ (p 0 ≤ 1 ∧ p 1 ≤ 1) := by
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply, Pi.one_apply]

/-- Two points of the unit square have distance at most `1`. -/
theorem dist_le_one_of_mem_square {p q : Fin 2 → ℝ} (hp : p ∈ Icc (0 : Fin 2 → ℝ) 1)
    (hq : q ∈ Icc (0 : Fin 2 → ℝ) 1) : dist p q ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_square.mp hp
  obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := mem_square.mp hq
  refine dist_le_of_abs ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith

/-- Two different natural numbers have distance at least `1`. -/
theorem one_le_abs_natCast_sub {a b : ℕ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [le_abs]
    right
    linarith
  · have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [le_abs]
    left
    linarith

/-- A family of points of `E` with mutual distances greater than `2 * r` gives a lower bound for
the covering number of `E`. -/
theorem card_le_covNum_of_separated {X : Type*} [PseudoMetricSpace X] {E : Set X} {r : ℝ}
    (hr : 0 ≤ r) {ι : Type*} [Fintype ι] (g : ι → X) (hg : ∀ i, g i ∈ E)
    (hsep : ∀ i j, i ≠ j → 2 * r < dist (g i) (g j)) {n : ℕ} (hcov : CoveredBy E r n) :
    Fintype.card ι ≤ covNum E r := by
  classical
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have h := hsep i j hne
    rw [hij, dist_self] at h
    linarith
  rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hinj]
  refine le_covNum hcov fun F hF => card_le_of_separated (r := r) ?_ ?_ hF
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact hg i
  · intro p hp q hq hpq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    exact hsep i j fun h => hpq (by rw [h])

/-- A set in a strip of length `L` and half-width `ρ` is covered by `⌊L / (2 * ρ)⌋₊ + 1` balls of
radius `ρ`. The centres are on the middle line of the strip. -/
theorem coveredBy_strip {E : Set (Fin 2 → ℝ)} {a L ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ p ∈ E, a ≤ p 0 ∧ p 0 ≤ a + L ∧ |p 1| ≤ ρ) :
    CoveredBy E ρ (⌊L / (2 * ρ)⌋₊ + 1) := by
  classical
  refine ⟨(Finset.range (⌊L / (2 * ρ)⌋₊ + 1)).image
    (fun i : ℕ => (![a + (2 * (i : ℝ) + 1) * ρ, 0] : Fin 2 → ℝ)), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hE p hp
    have h0 : 0 ≤ (p 0 - a) / (2 * ρ) := div_nonneg (by linarith) (by linarith)
    refine mem_iUnion₂.mpr
      ⟨![a + (2 * (⌊(p 0 - a) / (2 * ρ)⌋₊ : ℝ) + 1) * ρ, 0], ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨⌊(p 0 - a) / (2 * ρ)⌋₊, ?_, rfl⟩
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    · have hf1 : (⌊(p 0 - a) / (2 * ρ)⌋₊ : ℝ) ≤ (p 0 - a) / (2 * ρ) := Nat.floor_le h0
      have hf2 : (p 0 - a) / (2 * ρ) < ⌊(p 0 - a) / (2 * ρ)⌋₊ + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ (by linarith)] at hf1
      rw [div_lt_iff₀ (by linarith)] at hf2
      rw [mem_closedBall]
      refine dist_le_of_abs ?_ ?_
      · rw [vec_zero, abs_le]
        constructor <;> nlinarith
      · rw [vec_one, sub_zero]
        exact h3

end Plane

section Levels

theorem mem_carpetDigits {e : ℕ × ℕ} :
    e ∈ carpetDigits ↔ e = (0, 0) ∨ e = (0, 2) ∨ e = (1, 0) := by
  simp [carpetDigits]

theorem carpetMap_zero (e : ℕ × ℕ) (p : Fin 2 → ℝ) :
    carpetMap e p 0 = (p 0 + (e.1 : ℝ)) / 2 := rfl

theorem carpetMap_one (e : ℕ × ℕ) (p : Fin 2 → ℝ) :
    carpetMap e p 1 = (p 1 + (e.2 : ℝ)) / 3 := rfl

theorem carpetCorner_zero : carpetCorner 0 = 1 := rfl

theorem carpetCorner_one : carpetCorner 1 = 0 := rfl

theorem continuous_carpetMap (e : ℕ × ℕ) : Continuous (carpetMap e) := by
  refine continuous_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show Continuous fun p : Fin 2 → ℝ => (p 0 + (e.1 : ℝ)) / 2
    exact ((continuous_apply 0).add continuous_const).div_const 2
  · show Continuous fun p : Fin 2 → ℝ => (p 1 + (e.2 : ℝ)) / 3
    exact ((continuous_apply 1).add continuous_const).div_const 3

/-- Each of the three maps is injective. -/
theorem carpetMap_injective (e : ℕ × ℕ) : Function.Injective (carpetMap e) := by
  intro q q' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [carpetMap_zero, carpetMap_zero] at h0
  rw [carpetMap_one, carpetMap_one] at h1
  exact vec_ext (by linarith) (by linarith)

theorem mem_carpetStep {S : Set (Fin 2 → ℝ)} {p : Fin 2 → ℝ} :
    p ∈ carpetStep S ↔ ∃ e ∈ carpetDigits, ∃ q ∈ S, carpetMap e q = p := by
  simp only [carpetStep, mem_iUnion, mem_image, exists_prop]

theorem carpetLevel_zero : carpetLevel 0 = Icc 0 1 := rfl

theorem carpetLevel_succ (n : ℕ) : carpetLevel (n + 1) = carpetStep (carpetLevel n) := rfl

/-- Each of the three maps sends the unit square into the unit square. -/
theorem carpetMap_mem_square {e : ℕ × ℕ} (he : e ∈ carpetDigits) {p : Fin 2 → ℝ}
    (hp : p ∈ Icc (0 : Fin 2 → ℝ) 1) : carpetMap e p ∈ Icc (0 : Fin 2 → ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_square.mp hp
  rw [mem_square, carpetMap_zero, carpetMap_one]
  rcases mem_carpetDigits.mp he with rfl | rfl | rfl <;> push_cast <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem carpetStep_mono {S S' : Set (Fin 2 → ℝ)} (h : S ⊆ S') : carpetStep S ⊆ carpetStep S' := by
  intro p hp
  obtain ⟨e, he, q, hq, rfl⟩ := mem_carpetStep.mp hp
  exact mem_carpetStep.mpr ⟨e, he, q, h hq, rfl⟩

theorem carpetLevel_succ_subset (n : ℕ) : carpetLevel (n + 1) ⊆ carpetLevel n := by
  induction n with
  | zero =>
    intro p hp
    rw [carpetLevel_succ] at hp
    obtain ⟨e, he, q, hq, rfl⟩ := mem_carpetStep.mp hp
    exact carpetMap_mem_square he hq
  | succ n ih =>
    rw [carpetLevel_succ, carpetLevel_succ n]
    exact carpetStep_mono ih

/-- The levels decrease. -/
theorem carpetLevel_anti : Antitone carpetLevel := antitone_nat_of_succ_le carpetLevel_succ_subset

theorem carpetLevel_subset_square (n : ℕ) : carpetLevel n ⊆ Icc (0 : Fin 2 → ℝ) 1 :=
  carpetLevel_anti (Nat.zero_le n)

theorem carpet_subset_level (n : ℕ) : carpet ⊆ carpetLevel n := iInter_subset _ n

/-- The carpet is in the unit square. -/
theorem carpet_subset_square : carpet ⊆ Icc (0 : Fin 2 → ℝ) 1 := carpet_subset_level 0

/-- Each of the three maps sends the carpet into the carpet. -/
theorem carpetMap_mem_carpet {e : ℕ × ℕ} (he : e ∈ carpetDigits) {p : Fin 2 → ℝ}
    (hp : p ∈ carpet) : carpetMap e p ∈ carpet := by
  refine mem_iInter.mpr fun n => ?_
  cases n with
  | zero => exact carpetMap_mem_square he (carpet_subset_square hp)
  | succ n =>
    rw [carpetLevel_succ]
    exact mem_carpetStep.mpr ⟨e, he, p, carpet_subset_level n hp, rfl⟩

/-- A point of the unit square that one of the three maps fixes is in the carpet. -/
theorem mem_carpet_of_fixed {e : ℕ × ℕ} (he : e ∈ carpetDigits) {p : Fin 2 → ℝ}
    (hp : p ∈ Icc (0 : Fin 2 → ℝ) 1) (hfix : carpetMap e p = p) : p ∈ carpet := by
  refine mem_iInter.mpr fun n => ?_
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [carpetLevel_succ]
    exact mem_carpetStep.mpr ⟨e, he, p, ih, hfix⟩

/-- The point `(0, 0)` is in the carpet. -/
theorem zero_mem_carpet : (![0, 0] : Fin 2 → ℝ) ∈ carpet := by
  refine mem_carpet_of_fixed (e := (0, 0)) (by simp [carpetDigits]) (mem_square.mpr ?_)
    (vec_ext ?_ ?_)
  · simp
  · rw [carpetMap_zero, vec_zero]
    norm_num
  · rw [carpetMap_one, vec_one]
    norm_num

/-- The corner `(1, 0)` is in the carpet. -/
theorem corner_mem_carpet : carpetCorner ∈ carpet := by
  refine mem_carpet_of_fixed (e := (1, 0)) (by simp [carpetDigits]) (mem_square.mpr ?_)
    (vec_ext ?_ ?_)
  · simp [carpetCorner]
  · rw [carpetMap_zero, carpetCorner_zero]
    norm_num
  · rw [carpetMap_one, carpetCorner_one]
    norm_num

theorem isCompact_carpetLevel (n : ℕ) : IsCompact (carpetLevel n) := by
  induction n with
  | zero => exact isCompact_Icc
  | succ n ih =>
    rw [carpetLevel_succ]
    exact carpetDigits.isCompact_biUnion fun e _ => ih.image (continuous_carpetMap e)

/-- The points `(q / 2 ^ n, 0)` of the lower edge are in the carpet. -/
theorem dyadic_mem_carpet :
    ∀ n q : ℕ, q ≤ 2 ^ n → (![(q : ℝ) / 2 ^ n, 0] : Fin 2 → ℝ) ∈ carpet := by
  intro n
  induction n with
  | zero =>
    intro q hq
    rw [pow_zero] at hq
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hq' with rfl | rfl
    · have e : (![((0 : ℕ) : ℝ) / 2 ^ 0, 0] : Fin 2 → ℝ) = ![0, 0] := by simp
      rw [e]
      exact zero_mem_carpet
    · have e : (![((1 : ℕ) : ℝ) / 2 ^ 0, 0] : Fin 2 → ℝ) = carpetCorner := by
        simp [carpetCorner]
      rw [e]
      exact corner_mem_carpet
  | succ n ih =>
    intro q hq
    rw [pow_succ] at hq
    by_cases h : q ≤ 2 ^ n
    · have e : (![(q : ℝ) / 2 ^ (n + 1), 0] : Fin 2 → ℝ) =
          carpetMap (0, 0) ![(q : ℝ) / 2 ^ n, 0] := by
        refine vec_ext ?_ ?_
        · rw [carpetMap_zero, vec_zero, vec_zero, pow_succ]
          push_cast
          field_simp
          ring
        · rw [carpetMap_one, vec_one, vec_one]
          norm_num
      rw [e]
      exact carpetMap_mem_carpet (by simp [carpetDigits]) (ih q h)
    · have hq' : q - 2 ^ n ≤ 2 ^ n := by omega
      have hle : 2 ^ n ≤ q := by omega
      have e : (![(q : ℝ) / 2 ^ (n + 1), 0] : Fin 2 → ℝ) =
          carpetMap (1, 0) ![((q - 2 ^ n : ℕ) : ℝ) / 2 ^ n, 0] := by
        refine vec_ext ?_ ?_
        · rw [carpetMap_zero, vec_zero, vec_zero, pow_succ, Nat.cast_sub hle]
          push_cast
          field_simp
          ring
        · rw [carpetMap_one, vec_one, vec_one]
          norm_num
      rw [e]
      exact carpetMap_mem_carpet (by simp [carpetDigits]) (ih _ hq')

end Levels

section SelfEmbedding

/-- For each point `z` of the level `k` there is a composition `f` of `k` of the three maps such
that `z` is the image of a point of the unit square. The map `f` divides the first coordinate
differences by `2 ^ k` and the second coordinate differences by `3 ^ k`. -/
theorem exists_wordMap (k : ℕ) : ∀ z ∈ carpetLevel k, ∃ f : (Fin 2 → ℝ) → Fin 2 → ℝ,
    (∀ n, ∀ p ∈ carpetLevel n, f p ∈ carpetLevel (n + k)) ∧
    (∀ p q, f p 0 - f q 0 = (p 0 - q 0) / 2 ^ k ∧ f p 1 - f q 1 = (p 1 - q 1) / 3 ^ k) ∧
    ∃ q ∈ Icc (0 : Fin 2 → ℝ) 1, f q = z := by
  induction k with
  | zero =>
    intro z hz
    exact ⟨id, fun n p hp => hp, fun p q => by simp, z, hz, rfl⟩
  | succ k ih =>
    intro z hz
    rw [carpetLevel_succ] at hz
    obtain ⟨e, he, z', hz', rfl⟩ := mem_carpetStep.mp hz
    obtain ⟨f, hf1, hf2, q, hq, hfq⟩ := ih z' hz'
    have hmaps : ∀ n, ∀ p ∈ carpetLevel n, carpetMap e (f p) ∈ carpetLevel (n + (k + 1)) := by
      intro n p hp
      show carpetMap e (f p) ∈ carpetLevel (n + k + 1)
      rw [carpetLevel_succ]
      exact mem_carpetStep.mpr ⟨e, he, f p, hf1 n p hp, rfl⟩
    have hdiff : ∀ p p', carpetMap e (f p) 0 - carpetMap e (f p') 0 = (p 0 - p' 0) / 2 ^ (k + 1) ∧
        carpetMap e (f p) 1 - carpetMap e (f p') 1 = (p 1 - p' 1) / 3 ^ (k + 1) := by
      intro p p'
      obtain ⟨h0, h1⟩ := hf2 p p'
      constructor
      · rw [carpetMap_zero, carpetMap_zero, pow_succ, ← div_div, ← h0]
        ring
      · rw [carpetMap_one, carpetMap_one, pow_succ, ← div_div, ← h1]
        ring
    exact ⟨fun p => carpetMap e (f p), hmaps, hdiff, q, hq, congrArg (carpetMap e) hfq⟩

/-- A map that divides the coordinate differences by `2 ^ k` and `3 ^ k` divides distances by at
least `2 ^ k`. -/
theorem dist_le_of_diff {f : (Fin 2 → ℝ) → Fin 2 → ℝ} {k : ℕ}
    (hf : ∀ p q, f p 0 - f q 0 = (p 0 - q 0) / 2 ^ k ∧ f p 1 - f q 1 = (p 1 - q 1) / 3 ^ k)
    (p q : Fin 2 → ℝ) : dist (f p) (f q) ≤ dist p q / 2 ^ k := by
  obtain ⟨h0, h1⟩ := hf p q
  have h23 : (2 : ℝ) ^ k ≤ 3 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  refine dist_le_of_abs ?_ ?_
  · rw [h0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
    exact div_le_div_of_nonneg_right (abs_sub_le_dist p q 0) (by positivity)
  · rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ k)]
    exact (div_le_div_of_nonneg_right (abs_sub_le_dist p q 1) (by positivity)).trans
      (div_le_div_of_nonneg_left dist_nonneg (by positivity) h23)

/-- A map that divides the coordinate differences by `2 ^ k` and `3 ^ k` divides distances by at
most `3 ^ k`. -/
theorem le_dist_of_diff {f : (Fin 2 → ℝ) → Fin 2 → ℝ} {k : ℕ}
    (hf : ∀ p q, f p 0 - f q 0 = (p 0 - q 0) / 2 ^ k ∧ f p 1 - f q 1 = (p 1 - q 1) / 3 ^ k)
    (p q : Fin 2 → ℝ) : dist p q / 3 ^ k ≤ dist (f p) (f q) := by
  obtain ⟨h0, h1⟩ := hf p q
  have h23 : (2 : ℝ) ^ k ≤ 3 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  rw [div_le_iff₀ (by positivity)]
  refine dist_le_of_abs ?_ ?_
  · have h := abs_sub_le_dist (f p) (f q) 0
    rw [h0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k),
      div_le_iff₀ (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_left h23 dist_nonneg)
  · have h := abs_sub_le_dist (f p) (f q) 1
    rwa [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ k),
      div_le_iff₀ (by positivity)] at h

/-- The carpet is self-embeddable, in the unfolded form. The bound `r ≤ diam` is not necessary,
and the distance bounds hold for all points of the plane. -/
theorem carpet_selfEmbeddable_aux (z : Fin 2 → ℝ) (hz : z ∈ carpet) (r : ℝ) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ ∃ f : (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ p ∈ carpet, f p ∈ carpet ∩ closedBall z r) ∧
      ∀ p q, a * r * dist p q ≤ dist (f p) (f q) ∧ dist (f p) (f q) ≤ a⁻¹ * r * dist p q := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨f, hf1, hf2, q₀, hq₀, rfl⟩ := exists_wordMap k z (carpet_subset_level k hz)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h3k : (0 : ℝ) < 3 ^ k := by positivity
  have hkr : 1 / (2 : ℝ) ^ k ≤ r := by
    rw [← one_div_pow]
    exact hk.le
  have ha0 : 0 < min ((3 ^ k * r)⁻¹) (r * 2 ^ k) := lt_min (by positivity) (by positivity)
  have ha1 : min ((3 ^ k * r)⁻¹) (r * 2 ^ k) * r ≤ 1 / 3 ^ k := by
    calc min ((3 ^ k * r)⁻¹) (r * 2 ^ k) * r ≤ (3 ^ k * r)⁻¹ * r :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
      _ = 1 / 3 ^ k := by field_simp
  have ha2 : 1 / 2 ^ k ≤ (min ((3 ^ k * r)⁻¹) (r * 2 ^ k))⁻¹ * r := by
    have h' : (r * 2 ^ k)⁻¹ ≤ (min ((3 ^ k * r)⁻¹) (r * 2 ^ k))⁻¹ :=
      inv_anti₀ ha0 (min_le_right _ _)
    calc 1 / 2 ^ k = (r * 2 ^ k)⁻¹ * r := by field_simp
      _ ≤ (min ((3 ^ k * r)⁻¹) (r * 2 ^ k))⁻¹ * r := mul_le_mul_of_nonneg_right h' hr.le
  refine ⟨min ((3 ^ k * r)⁻¹) (r * 2 ^ k), ha0, f, fun p hp => ⟨?_, ?_⟩, fun p q => ⟨?_, ?_⟩⟩
  · refine mem_iInter.mpr fun n => ?_
    exact carpetLevel_anti (Nat.le_add_right n k) (hf1 n p (carpet_subset_level n hp))
  · rw [mem_closedBall]
    calc dist (f p) (f q₀) ≤ dist p q₀ / 2 ^ k := dist_le_of_diff hf2 p q₀
      _ ≤ 1 / 2 ^ k := div_le_div_of_nonneg_right
          (dist_le_one_of_mem_square (carpet_subset_square hp) hq₀) h2k.le
      _ ≤ r := hkr
  · calc min ((3 ^ k * r)⁻¹) (r * 2 ^ k) * r * dist p q ≤ 1 / 3 ^ k * dist p q :=
          mul_le_mul_of_nonneg_right ha1 dist_nonneg
      _ = dist p q / 3 ^ k := by ring
      _ ≤ dist (f p) (f q) := le_dist_of_diff hf2 p q
  · calc dist (f p) (f q) ≤ dist p q / 2 ^ k := dist_le_of_diff hf2 p q
      _ = 1 / 2 ^ k * dist p q := by ring
      _ ≤ (min ((3 ^ k * r)⁻¹) (r * 2 ^ k))⁻¹ * r * dist p q :=
          mul_le_mul_of_nonneg_right ha2 dist_nonneg

end SelfEmbedding

section ManyPoints

/-- The images of two points under two different maps of the carpet are far from each other in
the first coordinate or in the second coordinate. -/
theorem carpetMap_separated {e e' : ℕ × ℕ} (he : e ∈ carpetDigits) (he' : e' ∈ carpetDigits)
    (hne : e ≠ e') {p p' : Fin 2 → ℝ} (hp : p ∈ Icc (0 : Fin 2 → ℝ) 1)
    (hp' : p' ∈ Icc (0 : Fin 2 → ℝ) 1) {α : ℝ} (hα : p 0 ≤ 1 - α) (hα' : p' 0 ≤ 1 - α) :
    α / 2 ≤ |carpetMap e p 0 - carpetMap e' p' 0| ∨
      1 / 3 ≤ |carpetMap e p 1 - carpetMap e' p' 1| := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_square.mp hp
  obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := mem_square.mp hp'
  rw [carpetMap_zero, carpetMap_zero, carpetMap_one, carpetMap_one]
  rcases mem_carpetDigits.mp he with rfl | rfl | rfl <;>
    rcases mem_carpetDigits.mp he' with rfl | rfl | rfl
  · exact absurd rfl hne
  · right
    push_cast
    rw [le_abs]
    right
    linarith
  · left
    push_cast
    rw [le_abs]
    right
    linarith
  · right
    push_cast
    rw [le_abs]
    left
    linarith
  · exact absurd rfl hne
  · left
    push_cast
    rw [le_abs]
    right
    linarith
  · left
    push_cast
    rw [le_abs]
    left
    linarith
  · left
    push_cast
    rw [le_abs]
    left
    linarith
  · exact absurd rfl hne

/-- A family of `3 ^ n * 2 ^ l` points of the carpet. Two different points of the family differ
by at least `1 / 2 ^ (l + n)` in the first coordinate or by at least `1 / 3 ^ n` in the second
coordinate. -/
theorem exists_separated_family (l n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Fin 2 → ℝ), Fintype.card ι = 3 ^ n * 2 ^ l ∧
      (∀ i, g i ∈ carpet) ∧ (∀ i, g i 0 ≤ 1 - 1 / 2 ^ (l + n)) ∧
      ∀ i j, i ≠ j → 1 / 2 ^ (l + n) ≤ |g i 0 - g j 0| ∨ 1 / 3 ^ n ≤ |g i 1 - g j 1| := by
  induction n with
  | zero =>
    refine ⟨Fin (2 ^ l), inferInstance, fun q => ![((q : ℕ) : ℝ) / 2 ^ l, 0], by simp,
      ?_, ?_, ?_⟩
    · intro q
      exact dyadic_mem_carpet l q q.isLt.le
    · intro q
      have h : ((q : ℕ) : ℝ) + 1 ≤ 2 ^ l := by exact_mod_cast q.isLt
      show ((q : ℕ) : ℝ) / 2 ^ l ≤ 1 - 1 / 2 ^ l
      rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
      exact h
    · intro i j hij
      left
      have h := one_le_abs_natCast_sub (Fin.val_ne_of_ne hij)
      show 1 / 2 ^ l ≤ |((i : ℕ) : ℝ) / 2 ^ l - ((j : ℕ) : ℝ) / 2 ^ l|
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ l)]
      exact div_le_div_of_nonneg_right h (by positivity)
  | succ n ih =>
    obtain ⟨ι, _, g, hcard, hmem, hle, hsep⟩ := ih
    have hα : (1 : ℝ) / 2 ^ (l + (n + 1)) = 1 / 2 ^ (l + n) / 2 := by
      rw [← Nat.add_assoc, pow_succ, div_div]
    have hβ : (1 : ℝ) / 3 ^ (n + 1) = 1 / 3 ^ n / 3 := by rw [pow_succ, div_div]
    have hα1 : (1 : ℝ) / 2 ^ (l + n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have hβ1 : (1 : ℝ) / 3 ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have hsq : ∀ i, g i ∈ Icc (0 : Fin 2 → ℝ) 1 := fun i => carpet_subset_square (hmem i)
    refine ⟨carpetDigits × ι, inferInstance, fun x => carpetMap x.1.1 (g x.2), ?_, ?_, ?_, ?_⟩
    · have h3 : carpetDigits.card = 3 := by decide
      rw [Fintype.card_prod, Fintype.card_coe, hcard, h3]
      ring
    · intro x
      exact carpetMap_mem_carpet x.1.2 (hmem x.2)
    · rintro ⟨⟨e, he⟩, i⟩
      obtain ⟨⟨h1, -⟩, -, -⟩ := mem_square.mp (hsq i)
      have hi := hle i
      show carpetMap e (g i) 0 ≤ 1 - 1 / 2 ^ (l + (n + 1))
      rw [carpetMap_zero, hα]
      rcases mem_carpetDigits.mp he with rfl | rfl | rfl <;> push_cast <;> linarith
    · rintro ⟨⟨e, he⟩, i⟩ ⟨⟨e', he'⟩, j⟩ hxy
      show 1 / 2 ^ (l + (n + 1)) ≤ |carpetMap e (g i) 0 - carpetMap e' (g j) 0| ∨
        1 / 3 ^ (n + 1) ≤ |carpetMap e (g i) 1 - carpetMap e' (g j) 1|
      rw [hα, hβ]
      by_cases hee : e = e'
      · subst hee
        have hij : i ≠ j := fun h => hxy (by rw [h])
        have e0 : carpetMap e (g i) 0 - carpetMap e (g j) 0 = (g i 0 - g j 0) / 2 := by
          rw [carpetMap_zero, carpetMap_zero]
          ring
        have e1 : carpetMap e (g i) 1 - carpetMap e (g j) 1 = (g i 1 - g j 1) / 3 := by
          rw [carpetMap_one, carpetMap_one]
          ring
        rw [e0, e1, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        rcases hsep i j hij with h | h
        · left
          exact div_le_div_of_nonneg_right h (by norm_num)
        · right
          exact div_le_div_of_nonneg_right h (by norm_num)
      · rcases carpetMap_separated he he' hee (hsq i) (hsq j) (hle i) (hle j) with h | h
        · left
          exact h
        · right
          exact le_trans (by linarith) h

/-- The carpet is compact: it is a closed subset of the unit square. -/
theorem isCompact_carpet : IsCompact carpet :=
  (isCompact_carpetLevel 0).of_isClosed_subset
    (isClosed_iInter fun n => (isCompact_carpetLevel n).isClosed) carpet_subset_square

/-- For radii `r` with `2 * r < 1 / 3 ^ n` each cover of the carpet has at least
`(9 / 2) ^ n / 2` balls. -/
theorem carpet_covNum_ge_pow (n : ℕ) {r : ℝ} (hr : 0 < r) (h : 2 * r < 1 / 3 ^ n) :
    (9 / 2 : ℝ) ^ n / 2 ≤ covNum carpet r := by
  obtain ⟨l, hl1, hl2⟩ := exists_nat_pow_near (x := (3 / 2 : ℝ) ^ n) (y := 2)
    (one_le_pow₀ (by norm_num)) (by norm_num)
  obtain ⟨ι, _, g, hcard, hmem, -, hsep⟩ := exists_separated_family l n
  have hdiv : (3 / 2 : ℝ) ^ n = 3 ^ n / 2 ^ n := div_pow 3 2 n
  have hpow : (2 : ℝ) ^ (l + n) ≤ 3 ^ n := by
    rw [hdiv, le_div_iff₀ (by positivity)] at hl1
    rw [pow_add]
    exact hl1
  have h3 : (1 : ℝ) / 3 ^ n ≤ 1 / 2 ^ (l + n) := one_div_le_one_div_of_le (by positivity) hpow
  have hdist : ∀ i j, i ≠ j → 2 * r < dist (g i) (g j) := by
    intro i j hij
    rcases hsep i j hij with h0 | h1
    · exact lt_of_lt_of_le h (h3.trans (h0.trans (abs_sub_le_dist _ _ 0)))
    · exact lt_of_lt_of_le h (h1.trans (abs_sub_le_dist _ _ 1))
  obtain ⟨m, hm⟩ := exists_coveredBy_of_isBounded isCompact_carpet.isBounded hr
  have hcount := card_le_covNum_of_separated hr.le g hmem hdist hm
  rw [hcard] at hcount
  have hcount' : ((3 ^ n * 2 ^ l : ℕ) : ℝ) ≤ covNum carpet r := Nat.cast_le.mpr hcount
  push_cast at hcount'
  have h9 : (9 / 2 : ℝ) ^ n = 3 ^ n * (3 / 2) ^ n := by
    rw [← mul_pow]
    norm_num
  have h2 : (3 / 2 : ℝ) ^ n / 2 ≤ 2 ^ l := by
    rw [pow_succ] at hl2
    linarith
  calc (9 / 2 : ℝ) ^ n / 2 = 3 ^ n * ((3 / 2) ^ n / 2) := by rw [h9]; ring
    _ ≤ 3 ^ n * 2 ^ l := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ covNum carpet r := hcount'

end ManyPoints

section Corner

theorem logb_three_two_pos : 0 < Real.logb 3 2 := Real.logb_pos (by norm_num) (by norm_num)

theorem logb_three_two_lt_one : Real.logb 3 2 < 1 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

/-- Near the right edge the points of the level `j` are near the lower edge. -/
theorem snd_le_of_lt_fst : ∀ (j : ℕ) (p : Fin 2 → ℝ), p ∈ carpetLevel j →
    1 - 1 / 2 ^ j < p 0 → p 1 ≤ 1 / 3 ^ j := by
  intro j
  induction j with
  | zero =>
    intro p hp _
    obtain ⟨-, -, h4⟩ := mem_square.mp hp
    simpa using h4
  | succ j ih =>
    intro p hp hlt
    rw [carpetLevel_succ] at hp
    obtain ⟨e, he, q, hq, rfl⟩ := mem_carpetStep.mp hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_square.mp (carpetLevel_subset_square j hq)
    have e2 : (1 : ℝ) / 2 ^ (j + 1) = 1 / 2 ^ j / 2 := by rw [pow_succ, div_div]
    have e3 : (1 : ℝ) / 3 ^ (j + 1) = 1 / 3 ^ j / 3 := by rw [pow_succ, div_div]
    have h2j : (1 : ℝ) / 2 ^ j ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    rw [carpetMap_zero, e2] at hlt
    rw [carpetMap_one, e3]
    rcases mem_carpetDigits.mp he with rfl | rfl | rfl
    · push_cast at hlt
      linarith
    · push_cast at hlt
      linarith
    · push_cast at hlt ⊢
      have hq1 := ih q hq (by linarith)
      linarith

/-- The part of the carpet in a small ball about the corner has a cover by at most `200 * R / r`
balls of radius `r`. The number `j` says how small the ball is. -/
theorem corner_covNum_le {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) {j : ℕ} (hRj : R < 1 / 2 ^ j)
    (hrj : 1 / 3 ^ j ≤ 9 * r) :
    (covNum (carpet ∩ closedBall carpetCorner R) r : ℝ) ≤ 200 * (R / r) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hstrip : ∀ p ∈ carpet ∩ closedBall carpetCorner R,
      1 - R ≤ p 0 ∧ p 0 ≤ 1 - R + R ∧ |p 1| ≤ 9 * r := by
    rintro p ⟨hp, hpb⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_square.mp (carpet_subset_square hp)
    have hd := (abs_sub_le_dist p carpetCorner 0).trans (mem_closedBall.mp hpb)
    rw [carpetCorner_zero] at hd
    have hlow : 1 - R ≤ p 0 := by linarith [(abs_le.mp hd).1]
    have hp1 := snd_le_of_lt_fst j p (carpet_subset_level j hp) (by linarith)
    refine ⟨hlow, by linarith, ?_⟩
    rw [abs_of_nonneg h2]
    linarith
  have hcov := (coveredBy_strip (by positivity : 0 < 9 * r) hstrip).refine hr
    (by positivity : 0 ≤ 9 * r)
  have hN : (covNum (carpet ∩ closedBall carpetCorner R) r : ℝ) ≤
      ((⌊R / (2 * (9 * r))⌋₊ + 1) * (⌊9 * r / r⌋₊ + 1) ^ 2 : ℕ) := Nat.cast_le.mpr (covNum_le hcov)
  push_cast at hN
  have hA : (⌊R / (2 * (9 * r))⌋₊ : ℝ) ≤ R / (2 * (9 * r)) := Nat.floor_le (by positivity)
  have hB : (⌊9 * r / r⌋₊ : ℝ) ≤ 9 := by
    have e9 : 9 * r / r = 9 := by field_simp
    exact (Nat.floor_le (by positivity : 0 ≤ 9 * r / r)).trans e9.le
  have hq : 1 ≤ R / r := (one_le_div hr).mpr hrR
  have e : R / (2 * (9 * r)) = R / r / 18 := by
    field_simp
    ring
  calc (covNum (carpet ∩ closedBall carpetCorner R) r : ℝ)
      ≤ ((⌊R / (2 * (9 * r))⌋₊ : ℝ) + 1) * ((⌊9 * r / r⌋₊ : ℝ) + 1) ^ 2 := hN
    _ ≤ (R / (2 * (9 * r)) + 1) * (9 + 1) ^ 2 := by gcongr
    _ ≤ 200 * (R / r) := by
      rw [e]
      linarith

/-- The part of the carpet in a ball of radius `R ≤ 1` about the corner has at least
`(R / r) / 8` balls in each cover by balls of radius `r`. The number `n` is such that `2 ^ n` is
about `1 / r`. -/
theorem corner_covNum_ge {R r : ℝ} (hr : 0 < r) (hR0 : 0 < R) (hR1 : R ≤ 1) {n : ℕ}
    (h4 : 4 * 2 ^ n * r ≤ 1) (h8 : 1 ≤ 8 * 2 ^ n * r) :
    1 / 8 * (R / r) ≤ (covNum (carpet ∩ closedBall carpetCorner R) r : ℝ) := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hM1 : (⌊R * 2 ^ n⌋₊ : ℝ) ≤ R * 2 ^ n := Nat.floor_le (by positivity)
  have hM2 : R * 2 ^ n < ⌊R * 2 ^ n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hMn : ⌊R * 2 ^ n⌋₊ ≤ 2 ^ n := by
    have h : (⌊R * 2 ^ n⌋₊ : ℝ) ≤ 2 ^ n := hM1.trans (by nlinarith)
    exact_mod_cast h
  -- The points `(1 - i / 2 ^ n, 0)` with `i ≤ R * 2 ^ n`.
  have hfst : ∀ i : Fin (⌊R * 2 ^ n⌋₊ + 1),
      (((2 ^ n - (i : ℕ) : ℕ) : ℝ)) / 2 ^ n = 1 - ((i : ℕ) : ℝ) / 2 ^ n := by
    intro i
    have hi : (i : ℕ) ≤ 2 ^ n := (Nat.lt_succ_iff.mp i.isLt).trans hMn
    rw [Nat.cast_sub hi]
    push_cast
    field_simp
  have hmem : ∀ i : Fin (⌊R * 2 ^ n⌋₊ + 1),
      (![((2 ^ n - (i : ℕ) : ℕ) : ℝ) / 2 ^ n, 0] : Fin 2 → ℝ) ∈
        carpet ∩ closedBall carpetCorner R := by
    intro i
    refine ⟨dyadic_mem_carpet n _ (Nat.sub_le _ _), mem_closedBall.mpr (dist_le_of_abs ?_ ?_)⟩
    · have hi : ((i : ℕ) : ℝ) ≤ ⌊R * 2 ^ n⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      rw [vec_zero, carpetCorner_zero, hfst,
        show (1 : ℝ) - ((i : ℕ) : ℝ) / 2 ^ n - 1 = -(((i : ℕ) : ℝ) / 2 ^ n) by ring, abs_neg,
        abs_of_nonneg (by positivity), div_le_iff₀ h2n]
      linarith
    · rw [vec_one, carpetCorner_one, sub_zero, abs_zero]
      exact hR0.le
  have hsep : ∀ i j : Fin (⌊R * 2 ^ n⌋₊ + 1), i ≠ j →
      2 * r < dist (![((2 ^ n - (i : ℕ) : ℕ) : ℝ) / 2 ^ n, 0] : Fin 2 → ℝ)
        ![((2 ^ n - (j : ℕ) : ℕ) : ℝ) / 2 ^ n, 0] := by
    intro i j hij
    have h1 := one_le_abs_natCast_sub (Fin.val_ne_of_ne hij)
    have h2 := abs_sub_le_dist (![((2 ^ n - (i : ℕ) : ℕ) : ℝ) / 2 ^ n, 0] : Fin 2 → ℝ)
      ![((2 ^ n - (j : ℕ) : ℕ) : ℝ) / 2 ^ n, 0] 0
    have e : ((2 ^ n - (i : ℕ) : ℕ) : ℝ) / 2 ^ n - ((2 ^ n - (j : ℕ) : ℕ) : ℝ) / 2 ^ n =
        -(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / 2 ^ n := by
      rw [hfst, hfst]
      ring
    rw [vec_zero, vec_zero, e, abs_div, abs_neg, abs_of_pos h2n] at h2
    have h3 : 1 / (2 : ℝ) ^ n ≤ dist (![((2 ^ n - (i : ℕ) : ℕ) : ℝ) / 2 ^ n, 0] : Fin 2 → ℝ)
        ![((2 ^ n - (j : ℕ) : ℕ) : ℝ) / 2 ^ n, 0] :=
      (div_le_div_of_nonneg_right h1 h2n.le).trans h2
    have h5 : 2 * r < 1 / 2 ^ n := by
      rw [lt_div_iff₀ h2n]
      nlinarith
    linarith
  have hcount := card_le_covNum_of_separated hr.le _ hmem hsep
    (inter_closedBall_coveredBy carpet carpetCorner hr hR0.le)
  rw [Fintype.card_fin] at hcount
  have hcount' : ((⌊R * 2 ^ n⌋₊ + 1 : ℕ) : ℝ) ≤ covNum (carpet ∩ closedBall carpetCorner R) r :=
    Nat.cast_le.mpr hcount
  push_cast at hcount'
  have h9 : 1 / 8 * (R / r) ≤ R * 2 ^ n := by
    rw [← mul_div_assoc, div_le_iff₀ hr]
    nlinarith
  linarith

/-- The upper bound for the count at the corner, at the scale `u`. -/
theorem corner_count_le {θ : ℝ} (hθ : θ ∈ Ico (Real.logb 3 2) 1) {u : ℝ} (hu : 1 / θ ≤ u) :
    (covNum (carpet ∩ closedBall carpetCorner ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) ≤
      200 * ((2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u)) ^ (1 : ℝ) := by
  have hθ0 : 0 < θ := logb_three_two_pos.trans_le hθ.1
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hθu : 1 ≤ θ * u := by
    rw [div_le_iff₀ hθ0] at hu
    linarith
  -- A natural number `j` with `j + 1 ≤ θ * u < j + 2`.
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (Nat.floor_pos.mpr hθu)
  have hj1 : (j : ℝ) + 1 ≤ θ * u := by
    have h := Nat.floor_le (by positivity : 0 ≤ θ * u)
    rw [hj] at h
    push_cast at h
    exact h
  have hj2 : θ * u < (j : ℝ) + 2 := by
    have h := Nat.lt_floor_add_one (θ * u)
    rw [hj] at h
    push_cast at h
    linarith
  have hRj : (2 : ℝ) ^ (-(θ * u)) < 1 / 2 ^ j := by
    have e : (1 : ℝ) / 2 ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [e]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h23 : (2 : ℝ) ≤ (3 : ℝ) ^ θ := by
    calc (2 : ℝ) = (3 : ℝ) ^ Real.logb 3 2 :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
      _ ≤ (3 : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ.1
  have h2u : (2 : ℝ) ^ u ≤ 9 * 3 ^ j := by
    calc (2 : ℝ) ^ u ≤ ((3 : ℝ) ^ θ) ^ u := Real.rpow_le_rpow (by norm_num) h23 hu0.le
      _ = (3 : ℝ) ^ (θ * u) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (3 : ℝ) ^ ((j + 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = 9 * 3 ^ j := by
          rw [Real.rpow_natCast]
          ring
  have hrj : 1 / (3 : ℝ) ^ j ≤ 9 * (2 : ℝ) ^ (-u) := by
    rw [Real.rpow_neg (by norm_num), div_le_iff₀ (by positivity)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
    calc (1 : ℝ) = ((2 : ℝ) ^ u)⁻¹ * (2 : ℝ) ^ u := (inv_mul_cancel₀ h2pos.ne').symm
      _ ≤ ((2 : ℝ) ^ u)⁻¹ * (9 * 3 ^ j) := mul_le_mul_of_nonneg_left h2u (by positivity)
      _ = 9 * ((2 : ℝ) ^ u)⁻¹ * 3 ^ j := by ring
  have hrR : (2 : ℝ) ^ (-u) ≤ (2 : ℝ) ^ (-(θ * u)) :=
    Dimensions.two_rpow_neg_le hθ.2.le hu0.le
  rw [Real.rpow_one]
  exact corner_covNum_le (by positivity) hrR hRj hrj

/-- The lower bound for the count at the corner, at the scale `u`. -/
theorem corner_count_ge {θ : ℝ} (hθ0 : 0 < θ) {u : ℝ} (hu : 2 ≤ u) :
    1 / 8 * ((2 : ℝ) ^ (-(θ * u)) / (2 : ℝ) ^ (-u)) ^ (1 : ℝ) ≤
      (covNum (carpet ∩ closedBall carpetCorner ((2 : ℝ) ^ (-(θ * u)))) ((2 : ℝ) ^ (-u)) : ℝ) := by
  have hu0 : 0 < u := by linarith
  -- A natural number `n` with `n + 2 ≤ u < n + 3`.
  have hk : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hk
  have hn1 : (n : ℝ) + 2 ≤ u := by
    have h := Nat.floor_le hu0.le
    rw [hn] at h
    push_cast at h
    exact h
  have hn2 : u < (n : ℝ) + 3 := by
    have h := Nat.lt_floor_add_one u
    rw [hn] at h
    push_cast at h
    linarith
  have hur : (2 : ℝ) ^ u * (2 : ℝ) ^ (-u) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hrpos : (0 : ℝ) < (2 : ℝ) ^ (-u) := by positivity
  have hlo : 4 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ u := by
    calc 4 * (2 : ℝ) ^ n = (2 : ℝ) ^ ((n + 2 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          ring
      _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hhi : (2 : ℝ) ^ u ≤ 8 * (2 : ℝ) ^ n := by
    calc (2 : ℝ) ^ u ≤ (2 : ℝ) ^ ((n + 3 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = 8 * (2 : ℝ) ^ n := by
          rw [Real.rpow_natCast]
          ring
  have h4 : 4 * (2 : ℝ) ^ n * (2 : ℝ) ^ (-u) ≤ 1 := by
    rw [← hur]
    exact mul_le_mul_of_nonneg_right hlo hrpos.le
  have h8 : 1 ≤ 8 * (2 : ℝ) ^ n * (2 : ℝ) ^ (-u) := by
    rw [← hur]
    exact mul_le_mul_of_nonneg_right hhi hrpos.le
  have hR1 : (2 : ℝ) ^ (-(θ * u)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
  rw [Real.rpow_one]
  exact corner_covNum_ge hrpos (by positivity) hR1 h4 h8

end Corner

end Carpet

open Carpet

/-- The carpet is compact. -/
theorem carpet_isCompact : IsCompact carpet := isCompact_carpet

/-- The corner is a point of the carpet. -/
theorem carpetCorner_mem : carpetCorner ∈ carpet := corner_mem_carpet

/-- The carpet is the set fixed by the three maps: it is the union of its images under the three
maps. -/
theorem carpetStep_carpet : carpetStep carpet = carpet := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨e, he, q, hq, rfl⟩ := mem_carpetStep.mp hp
    exact carpetMap_mem_carpet he hq
  · intro p hp
    by_contra hnot
    -- For each digit there is a level without a point that the map of the digit sends to `p`.
    have key : ∀ e ∈ carpetDigits, ∃ n, ∀ q ∈ carpetLevel n, carpetMap e q ≠ p := by
      intro e he
      by_contra hcon
      push Not at hcon
      obtain ⟨q₀, -, hq₀⟩ := hcon 0
      have hq₀mem : q₀ ∈ carpet := by
        refine mem_iInter.mpr fun n => ?_
        obtain ⟨q, hq, hqp⟩ := hcon n
        have hqq : q = q₀ := carpetMap_injective e (hqp.trans hq₀.symm)
        rw [← hqq]
        exact hq
      exact hnot (mem_carpetStep.mpr ⟨e, he, q₀, hq₀mem, hq₀⟩)
    obtain ⟨n₁, h₁⟩ := key (0, 0) (by simp [carpetDigits])
    obtain ⟨n₂, h₂⟩ := key (0, 2) (by simp [carpetDigits])
    obtain ⟨n₃, h₃⟩ := key (1, 0) (by simp [carpetDigits])
    have hp' := carpet_subset_level (n₁ + n₂ + n₃ + 1) hp
    rw [carpetLevel_succ] at hp'
    obtain ⟨e, he, q, hq, hqp⟩ := mem_carpetStep.mp hp'
    rcases mem_carpetDigits.mp he with rfl | rfl | rfl
    · exact h₁ q (carpetLevel_anti (by omega) hq) hqp
    · exact h₂ q (carpetLevel_anti (by omega) hq) hqp
    · exact h₃ q (carpetLevel_anti (by omega) hq) hqp

/-- The carpet has many points: its covering numbers grow like `r ^ (-s)` with
`s = 1 + logb 3 (3/2) > 1`. -/
theorem carpet_covNum_ge : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    c * r ^ (-(1 + Real.logb 3 (3 / 2))) ≤ (covNum carpet r : ℝ) := by
  refine ⟨2 / 81, by norm_num, fun r hr hr1 => ?_⟩
  have ht : 0 < Real.logb 3 (3 / 2) := Real.logb_pos (by norm_num) (by norm_num)
  have hs0 : 0 ≤ 1 + Real.logb 3 (3 / 2) := by linarith
  -- `3 ^ s = 9 / 2`.
  have hs3 : (3 : ℝ) ^ (1 + Real.logb 3 (3 / 2)) = 9 / 2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hrs : r ^ (-(1 + Real.logb 3 (3 / 2))) = r⁻¹ ^ (1 + Real.logb 3 (3 / 2)) := by
    rw [Real.rpow_neg hr.le, Real.inv_rpow hr.le]
  rw [hrs]
  by_cases hr3 : r ≤ 1 / 3
  · -- A natural number `n` with `3 ^ n ≤ 1 / (3 * r) < 3 ^ (n + 1)`.
    have hx : 1 ≤ 1 / (3 * r) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 3)
    rw [le_div_iff₀ (by positivity)] at hn1
    rw [div_lt_iff₀ (by positivity)] at hn2
    have h3n : (0 : ℝ) < 3 ^ n := by positivity
    have h2r : 2 * r < 1 / 3 ^ n := by
      rw [lt_div_iff₀ h3n]
      nlinarith
    have hcount := carpet_covNum_ge_pow n hr h2r
    have hinv : r⁻¹ ≤ 3 ^ (n + 2) := by
      rw [inv_le_iff_one_le_mul₀ hr]
      have e : (3 : ℝ) ^ (n + 2) * r = 3 ^ (n + 1) * (3 * r) := by ring
      rw [e]
      exact hn2.le
    have hpow : r⁻¹ ^ (1 + Real.logb 3 (3 / 2)) ≤ (9 / 2 : ℝ) ^ (n + 2) := by
      calc r⁻¹ ^ (1 + Real.logb 3 (3 / 2))
          ≤ ((3 : ℝ) ^ (n + 2)) ^ (1 + Real.logb 3 (3 / 2)) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hr.le) hinv hs0
        _ = (9 / 2 : ℝ) ^ (n + 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), hs3, Real.rpow_natCast]
    have e92 : (9 / 2 : ℝ) ^ (n + 2) = 81 / 4 * (9 / 2) ^ n := by ring
    rw [e92] at hpow
    have h92 : (0 : ℝ) < (9 / 2) ^ n := by positivity
    linarith
  · -- For `r > 1 / 3` one ball is enough for the bound.
    have hr3' : 1 / 3 < r := lt_of_not_ge hr3
    obtain ⟨m, hm⟩ := exists_coveredBy_of_isBounded carpet_isCompact.isBounded hr
    have hone : (1 : ℝ) ≤ covNum carpet r :=
      Nat.one_le_cast.mpr (covNum_pos ⟨carpetCorner, carpetCorner_mem⟩ hm)
    have hinv : r⁻¹ ≤ 3 := by
      rw [inv_le_iff_one_le_mul₀ hr]
      linarith
    have hpow : r⁻¹ ^ (1 + Real.logb 3 (3 / 2)) ≤ 9 / 2 := by
      rw [← hs3]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hr.le) hinv hs0
    linarith

/-- At the corner the exponent tends to `1` for every `θ ≥ logb 3 2`. -/
theorem carpet_tendsto_scaleExponent_corner {θ : ℝ} (hθ : θ ∈ Ico (Real.logb 3 2) 1) :
    Tendsto (scaleExponent carpet carpetCorner θ) atTop (𝓝 1) := by
  have hθ0 : 0 < θ := logb_three_two_pos.trans_le hθ.1
  have hlim : ∀ C : ℝ, Tendsto (fun u : ℝ => 1 + Real.logb 2 C / (1 - θ) / u) atTop (𝓝 1) := by
    intro C
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).add
      ((tendsto_const_nhds (x := Real.logb 2 C / (1 - θ))).div_atTop tendsto_id)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (1 / 8)) (hlim 200) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with u hu
    exact Dimensions.le_scaleExponent_of_le_count hθ.2 (by linarith) (by norm_num)
      (corner_count_ge hθ0 hu)
  · filter_upwards [eventually_ge_atTop (1 / θ), eventually_gt_atTop 0] with u hu hu0
    exact Dimensions.scaleExponent_le_of_count_le carpetCorner_mem hθ.2 hu0
      (corner_count_le hθ hu)

/-- At the corner the pointwise Assouad spectrum is `1` for every `θ ≥ logb 3 2`. -/
theorem carpet_assouadSpectrumAt_corner {θ : ℝ} (hθ : θ ∈ Ico (Real.logb 3 2) 1) :
    assouadSpectrumAt carpet carpetCorner θ = 1 :=
  assouadSpectrumAt_eq_of_tendsto (carpet_tendsto_scaleExponent_corner hθ)

/-- The carpet is self-embeddable. -/
theorem carpet_selfEmbeddable : SelfEmbeddable carpet := by
  intro z hz r hr _
  obtain ⟨a, ha, f, hf1, hf2⟩ := carpet_selfEmbeddable_aux z hz r hr
  exact ⟨a, ha, f, hf1, fun p _ q _ => hf2 p q⟩

/-- The diameter of the carpet is positive. -/
theorem carpet_diam_pos : 0 < Metric.diam carpet := by
  have h := Metric.dist_le_diam_of_mem carpet_isCompact.isBounded zero_mem_carpet carpetCorner_mem
  have h2 := abs_sub_le_dist (![0, 0] : Fin 2 → ℝ) carpetCorner 0
  rw [vec_zero, carpetCorner_zero, zero_sub, abs_neg, abs_one] at h2
  linarith

/-- The carpet is not uniformly self-embeddable. -/
theorem carpet_not_uniformlySelfEmbeddable (a : ℝ) : ¬ UniformlySelfEmbeddable carpet a := by
  intro hK
  obtain ⟨c, hc, hcov⟩ := carpet_covNum_ge
  have ht : 0 < Real.logb 3 (3 / 2) := Real.logb_pos (by norm_num) (by norm_num)
  have hθ : Real.logb 3 2 ∈ Ico (Real.logb 3 2) 1 := ⟨le_rfl, logb_three_two_lt_one⟩
  have hθ' : Real.logb 3 2 ∈ Ioo (0 : ℝ) 1 := ⟨logb_three_two_pos, logb_three_two_lt_one⟩
  -- The covering numbers are at least `δ ^ (-s')` for small `δ`, with `1 < s' < s`.
  have hfreq : ∃ᶠ δ in 𝓝[>] (0 : ℝ),
      δ ^ (-(1 + Real.logb 3 (3 / 2) / 2)) ≤ (covNum carpet δ : ℝ) := by
    apply Eventually.frequently
    have hδ₀ : 0 < min 1 (c ^ (2 / Real.logb 3 (3 / 2))) :=
      lt_min one_pos (Real.rpow_pos_of_pos hc _)
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ ≤ 1 := hδ.2.le.trans (min_le_left _ _)
    have hδc : δ ≤ c ^ (2 / Real.logb 3 (3 / 2)) := hδ.2.le.trans (min_le_right _ _)
    have h1 : δ ^ (Real.logb 3 (3 / 2) / 2) ≤ c := by
      calc δ ^ (Real.logb 3 (3 / 2) / 2)
          ≤ (c ^ (2 / Real.logb 3 (3 / 2))) ^ (Real.logb 3 (3 / 2) / 2) :=
            Real.rpow_le_rpow hδ0.le hδc (by positivity)
        _ = c := by
            rw [← Real.rpow_mul hc.le]
            have e : 2 / Real.logb 3 (3 / 2) * (Real.logb 3 (3 / 2) / 2) = 1 := by
              field_simp
            rw [e, Real.rpow_one]
    have h2 : δ ^ (-(1 + Real.logb 3 (3 / 2) / 2)) =
        δ ^ (Real.logb 3 (3 / 2) / 2) * δ ^ (-(1 + Real.logb 3 (3 / 2))) := by
      rw [← Real.rpow_add hδ0]
      congr 1
      ring
    rw [h2]
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδ0.le _)).trans (hcov δ hδ0 hδ1)
  have h := le_assouadSpectrumAt_of_uniformlySelfEmbeddable hK carpet_diam_pos carpetCorner_mem
    hθ' hfreq
  rw [carpet_assouadSpectrumAt_corner hθ] at h
  linarith

/-- A compact self-embeddable set, a point of it, and an exponent `s > 1` such that the set has
at least `c * r ^ (-s)` balls in each cover, but the pointwise Assouad spectrum at the point is
`1` for all `θ ≥ logb 3 2`. So the lower bound of `Floor.lean` fails without uniformity. -/
theorem exists_selfEmbeddable_spectrum_lt_box :
    ∃ K : Set (Fin 2 → ℝ), IsCompact K ∧ SelfEmbeddable K ∧ ∃ x ∈ K, ∃ s : ℝ, 1 < s ∧
      (∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ^ (-s) ≤ (covNum K r : ℝ)) ∧
      ∀ θ ∈ Ico (Real.logb 3 2) 1, assouadSpectrumAt K x θ = 1 :=
  ⟨carpet, carpet_isCompact, carpet_selfEmbeddable, carpetCorner, carpetCorner_mem,
    1 + Real.logb 3 (3 / 2),
    by linarith [Real.logb_pos (b := 3) (x := 3 / 2) (by norm_num) (by norm_num)],
    carpet_covNum_ge, fun _ hθ => carpet_assouadSpectrumAt_corner hθ⟩

end Fractals.Pointwise
