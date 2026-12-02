/-
Finite Cantor sets (Lemma C of `research/2026-11-15-deeper/proofs.md`, Part I).

For a ratio `lam` in `(0, 1/2]` and a level `n`, the point number `j < 2 ^ n` is
`(1 - lam) * Σ_{i < n} b_i lam ^ i`, where `b_i` is the binary digit number `i` of `j`.
Different points are at least `lam ^ n` apart, and if `lam ^ s = 1/2` the set has gauge
`(s, 16, 0)`, with a constant that does not depend on `s` or `n`.
-/
import Mathlib
import Fractals.Profile.Gauge

open Set Metric

namespace Fractals.Profile

/-- The point number `j` of the finite Cantor set of level `n` with ratio `lam`. -/
noncomputable def cantorPt (lam : ℝ) (n j : ℕ) : ℝ :=
  (1 - lam) * ∑ i ∈ Finset.range n, if j.testBit i then lam ^ i else 0

/-- Level `0` has the single point `0`. -/
theorem cantorPt_zero (lam : ℝ) (j : ℕ) : cantorPt lam 0 j = 0 := by
  simp [cantorPt]

/-- One more digit at the top. -/
theorem cantorPt_succ (lam : ℝ) (n j : ℕ) :
    cantorPt lam (n + 1) j =
      cantorPt lam n j + (1 - lam) * (if j.testBit n then lam ^ n else 0) := by
  simp only [cantorPt, Finset.sum_range_succ, mul_add]

/-- The first `l` digits, and then the other digits on the scale `lam ^ l`. -/
theorem cantorPt_add (lam : ℝ) (l k j : ℕ) :
    cantorPt lam (l + k) j = cantorPt lam l j + lam ^ l * cantorPt lam k (j / 2 ^ l) := by
  have h : ∀ i, (if j.testBit (l + i) then lam ^ (l + i) else 0) =
      lam ^ l * (if (j / 2 ^ l).testBit i then lam ^ i else 0) := by
    intro i
    rw [Nat.testBit_div_two_pow, add_comm i l]
    split_ifs <;> simp [pow_add]
  simp only [cantorPt, Finset.sum_range_add, h, ← Finset.mul_sum]
  ring

/-- The lowest digit, and then the other digits on the scale `lam`. -/
theorem cantorPt_one_add (lam : ℝ) (n j : ℕ) :
    cantorPt lam (n + 1) j =
      (if j % 2 = 1 then 1 - lam else 0) + lam * cantorPt lam n (j / 2) := by
  have h1 : cantorPt lam 1 j = if j % 2 = 1 then 1 - lam else 0 := by
    simp [cantorPt, Nat.testBit_zero]
  rw [add_comm n 1, cantorPt_add, h1, pow_one, pow_one]

/-- Only the first `l` digits of `j` count at level `l`. -/
theorem cantorPt_mod (lam : ℝ) (l j : ℕ) : cantorPt lam l (j % 2 ^ l) = cantorPt lam l j := by
  unfold cantorPt
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.testBit_mod_two_pow]
  simp [Finset.mem_range.1 hi]

/-- The points of level `n` lie in `[0, 1 - lam ^ n]`. -/
theorem cantorPt_bounds {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n j : ℕ) :
    0 ≤ cantorPt lam n j ∧ cantorPt lam n j ≤ 1 - lam ^ n := by
  induction n with
  | zero => simp [cantorPt_zero]
  | succ n ih =>
    rw [cantorPt_succ, pow_succ]
    have hp : 0 ≤ lam ^ n := pow_nonneg h0 n
    have h1' : 0 ≤ 1 - lam := sub_nonneg.2 h1
    have hm : 0 ≤ (1 - lam) * lam ^ n := mul_nonneg h1' hp
    have hm' : lam ^ n * lam ≤ lam ^ n := by nlinarith
    split_ifs
    · constructor <;> nlinarith [ih.1, ih.2]
    · constructor <;> nlinarith [ih.1, ih.2]

theorem cantorPt_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n j : ℕ) :
    0 ≤ cantorPt lam n j :=
  (cantorPt_bounds h0 h1 n j).1

theorem cantorPt_le_one {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n j : ℕ) :
    cantorPt lam n j ≤ 1 := by
  have h := (cantorPt_bounds h0 h1 n j).2
  have hp : 0 ≤ lam ^ n := pow_nonneg h0 n
  linarith

/-- Two different points of level `n` are at least `lam ^ n` apart. -/
theorem cantorPt_sep {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 2) (n : ℕ) {j k : ℕ}
    (hj : j < 2 ^ n) (hk : k < 2 ^ n) (hjk : j ≠ k) :
    lam ^ n ≤ |cantorPt lam n j - cantorPt lam n k| := by
  induction n generalizing j k with
  | zero =>
    rw [pow_zero] at hj hk
    omega
  | succ n ih =>
    have hlam1 : lam ≤ 1 := by linarith
    rw [cantorPt_one_add, cantorPt_one_add]
    have hj2 : j / 2 < 2 ^ n := by rw [pow_succ] at hj; omega
    have hk2 : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
    have bj := cantorPt_bounds h0.le hlam1 n (j / 2)
    have bk := cantorPt_bounds h0.le hlam1 n (k / 2)
    have hpn : 0 < lam ^ n := pow_pos h0 n
    by_cases hbit : j % 2 = k % 2
    · have hne : j / 2 ≠ k / 2 := by omega
      have hih := ih hj2 hk2 hne
      rw [hbit]
      have e : ∀ c a b : ℝ, c + lam * a - (c + lam * b) = lam * (a - b) := by
        intros; ring
      rw [e, abs_mul, abs_of_pos h0, pow_succ']
      exact mul_le_mul_of_nonneg_left hih h0.le
    · have hcase : (j % 2 = 1 ∧ ¬ k % 2 = 1) ∨ (¬ j % 2 = 1 ∧ k % 2 = 1) := by omega
      rcases hcase with ⟨hj1, hk0⟩ | ⟨hj0, hk1⟩
      · rw [ite_eq_left hj1, ite_eq_right hk0]
        refine le_trans ?_ (le_abs_self _)
        rw [pow_succ']
        nlinarith [mul_nonneg h0.le bj.1, mul_le_mul_of_nonneg_left bk.2 h0.le]
      · rw [ite_eq_right hj0, ite_eq_left hk1]
        refine le_trans ?_ (neg_le_abs _)
        rw [pow_succ']
        nlinarith [mul_nonneg h0.le bk.1, mul_le_mul_of_nonneg_left bj.2 h0.le]

/-- A finite set of real numbers in an interval of length `L`, with different points at least
`δ` apart, has at most `L / δ + 1` points. -/
theorem card_le_of_sep {F : Finset ℝ} {a L δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hF : ∀ x ∈ F, a ≤ x ∧ x ≤ a + L)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ |x - y|) :
    (F.card : ℝ) ≤ L / δ + 1 := by
  have hinj : Set.InjOn (fun x : ℝ => ⌊(x - a) / δ⌋₊) F := by
    intro x hx y hy hxy
    have hxy' : ⌊(x - a) / δ⌋₊ = ⌊(y - a) / δ⌋₊ := hxy
    by_contra hne
    have hd := hsep x hx y hy hne
    have hx0 : 0 ≤ (x - a) / δ := div_nonneg (by linarith [(hF x hx).1]) hδ.le
    have hy0 : 0 ≤ (y - a) / δ := div_nonneg (by linarith [(hF y hy).1]) hδ.le
    have hxl := Nat.floor_le hx0
    have hxu := Nat.lt_floor_add_one ((x - a) / δ)
    have hyl := Nat.floor_le hy0
    have hyu := Nat.lt_floor_add_one ((y - a) / δ)
    rw [hxy'] at hxl hxu
    have e : (x - a) / δ - (y - a) / δ = (x - y) / δ := by ring
    have h3 : (x - y) / δ < 1 := by rw [← e]; linarith
    have h4 : -1 < (x - y) / δ := by rw [← e]; linarith
    rw [div_lt_one hδ] at h3
    rw [lt_div_iff₀ hδ] at h4
    have hlt : |x - y| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hmaps : ∀ x ∈ F, (fun x : ℝ => ⌊(x - a) / δ⌋₊) x ∈ Finset.range (⌊L / δ⌋₊ + 1) := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hδ.le
    linarith [(hF x hx).2]
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at hcard
  have h5 : ((⌊L / δ⌋₊ + 1 : ℕ) : ℝ) ≤ L / δ + 1 := by
    push_cast
    linarith [Nat.floor_le (div_nonneg hL hδ.le)]
  exact le_trans (by exact_mod_cast hcard) h5

/-- From level `l` to level `m ≥ l` the number of different values grows at most by the factor
`2 ^ (m - l)`. -/
theorem card_image_cantorPt_le (lam : ℝ) (S : Finset ℕ) {l m : ℕ} (hlm : l ≤ m) :
    (S.image (cantorPt lam m)).card ≤ (S.image (cantorPt lam l)).card * 2 ^ (m - l) := by
  classical
  have hsub : S.image (cantorPt lam m) ⊆
      Finset.image₂ (fun a b => a + lam ^ l * b) (S.image (cantorPt lam l))
        ((Finset.range (2 ^ (m - l))).image (cantorPt lam (m - l))) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_image₂]
    refine ⟨cantorPt lam l j, Finset.mem_image_of_mem _ hj,
      cantorPt lam (m - l) ((j / 2 ^ l) % 2 ^ (m - l)),
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ (by positivity))), ?_⟩
    rw [cantorPt_mod, ← cantorPt_add, Nat.add_sub_of_le hlm]
  calc (S.image (cantorPt lam m)).card
      ≤ (Finset.image₂ (fun a b => a + lam ^ l * b) (S.image (cantorPt lam l))
        ((Finset.range (2 ^ (m - l))).image (cantorPt lam (m - l)))).card :=
        Finset.card_le_card hsub
    _ ≤ (S.image (cantorPt lam l)).card *
        ((Finset.range (2 ^ (m - l))).image (cantorPt lam (m - l))).card :=
        Finset.card_image₂_le _ _ _
    _ ≤ (S.image (cantorPt lam l)).card * 2 ^ (m - l) := by
        apply Nat.mul_le_mul_left
        exact Finset.card_image_le.trans (by rw [Finset.card_range])

/-- The points of level `n` in a ball of radius `R ≤ lam ^ l` have at most four different
values at level `l`. -/
theorem card_image_cantorPt_le_four {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 2) {n l : ℕ}
    (hln : l ≤ n) {x R : ℝ} (hR : 0 < R) (hRl : l = 0 ∨ R ≤ lam ^ l) (S : Finset ℕ)
    (hS : ∀ j ∈ S, |cantorPt lam n j - x| ≤ R) :
    ((S.image (cantorPt lam l)).card : ℝ) ≤ 4 := by
  classical
  rcases hRl with rfl | hRl
  · have hsub : S.image (cantorPt lam 0) ⊆ {0} := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨j, -, rfl⟩ := hy
      simp [cantorPt_zero]
    have h := Finset.card_le_card hsub
    rw [Finset.card_singleton] at h
    have h' : ((S.image (cantorPt lam 0)).card : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  · have hlam1 : lam ≤ 1 := by linarith
    have hpl : 0 < lam ^ l := pow_pos h0 l
    have hrange : ∀ y ∈ S.image (cantorPt lam l),
        x - R - lam ^ l ≤ y ∧ y ≤ x - R - lam ^ l + (2 * R + lam ^ l) := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      have hj' := abs_le.1 (hS j hj)
      have e := cantorPt_add lam l (n - l) j
      rw [Nat.add_sub_of_le hln] at e
      have b0 := cantorPt_nonneg h0.le hlam1 (n - l) (j / 2 ^ l)
      have b1 := cantorPt_le_one h0.le hlam1 (n - l) (j / 2 ^ l)
      have m0 := mul_nonneg hpl.le b0
      have m1 := mul_le_mul_of_nonneg_left b1 hpl.le
      constructor <;> linarith
    have hsep : ∀ y ∈ S.image (cantorPt lam l), ∀ z ∈ S.image (cantorPt lam l),
        y ≠ z → lam ^ l ≤ |y - z| := by
      intro y hy z hz hyz
      rw [Finset.mem_image] at hy hz
      obtain ⟨j, hj, rfl⟩ := hy
      obtain ⟨k, hk, rfl⟩ := hz
      rw [← cantorPt_mod lam l j, ← cantorPt_mod lam l k]
      apply cantorPt_sep h0 h1 l (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      intro heq
      apply hyz
      rw [← cantorPt_mod lam l j, ← cantorPt_mod lam l k, heq]
    have hcount := card_le_of_sep hpl (by linarith) hrange hsep
    have h4 : (2 * R + lam ^ l) / lam ^ l + 1 ≤ 4 := by
      rw [div_add_one hpl.ne', div_le_iff₀ hpl]
      linarith
    linarith

/-- If `lam ^ s = 1/2` then `(lam ^ k) ^ s = (1/2) ^ k`. -/
theorem rpow_pow_eq_half_pow {lam s : ℝ} (h0 : 0 < lam) (hpow : lam ^ s = 1 / 2) (k : ℕ) :
    (lam ^ k) ^ s = (1 / 2 : ℝ) ^ k := by
  rw [← Real.rpow_natCast lam k, ← Real.rpow_mul h0.le, mul_comm, Real.rpow_mul h0.le, hpow,
    Real.rpow_natCast]

/-- **Lemma C.** The finite Cantor set of level `n` has gauge `(s, 16, 0)` when `lam ^ s = 1/2`. -/
theorem hasGauge_cantor {lam s : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 2) (hs : 0 < s)
    (hpow : lam ^ s = 1 / 2) (n : ℕ) :
    HasGauge (cantorPt lam n '' {j | j < 2 ^ n}) s 16 0 := by
  classical
  have hlam1 : lam ≤ 1 := by linarith
  refine ⟨by norm_num, ?_⟩
  intro x r R hr hrR
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  simp only [pow_zero, mul_one]
  -- the level `m` of the centres: the first level with `lam ^ m ≤ r`, or the last level `n`
  obtain ⟨m, hm, hmmin⟩ : ∃ m : ℕ, (lam ^ m ≤ r ∨ m = n) ∧
      ∀ k < m, ¬ (lam ^ k ≤ r ∨ k = n) := by
    have hex : ∃ m : ℕ, lam ^ m ≤ r ∨ m = n := ⟨n, Or.inr rfl⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hmn : m ≤ n := by
    by_contra hcon
    exact hmmin n (not_le.1 hcon) (Or.inr rfl)
  -- the level `l` where the count starts: the first level with `lam ^ (l + 1) < R`, or `m`
  obtain ⟨l, hl, hlmin⟩ : ∃ l : ℕ, (lam ^ (l + 1) < R ∨ l = m) ∧
      ∀ k < l, ¬ (lam ^ (k + 1) < R ∨ k = m) := by
    have hex : ∃ l : ℕ, lam ^ (l + 1) < R ∨ l = m := ⟨m, Or.inr rfl⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hlm : l ≤ m := by
    by_contra hcon
    exact hlmin m (not_le.1 hcon) (Or.inr rfl)
  have hl0 : l = 0 ∨ R ≤ lam ^ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · exact Or.inl h
    · right
      have h' := hlmin (l - 1) (by omega)
      rw [not_or, not_lt, Nat.sub_add_cancel h] at h'
      exact h'.1
  set S : Finset ℕ := (Finset.range (2 ^ n)).filter (fun j => |cantorPt lam n j - x| ≤ R)
    with hSdef
  have hS : ∀ j ∈ S, |cantorPt lam n j - x| ≤ R := fun j hj => (Finset.mem_filter.1 hj).2
  refine ⟨S.image (cantorPt lam m), ?_, ?_⟩
  · -- the count
    have hA := card_image_cantorPt_le lam S hlm
    have hB := card_image_cantorPt_le_four h0 h1 (hlm.trans hmn) hR hl0 S hS
    have hA' : ((S.image (cantorPt lam m)).card : ℝ) ≤ 4 * 2 ^ (m - l) := by
      calc ((S.image (cantorPt lam m)).card : ℝ)
          ≤ ((S.image (cantorPt lam l)).card : ℝ) * 2 ^ (m - l) := by exact_mod_cast hA
        _ ≤ 4 * 2 ^ (m - l) := by gcongr
    have hu : (1 : ℝ) ≤ R / r := by rw [one_le_div hr]; exact hrR
    have hus : (1 : ℝ) ≤ (R / r) ^ s := Real.one_le_rpow hu hs.le
    have key : (2 : ℝ) ^ (m - l) ≤ 4 * (R / r) ^ s := by
      by_cases hlm' : l = m
      · rw [hlm', Nat.sub_self, pow_zero]
        linarith
      · have hlR : lam ^ (l + 1) < R := by
          rcases hl with hl | hl
          · exact hl
          · exact absurd hl hlm'
        have hm1 : ¬ (lam ^ (m - 1) ≤ r ∨ m - 1 = n) := hmmin (m - 1) (by omega)
        rw [not_or, not_le] at hm1
        have hr1 : r ^ s ≤ (1 / 2 : ℝ) ^ (m - 1) := by
          rw [← rpow_pow_eq_half_pow h0 hpow (m - 1)]
          exact Real.rpow_le_rpow hr.le hm1.1.le hs.le
        have hR1 : (1 / 2 : ℝ) ^ (l + 1) ≤ R ^ s := by
          rw [← rpow_pow_eq_half_pow h0 hpow (l + 1)]
          exact Real.rpow_le_rpow (pow_pos h0 _).le hlR.le hs.le
        rw [Real.div_rpow hR.le hr.le]
        have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr s
        rw [← mul_div_assoc, le_div_iff₀ hrs]
        obtain ⟨d, e1, e2⟩ : ∃ d, m - l = d + 1 ∧ m - 1 = l + d :=
          ⟨m - l - 1, by omega, by omega⟩
        rw [e2] at hr1
        rw [e1]
        have h2 : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by rw [← mul_pow]; norm_num
        have e' : (2 : ℝ) ^ (d + 1) * (1 / 2) ^ (l + d) = 4 * (1 / 2) ^ (l + 1) := by
          linear_combination (2 * (1 / 2 : ℝ) ^ l) * h2
        calc (2 : ℝ) ^ (d + 1) * r ^ s ≤ 2 ^ (d + 1) * (1 / 2) ^ (l + d) := by gcongr
          _ = 4 * (1 / 2) ^ (l + 1) := e'
          _ ≤ 4 * R ^ s := by gcongr
    linarith
  · -- the cover
    rintro y ⟨⟨j, hj, rfl⟩, hy⟩
    rw [mem_closedBall, Real.dist_eq] at hy
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hy⟩
    refine Set.mem_iUnion₂.2 ⟨cantorPt lam m j, Finset.mem_image_of_mem _ hjS, ?_⟩
    rw [mem_closedBall, Real.dist_eq]
    have e := cantorPt_add lam m (n - m) j
    rw [Nat.add_sub_of_le hmn] at e
    have b0 := cantorPt_nonneg h0.le hlam1 (n - m) (j / 2 ^ m)
    have b1 := cantorPt_le_one h0.le hlam1 (n - m) (j / 2 ^ m)
    have hpm : 0 < lam ^ m := pow_pos h0 m
    rw [e, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hpm.le b0)]
    rcases hm with hm | hm
    · calc lam ^ m * cantorPt lam (n - m) (j / 2 ^ m) ≤ lam ^ m * 1 := by gcongr
        _ ≤ r := by rw [mul_one]; exact hm
    · rw [hm, Nat.sub_self, cantorPt_zero, mul_zero]
      exact hr.le

end Fractals.Profile
