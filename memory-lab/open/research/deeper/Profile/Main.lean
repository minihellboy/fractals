/-
Every function on the directions whose upper level sets are `G_δ` is the projection profile of a
compact countable set of Assouad dimension 0.

This is the implication "3 ⇒ 2" of Theorem 1 in `research/2026-11-15-deeper/proofs.md`. Together
with `isGδ_setOf_shadow_assouadDim_ge` in `Fractals/Shadows.lean` (the implication "1 ⇒ 3") it
classifies the functions `θ ↦ dim_A π_θ F`.

The formal proof follows the written proof. It differs in these technical points.

* Directions are real numbers and the profile has the period `π`. The open sets of directions are
  pulled back from open sets of the plane by `θ ↦ (cos 2θ, sin 2θ)` (`OpenSys.lean`), and the
  neighbourhoods of a direction `c` are the sets `|sin (θ - c)| < ω`.
* The gauge has a third parameter, the power of the logarithm (`Gauge.lean`). The gluing lemma
  is stated for sets in rings about one point whose radii fall by the factor 16; the lacunary
  Lemma L is then a case of the gluing lemma.
* The block number `m` is put at `(16⁻ᵐ, 256⁻ᵐ)` with the size `256⁻ᵐ / 16`. The plane carries
  the maximum metric. The numbering of the blocks may repeat blocks and holds one extra block of
  level 0.
* The cases `t < 0` (lower bound) and `φ θ = 1` (upper bound) are separate, short cases.
-/
import Mathlib
import Fractals.Shadows
import Fractals.Profile.Gauge
import Fractals.Profile.Cantor
import Fractals.Profile.Blocks
import Fractals.Profile.OpenSys

open Set Metric

namespace Fractals.Profile

/-- The ratio `1/16` to the power `m`: the distance of the block number `m` from the origin. -/
noncomputable def tau (m : ℕ) : ℝ := (1 / 16 : ℝ) ^ m

/-- The place of the block number `m`. -/
noncomputable def tpos (m : ℕ) : ℝ × ℝ := (tau m, tau m ^ 2)

/-- The size of the block number `m`. -/
noncomputable def vscale (m : ℕ) : ℝ := tau m ^ 2 / 16

/-- The block number `m`, moved to its place and scaled. -/
noncomputable def PB (bs : ℕ → ℝ) (bn : ℕ → ℕ) (bc bη : ℕ → ℝ) (m : ℕ) : Set (ℝ × ℝ) :=
  blockPt (bs m) (bn m) (bc m) (bη m) (tpos m) (vscale m) '' {j | j < 2 ^ bn m}

/-- The set: the origin and all blocks. -/
noncomputable def bigF (bs : ℕ → ℝ) (bn : ℕ → ℕ) (bc bη : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {((0 : ℝ), (0 : ℝ))} ∪ ⋃ m, PB bs bn bc bη m

theorem tau_pos (m : ℕ) : 0 < tau m := by unfold tau; positivity

theorem tau_le_one (m : ℕ) : tau m ≤ 1 := by
  unfold tau; exact pow_le_one₀ (by norm_num) (by norm_num)

theorem tau_succ (m : ℕ) : tau (m + 1) = tau m / 16 := by
  unfold tau; rw [pow_succ]; ring

theorem tau_anti {m k : ℕ} (h : m ≤ k) : tau k ≤ tau m := by
  unfold tau; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem vscale_pos (m : ℕ) : 0 < vscale m := by
  unfold vscale; have := tau_pos m; positivity

variable {bs : ℕ → ℝ} {bn : ℕ → ℕ} {bc bη : ℕ → ℝ}

theorem zero_mem_bigF : ((0 : ℝ), (0 : ℝ)) ∈ bigF bs bn bc bη :=
  Or.inl rfl

/-- A point of the block number `m` is close to the place of the block. -/
theorem PB_near (hs : ∀ m, 0 < bs m ∧ bs m ≤ 1) (hη : ∀ m, 0 < bη m ∧ bη m ≤ 1) {m : ℕ}
    {p : ℝ × ℝ} (hp : p ∈ PB bs bn bc bη m) :
    |p.1 - tau m| ≤ tau m ^ 2 / 16 ∧ |p.2 - tau m ^ 2| ≤ tau m ^ 2 / 16 := by
  obtain ⟨j, -, rfl⟩ := hp
  exact blockPt_near (hs m).1 (bn m) (bc m) (hη m).1 (hη m).2 (tpos m) (vscale_pos m).le j

/-- The block number `m` lies in the ring between the radii `tau m / 2` and `2 tau m`. -/
theorem PB_dist (hs : ∀ m, 0 < bs m ∧ bs m ≤ 1) (hη : ∀ m, 0 < bη m ∧ bη m ≤ 1) {m : ℕ}
    {p : ℝ × ℝ} (hp : p ∈ PB bs bn bc bη m) :
    tau m / 2 ≤ dist p ((0 : ℝ), (0 : ℝ)) ∧ dist p ((0 : ℝ), (0 : ℝ)) ≤ 2 * tau m := by
  obtain ⟨h1, h2⟩ := PB_near hs hη hp
  have hT := tau_pos m
  have hT1 := tau_le_one m
  have hT2 : tau m ^ 2 ≤ tau m := by nlinarith
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    have : tau m / 2 ≤ p.1 := by linarith
    exact this.trans (le_abs_self _)
  · apply max_le
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith

theorem isCompact_bigF (hs : ∀ m, 0 < bs m ∧ bs m ≤ 1) (hη : ∀ m, 0 < bη m ∧ bη m ≤ 1) :
    IsCompact (bigF bs bn bc bη) := by
  have hfin : ∀ m, (PB bs bn bc bη m).Finite := fun m => (Set.finite_lt_nat _).image _
  have hsub0 : ∀ m, ∀ p ∈ PB bs bn bc bη m, p ∈ closedBall ((0 : ℝ), (0 : ℝ)) (2 * tau m) :=
    fun m p hp => mem_closedBall.mpr (PB_dist hs hη hp).2
  have hbdd : Bornology.IsBounded (bigF bs bn bc bη) := by
    refine (Metric.isBounded_closedBall (x := ((0 : ℝ), (0 : ℝ))) (r := 2)).subset ?_
    rintro p (hp | hp)
    · rw [mem_singleton_iff] at hp
      rw [hp]
      exact mem_closedBall_self (by norm_num)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hp
      exact closedBall_subset_closedBall (by linarith [tau_le_one m]) (hsub0 m p hm)
  have hclosed : IsClosed (bigF bs bn bc bη) := by
    have heq : bigF bs bn bc bη = ⋂ N : ℕ, (closedBall ((0 : ℝ), (0 : ℝ)) (2 * tau N) ∪
        ⋃ m ∈ Finset.range N, PB bs bn bc bη m) := by
      ext p
      simp only [mem_iInter]
      constructor
      · rintro (hp | hp) N
        · rw [mem_singleton_iff] at hp
          rw [hp]
          exact Or.inl (mem_closedBall_self (by have := tau_pos N; linarith))
        · obtain ⟨m, hm⟩ := mem_iUnion.mp hp
          by_cases hmN : m < N
          · exact Or.inr (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hmN, hm⟩)
          · exact Or.inl (closedBall_subset_closedBall
              (by linarith [tau_anti (not_lt.mp hmN)]) (hsub0 m p hm))
      · intro h
        by_cases hp0 : p = ((0 : ℝ), (0 : ℝ))
        · exact Or.inl hp0
        · have hd : 0 < dist p ((0 : ℝ), (0 : ℝ)) := dist_pos.mpr hp0
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hd) (by norm_num : (1 / 16 : ℝ) < 1)
          rcases h N with h1 | h1
          · exfalso
            have h2 := mem_closedBall.mp h1
            have h3 : tau N < dist p ((0 : ℝ), (0 : ℝ)) / 2 := hN
            linarith
          · obtain ⟨m, -, hm⟩ := mem_iUnion₂.mp h1
            exact Or.inr (mem_iUnion.mpr ⟨m, hm⟩)
    rw [heq]
    refine isClosed_iInter fun N => isClosed_closedBall.union ?_
    exact isClosed_biUnion_finset fun m _ => (hfin m).isClosed
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

theorem countable_bigF (bs : ℕ → ℝ) (bn : ℕ → ℕ) (bc bη : ℕ → ℝ) :
    (bigF bs bn bc bη).Countable :=
  (countable_singleton _).union
    (countable_iUnion fun _ => ((Set.finite_lt_nat _).image _).countable)

/-- The set has Assouad dimension 0. -/
theorem assouadDimLE_bigF (hs : ∀ m, 0 < bs m ∧ bs m ≤ 1) (hη : ∀ m, 0 < bη m ∧ bη m ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : AssouadDimLE (bigF bs bn bc bη) ε := by
  have hg : ∀ m, HasGauge (PB bs bn bc bη m) 0 2000 1 := fun m =>
    hasGauge_blockPt (hs m).1 (bn m) (bc m) (hη m).1 (hη m).2 (tpos m) (vscale_pos m)
  have h := HasGauge.glue ((0 : ℝ), (0 : ℝ)) (a := tau) le_rfl tau_pos
    (fun m => (tau_succ m).le) (fun m p hp => PB_dist hs hη hp) hg
  exact h.assouadDimLE hε

/-- The shadow of a block is a linear image as in Lemma B. -/
theorem shadow_PB (θ : ℝ) (m : ℕ) : shadow θ '' PB bs bn bc bη m =
    (fun j => shadow θ (tpos m)
      + (vscale m * epsB (bs m) (bn m) (bη m) * Real.cos (θ - bc m)) * yy (bs m) (bn m) j
      + (vscale m * Real.sin (θ - bc m)) * zz (bs m) (bn m) j) '' {j | j < 2 ^ bn m} := by
  unfold PB
  rw [image_image]
  simp only [shadow_blockPt]

/-- A protected direction is far from aligned with the block. -/
theorem protected_aux {s : ℝ} (hs : 0 < s) (n : ℕ) {η v sn cs : ℝ} (hη : 0 < η) (hv : 0 < v)
    (hcs : |cs| ≤ 1) (hsn : η ≤ |sn|) {j : ℕ} (hj : j < 2 ^ n) :
    10 * |v * epsB s n η * cs| ≤ |v * sn| * zz s n j := by
  have hε := epsB_pos s n hη
  have hz := zz_anti hs n (show j ≤ 2 ^ n - 1 by omega)
  have hzpos := zz_pos s n (2 ^ n - 1)
  have ha : |v * epsB s n η * cs| ≤ v * epsB s n η := by
    rw [abs_mul, abs_mul, abs_of_pos hv, abs_of_pos hε]
    exact mul_le_of_le_one_right (by positivity) hcs
  have hb : |v * sn| = v * |sn| := by rw [abs_mul, abs_of_pos hv]
  rw [hb]
  have hε' : epsB s n η = η * zz s n (2 ^ n - 1) / 100 := rfl
  have h3 : v * (η * zz s n (2 ^ n - 1)) ≤ v * (|sn| * zz s n j) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hsn hz hzpos.le (abs_nonneg _)) hv.le
  have h4 : 0 ≤ v * (η * zz s n (2 ^ n - 1)) := by positivity
  have e : v * epsB s n η = v * (η * zz s n (2 ^ n - 1)) / 100 := by rw [hε']; ring
  linarith

/-- A direction that sees the block in full is aligned with the block. -/
theorem aligned_aux {s : ℝ} (hs : 0 < s) (n : ℕ) {η v sn cs : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hv : 0 < v) (hsc : sn ^ 2 + cs ^ 2 = 1) (hsn : |sn| < omegaB s n η) :
    0 < |v * epsB s n η * cs| ∧
      |v * sn| * zz s n 0 ≤ |v * epsB s n η * cs| * lam s ^ n / 10 := by
  have hε := epsB_pos s n hη
  have hl := lam_pow_pos s n
  have hl1 := lam_pow_le_one hs n
  have hε1 : epsB s n η ≤ 1 := by
    have h1 := epsB_le (s := s) n hη1
    have h2 := zz_le hs n (2 ^ n - 1)
    linarith
  have hω : omegaB s n η = epsB s n η * lam s ^ n / 20 := rfl
  have hω1 : omegaB s n η ≤ 1 / 20 := by
    rw [hω]
    have : epsB s n η * lam s ^ n ≤ 1 * 1 := mul_le_mul hε1 hl1 hl.le (by norm_num)
    linarith
  have hsn1 : |sn| < 1 / 2 := by linarith
  have hcs1 : 1 / 2 ≤ |cs| := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : cs ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg cs]
    have h2 : sn ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg sn]
    linarith
  have habs_a : |v * epsB s n η * cs| = v * epsB s n η * |cs| := by
    rw [abs_mul, abs_mul, abs_of_pos hv, abs_of_pos hε]
  have habs_b : |v * sn| = v * |sn| := by rw [abs_mul, abs_of_pos hv]
  rw [habs_a, habs_b]
  constructor
  · exact mul_pos (mul_pos hv hε) (by linarith)
  · have hz0 := zz_le hs n 0
    have hz0' := zz_pos s n 0
    have h1 : v * |sn| * zz s n 0 ≤ v * omegaB s n η * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsn.le hv.le) (by linarith) hz0'.le
        (mul_nonneg hv.le (omegaB_pos s n hη).le)
    have h2 : v * epsB s n η * (1 / 2) * lam s ^ n ≤ v * epsB s n η * |cs| * lam s ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs1 (by positivity)) hl.le
    rw [hω] at h1
    linarith

/-- In every direction the shadows of all blocks have one common gauge, if the direction is
protected from the blocks of value above `σ` and level above `N`. -/
theorem hasGauge_shadow_PB (hs : ∀ m, 0 < bs m ∧ bs m ≤ 1) (hη : ∀ m, 0 < bη m ∧ bη m ≤ 1)
    (θ σ : ℝ) (hσ : 0 < σ) (N : ℕ)
    (hprot : ∀ m, σ < bs m → N < bn m → bη m ≤ |Real.sin (θ - bc m)|) (m : ℕ) :
    HasGauge (shadow θ '' PB bs bn bc bη m) σ (2000 + 1000 + 2 ^ N) 1 := by
  rw [shadow_PB]
  have hN : (0 : ℝ) ≤ 2 ^ N := by positivity
  by_cases h1 : bs m ≤ σ
  · exact (hasGauge_lin (hs m).1 (hs m).2 (bn m) _ _ _).mono h1 (by linarith) le_rfl
  · by_cases h2 : bn m ≤ N
    · refine (hasGauge_image_lt _ (2 ^ bn m)).mono hσ.le ?_ (Nat.zero_le 1)
      have : ((2 ^ bn m : ℕ) : ℝ) ≤ 2 ^ N := by
        push_cast
        exact pow_le_pow_right₀ (by norm_num) h2
      linarith
    · have hp := hprot m (not_le.mp h1) (not_le.mp h2)
      refine (hasGauge_lin_far (hs m).1 (bn m) _ _ _ {j | j < 2 ^ bn m} ?_).mono hσ.le
        (by linarith) le_rfl
      intro j hj
      exact protected_aux (hs m).1 (bn m) (hη m).1 (vscale_pos m) (Real.abs_cos_le_one _) hp hj

/-- In every direction, the shadows of the blocks from some number on lie in rings about 0 whose
radii fall by the factor 16 or more. -/
theorem shadow_annuli (hs : ∀ m, 0 < bs m ∧ bs m ≤ 1) (hη : ∀ m, 0 < bη m ∧ bη m ≤ 1) (θ : ℝ) :
    ∃ (m₀ : ℕ) (a : ℕ → ℝ), (∀ m, 0 < a m) ∧ (∀ m, a (m + 1) ≤ a m / 16) ∧
      ∀ m, ∀ p ∈ PB bs bn bc bη (m + m₀), a m / 2 ≤ |shadow θ p| ∧ |shadow θ p| ≤ 2 * a m := by
  rcases eq_or_ne (Real.cos θ) 0 with hc | hc
  · have hsn : |Real.sin θ| = 1 := by
      have h0 := Real.sin_sq_add_cos_sq θ
      rw [hc] at h0
      have h1 : |Real.sin θ| ^ 2 = 1 := by rw [sq_abs]; linarith
      have h2 := abs_nonneg (Real.sin θ)
      exact le_antisymm (Real.abs_sin_le_one θ) (by nlinarith)
    refine ⟨0, fun m => tau m ^ 2, fun m => by have := tau_pos m; positivity, fun m => ?_,
      fun m p hp => ?_⟩
    · show tau (m + 1) ^ 2 ≤ tau m ^ 2 / 16
      rw [tau_succ]
      have := tau_pos m
      nlinarith [sq_nonneg (tau m)]
    · show tau m ^ 2 / 2 ≤ |shadow θ p| ∧ |shadow θ p| ≤ 2 * tau m ^ 2
      have hp' : p ∈ PB bs bn bc bη m := hp
      obtain ⟨-, h2⟩ := PB_near hs hη hp'
      have e : |shadow θ p| = |p.2| := by
        unfold shadow
        rw [hc, mul_zero, zero_add, abs_mul, hsn, mul_one]
      rw [e]
      obtain ⟨h2a, h2b⟩ := abs_le.mp h2
      have hT := tau_pos m
      have hT2 : 0 < tau m ^ 2 := by positivity
      constructor
      · have : tau m ^ 2 / 2 ≤ p.2 := by linarith
        exact this.trans (le_abs_self _)
      · rw [abs_le]; constructor <;> linarith
  · have hc' : 0 < |Real.cos θ| := abs_pos.mpr hc
    obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (show 0 < |Real.cos θ| / 4 by positivity)
      (by norm_num : (1 / 16 : ℝ) < 1)
    refine ⟨m₀, fun m => |Real.cos θ| * tau (m + m₀), fun m => mul_pos hc' (tau_pos _),
      fun m => ?_, fun m p hp => ?_⟩
    · show |Real.cos θ| * tau (m + 1 + m₀) ≤ |Real.cos θ| * tau (m + m₀) / 16
      have e : tau (m + 1 + m₀) = tau (m + m₀) / 16 := by
        rw [show m + 1 + m₀ = (m + m₀) + 1 by omega, tau_succ]
      rw [e]
      exact le_of_eq (by ring)
    · show |Real.cos θ| * tau (m + m₀) / 2 ≤ |shadow θ p| ∧
        |shadow θ p| ≤ 2 * (|Real.cos θ| * tau (m + m₀))
      obtain ⟨h1, h2⟩ := PB_near hs hη hp
      have hTpos : 0 < tau (m + m₀) := tau_pos _
      have hTle : tau (m + m₀) ≤ |Real.cos θ| / 4 := by
        have h3 : tau (m + m₀) ≤ tau m₀ := tau_anti (by omega)
        have h4 : tau m₀ < |Real.cos θ| / 4 := hm₀
        linarith
      have hT1 := tau_le_one (m + m₀)
      have hT2 : 0 ≤ tau (m + m₀) ^ 2 := by positivity
      have ha1 : |(p.1 - tau (m + m₀)) * Real.cos θ| ≤ tau (m + m₀) ^ 2 / 16 := by
        rw [abs_mul]
        calc |p.1 - tau (m + m₀)| * |Real.cos θ| ≤ tau (m + m₀) ^ 2 / 16 * 1 :=
              mul_le_mul h1 (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
          _ = tau (m + m₀) ^ 2 / 16 := mul_one _
      have ha2 : |p.2 * Real.sin θ| ≤ tau (m + m₀) ^ 2 + tau (m + m₀) ^ 2 / 16 := by
        rw [abs_mul]
        have h5 : |p.2| ≤ tau (m + m₀) ^ 2 + tau (m + m₀) ^ 2 / 16 := by
          obtain ⟨h2a, h2b⟩ := abs_le.mp h2
          rw [abs_le]; constructor <;> linarith
        calc |p.2| * |Real.sin θ| ≤ (tau (m + m₀) ^ 2 + tau (m + m₀) ^ 2 / 16) * 1 :=
              mul_le_mul h5 (Real.abs_sin_le_one θ) (abs_nonneg _) (by positivity)
          _ = tau (m + m₀) ^ 2 + tau (m + m₀) ^ 2 / 16 := mul_one _
      have ha3 := (abs_add_bounds (Y := p.2 * Real.sin θ) ha1).2
      have ha4 : tau (m + m₀) ^ 2 ≤ tau (m + m₀) * (|Real.cos θ| / 4) := by nlinarith
      have hX : |(p.1 - tau (m + m₀)) * Real.cos θ + p.2 * Real.sin θ|
          ≤ 9 / 32 * (|Real.cos θ| * tau (m + m₀)) := by linarith
      obtain ⟨k1, k2⟩ := abs_add_bounds (Y := tau (m + m₀) * Real.cos θ) hX
      have e : shadow θ p = ((p.1 - tau (m + m₀)) * Real.cos θ + p.2 * Real.sin θ)
          + tau (m + m₀) * Real.cos θ := by unfold shadow; ring
      rw [e]
      rw [abs_mul, abs_of_pos hTpos] at k1 k2
      have hpos : 0 < |Real.cos θ| * tau (m + m₀) := mul_pos hc' hTpos
      constructor <;> linarith

/-- **Upper bound.** If the direction `θ` is protected from all blocks of value above `σ` and
level above `N`, the shadow has Assouad dimension at most `σ`. -/
theorem upper_bound (hs : ∀ m, 0 < bs m ∧ bs m ≤ 1) (hη : ∀ m, 0 < bη m ∧ bη m ≤ 1)
    (θ σ : ℝ) (hσ : 0 < σ) (N : ℕ)
    (hprot : ∀ m, σ < bs m → N < bn m → bη m ≤ |Real.sin (θ - bc m)|) (t : ℝ) (ht : σ < t) :
    AssouadDimLE (shadow θ '' bigF bs bn bc bη) t := by
  have hgE : ∀ m, HasGauge (shadow θ '' PB bs bn bc bη m) σ (2000 + 1000 + 2 ^ N) 1 :=
    hasGauge_shadow_PB hs hη θ σ hσ N hprot
  obtain ⟨m₀, a, ha, hlac, hring⟩ :=
    shadow_annuli (bs := bs) (bn := bn) (bc := bc) (bη := bη) hs hη θ
  have h1 : HasGauge ({(0 : ℝ)} ∪ ⋃ m, shadow θ '' PB bs bn bc bη (m + m₀)) σ
      (12 * (2000 + 1000 + 2 ^ N) + 1) (1 + 1) :=
    HasGauge.glue (0 : ℝ) hσ.le ha hlac (fun m q hq => by
      obtain ⟨p, hp, rfl⟩ := hq
      have := hring m p hp
      rwa [Real.dist_eq, sub_zero]) (fun m => hgE (m + m₀))
  have h2 : HasGauge (⋃ m, ⋃ (_ : m < m₀), shadow θ '' PB bs bn bc bη m) σ
      (m₀ * (2000 + 1000 + 2 ^ N)) 1 :=
    hasGauge_iUnion_lt m₀ (fun m _ => hgE m)
  have h3 := h1.union (h2.mono le_rfl le_rfl (by norm_num : 1 ≤ 1 + 1))
  refine (h3.subset ?_).assouadDimLE ht
  rintro _ ⟨p, hp, rfl⟩
  rcases hp with hp | hp
  · rw [mem_singleton_iff] at hp
    left; left
    rw [hp]
    simp [shadow]
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hp
    by_cases hmm : m < m₀
    · right
      exact mem_iUnion₂.mpr ⟨m, hmm, p, hm, rfl⟩
    · left; right
      refine mem_iUnion.mpr ⟨m - m₀, p, ?_, rfl⟩
      rwa [Nat.sub_add_cancel (not_lt.mp hmm)]

/-- **Lower bound.** If the direction `θ` sees in full blocks of value `s` of arbitrarily high
level, the shadow has Assouad dimension at least `s`. -/
theorem lower_bound (hs : ∀ m, 0 < bs m ∧ bs m ≤ 1) (hη : ∀ m, 0 < bη m ∧ bη m ≤ 1)
    (θ s t : ℝ) (hs0 : 0 < s) (hts : t < s)
    (hal : ∀ n₀ : ℕ, ∃ m, n₀ ≤ bn m ∧ bs m = s ∧
      |Real.sin (θ - bc m)| < omegaB (bs m) (bn m) (bη m)) :
    ¬ AssouadDimLE (shadow θ '' bigF bs bn bc bη) t := by
  apply not_assouadDimLE_of_blocks hs0 hts
  intro n₀
  obtain ⟨m, hm1, hm2, hm3⟩ := hal n₀
  obtain ⟨hapos, hab⟩ := aligned_aux (hs m).1 (bn m) (hη m).1 (hη m).2 (vscale_pos m)
    (Real.sin_sq_add_cos_sq (θ - bc m)) hm3
  refine ⟨bn m, hm1, _, fun j => shadow θ (blockPt (bs m) (bn m) (bc m) (bη m) (tpos m)
    (vscale m) j), hapos, ?_, ?_, ?_⟩
  · intro j hj
    exact ⟨_, Or.inr (mem_iUnion.mpr ⟨m, j, hj, rfl⟩), rfl⟩
  · intro j hj k hk hjk
    simp only [shadow_blockPt]
    rw [← hm2]
    exact lin_separated (hs m).1 (hs m).2 (bn m) _ _ _ hab hj hk hjk
  · intro j hj k hk
    simp only [shadow_blockPt]
    exact lin_close (hs m).1 (bn m) _ _ _ hab j k

end Fractals.Profile

namespace Fractals

open Profile

/-- **Theorem 1, "3 ⇒ 2".** Let `φ` be a function of the direction with values in `[0, 1]` and
period `π`, such that every upper level set `{θ : s ≤ φ θ}` is a `G_δ` set. Then there is a
compact countable set `F` in the plane of Assouad dimension 0 whose shadow in the direction `θ`
has Assouad dimension exactly `φ θ`, for every `θ`. -/
theorem exists_compact_countable_profile (φ : ℝ → ℝ) (h01 : ∀ θ, 0 ≤ φ θ ∧ φ θ ≤ 1)
    (hper : ∀ θ, φ (θ + Real.pi) = φ θ) (hG : ∀ s : ℝ, IsGδ {θ : ℝ | s ≤ φ θ}) :
    ∃ F : Set (ℝ × ℝ), IsCompact F ∧ F.Countable ∧ (∀ ε > 0, AssouadDimLE F ε) ∧
      ∀ θ : ℝ, (∀ t, φ θ < t → AssouadDimLE (shadow θ '' F) t) ∧
               (∀ t, t < φ θ → ¬ AssouadDimLE (shadow θ '' F) t) := by
  obtain ⟨sq, hsq, hdense⟩ := exists_dense_seq
  obtain ⟨O, hO, hU1, hU3⟩ := exists_open_system φ hper hG sq
  obtain ⟨bi, bn, bc, bη, hη, hprot, hcov⟩ := exists_blocks O hO
    (fun i n η => omegaB (sq i) n η) (fun i n η hη => omegaB_pos (sq i) n hη)
  have hs : ∀ m, 0 < (fun m => sq (bi m)) m ∧ (fun m => sq (bi m)) m ≤ 1 := fun m => hsq (bi m)
  refine ⟨bigF (fun m => sq (bi m)) bn bc bη, isCompact_bigF hs hη, countable_bigF _ _ _ _,
    fun ε hε => assouadDimLE_bigF hs hη hε, fun θ => ⟨?_, ?_⟩⟩
  · intro t ht
    by_cases h1 : φ θ < 1
    · obtain ⟨j, hj1, hj2⟩ := hdense (φ θ) (min t 1) (h01 θ).1 (lt_min ht h1) (min_le_right _ _)
      obtain ⟨N, hN⟩ := hU3 j θ hj1
      refine upper_bound hs hη θ (sq j) (hsq j).1 N ?_ t
        (hj2.trans_le (min_le_left _ _))
      intro m hm hNm
      rcases hprot m with h0 | hp
      · omega
      · by_contra hlt
        exact hN (bn m) hNm.le (bi m) hm.le (hp θ (not_le.mp hlt))
    · have h1' : φ θ = 1 := le_antisymm (h01 θ).2 (not_lt.mp h1)
      refine upper_bound hs hη θ 1 one_pos 0 ?_ t (h1' ▸ ht)
      intro m hm
      exact absurd (hs m).2 (not_le.mpr hm)
  · intro t ht
    by_cases h0 : t < 0
    · exact not_assouadDimLE_of_neg ⟨shadow θ (0, 0), (0, 0), zero_mem_bigF, rfl⟩ h0
    · obtain ⟨i, hi1, hi2⟩ := hdense t (φ θ) (not_lt.mp h0) ht (h01 θ).2
      refine lower_bound hs hη θ (sq i) t (hsq i).1 hi1 ?_
      intro n₀
      obtain ⟨m, hm1, hm2, hm3⟩ := hcov i n₀ θ (hU1 i n₀ θ hi2.le)
      refine ⟨m, hm2.ge, ?_, ?_⟩
      · show sq (bi m) = sq i
        rw [hm1]
      · show |Real.sin (θ - bc m)| < omegaB (sq (bi m)) (bn m) (bη m)
        rw [hm1, hm2]
        exact hm3

#print axioms exists_compact_countable_profile

end Fractals
