/-
The classification of projection profiles as one statement.

`Fractals/Shadows.lean` proves that the directions in which a shadow has Assouad dimension at least
`s` form a `G_δ` set. `Fractals/Profile/Main.lean` proves that every function with this property
occurs. This file joins the two.
-/
import Mathlib
import Fractals.Shadows
import Fractals.Profile.Main

namespace Fractals

/-- `φ` is the profile of `F`: in every direction `θ` the shadow of `F` has Assouad dimension
exactly `φ θ` (every `t` above `φ θ` is a bound, no `t` below `φ θ` is). -/
def IsProfile (F : Set (ℝ × ℝ)) (φ : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, (∀ t, φ θ < t → AssouadDimLE (shadow θ '' F) t) ∧
    (∀ t, t < φ θ → ¬ AssouadDimLE (shadow θ '' F) t)

/-- A profile has `G_δ` upper level sets. -/
theorem isGδ_of_isProfile {F : Set (ℝ × ℝ)} {φ : ℝ → ℝ} (h : IsProfile F φ) (s : ℝ) :
    IsGδ {θ : ℝ | s ≤ φ θ} := by
  have heq : {θ : ℝ | s ≤ φ θ} = {θ : ℝ | ∀ t : ℝ, t < s → ¬ AssouadDimLE (shadow θ '' F) t} := by
    ext θ
    constructor
    · intro hs t ht
      exact (h θ).2 t (lt_of_lt_of_le ht hs)
    · intro hθ
      show s ≤ φ θ
      by_contra hlt
      obtain ⟨t, ht1, ht2⟩ := exists_between (not_le.mp hlt)
      exact hθ t ht2 ((h θ).1 t ht1)
  rw [heq]
  exact isGδ_setOf_shadow_assouadDim_ge F s

/-- **Classification of the projection profiles.** Let `φ` be a function of the direction with
values in `[0, 1]` and period `π`. Then `φ` is the profile of some set in the plane if and only if
every upper level set `{θ : s ≤ φ θ}` is a `G_δ` set. The set can then be taken compact and
countable, of Assouad dimension 0. -/
theorem isProfile_iff_isGδ (φ : ℝ → ℝ) (h01 : ∀ θ, 0 ≤ φ θ ∧ φ θ ≤ 1)
    (hper : ∀ θ, φ (θ + Real.pi) = φ θ) :
    (∃ F : Set (ℝ × ℝ), IsProfile F φ) ↔ ∀ s : ℝ, IsGδ {θ : ℝ | s ≤ φ θ} := by
  constructor
  · rintro ⟨F, hF⟩ s
    exact isGδ_of_isProfile hF s
  · intro hG
    obtain ⟨F, -, -, -, hF⟩ := exists_compact_countable_profile φ h01 hper hG
    exact ⟨F, hF⟩

/-- The same with the extra properties of the set. -/
theorem exists_compact_countable_isProfile_iff (φ : ℝ → ℝ) (h01 : ∀ θ, 0 ≤ φ θ ∧ φ θ ≤ 1)
    (hper : ∀ θ, φ (θ + Real.pi) = φ θ) :
    (∃ F : Set (ℝ × ℝ), IsCompact F ∧ F.Countable ∧ (∀ ε > 0, AssouadDimLE F ε) ∧ IsProfile F φ) ↔
      ∀ s : ℝ, IsGδ {θ : ℝ | s ≤ φ θ} := by
  constructor
  · rintro ⟨F, -, -, -, hF⟩ s
    exact isGδ_of_isProfile hF s
  · intro hG
    exact exists_compact_countable_profile φ h01 hper hG

#print axioms isProfile_iff_isGδ
#print axioms exists_compact_countable_isProfile_iff

end Fractals
