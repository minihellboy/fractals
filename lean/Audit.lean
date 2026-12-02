import Fractals

/-
`lake build Audit` prints, for each main theorem, the axioms that its proof depends on.
The expected answer is `propext`, `Classical.choice` and `Quot.sound`, the three standard
axioms of Lean with Mathlib. The two theorems on the ratio a = 7/10 depend in addition on
one run of the checker as compiled code (`native_decide`); Lean reports this as an extra
axiom with the name of the theorem `takagiCert_check`.
-/

-- Takagi graphs
#print axioms Fractals.assouadDimLE_of_cert
#print axioms Fractals.exists_rate_fattestSlice
#print axioms Fractals.rate_le_of_cert
#print axioms Fractals.assouadDimLE_takagi_seven_tenths_rate
#print axioms Fractals.assouadDimLE_takagi_seven_tenths
#print axioms Fractals.assouadDim_takagi_eq_rate
#print axioms Fractals.exists_takagi_assouad_gt_box
#print axioms Fractals.exists_takagi_fat_levelSet
#print axioms Fractals.assouadDimLE_levelSet_of_holder_countHolder

-- Projection profiles
#print axioms Fractals.isGδ_setOf_shadow_assouadDim_ge
#print axioms Fractals.exists_compact_countable_profile
#print axioms Fractals.isProfile_iff_isGδ
#print axioms Fractals.assouadDimLE_of_coordinate_images
#print axioms Fractals.no_positive_dimension_with_two_zero_shadows

-- Carpets
#print axioms Fractals.exists_four_changes
#print axioms Fractals.expSum_zeros_ncard_le
#print axioms Fractals.psiTwo_psiThree_crossings_pos
#print axioms Fractals.twoMap_crossings_le_two
