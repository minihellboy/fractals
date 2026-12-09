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

-- Pointwise Assouad spectrum
#print axioms Fractals.Pointwise.antitoneOn_assouadSpectrumAt_first
#print axioms Fractals.Pointwise.antitoneOn_assouadSpectrumAt_second
#print axioms Fractals.Pointwise.antitoneOn_lowerSpectrumAt_first
#print axioms Fractals.Pointwise.antitoneOn_lowerSpectrumAt_second
#print axioms Fractals.Pointwise.exists_compact_countable_exact_spectrum
#print axioms Fractals.Pointwise.exists_compact_countable_joint_spectrum
#print axioms Fractals.Pointwise.exists_assouadSpectrumAt_eq_iff
#print axioms Fractals.Pointwise.exists_lowerSpectrumAt_eq_iff
#print axioms Fractals.Pointwise.exists_spectra_eq_iff
#print axioms Fractals.Pointwise.exists_assouadSpectrumAt_eq_iff_euclidean
#print axioms Fractals.Pointwise.exists_lowerSpectrumAt_eq_iff_euclidean
#print axioms Fractals.Pointwise.exists_spectra_eq_iff_euclidean
#print axioms Fractals.Pointwise.exists_assouadSpectrumAt_not_tendsto
#print axioms Fractals.Pointwise.dimH_setOf_le_assouadSpectrumAt
#print axioms Fractals.Pointwise.le_assouadSpectrumAt_of_uniformlySelfEmbeddable
#print axioms Fractals.Pointwise.exists_dense_Gδ_assouadSpectrumAt_eq
#print axioms Fractals.Pointwise.lowerDimAt_le_assouadDimAt_chain
#print axioms Fractals.Pointwise.assouadSpectrumAt_euclidean
#print axioms Fractals.Pointwise.lowerSpectrumAt_euclidean
#print axioms Fractals.Pointwise.covNum_eq_toNat_externalCoveringNumber
#print axioms Fractals.Pointwise.carpetStep_carpet
#print axioms Fractals.Pointwise.carpet_selfEmbeddable
#print axioms Fractals.Pointwise.carpet_not_uniformlySelfEmbeddable
#print axioms Fractals.Pointwise.exists_selfEmbeddable_spectrum_lt_box
-- Pointwise Assouad spectrum, second part
#print axioms Fractals.Pointwise.Admissible.abs_sub_le_of_mem_Icc
#print axioms Fractals.Pointwise.Admissible.continuousOn
#print axioms Fractals.Pointwise.Admissible.exists_tendsto_zero
#print axioms Fractals.Pointwise.Admissible.eq_dim_of_eq_dim
#print axioms Fractals.Pointwise.admissible_sSup
#print axioms Fractals.Pointwise.exists_admissible_interpolation
#print axioms Fractals.Pointwise.exists_compact_countable_interpolation
#print axioms Fractals.Pointwise.exists_assouadSpectrumAt_pair_iff
#print axioms Fractals.Pointwise.admissible_drop
#print axioms Fractals.Pointwise.assouadSpectrumAt_chain
#print axioms Fractals.Pointwise.assouadSpectrum_chain
#print axioms Fractals.Pointwise.admissible_assouadSpectrum
#print axioms Fractals.Pointwise.exists_pointwise_of_global
#print axioms Fractals.Pointwise.not_exists_assouadSpectrum_eq_linear
#print axioms Fractals.Pointwise.assouadSpectrumAt_eq_of_eq_bound
#print axioms Fractals.Pointwise.rutar_of_forall_assouadSpectrumAt_eq
#print axioms Fractals.Pointwise.exists_ball_assouadSpectrum_le
#print axioms Fractals.Pointwise.exists_compact_countable_invisible
#print axioms Fractals.Pointwise.comb_covNum_le
#print axioms Fractals.Pointwise.comb_tendsto_scaleExponent
#print axioms Fractals.Pointwise.comb_dimH_levelSet
#print axioms Fractals.Pointwise.hausdorffMeasure_setOf_box_lt_assouadSpectrumAt
#print axioms Fractals.Pointwise.hausdorffMeasure_setOf_assouadSpectrumAt_ne
#print axioms Fractals.Pointwise.mapClusterPt_scaleExponent_iff
#print axioms Fractals.Pointwise.windowExponent_chain
#print axioms Fractals.Pointwise.measureSpectrumAt_first
#print axioms Fractals.Pointwise.measureSpectrumAt_chain
-- Pointwise Assouad spectrum, third part
#print axioms Fractals.Pointwise.countRate_antitoneOn
#print axioms Fractals.Pointwise.limsup_learnExponent
#print axioms Fractals.Pointwise.liminf_learnExponent
#print axioms Fractals.Pointwise.crossing_const
#print axioms Fractals.Pointwise.crossing_le_classical
#print axioms Fractals.Pointwise.crossing_div_antitone
#print axioms Fractals.Pointwise.le_profile_iff
#print axioms Fractals.Pointwise.eq_of_crossing_eq
#print axioms Fractals.Pointwise.exists_learnExponent_eq_iff
#print axioms Fractals.Pointwise.exists_learnExponents_eq_iff
#print axioms Fractals.Pointwise.admissible_iff_slopes
#print axioms Fractals.Pointwise.tendsto_twoRadius
#print axioms Fractals.Pointwise.exists_twoRadius_gt
#print axioms Fractals.Pointwise.mse_localMean_le
#print axioms Fractals.Pointwise.isGδ_setOf_le_assouadDimAt
#print axioms Fractals.Pointwise.exists_open_system_of_isGδ
#print axioms Fractals.Pointwise.NetSystem.isCompact_carrier
#print axioms Fractals.Pointwise.NetSystem.le_assouadDimAt_carrier
#print axioms Fractals.Pointwise.NetSystem.assouadDimAtLE_carrier
#print axioms Fractals.Pointwise.exists_compact_assouadDimAt_eq
#print axioms Fractals.Pointwise.assouadDimAt_conditions
#print axioms Fractals.Pointwise.exists_compact_assouadDimAt_eq_iff
#print axioms Fractals.Pointwise.exists_compact_irrational_two
