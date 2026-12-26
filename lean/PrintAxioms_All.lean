module

import CurvedMCFMult1


#print axioms CurvedMCFMult1.Foundations.lcConn_E3_eq_fderiv
#print axioms CurvedMCFMult1.Foundations.riemannCurvEnd_E3_eq_zero
#print axioms CurvedMCFMult1.Foundations.covDerivRm_E3_eq_zero
#print axioms CurvedMCFMult1.Foundations.isGeodesic_line_E3
#print axioms CurvedMCFMult1.Foundations.riemExp_E3
#print axioms CurvedMCFMult1.Foundations.riemExp_riemLog
#print axioms CurvedMCFMult1.Foundations.riemLog_E3
#print axioms CurvedMCFMult1.Foundations.injRadius_E3
#print axioms CurvedMCFMult1.Foundations.flatE3BoundedGeometry
#print axioms CurvedMCFMult1.Foundations.finrank_tangentSubspace
#print axioms CurvedMCFMult1.Foundations.secondFundFormOfFields_E3_of_unitNormal
#print axioms CurvedMCFMult1.Foundations.flatPlaneSurface
#print axioms CurvedMCFMult1.Foundations.flatPlane_secondFundForm_eq_zero
#print axioms CurvedMCFMult1.Foundations.flatPlane_meanCurvVec_eq_zero
#print axioms CurvedMCFMult1.Foundations.flatPlaneMCF
#print axioms CurvedMCFMult1.Foundations.roundSphereSurface
#print axioms CurvedMCFMult1.Foundations.roundSphere_meanCurvVec
#print axioms CurvedMCFMult1.Foundations.shrinkingSphereMCF
#print axioms CurvedMCFMult1.Foundations.emptyFlow_isWeakSetFlow
#print axioms CurvedMCFMult1.Foundations.rLoc_emptyFlow
#print axioms CurvedMCFMult1.Foundations.flatPlane_all_regular
#print axioms CurvedMCFMult1.Foundations.flatPlane_sing_eq_empty
#print axioms CurvedMCFMult1.Foundations.flatPlane_sepFun_eq_top
#print axioms CurvedMCFMult1.Foundations.emptyVarifoldE3
#print axioms CurvedMCFMult1.Foundations.zeroBrakkeFlow_isUnitRegular
#print axioms CurvedMCFMult1.Foundations.emptyFlow_isBoundedAlmostRegular
#print axioms CurvedMCFMult1.Foundations.flatPlane_isSelfShrinker
#print axioms CurvedMCFMult1.Foundations.roundSphere2_isSelfShrinker
#print axioms CurvedMCFMult1.Foundations.parabolicDim_empty


-- S1_0: Genuine Riemannian Bridge Over F1–F4
#print axioms CurvedMCFMult1.Part1.finrank_tangentSpace
#print axioms CurvedMCFMult1.Part1.finrank_normalSubspace
#print axioms CurvedMCFMult1.Part1.meanCurvVec_mem_normalSubspace
#print axioms CurvedMCFMult1.Part1.boxStarOp_eq_ambient
#print axioms CurvedMCFMult1.Part1.brakke_integrand_eq_neg_boxStarOp_sub_lap
#print axioms CurvedMCFMult1.Part1.isInjectiveExpRadius_of_le_two_r0
#print axioms CurvedMCFMult1.Part1.exists_two_points_at_dist_of_boundedGeom
#print axioms CurvedMCFMult1.Part1.mkSurfaceFrameAt
#print axioms CurvedMCFMult1.Part1.sphere_sweep_avoidance_of_isWeakSetFlow
#print axioms CurvedMCFMult1.Part1.flatE3_satisfiesHessianComp
#print axioms CurvedMCFMult1.Part1.flatE3_hasShortTimeGeodesicSphereMCF

-- S1_1: Proposition 2.5
#print axioms CurvedMCFMult1.Part1.hasDerivAt_fQuad
#print axioms CurvedMCFMult1.Part1.hasDerivAt_wKernel_time
#print axioms CurvedMCFMult1.Part1.hasDerivAt_wKernel_rad
#print axioms CurvedMCFMult1.Part1.hasDerivAt_psiRadial
#print axioms CurvedMCFMult1.Part1.hasDerivAt_psiRadial'
#print axioms CurvedMCFMult1.Part1.prop25_boxStarW_exact
#print axioms CurvedMCFMult1.Part1.prop25_pointwise_supersol
#print axioms CurvedMCFMult1.Part1.prop25_cutoff_young_absorption
#print axioms CurvedMCFMult1.Part1.prop25_on_embedded_surface
#print axioms CurvedMCFMult1.Part1.boxStarPsiW_eq_boxStarAmbient
#print axioms CurvedMCFMult1.Part1.geodesic_sphere_mean_curvature_bounds

-- S1_2: Lemma 2.4 & Proposition 2.6
#print axioms CurvedMCFMult1.Part1.lem24_exact_area_mono
#print axioms CurvedMCFMult1.Part1.lem24_area_le_of_le
#print axioms CurvedMCFMult1.Part1.lem24_derive_brakke_psiW_raw
#print axioms CurvedMCFMult1.Part1.prop26_monotonicity
#print axioms CurvedMCFMult1.Part1.prop26_thetaHat_parabolic_rescaling
#print axioms CurvedMCFMult1.Part1.prop26_additive_tail_tendsto_zero
#print axioms CurvedMCFMult1.Part1.prop26_thetaHat_small_scale_limit
#print axioms CurvedMCFMult1.Part1.prop26_area_ratio
#print axioms CurvedMCFMult1.Part1.prop26_global_ceiling

-- S1_3: Lemma 2.2 on F3's Verbatim rLoc
#print axioms CurvedMCFMult1.Part1.hess_subball_lower_riem
#print axioms CurvedMCFMult1.Part1.hess_subball_origin_lower_riem
#print axioms CurvedMCFMult1.Part1.rLoc_eq_sSup
#print axioms CurvedMCFMult1.Part1.lem22_subcylinder
#print axioms CurvedMCFMult1.Part1.lem22_spacetime_lip
#print axioms CurvedMCFMult1.Part1.lem22_lipschitz_space
#print axioms CurvedMCFMult1.Part1.lem22_sq_lipschitz_time
#print axioms CurvedMCFMult1.Part1.lem22_continuous
#print axioms CurvedMCFMult1.Part1.lem22_parabolic_rescaling
#print axioms CurvedMCFMult1.Part1.flatPlane_subballConvexConnected
#print axioms CurvedMCFMult1.Part1.flatPlane_lem22_spacetime_lip

-- S1_4: Lemma 2.7 (Curved Local Gauss-Bonnet & Spacetime |A|^2)
#print axioms CurvedMCFMult1.Part1.lem27_gauss_eq_of_boundedGeom
#print axioms CurvedMCFMult1.Part1.lem27_one_step_coarea_avg
#print axioms CurvedMCFMult1.Part1.lem27_simon_iteration_absorption
#print axioms CurvedMCFMult1.Part1.lem27_slice_A2_bound
#print axioms CurvedMCFMult1.Part1.integral_inv_sub_eq_log
#print axioms CurvedMCFMult1.Part1.lem27_spacetime_A2_bound

-- S1_5: Lemma 7.1 on F3's Verbatim IsWeakSetFlow
#print axioms CurvedMCFMult1.Part1.lem71_empty_ball
#print axioms CurvedMCFMult1.Part1.lem71_finite_propagation
#print axioms CurvedMCFMult1.Part1.lem71_compact_slab
#print axioms CurvedMCFMult1.Part1.lem71_dust_extinction
#print axioms CurvedMCFMult1.Part1.lem71_empty_ball_E3
#print axioms CurvedMCFMult1.Part1.lem71_finite_propagation_E3
#print axioms CurvedMCFMult1.Part1.lem71_dust_extinction_E3


-- S2_0: Part 1 Polish Wiring & Parabolic Vitali Covering
#print axioms CurvedMCFMult1.Part2.lem27_slice_A2_bound_wired
#print axioms CurvedMCFMult1.Part2.prop26_global_ceiling_wired
#print axioms CurvedMCFMult1.Part2.parabolic_vitali_cover

-- S2_1: Section 3 — r_loc ≤ s & Theorem 3.4 (Two-Point Jacobi BVP + Synge + Index Lemma)
#print axioms CurvedMCFMult1.Part2.rLoc_le_sepFun_of_subball
#print axioms CurvedMCFMult1.Part2.rLoc_le_sepFun_toReal
#print axioms CurvedMCFMult1.Part2.flatPlane_rLoc_le_sepFun
#print axioms CurvedMCFMult1.Part2.indexForm_parallel_const_le
#print axioms CurvedMCFMult1.Part2.indexForm_ramp_le
#print axioms CurvedMCFMult1.Part2.sep_evol_trig_identity
#print axioms CurvedMCFMult1.Part2.sep_evol_trig_nonneg
#print axioms CurvedMCFMult1.Part2.sep_evol_box_u_ge
#print axioms CurvedMCFMult1.Part2.sep_evol_index_sum_le
#print axioms CurvedMCFMult1.Part2.thm34_rescaled_viscosity_bound
#print axioms CurvedMCFMult1.Part2.thm34_sep_evol_general
#print axioms CurvedMCFMult1.Part2.thm34_sep_evol_on_good_point
#print axioms CurvedMCFMult1.Part2.thm34_sep_evol_nonneg_curv
#print axioms CurvedMCFMult1.Part2.flatE3_rescaledSepViscosityData_witness

-- S2_2: Section 4 — Smoothed Local Scale rLocSmooth (Lem 4.1) & Distributional Viscosity (Lem 4.2)
#print axioms CurvedMCFMult1.Part2.lem41_support_ratio_comp
#print axioms CurvedMCFMult1.Part2.lem41_pointwise_bounds_on_rLocSmooth
#print axioms CurvedMCFMult1.Part2.lem41_forward_half_cyl_cutoff_eq_one
#print axioms CurvedMCFMult1.Part2.lem41_parabolic_rescaling
#print axioms CurvedMCFMult1.Part2.lem41_plane_drop_log_deriv
#print axioms CurvedMCFMult1.Part2.shift_preserves_bounded
#print axioms CurvedMCFMult1.Part2.shift_preserves_spatial_lip
#print axioms CurvedMCFMult1.Part2.shift_preserves_lsc
#print axioms CurvedMCFMult1.Part2.shift_preserves_joint_left_cont
#print axioms CurvedMCFMult1.Part2.lem42_distributional_supersol

-- S2_3: Section 5 — tauLoc, Lem 5.4, Claim 5.9, and Thm 5.3
#print axioms CurvedMCFMult1.Part2.ball_subset_psi_eq_one_of_tauLoc
#print axioms CurvedMCFMult1.Part2.lem54_tail_superexp_decay
#print axioms CurvedMCFMult1.Part2.lem54_rescaled_kernel_lower
#print axioms CurvedMCFMult1.Part2.lem54_three_case_contradiction
#print axioms CurvedMCFMult1.Part2.claim59_dyadic_scale_count
#print axioms CurvedMCFMult1.Part2.claim59_bounded_overlap
#print axioms CurvedMCFMult1.Part2.claim59_bounded_overlap_on_ThetaHat
#print axioms CurvedMCFMult1.Part2.thm53_part1_sum_assembly
#print axioms CurvedMCFMult1.Part2.thm53_strict_tail_floor
#print axioms CurvedMCFMult1.Part2.thm53_part2_upgrade
#print axioms CurvedMCFMult1.Part2.thm53_full_integral_assembly

-- S2_4: Sections 6.1–6.3 — Lem 6.1, Lem 6.4, Lem 6.6, Prop 6.7, Prop 6.8, Claim 6.9
#print axioms CurvedMCFMult1.Part2.claim62_eta_prime_deriv_bounds
#print axioms CurvedMCFMult1.Part2.lem61_eta_pp_deriv_bounds
#print axioms CurvedMCFMult1.Part2.lem61_region_Y_integral_bound
#print axioms CurvedMCFMult1.Part2.slocA_bounds
#print axioms CurvedMCFMult1.Part2.slocAENN_bounds
#print axioms CurvedMCFMult1.Part2.abs_log_slocA_div_trlocA_le
#print axioms CurvedMCFMult1.Part2.log_rlocA_ge_S_integrand_sub_log_two
#print axioms CurvedMCFMult1.Part2.log_rlocA_ge_SIntegrandENN_sub_log_two
#print axioms CurvedMCFMult1.Part2.SIntegrandENN_top
#print axioms CurvedMCFMult1.Part2.SIntegrandENN_nonpos_and_abs
#print axioms CurvedMCFMult1.Part2.lem64_sloc_viscosity_supersol
#print axioms CurvedMCFMult1.Part2.lem64_collar_eq
#print axioms CurvedMCFMult1.Part2.SIntegrand_nonpos_and_abs
#print axioms CurvedMCFMult1.Part2.lem66_S_variation_assembly
#print axioms CurvedMCFMult1.Part2.prop67_w_exp_decay_bound
#print axioms CurvedMCFMult1.Part2.prop67_single_step_assembly
#print axioms CurvedMCFMult1.Part2.scale_change_ratio_ge_one
#print axioms CurvedMCFMult1.Part2.prop68_drop_eps_from_violation
#print axioms CurvedMCFMult1.Part2.claim69_shrinker_meets_ball_two
#print axioms CurvedMCFMult1.Part2.prop68_continuous_majorant

-- S2_5: Section 6.4 Analytic Core — Steps 1–5, Claims 6.10–6.11, Dyadic Core, Shell Sums
#print axioms CurvedMCFMult1.Part2.neg_log_le_half_inv_sq
#print axioms CurvedMCFMult1.Part2.neg_log_trunc_mono_scale
#print axioms CurvedMCFMult1.Part2.log_trunc_scale_shift
#print axioms CurvedMCFMult1.Part2.claim610_subcase1_pointwise
#print axioms CurvedMCFMult1.Part2.claim610_subcase2_floor
#print axioms CurvedMCFMult1.Part2.claim610_implies_excess_step
#print axioms CurvedMCFMult1.Part2.dyadic_exp_step
#print axioms CurvedMCFMult1.Part2.dyadic_average_step
#print axioms CurvedMCFMult1.Part2.dyadic_iterated_bound
#print axioms CurvedMCFMult1.Part2.exists_regular_dyadic_chain
#print axioms CurvedMCFMult1.Part2.dyadic_pointwise_recovery
#print axioms CurvedMCFMult1.Part2.shell_sum_gaussian_quad_bound
#print axioms CurvedMCFMult1.Part2.shell_sum_exp_tail_exists
#print axioms CurvedMCFMult1.Part2.claim611_shell_sum_bound
#print axioms CurvedMCFMult1.Part2.claim611_time_shift_assembly
#print axioms CurvedMCFMult1.Part2.linear_recurrence_bound
#print axioms CurvedMCFMult1.Part2.thm11_step5_envelope
#print axioms CurvedMCFMult1.Part2.step4_dyadic_recovery_from_claim610
#print axioms CurvedMCFMult1.Part2.step5_inductive_step_from_claim611_and_step4

-- S2_6: Verbatim Statement_Thm11, Thm 1.1(b), Unconditional E3 Witness & Corollary 6.12(1)-(2)
#print axioms CurvedMCFMult1.Part2.thm11_short_horizon_bound
#print axioms CurvedMCFMult1.Part2.thm11_step6_unified_envelope
#print axioms CurvedMCFMult1.Part2.thm11_long_horizon_three_regimes
#print axioms CurvedMCFMult1.Part2.thm11_step6_regime1_from_SFunc
#print axioms CurvedMCFMult1.Part2.thm11_step6_singular_time_mct_enn
#print axioms CurvedMCFMult1.Part2.thm11_explicit_constant_continuous_mono
#print axioms CurvedMCFMult1.Part2.thm11_main_log_verbatim
#print axioms CurvedMCFMult1.Part2.thm11_emptyFlow_E3
#print axioms CurvedMCFMult1.Part2.cor612_thm11_parabolic_rescaling_invariance
#print axioms CurvedMCFMult1.Part2.cor612_part2_thm53_rescaling_invariance


-- S3_0: Shared Tools & External Constants
#print axioms CurvedMCFMult1.Part3.cylinderEntropy_pos
#print axioms CurvedMCFMult1.Part3.ofReal_inv_sq_le_rInvSqENN
#print axioms CurvedMCFMult1.Part3.rInvSqENN_eq_ofReal_of_pos

-- S3_1: Section 7.2 — Theorem 1.2 (Compactness, Claims 7.2-7.4, Verbatim Cases 1 & 2 + RegSmooth)
#print axioms CurvedMCFMult1.Part3.one_sub_exp_neg25_gt_three_fourths
#print axioms CurvedMCFMult1.Part3.two_sheets_annulus_weight_gt_three_halves
#print axioms CurvedMCFMult1.Part3.thm12_subcase_i_contra
#print axioms CurvedMCFMult1.Part3.thm12_subcase_ii_contra
#print axioms CurvedMCFMult1.Part3.thm12_subcase_iii_contra
#print axioms CurvedMCFMult1.Part3.thm12_part_a_finite_cover_bound
#print axioms CurvedMCFMult1.Part3.thm12_part_a_ennreal_bound
#print axioms CurvedMCFMult1.Part3.claim72_a_rloc_usc
#print axioms CurvedMCFMult1.Part3.claim72_b_mct_delta_zero
#print axioms CurvedMCFMult1.Part3.claim72_cd_fatou_spacetime
#print axioms CurvedMCFMult1.Part3.claim73_b_single_ball_floor
#print axioms CurvedMCFMult1.Part3.claim73_b_diam_scale_bound
#print axioms CurvedMCFMult1.Part3.claim73_a_component_count
#print axioms CurvedMCFMult1.Part3.claim74_open_union_full_measure
#print axioms CurvedMCFMult1.Part3.claim74_countable_exhaustion_full_measure
#print axioms CurvedMCFMult1.Part3.thm12_case1_with_reg_smooth
#print axioms CurvedMCFMult1.Part3.thm12_case1_verbatim
#print axioms CurvedMCFMult1.Part3.thm12_case2_with_reg_smooth
#print axioms CurvedMCFMult1.Part3.thm12_case2_verbatim

-- S3_2: Section 7.3 — Theorem 1.3 (Mult-One, No Minimal Blow-Ups, Ends, Positive Reach)
#print axioms CurvedMCFMult1.Part3.thm13_part1_rescaled_intervals
#print axioms CurvedMCFMult1.Part3.thm13_part1_self_similar_all_regular
#print axioms CurvedMCFMult1.Part3.thm13_part2_no_minimal_blowups_abstract
#print axioms CurvedMCFMult1.Part3.thm13_part2_from_part1_and_bk24
#print axioms CurvedMCFMult1.Part3.planar_shrinker_first_integral_const
#print axioms CurvedMCFMult1.Part3.planar_shrinker_unbounded_is_line
#print axioms CurvedMCFMult1.Part3.thm13_Lcyl_finite_and_Lreg_compact
#print axioms CurvedMCFMult1.Part3.thm13_cylindrical_axial_ge
#print axioms CurvedMCFMult1.Part3.thm13_geodesic_intrinsic_separation
#print axioms CurvedMCFMult1.Part3.thm13_parallel_planes_mult_contra
#print axioms CurvedMCFMult1.Part3.thm13_mult_one_verbatim

-- S3_3: Section 7.4 — Proposition 7.5, Mathlib F5 Dimension Bridges, & Verbatim Theorem 1.4
#print axioms CurvedMCFMult1.Part3.prop75_cone_splitting_time_static
#print axioms CurvedMCFMult1.Part3.prop75_bad_scales_congruence_bound
#print axioms CurvedMCFMult1.Part3.prop75_binom_sum_le_pow
#print axioms CurvedMCFMult1.Part3.prop75_minkowski_covering_bound
#print axioms CurvedMCFMult1.Part3.parabolicDimH_eq_zero_of_countable
#print axioms CurvedMCFMult1.Part3.parabolicUpperDimM_le_of_cover_bound
#print axioms CurvedMCFMult1.Part3.parabolicDimH_le_of_cover_bound
#print axioms CurvedMCFMult1.Part3.parabolicDimH_le_of_compact_exhaustion
#print axioms CurvedMCFMult1.Part3.thm14_b_Sng_closed
#print axioms CurvedMCFMult1.Part3.thm14_b_countable_from_backward_isolation
#print axioms CurvedMCFMult1.Part3.thm14_density_gap_contras
#print axioms CurvedMCFMult1.Part3.thm14_sing_dim_verbatim

-- S3_4: Section 7.5 — Verbatim Theorem 1.5 (All 3 Parts) & Unconditional E3 Witnesses
#print axioms CurvedMCFMult1.Part3.thm15_terminal_point_picking
#print axioms CurvedMCFMult1.Part3.thm15_closed_support_avoidance_at_T
#print axioms CurvedMCFMult1.Part3.thm15_full_all3_parts
#print axioms CurvedMCFMult1.Part3.thm15_uniqueness_verbatim
#print axioms CurvedMCFMult1.Part3.thm12_case1_emptyFlow_E3
#print axioms CurvedMCFMult1.Part3.thm12_case2_emptyFlow_E3
#print axioms CurvedMCFMult1.Part3.thm14_emptyFlow_E3
#print axioms CurvedMCFMult1.Part3.thm15_emptyFlow_E3
#print axioms CurvedMCFMult1.Part3.thm15_part2_emptyFlow_E3
#print axioms CurvedMCFMult1.Part3.all_emptyFlow_witnesses_E3
