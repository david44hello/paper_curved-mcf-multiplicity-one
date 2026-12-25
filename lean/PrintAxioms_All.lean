import CurvedMCFMult1

/-!
# Axiom Audit — Core Pillars, Parameterized Architecture & Concrete Witnesses

Verifies that every unconditionally proved core pillar (`Prop 2.5`, `Prop 2.6`, `Lem 2.2`,
`Lem 2.4`, `Lem 7.1`, `Sec6DyadicCore`), concrete sphere/Hessian witness, and parameterized
proof-architecture theorem (`Lem 2.7`, `Thm 3.4`, `Lem 4.1–4.2`, `Thm 5.3`, `Thm 1.1`–`1.5`)
depends strictly on the standard Lean axioms `{propext, Classical.choice, Quot.sound}` with
ZERO custom axioms and ZERO `sorryAx`!
-/

open CurvedMCFMult1

-- Theorem 1.1 & Corollary 6.12
#print axioms BoundedAlmostRegularFlow.thm11_main_log_and_cor612
#print axioms cor612_thm11_parabolic_rescaling_invariance
#print axioms thm11_step6_singular_time_mct
#print axioms thm11_step6_singular_time_mct_enn

-- Theorem 1.2 & Claims 7.2-7.4
#print axioms thm12_subcase_i_contra
#print axioms thm12_subcase_ii_contra
#print axioms thm12_subcase_iii_contra
#print axioms thm12_part_a_finite_cover_bound
#print axioms claim72_a_rloc_usc
#print axioms claim72_b_mct_delta_zero
#print axioms claim72_cd_fatou_spacetime
#print axioms claim73_b_single_ball_floor
#print axioms claim73_b_diam_scale_bound
#print axioms claim73_a_component_count
#print axioms claim74_open_union_full_measure
#print axioms claim74_countable_exhaustion_full_measure

-- Theorem 1.3
#print axioms thm13_part1_rescaled_intervals
#print axioms thm13_part1_self_similar_all_regular
#print axioms thm13_part2_no_minimal_blowups
#print axioms planar_shrinker_first_integral_const
#print axioms planar_shrinker_unbounded_is_line
#print axioms thm13_Lcyl_finite_and_Lreg_compact
#print axioms thm13_cylindrical_axial_ge
#print axioms thm13_geodesic_intrinsic_separation
#print axioms thm13_parallel_planes_mult_contra

-- Theorem 1.4 & Proposition 7.5
#print axioms prop75_cone_splitting_time_static
#print axioms prop75_bad_scales_congruence_bound
#print axioms prop75_binom_sum_le_pow
#print axioms prop75_minkowski_covering_bound
#print axioms thm14_b_Sng_closed
#print axioms thm14_b_countable_from_backward_isolation
#print axioms thm14_density_gap_contras

-- Theorem 1.5
#print axioms thm15_terminal_point_picking
#print axioms thm15_closed_support_avoidance_at_T
#print axioms thm15_unconditional_tangent_uniqueness

-- Core Pillars (§§2-7) & Concrete Witnesses
#print axioms prop25_pointwise_supersol
#print axioms prop25_cutoff_young_absorption
#print axioms boxStarPsiW_eq_boxStarAmbient
#print axioms prop26_monotonicity
#print axioms prop26_global_ceiling
#print axioms prop26_area_ratio
#print axioms prop26_thetaHat_parabolic_rescaling
#print axioms prop26_thetaHat_small_scale_limit
#print axioms lem24_exact_area_mono
#print axioms lem24_derive_brakke_psiW_raw
#print axioms lem27_one_step_coarea_avg
#print axioms lem27_simon_iteration_absorption
#print axioms lem27_spacetime_A2_bound
#print axioms thm34_sep_evol_surface
#print axioms thm34_sep_evol_nonneg_curv
#print axioms lem41_pointwise_bounds
#print axioms lem42_distributional_supersol
#print axioms claim59_bounded_overlap
#print axioms thm53_part1_sum_assembly
#print axioms thm53_strict_tail_floor
#print axioms thm53_part2_upgrade
#print axioms lem71_empty_ball
#print axioms lem71_finite_propagation
#print axioms lem71_compact_slab
#print axioms lem71_dust_extinction
#print axioms posK0_prop25_and_sphere_bounds_witness
#print axioms posK0_saturated_curved_hessian_witness
#print axioms witness_prop25_on_shrinking_sphere
#print axioms witness_lem71_empty_ball_and_compact_slab
#print axioms shrinkingSphere_brakke_psiW
#print axioms shrinkingSphereBrakkeFlow
#print axioms witness_prop26_monotonicity_on_shrinking_sphere
