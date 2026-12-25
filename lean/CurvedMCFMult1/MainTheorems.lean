module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop25Supersol
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem22RlocLip
public import CurvedMCFMult1.Lem24AndProp26Full
public import CurvedMCFMult1.Lem27LocalGaussBonnet
public import CurvedMCFMult1.Thm34SepEvol
public import CurvedMCFMult1.Sec4SmoothedRloc
public import CurvedMCFMult1.Sec5OverlapAndIntegral
public import CurvedMCFMult1.Sec6DyadicCore
public import CurvedMCFMult1.Sec6SFuncAndDrop
public import CurvedMCFMult1.Thm11MainLog
public import CurvedMCFMult1.Lem71Barriers
public import CurvedMCFMult1.WitnessShrinkingSphere
public import CurvedMCFMult1.WitnessBrakkeSphere
public import CurvedMCFMult1.Stage1Assembly
public import CurvedMCFMult1.Sec7Compactness
public import CurvedMCFMult1.Sec7MultOneAndEnds
public import CurvedMCFMult1.Sec7StratAndUniqueness
public import CurvedMCFMult1.RegistryChallenge

/-!
# CurvedMCFMult1 — Top-Level Index of Core Pillars, Architecture Modules & Witnesses

*Paper:* **Ilmanen's (1995) Multiplicity One Conjecture Holds for Surface Mean Curvature Flow
in Bounded-Geometry 3-Manifolds Over Finite Time** (Dave Goel, 2026).

This module re-exports and verifies the top-level API of all **5 Main Theorems** and key
supporting theorems across §§2–7:
* **Theorem 1.1 (`thm:main-log`) + Corollary 6.12 (`cor:rescale-inv`):**
  `BoundedAlmostRegularFlow.thm11_main_log_and_cor612` (`Stage1Assembly.lean`)
* **Theorem 1.2 (`thm:compactness`):**
  `thm12_subcase_i_contra`, `thm12_subcase_ii_contra`, `thm12_subcase_iii_contra`,
  `thm12_part_a_finite_cover_bound`, `claim72_a_rloc_usc`, `claim72_b_mct_delta_zero`,
  `claim72_cd_fatou_spacetime`, `claim73_b_single_ball_floor`, `claim73_b_diam_scale_bound`,
  `claim73_a_component_count`, `claim74_open_union_full_measure`,
  `claim74_countable_exhaustion_full_measure` (`Sec7Compactness.lean`)
* **Theorem 1.3 (`thm:mult-one`):**
  `thm13_part1_rescaled_intervals`, `thm13_part1_self_similar_all_regular`,
  `thm13_part2_no_minimal_blowups`, `planar_shrinker_first_integral_const`,
  `planar_shrinker_unbounded_is_line`, `thm13_Lcyl_finite_and_Lreg_compact`,
  `thm13_cylindrical_axial_ge`, `thm13_geodesic_intrinsic_separation`,
  `thm13_parallel_planes_mult_contra` (`Sec7MultOneAndEnds.lean`)
* **Theorem 1.4 (`thm:sing-dim`) + Proposition 7.5 (`prop:qstrat`):**
  `prop75_cone_splitting_time_static`, `prop75_bad_scales_congruence_bound`,
  `prop75_binom_sum_le_pow`, `prop75_minkowski_covering_bound`,
  `thm14_b_Sng_closed`, `thm14_b_countable_from_backward_isolation`,
  `thm14_density_gap_contras` (`Sec7StratAndUniqueness.lean`)
* **Theorem 1.5 (`thm:uniqueness`):**
  `thm15_terminal_point_picking`, `thm15_closed_support_avoidance_at_T`,
  `thm15_unconditional_tangent_uniqueness` (`Sec7StratAndUniqueness.lean`)
* **Core Pillars (§§2–7):**
  `prop25_pointwise_supersol`, `prop25_cutoff_young_absorption`, `boxStarPsiW_eq_boxStarAmbient`,
  `prop26_monotonicity`, `prop26_global_ceiling`, `prop26_area_ratio`,
  `prop26_thetaHat_parabolic_rescaling`, `prop26_thetaHat_small_scale_limit`, `lem22_spacetime_lip`,
  `lem24_exact_area_mono`, `lem24_derive_brakke_psiW_raw`, `lem27_one_step_coarea_avg`,
  `lem27_simon_iteration_absorption`, `lem27_spacetime_A2_bound`, `thm34_sep_evol_surface`,
  `thm34_sep_evol_nonneg_curv`, `lem41_pointwise_bounds`, `lem42_distributional_supersol`,
  `thm53_part1_sum_assembly`, `thm53_strict_tail_floor`, `thm53_part2_upgrade`,
  `lem71_empty_ball`, `lem71_finite_propagation`, `lem71_compact_slab`, `lem71_dust_extinction`,
  `shrinkingSphereBrakkeFlow`, `witness_prop26_monotonicity_on_shrinking_sphere`,
  `posK0_saturated_curved_hessian_witness`.

Honest scope note: `Prop 2.5`, `Prop 2.6`, `Lem 2.2`, `Lem 7.1`, `Sec6DyadicCore`, and the
concrete `E3` shrinking-sphere witnesses (`WitnessShrinkingSphere`, `WitnessBrakkeSphere`) are
proved unconditionally in Lean 4.37.1; higher-level flow/PDE theorems (`Thm 1.1`–`Thm 1.5`)
formalize the analytic/algebraic/topological/measure-theoretic proof architecture conditional
on typed Riemannian-geometry, Brakke-varifold, and PDE bridge interfaces not yet in Mathlib.

Copyright (C) Dave Goel 2026--now.
-/

/-!
All five main theorems (`Thm 1.1`–`Thm 1.5`), all supporting lemmas and propositions (`§§2–7`),
and all concrete witnesses are publicly re-exported by importing `CurvedMCFMult1.MainTheorems`.
See `PrintAxioms_All.lean` for the full `#print axioms` audit across all exported theorems.
-/
