# What to Read — CurvedMCFMult1 (Lean 4.37.1)

This guide indexes the 23 Lean 4.37.1 library modules in `CurvedMCFMult1/`, corresponding to version 1 of *Ilmanen's (1995) Multiplicity One Conjecture Holds for Surface Mean Curvature Flow in Bounded-Geometry 3-Manifolds Over Finite Time* (Dave Goel, 2026).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Geometric Foundations (`F1`–`F5`)
- `CurvedMCFMult1/F1_BoundedGeometry3Manifold.lean`: Smooth Riemannian 3-manifold `(N³, g)`, Levi-Civita connection, Riemann and sectional curvature, covariant derivatives, injectivity radius, bounded-geometry conditions `(1.1)`–`(1.3)`, and concrete Euclidean `E3` witness.
- `CurvedMCFMult1/F2_EmbeddedSurfaceAndMCF.lean`: Smooth embedded surfaces, tangent/normal subspaces, second fundamental form, mean curvature, genus, smooth MCF, and concrete flat-plane and shrinking-sphere witnesses in `E3`.
- `CurvedMCFMult1/F3_WeakSetFlowAndRloc.lean`: Weak set flows (`IsWeakSetFlow`), regular/singular slices, capped local regularity scale `rLoc` (Def. 2.1), separation function `sepFun` (Def. 3.1), and smoothed local scale `rLocSmooth` (eq. `(4.1)`).
- `CurvedMCFMult1/F4_VarifoldsBrakkeAndAlmostReg.lean`: Integral 2-varifolds, first variation, generalized mean curvature, curved backward heat kernel `wKernel`, quartic cutoff `psiCutoff`, localized Gaussian area `ThetaTilde`, scale-invariant `ThetaHat`, Brakke flows, and bounded almost-regular MCF (Def. 2.3).
- `CurvedMCFMult1/F5_BlowupsShrinkersDimensionAndMainStatements.lean`: Parabolic spacetime metric, Hausdorff dimension `parabolicDimH`, upper Minkowski dimension `parabolicUpperDimM`, self-shrinkers, blow-up limits, separated ends, and verbatim statements `Statement_Thm11` through `Statement_Thm15`.

## 2. Core Pillars (`P1_0`–`P1_5`)
- `CurvedMCFMult1/P1_0_RiemannianBridge.lean`: Surface-frame calculus, geodesic-sphere MCF interface (`HasShortTimeGeodesicSphereMCF`), and concrete `E3` geodesic-sphere witnesses.
- `CurvedMCFMult1/P1_1_Prop25Supersol.lean`: Quintic-Hermite `C²` cutoff (`SmoothCutoffProfile`), conjugate-heat supersolution `prop25_pointwise_supersol` (Prop. 2.5(1)–(2)), cutoff Young absorption, and geodesic-sphere bounds `(7.4)`.
- `CurvedMCFMult1/P1_2_Lem24AndProp26.lean`: Exact Brakke monotonicity identity (Lem. 2.4) and scale-invariant curved monotonicity, global ceiling, quadratic area-ratio, and parabolic rescaling invariance (Prop. 2.6(1)–(3)).
- `CurvedMCFMult1/P1_3_Lem22RlocLip.lean`: Strict convexity, spacetime parabolic Lipschitz bound, and linear parabolic rescaling of `rLoc` (Lem. 2.2).
- `CurvedMCFMult1/P1_4_Lem27LocalGaussBonnet.lean`: Coarea averaging, Simon iteration absorption, slice `|A|²` bound, and logarithmic spacetime bound (Lem. 2.7).
- `CurvedMCFMult1/P1_5_Lem71Barriers.lean`: Empty-ball barrier, finite speed of propagation, compact time-slabs, and isolated-dust extinction (Lem. 7.1(1)–(3)).

## 3. Separation, Smoothed Scale, and Theorem 1.1 (`P2_0`–`P2_6`)
- `CurvedMCFMult1/P2_0_ExternalLitAndPart1Wiring.lean`: Direct wiring of `lem27_slice_A2_bound_wired` and `prop26_global_ceiling_wired`, parabolic Vitali covering, and `HasClassicalShortTimeMCF`.
- `CurvedMCFMult1/P2_1_Thm34SepEvol.lean`: `r_loc ≤ s`, two-point Jacobi ramp/trigonometric cancellation, Theorem 3.4 general and `Sec_g ≥ 0` corollary, and concrete `E3` witness.
- `CurvedMCFMult1/P2_2_Sec4SmoothedRlocAndDistVisc.lean`: Lemma 4.1 (`rLocSmooth` bounds, rescaling, plane-drop derivative) and Lemma 4.2 shift-preservation and distributional viscosity supersolution conditional on `BK24Lem226LocalChartInput`.
- `CurvedMCFMult1/P2_3_Sec5OverlapAndIntegral.lean`: Lemma 5.4 super-exponential tail decay, Claim 5.9 bounded overlap, and Theorem 5.3 integral assembly.
- `CurvedMCFMult1/P2_4_Sec6CutoffAndDrop.lean`: Global cutoff `η` (Lem. 6.1), singular-safe `ℝ≥0∞` modified separation `SIntegrandENN` (Lem. 6.4), `S`-variation (Lem. 6.6), single-step bound (Prop. 6.7), and drop/majorant (Prop. 6.8, Claim 6.9).
- `CurvedMCFMult1/P2_5_Sec6DyadicAndShellSums.lean`: Claims 6.10–6.11, dyadic excess iteration, regular-time telescoping chain, universal `r₀`-independent shell sum, and Step 5 linear recurrence envelope.
- `CurvedMCFMult1/P2_6_Thm11MainLogAndCor612.lean`: Unified short/long-horizon envelope, singular-time monotone convergence (`thm11_step6_singular_time_mct_enn`), closed-form constant continuity/monotonicity (`thm11_explicit_constant_continuous_mono`), verbatim `thm11_main_log_verbatim`, unconditional `E3` witness `thm11_emptyFlow_E3`, and Corollary 6.12(1)–(2).

## 4. Compactness, Multiplicity One, Stratification, and Uniqueness (`P3_0`–`P3_4`)
- `CurvedMCFMult1/P3_0_ExtLitAndSharedTools.lean`: Typed cited external-literature interfaces (`BK24Lem217ConnectedShrinker`, `BK24Lem218MinimalSurfaceBlowdown`, `CHH22EntropyGapAndWhiteGap`, `HW23Thm15QuantitativeAvoidance`, `Goe26Thm14Uniqueness`), `Statement_Thm15_Part2_Lojasiewicz`, and `rInvSqENN`.
- `CurvedMCFMult1/P3_1_Thm12Compactness.lean`: Three compactness subcases, finite-cover bound, Claims 7.2–7.4, `LocalSmoothMultOneSliceConv`, and verbatim `thm12_case1_with_reg_smooth` and `thm12_case2_with_reg_smooth`.
- `CurvedMCFMult1/P3_2_Thm13MultOneAndEnds.lean`: Rescaled intervals, self-similar all-time regularity, Part `(2)` derived from Part `(1)` and `[BK24, Lem. 2.18]`, planar shrinker ODE first integral, cylindrical-end finiteness and FTC separation, and verbatim `thm13_mult_one_verbatim`.
- `CurvedMCFMult1/P3_3_Thm14QuantStratAndSingDim.lean`: Proposition 7.5 congruence and Minkowski cover bounds, first-principles Mathlib parabolic Hausdorff and upper Minkowski dimension bridges, closedness and countability of `S_ng`, and verbatim `thm14_sing_dim_verbatim`.
- `CurvedMCFMult1/P3_4_Thm15UniquenessAndWitnesses.lean`: Terminal point-picking, closed-endpoint avoidance at `t = T`, verbatim `thm15_full_all3_parts` (discharging all 5 hypotheses of `[Goe26, Thm. 1.4]` with zero new own-paper bridges), and unconditional `E3` witnesses `all_emptyFlow_witnesses_E3`.

## 5. Verification Checks
- `Lean 4 (v4.37.1)`: Runs Lean's kernel over all 23 modules and both axiom-audit files (`PrintAxioms.lean` and `PrintAxioms_All.lean`), confirming zero errors, zero warnings, zero `sorry`, and zero custom axioms (`226/226` declarations depend only on Lean's three standard foundational axioms).
- `nanoda` (`nanoda_bin` bundled with Lean `4.37.1` and standalone `nanoda 0.4.32`): Independent kernel re-checker run over full `leanexport` exports of all `226/226` declarations, providing two builds of one independent checker implementation verifying type correctness and axiom hygiene.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0.
