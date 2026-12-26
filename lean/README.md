<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 (v4.37.1) and nanoda (bundled toolchain `nanoda_bin` and standalone `nanoda 0.4.32`, full export kernel check passed across all 226 exported declarations).**
Foundations, core analytic and geometric pillars, parabolic dimension bridges, and concrete Euclidean and curved witnesses are proved unconditionally; the top-level main theorems covering all 15 clauses of Theorems 1.1–1.5 (`thm11_main_log_verbatim`, `thm11_explicit_constant_continuous_mono`, `thm12_case1_with_reg_smooth`, `thm12_case2_with_reg_smooth`, `thm13_mult_one_verbatim`, `thm14_sing_dim_verbatim`, `thm15_full_all3_parts`) are proved conditional on cited theorems from the literature and four openly disclosed geometric-to-analytic assembly structures representing Riemannian/Brakke compactness and blow-up steps of this paper's own proof not yet formalized in Mathlib v4.37.1 (zero custom Lean `axiom` declarations).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 (`v4.37.1`) | All 23 library modules (`14,082` library lines) and axiom-audit files build cleanly (`0` errors, `0` warnings, `0` `sorry`, `0` custom `axiom`, `226/226` exported declarations depend only on Lean's three standard foundational axioms) | passed |
| `nanoda` (bundled `nanoda_bin` and standalone `0.4.32`) | Independent kernel export check over all `226/226` exported theorems, pillars, and concrete witnesses (two builds of one independent checker implementation) | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_curved-mcf-multiplicity-one/
<!-- LIVE-LINKS-END -->

# CurvedMCFMult1 — Lean 4.37.1 Formalization

**Paper:** *Ilmanen's (1995) Multiplicity One Conjecture Holds for Surface Mean Curvature Flow in Bounded-Geometry 3-Manifolds Over Finite Time* (Dave Goel, 2026).
Theorem numbers as in version 1 of the paper.
The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_curved-mcf-multiplicity-one).
Lean 4 source: https://github.com/david44hello/paper_curved-mcf-multiplicity-one/tree/main/lean
**Toolchain:** Lean `4.37.1` + Mathlib `v4.37.1` (`autoImplicit = false`, `relaxedAutoImplicit = false`).
**Verification Status:** `23` library modules (`14,082` library lines; `14,427` total Lean lines including root module and axiom checks), `0` errors, `0` warnings, `0` `sorry`, `0` custom `axiom` declarations, `PrintAxioms.lean` and `PrintAxioms_All.lean` verified (`226/226` exported declarations depend only on Lean's three standard foundational axioms), and dual `nanoda` independent kernel verification (`nanoda_bin` bundled with Lean `4.37.1` and standalone `nanoda 0.4.32`) passed over all `226/226` exported declarations.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a module-by-module reading guide and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the full clause-by-clause mapping against version 1 of the paper.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

---

## Scope and Honest Separation of Unconditional Proofs vs. Disclosed Assembly Bridges

Because Mathlib `v4.37.1` does not yet provide a library of smooth Riemannian 3-manifold comparison geometry (Jacobi fields, Synge's second variation, Index Lemma), curved Brakke compactness, Allard regularity, or quantitative cone-splitting blow-up extraction, this formalization explicitly separates **unconditionally proved foundations, analytic/geometric pillars, dimension bridges, and concrete witnesses** from **top-level main theorems parameterized by cited literature and four openly disclosed geometric-to-analytic assembly bridges**:

### 1. Unconditionally Proved Foundations, Core Pillars, Dimension Bridges, and Concrete Witnesses

- **Genuine Mathlib Geometric Foundations (`CurvedMCFMult1/F1_BoundedGeometry3Manifold.lean` – `F5_BlowupsShrinkersDimensionAndMainStatements.lean`):** Smooth 3-manifold with Riemannian metric, Levi-Civita connection, Riemann and sectional curvature, covariant derivatives, injectivity radius, bounded-geometry conditions `(1.1)`–`(1.3)`, embedded surfaces, second fundamental form, mean curvature, smooth MCF, weak set flows, capped local scale `r_loc`, separation function `s`, smoothed scale `r̃_loc`, integral 2-varifolds, Brakke flows, almost-regular flows, parabolic spacetime metric, Hausdorff and upper Minkowski dimensions, self-shrinkers, blow-up limits, and verbatim statements of Theorems `1.1`–`1.5`, together with concrete compiled non-vacuous witnesses on Euclidean `ℝ³` (flat plane, shrinking round 2-sphere, empty flow).
- **Proposition 2.5(1)–(2) (`CurvedMCFMult1/P1_1_Prop25Supersol.lean`):** Quintic-Hermite `C²` cutoff (`SmoothCutoffProfile`), exact conjugate-heat identity `(2.12)`, pointwise supersolution `□_g* w ≥ ‖H + V‖² w`, universal cutoff Young absorption with zero mean-curvature leak, product-rule bridge `(2.13)`, and geodesic-sphere bounds `(7.4)`, instantiated on Euclidean `ℝ³` and on saturated curved Hessian-comparison boundaries.
- **Lemma 2.4 & Proposition 2.6(1)–(3) (`CurvedMCFMult1/P1_2_Lem24AndProp26.lean`, `P2_0_ExternalLitAndPart1Wiring.lean`):** Scale-invariant curved Gaussian monotonicity, non-circular global ceiling independent of `T`, local quadratic area-ratio bound, integral-level parabolic rescaling invariance, and `τ ↓ 0` tail decay.
- **Lemma 2.2 (`CurvedMCFMult1/P1_3_Lem22RlocLip.lean`):** Strict convexity, spacetime parabolic Lipschitz regularity of `r_loc`, and linear parabolic rescaling directly on `Foundations.rLoc`.
- **Lemma 2.7 (`CurvedMCFMult1/P1_4_Lem27LocalGaussBonnet.lean`, `P2_0_ExternalLitAndPart1Wiring.lean`):** Pure-`K₀` coarea averaging, Simon iteration absorption, slice `|A|²` bound, and logarithmic spacetime curvature integral bound.
- **Lemma 7.1(1)–(3) (`CurvedMCFMult1/P1_5_Lem71Barriers.lean`):** Empty-ball barrier, finite speed of propagation, compact time-slabs, and isolated-dust extinction directly on `Foundations.IsWeakSetFlow`.
- **Sections 3–6 Analytic Engines (`CurvedMCFMult1/P2_1_Thm34SepEvol.lean` – `P2_6_Thm11MainLogAndCor612.lean`):** Pointwise `r_loc ≤ s`, two-point Jacobi ramp/trigonometric cancellation and `Sec_g ≥ 0` Theorem 3.4 corollary, Lemma 4.1 & Lemma 4.2 shift-preservation proofs, parabolic Vitali covering and Claim 5.9 bounded overlap, Theorem 5.3 integral assembly, singular-safe `ℝ≥0∞` modified separation `SIntegrandENN` (Lemma 6.4), Lemma 6.6 `S`-variation, Proposition 6.7–6.8 drop/majorant, Claims 6.10–6.11 dyadic excess recursion, regular-time telescoping chain, universal `r₀`-independent shell sum, Step 5–6 envelope, singular-time monotone convergence (`thm11_step6_singular_time_mct_enn`), closed-form constant continuity/monotonicity (`thm11_explicit_constant_continuous_mono`), and Corollary 6.12(1)–(2) parabolic rescaling invariance.
- **Section 7 Analytic, ODE, Dimension, and Uniqueness Engines (`CurvedMCFMult1/P3_1_Thm12Compactness.lean` – `P3_4_Thm15UniquenessAndWitnesses.lean`):** Three compactness subcases, finite-cover bound, Claims 7.2–7.4 (`rInvSqENN` monotone convergence, Fatou spacetime bound, 1D right-isolated countability and countable exhaustion), self-similar all-time regularity, direct derivation of Theorem 1.3(2) from Theorem 1.3(1) and `[BK24, Lem. 2.18]`, planar shrinker ODE first integral (`κ ≡ 0`), cylindrical-end finiteness and geodesic FTC separation, Proposition 7.5 cone-splitting congruence/Minkowski cover bounds, first-principles Mathlib parabolic Hausdorff and upper Minkowski dimension bridges (`parabolicUpperDimM_le_of_cover_bound`, `parabolicDimH_le_of_cover_bound`, `parabolicDimH_le_of_compact_exhaustion`, `parabolicDimH_eq_zero_of_countable`), closedness and countability of `S_ng`, terminal point-picking, closed-endpoint avoidance at `t = T`, discharge of all 5 hypotheses of `[Goe26, Thm. 1.4]`, and unconditional `E3` empty-flow witnesses for all main statements (`all_emptyFlow_witnesses_E3`).

### 2. Top-Level Main Theorems (15/15 Clauses) and Openly Disclosed Own-Paper Assembly Bridges

All 15 printed clauses of Theorems `1.1`–`1.5` in version 1 of the paper are stated and proved on `Foundations` (`F1`–`F5`). Four openly disclosed assembly structures supply geometric-to-analytic steps of this paper's own proof that require Riemannian comparison geometry, Brakke compactness, or blow-up extraction not yet available in Mathlib `v4.37.1`:

1. **`Thm11AssemblyData` (`CurvedMCFMult1/P2_6_Thm11MainLogAndCor612.lean`, used by `thm11_main_log_verbatim`):** Supplies regular-time geometric blow-up and weak Radon truncation approximation (`hReg_three_regimes`, `hReg_approx_weak_trunc`) into the genuinely proved Step 5–6 dyadic envelope, regular-to-singular passage (`le_of_tendsto` + `thm11_step6_singular_time_mct_enn`), and short-horizon bound.
2. **`Thm12Case1AssemblyData` & `Thm12Case2AssemblyData` (`CurvedMCFMult1/P3_1_Thm12Compactness.lean`, used by `thm12_case1_with_reg_smooth` and `thm12_case2_with_reg_smooth`):** Supply curved Brakke compactness (`[Ilm94]`, `[HW23, Thm. 34]`), Arzelà–Ascoli slice lower semicontinuity, and post-dust cover extraction (`cover_data`, `hFatou_feed`, `E_exhaust`, `hInter_reg`) into the proved `thm12_part_a_ennreal_bound`, `claim72_cd_fatou_spacetime`, `claim74_open_union_full_measure`, `claim74_countable_exhaustion_full_measure`, and `lem71_compact_slab`.
3. **`Thm13AssemblyData` (`CurvedMCFMult1/P3_2_Thm13MultOneAndEnds.lean`, used by `thm13_mult_one_verbatim`):** Supplies weak-Radon uniqueness and positive-reach end-classification blow-up extraction (`blowup_thm12`, `tangent_nonempty_and_genus`) into `thm13_mult_one_verbatim`, while Part `(2)` is proved directly from Part `(1)` and `[BK24, Lem. 2.18]` with zero extra assembly bridges, and Part `(3)` connectedness is discharged directly via `[Bre16]`, `[CHHW22]`, and `[BK24, Lem. 2.17]`.
4. **`Thm14AssemblyData` (`CurvedMCFMult1/P3_3_Thm14QuantStratAndSingDim.lean`, used by `thm14_sing_dim_verbatim`):** Supplies curved cone-splitting blow-up compactness and backward-isolation blow-up limits (`qstrat_cover_S`, `qstrat_cover_Sng`, `hSng_eq_inter`, `hBackIso`) into the proved `prop75_minkowski_covering_bound`, `parabolicUpperDimM_le_of_cover_bound`, `parabolicDimH_le_of_cover_bound`, `parabolicDimH_le_of_compact_exhaustion`, `thm14_b_Sng_closed`, `thm14_b_countable_from_backward_isolation`, and `parabolicDimH_eq_zero_of_countable`.

*(Note: `Thm15AssemblyData` in `CurvedMCFMult1/P3_4_Thm15UniquenessAndWitnesses.lean` inherits `D13 : Thm13AssemblyData` and exact Brakke monotonicity input `RawBrakkePsiWData`, while adding zero new own-paper compactness/cone-splitting bridges: `thm15_full_all3_parts` discharges all 5 hypotheses of cited `[Goe26, Thm. 1.4]` directly from `F1`, `lem71_compact_slab`, `thm15_closed_support_avoidance_at_T`, `prop26_global_ceiling_wired`, `prop26_area_ratio`, and `thm13_mult_one_verbatim`.)*

### 3. Statement-Precision Caveats

Two clauses have explicit scope refinements compared to the printed TeX prose of version 1:
- **Theorem 1.1(b) (`thm11_explicit_constant_continuous_mono`):** Proves continuity and monotonicity in `T ∈ (0, ∞)` for the closed-form constant `thm11Constant`; monotone dependence on `K₀, r₀⁻¹, M_wt, A, Δ⁻¹, c₀⁻¹, c̃₀⁻¹` is explicit in the closed formula, while continuous `C²`-dependence of `c₀, M_wt, A` on the initial hypersurface `M₀` enters through `HasClassicalShortTimeMCF`.
- **Theorem 1.5(2) (`Statement_Thm15_Part2_Lojasiewicz`):** Formalizes growing-aperture graphicality (`R_ap τ → ∞`) and polynomial `C⁰` normal-graph decay (`C (1 + τ)^(-γ)`), without encoding the paper's specific `c₀ √(log τ)` aperture formula or the auxiliary `(Ẽ(τ), b(τ), x(τ), L²(K_obs))` exponent `p / (1 - 2p)`.

---

## External Literature Inputs (Zero Custom `axiom` Declarations)

All cited external results are passed explicitly as typed Lean structure parameters (never declared as custom `axiom`s):
1. **`[BK24, Lemma 2.26]`** (`BK24Lem226LocalChartInput` in `CurvedMCFMult1/P2_2_Sec4SmoothedRlocAndDistVisc.lean`): R. Bamler, B. Kleiner, *On the multiplicity one conjecture for mean curvature flows of surfaces*, arXiv:2312.02106 (2024).
2. **`[BK24, Lemma 2.17]` & `[Bre16]` / `[CHHW22]`** (`BK24Lem217ConnectedShrinker` in `CurvedMCFMult1/P3_0_ExtLitAndSharedTools.lean`): Connectedness of finite-genus embedded self-shrinkers in `ℝ³`.
3. **`[BK24, Lemma 2.18]`** (`BK24Lem218MinimalSurfaceBlowdown` in `CurvedMCFMult1/P3_0_ExtLitAndSharedTools.lean`): Blow-down of a nontrivial complete embedded minimal surface in `ℝ³` produces multiplicity `≥ 2`.
4. **`[BW17]` / `[CHH22]` & `[Whi05]`** (`CHH22EntropyGapAndWhiteGap` in `CurvedMCFMult1/P3_0_ExtLitAndSharedTools.lean`): White's local regularity density gap and the Bernstein–Wang / Choi–Haslhofer–Hershkovits entropy gap above the round cylinder.
5. **`[HW23, Theorem 15]` & `[HW23, Theorem 34]`** (`HW23Thm15QuantitativeAvoidance` in `CurvedMCFMult1/P3_0_ExtLitAndSharedTools.lean`, and curved Brakke compactness referenced in `P3_1_Thm12Compactness.lean`): O. Hershkovits, B. White, *Avoidance for set-theoretic solutions of mean curvature flow*, Adv. Math. **434** (2023).
6. **`[Goe26, Theorem 1.4]`** (`Goe26Thm14Uniqueness` in `CurvedMCFMult1/P3_0_ExtLitAndSharedTools.lean`): D. Goel, *Tangent flows are unique at all singular times in surface mean curvature flow*, `doi:10.5281/zenodo.25612353` (2026). All 5 hypotheses are discharged concretely in `CurvedMCFMult1/P3_4_Thm15UniquenessAndWitnesses.lean`.
7. **Classical Smooth MCF Short-Time Existence** (`HasClassicalShortTimeMCF` in `CurvedMCFMult1/P2_0_ExternalLitAndPart1Wiring.lean`) and **Riemannian Geodesic-Sphere MCF** (`HasShortTimeGeodesicSphereMCF` in `CurvedMCFMult1/P1_0_RiemannianBridge.lean`).

What is not formalized directly in Mathlib `v4.37.1`: smooth Riemannian comparison geometry (Jacobi fields, Synge's second variation, Index Lemma), curved Brakke varifold compactness and Allard regularity, Wang's end-asymptotics classification, and quantitative cone-splitting blow-up compactness.

---

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which selects `leanprover/lean4:v4.37.1` from `lean-toolchain`), then run from `lean/`:

```bash
./scripts/check.sh
```

Expected output ends with:

```text
PASS: CurvedMCFMult1 verified cleanly.
```

Each `#print axioms` line in `PrintAxioms.lean` and `PrintAxioms_All.lean` reports only Lean's three standard foundational axioms, with zero `sorry` and zero custom `axiom` declarations.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0.
