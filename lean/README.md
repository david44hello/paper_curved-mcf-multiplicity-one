<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda.**

Partial formalization only (full main theorems forthcoming; scope listed below). All 21 library modules (`67/67` declarations in `PrintAxioms_All.lean`) compile in Lean 4 (`v4.37.1`) from Lean's three standard axioms with zero custom axioms and zero `sorry`, and are independently checked by `nanoda` (`nanoda 0.4.32` and bundled `nanoda_bin`).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | every proof step checked by Lean's kernel (`v4.37.1`, 67 declarations) | passed |
| nanoda | a second proof checker, written independently, agrees with Lean (`nanoda 0.4.32`) | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_curved-mcf-multiplicity-one/
<!-- LIVE-LINKS-END -->

# CurvedMCFMult1 — Lean 4.37.1 Formalization (Core Pillars, Architecture & Concrete Witnesses)

**Paper:** *Ilmanen's (1995) Multiplicity One Conjecture Holds for Surface Mean Curvature Flow in Bounded-Geometry 3-Manifolds Over Finite Time* (Dave Goel, 2026).
**Toolchain:** Lean `4.37.1` + Mathlib `v4.37.1`.
**Verification Status:** `21` library modules (`12,211` lines), `0` `sorry`, `0` custom `axiom` declarations, `autoImplicit = false`, `PrintAxioms_All.lean` verified (`67/67` declarations depend strictly on `[propext, Classical.choice, Quot.sound]`), and dual independent kernel verification (`nanoda_bin` and `nanoda 0.4.32`) PASS `50/50` (`exit=0`) across 25 key theorems and witnesses.

See `WHAT_TO_READ.md` for a quick module-by-module reading guide.

---

## Scope & Honest Separation of Proved Pillars vs. Parameterized Interfaces

Because Mathlib `v4.37.1` does not yet contain Riemannian manifolds with Levi-Civita connection, Jacobi fields, injectivity radius, Brakke varifolds, or Allard regularity, this repository clearly separates **unconditionally proved self-contained theorems and concrete witnesses** from **parameterized proof-architecture modules**:

1. **Unconditionally Proved Core Pillars & Concrete Witnesses (`0` `sorry`, `0` custom `axiom`, dual `nanoda` verified):**
   - **Proposition 2.5(1)–(2)** (`CurvedMCFMult1/Prop25Supersol.lean`): Concrete quintic-Hermite `C²` `canonicalCutoff`, exact `(2.12)` identity, pointwise supersolution `□_g^* w ≥ ‖H+V‖^2 w`, universal `C_cut = 8000` cutoff Young absorption with zero `H_g`/`A_M` leak, product-rule bridge `(2.13)`, geodesic-sphere bounds `(7.4)`.
   - **Proposition 2.6(1)–(3)** (`CurvedMCFMult1/Prop26Monotonicity.lean`, `CurvedMCFMult1/Lem24AndProp26Full.lean`): Scale-invariant curved monotonicity with a.e. regular-time slice integrability, non-circular global ceiling independent of `T`, local quadratic area-ratio `4π e^{1/4} A ρ^2`, integral-level `ThetaHat` parabolic rescaling invariance, and `τ ↓ 0` tail decay.
   - **Lemma 2.2** (`CurvedMCFMult1/Lem22RlocLip.lean`): Strict convexity `≥ 0.96 / 0.98`, spacetime Lipschitz regularity `|r_loc(x,t) - r_loc(x',t')| ≤ d(x,x') + √|t-t'|`, and linear parabolic rescaling.
   - **Lemma 7.1(1)–(3)** (`CurvedMCFMult1/Lem71Barriers.lean`): Empty-ball barrier (`q = p` recentering), finite speed of propagation (`1 + ⌈6t/r₀²⌉`), compact time slabs, and two-center isolated dust extinction.
   - **Section 6 Dyadic Analytic Core** (`CurvedMCFMult1/Sec6DyadicCore.lean`): Dyadic excess recursion `E_g(s)`, `e^{0.4} < 2` iteration, regular-time telescoping chain, pointwise `(6.20)`, linear recurrence envelope, and universal `r₀`-independent shell sum `≤ 96375 λ²`.
   - **Concrete Non-Empty Witnesses:**
     - `CurvedMCFMult1/WitnessShrinkingSphere.lean` (`446` L): Flat `E3` shrinking round 2-sphere instantiating `BoundedGeomData`, `SurfaceFrameAt`, `Prop 2.5(1)–(2)`, `WeakSetFlowData` (via 1D IVT great-circle avoidance), and `Lem 7.1(1)–(2)`.
     - `CurvedMCFMult1/WitnessBrakkeSphere.lean` (`2,508` L): Full spherical-coordinates divergence-theorem + dominated-differentiation + 1D FTC proof of `shrinkingSphere_brakke_psiW`, instantiating `shrinkingSphereBrakkeFlow : CurvedBrakkeFlowData flatR3Geom canonicalCutoff` and firing `prop26_monotonicity` directly (`witness_prop26_monotonicity_on_shrinking_sphere`).
     - `CurvedMCFMult1/RegistryChallenge.lean`: `K₀ = 1/100 > 0, r₀ = 1` tests of `Prop 2.5(1)–(2)` and `(7.4)` on `E3` at the flat Hessian and both saturated curved Hessian-comparison boundaries `2 - K₀ r²` and `2 + K₀ r²`.

2. **Parameterized Proof-Architecture & Analytic Sub-Theorems (Conditional on Typed Riemannian/Brakke/PDE Interfaces):**
   - `CurvedMCFMult1/Lem27LocalGaussBonnet.lean`: Coarea averaging, Simon iteration absorption `f(R/2) ≤ 2 M`, and `log(τ₂/τ₁)` spacetime bound (abstracting slice Gauss–Bonnet / Willmore inequalities as hypotheses).
   - `CurvedMCFMult1/Thm34SepEvol.lean`: Step 3–4 ramp/trigonometric cancellation and `Sec_g ≥ 0` corollary (abstracting Gauss's Lemma, Synge's second variation, and Index Lemma in `RescaledSepViscosityData`).
   - `CurvedMCFMult1/Sec4SmoothedRloc.lean`: `Lem 4.1(a),(c)` and `Lem 4.2` concrete `(i)–(iv)` shift-preservation proofs + partition-of-unity Bochner/interval integral assembly conditional on `BK24Lem226LocalChartInput`.
   - `CurvedMCFMult1/Sec5OverlapAndIntegral.lean`, `Sec6SFuncAndDrop.lean`, `Thm11MainLog.lean`, `Stage1Assembly.lean`: Combinatorial overlap (`Claim 5.9`), tail increment floor, `S`-functional algebra, singular-safe `ℝ≥0∞` Step-6 MCT (`thm11_step6_singular_time_mct_enn`, eliminating `Real.log 0 = 0` and proving `0 < r_loc` a.e. on `{ψ > 0}`), and `Cor 6.12` parabolic rescaling invariance (conditional on `Stage1Step5To6Bridge` for regular-time Step 1–5 bounds).
   - `CurvedMCFMult1/Sec7Compactness.lean`, `Sec7MultOneAndEnds.lean`, `Sec7StratAndUniqueness.lean`: Analytic, ODE, combinatorial, and topological engines for Theorems 1.2–1.5 (`Claims 7.2–7.4` including singular-safe `rInvSqENN` `claim72_b_mct_delta_zero` proving `0 < r_inf` a.e. via `ae_lt_top`; self-similar regularity, planar shrinker first-integral ODE `κ e^{-|γ|^2/4} ≡ c₀`, `L_cyl` finiteness, FTC geodesic separation; cone-splitting time-shift algebra, mod-`K₂` telescoping, binomial/Minkowski bounds, closedness & countability of `S_ng`; terminal point-picking `|A| ≤ 2 λ_k`, `[HW23, Thm. 15]` closed-endpoint avoidance, and concrete discharge of `[Goe26, Thm. 1.4]` Hyps `(1)`, partial `(2)`, and `[0, T)` part of `(3)` — with Hyps `(4)–(5)`, terminal `t = T` measure extension, and conclusions `(1)–(3)` explicitly parameterized).

---

## External Literature Inputs (Zero Custom `axiom`s)

Every external theorem referenced is passed explicitly as a typed structure argument:
1. **`[BK24, Lemma 2.26]`** (`BK24Lem226LocalChartInput` in `CurvedMCFMult1/Sec4SmoothedRloc.lean`) — Local-chart distributional viscosity supersolution lemma with concrete Mathlib hypotheses `(i)–(iv)`, `0 ≤ χ_α`, `0 ≤ v`, and abstract `viscSuperZero`.
2. **`[HW23, Theorem 15]`** (`HW23QuantitativeAvoidanceInput` in `CurvedMCFMult1/Sec7StratAndUniqueness.lean`) — Quantitative curved weak-set-flow avoidance in dim 3 between two genuine weak set flows `W, Sigma : WeakSetFlowData G` (with compact slices on `Sigma`) and exponent `-2 K₀` for `|Sec_g| ≤ K₀`.
3. **`[Goe26, Theorem 1.4]`** (`Goe26Thm14UniquenessInput` in `CurvedMCFMult1/Sec7StratAndUniqueness.lean`) — The author's prior preprint (*Tangent flows are unique at all singular times in surface mean curvature flow*, `doi:10.5281/zenodo.25612353`, Dec. 2026). Hypotheses `(1)`, partial `(2)`, and `[0, T)` part of `(3)` are discharged concretely from proved theorems in this repository; Hypotheses `(4)–(5)`, terminal `t = T` extension, and conclusions `(1)–(3)` are parameterized.

---

## Build & Verification

```bash
lake build CurvedMCFMult1
lake env lean PrintAxioms_All.lean
```
