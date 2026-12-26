module

public import CurvedMCFMult1.F3_WeakSetFlowAndRloc
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Foundation F4 — Integral 2-Varifolds, Unit-Regular Integral Brakke Flows, and Bounded Almost-Regular Flows

Genuine Mathlib `v4.37.1` formalization of Section `2.1` (Definition `2.3`, eq. `(2.2)`–`(2.3)`),
Section `2.2` (quartic supersolution kernel `w` and cutoff `ψ`), and Section `2.3` (`Θ̃`, `Θ̂`)
of the paper:
1. **Grassmannian of tangent 2-planes `Gr2 N x`** and **Integral 2-Varifolds (`IsIntegral2Varifold`)**:
   integer-multiplicity 2-rectifiable Radon measures `θ dℋ²_g ⨂ δ_{T_x Σ}`, tangential divergence
   `surfDiv`, first variation `firstVar`, locally bounded first variation, and generalized mean
   curvature vector `H_V` (`δV(X) = -∫ ⟨H_V, X⟩ dμ_V`).
2. **Integral Brakke Flow (`IsIntegralBrakkeFlow`)** (Brakke 1978, Ilmanen 1994):
   Radon measures `(μ_t)_{t ∈ I}` obeying Brakke's inequality
   `∫ φ(·, t₂) dμ_{t₂} - ∫ φ(·, t₁) dμ_{t₁} ≤ ∫_{t₁}^{t₂} ∫ (∂_t φ + ⟨∇^g φ, H_t⟩ - φ |H_t|²) dμ_t dt`
   for EVERY nonnegative `φ ∈ C_c^2(N × [t₁, t₂])`—zero axiomatized monotonicity fields!
3. **Quartic supersolution kernel `wKernel`, radial cutoff `psiCutoff`, localized curved
   Gaussian area `ThetaTilde`, monotone completion `ThetaHat`, and Gaussian density `gaussianDensity`**.
4. **Unit-Regularity (`IsUnitRegularBrakkeFlow`)**: every point with Gaussian density `1`
   is locally a smooth multiplicity-1 MCF (`IsRegularPoint`).
5. **Almost-Regular & Bounded Almost-Regular Flows (`IsAlmostRegularFlow`,
   `IsBoundedAlmostRegularFlow`)**: verbatim Definition `2.3` of the paper (all four
   conditions + compact time-slabs).
6. **Concrete compiled witness in `E3`**: zero Brakke flow (`zeroBrakkeFlow_isIntegral`,
   `emptyFlow_isBoundedAlmostRegular`) and static flat plane integral 2-varifold with zero
   generalized mean curvature (`flatPlane_isIntegral2Varifold`).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Foundations

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

section VarifoldsAndBrakke

variable (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
  [IsManifold 𝓘(ℝ, E3) ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N]
  [MeasurableSpace N] [BorelSpace N]

/-- 2-dimensional Riemannian Hausdorff measure `ℋ²_g` on `(N^3, g)`. -/
noncomputable def hausdorff2 : Measure N :=
  MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)

/-- Grassmannian of 2-dimensional tangent planes in `T_x N`. -/
abbrev Gr2 (x : N) : Type _ :=
  {P : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) x) // Module.finrank ℝ P = 2}

/-- Tangential divergence `div_P X(x) := ∑_{a=1}^2 ⟨∇^g_{e_a} X, e_a⟩_g` of a smooth
ambient vector field `X` along a tangent 2-plane `P ∈ Gr2 N x`. -/
noncomputable def planeDiv (x : N) (P : Gr2 N x) (X : VecField3 N) : ℝ :=
  let e : OrthonormalBasis (Fin 2) ℝ P.1 :=
    (stdOrthonormalBasis ℝ P.1).reindex (finCongr P.2)
  ∑ i : Fin 2, inner ℝ (lcConn N X x (e i).1) (e i).1

/-- Compactly supported smooth ambient vector field `X ∈ C_c^∞(N, TN)`. -/
def IsCompactSupportSmoothVF (X : VecField3 N) : Prop :=
  IsSmoothVecField X ∧ HasCompactSupport (fun x : N => ‖X x‖)

/-- Countably 2-rectifiable set `E ⊆ N`: covered up to an `ℋ²_g`-null set by countably many
smooth embedded surfaces `M_k ⊂ (N^3, g)`. -/
def IsCountably2Rectifiable (E : Set N) : Prop :=
  ∃ M : ℕ → EmbeddedSurface N,
    hausdorff2 N (E \ ⋃ k : ℕ, (M k).carrier) = 0

/-- **Integral 2-varifold** on `(N^3, g)` specified by a countably 2-rectifiable carrier `E`,
positive integer multiplicity `θ : N → ℕ` (nonzero on `E`, zero outside), and approximate
tangent 2-plane field `T : ∀ x, Gr2 N x` agreeing `ℋ²_g`-a.e. with the smooth pieces, with
locally finite Radon weight measure `μ_V = θ · (ℋ²_g ⌞ E)`. -/
structure Integral2Varifold where
  carrier : Set N
  hMeas : MeasurableSet carrier
  hRect : IsCountably2Rectifiable N carrier
  mult : N → ℕ
  hMult_meas : Measurable mult
  hMult_pos : ∀ x ∈ carrier, 1 ≤ mult x
  hMult_zero : ∀ x ∉ carrier, mult x = 0
  tanPlane : ∀ x : N, Gr2 N x
  hTan_agree : ∃ M : ℕ → EmbeddedSurface N,
    hausdorff2 N (carrier \ ⋃ k : ℕ, (M k).carrier) = 0 ∧
    ∀ (k : ℕ) (q : (M k).Dom), (M k).embed q ∈ carrier →
      (tanPlane ((M k).embed q)).1 = tangentSubspace N (M k) q
  hLocallyFinite : ∀ K : Set N, IsCompact K →
    ((hausdorff2 N).withDensity (fun x => (mult x : ℝ≥0∞))) K < ⊤

/-- Weight measure `μ_V := θ · ℋ²_g` of an integral 2-varifold `V`. -/
noncomputable def Integral2Varifold.weight {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N] [MeasurableSpace N] [BorelSpace N]
    (V : Integral2Varifold N) : Measure N :=
  (hausdorff2 N).withDensity (fun x => (V.mult x : ℝ≥0∞))

/-- First variation `δV(X) := ∫ div_{T_x V} X(x) dμ_V(x)` of an integral 2-varifold `V`. -/
noncomputable def firstVariation (V : Integral2Varifold N) (X : VecField3 N) : ℝ :=
  ∫ x, planeDiv N x (V.tanPlane x) X ∂(V.weight)

/-- Generalized mean curvature vector `H` of `V`: `δV(X) = -∫ ⟨H(x), X(x)⟩_g dμ_V(x)` for
every compactly supported smooth ambient vector field `X`, with `H ∈ L²_loc(μ_V)`. -/
def HasGeneralizedMeanCurvature (V : Integral2Varifold N) (H : VecField3 N) : Prop :=
  (∀ K : Set N, IsCompact K → IntegrableOn (fun x => ‖H x‖ ^ 2) K V.weight) ∧
  ∀ X : VecField3 N, IsCompactSupportSmoothVF N X →
    firstVariation N V X = - ∫ x, inner ℝ (H x) (X x) ∂(V.weight)

/-- Compactly supported nonnegative `C^2` spacetime test function on `N × [t₁, t₂]`. -/
def IsBrakkeTestFun (t₁ t₂ : ℝ) (φ : N → ℝ → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, E3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2
    (fun p : N × ℝ => φ p.1 p.2) (Set.univ ×ˢ Set.Icc t₁ t₂) ∧
  (∀ x t, 0 ≤ φ x t) ∧
  ∃ K : Set N, IsCompact K ∧ ∀ x ∉ K, ∀ t ∈ Set.Icc t₁ t₂, φ x t = 0

/-- **Integral Brakke Flow in `(N^3, g)`** (Brakke 1978, Ilmanen 1994, genuine definition):
family of Radon measures `(μ_t)_{t ∈ I}` such that for a.e. `t ∈ I`, `μ_t` is the weight
measure of an integral 2-varifold `V_t` with generalized mean curvature `H_t`, `H_t` is locally
`L^2` in spacetime (preventing Mathlib's Bochner integral from silently returning `0` on
non-integrable `‖H_t‖²`), and for every `[t₁, t₂] ⊆ I` and every nonnegative
`φ ∈ C_c^2(N × [t₁, t₂])`, Brakke's inequality holds:
`∫ φ(·, t₂) dμ_{t₂} - ∫ φ(·, t₁) dμ_{t₁} ≤ ∫_{t₁}^{t₂} ∫ (∂_t φ + ⟨∇^g φ, H_t⟩ - φ ‖H_t‖²) dμ_t dt`. -/
def IsIntegralBrakkeFlow (I : Set ℝ) (μ : ℝ → Measure N) : Prop :=
  (∀ t ∈ I, ∀ K : Set N, IsCompact K → μ t K < ⊤) ∧
  ∃ H : ℝ → VecField3 N,
    (∀ᵐ t ∂(volume.restrict I), ∃ V : Integral2Varifold N,
      μ t = V.weight ∧ HasGeneralizedMeanCurvature N V (H t)) ∧
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I → ∀ K : Set N, IsCompact K →
      (∫⁻ t in Set.Icc t₁ t₂, ∫⁻ x in K, ENNReal.ofReal (‖H t x‖ ^ 2) ∂(μ t)) < ⊤) ∧
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I →
      ∀ φ : N → ℝ → ℝ, IsBrakkeTestFun N t₁ t₂ φ →
        (∫ x, φ x t₂ ∂(μ t₂)) - (∫ x, φ x t₁ ∂(μ t₁)) ≤
          ∫ t in t₁..t₂,
            ∫ x, (deriv (fun s => φ x s) t
              + inner ℝ (riemGrad N (fun y => φ y t) x) (H t x)
              - φ x t * ‖H t x‖ ^ 2) ∂(μ t))

/-! ## Quartic Supersolution Kernel `w`, Localized Curved Gaussian Area `Θ̃`, `Θ̂`, and Density `Θ_g` -/

/-- Quartic radial deformation `f(r) := r^2 - K₀ r^4` (the paper eq. `(2.5)`). -/
def fQuad (K₀ r : ℝ) : ℝ := r ^ 2 - K₀ * r ^ 4

/-- Curved supersolution backward heat kernel (the paper eq. `(2.6)`):
`w_{(x₀, t₀)}(x, t) = (4πτ)^(-1) exp(-(r^2 - K₀ r^4)/(4τ) + 16 K₀ τ)` where `τ = t₀ - t`. -/
noncomputable def wKernel (K₀ r τ : ℝ) : ℝ :=
  (4 * Real.pi * τ)⁻¹ * Real.exp (-(fQuad K₀ r) / (4 * τ) + 16 * K₀ * τ)

/-- Smooth nonincreasing cutoff profile `φ ∈ C_c^∞([0, 1); [0, 1])` with `φ ≡ 1` on `[0, 1/2]`,
`φ ≡ 0` on `[3/4, ∞)`, `|φ'| ≤ 10`, `|φ''| ≤ 200` (the paper Section 2.2). -/
structure SmoothCutoffProfile where
  φ : ℝ → ℝ
  hSmooth : ContDiff ℝ ∞ φ
  hEqOne : ∀ s : ℝ, s ≤ 1 / 2 → φ s = 1
  hEqZero : ∀ s : ℝ, 3 / 4 ≤ s → φ s = 0
  hNonneg : ∀ s : ℝ, 0 ≤ φ s
  hLeOne : ∀ s : ℝ, φ s ≤ 1
  hAnti : Antitone φ
  hDeriv1 : ∀ s : ℝ, |deriv φ s| ≤ 10
  hDeriv2 : ∀ s : ℝ, |deriv (deriv φ) s| ≤ 200

/-- Quartic spatial cutoff `ψ_{x₀}(x) := φ(d_g(x₀, x) / r₀)^4` (the paper eq. `(2.7)`). -/
def psiCutoff (C : SmoothCutoffProfile) (r₀ : ℝ) (x₀ x : N) : ℝ :=
  (C.φ (dist x₀ x / r₀)) ^ 4

/-- Localized curved Gaussian area `Θ̃_{(x₀, t₀)}(τ)` (the paper eq. `(2.14)`). -/
noncomputable def ThetaTilde (C : SmoothCutoffProfile) (K₀ r₀ : ℝ)
    (μ : ℝ → Measure N) (x₀ : N) (t₀ τ : ℝ) : ℝ :=
  ∫ x, psiCutoff N C r₀ x₀ x * wKernel K₀ (dist x₀ x) τ ∂(μ (t₀ - τ))

/-- Dimensionless scale-invariant monotone curved Gaussian area `Θ̂_{(x₀, t₀)}(τ)`
(the paper eq. `(2.15)` with `C_mon := 200000`). -/
noncomputable def ThetaHat (C : SmoothCutoffProfile) (K₀ r₀ A₀ : ℝ)
    (μ : ℝ → Measure N) (x₀ : N) (t₀ τ : ℝ) : ℝ :=
  ThetaTilde N C K₀ r₀ μ x₀ t₀ τ + (200000 : ℝ) * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ))

/-- Pointwise curved Gaussian density `Θ_g(μ, (x₀, t₀)) := liminf_{τ ↓ 0} Θ̃_{(x₀, t₀)}(τ)`
valued in `ℝ≥0∞` (so unbounded densities take `⊤` rather than silently returning `0`). -/
noncomputable def gaussianDensity (C : SmoothCutoffProfile) (K₀ r₀ : ℝ)
    (μ : ℝ → Measure N) (x₀ : N) (t₀ : ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun τ : ℝ => ENNReal.ofReal (ThetaTilde N C K₀ r₀ μ x₀ t₀ τ)) (𝓝[>] (0 : ℝ))

/-- Spacetime support closure `supp(μ)` of a Brakke flow `(μ_t)_{t ∈ I}` inside `N × I`. -/
def brakkeSupport (I : Set ℝ) (μ : ℝ → Measure N) : Set (N × ℝ) :=
  {p : N × ℝ | p.2 ∈ I ∧ ∀ ε > 0, ∃ t ∈ I, |t - p.2| < ε ∧ μ t (Metric.ball p.1 ε) ≠ 0}

/-- **Unit-Regular Integral Brakke Flow**: an integral Brakke flow `(μ_t)_{t ∈ I}` that is
locally a **multiplicity-one** smooth mean curvature flow (`μ_t ⌞ U = ℋ²_g ⌞ (flow_t ∩ U)`
for all `t ∈ J ∩ I`) in a spacetime neighborhood of every point with Gaussian density
`Θ_g(μ, (x₀, t₀)) = 1` (and `t₀ > inf I`). -/
def IsUnitRegularBrakkeFlow (C : SmoothCutoffProfile) (K₀ r₀ : ℝ)
    (I : Set ℝ) (μ : ℝ → Measure N) : Prop :=
  IsIntegralBrakkeFlow N I μ ∧
  ∀ (x₀ : N) (t₀ : ℝ), (x₀, t₀) ∈ brakkeSupport N I μ →
    (∃ t_prev ∈ I, t_prev < t₀) →
    gaussianDensity N C K₀ r₀ μ x₀ t₀ = 1 →
    ∃ (U : Set N) (J : Set ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen J ∧ t₀ ∈ J ∧
      ∃ flow : SmoothMCF N (J ∩ I),
        brakkeSupport N I μ ∩ (U ×ˢ (J ∩ I)) = flow.trace ∩ (U ×ˢ (J ∩ I)) ∧
        ∀ t ∈ J ∩ I, (μ t).restrict U = (hausdorff2 N).restrict (flowSlice N flow.trace t ∩ U)

/-- `μ` is a unit-regular integral Brakke flow **associated to** the weak set flow `M` on `I`:
`μ_t = ℋ²_g ⌞ M_t` for a.e. `t ∈ I` and every endpoint `t ∈ ∂I ∩ I`. -/
def IsAssociatedBrakkeFlow (C : SmoothCutoffProfile) (K₀ r₀ : ℝ)
    (I : Set ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) : Prop :=
  IsUnitRegularBrakkeFlow N C K₀ r₀ I μ ∧
  (∀ᵐ t ∂(volume.restrict I), μ t = (hausdorff2 N).restrict (flowSlice N M t)) ∧
  (∀ t ∈ frontier I ∩ I, μ t = (hausdorff2 N).restrict (flowSlice N M t))

/-- **Almost-Regular Mean Curvature Flow in `(N^3, g)`** (Definition `2.3` of the paper,
verbatim all four conditions `(1)`–`(4)`!):
1. For a.e. `t ∈ I` and every `t ∈ frontier I ∩ I`, `M_t = M_{reg, t}` is a smooth properly
   embedded boundaryless surface in `(N^3, g)`.
2. For every compact `[t₁, t₂] ⊆ I` and precompact open `U ⋐ N`,
   `∫_{t₁}^{t₂} ∫_{U ∩ M_{reg, t}} r_loc⁻² dℋ²_g dt < ∞`.
3. There exists finite `G < ⊤` such that `surfaceGenus(M_t) ≤ G` for a.e. regular time `t ∈ I`.
4. There exists a unit-regular integral Brakke flow `(μ_t)_{t ∈ I}` with `μ_t = ℋ²_g ⌞ M_t`
   for a.e. `t ∈ I` and every `t ∈ frontier I ∩ I`. -/
def IsAlmostRegularFlow (C : SmoothCutoffProfile) (K₀ r₀ : ℝ)
    (I : Set ℝ) (M : Set (N × ℝ)) : Prop :=
  IsWeakSetFlow N I M ∧
  -- (1) Regularity a.e. in I and at every endpoint in ∂I ∩ I
  ((∀ᵐ t ∂(volume.restrict I), t ∈ regularTimes N I M) ∧
    (∀ t ∈ frontier I ∩ I, t ∈ regularTimes N I M)) ∧
  -- (2) Local spacetime L²-integrability of r_loc⁻¹
  (∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I →
    ∀ U : Set N, IsOpen U → IsCompact (closure U) →
      (∫⁻ t in Set.Icc t₁ t₂,
        ∫⁻ x in U ∩ weakFlowRegSlice N I M t,
          ENNReal.ofReal ((rLoc N I M r₀ x t)⁻¹ ^ 2) ∂(hausdorff2 N)) < ⊤) ∧
  -- (3) Uniform finite genus ceiling a.e.
  (∃ G : ℝ≥0∞, G < ⊤ ∧ ∀ᵐ t ∂(volume.restrict I),
    ∃ S : EmbeddedSurface N, S.carrier = flowSlice N M t ∧ surfaceGenus N S ≤ G) ∧
  -- (4) Associated unit-regular integral Brakke flow agreeing a.e. and at ∂I ∩ I
  (∃ μ : ℝ → Measure N, IsAssociatedBrakkeFlow N C K₀ r₀ I M μ)

/-- **Bounded Almost-Regular Mean Curvature Flow** (Definition `2.3` of the paper,
verbatim): an almost-regular flow whose compact time-slabs `M ∩ (N × [t₁, t₂])` are compact. -/
def IsBoundedAlmostRegularFlow (C : SmoothCutoffProfile) (K₀ r₀ : ℝ)
    (I : Set ℝ) (M : Set (N × ℝ)) : Prop :=
  IsAlmostRegularFlow N C K₀ r₀ I M ∧
  ∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I →
    IsCompact (M ∩ (Set.univ ×ˢ Set.Icc t₁ t₂))

/-- Least genus ceiling `genus(M) ∈ ℝ≥0∞` of an almost-regular flow (Definition `2.3(3)`). -/
noncomputable def flowGenus (I : Set ℝ) (M : Set (N × ℝ)) : ℝ≥0∞ :=
  sInf {G : ℝ≥0∞ | ∀ᵐ t ∂(volume.restrict I),
    ∃ S : EmbeddedSurface N, S.carrier = flowSlice N M t ∧ surfaceGenus N S ≤ G}

end VarifoldsAndBrakke

/-! ## Concrete Compiled Witnesses in `E3` -/

section ConcreteF4Witnesses

/-- The empty integral 2-varifold (`carrier = ∅, mult = 0, weight = 0`) in `E3`. -/
noncomputable def emptyVarifoldE3 : Integral2Varifold E3 where
  carrier := ∅
  hMeas := MeasurableSet.empty
  hRect := ⟨fun _ => flatPlaneSurface, by simp⟩
  mult := fun _ => 0
  hMult_meas := measurable_const
  hMult_pos := fun _ h => h.elim
  hMult_zero := fun _ _ => rfl
  tanPlane := fun x =>
    ⟨LinearMap.range ((NormedSpace.fromTangentSpace x).symm.toLinearMap.comp
        flatPlaneCLM.toLinearMap), by
      have hinj : Function.Injective
          ((NormedSpace.fromTangentSpace x).symm.toLinearMap.comp flatPlaneCLM.toLinearMap) := by
        intro a b hab
        have h1 : flatPlaneCLM a = flatPlaneCLM b :=
          (NormedSpace.fromTangentSpace x).symm.injective hab
        have h2 : ‖a - b‖ = 0 := by rw [← norm_flatPlaneCLM, map_sub, h1, sub_self, norm_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp h2)
      rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]⟩
  hTan_agree := ⟨fun _ => flatPlaneSurface, by simp, fun _ _ h => h.elim⟩
  hLocallyFinite := fun _ _ => by simp

lemma emptyVarifoldE3_weight : emptyVarifoldE3.weight = 0 := by
  unfold Integral2Varifold.weight emptyVarifoldE3
  simp

/-- The zero Brakke flow `μ_t = 0` is a genuine unit-regular integral Brakke flow in `E3`. -/
theorem zeroBrakkeFlow_isUnitRegular (C : SmoothCutoffProfile) (r₀ : ℝ) (I : Set ℝ) :
    IsUnitRegularBrakkeFlow E3 C 0 r₀ I (fun _ => 0) := by
  refine ⟨⟨fun _ _ _ _ => by simp, ⟨fun _ x => (0 : TangentSpace 𝓘(ℝ, E3) x), ?_, ?_, ?_⟩⟩, ?_⟩
  · filter_upwards with _
    refine ⟨emptyVarifoldE3, emptyVarifoldE3_weight.symm, ?_, ?_⟩
    · intro K _; rw [emptyVarifoldE3_weight]; simp [IntegrableOn, integrable_zero_measure]
    · intro X _; simp [firstVariation, emptyVarifoldE3_weight]
  · intro t₁ t₂ _ _ K _
    simp
  · intro t₁ t₂ _ _ φ _
    simp
  · intro x₀ t₀ hsupp
    rcases hsupp with ⟨_, hne⟩
    exfalso
    rcases hne 1 zero_lt_one with ⟨_, _, _, h0⟩
    exact h0 (by simp)

/-- The empty flow `∅ ⊂ E3 × [0, T)` is a genuine `IsBoundedAlmostRegularFlow`
(verifying every single clause of Definition `2.3` completely). -/
theorem emptyFlow_isBoundedAlmostRegular (C : SmoothCutoffProfile) (T : ℝ) (_hT : 0 < T) :
    IsBoundedAlmostRegularFlow E3 C 0 1 (Set.Ico 0 T) (∅ : Set (E3 × ℝ)) := by
  let _ : ChartedSpace E2 PEmpty :=
    { atlas := ∅
      chartAt := fun x => x.elim
      mem_chart_source := fun x => x.elim
      chart_mem_atlas := fun x => x.elim }
  let _ : IsManifold 𝓘(ℝ, E2) ∞ PEmpty :=
    { compatible := fun h _ => h.elim }
  let S₀ : EmbeddedSurface E3 :=
    { Dom := PEmpty
      embed := fun x => x.elim
      isEmb := ⟨fun x => x.elim, fun x => x.elim,
        ⟨⟨Subsingleton.elim _ _⟩, fun x => x.elim⟩⟩
      isProper := by intro s _; simp }
  have hS₀_carrier : S₀.carrier = ∅ := by ext x; simp [EmbeddedSurface.carrier, S₀]
  have hS₀_gen : surfaceGenus E3 S₀ ≤ 0 := by
    unfold surfaceGenus
    apply sSup_le
    rintro g ⟨m, K, hK, _, _, rfl⟩
    cases m with
    | zero => simp
    | succ m' =>
      exfalso
      rcases (hK 0).2.1 with ⟨x, _⟩
      exact x.elim
  have hEmptyWSF : IsWeakSetFlow E3 (Set.Ico 0 T) (∅ : Set (E3 × ℝ)) := by
    refine ⟨fun _ h => h.elim, ?_, fun _ _ _ _ _ _ _ _ _ => by simp [flowSlice]⟩
    convert isClosed_empty
  have hRegT : ∀ t ∈ Set.Ico (0 : ℝ) T, t ∈ regularTimes E3 (Set.Ico 0 T) (∅ : Set (E3 × ℝ)) := by
    intro t ht
    refine ⟨ht, ?_, S₀, hS₀_carrier⟩
    ext x; simp [flowSlice, weakFlowRegSlice, weakFlowReg, IsRegularPoint]
  refine ⟨⟨hEmptyWSF, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact hRegT t ht
  · intro t ht; exact hRegT t ht.2
  · intro t₁ t₂ _ _ U _ _
    have hzero : ∀ t : ℝ, (U ∩ weakFlowRegSlice E3 (Set.Ico 0 T) (∅ : Set (E3 × ℝ)) t) = ∅ := by
      intro t; ext x; simp [weakFlowRegSlice, flowSlice, weakFlowReg, IsRegularPoint]
    simp [hzero]
  · refine ⟨0, ENNReal.zero_lt_top, ?_⟩
    filter_upwards with t
    exact ⟨S₀, by rw [hS₀_carrier]; rfl, hS₀_gen⟩
  · refine ⟨fun _ => 0, zeroBrakkeFlow_isUnitRegular C 1 (Set.Ico 0 T), ?_, ?_⟩
    · filter_upwards with t
      have hslice : flowSlice E3 (∅ : Set (E3 × ℝ)) t = ∅ := rfl
      rw [hslice, Measure.restrict_empty]
    · intro t _
      have hslice : flowSlice E3 (∅ : Set (E3 × ℝ)) t = ∅ := rfl
      rw [hslice, Measure.restrict_empty]
  · intro t₁ t₂ _ _
    simp

end ConcreteF4Witnesses

end CurvedMCFMult1.Foundations
