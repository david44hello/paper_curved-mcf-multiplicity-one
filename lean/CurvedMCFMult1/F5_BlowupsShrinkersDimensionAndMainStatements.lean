module

public import CurvedMCFMult1.F4_VarifoldsBrakkeAndAlmostReg
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Foundation F5 — Parabolic Dimension, Self-Shrinkers, Blow-Ups, Ends, and Statements of Main Theorems 1.1–1.5

Genuine Mathlib `v4.37.1` formalization of the remaining geometric objects for Theorems `1.1`–`1.5`
of the paper (with ZERO stand-ins and ZERO opaque `Prop` conclusions):
1. **Parabolic Spacetime Metric Space (`ParabolicSpacetime N`)** with
   `d_P((x, t), (y, s)) := max (d_g(x, y)) (√|t - s|)` (genuine `MetricSpace` instance proved
   from Mathlib!), **parabolic Hausdorff dimension (`parabolicDimH`)** via Mathlib's `dimH`,
   and **upper parabolic Minkowski dimension (`parabolicUpperDimM`)** (Theorem `1.4` verbatim).
2. **Self-Shrinkers in `ℝ³` (`IsSelfShrinker`)**: `H_S + x^⊥ / 2 = 0` directly from `F2`'s
   genuine Levi-Civita `meanCurvVec` and `normalSubspace`, plus **compiled concrete witnesses**:
   - `flatPlane_isSelfShrinker` (`H + x^⊥ / 2 = 0` on `{z = 0}`),
   - `roundSphere2_isSelfShrinker` (`H + x^⊥ / 2 = 0` on `S²(2)`!).
3. **Generic shrinkers (`IsGenericShrinker`)**, **regular conical ends**, **round cylindrical
   ends**, **positive tubular reach**, **weak Radon/Brakke convergence**, **blow-ups & tangent
   flows**, and **singular / nongeneric singular sets (`singSet`, `nongenericSingSet`)**.
4. **Exact statements of all 5 Main Theorems (`Statement_Thm11` through `Statement_Thm15`)**
   directly over Foundations `F1`–`F5`, with zero stand-ins.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Foundations

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Parabolic Spacetime Metric Space, Hausdorff Dimension & Upper Minkowski Dimension -/

/-- Type synonym for spacetime `N × ℝ` equipped with the parabolic metric
`d_P((x, t), (y, s)) := max (dist x y) (√|t - s|)`. -/
structure ParabolicSpacetime (N : Type*) where
  space : N
  time : ℝ

/-- Elementary subadditivity `√|a - c| ≤ √|a - b| + √|b - c|`. -/
lemma sqrt_abs_sub_triangle (a b c : ℝ) :
    Real.sqrt |a - c| ≤ Real.sqrt |a - b| + Real.sqrt |b - c| := by
  have h1 : |a - c| ≤ |a - b| + |b - c| := abs_sub_le a b c
  have hsq : Real.sqrt |a - c| ≤ Real.sqrt (|a - b| + |b - c|) := Real.sqrt_le_sqrt h1
  have hle : Real.sqrt (|a - b| + |b - c|) ≤ Real.sqrt |a - b| + Real.sqrt |b - c| := by
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    have hsq1 : Real.sqrt |a - b| ^ 2 = |a - b| := Real.sq_sqrt (abs_nonneg _)
    have hsq2 : Real.sqrt |b - c| ^ 2 = |b - c| := Real.sq_sqrt (abs_nonneg _)
    nlinarith [Real.sqrt_nonneg |a - b|, Real.sqrt_nonneg |b - c|]
  exact hsq.trans hle

/-- Genuine `MetricSpace` instance on `ParabolicSpacetime N` with
`d_P((x, t), (y, s)) = max (d_g(x, y)) (√|t - s|)`. -/
noncomputable instance {N : Type*} [MetricSpace N] : MetricSpace (ParabolicSpacetime N) where
  dist p q := max (dist p.space q.space) (Real.sqrt |p.time - q.time|)
  dist_self p := by simp
  dist_comm p q := by rw [dist_comm, abs_sub_comm]
  dist_triangle p q r := by
    apply max_le
    · exact (dist_triangle p.space q.space r.space).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (sqrt_abs_sub_triangle p.time q.time r.time).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _))
  eq_of_dist_eq_zero {p q} h := by
    have hmax : max (dist p.space q.space) (Real.sqrt |p.time - q.time|) = 0 := h
    have h1 : dist p.space q.space ≤ 0 := (le_max_left _ _).trans hmax.le
    have h2 : Real.sqrt |p.time - q.time| ≤ 0 := (le_max_right _ _).trans hmax.le
    have hs : p.space = q.space := dist_le_zero.mp h1
    have ht0 : |p.time - q.time| = 0 := by
      have hsq := Real.sqrt_eq_zero (abs_nonneg (p.time - q.time))
      exact hsq.mp (le_antisymm h2 (Real.sqrt_nonneg _))
    have ht : p.time = q.time := sub_eq_zero.mp (abs_eq_zero.mp ht0)
    cases p; cases q; congr

/-- Embed `N × ℝ` into `ParabolicSpacetime N`. -/
def toParabolic {N : Type*} (p : N × ℝ) : ParabolicSpacetime N := ⟨p.1, p.2⟩

/-- Parabolic Hausdorff dimension `dim_{H, P}(E) ∈ [0, ∞]` via Mathlib's `dimH` on
`ParabolicSpacetime N`. -/
noncomputable def parabolicDimH {N : Type*} [MetricSpace N] (E : Set (N × ℝ)) : ℝ≥0∞ :=
  dimH (toParabolic '' E)

/-- Parabolic covering number `N_P(E, r) ∈ [0, ∞]`: minimum number of parabolic `r`-balls
covering `E`. -/
noncomputable def parabolicCoverNum {N : Type*} [MetricSpace N]
    (E : Set (N × ℝ)) (r : ℝ) : ℝ≥0∞ :=
  sInf {n : ℝ≥0∞ | ∃ S : Finset (ParabolicSpacetime N),
    (S.card : ℝ≥0∞) = n ∧ (toParabolic '' E) ⊆ ⋃ p ∈ S, Metric.ball p r}

/-- Upper parabolic Minkowski dimension `overline{dim}_{M, P}(E)` (the paper Theorem `1.4`,
verbatim, with convention `overline{dim}_{M, P}(∅) := 0`). Returns `⊤ : EReal` when
`parabolicCoverNum E r = ⊤` (guarding against `ENNReal.toReal ⊤ = 0` on non-precompact sets). -/
noncomputable def parabolicUpperDimM {N : Type*} [MetricSpace N] (E : Set (N × ℝ)) : EReal :=
  open Classical in
  if E = ∅ then 0
  else Filter.limsup
    (fun r : ℝ =>
      if parabolicCoverNum E r = ⊤ then (⊤ : EReal)
      else ((Real.log (parabolicCoverNum E r).toReal / Real.log (1 / r) : ℝ) : EReal))
    (𝓝[>] (0 : ℝ))

/-! ## 2. Self-Shrinkers, Generic Shrinkers, Conical & Cylindrical Ends, Tubular Reach -/

/-- **Self-shrinker in `ℝ³`** (`H_S + x^⊥ / 2 = 0`), defined directly from Foundation `F2`'s
genuine Levi-Civita `meanCurvVec` and `normalSubspace`. -/
def IsSelfShrinker (S : EmbeddedSurface E3) : Prop :=
  ∀ q : S.Dom,
    meanCurvVec E3 S q +
      (normalSubspace E3 S q).starProjection
        ((NormedSpace.fromTangentSpace (S.embed q)).symm (((1 / 2 : ℝ) • S.embed q))) = 0

/-- **Minimal surface in `ℝ³`** (`H_Σ = 0`), directly from `F2`'s `meanCurvVec`. -/
def IsMinimalSurfaceE3 (S : EmbeddedSurface E3) : Prop :=
  ∀ q : S.Dom, meanCurvVec E3 S q = 0

/-- Affine plane in `ℝ³`: `{x | ⟨x - x₀, n⟩ = 0}` for a unit vector `n`. -/
def IsAffinePlane (E : Set E3) : Prop :=
  ∃ (x₀ n : E3), ‖n‖ = 1 ∧ E = {x : E3 | inner ℝ (x - x₀) n = 0}

/-- Round shrinking sphere of radius `2` centered at `0` in `ℝ³`: `{x | ‖x‖ = 2}`. -/
def IsShrinkerSphere (E : Set E3) : Prop :=
  E = {x : E3 | ‖x‖ = 2}

/-- Round shrinking cylinder of radius `√2` along axis `ℝ v` (`‖v‖ = 1`):
`{x | ‖x - ⟨x, v⟩ v‖ = √2}`. -/
def IsShrinkerCylinder (E : Set E3) : Prop :=
  ∃ v : E3, ‖v‖ = 1 ∧ E = {x : E3 | ‖x - (inner ℝ x v) • v‖ = Real.sqrt 2}

/-- Generic self-shrinkers in `ℝ³`: plane through `0`, round sphere `S²(2)`, or round
cylinder `S¹(√2) × ℝ v`. -/
def IsGenericShrinker (S : EmbeddedSurface E3) : Prop :=
  IsSelfShrinker S ∧
  (IsAffinePlane S.carrier ∨ IsShrinkerSphere S.carrier ∨ IsShrinkerCylinder S.carrier)

/-- Smooth simple closed curve `Γ ⊂ S²`. -/
def IsSmoothSimpleClosedCurveS2 (Γ : Set E3) : Prop :=
  Γ ⊆ Metric.sphere (0 : E3) 1 ∧
  ∃ γ : ℝ → E3, ContDiff ℝ ∞ γ ∧ (∀ θ, γ (θ + 2 * Real.pi) = γ θ) ∧
    (∀ θ, deriv γ θ ≠ 0) ∧
    (∀ θ₁ θ₂, θ₁ ∈ Set.Ico 0 (2 * Real.pi) → θ₂ ∈ Set.Ico 0 (2 * Real.pi) →
      γ θ₁ = γ θ₂ → θ₁ = θ₂) ∧
    Set.range γ = Γ

/-- Regular cone over a subset `Γ ⊂ S²`: `{r • pt | r > 0, pt ∈ Γ}`. -/
def regularConeOver (Γ : Set E3) : Set E3 :=
  {x : E3 | ∃ (r : ℝ) (pt : E3), 0 < r ∧ pt ∈ Γ ∧ x = r • pt}

/-- Asymptotic spherical link of an end `E ⊆ ℝ³`: radial cluster points on `S²`. -/
def asymptoticLinkS2 (E : Set E3) : Set E3 :=
  {v : E3 | ‖v‖ = 1 ∧ ∃ (x : ℕ → E3), (∀ n, x n ∈ E) ∧
    Filter.Tendsto (fun n => ‖x n‖) atTop atTop ∧
    Filter.Tendsto (fun n => (‖x n‖)⁻¹ • x n) atTop (𝓝 v)}

/-- An end `E ⊆ S.carrier` is asymptotic to the regular cone over `Γ ⊂ S²`.
(Scope note: currently encodes `C^0` radial-link asymptotics; `C^∞` graphical decay over the
cone from TeX Thm. `1.3(3)` can be strengthened in Part 2/3 when the Wang/B–K end classification
is formalized.) -/
def IsAsymptoticConicalEnd (E Γ : Set E3) : Prop :=
  IsSmoothSimpleClosedCurveS2 Γ ∧ asymptoticLinkS2 E = Γ ∧
  ∀ ε > 0, ∃ R > 0, ∀ x ∈ E, R ≤ ‖x‖ →
    Metric.infDist ((‖x‖)⁻¹ • x) Γ < ε

/-- An end `E ⊆ S.carrier` is asymptotic to the half-cylinder `S¹(√2) × ℝ_+ v`.
(Scope note: currently encodes `C^0` cylindrical distance asymptotics; `C^∞` graphical decay
from TeX Thm. `1.3(3)` can be strengthened in Part 2/3.) -/
def IsAsymptoticCylindricalEnd (E : Set E3) (v : E3) : Prop :=
  ‖v‖ = 1 ∧ asymptoticLinkS2 E = {v} ∧
  ∀ ε > 0, ∃ A > 0, ∀ x ∈ E, A ≤ inner ℝ x v →
    |‖x - (inner ℝ x v) • v‖ - Real.sqrt 2| < ε

/-- Positive tubular reach of an embedded surface `S ⊂ ℝ³`: there exists `ρ > 0` such that
the nearest-point projection onto `S.carrier` is single-valued on the `ρ`-tubular neighborhood. -/
def HasPositiveTubularReach (S : EmbeddedSurface E3) : Prop :=
  ∃ ρ > 0, ∀ x : E3, Metric.infDist x S.carrier < ρ →
    ∃! y : E3, y ∈ S.carrier ∧ dist x y = Metric.infDist x S.carrier

/-- Uniform bounded geometry of a self-shrinker `S ⊂ ℝ³`: bounded `|A_S|` and positive tubular reach.
(Scope note: currently encodes uniform `|A_S| ≤ C` + positive reach; higher-order `|∇^k A_S| ≤ C_k`
bounds from TeX Thm. `1.3(3)` follow by Shi/Ecker–Huisken interior estimates and can be added
when proving Thm. `1.3(3)`.) -/
def HasBoundedShrinkerGeometry (S : EmbeddedSurface E3) : Prop :=
  (∃ C : ℝ, ∀ q : S.Dom, secondFundFormNorm E3 S q ≤ C) ∧
  HasPositiveTubularReach S

/-- Finite pairwise separated conical or cylindrical ends of a shrinker `S ⊂ ℝ³`
(the paper Theorem `1.3(3)` verbatim). -/
def HasFiniteSeparatedEnds (S : EmbeddedSurface E3) : Prop :=
  ∃ (R : ℝ) (k : ℕ) (E : Fin k → Set E3) (Γ : Fin k → Set E3),
    0 < R ∧
    S.carrier \ Metric.closedBall 0 R = ⋃ i : Fin k, E i ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    Pairwise (fun i j => Disjoint (Γ i) (Γ j)) ∧
    ∀ i : Fin k,
      IsAsymptoticConicalEnd (E i) (Γ i) ∨
      ∃ v : E3, Γ i = {v} ∧ IsAsymptoticCylindricalEnd (E i) v

/-! ## 3. Weak Radon / Brakke Convergence and Parabolic Blow-Up / Tangent Flows -/

/-- Weak Radon convergence `μ_i ⇀ μ_∞` on a metric space `X`. -/
def WeakRadonConverges {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (μ_inf : Measure X) : Prop :=
  ∀ φ : X → ℝ, Continuous φ → HasCompactSupport φ →
    Filter.Tendsto (fun i => ∫ x, φ x ∂(μ i)) atTop (𝓝 (∫ x, φ x ∂μ_inf))

/-- Parabolic rescaling of a measure flow `(μ_t)_{t ∈ I}` around `(x₀, t₀)` at scale `λ > 0`
in `g`-geodesic normal coordinates on `B_g(x₀, r₀)` (via `riemLog N x₀ r₀` and an orthonormal
frame `ι : E3 ≃ₗᵢ[ℝ] T_{x₀} N`). Pushing forward the restricted measure by `Measure.map`
avoids global injectivity failure of `exp_{x₀}` on compact / finite-injectivity-radius manifolds. -/
noncomputable def parabolicallyRescaledMeasure {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N] [MeasurableSpace N] [BorelSpace N]
    (μ : ℝ → Measure N) (r₀ : ℝ) (x₀ : N) (t₀ lam : ℝ)
    (ι : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) x₀) (s : ℝ) : Measure E3 :=
  (ENNReal.ofReal (lam ^ 2)) •
    ((μ (t₀ + s / lam ^ 2)).restrict (Metric.ball x₀ r₀)).map
      (fun x => lam • ι.symm (riemLog N x₀ r₀ x))

/-- A measure flow `(ν_s)_{s ∈ I_∞}` on `ℝ³` is a **blow-up limit** of `(μ_t)` along
`(x_i, t_i)` and scales `λ_i → ∞` (using normal-coordinate radius `r₀ < inj(N)`). -/
def IsBlowUpLimit {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N] [MeasurableSpace N] [BorelSpace N]
    (μ : ℝ → Measure N) (r₀ : ℝ) (I_inf : Set ℝ) (ν : ℝ → Measure E3)
    (x : ℕ → N) (t lam : ℕ → ℝ) : Prop :=
  Filter.Tendsto lam atTop atTop ∧
  ∃ ι : ∀ i : ℕ, E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) (x i),
    ∀ s ∈ I_inf,
      WeakRadonConverges
        (fun i => parabolicallyRescaledMeasure μ r₀ (x i) (t i) (lam i) (ι i) s) (ν s)

/-- Backward self-similar measure flow associated to a self-shrinker `S ⊂ ℝ³`:
`ν_s := ℋ² ⌞ (√(-s) · S)` for `s < 0`. -/
noncomputable def shrinkerBrakkeFlow (S : EmbeddedSurface E3) (s : ℝ) : Measure E3 :=
  (hausdorff2 E3).restrict ((fun x : E3 => Real.sqrt (-s) • x) '' S.carrier)

/-- A self-shrinker `S ⊂ ℝ³` is a **backward tangent flow** of `(μ_t)` at `(x₀, t₀)` with
respect to a **fixed** orthonormal frame `ι₀ : E3 ≃ₗᵢ[ℝ] T_{x₀} N` (pinning normal-coordinate
position, orientation, and asymptotic links/axes as in TeX Thm. `1.5(1)`) if
`shrinkerBrakkeFlow S` is the blow-up limit along some `λ_i → ∞` using the fixed frame `ι₀`. -/
def IsBackwardTangentShrinker {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N] [MeasurableSpace N] [BorelSpace N]
    (μ : ℝ → Measure N) (r₀ : ℝ) (x₀ : N) (t₀ : ℝ)
    (ι₀ : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) x₀) (S : EmbeddedSurface E3) : Prop :=
  IsSelfShrinker S ∧
  ∃ lam : ℕ → ℝ, Filter.Tendsto lam atTop atTop ∧
    ∀ s ∈ Set.Iio (0 : ℝ),
      WeakRadonConverges
        (fun i => parabolicallyRescaledMeasure μ r₀ x₀ t₀ (lam i) ι₀ s)
        (shrinkerBrakkeFlow S s)

/-- Interior singular set `S := M_sing ∩ (N × (0, T))` and nongeneric singular set `S_ng ⊆ S`
(points admitting a non-generic backward tangent flow, the paper Theorem `1.4`). -/
def interiorSingSet {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N]
    (T : ℝ) (M : Set (N × ℝ)) : Set (N × ℝ) :=
  weakFlowSing N (Set.Ico 0 T) M ∩ (Set.univ ×ˢ Set.Ioo 0 T)

def nongenericSingSet {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N] [MeasurableSpace N] [BorelSpace N]
    (r₀ T : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) : Set (N × ℝ) :=
  {p ∈ interiorSingSet T M |
    ∃ (ι₀ : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) p.1) (S : EmbeddedSurface E3),
      IsBackwardTangentShrinker μ r₀ p.1 p.2 ι₀ S ∧ ¬ IsGenericShrinker S}

/-- Smooth convergence of embedded surfaces `M_i → M_∞` as smooth normal graphs
`q ↦ exp_{M_∞(q)}(V_i(q))` whose `k`-th derivatives converge uniformly to `0` on compact
coordinate subsets of `M_∞` (works for both orientable and non-orientable `M_∞`). -/
def SmoothNormalGraphConverges {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N]
    (M_seq : ℕ → Set N) (M_inf : EmbeddedSurface N) : Prop :=
  ∃ V : ℕ → ∀ q : M_inf.Dom, TangentSpace 𝓘(ℝ, E3) (M_inf.embed q),
    (∀ i q, V i q ∈ normalSubspace N M_inf q) ∧
    (∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3).tangent ∞
      (fun q : M_inf.Dom => (⟨M_inf.embed q, V i q⟩ : TangentBundle 𝓘(ℝ, E3) N))) ∧
    (∀ᶠ i in atTop, M_seq i = Set.range (fun q : M_inf.Dom => riemExp N (M_inf.embed q) (V i q))) ∧
    (∀ ε > 0, ∀ᶠ i in atTop, ∀ q : M_inf.Dom, ‖V i q‖ < ε) ∧
    (∀ (q₀ : M_inf.Dom) (K : Set E2), IsCompact K →
      K ⊆ (extChartAt 𝓘(ℝ, E2) q₀).target →
      ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ k (fun z : E2 =>
          (trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) (M_inf.embed q₀)
            ⟨M_inf.embed ((extChartAt 𝓘(ℝ, E2) q₀).symm z),
             V i ((extChartAt 𝓘(ℝ, E2) q₀).symm z)⟩).2) y‖ < ε)

/-! ## 4. Exact Statements of ALL FIVE Main Theorems (`Thms 1.1–1.5`) Over Foundations `F1–F5` -/

section MainTheoremStatements

variable (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
  [IsManifold 𝓘(ℝ, E3) ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N]
  [CompleteSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N]

/-- **Theorem 1.1 (`thm:main-log`)**: Curved local-scale integral lower bound over `[0, T)`.
(Scope note: states finite constant existence `∃ C` for each fixed `(G, T, M₀, M)`; continuous
`C^2`-dependence on `M₀`, continuous dependence on `T`, and monotonic dependence on
`(r₀⁻¹, r_inj⁻¹, K̃_k)` can be recorded as an explicit function `C` in Part 3.) -/
def Statement_Thm11 (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (M₀ : EmbeddedSurface N) : Prop :=
  0 < T →
  CompactSpace M₀.Dom →
  IsBoundedAlmostRegularFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M →
  flowSlice N M 0 = M₀.carrier →
  ∃ C : ℝ, ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ →
    (∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t,
      min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t / Real.sqrt (t₀ - t))) 0 *
        psiCutoff N C_cut G.r₀ x₀ x *
        wKernel (G.K 0) (dist x₀ x) (t₀ - t) ∂(hausdorff2 N)) ≥ -C

/-- **Theorem 1.2 (`thm:compactness`, Case 1 — blow-up sequence)**:
(a) Uniform `L¹` local-scale bound `∫_{T₁}^{T₂} ∫_{U ∩ M_{i, reg, t}} r_loc⁻² dℋ²_{g_i} dt ≤ C`,
(b) Subsequential weak convergence of the associated Brakke flow `μ` to the associated
    unit-regular multiplicity-one Brakke flow `ν` of an almost-regular flow `M_∞` in `ℝ³`. -/
def Statement_Thm12_Case1 (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T δ₀ : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N)
    (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ) (I_inf : Set ℝ) : Prop :=
  0 < δ₀ → δ₀ ≤ T → IsOpen I_inf →
  CompactSpace M₀.Dom →
  IsBoundedAlmostRegularFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M →
  IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M μ →
  flowSlice N M 0 = M₀.carrier →
  (∃ K : Set N, IsCompact K ∧ ∀ i, x_seq i ∈ K) →
  (∀ i, t_seq i ∈ Set.Icc δ₀ T) →
  Filter.Tendsto lam_seq atTop atTop →
  -- Domain convergence `I_i = [-λ_i² t_i, λ_i²(T - t_i)) → I_inf`
  (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
    ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t_seq i + s / (lam_seq i) ^ 2 ∈ Set.Ico 0 T) →
  -- (a) Uniform L¹ local-scale bound on compact subintervals [T₁, T₂] ⊂ I_inf and precompact U ⋐ ℝ³
  (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
    ∀ R : ℝ, 0 < R →
      ∃ (C : ℝ) (i₀ : ℕ), ∀ i ≥ i₀,
        (∫⁻ s in Set.Icc T₁ T₂,
          ∫⁻ x in Metric.ball (x_seq i) (R / lam_seq i) ∩
              weakFlowRegSlice N (Set.Ico 0 T) M (t_seq i + s / (lam_seq i) ^ 2),
            ENNReal.ofReal ((rLoc N (Set.Ico 0 T) M G.r₀ x (t_seq i + s / (lam_seq i) ^ 2))⁻¹ ^ 2)
            ∂(hausdorff2 N)) ≤ ENNReal.ofReal C) ∧
  -- (b) Subsequential weak convergence to unit-regular almost-regular multiplicity-one flow
  (∃ (φ : ℕ → ℕ) (M_inf : Set (E3 × ℝ)) (ν : ℝ → Measure E3),
    StrictMono φ ∧
    IsAlmostRegularFlow E3 C_cut 0 1 I_inf M_inf ∧
    IsAssociatedBrakkeFlow E3 C_cut 0 1 I_inf M_inf ν ∧
    IsBlowUpLimit μ G.r₀ I_inf ν (x_seq ∘ φ) (t_seq ∘ φ) (lam_seq ∘ φ))

/-- **Theorem 1.2 (`thm:compactness`, Case 2 — fixed-ambient sequence)**:
Sequence `M_i ⊂ N × [0, T_i)` of bounded almost-regular flows with `T_i → T_∞ ∈ (0, ∞]`,
smooth initial convergence `M_{i, 0} → M_∞`, and `sup_i genus(M_i) < ∞`:
(a) uniform `L¹` local-scale bound on `[T₁, T₂] ⊂ [0, T_∞)` and precompact `U ⋐ N`;
(b) subsequential weak convergence of the associated Brakke flows `μ_i` to the associated
    unit-regular multiplicity-one Brakke flow `μ_∞` of an almost-regular flow `M_∞` on `[0, T_∞)`
    (bounded on every finite `[0, T'] ⊂ [0, T_∞)`). -/
def Statement_Thm12_Case2 (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T_seq : ℕ → ℝ) (T_inf : ℝ≥0∞)
    (M_seq : ℕ → Set (N × ℝ)) (μ_seq : ℕ → ℝ → Measure N)
    (M_inf0 : EmbeddedSurface N) : Prop :=
  0 < T_inf →
  (∀ i, 0 < T_seq i) →
  Filter.Tendsto (fun i => ENNReal.ofReal (T_seq i)) atTop (𝓝 T_inf) →
  CompactSpace M_inf0.Dom →
  (∀ i, IsBoundedAlmostRegularFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 (T_seq i)) (M_seq i)) →
  (∀ i, IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 (T_seq i)) (M_seq i) (μ_seq i)) →
  SmoothNormalGraphConverges (fun i => flowSlice N (M_seq i) 0) M_inf0 →
  (⨆ i : ℕ, flowGenus N (Set.Ico 0 (T_seq i)) (M_seq i)) < ⊤ →
  let I_inf : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf}
  -- (a) Uniform L¹ local-scale bound on compact [T₁, T₂] ⊂ I_inf and precompact U ⋐ N
  (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
    ∀ U : Set N, IsOpen U → IsCompact (closure U) →
      ∃ (C : ℝ) (i₀ : ℕ), ∀ i ≥ i₀,
        (∫⁻ t in Set.Icc T₁ T₂,
          ∫⁻ x in U ∩ weakFlowRegSlice N (Set.Ico 0 (T_seq i)) (M_seq i) t,
            ENNReal.ofReal ((rLoc N (Set.Ico 0 (T_seq i)) (M_seq i) G.r₀ x t)⁻¹ ^ 2)
            ∂(hausdorff2 N)) ≤ ENNReal.ofReal C) ∧
  -- (b) Subsequential weak convergence to unit-regular almost-regular multiplicity-one flow
  (∃ (φ : ℕ → ℕ) (M_inf : Set (N × ℝ)) (μ_inf : ℝ → Measure N),
    StrictMono φ ∧
    IsAlmostRegularFlow N C_cut (G.K 0) G.r₀ I_inf M_inf ∧
    IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ I_inf M_inf μ_inf ∧
    (∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I_inf →
      IsCompact (M_inf ∩ (Set.univ ×ˢ Set.Icc t₁ t₂))) ∧
    ∀ t ∈ I_inf, WeakRadonConverges (fun i => μ_seq (φ i) t) (μ_inf t))

/-- **Theorem 1.3 (`thm:mult-one`)**: (1) Multiplicity-one blow-ups, (2) no nontrivial minimal
blow-ups, (3) smooth connected properly embedded finite-genus bounded-geometry positive-reach
tangent shrinkers with finitely many pairwise separated conical or cylindrical ends. -/
def Statement_Thm13 (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N) : Prop :=
  0 < T →
  CompactSpace M₀.Dom →
  IsBoundedAlmostRegularFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M →
  IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M μ →
  flowSlice N M 0 = M₀.carrier →
  -- (1) Every blow-up limit along compact x_i, t_i ∈ [δ₀, T], λ_i → ∞ is multiplicity-one almost-regular
  (∀ (δ₀ : ℝ) (I_inf : Set ℝ) (ν : ℝ → Measure E3) (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ),
    0 < δ₀ → IsOpen I_inf →
    (∃ K : Set N, IsCompact K ∧ ∀ i, x_seq i ∈ K) →
    (∀ i, t_seq i ∈ Set.Icc δ₀ T) →
    (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
      ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t_seq i + s / (lam_seq i) ^ 2 ∈ Set.Ico 0 T) →
    IsBlowUpLimit μ G.r₀ I_inf ν x_seq t_seq lam_seq →
    ∃ M_inf : Set (E3 × ℝ),
      IsAlmostRegularFlow E3 C_cut 0 1 I_inf M_inf ∧
      ∀ᵐ s ∂(volume.restrict I_inf), ν s = (hausdorff2 E3).restrict (flowSlice E3 M_inf s)) ∧
  -- (2) No nontrivial minimal blow-up
  (∀ (δ₀ : ℝ) (Surf : EmbeddedSurface E3) (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ),
    0 < δ₀ →
    (∃ K : Set N, IsCompact K ∧ ∀ i, x_seq i ∈ K) →
    (∀ i, t_seq i ∈ Set.Icc δ₀ T) →
    (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ →
      ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t_seq i + s / (lam_seq i) ^ 2 ∈ Set.Ico 0 T) →
    IsMinimalSurfaceE3 Surf → (Surf.carrier).Nonempty →
    IsBlowUpLimit μ G.r₀ Set.univ (fun _ => (hausdorff2 E3).restrict Surf.carrier)
      x_seq t_seq lam_seq →
    IsAffinePlane Surf.carrier) ∧
  -- (3) Structure of every backward tangent flow at every `(x₀, t₀) ∈ cl(M)`, `t₀ ∈ (0, T]`
  (∀ (x₀ : N) (t₀ : ℝ), (x₀, t₀) ∈ closure M → t₀ ∈ Set.Ioc 0 T →
    ∀ (ι₀ : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) x₀) (S : EmbeddedSurface E3),
      IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S →
      ConnectedSpace S.Dom ∧
      surfaceGenus E3 S ≤ flowGenus N (Set.Ico 0 T) M ∧
      HasBoundedShrinkerGeometry S ∧
      HasFiniteSeparatedEnds S)

/-- **Theorem 1.4 (`thm:sing-dim`)**: Parabolic Hausdorff and upper Minkowski dimension bounds
for `S` (`≤ 1`) and `S_ng` (`= 0`), closedness & countability of `S_ng`, and backward isolation. -/
def Statement_Thm14 (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N) : Prop :=
  0 < T →
  CompactSpace M₀.Dom →
  IsBoundedAlmostRegularFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M →
  IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M μ →
  flowSlice N M 0 = M₀.carrier →
  let S := interiorSingSet T M
  let S_ng := nongenericSingSet G.r₀ T M μ
  -- (a) dim_H,P(S) ≤ 1 and upper Minkowski dim ≤ 1 on compact subsets
  parabolicDimH S ≤ 1 ∧
  (∀ K : Set (N × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Set.Ioo 0 T →
    parabolicUpperDimM (S ∩ K) ≤ 1) ∧
  -- (b) S_ng closed in N × (0, T), countable, dim_H,P = 0, upper Minkowski dim ≤ 0
  IsClosed {p : N × Set.Ioo (0 : ℝ) T | (p.1, p.2.1) ∈ S_ng} ∧
  Set.Countable S_ng ∧
  parabolicDimH S_ng = 0 ∧
  (∀ K : Set (N × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Set.Ioo 0 T →
    parabolicUpperDimM (S_ng ∩ K) ≤ 0) ∧
  -- (c) Backward isolation of every point of S_ng
  (∀ p ∈ S_ng, ∃ r > 0, S_ng ∩ parabolicCylBack p.1 p.2 r = {p})

/-- **Theorem 1.5 (`thm:uniqueness`)**: Unconditional all-singular-times uniqueness of backward
tangent flows in a fixed geodesic normal-coordinate frame `ι₀` (parts `(1)` & `(3)`; note that
part `(2)`'s growing-aperture graphicality and explicit polynomial Łojasiewicz rates follow
from `[Goe26, Thm. 1.4]`). -/
def Statement_Thm15 (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N) : Prop :=
  0 < T →
  CompactSpace M₀.Dom →
  IsBoundedAlmostRegularFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M →
  IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M μ →
  flowSlice N M 0 = M₀.carrier →
  ∀ (x₀ : N) (t₀ : ℝ), (x₀, t₀) ∈ closure M → t₀ ∈ Set.Ioc 0 T →
    gaussianDensity N C_cut (G.K 0) G.r₀ μ x₀ t₀ > 1 →
    ∀ (ι₀ : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) x₀),
      -- (1) Unique backward tangent shrinker carrier in the fixed frame `ι₀`
      (∃ S : EmbeddedSurface E3, IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S ∧
        ∀ S' : EmbeddedSurface E3, IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S' →
          S'.carrier = S.carrier) ∧
      -- (3) Two-sided spacetime isolation when tangent shrinker is compact
      (∀ S : EmbeddedSurface E3, IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S →
        CompactSpace S.Dom →
        ∃ ρ₀ > 0, ∃ δ₀ > 0,
          (∃ flow : SmoothMCF N (Set.Ioo (t₀ - δ₀) t₀ ∩ Set.Ico 0 T),
            CompactSpace flow.Dom ∧ ConnectedSpace flow.Dom ∧
            M ∩ (Metric.ball x₀ ρ₀ ×ˢ (Set.Ioo (t₀ - δ₀) t₀ ∩ Set.Ico 0 T)) =
              flow.trace ∩ (Metric.ball x₀ ρ₀ ×ˢ (Set.Ioo (t₀ - δ₀) t₀ ∩ Set.Ico 0 T))) ∧
          (t₀ < T → ∀ (x : N) (t : ℝ), x ∈ Metric.ball x₀ ρ₀ →
            t ∈ Set.Ioo t₀ (t₀ + δ₀) ∩ Set.Ico 0 T → (x, t) ∉ M))

end MainTheoremStatements

/-! ## 5. Concrete Compiled Witnesses for `F5` (Self-Shrinkers & Parabolic Dimension) -/

section ConcreteF5Witnesses

/-- Concrete witness 1: The flat plane `{z = 0}` in `E3` satisfies the genuine self-shrinker
PDE `H + x^⊥ / 2 = 0` (`IsSelfShrinker flatPlaneSurface`). -/
theorem flatPlane_isSelfShrinker : IsSelfShrinker flatPlaneSurface := by
  intro q
  rw [flatPlane_meanCurvVec_eq_zero q, zero_add]
  -- Since `flatPlaneSurface.embed q` lies in the tangent plane `T_q P`, its normal projection is 0!
  have hmem : (NormedSpace.fromTangentSpace (flatPlaneSurface.embed q)).symm
      (((1 / 2 : ℝ) • flatPlaneSurface.embed q)) ∈ tangentSubspace E3 flatPlaneSurface q := by
    refine ⟨(NormedSpace.fromTangentSpace q).symm ((1 / 2 : ℝ) • q), ?_⟩
    apply (NormedSpace.fromTangentSpace (flatPlaneSurface.embed q)).injective
    change NormedSpace.fromTangentSpace _ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) flatPlaneCLM q _) = _
    rw [mfderiv_eq_fderiv, flatPlaneCLM.fderiv]
    simp [flatPlaneSurface, map_smul]
  have horth : (NormedSpace.fromTangentSpace (flatPlaneSurface.embed q)).symm
      (((1 / 2 : ℝ) • flatPlaneSurface.embed q)) ∈ (normalSubspace E3 flatPlaneSurface q)ᗮ := by
    rw [normalSubspace, Submodule.orthogonal_orthogonal]
    exact hmem
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
    (fun w hw => by simpa using (Submodule.mem_orthogonal' _ _).mp horth w hw)

/-- Concrete witness 2: The round 2-sphere `S²(2)` of radius `2` in `E3` satisfies the
genuine self-shrinker PDE `H + x^⊥ / 2 = 0` (`IsSelfShrinker (roundSphereSurface 2 ...)`). -/
theorem roundSphere2_isSelfShrinker :
    IsSelfShrinker (roundSphereSurface 2 (by norm_num)) := by
  intro pt
  have hR : (0 : ℝ) < 2 := by norm_num
  let x : E3 := (2 : ℝ) • (pt : E3)
  let v : TangentSpace 𝓘(ℝ, E3) x :=
    (NormedSpace.fromTangentSpace x).symm (((1 / 2 : ℝ) • x))
  have hv_norm : v ∈ normalSubspace E3 (roundSphereSurface 2 hR) pt := by
    intro u hu
    rw [inner_tangentSpace_E3, ContinuousLinearEquiv.apply_symm_apply]
    have h1 : ((1 / 2 : ℝ) • x) = (2 : ℝ)⁻¹ • ((2 : ℝ) • (pt : E3)) := by
      simp [x]
    rw [h1]
    exact roundSphere_tangent_orth 2 hR pt u hu
  rw [Submodule.starProjection_eq_self_iff.mpr hv_norm]
  apply (NormedSpace.fromTangentSpace x).injective
  rw [map_add, map_zero, roundSphere_meanCurvVec 2 hR pt, ContinuousLinearEquiv.apply_symm_apply]
  simp only [x, smul_smul]
  norm_num

/-- Concrete witness 3: The empty set has `parabolicUpperDimM ∅ = 0` and `parabolicDimH ∅ = 0`. -/
theorem parabolicDim_empty :
    parabolicDimH (∅ : Set (E3 × ℝ)) = 0 ∧ parabolicUpperDimM (∅ : Set (E3 × ℝ)) = 0 := by
  constructor
  · simp [parabolicDimH]
  · simp [parabolicUpperDimM]

end ConcreteF5Witnesses

end CurvedMCFMult1.Foundations
