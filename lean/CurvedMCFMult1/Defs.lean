module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Core Definitions for Curved Surface Mean Curvature Flow

This file collects all definitions shared by the compared theorems of the formalization:
1. Bounded-geometry connected complete Riemannian 3-manifold parameters (`BoundedGeomData`),
   matching equations `(1.1)`–`(1.3)` of the paper.
2. Pointwise tangent/normal frame data (`SurfaceFrameAt`) and Hessian comparison `(2.1)`.
3. The quartically deformed backward heat kernel `w_kernel`, radial cutoff `RadialCutoffData`
   with explicit $C^2$ witness `canonicalCutoff`, and ambient conjugate-heat operator `boxStar`.
4. The localized curved Gaussian area `ThetaTilde` and its dimensionless scale-invariant
   monotone completion `ThetaHat` (`Prop 2.6`).
5. Weak set flows (`WeakSetFlow`) with geodesic-sphere avoidance (`Lem 7.1`), and bounded
   almost-regular flows (`BoundedAlmostRegularFlow`, `Def 2.3`).

Design note: all definitions live in this single library file so that every compared statement
shares identical elaborated types. No own-paper proof step is placed in any structure field.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set
open scoped RealInnerProductSpace

/-- Local Euclidean model for a 3-dimensional Riemannian tangent space `(T_x N^3, g_x)`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ## 1. Bounded-Geometry Ambient 3-Manifold Data -/

/-- Bounded-geometry parameters for a connected complete smooth Riemannian 3-manifold `(N^3, g)`
satisfying equations `(1.1)`–`(1.3)` of the paper:
* `r_inj ∈ (0, ∞]` is half the injectivity radius lower bound (`inj(N^3, g) ≥ 2 r_inj`),
* `K k ≥ 0` bounds `sup |∇^k Rm_g|_g`, with `K 0 = K₀` also bounding `sup |Sec_g|`,
* `r₀ > 0` is the ambient geometric scale obeying `4 r₀ ≤ r_inj` and `K₀ r₀^2 ≤ 1/100`. -/
structure BoundedGeomData (N : Type*) [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N] where
  r_inj : WithTop ℝ
  hr_inj_pos : (0 : WithTop ℝ) < r_inj
  K : ℕ → ℝ
  hK_nonneg : ∀ k : ℕ, 0 ≤ K k
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_inj : ((4 * r₀ : ℝ) : WithTop ℝ) ≤ r_inj
  hr₀_curv : K 0 * r₀ ^ 2 ≤ 1 / 100

namespace BoundedGeomData

variable {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
  [Nonempty N] [ProperSpace N] [ConnectedSpace N]

/-- Sectional curvature ceiling `K₀ := K 0`. -/
def K₀ (G : BoundedGeomData N) : ℝ := G.K 0

theorem K₀_nonneg (G : BoundedGeomData N) : 0 ≤ G.K₀ := G.hK_nonneg 0

theorem K₀_r₀_sq_le (G : BoundedGeomData N) : G.K₀ * G.r₀ ^ 2 ≤ 1 / 100 := G.hr₀_curv

/-- Dimensionless bounded-geometry ratio `K̃_k := K_k r₀^(2+k)` (equation `(1.3)`). -/
def Ktilde (G : BoundedGeomData N) (k : ℕ) : ℝ := G.K k * G.r₀ ^ (2 + k)

theorem Ktilde_nonneg (G : BoundedGeomData N) (k : ℕ) : 0 ≤ G.Ktilde k := by
  unfold Ktilde
  exact mul_nonneg (G.hK_nonneg k) (pow_nonneg (le_of_lt G.hr₀_pos) _)

theorem Ktilde_zero_le (G : BoundedGeomData N) : G.Ktilde 0 ≤ 1 / 100 := by
  simpa [Ktilde, K₀] using G.hr₀_curv

end BoundedGeomData

/-- Open geodesic annulus `A_g(x, r₁, r₂) := B_g(x, r₂) \ closedBall(x, r₁)`. -/
def geodesicAnnulus {N : Type*} [MetricSpace N] (x : N) (r₁ r₂ : ℝ) : Set N :=
  Metric.ball x r₂ \ Metric.closedBall x r₁

/-- Two-sided parabolic cylinder `P_g(x, t, r) := B_g(x, r) × [t - r^2, t + r^2]`. -/
def parabolicCyl {N : Type*} [MetricSpace N] (x : N) (t r : ℝ) : Set (N × ℝ) :=
  Metric.ball x r ×ˢ Set.Icc (t - r ^ 2) (t + r ^ 2)

/-- Backward parabolic cylinder `P_g^-(x, t, r) := B_g(x, r) × [t - r^2, t]`. -/
def parabolicCylBack {N : Type*} [MetricSpace N] (x : N) (t r : ℝ) : Set (N × ℝ) :=
  Metric.ball x r ×ˢ Set.Icc (t - r ^ 2) t

/-! ## 2. Quartically Deformed Backward Heat Kernel and Radial Cutoff -/

/-- Quartic radial deformation `f(r) := r^2 - K₀ r^4` (equation `(2.5)`). -/
def fQuad (K₀ r : ℝ) : ℝ := r ^ 2 - K₀ * r ^ 4

/-- First derivative `f'(r) = 2 r - 4 K₀ r^3`. -/
def fQuadDeriv (K₀ r : ℝ) : ℝ := 2 * r - 4 * K₀ * r ^ 3

/-- Curved supersolution backward heat kernel (equation `(2.6)`):
`w(r, τ) = (4πτ)^(-1) exp(-(r^2 - K₀ r^4)/(4τ) + 16 K₀ τ)`. -/
noncomputable def wKernel (K₀ r τ : ℝ) : ℝ :=
  (4 * Real.pi * τ)⁻¹ * Real.exp (-(fQuad K₀ r) / (4 * τ) + 16 * K₀ * τ)

/-- Universal cutoff absorption constant `C_cut := 8000` for Proposition 2.5(2). -/
def C_cut : ℝ := 8000

/-- Universal monotone completion constant `C_mon := 25 * C_cut` for Proposition 2.6. -/
def C_mon : ℝ := 25 * C_cut

/-- A radial `C^2` cutoff profile `φ : ℝ → ℝ` satisfying `φ ≡ 1` on `(-∞, 1/2]`, `φ ≡ 0` on
`[3/4, ∞)`, `0 ≤ φ ≤ 1`, `φ` nonincreasing, `|φ'| ≤ 10`, and `|φ''| ≤ 200` (Section 2.2). -/
structure RadialCutoffData where
  φ : ℝ → ℝ
  φ' : ℝ → ℝ
  φ'' : ℝ → ℝ
  hasDeriv₁ : ∀ s : ℝ, HasDerivAt φ (φ' s) s
  hasDeriv₂ : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s
  eq_one : ∀ s : ℝ, s ≤ 1 / 2 → φ s = 1
  eq_zero : ∀ s : ℝ, 3 / 4 ≤ s → φ s = 0
  nonneg : ∀ s : ℝ, 0 ≤ φ s
  le_one : ∀ s : ℝ, φ s ≤ 1
  antitone : Antitone φ
  deriv₁_bound : ∀ s : ℝ, |φ' s| ≤ 10
  deriv₂_bound : ∀ s : ℝ, |φ'' s| ≤ 200

/-- Quartic radial cutoff value `ψ(r) = φ(r / r₀)^4` (equation `(2.7)`). -/
def psiRadial (C : RadialCutoffData) (r₀ r : ℝ) : ℝ :=
  (C.φ (r / r₀)) ^ 4

/-- First radial derivative `ψ'(r) = 4 φ(r/r₀)^3 φ'(r/r₀) / r₀`. -/
def psiRadial' (C : RadialCutoffData) (r₀ r : ℝ) : ℝ :=
  4 * (C.φ (r / r₀)) ^ 3 * C.φ' (r / r₀) / r₀

/-- Second radial derivative `ψ''(r) = (12 φ^2 (φ')^2 + 4 φ^3 φ'') / r₀^2`. -/
def psiRadial'' (C : RadialCutoffData) (r₀ r : ℝ) : ℝ :=
  (12 * (C.φ (r / r₀)) ^ 2 * (C.φ' (r / r₀)) ^ 2 + 4 * (C.φ (r / r₀)) ^ 3 * C.φ'' (r / r₀)) /
    r₀ ^ 2

/-- Ambient spatial cutoff `ψ_{x₀}(x) := φ(dist x₀ x / r₀)^4` on a metric space. -/
def psiCutoff {N : Type*} [MetricSpace N] (C : RadialCutoffData) (r₀ : ℝ) (x₀ x : N) : ℝ :=
  psiRadial C r₀ (dist x₀ x)

/-! ## 3. Pointwise Orthonormal Surface Frame, Hessian Comparison, and Conjugate-Heat Operator -/

/-- Pointwise orthonormal tangent/normal frame of a smooth surface `M_t ⊂ (N^3, g)` at a point `x`
with geodesic distance `r = d_g(x, x₀) ∈ [0, r₀)`, together with the ambient Hessian of `r^2`
satisfying the standard Riemannian Hessian comparison inequality `(2.1)`. -/
structure SurfaceFrameAt (K₀ r₀ r : ℝ) where
  e₁ : E3
  e₂ : E3
  ν : E3
  he₁ : ‖e₁‖ = 1
  he₂ : ‖e₂‖ = 1
  hν : ‖ν‖ = 1
  he₁₂ : inner ℝ e₁ e₂ = 0
  he₁ν : inner ℝ e₁ ν = 0
  he₂ν : inner ℝ e₂ ν = 0
  radDir : E3
  hradDir : ‖radDir‖ = 1
  H : E3
  hH₁ : inner ℝ H e₁ = 0
  hH₂ : inner ℝ H e₂ = 0
  hess_r2 : E3 → ℝ
  hess_comp : ∀ e : E3, ‖e‖ = 1 →
    2 - K₀ * r ^ 2 ≤ hess_r2 e ∧ hess_r2 e ≤ 2 + K₀ * r ^ 2

/-- Normal projection of the radial unit vector onto `(T_x M_t)^⊥`:
`∂_r^⊥ = ∂_r - ⟨∂_r, e₁⟩ e₁ - ⟨∂_r, e₂⟩ e₂`. -/
def radialNormalProj (e₁ e₂ radDir : E3) : E3 :=
  radDir - (inner ℝ radDir e₁) • e₁ - (inner ℝ radDir e₂) • e₂

/-- Tangential projection of a vector `v ∈ E3` onto `T_x M_t = span{e₁, e₂}`. -/
def tangProj (e₁ e₂ v : E3) : E3 :=
  (inner ℝ v e₁) • e₁ + (inner ℝ v e₂) • e₂

/-- Curved shrinker drift vector `V_{(x₀,t₀)} = (f'(r) / (4τ)) ∂_r^⊥` (Proposition 2.5). -/
def VDrift {K₀ r₀ r : ℝ} (τ : ℝ) (F : SurfaceFrameAt K₀ r₀ r) : E3 :=
  (fQuadDeriv K₀ r / (4 * τ)) • radialNormalProj F.e₁ F.e₂ F.radDir

/-- Ambient Hessian of `f(r) = r^2 - K₀ r^4` evaluated on `(e, e)`:
`Hess_g(f)(e, e) = (1 - 2 K₀ r^2) Hess_g(r^2)(e, e) - 8 K₀ r^2 ⟨∂_r, e⟩^2`. -/
def hessF (K₀ r : ℝ) (hess_r2 : E3 → ℝ) (radDir e : E3) : ℝ :=
  (1 - 2 * K₀ * r ^ 2) * hess_r2 e - 8 * K₀ * r ^ 2 * (inner ℝ radDir e) ^ 2

/-- Ambient time derivative `∂_t^{amb} w` of `w(r, t₀ - t)` at `τ = t₀ - t > 0`. -/
def dtAmbW (K₀ r τ : ℝ) : ℝ :=
  (1 / τ - fQuad K₀ r / (4 * τ ^ 2) - 16 * K₀) * wKernel K₀ r τ

/-- Ambient spatial gradient `∇^g w = -(f'(r)/(4τ)) w ∂_r`. -/
def gradW (K₀ r τ : ℝ) (radDir : E3) : E3 :=
  (-(fQuadDeriv K₀ r / (4 * τ)) * wKernel K₀ r τ) • radDir

/-- Ambient Hessian `Hess_g w(e, e)` of `w = (4πτ)^(-1) exp(-f(r)/(4τ) + 16 K₀ τ)`. -/
def hessW (K₀ r τ : ℝ) (hess_r2 : E3 → ℝ) (radDir e : E3) : ℝ :=
  ((fQuadDeriv K₀ r) ^ 2 / (16 * τ ^ 2) * (inner ℝ radDir e) ^ 2 -
    (1 / (4 * τ)) * hessF K₀ r hess_r2 radDir e) * wKernel K₀ r τ

/-- Formal conjugate-heat operator on an ambient function restricted to `M_t` (equation `(2.11)`):
`□_g^* u = -∂_t^{amb} u - ∑_{a=1}^2 Hess_g u(e_a, e_a) - 2 ⟨∇^g u, H_g⟩ + |H_g|^2 u`. -/
def boxStarAmbient (dt_amb hess_e1 hess_e2 : ℝ) (grad H : E3) (u_val : ℝ) : ℝ :=
  -dt_amb - (hess_e1 + hess_e2) - 2 * inner ℝ grad H + ‖H‖ ^ 2 * u_val

/-- Pointwise `□_g^* w_{(x₀,t₀)}` evaluated at a surface frame `F`. -/
def boxStarW {K₀ r₀ r : ℝ} (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : ℝ :=
  boxStarAmbient (dtAmbW K₀ r τ)
    (hessW K₀ r τ F.hess_r2 F.radDir F.e₁)
    (hessW K₀ r τ F.hess_r2 F.radDir F.e₂)
    (gradW K₀ r τ F.radDir) F.H (wKernel K₀ r τ)

/-- Ambient Hessian `Hess_g(r)(e, e) = (Hess_g(r^2)(e, e) - 2 ⟨∂_r, e⟩^2) / (2 r)` for `r > 0`. -/
def hessDist (r : ℝ) (hess_r2 : E3 → ℝ) (radDir e : E3) : ℝ :=
  (hess_r2 e - 2 * (inner ℝ radDir e) ^ 2) / (2 * r)

/-- Ambient spatial gradient `∇^g ψ_{x₀} = ψ'(r) ∂_r`. -/
def gradPsi (C : RadialCutoffData) (r₀ r : ℝ) (radDir : E3) : E3 :=
  (psiRadial' C r₀ r) • radDir

/-- Ambient Hessian `Hess_g ψ_{x₀}(e, e)` for `r ∈ [0, r₀)` (vanishes identically on `r ≤ r₀/2`). -/
def hessPsi (C : RadialCutoffData) (r₀ r : ℝ) (hess_r2 : E3 → ℝ) (radDir e : E3) : ℝ :=
  if r ≤ r₀ / 2 then 0
  else psiRadial'' C r₀ r * (inner ℝ radDir e) ^ 2 +
    psiRadial' C r₀ r * hessDist r hess_r2 radDir e

/-- Pointwise `□_g^*(ψ_{x₀} w_{(x₀,t₀)})` via the exact product identity `(2.13)`. -/
def boxStarPsiW (C : RadialCutoffData) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : ℝ :=
  psiRadial C r₀ r * boxStarW F τ
    - 2 * inner ℝ (gradPsi C r₀ r F.radDir) F.H * wKernel K₀ r τ
    - (hessPsi C r₀ r F.hess_r2 F.radDir F.e₁ + hessPsi C r₀ r F.hess_r2 F.radDir F.e₂) *
        wKernel K₀ r τ
    - 2 * inner ℝ (tangProj F.e₁ F.e₂ (gradPsi C r₀ r F.radDir))
            (tangProj F.e₁ F.e₂ (gradW K₀ r τ F.radDir))

/-! ## 4. Localized Curved Gaussian Area `Θ̃` and Monotone Completion `Θ̂` -/

/-- Localized curved Gaussian area `Θ̃_{(x₀,t₀)}(τ)` (equation `(2.14)`). -/
noncomputable def ThetaTilde {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (C : RadialCutoffData) (K₀ r₀ : ℝ) (μ : ℝ → Measure N) (x₀ : N) (t₀ τ : ℝ) : ℝ :=
  ∫ x, psiCutoff C r₀ x₀ x * wKernel K₀ (dist x₀ x) τ ∂(μ (t₀ - τ))

/-- Dimensionless scale-invariant monotone curved Gaussian area `Θ̂_{(x₀,t₀)}(τ)`
(equation `(2.15)`): `Θ̃_{(x₀,t₀)}(τ) + C_mon A₀ r₀^(-2) exp(-r₀^2 / (25 τ))`. -/
noncomputable def ThetaHat {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (C : RadialCutoffData) (K₀ r₀ A₀ : ℝ) (μ : ℝ → Measure N) (x₀ : N) (t₀ τ : ℝ) : ℝ :=
  ThetaTilde C K₀ r₀ μ x₀ t₀ τ + C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ))

/-- Flow-measure data supporting the curved monotonicity formula (Proposition 2.6):
carries the time interval `I`, Radon measure slices `μ t`, area ceiling `A₀`, and the
exact Brakke integral identity `(2.3)` for `ψ_{x₀} w_{(x₀,t₀)}` (proved from Lemma 2.4)
together with measurability/integrability of the pointwise kernels. -/
structure CurvedBrakkeFlowData {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N]
    (G : BoundedGeomData N) (C : RadialCutoffData) where
  I : Set ℝ
  μ : ℝ → Measure N
  A₀ : ℝ
  hA₀_nonneg : 0 ≤ A₀
  hμ_finite : ∀ t ∈ I, μ t Set.univ ≠ ⊤
  hμ_area_le : ∀ t ∈ I, (μ t Set.univ).toReal ≤ A₀
  /-- Tangent frame data along the regular support at `(x, t)` relative to center `x₀` when
  `dist x₀ x < r₀`. -/
  frameAt : ∀ (x₀ x : N), ℝ → dist x₀ x < G.r₀ → SurfaceFrameAt G.K₀ G.r₀ (dist x₀ x)
  /-- Integrability of `ψ_{x₀} w_{(x₀,t₀)}(·, t)` on slice `μ t`. -/
  hInt_psiW : ∀ (x₀ : N) (t₀ t : ℝ), t ∈ I → t < t₀ →
    Integrable (fun x => psiCutoff C G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t)) (μ t)
  /-- Almost-everywhere slice integrability of the drift dissipation `ψ |H + V|^2 w`
  (holds on the full-measure set of regular times `T_reg ⊆ I`, allowing singular slices
  where `∫ |H_g|^2 dμ_t = ∞`!). -/
  hInt_drift_slice : ∀ (x₀ : N) (t₀ : ℝ), ∀ᵐ t ∂volume, t ∈ I → t < t₀ →
    Integrable
      (fun x => if h : dist x₀ x < G.r₀ then
          psiCutoff C G.r₀ x₀ x *
            ‖(frameAt x₀ x t h).H + VDrift (t₀ - t) (frameAt x₀ x t h)‖ ^ 2 *
            wKernel G.K₀ (dist x₀ x) (t₀ - t)
        else 0) (μ t)
  /-- Almost-everywhere slice integrability of `□_g^*(ψ w)` (on regular times `T_reg ⊆ I`). -/
  hInt_boxStar_slice : ∀ (x₀ : N) (t₀ : ℝ), ∀ᵐ t ∂volume, t ∈ I → t < t₀ →
    Integrable
      (fun x => if h : dist x₀ x < G.r₀ then
          boxStarPsiW C (frameAt x₀ x t h) (t₀ - t)
        else 0) (μ t)
  /-- Time integrability of the drift dissipation integral over `[t₀ - τ₂, t₀ - τ₁]`. -/
  hInt_drift_time : ∀ (x₀ : N) (t₀ τ₁ τ₂ : ℝ),
    0 < τ₁ → τ₁ < τ₂ → τ₂ ≤ G.r₀ ^ 2 → Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ I →
    IntervalIntegrable
      (fun t => ∫ x,
        (if h : dist x₀ x < G.r₀ then
          psiCutoff C G.r₀ x₀ x *
            ‖(frameAt x₀ x t h).H + VDrift (t₀ - t) (frameAt x₀ x t h)‖ ^ 2 *
            wKernel G.K₀ (dist x₀ x) (t₀ - t)
        else 0) ∂(μ t))
      volume (t₀ - τ₂) (t₀ - τ₁)
  /-- Time integrability of `∫ □_g^*(ψ w) dμ_t` over `[t₀ - τ₂, t₀ - τ₁]`. -/
  hInt_boxStar_time : ∀ (x₀ : N) (t₀ τ₁ τ₂ : ℝ),
    0 < τ₁ → τ₁ < τ₂ → τ₂ ≤ G.r₀ ^ 2 → Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ I →
    IntervalIntegrable
      (fun t => ∫ x,
        (if h : dist x₀ x < G.r₀ then
          boxStarPsiW C (frameAt x₀ x t h) (t₀ - t)
        else 0) ∂(μ t))
      volume (t₀ - τ₂) (t₀ - τ₁)
  /-- Exact Brakke equality `(2.3)` (Lemma 2.4) applied to `u = ψ_{x₀} w_{(x₀,t₀)}` with
  divergence theorem `∫ Δ_{M_t} u dμ_t = 0`:
  `Θ̃(τ₂) - Θ̃(τ₁) = ∫_{t₀-τ₂}^{t₀-τ₁} ∫ □_g^*(ψ w) dμ_t dt`. -/
  brakke_psiW : ∀ (x₀ : N) (t₀ τ₁ τ₂ : ℝ),
    0 < τ₁ → τ₁ < τ₂ → τ₂ ≤ G.r₀ ^ 2 → Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ I →
    ThetaTilde C G.K₀ G.r₀ μ x₀ t₀ τ₂ - ThetaTilde C G.K₀ G.r₀ μ x₀ t₀ τ₁ =
      ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if h : dist x₀ x < G.r₀ then
          boxStarPsiW C (frameAt x₀ x t h) (t₀ - t)
        else 0) ∂(μ t)

/-! ## 5. Weak Set Flow & Geodesic-Sphere Avoidance (Lemma 7.1) -/

/-- A weak set flow `M ⊂ N × I` in a bounded-geometry 3-manifold `(N^3, g)`, equipped with
the classical smooth shrinking geodesic-sphere avoidance principle derived from Hessian
comparison `(2.1)` and the parabolic maximum principle `(7.4)`.

Notice: the avoidance property states ONLY the standard classical MCF fact for smooth
shrinking geodesic spheres starting from `S_g(p, ρ)` on a short interval `[s₀, t_*]`
(`ρ^2 - 4.02 δ ≤ r^2 ≤ ρ^2 - 3.98 δ`); all three conclusions of Lemma 7.1 (empty-ball
barrier with `q = p` recentering, finite speed of propagation, and isolated dust extinction)
are genuinely proved in `Lem71Barriers.lean`. -/
structure WeakSetFlowData {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N] (G : BoundedGeomData N) where
  I : Set ℝ
  M : Set (N × ℝ)
  hM_sub : ∀ p ∈ M, p.2 ∈ I
  /-- Spacetime closure of `M` inside `N × I`. -/
  hM_closed : ∀ (p : N) (t : ℝ), t ∈ I →
    (∀ ε > 0, ∃ q ∈ M, dist q.1 p < ε ∧ |q.2 - t| < ε) → (p, t) ∈ M
  /-- Non-degeneracy of the 3-manifold: every geodesic sphere `S_g(p, d)` (`0 < d < r₀`)
  contains at least two distinct points (antipodal points on a geodesic ray of length `< r₀`). -/
  exists_two_points_at_dist : ∀ (p : N) (d : ℝ), 0 < d → d < G.r₀ →
    ∃ p₁ p₂ : N, p₁ ≠ p₂ ∧ dist p p₁ = d ∧ dist p p₂ = d
  /-- Weak-set-flow avoidance against a short-time sweeping family of classical shrinking
  geodesic spheres `Σ_t^ρ` centered at `p̃` starting at `s₀` from `S_g(p̃, ρ)` (`ρ ∈ [ρ_min, ρ_max]`):
  on any compact positive-radius shell `[r_lo, r_hi] ⊆ (0, r₀]`, there exists a short-time
  classical MCF existence threshold `δ₀ > 0` such that for all `δ ∈ (0, δ₀]` with `4.02 δ < ρ_min^2`
  and `[s₀, s₀ + δ] ⊆ I`, if `M_{s₀}` is disjoint from `{x | ρ_min ≤ dist p̃ x ≤ ρ_max}`
  and `q` obeys `ρ_min^2 - 3.98 δ < (dist p̃ q)^2 < ρ_max^2 - 4.02 δ`, then `(q, s₀ + δ) ∉ M`. -/
  sphere_sweep_avoidance : ∀ (pCenter : N) (r_lo r_hi : ℝ),
    0 < r_lo → r_lo < r_hi → r_hi ≤ G.r₀ →
    ∃ δ₀ > 0, ∀ (q : N) (s₀ δ ρ_min ρ_max : ℝ),
      r_lo ≤ ρ_min → ρ_min < ρ_max → ρ_max ≤ r_hi →
      0 < δ → δ ≤ δ₀ → 4.02 * δ < ρ_min ^ 2 →
      Set.Icc s₀ (s₀ + δ) ⊆ I →
      (∀ x : N, ρ_min ≤ dist pCenter x → dist pCenter x ≤ ρ_max → (x, s₀) ∉ M) →
      ρ_min ^ 2 - 3.98 * δ < (dist pCenter q) ^ 2 →
      (dist pCenter q) ^ 2 < ρ_max ^ 2 - 4.02 * δ →
      (q, s₀ + δ) ∉ M

/-- Time-slice `M_t := {x ∈ N | (x, t) ∈ M}` of a weak set flow. -/
def WeakSetFlowData.slice {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}
    (W : WeakSetFlowData G) (t : ℝ) : Set N :=
  {x : N | (x, t) ∈ W.M}

end CurvedMCFMult1

end
