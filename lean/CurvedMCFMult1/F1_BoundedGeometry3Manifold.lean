module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Foundation F1 — Smooth Connected Complete Bounded-Geometry Riemannian 3-Manifolds

Genuine Mathlib `v4.37.1` formalization of equations `(1.1)`–`(1.3)` of the paper
(*Ilmanen's (1995) Multiplicity One Conjecture Holds for Surface Mean Curvature Flow
in Bounded-Geometry 3-Manifolds Over Finite Time*):
1. Smooth connected complete Riemannian 3-manifolds `(N^3, g)` via Mathlib's
   `IsManifold 𝓘(ℝ, E3) ∞ N`, `RiemannianBundle`, `IsContMDiffRiemannianBundle`,
   and `IsRiemannianManifold`.
2. Levi-Civita connection `lcConn` directly from Mathlib's
   `CovariantDerivative.leviCivitaConnection`.
3. Genuine Riemann curvature endomorphism `riemannCurvEnd`, `(0, 4)` Riemann tensor
   `riemannTensor`, sectional curvature `sectionalCurv`, iterated covariant derivatives
   `covDerivRm k`, Riemannian gradient `riemGrad`, and Riemannian Hessian `riemHess`.
4. Intrinsic geodesics `IsGeodesic`, exponential map `riemExp`, and injectivity radius
   `injRadiusAt` / `injRadius` in `ℝ≥0∞`.
5. Bounded-geometry structure `BoundedGeometry3Data` matching `(1.1)`–`(1.3)`,
   ambient scale `r₀`, and dimensionless ratios `Ktilde k = K_k r₀^(2+k)`.
6. Concrete compiled witness: flat Euclidean space `E3 = EuclideanSpace ℝ (Fin 3)`
   satisfying `BoundedGeometry3Data` with `r_inj = ⊤`, `K _ = 0`, `r₀ = 1`
   (`0` open proofs, `0` custom axioms).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Foundations

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-- Standard 3-dimensional Euclidean model space `(ℝ³, g_Eucl)`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Standard 2-dimensional Euclidean model space `(ℝ², g_Eucl)`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Smooth vector field type on a manifold modeled on `E3`. -/
abbrev VecField3 (N : Type*) [TopologicalSpace N] [ChartedSpace E3 N] : Type _ :=
  ∀ x : N, TangentSpace 𝓘(ℝ, E3) x

/-- Predicate that a vector field on a smooth 3-manifold is `C^∞`. -/
def IsSmoothVecField {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] (V : VecField3 N) : Prop :=
  ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent ∞
    (fun x : N => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E3) N))

/-- Smooth embedding between finite-dimensional smooth manifolds: `C^∞`, injective
differential (`mfderiv`) at every point, and topological embedding (`Topology.IsEmbedding`). -/
def IsSmoothImmEmb {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    (f : M₁ → M₂) : Prop :=
  ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f ∧
  (∀ x : M₁, Function.Injective (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x)) ∧
  Topology.IsEmbedding f

section Riemannian3Manifold

variable (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
  [IsManifold 𝓘(ℝ, E3) ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N]

/-- The unique Levi-Civita connection `∇^g` on `(N^3, g)`, directly from Mathlib. -/
noncomputable def lcConn :
    CovariantDerivative 𝓘(ℝ, E3) E3 (TangentSpace 𝓘(ℝ, E3) : N → Type _) :=
  CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) N

/-- Directional covariant derivative `(∇^g_X Y)(x)` of vector field `Y` along `X`. -/
noncomputable def covDerivVec (X Y : VecField3 N) (x : N) : TangentSpace 𝓘(ℝ, E3) x :=
  lcConn N Y x (X x)

/-- Genuine Riemann curvature endomorphism
`R_g(X, Y) Z := ∇_X(∇_Y Z) - ∇_Y(∇_X Z) - ∇_{[X, Y]} Z`. -/
noncomputable def riemannCurvEnd (X Y Z : VecField3 N) (x : N) : TangentSpace 𝓘(ℝ, E3) x :=
  covDerivVec N X (covDerivVec N Y Z) x
    - covDerivVec N Y (covDerivVec N X Z) x
    - lcConn N Z x (VectorField.mlieBracket 𝓘(ℝ, E3) X Y x)

/-- `(0, 4)` Riemann curvature tensor `Rm_g(X, Y, Z, W) := ⟨R_g(X, Y) Z, W⟩_g`. -/
noncomputable def riemannTensor (X Y Z W : VecField3 N) (x : N) : ℝ :=
  inner ℝ (riemannCurvEnd N X Y Z x) (W x)

/-- Sectional curvature `Sec_g(X, Y)(x) := ⟨R_g(X, Y) Y, X⟩_g / (‖X‖² ‖Y‖² - ⟨X, Y⟩²)`
(standard convention where the round sphere has positive curvature). -/
noncomputable def sectionalCurv (X Y : VecField3 N) (x : N) : ℝ :=
  riemannTensor N X Y Y X x / (‖X x‖ ^ 2 * ‖Y x‖ ^ 2 - (inner ℝ (X x) (Y x)) ^ 2)

/-- Scalar differential `du_x(v) ∈ ℝ` of a function `u : N → ℝ` along `v ∈ T_x N`. -/
noncomputable def scalarDiff (u : N → ℝ) (x : N) :
    TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ :=
  (NormedSpace.fromTangentSpace (u x)).toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) u x)

/-- Iterated covariant derivative `(∇^k Rm_g)(V_0, ..., V_{3+k})(x)` defined inductively via
the Leibniz rule from the Levi-Civita connection `lcConn`. -/
noncomputable def covDerivRm :
    ∀ k : ℕ, (Fin (4 + k) → VecField3 N) → N → ℝ
  | 0, V, x => riemannTensor N (V 0) (V 1) (V 2) (V 3) x
  | k + 1, V, x =>
    let tail : Fin (4 + k) → VecField3 N := fun j => V j.succ
    let V0 := V 0
    scalarDiff N (fun p => covDerivRm k tail p) x (V0 x)
      - ∑ j : Fin (4 + k),
          covDerivRm k (Function.update tail j (covDerivVec N V0 (tail j))) x

/-- Riemannian gradient `∇^g u(x) ∈ T_x N` defined via the Riesz dual of `du_x`. -/
noncomputable def riemGrad (u : N → ℝ) (x : N) : TangentSpace 𝓘(ℝ, E3) x :=
  (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E3) x)).symm (scalarDiff N u x)

/-- Riemannian Hessian `Hess_g u(x)(v, w) := ⟨∇^g_v (∇^g u), w⟩_g`. -/
noncomputable def riemHess (u : N → ℝ) (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x) : ℝ :=
  inner ℝ (lcConn N (riemGrad N u) x v) w

/-- Velocity vector `γ'(t) ∈ T_{γ(t)} N` of a curve `γ : ℝ → N`. -/
noncomputable def curveVel (γ : ℝ → N) (t : ℝ) : TangentSpace 𝓘(ℝ, E3) (γ t) :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))

/-- Intrinsic smooth constant-speed geodesic `γ : ℝ → N`: smooth, constant speed, and
vanishing covariant acceleration `∇_{γ'} γ' = 0` at every `t ∈ ℝ` (via any local smooth
extension of `γ'` along the immersed germ). -/
def IsGeodesic (γ : ℝ → N) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ γ ∧
  (∀ t : ℝ, ‖curveVel N γ t‖ = ‖curveVel N γ 0‖) ∧
  (∀ t : ℝ, curveVel N γ t = 0 ∨
    ∃ V : VecField3 N, IsSmoothVecField V ∧
      (∀ᶠ s in 𝓝 t, V (γ s) = curveVel N γ s) ∧
      lcConn N V (γ t) (curveVel N γ t) = 0)

/-- Geodesic existence predicate for an initial tangent vector `(x, v)`. -/
def HasGeodesicFrom (x : N) (v : TangentSpace 𝓘(ℝ, E3) x) : Prop :=
  ∃ (γ : ℝ → N) (h0 : γ 0 = x),
    IsGeodesic N γ ∧ (h0 ▸ curveVel N γ 0) = v

/-- Riemannian exponential map `exp_x^g(v) := γ_{x, v}(1)` when the geodesic exists
(and `x` otherwise). -/
noncomputable def riemExp (x : N) (v : TangentSpace 𝓘(ℝ, E3) x) : N :=
  open Classical in
  if h : HasGeodesicFrom N x v then (Classical.choose h) 1 else x

/-- Riemannian logarithm map `exp_x⁻¹ : N → T_x N` on `Metric.ball x r` (`0` outside),
giving the unique tangent vector `v` with `‖v‖ < r` and `riemExp N x v = y` whenever
`IsInjectiveExpRadius N x r`. -/
noncomputable def riemLog (x : N) (r : ℝ) (y : N) : TangentSpace 𝓘(ℝ, E3) x :=
  open Classical in
  if h : ∃ v : TangentSpace 𝓘(ℝ, E3) x, ‖v‖ < r ∧ riemExp N x v = y
  then Classical.choose h
  else 0

/-- Open ball of radius `r` in `T_x N` as an open subset (with inherited manifold structure). -/
def tangentOpenBall (x : N) (r : ℝ) : TopologicalSpace.Opens (TangentSpace 𝓘(ℝ, E3) x) :=
  ⟨Metric.ball (0 : TangentSpace 𝓘(ℝ, E3) x) r, Metric.isOpen_ball⟩

/-- Radius `r > 0` is strictly below the injectivity radius at `x` when `exp_x^g` is a
smooth embedding from the open tangent ball `B(0, r) ⊂ T_x N` onto `B_g(x, r)`
with radial distances preserved (`d_g(x, exp_x^g(v)) = ‖v‖`). -/
def IsInjectiveExpRadius (x : N) (r : ℝ) : Prop :=
  0 < r ∧
  (∀ v : TangentSpace 𝓘(ℝ, E3) x, ‖v‖ < r → HasGeodesicFrom N x v) ∧
  IsSmoothImmEmb (E₁ := TangentSpace 𝓘(ℝ, E3) x) (E₂ := E3)
    (fun v : tangentOpenBall N x r => riemExp N x v.1) ∧
  (Set.range (fun v : tangentOpenBall N x r => riemExp N x v.1) = Metric.ball x r) ∧
  (∀ v : TangentSpace 𝓘(ℝ, E3) x, ‖v‖ < r → dist x (riemExp N x v) = ‖v‖)

/-- Pointwise injectivity radius `inj_g(x) ∈ [0, ∞]`. -/
noncomputable def injRadiusAt (x : N) : ℝ≥0∞ :=
  sSup {R : ℝ≥0∞ | ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R → IsInjectiveExpRadius N x r}

/-- Global injectivity radius `inj(N^3, g) := inf_{x ∈ N} inj_g(x) ∈ [0, ∞]`. -/
noncomputable def injRadius : ℝ≥0∞ :=
  ⨅ x : N, injRadiusAt N x

/-- Smooth local orthonormal frame of `T N` at a point `x ∈ N`. -/
def IsSmoothONFrameAt (E : Fin 3 → VecField3 N) (x : N) : Prop :=
  (∀ i : Fin 3, IsSmoothVecField (E i)) ∧
  (∀ i : Fin 3, ‖E i x‖ = 1) ∧
  (∀ i j : Fin 3, i ≠ j → inner ℝ (E i x) (E j x) = 0)

/-- Equations `(1.1)`–`(1.3)` of the paper: connected complete smooth Riemannian
3-manifold `(N^3, g)` of bounded geometry with constants `(r_inj, K, r₀)`.
Every geometric bound refers directly to the genuine Riemannian invariants
`injRadius`, `sectionalCurv`, and `covDerivRm` defined above—zero axiomatized PDE or
comparison conclusions. -/
structure BoundedGeometry3Data [CompleteSpace N] [ConnectedSpace N] where
  r_inj : ℝ≥0∞
  hr_inj_pos : 0 < r_inj
  hinj_ge : 2 * r_inj ≤ injRadius N
  K : ℕ → ℝ
  hK_nonneg : ∀ k : ℕ, 0 ≤ K k
  hSec_bound : ∀ (x : N) (X Y : VecField3 N),
    IsSmoothVecField X → IsSmoothVecField Y →
    ‖X x‖ ^ 2 * ‖Y x‖ ^ 2 - (inner ℝ (X x) (Y x)) ^ 2 ≠ 0 →
    |sectionalCurv N X Y x| ≤ K 0
  hCovRm_bound : ∀ (k : ℕ) (x : N) (E : Fin 3 → VecField3 N),
    IsSmoothONFrameAt N E x →
    ∑ α : Fin (4 + k) → Fin 3, (covDerivRm N k (fun j => E (α j)) x) ^ 2 ≤ (K k) ^ 2
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_inj : ENNReal.ofReal (4 * r₀) ≤ r_inj
  hr₀_curv : K 0 * r₀ ^ 2 ≤ 1 / 100
  /-- Global metric compatibility: `[MetricSpace N]` coincides with the Riemannian path-length
  distance induced by `g` (in addition to `IsInjectiveExpRadius` inside injectivity balls). -/
  hDist_riem : ∀ x y : N, dist x y =
    sInf { L : ℝ | ∃ γ : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ γ ∧
      γ 0 = x ∧ γ 1 = y ∧ L = ∫ t in (0 : ℝ)..1, ‖curveVel N γ t‖ }

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- Inside an injectivity ball `IsInjectiveExpRadius N x r`, `riemExp N x (riemLog N x r y) = y`
and `‖riemLog N x r y‖ = dist x y`. -/
theorem riemExp_riemLog {x : N} {r : ℝ} (hr : IsInjectiveExpRadius N x r)
    {y : N} (hy : y ∈ Metric.ball x r) :
    riemExp N x (riemLog N x r y) = y ∧ ‖riemLog N x r y‖ < r := by
  have hmem : y ∈ Set.range (fun v : tangentOpenBall N x r => riemExp N x v.1) := by
    rw [hr.2.2.2.1]; exact hy
  rcases hmem with ⟨v, hv⟩
  have hex : ∃ w : TangentSpace 𝓘(ℝ, E3) x, ‖w‖ < r ∧ riemExp N x w = y := by
    refine ⟨v.1, ?_, hv⟩
    simpa [tangentOpenBall, Metric.mem_ball, dist_zero_right] using v.2
  unfold riemLog
  simp only [hex, ↓reduceDIte]
  exact ⟨(Classical.choose_spec hex).2, (Classical.choose_spec hex).1⟩

/-- Dimensionless bounded-geometry ratios `K̃_k := K_k r₀^(2+k)` (equation `(1.3)`). -/
def BoundedGeometry3Data.Ktilde {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) (k : ℕ) : ℝ :=
  G.K k * G.r₀ ^ (2 + k)

/-- Open geodesic annulus `A_g(x, r₁, r₂)`. -/
def geodesicAnnulus {N : Type*} [MetricSpace N] (x : N) (r₁ r₂ : ℝ) : Set N :=
  Metric.ball x r₂ \ Metric.closedBall x r₁

/-- Two-sided parabolic cylinder `P_g(x, t, r) := B_g(x, r) × [t - r^2, t + r^2]`. -/
def parabolicCyl {N : Type*} [MetricSpace N] (x : N) (t r : ℝ) : Set (N × ℝ) :=
  Metric.ball x r ×ˢ Set.Icc (t - r ^ 2) (t + r ^ 2)

/-- Backward parabolic cylinder `P_g^-(x, t, r) := B_g(x, r) × [t - r^2, t]`. -/
def parabolicCylBack {N : Type*} [MetricSpace N] (x : N) (t r : ℝ) : Set (N × ℝ) :=
  Metric.ball x r ×ˢ Set.Icc (t - r ^ 2) t

end Riemannian3Manifold

/-! ## Concrete Compiled Witness: Flat Euclidean 3-Space `E3 = (ℝ³, g_Eucl)` -/

section FlatE3Witness

/-- Read out a vector field on `E3` as an `E3 → E3` map via `NormedSpace.fromTangentSpace`. -/
def vfE3Fun (V : VecField3 E3) (x : E3) : E3 :=
  NormedSpace.fromTangentSpace x (V x)

/-- Embed an `E3 → E3` map as a vector field on `E3`. -/
def ofE3Fun (f : E3 → E3) : VecField3 E3 :=
  fun x => (NormedSpace.fromTangentSpace x).symm (f x)

@[simp] theorem vfE3Fun_ofE3Fun (f : E3 → E3) (x : E3) :
    vfE3Fun (ofE3Fun f) x = f x :=
  (NormedSpace.fromTangentSpace x).apply_symm_apply (f x)

@[simp] theorem ofE3Fun_vfE3Fun (V : VecField3 E3) :
    ofE3Fun (vfE3Fun V) = V := by
  ext x; exact (NormedSpace.fromTangentSpace x).symm_apply_apply (V x)

theorem inner_tangentSpace_E3 (x : E3) (u v : TangentSpace 𝓘(ℝ, E3) x) :
    inner ℝ u v = inner ℝ (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v) :=
  rfl

/-- Helper: on `E3`, the trivialization of the tangent bundle agrees with `fromTangentSpace`. -/
lemma triv_E3_apply (x b : E3) (u : TangentSpace 𝓘(ℝ, E3) b) :
    (trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) x ⟨b, u⟩).2 =
      NormedSpace.fromTangentSpace b u := by
  simp [NormedSpace.fromTangentSpace, tangentSpaceCastModel]
  rfl

/-- Helper: `IsSmoothVecField` on `E3` is equivalent to `ContDiff ℝ ∞ (vfE3Fun V)`. -/
theorem isSmoothVecField_E3_iff (V : VecField3 E3) :
    IsSmoothVecField V ↔ ContDiff ℝ ∞ (vfE3Fun V) := by
  unfold IsSmoothVecField vfE3Fun
  constructor
  · intro h
    have hcomp := (contMDiff_snd_tangentBundle_modelSpace E3 𝓘(ℝ, E3)).comp h
    exact contMDiff_iff_contDiff.mp hcomp
  · intro h x
    rw [contMDiffAt_section_iff]
    have heq : (fun b : E3 => (trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) x ⟨b, V b⟩).2) =
        fun p : E3 => NormedSpace.fromTangentSpace p (V p) :=
      funext (fun b => triv_E3_apply x b (V b))
    rw [heq]
    exact contMDiffAt_iff_contDiffAt.mpr h.contDiffAt

/-- Helper: `MDifferentiableAt` of a tangent-bundle section on `E3` from `DifferentiableAt`. -/
lemma mdifferentiableAt_section_E3 (V : VecField3 E3) (x : E3)
    (hV : DifferentiableAt ℝ (vfE3Fun V) x) :
    MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent
      (fun p : E3 => (⟨p, V p⟩ : TangentBundle 𝓘(ℝ, E3) E3)) x := by
  rw [mdifferentiableAt_section_iff]
  have heq : (fun b : E3 => (trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) x ⟨b, V b⟩).2) =
      vfE3Fun V :=
    funext (fun b => triv_E3_apply x b (V b))
  rw [heq]
  exact mdifferentiableAt_iff_differentiableAt.mpr hV

/-- On `E3`, the Levi-Civita connection agrees with the standard Fréchet derivative
on every differentiable vector field. -/
theorem lcConn_E3_eq_fderiv (Y : VecField3 E3) (x : E3) (v : TangentSpace 𝓘(ℝ, E3) x)
    (hY : DifferentiableAt ℝ (vfE3Fun Y) x) :
    NormedSpace.fromTangentSpace x (lcConn E3 Y x v) =
      fderiv ℝ (vfE3Fun Y) x (NormedSpace.fromTangentSpace x v) := by
  apply ext_inner_right ℝ
  intro w
  let v₀ : E3 := NormedSpace.fromTangentSpace x v
  let X : VecField3 E3 := ofE3Fun (fun _ => v₀)
  let Z : VecField3 E3 := ofE3Fun (fun _ => w)
  have hX_diff : DifferentiableAt ℝ (vfE3Fun X) x := by
    have : vfE3Fun X = fun _ => v₀ := funext (vfE3Fun_ofE3Fun (fun _ => v₀))
    rw [this]; exact differentiableAt_const v₀
  have hZ_diff : DifferentiableAt ℝ (vfE3Fun Z) x := by
    have : vfE3Fun Z = fun _ => w := funext (vfE3Fun_ofE3Fun (fun _ => w))
    rw [this]; exact differentiableAt_const w
  have hX := mdifferentiableAt_section_E3 X x hX_diff
  have hZ := mdifferentiableAt_section_E3 Z x hZ_diff
  have hY' := mdifferentiableAt_section_E3 Y x hY
  have hK := CovariantDerivative.leviCivitaConnection_apply_inner (I := 𝓘(ℝ, E3)) (M := E3)
    (X := X) (Y := Y) (Z := Z) (x := x) hX hY' hZ
  have hXv : X x = v := (NormedSpace.fromTangentSpace x).symm_apply_apply v
  have hZw : NormedSpace.fromTangentSpace x (Z x) = w :=
    (NormedSpace.fromTangentSpace x).apply_symm_apply w
  have hLHS : inner ℝ (NormedSpace.fromTangentSpace x (lcConn E3 Y x v)) w =
      inner ℝ (lcConn E3 Y x (X x)) (Z x) := by
    rw [hXv, inner_tangentSpace_E3, hZw]
  rw [hLHS]
  change inner ℝ (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) E3 Y x (X x)) (Z x) = _
  rw [hK]
  have hdYZ : mvfderiv 𝓘(ℝ, E3) (fun p : E3 => inner ℝ (Y p) (Z p)) x (X x) =
      inner ℝ (fderiv ℝ (vfE3Fun Y) x v₀) w := by
    have hfun : (fun p : E3 => inner ℝ (Y p) (Z p)) = (fun u : E3 => inner ℝ w u) ∘ vfE3Fun Y := by
      ext p; simp only [Function.comp_apply, inner_tangentSpace_E3, Z, ofE3Fun,
        ContinuousLinearEquiv.apply_symm_apply]
      exact real_inner_comm _ _
    rw [hfun, hXv]
    unfold mvfderiv
    rw [mfderiv_eq_fderiv]
    have h1 : HasFDerivAt ((fun u : E3 => inner ℝ w u) ∘ vfE3Fun Y)
        ((innerSL ℝ (E := E3) w).comp (fderiv ℝ (vfE3Fun Y) x)) x :=
      (innerSL ℝ (E := E3) w).hasFDerivAt.comp x hY.hasFDerivAt
    change (fderiv ℝ ((fun u : E3 => inner ℝ w u) ∘ vfE3Fun Y) x) v₀ = _
    rw [h1.fderiv]
    exact (real_inner_comm w (fderiv ℝ (vfE3Fun Y) x v₀)).symm
  have hdZX : mvfderiv 𝓘(ℝ, E3) (fun p : E3 => inner ℝ (Z p) (X p)) x (Y x) = 0 := by
    have hfun : (fun p : E3 => inner ℝ (Z p) (X p)) = fun _ => inner ℝ w v₀ := by
      ext p; simp [inner_tangentSpace_E3, X, Z, ofE3Fun]
    rw [hfun]
    unfold mvfderiv
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun _ : E3 => inner ℝ w v₀) x) (vfE3Fun Y x) = 0
    simp
  have hdXY : mvfderiv 𝓘(ℝ, E3) (fun p : E3 => inner ℝ (X p) (Y p)) x (Z x) =
      inner ℝ v₀ (fderiv ℝ (vfE3Fun Y) x w) := by
    have hfun : (fun p : E3 => inner ℝ (X p) (Y p)) = (fun u : E3 => inner ℝ v₀ u) ∘ vfE3Fun Y := by
      ext p; simp [inner_tangentSpace_E3, X, ofE3Fun, vfE3Fun]
    rw [hfun]
    unfold mvfderiv
    rw [mfderiv_eq_fderiv]
    have h1 : HasFDerivAt ((fun u : E3 => inner ℝ v₀ u) ∘ vfE3Fun Y)
        ((innerSL ℝ (E := E3) v₀).comp (fderiv ℝ (vfE3Fun Y) x)) x :=
      (innerSL ℝ (E := E3) v₀).hasFDerivAt.comp x hY.hasFDerivAt
    change (fderiv ℝ ((fun u : E3 => inner ℝ v₀ u) ∘ vfE3Fun Y) x) (NormedSpace.fromTangentSpace x (Z x)) = _
    rw [h1.fderiv, hZw]; rfl
  have hbrXZ : VectorField.mlieBracket 𝓘(ℝ, E3) X Z x = 0 := by
    apply (NormedSpace.fromTangentSpace x).injective
    rw [map_zero, ← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change fderivWithin ℝ (fun _ : E3 => w) Set.univ x v₀ -
      fderivWithin ℝ (fun _ : E3 => v₀) Set.univ x w = 0
    rw [fderivWithin_univ, fderivWithin_univ]
    simp
  have hbrYX : NormedSpace.fromTangentSpace x (VectorField.mlieBracket 𝓘(ℝ, E3) Y X x) =
      - fderiv ℝ (vfE3Fun Y) x v₀ := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change fderivWithin ℝ (fun _ : E3 => v₀) Set.univ x (vfE3Fun Y x) -
      fderivWithin ℝ (vfE3Fun Y) Set.univ x v₀ = -fderiv ℝ (vfE3Fun Y) x v₀
    rw [fderivWithin_univ, fderivWithin_univ]
    simp
  have hbrZY : NormedSpace.fromTangentSpace x (VectorField.mlieBracket 𝓘(ℝ, E3) Z Y x) =
      fderiv ℝ (vfE3Fun Y) x w := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change fderivWithin ℝ (vfE3Fun Y) Set.univ x w -
      fderivWithin ℝ (fun _ : E3 => w) Set.univ x (vfE3Fun Y x) = fderiv ℝ (vfE3Fun Y) x w
    rw [fderivWithin_univ, fderivWithin_univ]
    simp
  change (mvfderiv 𝓘(ℝ, E3) (fun p : E3 => inner ℝ (Y p) (Z p)) x (X x) +
      mvfderiv 𝓘(ℝ, E3) (fun p : E3 => inner ℝ (Z p) (X p)) x (Y x) -
      mvfderiv 𝓘(ℝ, E3) (fun p : E3 => inner ℝ (X p) (Y p)) x (Z x) -
      inner ℝ (Y x) (VectorField.mlieBracket 𝓘(ℝ, E3) X Z x) -
      inner ℝ (Z x) (VectorField.mlieBracket 𝓘(ℝ, E3) Y X x) +
      inner ℝ (X x) (VectorField.mlieBracket 𝓘(ℝ, E3) Z Y x)) / 2 =
    inner ℝ (fderiv ℝ (vfE3Fun Y) x v₀) w
  rw [hdYZ, hdZX, hdXY, hbrXZ, inner_zero_right]
  rw [inner_tangentSpace_E3 x (Z x) _, hZw, hbrYX]
  rw [inner_tangentSpace_E3 x (X x) _, hXv, hbrZY]
  rw [inner_neg_right, real_inner_comm w]
  ring

/-- On flat `E3`, the genuine Riemann curvature endomorphism vanishes identically on
smooth vector fields (by symmetry of second Fréchet derivatives). -/
theorem riemannCurvEnd_E3_eq_zero (X Y Z : VecField3 E3)
    (hX : IsSmoothVecField X) (hY : IsSmoothVecField Y) (hZ : IsSmoothVecField Z) (x : E3) :
    riemannCurvEnd E3 X Y Z x = 0 := by
  apply (NormedSpace.fromTangentSpace x).injective
  rw [map_zero]
  have hXc : ContDiff ℝ ∞ (vfE3Fun X) := (isSmoothVecField_E3_iff X).mp hX
  have hYc : ContDiff ℝ ∞ (vfE3Fun Y) := (isSmoothVecField_E3_iff Y).mp hY
  have hZc : ContDiff ℝ ∞ (vfE3Fun Z) := (isSmoothVecField_E3_iff Z).mp hZ
  have hDZ : ContDiff ℝ ∞ (fun p => fderiv ℝ (vfE3Fun Z) p) := hZc.fderiv_right (by simp)
  have hDYZ : ContDiff ℝ ∞ (fun p => fderiv ℝ (vfE3Fun Z) p (vfE3Fun Y p)) := hDZ.clm_apply hYc
  have hDXZ : ContDiff ℝ ∞ (fun p => fderiv ℝ (vfE3Fun Z) p (vfE3Fun X p)) := hDZ.clm_apply hXc
  have hcovY : vfE3Fun (covDerivVec E3 Y Z) = fun p => fderiv ℝ (vfE3Fun Z) p (vfE3Fun Y p) := by
    ext p
    exact congrArg (fun u : E3 => u.ofLp _)
      (lcConn_E3_eq_fderiv Z p (Y p) (hZc.differentiable (by simp) p))
  have hcovX : vfE3Fun (covDerivVec E3 X Z) = fun p => fderiv ℝ (vfE3Fun Z) p (vfE3Fun X p) := by
    ext p
    exact congrArg (fun u : E3 => u.ofLp _)
      (lcConn_E3_eq_fderiv Z p (X p) (hZc.differentiable (by simp) p))
  unfold riemannCurvEnd
  rw [map_sub, map_sub]
  rw [show covDerivVec E3 X (covDerivVec E3 Y Z) x = lcConn E3 (covDerivVec E3 Y Z) x (X x) from rfl]
  rw [show covDerivVec E3 Y (covDerivVec E3 X Z) x = lcConn E3 (covDerivVec E3 X Z) x (Y x) from rfl]
  rw [lcConn_E3_eq_fderiv (covDerivVec E3 Y Z) x (X x)
      (by rw [hcovY]; exact hDYZ.differentiable (by simp) x)]
  rw [lcConn_E3_eq_fderiv (covDerivVec E3 X Z) x (Y x)
      (by rw [hcovX]; exact hDXZ.differentiable (by simp) x)]
  rw [lcConn_E3_eq_fderiv Z x _ (hZc.differentiable (by simp) x)]
  rw [hcovY, hcovX]
  have hbr : NormedSpace.fromTangentSpace x (VectorField.mlieBracket 𝓘(ℝ, E3) X Y x) =
      fderiv ℝ (vfE3Fun Y) x (vfE3Fun X x) - fderiv ℝ (vfE3Fun X) x (vfE3Fun Y x) := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change fderivWithin ℝ (vfE3Fun Y) Set.univ x (vfE3Fun X x) -
      fderivWithin ℝ (vfE3Fun X) Set.univ x (vfE3Fun Y x) = _
    rw [fderivWithin_univ, fderivWithin_univ]
  rw [hbr, map_sub]
  have h1 : fderiv ℝ (fun p => fderiv ℝ (vfE3Fun Z) p (vfE3Fun Y p)) x (vfE3Fun X x) =
      fderiv ℝ (vfE3Fun Z) x (fderiv ℝ (vfE3Fun Y) x (vfE3Fun X x)) +
        fderiv ℝ (fderiv ℝ (vfE3Fun Z)) x (vfE3Fun X x) (vfE3Fun Y x) := by
    have hf := (hDZ.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hYc.differentiable (by simp) x).hasFDerivAt
    simpa using congrArg (fun L => L (vfE3Fun X x)) hf.fderiv
  have h2 : fderiv ℝ (fun p => fderiv ℝ (vfE3Fun Z) p (vfE3Fun X p)) x (vfE3Fun Y x) =
      fderiv ℝ (vfE3Fun Z) x (fderiv ℝ (vfE3Fun X) x (vfE3Fun Y x)) +
        fderiv ℝ (fderiv ℝ (vfE3Fun Z)) x (vfE3Fun Y x) (vfE3Fun X x) := by
    have hf := (hDZ.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hXc.differentiable (by simp) x).hasFDerivAt
    simpa using congrArg (fun L => L (vfE3Fun Y x)) hf.fderiv
  change fderiv ℝ (fun p => fderiv ℝ (vfE3Fun Z) p (vfE3Fun Y p)) x (vfE3Fun X x) -
      fderiv ℝ (fun p => fderiv ℝ (vfE3Fun Z) p (vfE3Fun X p)) x (vfE3Fun Y x) -
      (fderiv ℝ (vfE3Fun Z) x (fderiv ℝ (vfE3Fun Y) x (vfE3Fun X x)) -
        fderiv ℝ (vfE3Fun Z) x (fderiv ℝ (vfE3Fun X) x (vfE3Fun Y x))) = 0
  rw [h1, h2]
  have hsymm : fderiv ℝ (fderiv ℝ (vfE3Fun Z)) x (vfE3Fun X x) (vfE3Fun Y x) =
      fderiv ℝ (fderiv ℝ (vfE3Fun Z)) x (vfE3Fun Y x) (vfE3Fun X x) :=
    (hZc.contDiffAt.isSymmSndFDerivAt (by simp)).eq (vfE3Fun X x) (vfE3Fun Y x)
  rw [hsymm]
  abel

/-- On flat `E3`, every iterated covariant derivative `∇^k Rm_g` vanishes identically on
smooth vector fields. -/
theorem covDerivRm_E3_eq_zero :
    ∀ (k : ℕ) (V : Fin (4 + k) → VecField3 E3),
      (∀ j, IsSmoothVecField (V j)) → ∀ x : E3, covDerivRm E3 k V x = 0
  | 0, V, hV, x => by
    simp [covDerivRm, riemannTensor, riemannCurvEnd_E3_eq_zero _ _ _ (hV 0) (hV 1) (hV 2) x]
  | k + 1, V, hV, x => by
    simp only [covDerivRm]
    have hfun : (fun p => covDerivRm E3 k (fun j => V j.succ) p) = fun _ => (0 : ℝ) := by
      ext p; exact covDerivRm_E3_eq_zero k (fun j => V j.succ) (fun j => hV j.succ) p
    rw [hfun]
    have hsd : scalarDiff E3 (fun _ : E3 => (0 : ℝ)) x (V 0 x) = 0 := by
      simp [scalarDiff, mfderiv_const]
    rw [hsd, zero_sub]
    have hsum : ∀ j : Fin (4 + k),
        covDerivRm E3 k (Function.update (fun i => V i.succ) j
          (covDerivVec E3 (V 0) (V j.succ))) x = 0 := by
      intro j
      apply covDerivRm_E3_eq_zero k
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        rw [isSmoothVecField_E3_iff]
        have hEq : vfE3Fun (covDerivVec E3 (V 0) (V i.succ)) =
            fun p => fderiv ℝ (vfE3Fun (V i.succ)) p (vfE3Fun (V 0) p) := by
          funext p
          exact lcConn_E3_eq_fderiv (V i.succ) p (V 0 p)
            (((isSmoothVecField_E3_iff _).mp (hV i.succ)).differentiable (by simp) p)
        rw [hEq]
        exact (((isSmoothVecField_E3_iff _).mp (hV i.succ)).fderiv_right (by simp)).clm_apply
          ((isSmoothVecField_E3_iff _).mp (hV 0))
      · simp [Function.update_of_ne hij, hV]
    simp [hsum]

/-- Velocity readout on `E3`: `fromTangentSpace (γ t) (curveVel E3 γ t) = deriv γ t`. -/
theorem fromTangentSpace_curveVel_E3 (γ : ℝ → E3) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t) (curveVel E3 γ t) = deriv γ t := by
  unfold curveVel
  rw [mfderiv_eq_fderiv]
  rfl

/-- Straight lines `t ↦ x + t • v` are genuine geodesics in `E3`. -/
theorem isGeodesic_line_E3 (x v : E3) : IsGeodesic E3 (fun t : ℝ => x + t • v) := by
  have hd : ∀ s : ℝ, deriv (fun u : ℝ => x + u • v) s = v := fun s => by
    have h1 : HasDerivAt (fun u : ℝ => x + u • v) (0 + (1 : ℝ) • v) s :=
      (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const v)
    simpa using h1.deriv
  have hvel : ∀ t : ℝ, curveVel E3 (fun s : ℝ => x + s • v) t =
      (NormedSpace.fromTangentSpace (x + t • v)).symm v := by
    intro t
    apply (NormedSpace.fromTangentSpace (x + t • v)).injective
    rw [fromTangentSpace_curveVel_E3 (fun s : ℝ => x + s • v) t,
      ContinuousLinearEquiv.apply_symm_apply, hd t]
  refine ⟨?_, ?_, ?_⟩
  · rw [contMDiff_iff_contDiff]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  · intro t
    rw [norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace,
      fromTangentSpace_curveVel_E3 (fun s : ℝ => x + s • v) t,
      fromTangentSpace_curveVel_E3 (fun s : ℝ => x + s • v) 0, hd t, hd 0]
  · intro t
    right
    refine ⟨ofE3Fun (fun _ => v), (isSmoothVecField_E3_iff _).mpr contDiff_const,
      Eventually.of_forall (fun s => (hvel s).symm), ?_⟩
    apply (NormedSpace.fromTangentSpace _).injective
    have hconst : vfE3Fun (ofE3Fun fun _ => v) = fun _ => v :=
      funext (vfE3Fun_ofE3Fun (fun _ => v))
    rw [map_zero, lcConn_E3_eq_fderiv _ _ _ (by rw [hconst]; exact differentiableAt_const v),
      hconst, fderiv_const_apply]
    simp

/-- Uniqueness of geodesics in `E3`: every geodesic with `γ 0 = x` and `γ' 0 = v` is
the straight line `γ(t) = x + t • v`. -/
theorem eq_line_of_isGeodesic_E3 {γ : ℝ → E3} (hγ : IsGeodesic E3 γ) (x v : E3)
    (h0 : γ 0 = x) (hv : NormedSpace.fromTangentSpace (γ 0) (curveVel E3 γ 0) = v) :
    ∀ t : ℝ, γ t = x + t • v := by
  have hsm : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.mp hγ.1
  have hderiv_zero : ∀ t : ℝ, deriv (deriv γ) t = 0 := by
    intro t
    rcases hγ.2.2 t with hzero | ⟨V, hVs, hev, hlc⟩
    · have hall : ∀ s : ℝ, deriv γ s = 0 := by
        intro s
        have hns : ‖curveVel E3 γ s‖ = 0 := by
          have h1 := hγ.2.1 s
          have h2 := hγ.2.1 t
          rw [hzero, norm_zero] at h2
          linarith
        rw [norm_tangentSpace_vectorSpace, fromTangentSpace_curveVel_E3] at hns
        exact norm_eq_zero.mp hns
      have : deriv γ = fun _ => 0 := funext hall
      rw [this, deriv_const]
    · have hVc : ContDiff ℝ ∞ (vfE3Fun V) := (isSmoothVecField_E3_iff V).mp hVs
      have hev' : (fun s => deriv γ s) =ᶠ[𝓝 t] (fun s => vfE3Fun V (γ s)) := by
        filter_upwards [hev] with s hs
        rw [← fromTangentSpace_curveVel_E3, ← hs]; rfl
      rw [hev'.deriv_eq]
      have hcomp : HasDerivAt (fun s => vfE3Fun V (γ s))
          (fderiv ℝ (vfE3Fun V) (γ t) (deriv γ t)) t :=
        (hVc.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
          (hsm.differentiable (by simp) t).hasDerivAt
      rw [hcomp.deriv, ← fromTangentSpace_curveVel_E3]
      rw [← lcConn_E3_eq_fderiv V (γ t) (curveVel E3 γ t)
        (hVc.differentiable (by simp) (γ t)), hlc, map_zero]
  have hderiv_const : ∀ t : ℝ, deriv γ t = v := by
    intro t
    have hd1 : Differentiable ℝ (deriv γ) := by
      have hfd : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ γ s) := hsm.fderiv_right (by simp)
      have hfd1 : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ γ s (1 : ℝ)) :=
        hfd.clm_apply contDiff_const
      exact hfd1.differentiable (by simp)
    have hconst := is_const_of_deriv_eq_zero hd1 hderiv_zero t 0
    rw [hconst, ← fromTangentSpace_curveVel_E3, hv]
  intro t
  have hdiff : Differentiable ℝ (fun s : ℝ => γ s - (x + s • v)) :=
    (hsm.differentiable (by simp)).sub
      (differentiable_const x |>.add (differentiable_id.smul_const v))
  have hd0 : ∀ s : ℝ, deriv (fun u : ℝ => γ u - (x + u • v)) s = 0 := by
    intro s
    have h1 : HasDerivAt γ (deriv γ s) s := (hsm.differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => x + u • v) (0 + (1 : ℝ) • v) s :=
      (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const v)
    have h2' : HasDerivAt (fun u : ℝ => x + u • v) v s := by simpa using h2
    have hsub : HasDerivAt (fun u : ℝ => γ u - (x + u • v)) (deriv γ s - v) s := h1.sub h2'
    rw [hsub.deriv, hderiv_const s, sub_self]
  have hconst := is_const_of_deriv_eq_zero hdiff hd0 t 0
  simp [h0] at hconst
  exact sub_eq_zero.mp hconst

/-- Helper: constructing `HasGeodesicFrom E3 x v`. -/
lemma hasGeodesicFrom_E3 (x : E3) (v : TangentSpace 𝓘(ℝ, E3) x) :
    HasGeodesicFrom E3 x v := by
  let v₀ : E3 := NormedSpace.fromTangentSpace x v
  refine ⟨fun t => x + t • v₀, by simp, isGeodesic_line_E3 x v₀, ?_⟩
  apply (NormedSpace.fromTangentSpace x).injective
  have h0 : x + (0 : ℝ) • v₀ = x := by simp
  have htr : ∀ (y : E3) (hy : y = x) (u : TangentSpace 𝓘(ℝ, E3) y),
      NormedSpace.fromTangentSpace x (hy ▸ u) = NormedSpace.fromTangentSpace y u := by
    intro y hy u; subst hy; rfl
  rw [htr _ h0, fromTangentSpace_curveVel_E3 (fun t : ℝ => x + t • v₀) 0]
  have hd : HasDerivAt (fun s : ℝ => x + s • v₀) (0 + (1 : ℝ) • v₀) 0 :=
    (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v₀)
  simpa [v₀] using hd.deriv

/-- On `E3`, the Riemannian exponential map is exact Euclidean translation `exp_x(v) = x + v`. -/
theorem riemExp_E3 (x : E3) (v : TangentSpace 𝓘(ℝ, E3) x) :
    riemExp E3 x v = x + NormedSpace.fromTangentSpace x v := by
  let v₀ : E3 := NormedSpace.fromTangentSpace x v
  have hHas : HasGeodesicFrom E3 x v := hasGeodesicFrom_E3 x v
  unfold riemExp
  rw [dite_eq_left hHas]
  obtain ⟨h0, hgeo, hvel⟩ := Classical.choose_spec hHas
  have hv0 : NormedSpace.fromTangentSpace (Classical.choose hHas 0)
      (curveVel E3 (Classical.choose hHas) 0) = v₀ := by
    have htr : ∀ (y : E3) (hy : y = x) (u : TangentSpace 𝓘(ℝ, E3) y),
        NormedSpace.fromTangentSpace y u = NormedSpace.fromTangentSpace x (hy ▸ u) := by
      intro y hy u; subst hy; rfl
    rw [htr _ h0, hvel]
  simpa using eq_line_of_isGeodesic_E3 hgeo x v₀ h0 hv0 1

/-- Flat `E3` has infinite injectivity radius (`inj(ℝ³, g_Eucl) = ⊤`). -/
theorem injRadius_E3 : injRadius E3 = ⊤ := by
  have hAt : ∀ x : E3, injRadiusAt E3 x = ⊤ := by
    intro x
    unfold injRadiusAt
    apply eq_top_iff.mpr
    apply le_sSup
    intro r hr _
    refine ⟨hr, fun v _ => hasGeodesicFrom_E3 x v, ?_, ?_, ?_⟩
    · let e : TangentSpace 𝓘(ℝ, E3) x ≃L[ℝ] E3 := NormedSpace.fromTangentSpace x
      have hfn : (fun v : tangentOpenBall E3 x r => riemExp E3 x v.1) =
          (fun w : TangentSpace 𝓘(ℝ, E3) x => x + e w) ∘
            (Subtype.val : tangentOpenBall E3 x r → TangentSpace 𝓘(ℝ, E3) x) :=
        funext (fun v => riemExp_E3 x v.1)
      rw [hfn]
      have hopen_sm : ContMDiff 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x)
          𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) ∞
          (Subtype.val : tangentOpenBall E3 x r → TangentSpace 𝓘(ℝ, E3) x) :=
        contMDiff_subtypeVal
      have htrans_sm : ContMDiff 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) 𝓘(ℝ, E3) ∞
          (fun w => x + e w) :=
        (contDiff_const.add e.contDiff).contMDiff
      refine ⟨htrans_sm.comp hopen_sm, ?_,
        ((Homeomorph.addLeft x).isEmbedding.comp e.toHomeomorph.isEmbedding).comp
          Topology.IsEmbedding.subtypeVal⟩
      intro v
      rw [mfderiv_comp v (htrans_sm.mdifferentiableAt (by simp))
        (hopen_sm.mdifferentiableAt (by simp))]
      have h1 : Function.Injective
          (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) 𝓘(ℝ, E3) (fun w => x + e w) v.1) := by
        have hfd : HasFDerivAt (fun u => x + e u) e.toContinuousLinearMap v.1 := by
          have h0 := (hasFDerivAt_const x v.1).add (e.hasFDerivAt (x := v.1))
          rwa [zero_add] at h0
        rw [mfderiv_eq_fderiv, hfd.fderiv]
        intro a b hab
        have hab' := (NormedSpace.fromTangentSpace (x + e v.1)).injective hab
        exact (NormedSpace.fromTangentSpace v.1).injective (e.injective hab')
      have h2 : Function.Injective
          (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x)
            (Subtype.val : tangentOpenBall E3 x r → TangentSpace 𝓘(ℝ, E3) x) v) := by
        open Classical in
        let g : TangentSpace 𝓘(ℝ, E3) x → tangentOpenBall E3 x r :=
          fun u => if hu : u ∈ (tangentOpenBall E3 x r : Set _) then ⟨u, hu⟩ else v
        have hgid : g ∘ (Subtype.val : tangentOpenBall E3 x r → TangentSpace 𝓘(ℝ, E3) x) = id := by
          ext w; simp [g, w.2]
        have hgv : g v.1 = v := by simp [g, v.2]
        have hg_md : MDifferentiableAt 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x)
            𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) g v.1 := by
          rw [mdifferentiableAt_iff]
          have hball_nhds : (Metric.ball (0 : TangentSpace 𝓘(ℝ, E3) x) r) ∈ 𝓝 v.1 :=
            Metric.isOpen_ball.mem_nhds v.2
          refine ⟨?_, ?_⟩
          · have hcont_sub : ContinuousAt
                (fun u : TangentSpace 𝓘(ℝ, E3) x => (g u : TangentSpace 𝓘(ℝ, E3) x)) v.1 := by
              refine continuousAt_id.congr ?_
              filter_upwards [hball_nhds] with u hu
              simp [g, tangentOpenBall, hu]
            exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hcont_sub
          · have hchart_apply : ∀ w : tangentOpenBall E3 x r,
                (chartAt (TangentSpace 𝓘(ℝ, E3) x) v) w = w.1 := fun _ => rfl
            have hev : (fun u => (chartAt (TangentSpace 𝓘(ℝ, E3) x) (g v.1)) (g u)) =ᶠ[𝓝 v.1] id := by
              rw [hgv]
              filter_upwards [hball_nhds] with u hu
              rw [hchart_apply]
              simp [g, tangentOpenBall, hu]
            exact differentiableWithinAt_id.congr_of_eventuallyEq
              (hev.filter_mono nhdsWithin_le_nhds) (by simp [writtenInExtChartAt, extChartAt, hgv, hchart_apply])
        have hcomp := mfderiv_comp v hg_md (hopen_sm.mdifferentiableAt (by simp))
        rw [hgid, mfderiv_id] at hcomp
        intro a b hab
        have h3 := congrArg (fun L => L a) hcomp
        have h4 := congrArg (fun L => L b) hcomp
        change a = mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) g v.1
          (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) Subtype.val v a) at h3
        change b = mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) g v.1
          (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E3) x) Subtype.val v b) at h4
        rw [h3, h4, hab]
      exact h1.comp h2
    · ext y
      simp only [Set.mem_range, Metric.mem_ball, Subtype.exists]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [riemExp_E3, dist_eq_norm, add_sub_cancel_left]
        have hv' : ‖v‖ < r := by simpa [tangentOpenBall, Metric.mem_ball, dist_zero_right] using hv
        rwa [norm_tangentSpace_vectorSpace] at hv'
      · intro hy
        refine ⟨(NormedSpace.fromTangentSpace x).symm (y - x), ?_, ?_⟩
        · simp only [tangentOpenBall, TopologicalSpace.Opens.mem_mk, Metric.mem_ball,
            dist_zero_right, norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
          simpa [dist_eq_norm] using hy
        · rw [riemExp_E3, ContinuousLinearEquiv.apply_symm_apply]; abel
    · intro v _
      rw [riemExp_E3, dist_eq_norm, norm_tangentSpace_vectorSpace]
      simp [norm_neg]
  unfold injRadius
  simp [hAt]

/-- On `E3`, `riemLog E3 x r y` equals `y - x` inside `Metric.ball x r`. -/
theorem riemLog_E3 (x : E3) (r : ℝ) (y : E3) (hy : dist x y < r) :
    NormedSpace.fromTangentSpace x (riemLog E3 x r y) = y - x := by
  have hex : ∃ v : TangentSpace 𝓘(ℝ, E3) x, ‖v‖ < r ∧ riemExp E3 x v = y := by
    refine ⟨(NormedSpace.fromTangentSpace x).symm (y - x), ?_, ?_⟩
    · rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
      simpa [dist_eq_norm, norm_sub_rev] using hy
    · rw [riemExp_E3, ContinuousLinearEquiv.apply_symm_apply]; abel
  unfold riemLog
  simp only [hex, ↓reduceDIte]
  have hspec := (Classical.choose_spec hex).2
  rw [riemExp_E3] at hspec
  exact eq_sub_of_add_eq' hspec

/-- Helper: on `E3`, the norm of `curveVel E3 γ t` equals `‖deriv γ t‖`. -/
lemma norm_curveVel_E3 (γ : ℝ → E3) (t : ℝ) :
    ‖curveVel E3 γ t‖ = ‖deriv γ t‖ := by
  unfold curveVel
  rw [norm_tangentSpace_vectorSpace]
  have h1 : NormedSpace.fromTangentSpace (γ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ t ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))) =
      deriv γ t := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ γ t (1 : ℝ) = deriv γ t
    rfl
  rw [h1]

/-- Concrete compiled witness of `BoundedGeometry3Data E3` with `r_inj = ⊤`, `K _ = 0`, `r₀ = 1`. -/
noncomputable def flatE3BoundedGeometry : BoundedGeometry3Data E3 where
  r_inj := ⊤
  hr_inj_pos := ENNReal.zero_lt_top
  hinj_ge := by simp [injRadius_E3]
  K := fun _ => 0
  hK_nonneg := fun _ => le_rfl
  hSec_bound := by
    intro x X Y hX hY _
    simp [sectionalCurv, riemannTensor, riemannCurvEnd_E3_eq_zero _ _ _ hX hY hY x]
  hCovRm_bound := by
    intro k x E hE
    have h0 : ∀ α : Fin (4 + k) → Fin 3, covDerivRm E3 k (fun j => E (α j)) x = 0 :=
      fun α => covDerivRm_E3_eq_zero k _ (fun j => hE.1 (α j)) x
    simp [h0]
  r₀ := 1
  hr₀_pos := zero_lt_one
  hr₀_inj := le_top
  hr₀_curv := by norm_num
  hDist_riem := by
    intro x y
    let S : Set ℝ := { L : ℝ | ∃ γ : ℝ → E3, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ γ ∧
      γ 0 = x ∧ γ 1 = y ∧ L = ∫ t in (0 : ℝ)..1, ‖curveVel E3 γ t‖ }
    have hmem : dist x y ∈ S := by
      let γ : ℝ → E3 := fun t => x + t • (y - x)
      have hγ_cd : ContDiff ℝ ∞ γ :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hderiv : ∀ t : ℝ, deriv γ t = y - x := by
        intro t
        have hd : HasDerivAt γ (y - x) t := by
          have h1 := (hasDerivAt_id t).smul_const (y - x)
          simpa [γ] using h1.const_add x
        exact hd.deriv
      refine ⟨γ, hγ_cd.contMDiff, by simp [γ], by simp [γ], ?_⟩
      simp_rw [norm_curveVel_E3, hderiv, intervalIntegral.integral_const, sub_zero, one_smul]
      rw [dist_eq_norm, norm_sub_rev]
    have hlb : ∀ L ∈ S, dist x y ≤ L := by
      rintro L ⟨γ, hγ_md, h0, h1, rfl⟩
      have hγ_cd : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.mp hγ_md
      have hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (deriv γ t) t :=
        fun t _ => (hγ_cd.differentiable (by simp) t).hasDerivAt
      have hcont : Continuous (deriv γ) :=
        (hγ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
      have hftc : ∫ t in (0 : ℝ)..1, deriv γ t = γ 1 - γ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
          (hcont.intervalIntegrable 0 1)
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
        (f := deriv γ) (μ := volume) (by norm_num)
      rw [hftc, h1, h0] at hnorm
      simp_rw [norm_curveVel_E3]
      rwa [dist_eq_norm, norm_sub_rev]
    exact le_antisymm (le_csInf ⟨dist x y, hmem⟩ hlb) (csInf_le ⟨dist x y, hlb⟩ hmem)

end FlatE3Witness

end CurvedMCFMult1.Foundations
