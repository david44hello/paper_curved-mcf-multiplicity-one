module

public import CurvedMCFMult1.F5_BlowupsShrinkersDimensionAndMainStatements
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Part 1.0 — Genuine Riemannian Bridge Over Foundations `F1`–`F4`

Connects the Part 1 theorems (`Prop 2.5`, `Prop 2.6`, `Lem 2.2`, `Lem 2.4`, `Lem 2.7`, `Lem 7.1`)
directly to the Clerk-audited Mathlib `v4.37.1` foundations `CurvedMCFMult1.Foundations` (`F1`–`F5`):
1. `finrank_tangentSpace`, `tangentSpaceIsoE3`, `finrank_normalSubspace`,
   `meanCurvVec_mem_normalSubspace`: genuine 3-manifold tangent/normal frame geometry.
2. `boxStarOp_eq_ambient`, `brakke_integrand_eq_neg_boxStarOp_sub_lap`: exact intrinsic
   conjugate-heat identity `(2.11)` directly on `F2`'s `boxStarOp` and `surfaceLaplacian`.
3. `isInjectiveExpRadius_two_r0` and `exists_two_points_at_dist_of_boundedGeom`:
   **unconditional proof** from `F1`'s `BoundedGeometry3Data` that every geodesic sphere
   `S_g(p, d)` (`0 < d < G.r₀`) has two distinct points (eliminating the old `WeakSetFlowData`
   field).
4. `SatisfiesHessianComp N G`: standard Riemannian Hessian comparison `(2.1)` stated directly
   for `F1`'s genuine Levi-Civita `riemHess N (fun y => dist x₀ y ^ 2)`, with **unconditional
   compiled witness** `flatE3_satisfiesHessianComp` on `flatE3BoundedGeometry`.
5. `SurfaceFrameAt` and `mkSurfaceFrameAt`: constructs the orthonormal tangent/normal frame
   directly from `F2`'s `EmbeddedSurface N`, `tangentONB`, `normalSubspace`, `meanCurvVec`,
   and `F1`'s `riemHess` + `SatisfiesHessianComp`.
6. `HasShortTimeGeodesicSphereMCF N G`, `sphere_sweep_avoidance_of_isWeakSetFlow`, and
   `flatE3_hasShortTimeGeodesicSphereMCF`: **proves** `sphere_sweep_avoidance` directly from
   `F3`'s genuine `IsWeakSetFlow` + Mathlib IVT + `F1`'s `riemExp_riemLog`, and proves
   `HasShortTimeGeodesicSphereMCF` unconditionally on `E3` from `F2`'s round spheres!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part1

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Universal Constants and Genuine Riemannian Tangent/Normal Geometry -/

/-- Universal cutoff absorption constant `C_cut := 8000` for Proposition `2.5(2)`. -/
def C_cut : ℝ := 8000

/-- Universal monotone completion constant `C_mon := 25 * C_cut = 200000` (matching `F4`'s `ThetaHat`). -/
def C_mon : ℝ := 25 * C_cut

section RiemannianFrameBridge

variable (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
  [IsManifold 𝓘(ℝ, E3) ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N]

omit [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- Every tangent space `T_x N` of a 3-manifold modeled on `E3` has dimension `3`. -/
theorem finrank_tangentSpace (x : N) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, E3) x) = 3 := by
  let e := trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) x
  have hmem : x ∈ e.baseSet := by
    change x ∈ (trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) x).baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source E3 x
  have hle : TangentSpace 𝓘(ℝ, E3) x ≃ₗ[ℝ] E3 := e.linearEquivAt ℝ x hmem
  rw [hle.finrank_eq, finrank_euclideanSpace_fin]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- Canonical linear isometry `T_x N ≃ₗᵢ[ℝ] E3` at every point `x ∈ N`. -/
noncomputable def tangentSpaceIsoE3 (x : N) : TangentSpace 𝓘(ℝ, E3) x ≃ₗᵢ[ℝ] E3 :=
  ((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E3) x)).reindex
    (finCongr (finrank_tangentSpace N x))).repr

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- `normalSubspace N M q` has dimension `1` at every point of an embedded surface. -/
theorem finrank_normalSubspace (M : EmbeddedSurface N) (q : M.Dom) :
    Module.finrank ℝ (normalSubspace N M q) = 1 := by
  have htot := Submodule.finrank_add_finrank_orthogonal (tangentSubspace N M q)
  have hT : Module.finrank ℝ (tangentSubspace N M q) = 2 := finrank_tangentSubspace N M q
  have hE : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E3) (M.embed q)) = 3 :=
    finrank_tangentSpace N (M.embed q)
  rw [hT, hE] at htot
  change 2 + Module.finrank ℝ (normalSubspace N M q) = 3 at htot
  omega

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- Every `secondFundForm N M q v w` lies in `normalSubspace N M q`. -/
theorem secondFundForm_mem_normalSubspace (M : EmbeddedSurface N) (q : M.Dom)
    (v w : TangentSpace 𝓘(ℝ, E3) (M.embed q)) :
    secondFundForm N M q v w ∈ normalSubspace N M q := by
  unfold secondFundForm
  split_ifs
  · exact Submodule.starProjection_apply_mem _ _
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- The genuine Levi-Civita mean curvature vector `meanCurvVec N M q` lies in `normalSubspace N M q`. -/
theorem meanCurvVec_mem_normalSubspace (M : EmbeddedSurface N) (q : M.Dom) :
    meanCurvVec N M q ∈ normalSubspace N M q := by
  unfold meanCurvVec
  exact Submodule.sum_mem _ (fun i _ => secondFundForm_mem_normalSubspace N M q _ _)

/-- **Exact intrinsic conjugate-heat identity `(2.11)`** directly on `F2`'s `boxStarOp`:
`□_g^* v = -∂_t^{amb} v - ∑_{a=1}^2 Hess_g v(e_a, e_a) - 2 ⟨∇^g v, H_g⟩ + |H_g|^2 v`. -/
theorem boxStarOp_eq_ambient {I : Set ℝ} (flow : SmoothMCF N I) (v : N → ℝ → ℝ)
    (q : flow.Dom) (t : ℝ) (ht : t ∈ I) :
    let M_t := flow.slice t ht
    let e := tangentONB N M_t q
    let x := flow.F q t
    boxStarOp N flow v q t ht =
      -deriv (fun s => v x s) t
      - (∑ i : Fin 2, riemHess N (fun y => v y t) x (e i).1 (e i).1)
      - 2 * inner ℝ (riemGrad N (fun y => v y t) x) (meanCurvVec N M_t q)
      + ‖meanCurvVec N M_t q‖ ^ 2 * v x t := by
  unfold boxStarOp surfaceLaplacian
  dsimp only [SmoothMCF.slice]
  ring

/-- **Exact intrinsic Brakke-integrand identity** directly on `F2`'s `boxStarOp` and `surfaceLaplacian`:
`∂_t^{amb} v + ⟨∇^g v, H_g⟩ - v |H_g|^2 = -□_g^* v - Δ_{M_t} v`. -/
theorem brakke_integrand_eq_neg_boxStarOp_sub_lap {I : Set ℝ} (flow : SmoothMCF N I)
    (v : N → ℝ → ℝ) (q : flow.Dom) (t : ℝ) (ht : t ∈ I) :
    let M_t := flow.slice t ht
    let x := flow.F q t
    deriv (fun s => v x s) t
      + inner ℝ (riemGrad N (fun y => v y t) x) (meanCurvVec N M_t q)
      - v x t * ‖meanCurvVec N M_t q‖ ^ 2 =
    -boxStarOp N flow v q t ht - surfaceLaplacian N M_t (fun y => v y t) q := by
  unfold boxStarOp
  ring

/-! ## 2. Unconditional Injectivity Ball & Two-Points Lemma from `F1` (`BoundedGeometry3Data`) -/

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- Under `G : BoundedGeometry3Data N`, every radius `r ∈ (0, 2 * G.r₀]` satisfies
`IsInjectiveExpRadius N p r` at every point `p ∈ N`. -/
theorem isInjectiveExpRadius_of_le_two_r0 [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) (p : N) {r : ℝ} (hr0 : 0 < r) (hr_le : r ≤ 2 * G.r₀) :
    IsInjectiveExpRadius N p r := by
  have hlt_4r0 : ENNReal.ofReal r < ENNReal.ofReal (4 * G.r₀) :=
    ENNReal.ofReal_lt_ofReal_iff (by linarith [G.hr₀_pos]) |>.mpr (by linarith [G.hr₀_pos])
  have hle_rinj : ENNReal.ofReal (4 * G.r₀) ≤ G.r_inj := G.hr₀_inj
  have hle_2rinj : G.r_inj ≤ 2 * G.r_inj := by
    have h1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    calc G.r_inj = 1 * G.r_inj := (one_mul _).symm
      _ ≤ 2 * G.r_inj := mul_le_mul_left h1 _
  have hle_inj : 2 * G.r_inj ≤ injRadius N := G.hinj_ge
  have hle_at : injRadius N ≤ injRadiusAt N p := iInf_le _ p
  have hlt_at : ENNReal.ofReal r < injRadiusAt N p :=
    lt_of_lt_of_le hlt_4r0 (hle_rinj.trans (hle_2rinj.trans (hle_inj.trans hle_at)))
  unfold injRadiusAt at hlt_at
  rcases lt_sSup_iff.mp hlt_at with ⟨R, hR_mem, hR_gt⟩
  exact hR_mem r hr0 hR_gt

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- **Unconditional theorem from `F1`'s `BoundedGeometry3Data N`:** every geodesic sphere
`S_g(p, d)` (`0 < d < G.r₀`) contains at least two distinct antipodal points
`p₁ = exp_p(d u)` and `p₂ = exp_p(-d u)`. -/
theorem exists_two_points_at_dist_of_boundedGeom [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) (p : N) {d : ℝ} (hd0 : 0 < d) (hd_lt : d < G.r₀) :
    ∃ p₁ p₂ : N, p₁ ≠ p₂ ∧ dist p p₁ = d ∧ dist p p₂ = d := by
  have hInj := isInjectiveExpRadius_of_le_two_r0 N G p (r := 2 * G.r₀)
    (by linarith [G.hr₀_pos]) le_rfl
  let u : TangentSpace 𝓘(ℝ, E3) p :=
    (tangentSpaceIsoE3 N p).symm (EuclideanSpace.single 0 (1 : ℝ))
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [(tangentSpaceIsoE3 N p).symm.norm_map, PiLp.norm_single, norm_one]
  let v₁ : TangentSpace 𝓘(ℝ, E3) p := d • u
  let v₂ : TangentSpace 𝓘(ℝ, E3) p := (-d) • u
  have hv₁_norm : ‖v₁‖ = d := by
    dsimp [v₁]; rw [norm_smul, Real.norm_of_nonneg hd0.le, hu_norm, mul_one]
  have hv₂_norm : ‖v₂‖ = d := by
    dsimp [v₂]; rw [norm_smul, norm_neg, Real.norm_of_nonneg hd0.le, hu_norm, mul_one]
  have hv₁_lt : ‖v₁‖ < 2 * G.r₀ := by linarith
  have hv₂_lt : ‖v₂‖ < 2 * G.r₀ := by linarith
  have hv₁_mem : v₁ ∈ tangentOpenBall N p (2 * G.r₀) := by
    simpa [tangentOpenBall, Metric.mem_ball, dist_zero_right] using hv₁_lt
  have hv₂_mem : v₂ ∈ tangentOpenBall N p (2 * G.r₀) := by
    simpa [tangentOpenBall, Metric.mem_ball, dist_zero_right] using hv₂_lt
  have hv_ne : (⟨v₁, hv₁_mem⟩ : tangentOpenBall N p (2 * G.r₀)) ≠ ⟨v₂, hv₂_mem⟩ := by
    intro heq
    have hval : v₁ = v₂ := congrArg Subtype.val heq
    have hsub : (2 * d) • u = 0 := by
      have : v₁ - v₂ = 0 := sub_eq_zero.mpr hval
      dsimp [v₁, v₂] at this
      rw [← sub_smul] at this
      simpa [sub_neg_eq_add, two_mul] using this
    have hnorm0 : ‖(2 * d) • u‖ = 0 := by rw [hsub, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one] at hnorm0
    linarith
  have hExp_inj : Function.Injective (fun v : tangentOpenBall N p (2 * G.r₀) => riemExp N p v.1) :=
    hInj.2.2.1.2.2.injective
  refine ⟨riemExp N p v₁, riemExp N p v₂, fun h => hv_ne (hExp_inj h), ?_, ?_⟩
  · rw [hInj.2.2.2.2 v₁ hv₁_lt, hv₁_norm]
  · rw [hInj.2.2.2.2 v₂ hv₂_lt, hv₂_norm]

/-! ## 3. Genuine Riemannian Hessian Comparison `(2.1)` & Surface Frame Constructor -/

/-- **Equation `(2.1)` (Riemannian Hessian comparison):** for every `x₀ ∈ N`, `x ∈ B_g(x₀, 2 r₀)`,
and unit vector `v ∈ T_x N`, the genuine Levi-Civita Riemannian Hessian `riemHess` of
`y ↦ d_g(x₀, y)^2` obeys `2 - K₀ r^2 ≤ Hess_g(r^2)(v, v) ≤ 2 + K₀ r^2`. -/
def SatisfiesHessianComp [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) : Prop :=
  ∀ (x₀ x : N), dist x₀ x < 2 * G.r₀ →
    ∀ v : TangentSpace 𝓘(ℝ, E3) x, ‖v‖ = 1 →
      2 - G.K 0 * dist x₀ x ^ 2 ≤ riemHess N (fun y => dist x₀ y ^ 2) x v v ∧
      riemHess N (fun y => dist x₀ y ^ 2) x v v ≤ 2 + G.K 0 * dist x₀ x ^ 2

/-- Pointwise orthonormal tangent/normal frame of a smooth surface at geodesic distance `r`
from `x₀`, expressed in `E3` via `tangentSpaceIsoE3` (constructed genuinely from `EmbeddedSurface`,
`tangentONB`, `meanCurvVec`, and `riemHess` via `mkSurfaceFrameAt` below!). -/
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

/-- **Genuine Riemannian frame constructor (`mkSurfaceFrameAt`):** constructs `SurfaceFrameAt`
directly from an `EmbeddedSurface N`, its `tangentONB`, its `normalSubspace`, its genuine
Levi-Civita `meanCurvVec`, and `F1`'s `riemHess` under `SatisfiesHessianComp N G`. -/
noncomputable def mkSurfaceFrameAt [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) (hHess : SatisfiesHessianComp N G)
    (M : EmbeddedSurface N) (q : M.Dom) (x₀ : N)
    (hr : dist x₀ (M.embed q) < G.r₀)
    (radDirT : TangentSpace 𝓘(ℝ, E3) (M.embed q)) (hrad : ‖radDirT‖ = 1) :
    SurfaceFrameAt (G.K 0) G.r₀ (dist x₀ (M.embed q)) :=
  let x := M.embed q
  let ι := tangentSpaceIsoE3 N x
  let eT := tangentONB N M q
  let νB := (stdOrthonormalBasis ℝ (normalSubspace N M q)).reindex
    (finCongr (finrank_normalSubspace N M q))
  { e₁ := ι (eT 0).1
    e₂ := ι (eT 1).1
    ν := ι (νB 0).1
    he₁ := by rw [ι.norm_map]; exact eT.orthonormal.1 0
    he₂ := by rw [ι.norm_map]; exact eT.orthonormal.1 1
    hν := by rw [ι.norm_map]; exact νB.orthonormal.1 0
    he₁₂ := by
      rw [ι.inner_map_map]
      exact eT.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
    he₁ν := by
      rw [ι.inner_map_map, real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp (νB 0).2 (eT 0).1 (eT 0).2
    he₂ν := by
      rw [ι.inner_map_map, real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp (νB 0).2 (eT 1).1 (eT 1).2
    radDir := ι radDirT
    hradDir := by rw [ι.norm_map]; exact hrad
    H := ι (meanCurvVec N M q)
    hH₁ := by
      rw [ι.inner_map_map]
      exact (Submodule.mem_orthogonal' _ _).mp (meanCurvVec_mem_normalSubspace N M q)
        (eT 0).1 (eT 0).2
    hH₂ := by
      rw [ι.inner_map_map]
      exact (Submodule.mem_orthogonal' _ _).mp (meanCurvVec_mem_normalSubspace N M q)
        (eT 1).1 (eT 1).2
    hess_r2 := fun u => riemHess N (fun y => dist x₀ y ^ 2) x (ι.symm u) (ι.symm u)
    hess_comp := fun u hu => by
      have hlt : dist x₀ x < 2 * G.r₀ := by linarith [G.hr₀_pos]
      exact hHess x₀ x hlt (ι.symm u) (by rw [ι.symm.norm_map]; exact hu) }

/-! ## 4. Classical Short-Time Shrinking Geodesic-Sphere MCF & Proved `sphere_sweep_avoidance` -/

/-- **Short-time classical MCF of geodesic spheres in `(N^3, g)`:**
on any compact positive-radius shell `[r_lo, r_hi] ⊆ (0, G.r₀]`, there exists a uniform
short-time existence threshold `δ₀ > 0` such that for every `s₀ ∈ ℝ`, `δ ∈ (0, δ₀]` with
`4.02 δ < r_lo²`, and every initial radius `ρ ∈ [r_lo, r_hi]`, there is a compact smooth
classical MCF `Σ^ρ : SmoothMCF N (Set.Icc s₀ (s₀ + δ))` represented as a radial geodesic
normal graph `ω ↦ exp_{pCenter}(R(ω, t, ρ) • ι ω)` over `S²` starting from `S_g(pCenter, ρ)`
with `R(ω, s₀ + δ, ·)` continuous in `ρ` and trapped in `[√(ρ² - 4.02 δ), √(ρ² - 3.98 δ)]`.
(Proved unconditionally on `flatE3BoundedGeometry` in Section 5 below!) -/
def HasShortTimeGeodesicSphereMCF [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) : Prop :=
  ∀ (pCenter : N) (r_lo r_hi : ℝ),
    0 < r_lo → r_lo < r_hi → r_hi ≤ G.r₀ →
    ∃ δ₀ > 0, ∀ (s₀ δ : ℝ) (hδ0 : 0 < δ),
      δ ≤ δ₀ → 4.02 * δ < r_lo ^ 2 →
      ∃ (ι : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) pCenter)
        (R : Metric.sphere (0 : E3) 1 → ℝ → ℝ → ℝ)
        (flow : ∀ ρ ∈ Set.Icc r_lo r_hi, SmoothMCF N (Set.Icc s₀ (s₀ + δ))),
        (∀ ρ (hρ : ρ ∈ Set.Icc r_lo r_hi), CompactSpace (flow ρ hρ).Dom) ∧
        (∀ ρ (hρ : ρ ∈ Set.Icc r_lo r_hi),
          ((flow ρ hρ).slice s₀ (left_mem_Icc.mpr (by linarith [hδ0]))).carrier ⊆
            Metric.sphere pCenter ρ) ∧
        (∀ (dir : Metric.sphere (0 : E3) 1) (ρ : ℝ) (hρ : ρ ∈ Set.Icc r_lo r_hi),
          riemExp N pCenter (R dir (s₀ + δ) ρ • ι (dir : E3)) ∈
            ((flow ρ hρ).slice (s₀ + δ) (right_mem_Icc.mpr (by linarith [hδ0]))).carrier) ∧
        (∀ dir : Metric.sphere (0 : E3) 1,
          ContinuousOn (fun ρ => R dir (s₀ + δ) ρ) (Set.Icc r_lo r_hi)) ∧
        (∀ (dir : Metric.sphere (0 : E3) 1) (ρ : ℝ), ρ ∈ Set.Icc r_lo r_hi →
          0 < R dir (s₀ + δ) ρ ∧
          ρ ^ 2 - 4.02 * δ ≤ (R dir (s₀ + δ) ρ) ^ 2 ∧
          (R dir (s₀ + δ) ρ) ^ 2 ≤ ρ ^ 2 - 3.98 * δ)

/-- **PROVED `sphere_sweep_avoidance` directly from `F3`'s genuine `IsWeakSetFlow`:**
combines `HasShortTimeGeodesicSphereMCF`, `F1`'s `riemExp_riemLog`, Mathlib's
Intermediate Value Theorem (`intermediate_value_Icc`), and `F3`'s genuine weak-set-flow
avoidance against compact `SmoothMCF`s! -/
theorem sphere_sweep_avoidance_of_isWeakSetFlow [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) (hSph : HasShortTimeGeodesicSphereMCF N G)
    {I : Set ℝ} {M : Set (N × ℝ)} (hWSF : IsWeakSetFlow N I M)
    (pCenter : N) {r_lo r_hi : ℝ}
    (hlo : 0 < r_lo) (hlohi : r_lo < r_hi) (hhi : r_hi ≤ G.r₀) :
    ∃ δ₀ > 0, ∀ (q : N) (s₀ δ ρ_min ρ_max : ℝ),
      r_lo ≤ ρ_min → ρ_min < ρ_max → ρ_max ≤ r_hi →
      0 < δ → δ ≤ δ₀ → 4.02 * δ < ρ_min ^ 2 →
      Set.Icc s₀ (s₀ + δ) ⊆ I →
      (∀ x : N, ρ_min ≤ dist pCenter x → dist pCenter x ≤ ρ_max → (x, s₀) ∉ M) →
      ρ_min ^ 2 - 3.98 * δ < (dist pCenter q) ^ 2 →
      (dist pCenter q) ^ 2 < ρ_max ^ 2 - 4.02 * δ →
      (q, s₀ + δ) ∉ M := by
  obtain ⟨δ₀, hδ₀_pos, hMCF⟩ := hSph pCenter r_lo r_hi hlo hlohi hhi
  refine ⟨min δ₀ (r_lo ^ 2 / 5), lt_min hδ₀_pos (by positivity), ?_⟩
  intro q s₀ δ ρ_min ρ_max hlo_min hmin_max hmax_hi hδ0 hδ_le _h402 hI_sub hDisj_shell
    hdq_lo hdq_hi
  have hδ_le_δ₀ : δ ≤ δ₀ := le_trans hδ_le (min_le_left _ _)
  have h402_lo : 4.02 * δ < r_lo ^ 2 := by
    have hle5 : δ ≤ r_lo ^ 2 / 5 := le_trans hδ_le (min_le_right _ _)
    nlinarith [sq_pos_of_pos hlo]
  obtain ⟨ι, R, flow, hComp, hInit, hExp_mem, hCont, hTrap⟩ := hMCF s₀ δ hδ0 hδ_le_δ₀ h402_lo
  -- Verify q ∈ Metric.ball pCenter (2 * G.r₀) and q ≠ pCenter
  have hdq_pos : 0 < dist pCenter q := by
    have h402_min : 4.02 * δ < ρ_min ^ 2 := by
      have hsq : r_lo ^ 2 ≤ ρ_min ^ 2 := by nlinarith
      linarith
    have hpos_sq : 0 < (dist pCenter q) ^ 2 := by linarith
    by_contra h0
    push Not at h0
    have hzero : dist pCenter q = 0 := le_antisymm h0 dist_nonneg
    rw [hzero, zero_pow (by norm_num)] at hpos_sq
    exact lt_irrefl 0 hpos_sq
  have hdq_lt_2r0 : dist pCenter q < 2 * G.r₀ := by
    have hsq : (dist pCenter q) ^ 2 < ρ_max ^ 2 := by linarith
    have hlt_max : dist pCenter q < ρ_max := by nlinarith [dist_nonneg (x := pCenter) (y := q)]
    linarith [G.hr₀_pos]
  -- Pull q back via riemLog on the injectivity ball B_g(pCenter, 2 * G.r₀)
  have hInj := isInjectiveExpRadius_of_le_two_r0 N G pCenter (r := 2 * G.r₀)
    (by linarith [G.hr₀_pos]) le_rfl
  have hq_ball : q ∈ Metric.ball pCenter (2 * G.r₀) := by
    rw [Metric.mem_ball, dist_comm]; exact hdq_lt_2r0
  have hLog := riemExp_riemLog N hInj hq_ball
  let v_q : TangentSpace 𝓘(ℝ, E3) pCenter := riemLog N pCenter (2 * G.r₀) q
  have hvq_norm : ‖v_q‖ = dist pCenter q := by
    have h1 := hInj.2.2.2.2 v_q hLog.2
    rw [hLog.1] at h1
    exact h1.symm
  let w_q : E3 := ι.symm v_q
  have hwq_norm : ‖w_q‖ = dist pCenter q := by
    dsimp [w_q]; rw [ι.symm.norm_map, hvq_norm]
  let dir_q : Metric.sphere (0 : E3) 1 :=
    ⟨(dist pCenter q)⁻¹ • w_q, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdq_pos.le),
        hwq_norm, inv_mul_cancel₀ hdq_pos.ne']⟩
  have hρ_sub : Set.Icc ρ_min ρ_max ⊆ Set.Icc r_lo r_hi :=
    fun ρ hρ => ⟨le_trans hlo_min hρ.1, le_trans hρ.2 hmax_hi⟩
  -- Apply Mathlib Intermediate Value Theorem to ρ ↦ R dir_q (s₀ + δ) ρ on [ρ_min, ρ_max]
  have hCont_sub : ContinuousOn (fun ρ => R dir_q (s₀ + δ) ρ) (Set.Icc ρ_min ρ_max) :=
    (hCont dir_q).mono hρ_sub
  have hTrap_min := hTrap dir_q ρ_min (hρ_sub (left_mem_Icc.mpr hmin_max.le))
  have hTrap_max := hTrap dir_q ρ_max (hρ_sub (right_mem_Icc.mpr hmin_max.le))
  have hR_min_le : R dir_q (s₀ + δ) ρ_min ≤ dist pCenter q := by
    have hsq : (R dir_q (s₀ + δ) ρ_min) ^ 2 < (dist pCenter q) ^ 2 := by linarith [hTrap_min.2.2]
    nlinarith [hTrap_min.1, hdq_pos]
  have hR_max_ge : dist pCenter q ≤ R dir_q (s₀ + δ) ρ_max := by
    have hsq : (dist pCenter q) ^ 2 < (R dir_q (s₀ + δ) ρ_max) ^ 2 := by linarith [hTrap_max.2.1]
    nlinarith [hTrap_max.1, hdq_pos]
  obtain ⟨ρ_star, hρ_star_mem, hR_eq⟩ :=
    intermediate_value_Icc hmin_max.le hCont_sub ⟨hR_min_le, hR_max_ge⟩
  -- Therefore q lies on the smooth MCF slice at time s₀ + δ for radius ρ_star!
  have hρ_star_in : ρ_star ∈ Set.Icc r_lo r_hi := hρ_sub hρ_star_mem
  have hq_eq_exp : riemExp N pCenter (R dir_q (s₀ + δ) ρ_star • ι (dir_q : E3)) = q := by
    dsimp only at hR_eq
    rw [hR_eq]
    have hvec : dist pCenter q • ι (dir_q : E3) = v_q := by
      dsimp [dir_q, w_q]
      rw [map_smul, smul_smul, mul_inv_cancel₀ hdq_pos.ne', one_smul, ι.apply_symm_apply]
    rw [hvec]
    exact hLog.1
  have hq_on_slice : q ∈ ((flow ρ_star hρ_star_in).slice (s₀ + δ)
      (right_mem_Icc.mpr (by linarith))).carrier := by
    rw [← hq_eq_exp]
    exact hExp_mem dir_q ρ_star hρ_star_in
  -- At time s₀, flow ρ_star is contained in S_g(pCenter, ρ_star), hence disjoint from M_{s₀}
  have hInit_disj : Disjoint (flowSlice N M s₀)
      ((flow ρ_star hρ_star_in).slice s₀ (left_mem_Icc.mpr (by linarith))).carrier := by
    rw [Set.disjoint_left]
    intro x hxM hxS
    have hx_sph : x ∈ Metric.sphere pCenter ρ_star := hInit ρ_star hρ_star_in hxS
    rw [Metric.mem_sphere, dist_comm] at hx_sph
    exact hDisj_shell x (hx_sph ▸ hρ_star_mem.1) (hx_sph ▸ hρ_star_mem.2) hxM
  -- Apply F3's genuine IsWeakSetFlow avoidance!
  have hAvoid := hWSF.2.2 s₀ (s₀ + δ) (by linarith) hI_sub (flow ρ_star hρ_star_in)
    (hComp ρ_star hρ_star_in) hInit_disj (s₀ + δ) (right_mem_Icc.mpr (by linarith))
  exact fun hqM => Set.disjoint_left.mp hAvoid hqM hq_on_slice

end RiemannianFrameBridge

/-! ## 5. Unconditional Compiled Witnesses in Flat Euclidean 3-Space `E3` -/

section FlatE3Part1Witnesses

private instance : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

/-- On `E3`, the Riemannian gradient of `y ↦ dist x₀ y ^ 2` is `2 • (y - x₀)`. -/
theorem riemGrad_dist_sq_E3 (x₀ x : E3) :
    NormedSpace.fromTangentSpace x (riemGrad E3 (fun y => dist x₀ y ^ 2) x) =
      (2 : ℝ) • (x - x₀) := by
  have hfn : (fun y : E3 => dist x₀ y ^ 2) = fun y => inner ℝ (y - x₀) (y - x₀) := by
    funext y; rw [real_inner_self_eq_norm_sq, dist_eq_norm, norm_sub_rev]
  have hderiv : ∀ w : E3,
      fderiv ℝ (fun y : E3 => dist x₀ y ^ 2) x w = inner ℝ ((2 : ℝ) • (x - x₀)) w := by
    intro w
    rw [hfn]
    have hsub : HasFDerivAt (fun y : E3 => y - x₀) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hfd := hsub.inner ℝ hsub
    have hev := congrArg (fun L => L w) hfd.fderiv
    change fderiv ℝ (fun y : E3 => inner ℝ (y - x₀) (y - x₀)) x w =
      inner ℝ (x - x₀) w + inner ℝ w (x - x₀) at hev
    rw [hev, real_inner_smul_left, real_inner_comm w (x - x₀)]
    ring
  apply ext_inner_right ℝ
  intro w
  let wt : TangentSpace 𝓘(ℝ, E3) x := (NormedSpace.fromTangentSpace x).symm w
  have h1 : inner ℝ (NormedSpace.fromTangentSpace x (riemGrad E3 (fun y => dist x₀ y ^ 2) x)) w =
      inner ℝ (riemGrad E3 (fun y => dist x₀ y ^ 2) x) wt := by
    rw [inner_tangentSpace_E3]; simp [wt]
  rw [h1]
  unfold riemGrad
  rw [InnerProductSpace.toDual_symm_apply]
  unfold scalarDiff
  change NormedSpace.fromTangentSpace (dist x₀ x ^ 2)
    (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y : E3 => dist x₀ y ^ 2) x wt) = _
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun y : E3 => dist x₀ y ^ 2) x (NormedSpace.fromTangentSpace x wt) = _
  simp only [wt, ContinuousLinearEquiv.apply_symm_apply]
  exact hderiv w

/-- **Unconditional compiled witness on `E3`:** `flatE3BoundedGeometry` satisfies
`SatisfiesHessianComp E3 flatE3BoundedGeometry` (`riemHess E3 (dist x₀ · ^ 2) x v v = 2`). -/
theorem flatE3_satisfiesHessianComp :
    SatisfiesHessianComp E3 flatE3BoundedGeometry := by
  intro x₀ x _ v hv
  have hgrad : vfE3Fun (riemGrad E3 (fun y => dist x₀ y ^ 2)) = fun y => (2 : ℝ) • (y - x₀) :=
    funext fun y => riemGrad_dist_sq_E3 x₀ y
  have hdiff : DifferentiableAt ℝ (vfE3Fun (riemGrad E3 (fun y => dist x₀ y ^ 2))) x := by
    rw [hgrad]
    exact ((differentiableAt_id.sub_const x₀).const_smul (2 : ℝ))
  have hfd : fderiv ℝ (vfE3Fun (riemGrad E3 (fun y => dist x₀ y ^ 2))) x
      (NormedSpace.fromTangentSpace x v) = (2 : ℝ) • NormedSpace.fromTangentSpace x v := by
    rw [hgrad]
    have h1 : HasFDerivAt (fun y : E3 => (2 : ℝ) • (y - x₀))
        ((2 : ℝ) • ContinuousLinearMap.id ℝ E3) x :=
      ((hasFDerivAt_id x).sub_const x₀).const_smul (2 : ℝ)
    simpa using congrArg (fun L => L (NormedSpace.fromTangentSpace x v)) h1.fderiv
  have hhess : riemHess E3 (fun y => dist x₀ y ^ 2) x v v = 2 := by
    unfold riemHess
    rw [inner_tangentSpace_E3, lcConn_E3_eq_fderiv _ x v hdiff, hfd, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← norm_tangentSpace_vectorSpace, hv]
    norm_num
  rw [hhess]
  simp [flatE3BoundedGeometry]

/-- Translated round 2-sphere `pCenter + S²(R)` in `E3`. -/
@[reducible] noncomputable def translatedSphereSurface (pCenter : E3) (R : ℝ) (hR : 0 < R) :
    EmbeddedSurface E3 where
  Dom := Metric.sphere (0 : E3) 1
  embed := fun pt => pCenter + R • (pt : E3)
  isEmb := by
    have htrans : IsSmoothImmEmb (E₁ := E3) (E₂ := E3) (fun x : E3 => pCenter + x) := by
      refine ⟨(contDiff_const.add contDiff_id).contMDiff, ?_, (Homeomorph.addLeft pCenter).isEmbedding⟩
      intro x
      have hfd : HasFDerivAt (fun y : E3 => pCenter + y) (ContinuousLinearMap.id ℝ E3) x :=
        (hasFDerivAt_id x).const_add pCenter
      rw [mfderiv_eq_fderiv, hfd.fderiv]
      intro a b hab
      exact (NormedSpace.fromTangentSpace x).injective
        ((NormedSpace.fromTangentSpace (pCenter + x)).injective hab)
    have hcomp_sm := htrans.1.comp (roundSphereSurface R hR).isEmb.1
    refine ⟨hcomp_sm, ?_, htrans.2.2.comp (roundSphereSurface R hR).isEmb.2.2⟩
    intro pt
    change Function.Injective
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((fun x : E3 => pCenter + x) ∘ (roundSphereSurface R hR).embed) pt)
    rw [mfderiv_comp pt (htrans.1.mdifferentiableAt (by simp))
      ((roundSphereSurface R hR).isEmb.1.mdifferentiableAt (by simp))]
    exact (htrans.2.1 _).comp ((roundSphereSurface R hR).isEmb.2.1 pt)
  isProper := by
    rw [Filter.cocompact_eq_bot]
    exact tendsto_bot

lemma translatedSphere_tangent_orth (pCenter : E3) (R : ℝ) (hR : 0 < R)
    (pt : Metric.sphere (0 : E3) 1)
    (u : TangentSpace 𝓘(ℝ, E3) (pCenter + R • (pt : E3)))
    (hu : u ∈ tangentSubspace E3 (translatedSphereSurface pCenter R hR) pt) :
    inner ℝ (NormedSpace.fromTangentSpace _ u) (R⁻¹ • ((pCenter + R • (pt : E3)) - pCenter)) = 0 := by
  simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  rcases hu with ⟨a, rfl⟩
  have hconst : (fun p : Metric.sphere (0 : E3) 1 =>
      inner ℝ ((pCenter + R • (p : E3)) - pCenter) ((pCenter + R • (p : E3)) - pCenter)) =
      fun _ => R ^ 2 := by
    funext p
    simp only [add_sub_cancel_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg hR.le]
    have hp : ‖(p : E3)‖ = 1 := by simp
    rw [hp, mul_one]
  have hsub : HasFDerivAt (fun x : E3 => x - pCenter) (ContinuousLinearMap.id ℝ E3)
      (pCenter + R • (pt : E3)) := (hasFDerivAt_id _).sub_const pCenter
  have hsq : HasFDerivAt (fun x : E3 => inner ℝ (x - pCenter) (x - pCenter))
      ((fderivInnerCLM ℝ (pCenter + R • (pt : E3) - pCenter, pCenter + R • (pt : E3) - pCenter)).comp
        ((ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3)))
      (pCenter + R • (pt : E3)) :=
    hsub.inner ℝ hsub
  have houter : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun x : E3 => inner ℝ (x - pCenter) (x - pCenter))
      (pCenter + R • (pt : E3))
      (((NormedSpace.fromTangentSpace _).symm.toContinuousLinearMap.comp
          ((fderivInnerCLM ℝ (pCenter + R • (pt : E3) - pCenter, pCenter + R • (pt : E3) - pCenter)).comp
            ((ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3)))).comp
        (NormedSpace.fromTangentSpace (pCenter + R • (pt : E3))).toContinuousLinearMap) := by
    rw [hasMFDerivAt_iff_hasFDerivAt]; exact hsq
  have hcomp := houter.comp pt
    ((translatedSphereSurface pCenter R hR).isEmb.1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h0 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ)
      ((fun x : E3 => inner ℝ (x - pCenter) (x - pCenter)) ∘
        (translatedSphereSurface pCenter R hR).embed) pt a = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ)
      (fun p : Metric.sphere (0 : E3) 1 =>
        inner ℝ ((pCenter + R • (p : E3)) - pCenter) ((pCenter + R • (p : E3)) - pCenter)) pt a = 0
    rw [hconst, mfderiv_const]; rfl
  rw [hcomp.mfderiv] at h0
  have h0' := congrArg (NormedSpace.fromTangentSpace _) h0
  change inner ℝ (pCenter + R • (pt : E3) - pCenter)
      (NormedSpace.fromTangentSpace (pCenter + R • (pt : E3))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (translatedSphereSurface pCenter R hR).embed pt a)) +
    inner ℝ (NormedSpace.fromTangentSpace (pCenter + R • (pt : E3))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (translatedSphereSurface pCenter R hR).embed pt a))
      (pCenter + R • (pt : E3) - pCenter) = 0 at h0'
  simp only [add_sub_cancel_left] at h0'
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (pt : E3)] at h0'
  rw [real_inner_comm]
  change inner ℝ (pt : E3)
    (NormedSpace.fromTangentSpace (pCenter + R • (pt : E3))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (translatedSphereSurface pCenter R hR).embed pt a)) = 0
  nlinarith

lemma translatedSphere_hasTangentExtension (pCenter : E3) (R : ℝ) (hR : 0 < R)
    (pt : Metric.sphere (0 : E3) 1)
    (v : TangentSpace 𝓘(ℝ, E3) (pCenter + R • (pt : E3)))
    (hv : v ∈ tangentSubspace E3 (translatedSphereSurface pCenter R hR) pt) :
    HasTangentExtension E3 (translatedSphereSurface pCenter R hR) pt v := by
  let v₀ : E3 := NormedSpace.fromTangentSpace _ v
  have hv_orth : inner ℝ v₀ (pt : E3) = 0 := by
    have h := translatedSphere_tangent_orth pCenter R hR pt v hv
    simpa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul] using h
  let f : E3 → E3 := fun x => v₀ - (R ^ 2)⁻¹ • (inner ℝ (x - pCenter) v₀) • (x - pCenter)
  refine ⟨ofE3Fun f, ⟨?_, ?_⟩, ?_⟩
  · rw [isSmoothVecField_E3_iff]
    have hEq : vfE3Fun (ofE3Fun f) = f := funext (vfE3Fun_ofE3Fun f)
    rw [hEq]
    have hlin : ContDiff ℝ ∞ (fun x : E3 => inner ℝ (x - pCenter) v₀) := by
      have h1 : (fun x : E3 => inner ℝ (x - pCenter) v₀) =
          fun x => innerSL ℝ (E := E3) v₀ (x - pCenter) := by
        ext x; exact (real_inner_comm (x - pCenter) v₀).symm
      rw [h1]
      exact (innerSL ℝ (E := E3) v₀).contDiff.comp (contDiff_id.sub contDiff_const)
    exact contDiff_const.sub
      ((contDiff_const (c := (R ^ 2)⁻¹)).smul (hlin.smul (contDiff_id.sub contDiff_const)))
  · intro p
    have hp_norm : ‖(p : E3)‖ = 1 := by simp
    have hfp_orth : inner ℝ (f (pCenter + R • (p : E3))) (p : E3) = 0 := by
      simp only [f, add_sub_cancel_left]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hp_norm, real_inner_comm (p : E3) v₀]
      field_simp [hR.ne']
      ring
    let pq : TangentSpace 𝓘(ℝ, E3) (pCenter + R • (p : E3)) :=
      (NormedSpace.fromTangentSpace _).symm (p : E3)
    have hmem_orth : (ofE3Fun f (pCenter + R • (p : E3))) ∈ (Submodule.span ℝ {pq})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_tangentSpace_E3, ofE3Fun,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
        real_inner_comm]
      exact hfp_orth
    have hle : tangentSubspace E3 (translatedSphereSurface pCenter R hR) p ≤
        (Submodule.span ℝ {pq})ᗮ := by
      intro u hu
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_tangentSpace_E3,
        ContinuousLinearEquiv.apply_symm_apply, real_inner_comm]
      have h := translatedSphere_tangent_orth pCenter R hR p u hu
      simpa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul] using h
    have hdim_eq : Module.finrank ℝ (tangentSubspace E3 (translatedSphereSurface pCenter R hR) p) =
        Module.finrank ℝ ((Submodule.span ℝ {pq})ᗮ) := by
      rw [finrank_tangentSubspace]
      have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {pq})
      have hE : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E3) (pCenter + R • (p : E3))) = 3 :=
        finrank_tangentSpace E3 _
      have hpq_ne : pq ≠ 0 := by
        intro h0
        have := congrArg (NormedSpace.fromTangentSpace _) h0
        simp [pq] at this
        rw [this, norm_zero] at hp_norm; norm_num at hp_norm
      have hspan1 : Module.finrank ℝ (Submodule.span ℝ {pq}) = 1 := finrank_span_singleton hpq_ne
      omega
    rw [Submodule.eq_of_le_of_finrank_eq hle hdim_eq]
    exact hmem_orth
  · apply (NormedSpace.fromTangentSpace _).injective
    simp only [ofE3Fun, ContinuousLinearEquiv.apply_symm_apply, f, add_sub_cancel_left,
      real_inner_smul_left]
    rw [real_inner_comm v₀ (pt : E3), hv_orth]
    simp [v₀]

theorem translatedSphere_meanCurvVec (pCenter : E3) (R : ℝ) (hR : 0 < R)
    (pt : Metric.sphere (0 : E3) 1) :
    NormedSpace.fromTangentSpace (pCenter + R • (pt : E3))
      (meanCurvVec E3 (translatedSphereSurface pCenter R hR) pt) =
      (-(2 / R)) • (pt : E3) := by
  let ν : E3 → E3 := fun x => R⁻¹ • (x - pCenter)
  have hν_sm : ContDiff ℝ ∞ ν :=
    (contDiff_const (c := R⁻¹)).smul (contDiff_id.sub contDiff_const)
  have hν_unit : ∀ p : Metric.sphere (0 : E3) 1, ‖ν (pCenter + R • (p : E3))‖ = 1 := by
    intro p
    simp only [ν, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    simp
  have hν_fderiv : ∀ x v : E3, fderiv ℝ ν x v = R⁻¹ • v := by
    intro x v
    have h : HasFDerivAt ν (R⁻¹ • ContinuousLinearMap.id ℝ E3) x :=
      ((hasFDerivAt_id x).sub_const pCenter).const_smul R⁻¹
    simpa using congrArg (fun L => L v) h.fderiv
  have hII : ∀ (v : tangentSubspace E3 (translatedSphereSurface pCenter R hR) pt),
      NormedSpace.fromTangentSpace (pCenter + R • (pt : E3))
        (secondFundForm E3 (translatedSphereSurface pCenter R hR) pt v.1 v.1) =
      (-(R⁻¹ * ‖v.1‖ ^ 2)) • (pt : E3) := by
    intro v
    have hv := translatedSphere_hasTangentExtension pCenter R hR pt v.1 v.2
    unfold secondFundForm
    open Classical in
    simp only [hv, ↓reduceDIte]
    rw [secondFundFormOfFields_E3_of_unitNormal (translatedSphereSurface pCenter R hR) ν hν_sm
      hν_unit (translatedSphere_tangent_orth pCenter R hR) _ _ (Classical.choose_spec hv).1
      (Classical.choose_spec hv).1 pt]
    have hch : vfE3Fun (Classical.choose hv) (pCenter + R • (pt : E3)) =
        NormedSpace.fromTangentSpace (pCenter + R • (pt : E3)) v.1 := by
      simp [vfE3Fun, (Classical.choose_spec hv).2]
    rw [hch, hν_fderiv, inner_smul_right, real_inner_self_eq_norm_sq,
      ← norm_tangentSpace_vectorSpace]
    simp only [ν, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  unfold meanCurvVec
  rw [map_sum, Fin.sum_univ_two, hII, hII]
  have h0 : ‖(tangentONB E3 (translatedSphereSurface pCenter R hR) pt 0).1‖ = 1 :=
    (tangentONB E3 (translatedSphereSurface pCenter R hR) pt).orthonormal.1 0
  have h1 : ‖(tangentONB E3 (translatedSphereSurface pCenter R hR) pt 1).1‖ = 1 :=
    (tangentONB E3 (translatedSphereSurface pCenter R hR) pt).orthonormal.1 1
  rw [h0, h1, ← add_smul]
  congr 1; ring

/-- Translated & time-shifted classical shrinking 2-sphere `SmoothMCF` in `E3`:
`F(pt, t) = pCenter + √(ρ² - 4 (t - s₀)) • pt` on `[s₀, s₀ + δ]` (`4 δ < ρ²`). -/
@[reducible] noncomputable def shrinkingSphereMCFAt (pCenter : E3) (s₀ δ ρ : ℝ)
    (h4δ : 4 * δ < ρ ^ 2) : SmoothMCF E3 (Set.Icc s₀ (s₀ + δ)) where
  Dom := Metric.sphere (0 : E3) 1
  F := fun pt t => pCenter + Real.sqrt (ρ ^ 2 - 4 * (t - s₀)) • (pt : E3)
  hF_smooth := by
    have hsm_coe : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞
        (fun p : Metric.sphere (0 : E3) 1 × ℝ => (p.1 : E3)) :=
      (contMDiff_coe_sphere (n := 2)).comp contMDiff_fst
    have hsm_rad : ContMDiffOn (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Metric.sphere (0 : E3) 1 × ℝ => Real.sqrt (ρ ^ 2 - 4 * (p.2 - s₀)))
        (Set.univ ×ˢ Set.Icc s₀ (s₀ + δ)) := by
      intro p hp
      have hpos : ρ ^ 2 - 4 * (p.2 - s₀) ≠ 0 := by
        have ht : p.2 ≤ s₀ + δ := hp.2.2
        linarith
      have hcd : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt (ρ ^ 2 - 4 * (t - s₀))) p.2 :=
        ContDiffAt.sqrt (contDiffAt_const.sub
          (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))) hpos
      exact ((contMDiffAt_iff_contDiffAt.mpr hcd).comp p contMDiffAt_snd).contMDiffWithinAt
    exact contMDiffOn_const.add (hsm_rad.smul hsm_coe.contMDiffOn)
  hSlice_emb := fun t ht =>
    (translatedSphereSurface pCenter (Real.sqrt (ρ ^ 2 - 4 * (t - s₀)))
      (Real.sqrt_pos.mpr (by linarith [ht.2]))).isEmb
  hSlice_proper := fun t ht =>
    (translatedSphereSurface pCenter (Real.sqrt (ρ ^ 2 - 4 * (t - s₀)))
      (Real.sqrt_pos.mpr (by linarith [ht.2]))).isProper
  hMCF := fun pt t ht => by
    have hpos : 0 < ρ ^ 2 - 4 * (t - s₀) := by linarith [ht.2]
    have hR : 0 < Real.sqrt (ρ ^ 2 - 4 * (t - s₀)) := Real.sqrt_pos.mpr hpos
    have hvel : curveVel E3 (fun s => pCenter + Real.sqrt (ρ ^ 2 - 4 * (s - s₀)) • (pt : E3)) t =
        meanCurvVec E3 (translatedSphereSurface pCenter (Real.sqrt (ρ ^ 2 - 4 * (t - s₀))) hR) pt := by
      apply (NormedSpace.fromTangentSpace _).injective
      rw [translatedSphere_meanCurvVec pCenter _ hR pt]
      have hlin : HasDerivAt (fun s : ℝ => ρ ^ 2 - 4 * (s - s₀)) (-4) t := by
        have h1 : HasDerivAt (fun s : ℝ => s - s₀) 1 t := (hasDerivAt_id t).sub_const s₀
        have h2 : HasDerivAt (fun s : ℝ => 4 * (s - s₀)) 4 t := by
          simpa using h1.const_mul (4 : ℝ)
        simpa using h2.const_sub (ρ ^ 2)
      have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (ρ ^ 2 - 4 * (s - s₀)))
          ((-4) / (2 * Real.sqrt (ρ ^ 2 - 4 * (t - s₀)))) t :=
        hlin.sqrt hpos.ne'
      have hcurve : HasDerivAt (fun s : ℝ => pCenter + Real.sqrt (ρ ^ 2 - 4 * (s - s₀)) • (pt : E3))
          (((-4) / (2 * Real.sqrt (ρ ^ 2 - 4 * (t - s₀)))) • (pt : E3)) t := by
        simpa using (hsqrt.smul_const (pt : E3)).const_add pCenter
      unfold curveVel
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun s : ℝ => pCenter + Real.sqrt (ρ ^ 2 - 4 * (s - s₀)) • (pt : E3)) t (1 : ℝ) = _
      change deriv (fun s : ℝ => pCenter + Real.sqrt (ρ ^ 2 - 4 * (s - s₀)) • (pt : E3)) t = _
      rw [hcurve.deriv]
      congr 1; ring
    have hEq : (⟨Metric.sphere (0 : E3) 1,
        fun p => pCenter + Real.sqrt (ρ ^ 2 - 4 * (t - s₀)) • (p : E3),
        (translatedSphereSurface pCenter _ hR).isEmb,
        (translatedSphereSurface pCenter _ hR).isProper⟩ : EmbeddedSurface E3) =
        translatedSphereSurface pCenter (Real.sqrt (ρ ^ 2 - 4 * (t - s₀))) hR := rfl
    change (normalSubspace E3 (translatedSphereSurface pCenter _ hR) pt).starProjection
        (curveVel E3 (fun s => pCenter + Real.sqrt (ρ ^ 2 - 4 * (s - s₀)) • (pt : E3)) t) =
      meanCurvVec E3 (translatedSphereSurface pCenter _ hR) pt
    rw [hvel]
    exact Submodule.starProjection_eq_self_iff.mpr
      (meanCurvVec_mem_normalSubspace E3 (translatedSphereSurface pCenter _ hR) pt)

/-- **Unconditional compiled witness on `E3`:** `flatE3BoundedGeometry` satisfies
`HasShortTimeGeodesicSphereMCF E3 flatE3BoundedGeometry` with zero extra PDE hypotheses! -/
theorem flatE3_hasShortTimeGeodesicSphereMCF :
    HasShortTimeGeodesicSphereMCF E3 flatE3BoundedGeometry := by
  intro pCenter r_lo r_hi hlo _ _
  refine ⟨r_lo ^ 2 / 5, by positivity, ?_⟩
  intro s₀ δ hδ0 hδ_le h402
  let ιE : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) pCenter :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace pCenter).symm.toLinearEquiv
      norm_map' := fun v => by
        change ‖(NormedSpace.fromTangentSpace pCenter).symm v‖ = ‖v‖
        rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply] }
  have h4δ_of : ∀ ρ ∈ Set.Icc r_lo r_hi, 4 * δ < ρ ^ 2 := fun ρ hρ => by
    have hsq : r_lo ^ 2 ≤ ρ ^ 2 := by nlinarith [hρ.1]
    linarith
  refine ⟨ιE,
    fun _ t ρ => Real.sqrt (ρ ^ 2 - 4 * (t - s₀)),
    fun ρ hρ => shrinkingSphereMCFAt pCenter s₀ δ ρ (h4δ_of ρ hρ),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ; exact (inferInstance : CompactSpace (Metric.sphere (0 : E3) 1))
  · intro ρ hρ x hx
    simp only [EmbeddedSurface.carrier, SmoothMCF.slice, shrinkingSphereMCFAt, Set.mem_range] at hx
    rcases hx with ⟨pt, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, sub_self, mul_zero, sub_zero,
      Real.sqrt_sq (by linarith [hρ.1]), norm_smul, Real.norm_of_nonneg (by linarith [hρ.1])]
    simp
  · intro dir ρ hρ
    simp only [EmbeddedSurface.carrier, SmoothMCF.slice, shrinkingSphereMCFAt, Set.mem_range]
    refine ⟨dir, ?_⟩
    rw [riemExp_E3, map_smul]
    simp [ιE]
  · intro _
    have hc : Continuous (fun ρ : ℝ => Real.sqrt (ρ ^ 2 - 4 * ((s₀ + δ) - s₀))) := by fun_prop
    exact hc.continuousOn
  · intro _ ρ hρ
    dsimp only
    have hsub : (s₀ + δ) - s₀ = δ := by ring
    rw [hsub]
    have hpos : 0 < ρ ^ 2 - 4 * δ := by linarith [h4δ_of ρ hρ]
    have hsq : (Real.sqrt (ρ ^ 2 - 4 * δ)) ^ 2 = ρ ^ 2 - 4 * δ := Real.sq_sqrt hpos.le
    refine ⟨Real.sqrt_pos.mpr hpos, ?_, ?_⟩ <;> linarith

end FlatE3Part1Witnesses

end CurvedMCFMult1.Part1

end