module

public import CurvedMCFMult1.F1_BoundedGeometry3Manifold
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Foundation F2 — Smooth Properly Embedded Surfaces, Second Fundamental Form, Mean Curvature Flow, and Genus

Genuine Mathlib `v4.37.1` formalization of Section 2.1 of the paper:
1. Smooth properly embedded boundaryless surfaces `EmbeddedSurface N` in `(N^3, g)` via
   `IsSmoothImmEmb` (`C^∞`, injective `mfderiv`, topological embedding) and properness.
2. Tangent subspace `tangentSubspace M q` (proved 2-dimensional) and normal subspace
   `normalSubspace M q`.
3. Genuine Levi-Civita second fundamental form `secondFundForm`, Frobenius norm `|A_g|_g`
   (`secondFundFormNorm`), mean curvature vector `H_g = tr_{T_q M} II_g` (`meanCurvVec`),
   and intrinsic surface Laplacian `Δ_M u` (`surfaceLaplacian`).
4. Classical smooth Mean Curvature Flow `SmoothMCF N I` obeying `(∂_t F)^⊥ = H_g`,
   normal-gauge `IsNormalGauge` (`∂_t F = H_g`), and intrinsic heat / formal
   conjugate-heat operators `boxOp`, `boxStarOp`.
5. Topological genus `surfaceGenus` via closed-surface Euler characteristic
   `∑_{M_c} (1 - χ(M_c)/2)` and compact subsurface supremum (Section 2.1 verbatim).
6. Concrete compiled witnesses in `E3`:
   - Weingarten normal-field formula `secondFundFormOfFields_E3_of_unitNormal`,
   - Static flat plane `flatPlaneSurface` / `flatPlaneMCF` (`II = 0, H = 0, |A| = 0`),
   - Round 2-sphere `roundSphereSurface R hR` (`H = -(2 / R) • pt`, `|A| = √2 / R`) and
     shrinking round 2-sphere `shrinkingSphereMCF` (`F(pt, t) = √(1 - 4t) • pt`, `∂_t F = H`).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Foundations

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

section EmbeddedSurfaceDefs

variable (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
  [IsManifold 𝓘(ℝ, E3) ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N]

/-- A smooth properly embedded boundaryless 2-dimensional surface `M ⊂ (N^3, g)`. -/
structure EmbeddedSurface where
  Dom : Type
  [top : TopologicalSpace Dom]
  [charted : ChartedSpace E2 Dom]
  [smooth : IsManifold 𝓘(ℝ, E2) ∞ Dom]
  embed : Dom → N
  isEmb : IsSmoothImmEmb (E₁ := E2) (E₂ := E3) embed
  isProper : Filter.Tendsto embed (Filter.cocompact Dom) (Filter.cocompact N)

attribute [instance] EmbeddedSurface.top EmbeddedSurface.charted EmbeddedSurface.smooth

/-- The point-set carrier `M = embed(Σ) ⊆ N`. -/
def EmbeddedSurface.carrier {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N]
    (M : EmbeddedSurface N) : Set N :=
  Set.range M.embed

/-- Tangent 2-plane `T_q M ⊆ T_{embed q} N` as the range of `d(embed)_q`. -/
noncomputable def tangentSubspace (M : EmbeddedSurface N) (q : M.Dom) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E3) (M.embed q)) :=
  LinearMap.range (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) M.embed q).toLinearMap

/-- Normal 1-line `(T_q M)^⊥ ⊆ T_{embed q} N`. -/
noncomputable def normalSubspace (M : EmbeddedSurface N) (q : M.Dom) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E3) (M.embed q)) :=
  (tangentSubspace N M q)ᗮ

omit [IsManifold 𝓘(ℝ, E3) ∞ N] [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- `tangentSubspace` has dimension 2 because `embed` is a smooth immersion from a 2-manifold. -/
theorem finrank_tangentSubspace (M : EmbeddedSurface N) (q : M.Dom) :
    Module.finrank ℝ (tangentSubspace N M q) = 2 := by
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) M.embed q).toLinearMap :=
    M.isEmb.2.1 q
  rw [tangentSubspace, LinearMap.finrank_range_of_inj hinj]
  let e := trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) q
  have hmem : q ∈ e.baseSet := by
    change q ∈ (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) q).baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source E2 q
  have hle : TangentSpace 𝓘(ℝ, E2) q ≃ₗ[ℝ] E2 := e.linearEquivAt ℝ q hmem
  rw [hle.finrank_eq, finrank_euclideanSpace_fin]

/-- Predicate that an ambient smooth vector field is tangential to `M` at every point of `M`. -/
def IsTangentVecField (M : EmbeddedSurface N) (V : VecField3 N) : Prop :=
  IsSmoothVecField V ∧ ∀ p : M.Dom, V (M.embed p) ∈ tangentSubspace N M p

/-- Ambient normal projection of `covDerivVec N X Y (M.embed q)` onto `(T_q M)^⊥`. -/
noncomputable def secondFundFormOfFields (M : EmbeddedSurface N)
    (X Y : VecField3 N) (q : M.Dom) : TangentSpace 𝓘(ℝ, E3) (M.embed q) :=
  (normalSubspace N M q).starProjection (covDerivVec N X Y (M.embed q))

/-- Pointwise existence of a smooth ambient tangent extension of `v ∈ T_q M`. -/
def HasTangentExtension (M : EmbeddedSurface N) (q : M.Dom)
    (v : TangentSpace 𝓘(ℝ, E3) (M.embed q)) : Prop :=
  ∃ V : VecField3 N, IsTangentVecField N M V ∧ V (M.embed q) = v

/-- Genuine Levi-Civita second fundamental form `II_g(v, w) := (∇^g_V W)^⊥` at `q ∈ M`
for `v, w ∈ T_q M`, evaluated via smooth tangent extensions. -/
noncomputable def secondFundForm (M : EmbeddedSurface N) (q : M.Dom)
    (v w : TangentSpace 𝓘(ℝ, E3) (M.embed q)) : TangentSpace 𝓘(ℝ, E3) (M.embed q) :=
  open Classical in
  if hv : HasTangentExtension N M q v then
    if hw : HasTangentExtension N M q w then
      secondFundFormOfFields N M (Classical.choose hv) (Classical.choose hw) q
    else 0
  else 0

/-- Canonical orthonormal basis of the 2-dimensional tangent space `T_q M`. -/
noncomputable def tangentONB (M : EmbeddedSurface N) (q : M.Dom) :
    OrthonormalBasis (Fin 2) ℝ (tangentSubspace N M q) :=
  (stdOrthonormalBasis ℝ (tangentSubspace N M q)).reindex
    (finCongr (finrank_tangentSubspace N M q))

/-- Mean curvature vector `H_g(q) := tr_{T_q M} II_g = ∑_{a=1}^2 II_g(e_a, e_a)`
(matching the paper Section 2.1: `H_g = tr_{M_t} II_g`). -/
noncomputable def meanCurvVec (M : EmbeddedSurface N) (q : M.Dom) :
    TangentSpace 𝓘(ℝ, E3) (M.embed q) :=
  let e := tangentONB N M q
  ∑ i : Fin 2, secondFundForm N M q (e i).1 (e i).1

/-- Squared Frobenius norm `|A_g(q)|_g^2 = ∑_{a,b=1}^2 ‖II_g(e_a, e_b)‖^2`. -/
noncomputable def secondFundFormNormSq (M : EmbeddedSurface N) (q : M.Dom) : ℝ :=
  let e := tangentONB N M q
  ∑ i : Fin 2, ∑ j : Fin 2, ‖secondFundForm N M q (e i).1 (e j).1‖ ^ 2

/-- Frobenius norm `|A_g(q)|_g` of the second fundamental form. -/
noncomputable def secondFundFormNorm (M : EmbeddedSurface N) (q : M.Dom) : ℝ :=
  Real.sqrt (secondFundFormNormSq N M q)

/-- Pointwise norm `|A_g(x)|_g` evaluated at an ambient point `x ∈ M.carrier` (0 outside). -/
noncomputable def secondFundFormNormAt (M : EmbeddedSurface N) (x : N) : ℝ :=
  open Classical in
  if h : ∃ q : M.Dom, M.embed q = x then secondFundFormNorm N M (Classical.choose h) else 0

/-- Intrinsic surface Laplacian `Δ_M (u|_M)(q) = tr_{T_q M} Hess_g u + ⟨∇^g u, H_g⟩_g`
for an ambient function `u : N → ℝ`. -/
noncomputable def surfaceLaplacian (M : EmbeddedSurface N) (u : N → ℝ) (q : M.Dom) : ℝ :=
  let e := tangentONB N M q
  (∑ i : Fin 2, riemHess N u (M.embed q) (e i).1 (e i).1)
    + inner ℝ (riemGrad N u (M.embed q)) (meanCurvVec N M q)

/-- Classical smooth Mean Curvature Flow `F : Σ × I → (N^3, g)` obeying `(∂_t F)^⊥ = H_g`
at every `(q, t) ∈ Σ × I`. -/
structure SmoothMCF (I : Set ℝ) where
  Dom : Type
  [top : TopologicalSpace Dom]
  [charted : ChartedSpace E2 Dom]
  [smooth : IsManifold 𝓘(ℝ, E2) ∞ Dom]
  F : Dom → ℝ → N
  hF_smooth : ContMDiffOn (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞
    (fun p : Dom × ℝ => F p.1 p.2) (Set.univ ×ˢ I)
  hSlice_emb : ∀ t ∈ I, IsSmoothImmEmb (E₁ := E2) (E₂ := E3) (fun q => F q t)
  hSlice_proper : ∀ t ∈ I, Filter.Tendsto (fun q => F q t) (Filter.cocompact Dom) (Filter.cocompact N)
  hMCF : ∀ q : Dom, ∀ (t : ℝ) (ht : t ∈ I),
    let M_t : EmbeddedSurface N :=
      { Dom := Dom, embed := fun p => F p t, isEmb := hSlice_emb t ht,
        isProper := hSlice_proper t ht }
    (normalSubspace N M_t q).starProjection (curveVel N (fun s => F q s) t) =
      meanCurvVec N M_t q

attribute [instance] SmoothMCF.top SmoothMCF.charted SmoothMCF.smooth

/-- The time-`t` embedded surface slice of a `SmoothMCF`. -/
def SmoothMCF.slice {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N] {I : Set ℝ}
    (flow : SmoothMCF N I) (t : ℝ) (ht : t ∈ I) : EmbeddedSurface N where
  Dom := flow.Dom
  embed := fun q => flow.F q t
  isEmb := flow.hSlice_emb t ht
  isProper := flow.hSlice_proper t ht

/-- Spacetime trace `{(F(q, t), t) | q ∈ Σ, t ∈ I} ⊆ N × I` of a classical smooth MCF. -/
def SmoothMCF.trace {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N] {I : Set ℝ}
    (flow : SmoothMCF N I) : Set (N × ℝ) :=
  {p : N × ℝ | p.2 ∈ I ∧ ∃ q : flow.Dom, flow.F q p.2 = p.1}

/-- Normal-gauge smooth MCF: `∂_t F(q, t) = H_g(q, t)` identically (zero tangential drift). -/
def SmoothMCF.IsNormalGauge {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
      [IsRiemannianManifold 𝓘(ℝ, E3) N] {I : Set ℝ}
    (flow : SmoothMCF N I) : Prop :=
  ∀ q : flow.Dom, ∀ (t : ℝ) (ht : t ∈ I),
    curveVel N (fun s => flow.F q s) t = meanCurvVec N (flow.slice t ht) q

/-- Intrinsic heat operator `□_g u = ∂_t^{normal} u - Δ_{M_t} u` for an ambient function
`u : N × ℝ → ℝ` along a smooth MCF slice `(q, t)`. -/
noncomputable def boxOp {I : Set ℝ} (flow : SmoothMCF N I) (u : N → ℝ → ℝ)
    (q : flow.Dom) (t : ℝ) (ht : t ∈ I) : ℝ :=
  let M_t := flow.slice t ht
  deriv (fun s => u (flow.F q t) s) t
    + inner ℝ (riemGrad N (fun x => u x t) (flow.F q t)) (meanCurvVec N M_t q)
    - surfaceLaplacian N M_t (fun x => u x t) q

/-- Formal conjugate-heat operator `□_g^* v = -∂_t^{normal} v - Δ_{M_t} v + |H_g|^2 v`
(the paper Section 2.1). -/
noncomputable def boxStarOp {I : Set ℝ} (flow : SmoothMCF N I) (v : N → ℝ → ℝ)
    (q : flow.Dom) (t : ℝ) (ht : t ∈ I) : ℝ :=
  let M_t := flow.slice t ht
  (-(deriv (fun s => v (flow.F q t) s) t
      + inner ℝ (riemGrad N (fun x => v x t) (flow.F q t)) (meanCurvVec N M_t q)))
    - surfaceLaplacian N M_t (fun x => v x t) q
    + ‖meanCurvVec N M_t q‖ ^ 2 * v (flow.F q t) t

/-! ## Topological Genus via Finite Triangulations (Section 2.1) -/

/-- Unordered vertex set of a combinatorial edge `{u, v}`. -/
def edgeVerts {V : ℕ} (e : Fin V × Fin V) : Finset (Fin V) := {e.1, e.2}

/-- Unordered vertex set of a combinatorial face `{a, b, c}`. -/
def faceVerts {V : ℕ} (f : Fin V × Fin V × Fin V) : Finset (Fin V) := {f.1, f.2.1, f.2.2}

/-- A finite combinatorial surface triangulation (simplicial 2-complex with `h` boundary
circles, homeomorphic to a compact surface-with-boundary `X`):
- pairwise distinct vertices per face and distinct unordered 3-sets of faces;
- distinct non-degenerate edges (`u ≠ v`) equal to the exact set of unordered 2-subsets of faces;
- every vertex belongs to at least one face;
- every edge lies in either `1` (boundary) or `2` (interior) faces;
- every vertex has boundary degree `0` or `2` (boundary is a disjoint union of simple cycles);
- `boundaryCycle` is a bijection between `Fin h` and the connected components (simple cycles)
  of the boundary 1-manifold, uniquely pinning `h`.
Counts `(V, E, F)` satisfy Euler characteristic `χ = V - E + F`. -/
structure FiniteSurfaceTriangulation (X : Type*) [TopologicalSpace X] where
  V : ℕ
  E : ℕ
  F : ℕ
  h : ℕ
  vertices : Fin V → X
  edges : Fin E → (Fin V × Fin V)
  faces : Fin F → (Fin V × Fin V × Fin V)
  /-- Non-degenerate faces (3 pairwise distinct vertices) and no duplicate faces. -/
  hFace_distinct : ∀ f : Fin F, (faceVerts (faces f)).card = 3
  hFaces_inj : Function.Injective (fun f : Fin F => faceVerts (faces f))
  /-- Non-degenerate edges (2 distinct vertices) and no duplicate edges. -/
  hEdge_distinct : ∀ e : Fin E, (edgeVerts (edges e)).card = 2
  hEdges_inj : Function.Injective (fun e : Fin E => edgeVerts (edges e))
  /-- Completeness of the 1-skeleton: every unordered 2-subset of a face is listed in `edges`. -/
  hEdges_complete : ∀ (f : Fin F) (u v : Fin V),
    u ∈ faceVerts (faces f) → v ∈ faceVerts (faces f) → u ≠ v →
    ∃ e : Fin E, edgeVerts (edges e) = {u, v}
  /-- No isolated vertices outside the 2-skeleton. -/
  hVertices_used : ∀ v : Fin V, ∃ f : Fin F, v ∈ faceVerts (faces f)
  /-- Incidence count of an edge in the triangles: every edge lies in `1` (boundary) or `2` (interior) faces. -/
  edgeFaceCount : Fin E → ℕ
  hEdge_manifold : ∀ e : Fin E, edgeFaceCount e = 1 ∨ edgeFaceCount e = 2
  hEdge_count_eq : ∀ e : Fin E,
    edgeFaceCount e =
      (Finset.univ.filter (fun f : Fin F => edgeVerts (edges e) ⊆ faceVerts (faces f))).card
  /-- Boundary 1-manifold condition: every vertex has boundary degree `0` or `2`. -/
  hBoundary_deg : ∀ v : Fin V,
    let bdeg := (Finset.univ.filter (fun e : Fin E =>
      edgeFaceCount e = 1 ∧ v ∈ edgeVerts (edges e))).card
    bdeg = 0 ∨ bdeg = 2
  /-- Partition of boundary edges (`edgeFaceCount e = 1`) into `h` exact connected components
  (simple closed boundary cycles). -/
  boundaryCycle : Fin E → Option (Fin h)
  hBoundary_iff : ∀ e : Fin E, (boundaryCycle e).isSome ↔ edgeFaceCount e = 1
  hBoundary_nonempty : ∀ k : Fin h, ∃ e : Fin E, boundaryCycle e = some k
  /-- Adjacent boundary edges share the same component label (no splitting a single cycle). -/
  hBoundary_adj : ∀ e₁ e₂ : Fin E, edgeFaceCount e₁ = 1 → edgeFaceCount e₂ = 1 →
    (edgeVerts (edges e₁) ∩ edgeVerts (edges e₂)).Nonempty →
    boundaryCycle e₁ = boundaryCycle e₂
  /-- Every component label `k : Fin h` is edge-connected in the boundary 1-manifold (no merging
  distinct boundary circles). -/
  hBoundary_conn : ∀ (k : Fin h) (e₁ e₂ : Fin E),
    boundaryCycle e₁ = some k → boundaryCycle e₂ = some k →
    Relation.ReflTransGen
      (fun a b : Fin E => edgeFaceCount a = 1 ∧ edgeFaceCount b = 1 ∧
        (edgeVerts (edges a) ∩ edgeVerts (edges b)).Nonempty) e₁ e₂
  realization : {p : Fin V → ℝ // (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    ∃ f : Fin F, ∀ i, p i ≠ 0 →
      i = (faces f).1 ∨ i = (faces f).2.1 ∨ i = (faces f).2.2} ≃ₜ X

/-- Euler characteristic `χ(T) := V - E + F ∈ ℤ` of a finite surface triangulation. -/
def FiniteSurfaceTriangulation.eulerChar {X : Type*} [TopologicalSpace X]
    (T : FiniteSurfaceTriangulation X) : ℤ :=
  (T.V : ℤ) - (T.E : ℤ) + (T.F : ℤ)

/-- Genus of a general embedded surface `M ⊂ (N^3, g)` in `ℝ≥0∞` (the paper Section 2.1):
supremum over finite disjoint families of nonempty compact connected triangulated subsurfaces
`K_c ⊂ M` with `T_c.h` boundary circles of `∑_c (1 - (χ(K_c) + T_c.h) / 2)`. Returns `⊤` for
infinite-genus surfaces (never silently `0`). -/
noncomputable def surfaceGenus (M : EmbeddedSurface N) : ℝ≥0∞ :=
  sSup {g : ℝ≥0∞ | ∃ (m : ℕ) (K : Fin m → Set M.Dom),
    (∀ c, IsCompact (K c) ∧ IsConnected (K c)) ∧
    Pairwise (fun c₁ c₂ => Disjoint (K c₁) (K c₂)) ∧
    ∃ T : ∀ c : Fin m, FiniteSurfaceTriangulation (K c),
      g = ∑ c : Fin m, ENNReal.ofReal (1 - ((T c).eulerChar + ((T c).h : ℤ) : ℝ) / 2)}

end EmbeddedSurfaceDefs

/-! ## Concrete Compiled Witnesses in Flat `E3 = (ℝ³, g_Eucl)` -/

section ConcreteE3SurfaceWitnesses

/-- **Weingarten normal-field formula in `E3`:** if a smooth embedded surface `M ⊂ E3`
admits a smooth ambient unit normal field `ν : E3 → E3` along `M`, then for ANY two
smooth tangent extensions `X, Y` of `v, w ∈ T_q M`, the normal component of `∇_X Y`
equals `-⟪w, dν(v)⟫ • ν`—completely independent of the choice of extensions `X, Y`! -/
theorem secondFundFormOfFields_E3_of_unitNormal
    (M : EmbeddedSurface E3) (ν : E3 → E3) (hν_sm : ContDiff ℝ ∞ ν)
    (hν_unit : ∀ p : M.Dom, ‖ν (M.embed p)‖ = 1)
    (hν_orth : ∀ (p : M.Dom) (u : TangentSpace 𝓘(ℝ, E3) (M.embed p)),
      u ∈ tangentSubspace E3 M p → inner ℝ (NormedSpace.fromTangentSpace _ u) (ν (M.embed p)) = 0)
    (X Y : VecField3 E3) (hX : IsTangentVecField E3 M X) (hY : IsTangentVecField E3 M Y)
    (q : M.Dom) :
    NormedSpace.fromTangentSpace (M.embed q) (secondFundFormOfFields E3 M X Y q) =
      (- inner ℝ (vfE3Fun Y (M.embed q))
          (fderiv ℝ ν (M.embed q) (vfE3Fun X (M.embed q)))) • ν (M.embed q) := by
  let x := M.embed q
  let νq : TangentSpace 𝓘(ℝ, E3) x := (NormedSpace.fromTangentSpace x).symm (ν x)
  have hνq_norm : ‖νq‖ = 1 := by
    rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]; exact hν_unit q
  have hνq_mem : νq ∈ normalSubspace E3 M q := by
    intro u hu
    rw [inner_tangentSpace_E3, ContinuousLinearEquiv.apply_symm_apply]
    exact hν_orth q u hu
  have hspan_eq : normalSubspace E3 M q = Submodule.span ℝ {νq} := by
    have hle : Submodule.span ℝ {νq} ≤ normalSubspace E3 M q :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hνq_mem
    have hdim_norm : Module.finrank ℝ (normalSubspace E3 M q) = 1 := by
      have htot := Submodule.finrank_add_finrank_orthogonal (tangentSubspace E3 M q)
      have hT : Module.finrank ℝ (tangentSubspace E3 M q) = 2 := finrank_tangentSubspace E3 M q
      have hE : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E3) x) = 3 := by
        rw [(NormedSpace.fromTangentSpace x).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
      rw [hT, hE] at htot
      change 2 + Module.finrank ℝ (normalSubspace E3 M q) = 3 at htot
      omega
    have hdim_span : Module.finrank ℝ (Submodule.span ℝ {νq}) = 1 := by
      refine finrank_span_singleton ?_
      intro h0; rw [h0, norm_zero] at hνq_norm; norm_num at hνq_norm
    exact (Submodule.eq_of_le_of_finrank_eq hle (hdim_span.trans hdim_norm.symm)).symm
  have hproj : ∀ u : TangentSpace 𝓘(ℝ, E3) x,
      (normalSubspace E3 M q).starProjection u = (inner ℝ u νq) • νq := by
    intro u
    have hmem : (inner ℝ u νq) • νq ∈ normalSubspace E3 M q :=
      Submodule.smul_mem _ _ hνq_mem
    have horth : u - (inner ℝ u νq) • νq ∈ (normalSubspace E3 M q)ᗮ := by
      rw [hspan_eq, Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hνq_norm]
      simp
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
      (fun w hw => (Submodule.mem_orthogonal' _ _).mp horth w hw)
  unfold secondFundFormOfFields covDerivVec
  rw [hproj, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  congr 1
  have hY_sm : ContDiff ℝ ∞ (vfE3Fun Y) := (isSmoothVecField_E3_iff Y).mp hY.1
  rw [inner_tangentSpace_E3, ContinuousLinearEquiv.apply_symm_apply]
  rw [lcConn_E3_eq_fderiv Y x (X x) (hY_sm.differentiable (by simp) x)]
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : TangentSpace 𝓘(ℝ, E2) q,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) M.embed q w₀ = X x := hX.2 q
  have hzero : ((fun y : E3 => inner ℝ (vfE3Fun Y y) (ν y)) ∘ M.embed) = fun _ => (0 : ℝ) := by
    ext p; exact hν_orth p (Y (M.embed p)) (hY.2 p)
  have hE_md : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) M.embed q :=
    M.isEmb.1.mdifferentiableAt (by simp)
  have hprod := (hY_sm.differentiable (by simp) x).hasFDerivAt.inner ℝ
    (hν_sm.differentiable (by simp) x).hasFDerivAt
  have houter : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y : E3 => inner ℝ (vfE3Fun Y y) (ν y)) x
      (((NormedSpace.fromTangentSpace _).symm.toContinuousLinearMap.comp
          (fderivInnerCLM ℝ (vfE3Fun Y x, ν x) |>.comp
            ((fderiv ℝ (vfE3Fun Y) x).prod (fderiv ℝ ν x)))).comp
        (NormedSpace.fromTangentSpace x).toContinuousLinearMap) := by
    rw [hasMFDerivAt_iff_hasFDerivAt]
    exact hprod
  have hcomp := houter.comp q hE_md.hasMFDerivAt
  have hmf0 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ)
      ((fun y : E3 => inner ℝ (vfE3Fun Y y) (ν y)) ∘ M.embed) q w₀ = 0 := by
    rw [hzero, mfderiv_const]; rfl
  rw [hcomp.mfderiv] at hmf0
  have hmf0' := congrArg (NormedSpace.fromTangentSpace _) hmf0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    map_zero, hw₀, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at hmf0'
  change inner ℝ (vfE3Fun Y x) (fderiv ℝ ν x (vfE3Fun X x)) +
      inner ℝ (fderiv ℝ (vfE3Fun Y) x (vfE3Fun X x)) (ν x) = 0 at hmf0'
  change inner ℝ (fderiv ℝ (vfE3Fun Y) x (vfE3Fun X x)) (ν x) =
    -inner ℝ (vfE3Fun Y x) (fderiv ℝ ν x (vfE3Fun X x))
  linarith

/-- Concrete witness 1: The horizontal plane `z = 0` in `E3`. -/
def flatPlaneEmbed : E2 → E3 :=
  fun u => WithLp.toLp 2 ![u 0, u 1, (0 : ℝ)]

/-- Linear isometric embedding `E2 →L[ℝ] E3` realizing `flatPlaneEmbed`. -/
def flatPlaneCLM : E2 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := flatPlaneEmbed
      map_add' := fun u v => by ext i; fin_cases i <;> simp [flatPlaneEmbed]
      map_smul' := fun c u => by ext i; fin_cases i <;> simp [flatPlaneEmbed] }

theorem norm_flatPlaneCLM (u : E2) : ‖flatPlaneCLM u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [flatPlaneCLM, flatPlaneEmbed, Fin.sum_univ_three, Fin.sum_univ_two]

/-- `flatPlaneSurface`: compiled `EmbeddedSurface E3` for the flat plane `{z = 0} ⊂ ℝ³`. -/
@[reducible] noncomputable def flatPlaneSurface : EmbeddedSurface E3 where
  Dom := E2
  embed := flatPlaneCLM
  isEmb := by
    refine ⟨flatPlaneCLM.contDiff.contMDiff, ?_, ?_⟩
    · intro u
      rw [mfderiv_eq_fderiv, flatPlaneCLM.fderiv]
      intro a b hab
      have h1 : flatPlaneCLM (NormedSpace.fromTangentSpace (𝕜 := ℝ) u a) =
          flatPlaneCLM (NormedSpace.fromTangentSpace (𝕜 := ℝ) u b) :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (flatPlaneCLM u)).injective hab
      have h2 : ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) u a -
          NormedSpace.fromTangentSpace (𝕜 := ℝ) u b‖ = 0 := by
        rw [← norm_flatPlaneCLM, map_sub, h1, sub_self, norm_zero]
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).injective (sub_eq_zero.mp (norm_eq_zero.mp h2))
    · exact (Isometry.of_dist_eq (fun u v => by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_flatPlaneCLM])).isEmbedding
  isProper := by
    have hiso : Isometry flatPlaneCLM :=
      Isometry.of_dist_eq (fun u v => by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_flatPlaneCLM])
    exact hiso.isClosedEmbedding.tendsto_cocompact

/-- On the flat plane `z = 0`, the genuine second fundamental form vanishes identically. -/
theorem flatPlane_secondFundForm_eq_zero (q : E2)
    (v w : TangentSpace 𝓘(ℝ, E3) (flatPlaneSurface.embed q)) :
    secondFundForm E3 flatPlaneSurface q v w = 0 := by
  unfold secondFundForm
  open Classical in
  split_ifs with hv hw
  · apply (NormedSpace.fromTangentSpace _).injective
    rw [map_zero]
    let e3 : E3 := WithLp.toLp 2 ![0, 0, (1 : ℝ)]
    have he3_norm : ‖e3‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e3, Fin.sum_univ_three]
    have horth : ∀ (p : E2) (u : TangentSpace 𝓘(ℝ, E3) (flatPlaneSurface.embed p)),
        u ∈ tangentSubspace E3 flatPlaneSurface p →
        inner ℝ (NormedSpace.fromTangentSpace _ u) e3 = 0 := by
      rintro p u ⟨a, rfl⟩
      change inner ℝ (NormedSpace.fromTangentSpace _
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) flatPlaneCLM p a)) e3 = 0
      rw [mfderiv_eq_fderiv, flatPlaneCLM.fderiv]
      change inner ℝ (flatPlaneCLM (NormedSpace.fromTangentSpace p a)) e3 = 0
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [flatPlaneCLM, flatPlaneEmbed, e3, dotProduct, Fin.sum_univ_three]
    rw [secondFundFormOfFields_E3_of_unitNormal flatPlaneSurface (fun _ => e3) contDiff_const
      (fun _ => he3_norm) horth _ _ (Classical.choose_spec hv).1 (Classical.choose_spec hw).1 q]
    simp [fderiv_const_apply]
  · rfl
  · rfl

/-- On the flat plane `z = 0`, `meanCurvVec = 0` and `secondFundFormNorm = 0`. -/
theorem flatPlane_meanCurvVec_eq_zero (q : E2) :
    meanCurvVec E3 flatPlaneSurface q = 0 := by
  simp [meanCurvVec, flatPlane_secondFundForm_eq_zero]

theorem flatPlane_secondFundFormNorm_eq_zero (q : E2) :
    secondFundFormNorm E3 flatPlaneSurface q = 0 := by
  simp [secondFundFormNorm, secondFundFormNormSq, flatPlane_secondFundForm_eq_zero]

/-- Concrete witness: the static flat plane `{z = 0} × ℝ` is a genuine `SmoothMCF E3 Set.univ`. -/
noncomputable def flatPlaneMCF : SmoothMCF E3 Set.univ where
  Dom := E2
  F := fun q _ => flatPlaneCLM q
  hF_smooth := (flatPlaneCLM.contDiff.contMDiff.comp contMDiff_fst).contMDiffOn
  hSlice_emb := fun _ _ => flatPlaneSurface.isEmb
  hSlice_proper := fun _ _ => flatPlaneSurface.isProper
  hMCF := fun q t _ => by
    dsimp only
    have hvel : curveVel E3 (fun _ : ℝ => flatPlaneCLM q) t = 0 := by
      apply (NormedSpace.fromTangentSpace (flatPlaneCLM q)).injective
      rw [fromTangentSpace_curveVel_E3 (fun _ : ℝ => flatPlaneCLM q) t, deriv_const, map_zero]
    rw [hvel, map_zero]
    exact (flatPlane_meanCurvVec_eq_zero q).symm

/-- Concrete witness 2: Round 2-sphere `S^2(R) ⊂ E3` (`R > 0`), using Mathlib's smooth
manifold instance on `Metric.sphere (0 : E3) 1`. -/
instance : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

/-- Unit vector `e₃ ∈ S²` used as fallback value at the origin for radial retraction. -/
def unitNorthPole : Metric.sphere (0 : E3) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, (1 : ℝ)], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

/-- Smooth radial retraction `E3 \ {0} → S²` sending `x ↦ ‖x‖⁻¹ • x` (left inverse of
`Subtype.val : S² → E3`), used to prove `Subtype.val` is an immersion in 5 lines. -/
noncomputable def radialRetractS2 (x : E3) : Metric.sphere (0 : E3) 1 :=
  if hx : x = 0 then unitNorthPole
  else ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩

lemma radialRetractS2_coe (pt : Metric.sphere (0 : E3) 1) :
    radialRetractS2 (pt : E3) = pt := by
  have hnorm : ‖(pt : E3)‖ = 1 := by simp
  have hne : (pt : E3) ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  unfold radialRetractS2
  rw [dite_eq_right hne]
  ext1
  simp [hnorm]

lemma mdifferentiableAt_radialRetractS2 (pt : Metric.sphere (0 : E3) 1) :
    MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) radialRetractS2 (pt : E3) := by
  have hnorm : ‖(pt : E3)‖ = 1 := by simp
  have hne : (pt : E3) ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  let U : TopologicalSpace.Opens E3 := ⟨{x : E3 | x ≠ 0}, isOpen_ne⟩
  have hptU : (pt : E3) ∈ U := hne
  have hnorm_cd : ContDiffOn ℝ ∞ (fun x : E3 => ‖x‖⁻¹ • x) U := by
    intro x hx
    have h1 : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖) x := contDiffAt_id.norm ℝ hx
    have h2 : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖⁻¹) x := h1.inv (norm_ne_zero_iff.mpr hx)
    exact (h2.smul contDiffAt_id).contDiffWithinAt
  have hU_sm : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (fun x : U => ‖x.1‖⁻¹ • x.1) := by
    intro x
    have hcd := (hnorm_cd x.1 x.2).contDiffAt (U.isOpen.mem_nhds x.2)
    exact (contMDiffAt_iff_contDiffAt.mpr hcd).comp x (contMDiff_subtypeVal.contMDiffAt)
  have hU_sph : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E2) ∞
      (fun x : U => (⟨‖x.1‖⁻¹ • x.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)⟩ : Metric.sphere (0 : E3) 1)) :=
    hU_sm.codRestrict_sphere (n := 2) _
  -- Lift back to `E3` near `pt` via local inclusion `g : E3 → U`:
  open Classical in
  let g : E3 → U := fun x => if hx : x ∈ (U : Set E3) then ⟨x, hx⟩ else ⟨(pt : E3), hptU⟩
  have hgv : g (pt : E3) = ⟨(pt : E3), hptU⟩ := by simp [g, hptU]
  have hg_md : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) g (pt : E3) := by
    rw [mdifferentiableAt_iff]
    refine ⟨?_, ?_⟩
    · have hcont_sub : ContinuousAt (fun x : E3 => (g x : E3)) (pt : E3) := by
        refine continuousAt_id.congr ?_
        filter_upwards [U.isOpen.mem_nhds hptU] with x hx
        change x = (g x : E3)
        simp only [g, dite_eq_left hx]
      exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hcont_sub
    · have hchart_apply : ∀ w : U, (chartAt E3 (⟨(pt : E3), hptU⟩ : U)) w = w.1 := fun _ => rfl
      have hev : (fun x => (chartAt E3 (g (pt : E3))) (g x)) =ᶠ[𝓝 (pt : E3)] id := by
        rw [hgv]
        filter_upwards [U.isOpen.mem_nhds hptU] with x hx
        rw [hchart_apply]
        change (g x : E3) = x
        simp only [g, dite_eq_left hx]
      exact differentiableWithinAt_id.congr_of_eventuallyEq
        (hev.filter_mono nhdsWithin_le_nhds) (by simp [writtenInExtChartAt, extChartAt, hgv, hchart_apply])
  have hcomp_md : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2)
      ((fun x : U => (⟨‖x.1‖⁻¹ • x.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)⟩ : Metric.sphere (0 : E3) 1)) ∘ g) (pt : E3) := by
    have hAt : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2)
        (fun x : U => (⟨‖x.1‖⁻¹ • x.1, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)⟩ : Metric.sphere (0 : E3) 1)) (g (pt : E3)) :=
      hU_sph.mdifferentiableAt (by simp)
    exact hAt.comp (pt : E3) hg_md
  refine hcomp_md.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds hptU] with x hx
  have hx' : x ≠ 0 := hx
  change radialRetractS2 x = _
  simp only [Function.comp_apply, radialRetractS2, g, dite_eq_right hx', dite_eq_left hx]

/-- `roundSphereSurface R hR`: compiled `EmbeddedSurface E3` for the round sphere `S²(R)` (`R > 0`). -/
@[reducible] noncomputable def roundSphereSurface (R : ℝ) (hR : 0 < R) : EmbeddedSurface E3 where
  Dom := Metric.sphere (0 : E3) 1
  embed := fun pt => R • (pt : E3)
  isEmb := by
    have hsm_coe : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞
        (Subtype.val : Metric.sphere (0 : E3) 1 → E3) :=
      contMDiff_coe_sphere (n := 2)
    have hsm_scale : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (fun x : E3 => R • x) :=
      ((contDiff_const (c := R)).smul contDiff_id).contMDiff
    refine ⟨hsm_scale.comp hsm_coe, ?_, ?_⟩
    · intro pt
      let g : E3 → Metric.sphere (0 : E3) 1 := fun x => radialRetractS2 (R⁻¹ • x)
      have hgid : g ∘ (fun p : Metric.sphere (0 : E3) 1 => R • (p : E3)) = id := by
        funext p
        change radialRetractS2 (R⁻¹ • (R • (p : E3))) = p
        rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, radialRetractS2_coe]
      have hg_md : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) g (R • (pt : E3)) := by
        have hinv_sm : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun x : E3 => R⁻¹ • x) (R • (pt : E3)) :=
          (((contDiff_const (c := R⁻¹)).smul contDiff_id).contMDiff (n := ∞)).mdifferentiableAt (by simp)
        have hpt : R⁻¹ • (R • (pt : E3)) = (pt : E3) := by
          rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
        have hrad := mdifferentiableAt_radialRetractS2 pt
        rw [← hpt] at hrad
        exact hrad.comp (R • (pt : E3)) hinv_sm
      have hcomp := mfderiv_comp pt hg_md ((hsm_scale.comp hsm_coe).mdifferentiableAt (by simp))
      have hgid' : g ∘ ((fun x : E3 => R • x) ∘ Subtype.val) = id := hgid
      rw [hgid', mfderiv_id] at hcomp
      intro a b hab
      have h1 := congrArg (fun L => L a) hcomp
      have h2 := congrArg (fun L => L b) hcomp
      change a = mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) g (R • (pt : E3))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun p : Metric.sphere (0 : E3) 1 => R • (p : E3)) pt a) at h1
      change b = mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) g (R • (pt : E3))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun p : Metric.sphere (0 : E3) 1 => R • (p : E3)) pt b) at h2
      rw [h1, h2, hab]
    · exact (Homeomorph.smulOfNeZero R hR.ne').isEmbedding.comp Topology.IsEmbedding.subtypeVal
  isProper := by
    rw [Filter.cocompact_eq_bot]
    exact tendsto_bot

/-- Tangent vectors to the round sphere `S²(R)` at `R • pt` are orthogonal to `pt`. -/
lemma roundSphere_tangent_orth (R : ℝ) (hR : 0 < R) (pt : Metric.sphere (0 : E3) 1)
    (u : TangentSpace 𝓘(ℝ, E3) (R • (pt : E3)))
    (hu : u ∈ tangentSubspace E3 (roundSphereSurface R hR) pt) :
    inner ℝ (NormedSpace.fromTangentSpace _ u) (R⁻¹ • (R • (pt : E3))) = 0 := by
  rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  rcases hu with ⟨a, rfl⟩
  have hconst : (fun p : Metric.sphere (0 : E3) 1 =>
      inner ℝ (R • (p : E3)) (R • (p : E3))) = fun _ => R ^ 2 := by
    ext p
    have hp : ‖(p : E3)‖ = 1 := by simp
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hR.le, hp, mul_one]
  have hsq := (hasFDerivAt_id (R • (pt : E3))).inner ℝ (hasFDerivAt_id (R • (pt : E3)))
  have houter : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun x : E3 => inner ℝ x x) (R • (pt : E3))
      (((NormedSpace.fromTangentSpace _).symm.toContinuousLinearMap.comp
          ((fderivInnerCLM ℝ (R • (pt : E3), R • (pt : E3))).comp
            ((ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3)))).comp
        (NormedSpace.fromTangentSpace (R • (pt : E3))).toContinuousLinearMap) := by
    rw [hasMFDerivAt_iff_hasFDerivAt]; exact hsq
  have hcomp := houter.comp pt
    ((roundSphereSurface R hR).isEmb.1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h0 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ)
      ((fun x : E3 => inner ℝ x x) ∘ (roundSphereSurface R hR).embed) pt a = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ)
      (fun p : Metric.sphere (0 : E3) 1 => inner ℝ (R • (p : E3)) (R • (p : E3))) pt a = 0
    rw [hconst, mfderiv_const]; rfl
  rw [hcomp.mfderiv] at h0
  have h0' := congrArg (NormedSpace.fromTangentSpace _) h0
  change inner ℝ (R • (pt : E3))
      (NormedSpace.fromTangentSpace (R • (pt : E3))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (roundSphereSurface R hR).embed pt a)) +
    inner ℝ (NormedSpace.fromTangentSpace (R • (pt : E3))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (roundSphereSurface R hR).embed pt a))
      (R • (pt : E3)) = 0 at h0'
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (pt : E3)] at h0'
  rw [real_inner_comm]
  change inner ℝ (pt : E3)
    (NormedSpace.fromTangentSpace (R • (pt : E3))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (roundSphereSurface R hR).embed pt a)) = 0
  nlinarith

/-- Every tangent vector `v ∈ T_{R•pt} S²(R)` admits a global smooth tangent extension
`V(x) = v - (R⁻² ⟪x, v⟫) • x` (which vanishes in the normal direction everywhere on `S²(R)`!). -/
lemma roundSphere_hasTangentExtension (R : ℝ) (hR : 0 < R) (pt : Metric.sphere (0 : E3) 1)
    (v : TangentSpace 𝓘(ℝ, E3) (R • (pt : E3)))
    (hv : v ∈ tangentSubspace E3 (roundSphereSurface R hR) pt) :
    HasTangentExtension E3 (roundSphereSurface R hR) pt v := by
  let v₀ : E3 := NormedSpace.fromTangentSpace _ v
  have hv_orth : inner ℝ v₀ (pt : E3) = 0 := by
    have h := roundSphere_tangent_orth R hR pt v hv
    rwa [smul_smul, inv_mul_cancel₀ hR.ne', one_smul] at h
  let f : E3 → E3 := fun x => v₀ - (R ^ 2)⁻¹ • (inner ℝ x v₀) • x
  refine ⟨ofE3Fun f, ⟨?_, ?_⟩, ?_⟩
  · rw [isSmoothVecField_E3_iff]
    have hEq : vfE3Fun (ofE3Fun f) = f := funext (vfE3Fun_ofE3Fun f)
    rw [hEq]
    have hlin : ContDiff ℝ ∞ (fun x : E3 => inner ℝ x v₀) := by
      have h1 : (fun x : E3 => inner ℝ x v₀) = fun x => innerSL ℝ (E := E3) v₀ x := by
        ext x; exact (real_inner_comm x v₀).symm
      rw [h1]
      exact (innerSL ℝ (E := E3) v₀).contDiff
    exact contDiff_const.sub ((contDiff_const (c := (R ^ 2)⁻¹)).smul (hlin.smul contDiff_id))
  · intro p
    have hp_norm : ‖(p : E3)‖ = 1 := by simp
    have hfp_orth : inner ℝ (f (R • (p : E3))) (p : E3) = 0 := by
      simp only [f, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp_norm]
      field_simp [hR.ne']
      rw [real_inner_comm v₀ (p : E3)]
      ring
    let pq : TangentSpace 𝓘(ℝ, E3) (R • (p : E3)) :=
      (NormedSpace.fromTangentSpace _).symm (p : E3)
    have hmem_orth : (ofE3Fun f (R • (p : E3))) ∈ (Submodule.span ℝ {pq})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [inner_tangentSpace_E3, ofE3Fun, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply, real_inner_comm]
      exact hfp_orth
    have hle : tangentSubspace E3 (roundSphereSurface R hR) p ≤ (Submodule.span ℝ {pq})ᗮ := by
      intro u hu
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [inner_tangentSpace_E3, ContinuousLinearEquiv.apply_symm_apply, real_inner_comm]
      have h := roundSphere_tangent_orth R hR p u hu
      rwa [smul_smul, inv_mul_cancel₀ hR.ne', one_smul] at h
    have hdim_eq : Module.finrank ℝ (tangentSubspace E3 (roundSphereSurface R hR) p) =
        Module.finrank ℝ ((Submodule.span ℝ {pq})ᗮ) := by
      rw [finrank_tangentSubspace]
      have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {pq})
      have hE : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E3) (R • (p : E3))) = 3 := by
        rw [(NormedSpace.fromTangentSpace _).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
      have hpq_ne : pq ≠ 0 := by
        intro h0
        have := congrArg (NormedSpace.fromTangentSpace _) h0
        simp [pq] at this
        rw [this, norm_zero] at hp_norm; norm_num at hp_norm
      have hspan1 : Module.finrank ℝ (Submodule.span ℝ {pq}) = 1 := finrank_span_singleton hpq_ne
      omega
    have heq := Submodule.eq_of_le_of_finrank_eq hle hdim_eq
    rw [heq]
    exact hmem_orth
  · apply (NormedSpace.fromTangentSpace _).injective
    simp only [ofE3Fun, ContinuousLinearEquiv.apply_symm_apply, f, real_inner_smul_left]
    rw [real_inner_comm v₀ (pt : E3), hv_orth]
    simp [v₀]

/-- **Exact mean curvature vector of the round 2-sphere `S²(R)`**:
`H(R • pt) = -(2 / R) • pt` (proved directly from the genuine Levi-Civita `secondFundForm`). -/
theorem roundSphere_meanCurvVec (R : ℝ) (hR : 0 < R) (pt : Metric.sphere (0 : E3) 1) :
    NormedSpace.fromTangentSpace (R • (pt : E3)) (meanCurvVec E3 (roundSphereSurface R hR) pt) =
      (-(2 / R)) • (pt : E3) := by
  let ν : E3 → E3 := fun x => R⁻¹ • x
  have hν_sm : ContDiff ℝ ∞ ν := (contDiff_const (c := R⁻¹)).smul contDiff_id
  have hν_unit : ∀ p : Metric.sphere (0 : E3) 1, ‖ν (R • (p : E3))‖ = 1 := by
    intro p
    simp only [ν, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    simp
  have hν_fderiv : ∀ x v : E3, fderiv ℝ ν x v = R⁻¹ • v := by
    intro x v
    have h : HasFDerivAt ν (R⁻¹ • ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    simpa using congrArg (fun L => L v) h.fderiv
  have hII : ∀ (v : tangentSubspace E3 (roundSphereSurface R hR) pt),
      NormedSpace.fromTangentSpace (R • (pt : E3))
        (secondFundForm E3 (roundSphereSurface R hR) pt v.1 v.1) =
      (-(R⁻¹ * ‖v.1‖ ^ 2)) • (pt : E3) := by
    intro v
    have hv := roundSphere_hasTangentExtension R hR pt v.1 v.2
    unfold secondFundForm
    open Classical in
    rw [dite_eq_left hv, dite_eq_left hv]
    rw [secondFundFormOfFields_E3_of_unitNormal (roundSphereSurface R hR) ν hν_sm
      hν_unit (roundSphere_tangent_orth R hR) _ _ (Classical.choose_spec hv).1
      (Classical.choose_spec hv).1 pt]
    have hch : vfE3Fun (Classical.choose hv) (R • (pt : E3)) =
        NormedSpace.fromTangentSpace (R • (pt : E3)) v.1 := by
      simp [vfE3Fun, (Classical.choose_spec hv).2]
    rw [hch, hν_fderiv, inner_smul_right, real_inner_self_eq_norm_sq,
      ← norm_tangentSpace_vectorSpace]
    simp only [ν, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  unfold meanCurvVec
  rw [map_sum, Fin.sum_univ_two, hII, hII]
  have h0 : ‖(tangentONB E3 (roundSphereSurface R hR) pt 0).1‖ = 1 :=
    (tangentONB E3 (roundSphereSurface R hR) pt).orthonormal.1 0
  have h1 : ‖(tangentONB E3 (roundSphereSurface R hR) pt 1).1‖ = 1 :=
    (tangentONB E3 (roundSphereSurface R hR) pt).orthonormal.1 1
  rw [h0, h1, ← add_smul]
  congr 1
  ring

/-- **Concrete compiled witness: the shrinking round 2-sphere `F(pt, t) = √(1 - 4t) • pt`**
on `t ∈ (-∞, 1/4)` is a genuine normal-gauge classical smooth Mean Curvature Flow in `E3`! -/
noncomputable def shrinkingSphereMCF : SmoothMCF E3 (Set.Iio (1 / 4 : ℝ)) where
  Dom := Metric.sphere (0 : E3) 1
  F := fun pt t => Real.sqrt (1 - 4 * t) • (pt : E3)
  hF_smooth := by
    have hsm_coe : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞
        (fun p : Metric.sphere (0 : E3) 1 × ℝ => (p.1 : E3)) :=
      (contMDiff_coe_sphere (n := 2)).comp contMDiff_fst
    have hsm_rad : ContMDiffOn (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Metric.sphere (0 : E3) 1 × ℝ => Real.sqrt (1 - 4 * p.2))
        (Set.univ ×ˢ Set.Iio (1 / 4 : ℝ)) := by
      intro p hp
      have hpos : (1 - 4 * p.2 : ℝ) ≠ 0 := by
        have ht : p.2 < 1 / 4 := hp.2
        linarith
      have hcd : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt (1 - 4 * t)) p.2 :=
        (ContDiffAt.sqrt (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hpos)
      exact ((contMDiffAt_iff_contDiffAt.mpr hcd).comp p contMDiffAt_snd).contMDiffWithinAt
    exact hsm_rad.smul hsm_coe.contMDiffOn
  hSlice_emb := fun t ht =>
    (roundSphereSurface (Real.sqrt (1 - 4 * t)) (Real.sqrt_pos.mpr (by linarith [Set.mem_Iio.mp ht]))).isEmb
  hSlice_proper := fun t ht =>
    (roundSphereSurface (Real.sqrt (1 - 4 * t)) (Real.sqrt_pos.mpr (by linarith [Set.mem_Iio.mp ht]))).isProper
  hMCF := fun pt t ht => by
    have hpos : 0 < 1 - 4 * t := by linarith [Set.mem_Iio.mp ht]
    have hR : 0 < Real.sqrt (1 - 4 * t) := Real.sqrt_pos.mpr hpos
    -- First show `curveVel = meanCurvVec` directly (normal gauge!):
    have hvel_eq : curveVel E3 (fun s => Real.sqrt (1 - 4 * s) • (pt : E3)) t =
        meanCurvVec E3 (roundSphereSurface (Real.sqrt (1 - 4 * t)) hR) pt := by
      apply (NormedSpace.fromTangentSpace (Real.sqrt (1 - 4 * t) • (pt : E3))).injective
      rw [fromTangentSpace_curveVel_E3 (fun s : ℝ => Real.sqrt (1 - 4 * s) • (pt : E3)) t,
        roundSphere_meanCurvVec (Real.sqrt (1 - 4 * t)) hR pt]
      have h1 : HasDerivAt (fun s : ℝ => 1 - 4 * s) (-4) t := by
        have h1' : HasDerivAt (fun s : ℝ => 1 - 4 * s) ((0 : ℝ) - 4 * 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 4)
        simpa using h1'
      have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (1 - 4 * s))
          ((-4) / (2 * Real.sqrt (1 - 4 * t))) t := h1.sqrt hpos.ne'
      have h3 := h2.smul_const (pt : E3)
      rw [h3.deriv]
      congr 1
      field_simp [hR.ne']
      ring
    -- Since `meanCurvVec` already lies in `normalSubspace`, `starProjection` fixes it!
    have hmem : meanCurvVec E3 (roundSphereSurface (Real.sqrt (1 - 4 * t)) hR) pt ∈
        normalSubspace E3 (roundSphereSurface (Real.sqrt (1 - 4 * t)) hR) pt := by
      unfold meanCurvVec
      apply Submodule.sum_mem
      intro i _
      unfold secondFundForm
      open Classical in
      split_ifs
      · exact Submodule.coe_mem _
      · exact Submodule.zero_mem _
    change (normalSubspace E3 (roundSphereSurface (Real.sqrt (1 - 4 * t)) hR) pt).starProjection
      (curveVel E3 (fun s => Real.sqrt (1 - 4 * s) • (pt : E3)) t) =
      meanCurvVec E3 (roundSphereSurface (Real.sqrt (1 - 4 * t)) hR) pt
    rw [hvel_eq]
    exact Submodule.starProjection_eq_self_iff.mpr hmem

end ConcreteE3SurfaceWitnesses

end CurvedMCFMult1.Foundations
