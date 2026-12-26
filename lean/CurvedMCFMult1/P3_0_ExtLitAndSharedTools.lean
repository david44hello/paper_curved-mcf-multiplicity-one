module

public import CurvedMCFMult1.P2_0_ExternalLitAndPart1Wiring
public import CurvedMCFMult1.P2_1_Thm34SepEvol
public import CurvedMCFMult1.P2_2_Sec4SmoothedRlocAndDistVisc
public import CurvedMCFMult1.P2_3_Sec5OverlapAndIntegral
public import CurvedMCFMult1.P2_4_Sec6CutoffAndDrop
public import CurvedMCFMult1.P2_5_Sec6DyadicAndShellSums
public import CurvedMCFMult1.P2_6_Thm11MainLogAndCor612
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Part 3.0 — Cited External-Literature Interfaces & Shared Section 7 Tools

Strictly cited external-literature (`C`-class) interfaces for Section 7 of the paper
(*Compactness, Multiplicity One, Singular Set Structure, and Tangent Flow Uniqueness*),
directly over `CurvedMCFMult1.Foundations` (`F1`–`F5`), `CurvedMCFMult1.Part1` (`P1_0`–`P1_5`, including
`lem71_empty_ball`, `lem71_finite_propagation`, `lem71_compact_slab`, `lem71_dust_extinction`),
and `CurvedMCFMult1.Part2` (`P2_0`–`P2_6`, including `thm11_main_log_verbatim`,
`thm11_explicit_constant_continuous_mono`, and `cor612_thm11_parabolic_rescaling_invariance`):

1. **`BK24Lem217ConnectedShrinker`** (`[Bre16]`, `[CHHW22, Thm. 3.11]`, `[BK24, Lem. 2.17]`):
   connectedness of smooth properly embedded multiplicity-one self-shrinkers of finite genus
   and finite entropy in `ℝ³`.
2. **`BK24Lem218MinimalSurfaceBlowdown`** (`[BK24, Lem. 2.18]`):
   every non-planar complete properly embedded finite-total-curvature minimal surface in `ℝ³`
   blows down to a flat plane of integer multiplicity `k ≥ 2`.
3. **`CHH22EntropyGapAndWhiteGap`** (`[Whi05]`, `[SW20]`, `[Whi21]`, `[BW17, Cor. 1.2]`,
   `[CHH22, Cor. 1.4]`): White's density gap `ε_White > 0` at singular points and the
   Choi–Haslhofer–Hershkovits universal entropy gap `δ₀ > 0` above `λ₁ = √(2π/e)` characterizing
   `S_ng = {X ∈ M_{(0, T)} | Θ_g(M, X) ≥ λ₁ + δ₀}`.
4. **`HW23Thm15QuantitativeAvoidance`** (`[HW23, Thm. 15]`):
   quantitative curved avoidance `dist_g(Σ_t, M_t) ≥ exp(-2 K₀ (t - t₁)) δ₁` on `[t₁, T)` for
   any compact smooth classical MCF `Σ` disjoint from a weak set flow `M` at `t₁`.
5. **`Statement_Thm15_Part2_Lojasiewicz`** & **`Goe26Thm14Uniqueness`** (`[Goe26, Thm. 1.4(1)–(3)]`,
   `doi:10.5281/zenodo.25612353`, Dec. 2026): unconditional tangent-flow uniqueness (`Part 1`),
   backward parabolic-cone smoothness + growing-aperture graphicality + polynomial Łojasiewicz
   decay (`Part 2`), and two-sided compact-shrinker isolation (`Part 3`).

Zero the paper proof steps are bundled into these external interfaces; all own-paper
arguments of `§7.1–§7.5` are proved explicitly in `P1_5` and `P3_1`–`P3_4`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part3

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 CurvedMCFMult1.Part2 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Cited External-Literature Constants & Interfaces (`C`-Class Only) -/

/-- Round-cylinder entropy `λ₁ := √(2π / e)` (Colding–Minicozzi / Bernstein–Wang `[BW17]`). -/
noncomputable def cylinderEntropy : ℝ :=
  Real.sqrt (2 * Real.pi / Real.exp 1)

lemma cylinderEntropy_pos : 0 < cylinderEntropy := by
  unfold cylinderEntropy
  exact Real.sqrt_pos.mpr (div_pos (by positivity) (Real.exp_pos 1))

/-- **Cited External Result (`[Bre16]`, `[CHHW22, Thm. 3.11]`, `[BK24, Lem. 2.17]`):**
Every nonempty smooth properly embedded multiplicity-one self-shrinker in `ℝ³` of finite genus
and finite entropy is connected. -/
structure BK24Lem217ConnectedShrinker where
  connected_of_finite_genus :
    ∀ S : EmbeddedSurface E3, IsSelfShrinker S →
      (S.carrier).Nonempty → surfaceGenus E3 S < ⊤ → ConnectedSpace S.Dom

/-- **Cited External Result (`[BK24, Lem. 2.18]`):**
Any non-planar complete properly embedded finite-total-curvature minimal surface `Σ ⊂ ℝ³`
with `Σ ≠ ∅` blows down along `μ_j ↓ 0` to an affine plane `P` of integer multiplicity `k ≥ 2`;
if `Σ × ℝ` is a blow-up limit of `μ`, diagonal extraction realizes `k · (ℋ² ⌞ P)` as a
blow-up limit of `μ` on `ℝ³ × ℝ`. -/
structure BK24Lem218MinimalSurfaceBlowdown
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (T : ℝ) (μ : ℝ → Measure N) where
  blowdown_mult_ge2 :
    ∀ (δ₀ : ℝ) (Surf : EmbeddedSurface E3) (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ),
      0 < δ₀ →
      (∃ K : Set N, IsCompact K ∧ ∀ i, x_seq i ∈ K) →
      (∀ i, t_seq i ∈ Set.Icc δ₀ T) →
      (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ →
        ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t_seq i + s / (lam_seq i) ^ 2 ∈ Set.Ico 0 T) →
      IsMinimalSurfaceE3 Surf → (Surf.carrier).Nonempty →
      IsBlowUpLimit μ G.r₀ Set.univ (fun _ => (hausdorff2 E3).restrict Surf.carrier)
        x_seq t_seq lam_seq →
      ¬ IsAffinePlane Surf.carrier →
      ∃ (k : ℕ) (P : Set E3) (x' : ℕ → N) (t' lam' : ℕ → ℝ),
        2 ≤ k ∧ IsAffinePlane P ∧
        (∃ K' : Set N, IsCompact K' ∧ ∀ i, x' i ∈ K') ∧
        (∀ i, t' i ∈ Set.Icc δ₀ T) ∧
        (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ →
          ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t' i + s / (lam' i) ^ 2 ∈ Set.Ico 0 T) ∧
        IsBlowUpLimit μ G.r₀ Set.univ (fun _ => (k : ℝ≥0∞) • (hausdorff2 E3).restrict P)
          x' t' lam' ∧
        -- A multiplicity-`k` (`k ≥ 2`) plane cannot equal a unit-density restriction `ℋ² ⌞ S`
        ∀ S : Set E3, (k : ℝ≥0∞) • (hausdorff2 E3).restrict P ≠ (hausdorff2 E3).restrict S

/-- **Cited External Result (`[Whi05]`, `[SW20]`, `[Whi21]`, `[BW17, Cor. 1.2]`, `[CHH22, Cor. 1.4]`):**
Universal density gaps:
1. White's local regularity density gap `ε_White > 0`: every interior singular point satisfies
   `Θ_g(μ, p) ≥ 1 + ε_White`.
2. Choi–Haslhofer–Hershkovits & Bernstein–Wang entropy gap `δ₀ > 0`: a spacetime point in
   `N × (0, T)` belongs to `S_ng` iff `Θ_g(μ, p) ≥ λ₁ + δ₀`. -/
structure CHH22EntropyGapAndWhiteGap
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) where
  ε_White : ℝ
  hε_White_pos : 0 < ε_White
  δ_CHH : ℝ
  hδ_CHH_pos : 0 < δ_CHH
  white_gap_on_sing :
    ∀ p ∈ interiorSingSet T M,
      ENNReal.ofReal (1 + ε_White) ≤ gaussianDensity N C_cut (G.K 0) G.r₀ μ p.1 p.2
  chh_gap_iff_Sng :
    ∀ p : N × Set.Ioo (0 : ℝ) T,
      (p.1, p.2.1) ∈ nongenericSingSet G.r₀ T M μ ↔
        ENNReal.ofReal (cylinderEntropy + δ_CHH) ≤
          gaussianDensity N C_cut (G.K 0) G.r₀ μ p.1 p.2.1

/-- **Cited External Result (`[HW23, Thm. 15]` — Quantitative Curved Avoidance):**
Directly on `F1`'s `BoundedGeometry3Data N`, `F2`'s `SmoothMCF`, and `F3`'s `IsWeakSetFlow`:
if a compact smooth classical MCF `Σ` on `[t₁, T]` is initially at geodesic distance `≥ δ₁ > 0`
from a weak set flow `M` on `[0, T)`, then `dist_g(x, y) ≥ exp(-2 K₀ (t - t₁)) δ₁` for every
`t ∈ [t₁, T)`, `x ∈ Σ_t`, and `y ∈ M_t`. -/
structure HW23Thm15QuantitativeAvoidance
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) (T : ℝ) (M : Set (N × ℝ)) where
  hw23_thm15 :
    ∀ (t₁ δ₁ : ℝ), 0 ≤ t₁ → t₁ < T → 0 < δ₁ →
      ∀ (SigFlow : SmoothMCF N (Set.Icc t₁ T)), CompactSpace SigFlow.Dom →
        (∀ x ∈ flowSlice N SigFlow.trace t₁, ∀ y ∈ flowSlice N M t₁, δ₁ ≤ dist x y) →
        ∀ t ∈ Set.Ico t₁ T, ∀ x ∈ flowSlice N SigFlow.trace t, ∀ y ∈ flowSlice N M t,
          Real.exp (-2 * G.K 0 * (t - t₁)) * δ₁ ≤ dist x y

/-! ## 2. Explicit Statement of Printed Theorem 1.5(2) (`[Goe26, Thm. 1.4(2)]`) — Completing 15/15 Clauses -/

/-- **Printed Theorem 1.5(2) (`thm:uniqueness`, Part (2)) — Backward Parabolic-Cone Smoothness,
Growing-Aperture Graphicality, and Polynomial Łojasiewicz Decay:**
For every singular point `(x₀, t₀) ∈ cl(M)` (`t₀ ∈ (0, T]`, `Θ_g > 1`) with unique backward
tangent shrinker `S ⊂ ℝ³` in fixed orthonormal frame `ι₀ : E3 ≃ₗᵢ[ℝ] T_{x₀} N`, there exist
`τ_* > 0`, `R_* ≥ 1`, `C > 0`, and Łojasiewicz exponent `γ > 0` such that on the growing-aperture
backward parabolic cone `B_g(x₀, R_* √(t₀ - t))` (`t ∈ [t₀ - τ_*, t₀)`), the rescaled normal-coordinate
slices `M̃_τ := e^{τ/2} ι₀⁻¹(exp_{x₀}⁻¹(M_{t₀ - e^{-τ}}))` (`τ = -log(t₀ - t) ≥ -log τ_*`)
are smooth normal graphs over `S ∩ B(0, R_*(τ))` with growing aperture `R_*(τ) → ∞` and
polynomial decay `‖u(·, τ)‖_{C^0} ≤ C (1 + τ)^{-γ}`! -/
def Statement_Thm15_Part2_Lojasiewicz
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N) : Prop :=
  0 < T →
  CompactSpace M₀.Dom →
  IsBoundedAlmostRegularFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M →
  IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M μ →
  flowSlice N M 0 = M₀.carrier →
  ∀ (x₀ : N) (t₀ : ℝ), (x₀, t₀) ∈ closure M → t₀ ∈ Set.Ioc 0 T →
    gaussianDensity N C_cut (G.K 0) G.r₀ μ x₀ t₀ > 1 →
    ∀ (ι₀ : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) x₀) (S : EmbeddedSurface E3),
      IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S →
      ∃ (τ₀ C_loj γ_loj : ℝ) (R_ap : ℝ → ℝ)
        (V_graph : ℝ → ∀ q : S.Dom, TangentSpace 𝓘(ℝ, E3) (S.embed q)),
        0 < C_loj ∧ 0 < γ_loj ∧
        Filter.Tendsto R_ap atTop atTop ∧
        (∀ τ ≥ τ₀, t₀ - Real.exp (-τ) ∈ Set.Ico 0 T) ∧
        (∀ τ ≥ τ₀, ∀ q : S.Dom, V_graph τ q ∈ normalSubspace E3 S q) ∧
        (∀ τ ≥ τ₀, ∀ q : S.Dom, ‖S.embed q‖ ≤ R_ap τ →
          ‖V_graph τ q‖ ≤ C_loj * (1 + max τ 0) ^ (-γ_loj)) ∧
        (∀ τ ≥ τ₀,
          {y : E3 | ‖y‖ < R_ap τ ∧
            ∃ x ∈ flowSlice N M (t₀ - Real.exp (-τ)),
              dist x₀ x < G.r₀ ∧
              y = Real.exp (τ / 2) • ι₀.symm (riemLog N x₀ G.r₀ x)} =
          {y : E3 | ‖y‖ < R_ap τ ∧
            ∃ q : S.Dom, y = S.embed q + NormedSpace.fromTangentSpace (S.embed q) (V_graph τ q)})

/-- **Cited External Result (`[Goe26, Thm. 1.4(1)–(3)]`, `doi:10.5281/zenodo.25612353`, Dec. 2026):**
Takes the 5 explicit hypotheses verified in Section 7.5 of the paper (ambient bounded geometry,
unit-regular weak set Brakke flow on `[0, T]` with terminal closure avoidance & full-measure
regular times, uniform local quadratic area-ratio bound `≤ 4π e^{1/4} A ρ²`, smooth mult-1
interior shrinker tangents from `Thm 1.3(1)`, and bounded-geometry separated-end shrinker tangents
from `Thm 1.3(3)`) and returns all three assertions of Theorem `1.5` (`(1)` unique backward tangent
shrinker in fixed frame `ι₀`, `(2)` growing-aperture graphicality & polynomial Łojasiewicz decay,
`(3)` two-sided spacetime isolation for compact tangent shrinkers). -/
structure Goe26Thm14Uniqueness
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T A_area : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) where
  goe26_thm14 :
    -- Hypothesis (1): Ambient bounded geometry
    (G.K 0 * G.r₀ ^ 2 ≤ 1 / 100 ∧ 0 < G.r₀) →
    -- Hypothesis (2): Unit-regular weak set Brakke flow with full-measure regular times,
    -- compact finite time-slabs, and closed-endpoint avoidance at `t = T`
    (IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M μ ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ico 0 T)), t ∈ regularTimes N (Set.Ico 0 T) M) ∧
      (∀ T' ∈ Set.Ico 0 T, IsCompact (M ∩ (Set.univ ×ˢ Set.Icc 0 T'))) ∧
      (∀ (t₁ δ₁ : ℝ), 0 ≤ t₁ → t₁ < T → 0 < δ₁ →
        ∀ (SigFlow : SmoothMCF N (Set.Icc t₁ T)), CompactSpace SigFlow.Dom →
          (∀ x ∈ flowSlice N SigFlow.trace T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Set.Ico t₁ T,
            T - η < t → ∃ x' ∈ flowSlice N SigFlow.trace t, dist x' x < ε) →
          (∀ x ∈ flowSlice N SigFlow.trace t₁, ∀ y ∈ flowSlice N M t₁, δ₁ ≤ dist x y) →
          ∀ y : N, (y, T) ∈ closure (M ∩ (Set.univ ×ˢ Set.Ico t₁ T)) →
          ∀ x ∈ flowSlice N SigFlow.trace T, Real.exp (-2 * G.K 0 * (T - t₁)) * δ₁ ≤ dist x y)) →
    -- Hypothesis (3): Uniform local quadratic area-ratio bound on `[0, T)`
    (∀ (x : N) (t ρ : ℝ), t ∈ Set.Ico 0 T → 0 < ρ → ρ ≤ G.r₀ / 2 →
      (μ t (Metric.ball x ρ)).toReal ≤ 4 * Real.pi * Real.exp (1 / 4) * A_area * ρ ^ 2) →
    -- Hypothesis (4): Multiplicity-one blow-ups at interior/terminal points (`Thm 1.3(1)`)
    (∀ (δ₀ : ℝ) (I_inf : Set ℝ) (ν : ℝ → Measure E3) (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ),
      0 < δ₀ → IsOpen I_inf →
      (∃ K : Set N, IsCompact K ∧ ∀ i, x_seq i ∈ K) →
      (∀ i, t_seq i ∈ Set.Icc δ₀ T) →
      (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
        ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t_seq i + s / (lam_seq i) ^ 2 ∈ Set.Ico 0 T) →
      IsBlowUpLimit μ G.r₀ I_inf ν x_seq t_seq lam_seq →
      ∃ M_inf : Set (E3 × ℝ),
        IsAlmostRegularFlow E3 C_cut 0 1 I_inf M_inf ∧
        ∀ᵐ s ∂(volume.restrict I_inf), ν s = (hausdorff2 E3).restrict (flowSlice E3 M_inf s)) →
    -- Hypothesis (5): Bounded-geometry separated-end tangent shrinkers at `(x₀, t₀)` (`Thm 1.3(3)`)
    (∀ (x₀ : N) (t₀ : ℝ), (x₀, t₀) ∈ closure M → t₀ ∈ Set.Ioc 0 T →
      ∀ (ι₀ : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) x₀) (S : EmbeddedSurface E3),
        IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S →
        ConnectedSpace S.Dom ∧
        surfaceGenus E3 S ≤ flowGenus N (Set.Ico 0 T) M ∧
        HasBoundedShrinkerGeometry S ∧
        HasFiniteSeparatedEnds S) →
    -- Conclusions (1), (2), (3) of `[Goe26, Thm. 1.4]`
    ∀ (x₀ : N) (t₀ : ℝ), (x₀, t₀) ∈ closure M → t₀ ∈ Set.Ioc 0 T →
      gaussianDensity N C_cut (G.K 0) G.r₀ μ x₀ t₀ > 1 →
      ∀ (ι₀ : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) x₀),
        -- (1) Unique backward tangent shrinker carrier in fixed frame `ι₀`
        (∃ S : EmbeddedSurface E3, IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S ∧
          ∀ S' : EmbeddedSurface E3, IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S' →
            S'.carrier = S.carrier) ∧
        -- (2) Growing-aperture graphicality & polynomial Łojasiewicz decay
        (∀ S : EmbeddedSurface E3, IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S →
          ∃ (τ₀ C_loj γ_loj : ℝ) (R_ap : ℝ → ℝ)
            (V_graph : ℝ → ∀ q : S.Dom, TangentSpace 𝓘(ℝ, E3) (S.embed q)),
            0 < C_loj ∧ 0 < γ_loj ∧
            Filter.Tendsto R_ap atTop atTop ∧
            (∀ τ ≥ τ₀, t₀ - Real.exp (-τ) ∈ Set.Ico 0 T) ∧
            (∀ τ ≥ τ₀, ∀ q : S.Dom, V_graph τ q ∈ normalSubspace E3 S q) ∧
            (∀ τ ≥ τ₀, ∀ q : S.Dom, ‖S.embed q‖ ≤ R_ap τ →
              ‖V_graph τ q‖ ≤ C_loj * (1 + max τ 0) ^ (-γ_loj)) ∧
            (∀ τ ≥ τ₀,
              {y : E3 | ‖y‖ < R_ap τ ∧
                ∃ x ∈ flowSlice N M (t₀ - Real.exp (-τ)),
                  dist x₀ x < G.r₀ ∧
                  y = Real.exp (τ / 2) • ι₀.symm (riemLog N x₀ G.r₀ x)} =
              {y : E3 | ‖y‖ < R_ap τ ∧
                ∃ q : S.Dom, y = S.embed q + NormedSpace.fromTangentSpace (S.embed q) (V_graph τ q)})) ∧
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

/-! ## 3. Shared Measure-Theoretic Helpers for `§7.2`–`§7.4` -/

/-- Extended-real inverse-square `r⁻¹ ^ 2` taking value `⊤` whenever `r ≤ 0` (eliminating
`0⁻¹ = 0` so finite `lintegral` genuinely proves `0 < r` a.e.!). -/
def rInvSqENN (r : ℝ) : ℝ≥0∞ :=
  if r ≤ 0 then ⊤ else ENNReal.ofReal (r⁻¹ ^ 2)

lemma ofReal_inv_sq_le_rInvSqENN (r : ℝ) :
    ENNReal.ofReal (r⁻¹ ^ 2) ≤ rInvSqENN r := by
  unfold rInvSqENN
  split_ifs
  · exact le_top
  · exact le_rfl

lemma rInvSqENN_eq_ofReal_of_pos {r : ℝ} (hr : 0 < r) :
    rInvSqENN r = ENNReal.ofReal (r⁻¹ ^ 2) := by
  unfold rInvSqENN
  rw [ite_eq_right (not_le.mpr hr)]

/-- Shifting an `ℝ≥0∞`-valued sequence by `k` preserves `Filter.liminf · atTop`. -/
lemma liminf_shift_nat (u : ℕ → ℝ≥0∞) (k : ℕ) :
    Filter.liminf u atTop = Filter.liminf (fun n => u (n + k)) atTop := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  congr 1; ext a
  simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
  refine ⟨fun ⟨N, hN⟩ => ⟨N, fun n hn => hN (n + k) (le_trans hn (Nat.le_add_right n k))⟩,
    fun ⟨N, hN⟩ => ⟨N + k, fun n hn => ?_⟩⟩
  have h := hN (n - k) (Nat.le_sub_of_add_le hn)
  rwa [Nat.sub_add_cancel (le_trans (Nat.le_add_left k N) hn)] at h

end CurvedMCFMult1.Part3

end
