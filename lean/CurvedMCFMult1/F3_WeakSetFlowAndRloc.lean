module

public import CurvedMCFMult1.F2_EmbeddedSurfaceAndMCF
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Foundation F3 — Genuine Weak Set Flows, Capped Local Scale `r_loc`, Separation `s`, and Smoothed Scale `r̃_loc`

Genuine Mathlib `v4.37.1` formalization of Definitions `2.1`, `3.1`, and equation `(4.1)` of
the paper, with ZERO stand-ins and ZERO axiomatized barrier fields:
1. **Weak Set Flow (`IsWeakSetFlow`)**: Ilmanen's exact definition—relatively closed
   `M ⊆ N × I` avoiding EVERY compact classical smooth Mean Curvature Flow `SmoothMCF`.
2. **Regular & singular sets (`weakFlowReg`, `weakFlowSing`)**: genuine local smooth MCF
   characterization.
3. **Capped local regularity scale (`rLoc`)**: verbatim Definition `2.1` of the paper
   (compact time window, disjoint from `M_sing`, `|A_g|_g ≤ 10⁻² r⁻¹`, connected slices
   `B_g(x, r) ∩ M_{t'}`, capped at `r₀`).
4. **Curved separation function (`sepFun`) & good points (`IsGoodPoint`)**: verbatim
   Definition `3.1` of the paper (infimum disconnection radius, regular closure, and
   transverse geodesic-sphere intersection).
5. **Curved smoothed local scale (`rLocSmooth`)**: verbatim equation `(4.1)` of the paper
   using Mathlib's 2-dimensional Hausdorff measure `μH 2`.
6. **Concrete compiled witnesses in `E3`**: empty weak set flow (`emptyFlow_isWeakSetFlow`,
   `rLoc_emptyFlow`) and static flat plane (`flatPlane_all_regular`, `flatPlane_sepFun_eq_top`).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Foundations

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

section WeakSetFlowAndRloc

variable (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
  [IsManifold 𝓘(ℝ, E3) ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N]

/-- Time-slice `M_t := {x ∈ N | (x, t) ∈ M}` of a spacetime subset `M ⊆ N × ℝ`. -/
def flowSlice (M : Set (N × ℝ)) (t : ℝ) : Set N :=
  {x : N | (x, t) ∈ M}

/-- **Ilmanen's Weak Set Flow in `(N^3, g)`** (genuine definition, zero axiomatized barriers):
`M ⊆ N × I` is relatively closed in `N × I` and avoids EVERY compact smooth classical
Mean Curvature Flow `flow : SmoothMCF N [a, b]` (`[a, b] ⊆ I`). -/
def IsWeakSetFlow (I : Set ℝ) (M : Set (N × ℝ)) : Prop :=
  (∀ p ∈ M, p.2 ∈ I) ∧
  IsClosed {p : N × I | (p.1, p.2.1) ∈ M} ∧
  (∀ (a b : ℝ) (hab : a ≤ b), Set.Icc a b ⊆ I →
    ∀ (flow : SmoothMCF N (Set.Icc a b)), CompactSpace flow.Dom →
      Disjoint (flowSlice N M a) (flow.slice a (Set.left_mem_Icc.mpr hab)).carrier →
      ∀ (t : ℝ) (ht : t ∈ Set.Icc a b),
        Disjoint (flowSlice N M t) (flow.slice t ht).carrier)

/-- Spacetime point `(x, t) ∈ M` is **regular** iff `t ∈ I`, `(x, t) ∈ M`, and `M` coincides
locally in `N × I` with the trace of a single smooth embedded classical Mean Curvature Flow. -/
def IsRegularPoint (I : Set ℝ) (M : Set (N × ℝ)) (x : N) (t : ℝ) : Prop :=
  (x, t) ∈ M ∧ t ∈ I ∧
  ∃ (U : Set N) (J : Set ℝ),
    IsOpen U ∧ x ∈ U ∧ IsOpen J ∧ t ∈ J ∧
    ∃ flow : SmoothMCF N (J ∩ I),
      M ∩ (U ×ˢ (J ∩ I)) = flow.trace ∩ (U ×ˢ (J ∩ I))

/-- Regular spacetime part `M_reg ⊆ M`. -/
def weakFlowReg (I : Set ℝ) (M : Set (N × ℝ)) : Set (N × ℝ) :=
  {p : N × ℝ | IsRegularPoint N I M p.1 p.2}

/-- Singular spacetime part `M_sing := M \ M_reg`. -/
def weakFlowSing (I : Set ℝ) (M : Set (N × ℝ)) : Set (N × ℝ) :=
  M \ weakFlowReg N I M

/-- Regular part of a time-slice `M_{reg, t} := {x ∈ N | (x, t) ∈ M_reg}`. -/
def weakFlowRegSlice (I : Set ℝ) (M : Set (N × ℝ)) (t : ℝ) : Set N :=
  flowSlice N (weakFlowReg N I M) t

/-- Regular-time set `T_reg ⊆ I`: times `t ∈ I` where `M_t = M_{reg, t}` is a smooth
properly embedded boundaryless surface in `(N^3, g)`. -/
def regularTimes (I : Set ℝ) (M : Set (N × ℝ)) : Set ℝ :=
  {t ∈ I | flowSlice N M t = weakFlowRegSlice N I M t ∧
    ∃ S : EmbeddedSurface N, S.carrier = flowSlice N M t}

/-- Second fundamental form norm `|A_{M_{reg, t}}(x)|_g` at a regular spacetime point
(evaluated on a local smooth MCF witness; `0` outside `M_reg`). -/
noncomputable def flowSecFundNorm (I : Set ℝ) (M : Set (N × ℝ)) (x : N) (t : ℝ) : ℝ :=
  open Classical in
  if h : IsRegularPoint N I M x t then
    let hU := Classical.choose_spec h.2.2
    let hJ := Classical.choose_spec hU
    let flow := Classical.choose hJ.2.2.2.2
    secondFundFormNormAt N (flow.slice t ⟨hJ.2.2.2.1, h.2.1⟩) x
  else 0

/-- Admissibility predicate for radius `r ∈ (0, r₀]` in Definition `2.1` of the paper. -/
def IsAdmissibleRlocRadius (I : Set ℝ) (M : Set (N × ℝ)) (r₀ : ℝ)
    (x : N) (t r : ℝ) : Prop :=
  0 < r ∧ r ≤ r₀ ∧
  IsCompact (Set.Icc (t - r ^ 2) (t + r ^ 2) ∩ I) ∧
  Disjoint (parabolicCyl x t r) (weakFlowSing N I M) ∧
  (∀ t' ∈ Set.Icc (t - r ^ 2) (t + r ^ 2) ∩ I,
    (∀ y ∈ Metric.ball x r ∩ flowSlice N M t',
      flowSecFundNorm N I M y t' ≤ (1 / 100 : ℝ) * r⁻¹) ∧
    IsPreconnected (Metric.ball x r ∩ flowSlice N M t'))

/-- **Capped local regularity scale `r_loc(x, t) ∈ [0, r₀]`** (Definition `2.1` of the paper,
verbatim): `0` on `M_sing`, otherwise the supremum of all admissible radii `r ∈ (0, r₀]`. -/
noncomputable def rLoc (I : Set ℝ) (M : Set (N × ℝ)) (r₀ : ℝ) (x : N) (t : ℝ) : ℝ :=
  open Classical in
  if (x, t) ∈ weakFlowSing N I M then 0
  else sSup ({0} ∪ {r : ℝ | IsAdmissibleRlocRadius N I M r₀ x t r})

/-- **Curved separation function `s(x, t) ∈ [0, ∞]`** (Definition `3.1` of the paper,
verbatim): infimum over `r > 0` such that `M_t ∩ B_g(x, r)` is disconnected. -/
noncomputable def sepFun (M : Set (N × ℝ)) (x : N) (t : ℝ) : ℝ≥0∞ :=
  sInf {R : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧ R = ENNReal.ofReal r ∧
    ¬ IsPreconnected (flowSlice N M t ∩ Metric.ball x r)}

/-- Transversality of the geodesic sphere `S_g(x, r')` with a regular slice `M_{reg, t}` at `y`:
the radial differential `d(dist x ·)_y` does not vanish identically on `T_y M_t`. -/
def IsTransverseToSphere (I : Set ℝ) (M : Set (N × ℝ)) (x y : N) (t : ℝ) : Prop :=
  ∃ (U : Set N) (J : Set ℝ) (flow : SmoothMCF N (J ∩ I)) (ht : t ∈ J ∩ I) (q : flow.Dom),
    IsOpen U ∧ y ∈ U ∧ IsOpen J ∧
    M ∩ (U ×ˢ (J ∩ I)) = flow.trace ∩ (U ×ˢ (J ∩ I)) ∧
    flow.F q t = y ∧
    ∃ v ∈ tangentSubspace N (flow.slice t ht) q,
      scalarDiff N (fun z => dist x z) y v ≠ 0

/-- **Good points `M_good ⊆ M`** (Definition `3.1` of the paper, verbatim):
(1) `0 < r := s(x, t) < r₀`, (2) `closure (M_t ∩ B_g(x, r)) ⊆ M_{reg, t}`, and
(3) every geodesic sphere `S_g(x, r')` (`0 < r' ≤ r`) intersects `M_{reg, t}` transversely
at every point of `closure (M_t ∩ B_g(x, r))`. -/
def IsGoodPoint (I : Set ℝ) (M : Set (N × ℝ)) (r₀ : ℝ) (x : N) (t : ℝ) : Prop :=
  (x, t) ∈ M ∧
  0 < sepFun N M x t ∧ sepFun N M x t < ENNReal.ofReal r₀ ∧
  let r := (sepFun N M x t).toReal
  closure (flowSlice N M t ∩ Metric.ball x r) ⊆ weakFlowRegSlice N I M t ∧
  (∀ r' : ℝ, 0 < r' → r' ≤ r →
    ∀ y ∈ closure (flowSlice N M t ∩ Metric.ball x r),
      dist x y = r' → IsTransverseToSphere N I M x y t)

/-- **Curved smoothed local scale `r̃_loc(x, t)`** (equation `(4.1)` of the paper,
verbatim) with cutoff `ψ_sm : ℝ → ℝ` and universal smoothing scale `ζ ∈ (0, 10⁻⁴)`. -/
noncomputable def rLocSmooth [MeasurableSpace N] [BorelSpace N]
    (I : Set ℝ) (M : Set (N × ℝ)) (r₀ : ℝ) (ψ_sm : ℝ → ℝ) (ζ : ℝ) (x : N) (t : ℝ) : ℝ :=
  let μ2 : Measure N := MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
  let num : ℝ := ∫ t' in I,
    ∫ x' in weakFlowRegSlice N I M t',
      rLoc N I M r₀ x' t' *
        ψ_sm ((dist x x') ^ 2 / (ζ * (rLoc N I M r₀ x' t') ^ 2)) *
        ψ_sm (|t - t'| / (ζ * (rLoc N I M r₀ x' t') ^ 2)) ∂μ2
  let den : ℝ := ∫ t' in I,
    ∫ x' in weakFlowRegSlice N I M t',
      ψ_sm ((dist x x') ^ 2 / (ζ * (rLoc N I M r₀ x' t') ^ 2)) *
        ψ_sm (|t - t'| / (ζ * (rLoc N I M r₀ x' t') ^ 2)) ∂μ2
  num / den

end WeakSetFlowAndRloc

/-! ## Concrete Compiled Witnesses in `E3` -/

section ConcreteF3Witnesses

/-- Concrete witness 1: The empty flow `∅ ⊂ E3 × ℝ` is a genuine `IsWeakSetFlow`
(avoiding every compact smooth MCF!). -/
theorem emptyFlow_isWeakSetFlow : IsWeakSetFlow E3 Set.univ (∅ : Set (E3 × ℝ)) := by
  refine ⟨fun _ h => h.elim, ?_, ?_⟩
  · convert isClosed_empty
  · intro a b hab _ flow _ _ t ht
    simp [flowSlice]

/-- On the empty flow `∅`, `M_sing = ∅` and `r_loc(x, t) = r₀` for all `r₀ > 0`. -/
theorem rLoc_emptyFlow (r₀ : ℝ) (hr₀ : 0 < r₀) (x : E3) (t : ℝ) :
    rLoc E3 Set.univ (∅ : Set (E3 × ℝ)) r₀ x t = r₀ := by
  have hsing : weakFlowSing E3 Set.univ (∅ : Set (E3 × ℝ)) = ∅ := by
    ext p; simp [weakFlowSing]
  unfold rLoc
  rw [hsing, ite_eq_right (Set.notMem_empty _)]
  apply le_antisymm
  · apply csSup_le ⟨0, Or.inl rfl⟩
    rintro r (rfl | hr)
    · exact hr₀.le
    · exact hr.2.1
  · apply le_csSup
    · refine ⟨r₀, ?_⟩
      rintro r (rfl | hr)
      · exact hr₀.le
      · exact hr.2.1
    · right
      refine ⟨hr₀, le_rfl, ?_, by rw [hsing]; exact disjoint_empty _, ?_⟩
      · simpa using isCompact_Icc
      · intro t' _
        refine ⟨fun y hy => by simp [flowSlice] at hy, ?_⟩
        simp only [flowSlice, Set.mem_empty_iff_false, Set.ofPred_false, Set.inter_empty]
        exact isPreconnected_empty

/-- Concrete witness 2: Every point of the static flat plane `flatPlaneMCF.trace` is regular
(`M_sing = ∅`), and its separation function is `s(x, t) = ⊤` (every ball slice is a convex
disk, hence connected!). -/
theorem flatPlane_all_regular (p : E3 × ℝ) (hp : p ∈ flatPlaneMCF.trace) :
    IsRegularPoint E3 Set.univ flatPlaneMCF.trace p.1 p.2 := by
  refine ⟨hp, Set.mem_univ _, Set.univ, Set.univ, isOpen_univ, Set.mem_univ _,
    isOpen_univ, Set.mem_univ _, ?_⟩
  rw [Set.inter_self]
  exact ⟨flatPlaneMCF, by simp⟩

theorem flatPlane_sing_eq_empty :
    weakFlowSing E3 Set.univ flatPlaneMCF.trace = ∅ := by
  ext p
  simp only [weakFlowSing, weakFlowReg, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and, not_not]
  exact flatPlane_all_regular p

theorem flatPlane_sepFun_eq_top (x : E3) (t : ℝ) :
    sepFun E3 flatPlaneMCF.trace x t = ⊤ := by
  unfold sepFun
  apply eq_top_iff.mpr
  apply le_sInf
  rintro R ⟨r, _, rfl, hnot⟩
  exfalso
  apply hnot
  -- Show `flowSlice flatPlaneMCF.trace t ∩ ball x r` is convex, hence preconnected!
  have hconv : Convex ℝ (flowSlice E3 flatPlaneMCF.trace t ∩ Metric.ball x r) := by
    have hslice : flowSlice E3 flatPlaneMCF.trace t = Set.range flatPlaneCLM := by
      ext y; simp [flowSlice, SmoothMCF.trace, flatPlaneMCF]
    rw [hslice]
    have hrange : Convex ℝ (Set.range flatPlaneCLM) :=
      (LinearMap.range flatPlaneCLM.toLinearMap).convex
    exact hrange.inter (convex_ball x r)
  exact hconv.isPreconnected

end ConcreteF3Witnesses

end CurvedMCFMult1.Foundations
