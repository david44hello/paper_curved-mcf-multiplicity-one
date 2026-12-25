module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop25Supersol
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem22RlocLip
public import CurvedMCFMult1.Lem24AndProp26Full
public import CurvedMCFMult1.Lem27LocalGaussBonnet
public import CurvedMCFMult1.Thm34SepEvol
public import CurvedMCFMult1.Sec4SmoothedRloc
public import CurvedMCFMult1.Sec5OverlapAndIntegral
public import CurvedMCFMult1.Sec6DyadicCore
public import CurvedMCFMult1.Sec6SFuncAndDrop
public import CurvedMCFMult1.Thm11MainLog
public import CurvedMCFMult1.Lem71Barriers
public import CurvedMCFMult1.WitnessShrinkingSphere
public import CurvedMCFMult1.Stage1Assembly
public import CurvedMCFMult1.Sec7Compactness
public import CurvedMCFMult1.Sec7MultOneAndEnds
public import CurvedMCFMult1.Sec7StratAndUniqueness

/-!
# External-Input Audit Registry & Positive-Curvature (`K₀ > 0`) Hessian-Envelope Witnesses

This file provides:
1. A transparent, source-attributed catalog of every external literature input referenced by
   the paper (with zero custom `axiom` declarations anywhere in the project — every external
   input is passed explicitly as a typed structure argument):
   * `[BK24, Lemma 2.26]` — `BK24Lem226LocalChartInput` (`Sec4SmoothedRloc.lean`):
     Local-chart distributional viscosity lemma with all 5 concrete Mathlib hypotheses `(i)–(v)`.
   * `[HW23, Theorem 15]` — `HW23QuantitativeAvoidanceInput` (`Sec7StratAndUniqueness.lean`):
     Quantitative curved weak-set-flow avoidance in dim 3 with compact comparison flow `SigmaFlow`
     and exact sectional-curvature exponent `λ_curv = -2 K₀` for `|Sec_g| ≤ K₀`.
   * `[Goe26, Theorem 1.4]` — `Goe26Thm14UniquenessInput` (`Sec7StratAndUniqueness.lean`):
     **Source Attribution:** Author's prior preprint (*Tangent flows are unique at all
     singular times in surface mean curvature flow*, `doi:10.5281/zenodo.25612353`,
     Dec. 2026). Hypotheses `(1)`, partial `(2)` (`hT_reg_full`, compact slabs, `[HW23]` closed-endpoint
     avoidance), and `(3)` on `[0, T)` are discharged concretely; Hypotheses `(4)–(5)`
     (from `Thm 1.3`), terminal `t = T` measure extension, and conclusions `(1)–(3)` are parameterized.
   * Classical background facts encapsulated cleanly in geometric data / theorem hypotheses:
     - Hessian comparison `(2.1)` & Index Lemma (`SurfaceFrameAt.hess_comp`, `Thm34SepEvol.lean`);
     - Smooth short-time geodesic-sphere MCF avoidance (`WeakSetFlowData.sphere_sweep_avoidance`,
       guarded by explicit short-time smoothness horizon `∃ δ_sm > 0`, `Defs.lean`);
     - `[Ilm95, Lem. 5]` slice Gauss–Bonnet coarea bound (`Lem27LocalGaussBonnet.lean`);
     - `[Whi05, SW20, CHH22, BW17, AL86]` density gaps & planar shrinker classification
       (`Sec7MultOneAndEnds.lean`, `Sec7StratAndUniqueness.lean`).
2. **Positive-Curvature (`K₀ = 1 / 100 > 0`) Hessian-Envelope Witnesses (Flat + Both Saturated Curved Extremes):**
   Instantiates `BoundedGeomData E3` with `K₀ = 1 / 100 > 0`, `r₀ = 1` (`K₀ r₀² = 1 / 100`),
   and tests `Prop 2.5(1)–(2)` and `(7.4)` at BOTH the flat Hessian `2 ‖v‖²` AND the two saturated
   curved Hessian-comparison boundaries `hess_r2 v = (2 - K₀ r²) ‖v‖²` (positive curvature `S³`
   lower envelope) and `hess_r2 v = (2 + K₀ r²) ‖v‖²` (negative curvature `H³` upper envelope).
   (Note: the ambient metric space is `E3` testing the curved Hessian envelope, not a Riemannian
   manifold `S³` or `H³`.)

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open Real

/-! ## 1. Positive-Curvature (`K₀ = 1 / 100 > 0`) Concrete Witness -/

/-- Concrete `BoundedGeomData E3` with strictly positive curvature ceiling `K₀ = 1 / 100 > 0`
and tight scale `r₀ = 1` (`K₀ * r₀^2 = 1 / 100`, saturating the `1/100` threshold!). -/
def posK0GeomWitness : BoundedGeomData E3 where
  r_inj := 4
  K := fun _ => 1 / 100
  r₀ := 1
  hr_inj_pos := by norm_num
  hK_nonneg := fun _ => by norm_num
  hr₀_pos := by norm_num
  hr₀_inj := by norm_num
  hr₀_curv := by norm_num

/-- Concrete `SurfaceFrameAt` with `K₀ = 1 / 100 > 0`, `r₀ = 1`, `r = 1 / 2`, nonzero mean
curvature `H = -2 • e₃`, and tight Hessian comparison `2 - K₀ r² ≤ 2 ≤ 2 + K₀ r²`. -/
def posK0FrameWitness : SurfaceFrameAt posK0GeomWitness.K₀ posK0GeomWitness.r₀ (1 / 2) where
  e₁ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  e₂ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  ν := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  he₁ := by simp
  he₂ := by simp
  hν := by simp
  he₁₂ := by
    rw [EuclideanSpace.inner_single_left]; simp
  he₁ν := by
    rw [EuclideanSpace.inner_single_left]; simp
  he₂ν := by
    rw [EuclideanSpace.inner_single_left]; simp
  radDir := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  hradDir := by simp
  H := (-2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  hH₁ := by
    rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp
  hH₂ := by
    rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp
  hess_r2 := fun v => 2 * ‖v‖ ^ 2
  hess_comp := fun v hv => by
    have hK : posK0GeomWitness.K₀ = 1 / 100 := rfl
    rw [hv, hK]
    norm_num

/-- Concrete non-vacuity test of **Proposition 2.5(1)–(2)** and **eq. `(7.4)`** at strictly
positive curvature ceiling `K₀ = 1 / 100 > 0`, `r₀ = 1`, `r = 1 / 2`, `τ = 1 / 4`! -/
theorem posK0_prop25_and_sphere_bounds_witness :
    boxStarW posK0FrameWitness (1 / 4) ≥
      ‖posK0FrameWitness.H + VDrift (1 / 4) posK0FrameWitness‖ ^ 2 *
        wKernel posK0GeomWitness.K₀ (1 / 2) (1 / 4) ∧
    boxStarPsiW canonicalCutoff posK0FrameWitness (1 / 4) ≥
      (1 / 2) * psiRadial canonicalCutoff posK0GeomWitness.r₀ (1 / 2) *
        ‖posK0FrameWitness.H + VDrift (1 / 4) posK0FrameWitness‖ ^ 2 *
        wKernel posK0GeomWitness.K₀ (1 / 2) (1 / 4) -
      (C_cut / (1 / 4 : ℝ) ^ 2) * Real.exp (-(posK0GeomWitness.r₀ ^ 2) / (20 * (1 / 4))) *
        annulusInd posK0GeomWitness.r₀ (1 / 2) ∧
    (1.99 / (1 / 2 : ℝ) ≤
      hessDist (1 / 2) posK0FrameWitness.hess_r2 posK0FrameWitness.radDir posK0FrameWitness.e₁ +
      hessDist (1 / 2) posK0FrameWitness.hess_r2 posK0FrameWitness.radDir posK0FrameWitness.e₂ ∧
     hessDist (1 / 2) posK0FrameWitness.hess_r2 posK0FrameWitness.radDir posK0FrameWitness.e₁ +
      hessDist (1 / 2) posK0FrameWitness.hess_r2 posK0FrameWitness.radDir posK0FrameWitness.e₂ ≤
      2.01 / (1 / 2 : ℝ)) := by
  have hr_lt : (1 / 2 : ℝ) < posK0GeomWitness.r₀ := by
    change (1 / 2 : ℝ) < 1; norm_num
  have hr_le : (1 / 2 : ℝ) ≤ posK0GeomWitness.r₀ := le_of_lt hr_lt
  have hτ_le : (1 / 4 : ℝ) ≤ posK0GeomWitness.r₀ ^ 2 := by
    change (1 / 4 : ℝ) ≤ 1 ^ 2; norm_num
  have h1 := (prop25_pointwise_supersol (τ := 1 / 4) posK0GeomWitness.K₀_nonneg posK0GeomWitness.hr₀_pos
    posK0GeomWitness.hr₀_curv (by norm_num) hr_lt (by norm_num) posK0FrameWitness).1
  have h2 := prop25_cutoff_young_absorption canonicalCutoff posK0GeomWitness.K₀_nonneg
    posK0GeomWitness.hr₀_pos posK0GeomWitness.hr₀_curv (by norm_num) hr_lt
    (by norm_num) hτ_le posK0FrameWitness
  have h3 := geodesic_sphere_mean_curvature_bounds posK0GeomWitness.K₀_nonneg
    (by norm_num) hr_le posK0GeomWitness.hr₀_curv posK0FrameWitness
    (by dsimp [posK0FrameWitness]; rw [EuclideanSpace.inner_single_left]; simp)
    (by dsimp [posK0FrameWitness]; rw [EuclideanSpace.inner_single_left]; simp)
  exact ⟨h1, h2, h3⟩

/-- Concrete `SurfaceFrameAt` saturating the **lower (positive-curvature `S³`)** Hessian comparison
boundary `Hess_g(r²)(v, v) = (2 - K₀ r²) ‖v‖²` at `K₀ = 1 / 100, r₀ = 1, r = 1 / 2`. -/
def posK0FrameSaturatedLower :
    SurfaceFrameAt posK0GeomWitness.K₀ posK0GeomWitness.r₀ (1 / 2) where
  e₁ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  e₂ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  ν := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  he₁ := by simp
  he₂ := by simp
  hν := by simp
  he₁₂ := by rw [EuclideanSpace.inner_single_left]; simp
  he₁ν := by rw [EuclideanSpace.inner_single_left]; simp
  he₂ν := by rw [EuclideanSpace.inner_single_left]; simp
  radDir := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  hradDir := by simp
  H := (-2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  hH₁ := by rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp
  hH₂ := by rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp
  hess_r2 := fun v => (2 - posK0GeomWitness.K₀ * (1 / 2 : ℝ) ^ 2) * ‖v‖ ^ 2
  hess_comp := fun v hv => by
    have hK : posK0GeomWitness.K₀ = 1 / 100 := rfl
    rw [hv, hK]
    norm_num

/-- Concrete `SurfaceFrameAt` saturating the **upper (negative-curvature `H³`)** Hessian comparison
boundary `Hess_g(r²)(v, v) = (2 + K₀ r²) ‖v‖²` at `K₀ = 1 / 100, r₀ = 1, r = 1 / 2`. -/
def posK0FrameSaturatedUpper :
    SurfaceFrameAt posK0GeomWitness.K₀ posK0GeomWitness.r₀ (1 / 2) where
  e₁ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  e₂ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  ν := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  he₁ := by simp
  he₂ := by simp
  hν := by simp
  he₁₂ := by rw [EuclideanSpace.inner_single_left]; simp
  he₁ν := by rw [EuclideanSpace.inner_single_left]; simp
  he₂ν := by rw [EuclideanSpace.inner_single_left]; simp
  radDir := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  hradDir := by simp
  H := (-2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  hH₁ := by rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp
  hH₂ := by rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp
  hess_r2 := fun v => (2 + posK0GeomWitness.K₀ * (1 / 2 : ℝ) ^ 2) * ‖v‖ ^ 2
  hess_comp := fun v hv => by
    have hK : posK0GeomWitness.K₀ = 1 / 100 := rfl
    rw [hv, hK]
    norm_num

/-- Non-vacuity test of **Proposition 2.5(1)–(2)** and **eq. `(7.4)`** at BOTH saturated curved
Hessian-comparison boundaries `2 - K₀ r²` and `2 + K₀ r²` (`K₀ = 1/100, r₀ = 1, r = 1/2, τ = 1/4`). -/
theorem posK0_saturated_curved_hessian_witness :
    (boxStarW posK0FrameSaturatedLower (1 / 4) ≥
      ‖posK0FrameSaturatedLower.H + VDrift (1 / 4) posK0FrameSaturatedLower‖ ^ 2 *
        wKernel posK0GeomWitness.K₀ (1 / 2) (1 / 4) ∧
     boxStarPsiW canonicalCutoff posK0FrameSaturatedLower (1 / 4) ≥
      (1 / 2) * psiRadial canonicalCutoff posK0GeomWitness.r₀ (1 / 2) *
        ‖posK0FrameSaturatedLower.H + VDrift (1 / 4) posK0FrameSaturatedLower‖ ^ 2 *
        wKernel posK0GeomWitness.K₀ (1 / 2) (1 / 4) -
      (C_cut / (1 / 4 : ℝ) ^ 2) * Real.exp (-(posK0GeomWitness.r₀ ^ 2) / (20 * (1 / 4))) *
        annulusInd posK0GeomWitness.r₀ (1 / 2)) ∧
    (boxStarW posK0FrameSaturatedUpper (1 / 4) ≥
      ‖posK0FrameSaturatedUpper.H + VDrift (1 / 4) posK0FrameSaturatedUpper‖ ^ 2 *
        wKernel posK0GeomWitness.K₀ (1 / 2) (1 / 4) ∧
     boxStarPsiW canonicalCutoff posK0FrameSaturatedUpper (1 / 4) ≥
      (1 / 2) * psiRadial canonicalCutoff posK0GeomWitness.r₀ (1 / 2) *
        ‖posK0FrameSaturatedUpper.H + VDrift (1 / 4) posK0FrameSaturatedUpper‖ ^ 2 *
        wKernel posK0GeomWitness.K₀ (1 / 2) (1 / 4) -
      (C_cut / (1 / 4 : ℝ) ^ 2) * Real.exp (-(posK0GeomWitness.r₀ ^ 2) / (20 * (1 / 4))) *
        annulusInd posK0GeomWitness.r₀ (1 / 2)) := by
  have hr_lt : (1 / 2 : ℝ) < posK0GeomWitness.r₀ := by change (1 / 2 : ℝ) < 1; norm_num
  have hτ_le : (1 / 4 : ℝ) ≤ posK0GeomWitness.r₀ ^ 2 := by change (1 / 4 : ℝ) ≤ 1 ^ 2; norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (prop25_pointwise_supersol (τ := 1 / 4) posK0GeomWitness.K₀_nonneg posK0GeomWitness.hr₀_pos
      posK0GeomWitness.hr₀_curv (by norm_num) hr_lt (by norm_num) posK0FrameSaturatedLower).1
  · exact prop25_cutoff_young_absorption canonicalCutoff posK0GeomWitness.K₀_nonneg
      posK0GeomWitness.hr₀_pos posK0GeomWitness.hr₀_curv (by norm_num) hr_lt
      (by norm_num) hτ_le posK0FrameSaturatedLower
  · exact (prop25_pointwise_supersol (τ := 1 / 4) posK0GeomWitness.K₀_nonneg posK0GeomWitness.hr₀_pos
      posK0GeomWitness.hr₀_curv (by norm_num) hr_lt (by norm_num) posK0FrameSaturatedUpper).1
  · exact prop25_cutoff_young_absorption canonicalCutoff posK0GeomWitness.K₀_nonneg
      posK0GeomWitness.hr₀_pos posK0GeomWitness.hr₀_curv (by norm_num) hr_lt
      (by norm_num) hτ_le posK0FrameSaturatedUpper

end CurvedMCFMult1

end
