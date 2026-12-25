module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop25Supersol
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.WitnessShrinkingSphere
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Concrete Non-Empty `CurvedBrakkeFlowData` Witness — Flat `ℝ³` Shrinking Round 2-Sphere

Constructs a concrete, non-vacuous `CurvedBrakkeFlowData flatR3Geom canonicalCutoff` on the
shrinking round 2-sphere `S_t = {x ∈ E3 | ‖x‖^2 = 1 - 4 t}` (`t ∈ [0, 1/8)`), endowed with
the genuine spherical surface measure `sphereSurfaceMeasure (√(1 - 4 t))` of area `4 π (1 - 4 t)`,
proving `brakke_psiW` directly from spherical coordinates `(θ, φ)` and 1D FTC in `θ, φ, t`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set
open scoped RealInnerProductSpace

/-- Standard spherical parametrization of the round 2-sphere of radius `R` in `E3`:
`Φ_R(θ, φ) = R · (sin θ cos φ, sin θ sin φ, cos θ)`. -/
def sphereParam (R : ℝ) (p : ℝ × ℝ) : E3 :=
  R • vec3 (Real.sin p.1 * Real.cos p.2) (Real.sin p.1 * Real.sin p.2) (Real.cos p.1)

/-- Open parameter rectangle `(0, π) × (0, 2π)`. -/
def sphereBox : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)

/-- Area-element measure `R^2 sin θ dθ dφ` restricted to `(0, π) × (0, 2π)`. -/
def sphereDensityMeasure (R : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict sphereBox).withDensity (fun p => ENNReal.ofReal (R ^ 2 * Real.sin p.1))

/-- Surface measure `σ_R` on the round 2-sphere of radius `R` in `E3`. -/
def sphereSurfaceMeasure (R : ℝ) : Measure E3 :=
  Measure.map (sphereParam R) (sphereDensityMeasure R)

/-- Time-slice surface measure `μ_t = σ_{√(1 - 4 t)}` of the shrinking round 2-sphere. -/
def shrinkingSphereMu (t : ℝ) : Measure E3 :=
  sphereSurfaceMeasure (Real.sqrt (1 - 4 * t))

/-- Total surface-frame selector on `E3`: equals `shrinkingSphereFrame` at every point on the
shrinking round 2-sphere `‖x‖^2 = 1 - 4 t` (`t ∈ [0, 1/8)`), and a fallback flat frame off it. -/
def shrinkingSphereFrameTotal (x₀ x : E3) (t : ℝ) :
    SurfaceFrameAt flatR3Geom.K₀ flatR3Geom.r₀ (dist x₀ x) :=
  if h : t ∈ Set.Ico (0 : ℝ) (1 / 8) ∧ ‖x‖ ^ 2 = 1 - 4 * t then
    shrinkingSphereFrame x₀ x t h.1 h.2
  else
    { e₁ := vec3 1 0 0
      e₂ := vec3 0 1 0
      ν := vec3 0 0 1
      he₁ := by
        have hsq : ‖vec3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_E3_eq]; simp
        nlinarith [norm_nonneg (vec3 1 0 0)]
      he₂ := by
        have hsq : ‖vec3 0 1 0‖ ^ 2 = 1 := by rw [norm_sq_E3_eq]; simp
        nlinarith [norm_nonneg (vec3 0 1 0)]
      hν := by
        have hsq : ‖vec3 0 0 1‖ ^ 2 = 1 := by rw [norm_sq_E3_eq]; simp
        nlinarith [norm_nonneg (vec3 0 0 1)]
      he₁₂ := by rw [inner_E3_eq]; simp
      he₁ν := by rw [inner_E3_eq]; simp
      he₂ν := by rw [inner_E3_eq]; simp
      radDir := vec3 1 0 0
      hradDir := by
        have hsq : ‖vec3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_E3_eq]; simp
        nlinarith [norm_nonneg (vec3 1 0 0)]
      H := 0
      hH₁ := by simp
      hH₂ := by simp
      hess_r2 := fun e => 2 * ‖e‖ ^ 2
      hess_comp := fun e he => by
        simp only [flatR3Geom, BoundedGeomData.K₀, zero_mul, sub_zero, add_zero, he]
        norm_num }

/-! ## Helper Lemmas for Spherical Coordinates and Measure -/

private lemma continuous_vec3 :
    Continuous (fun q : ℝ × ℝ × ℝ => vec3 q.1 q.2.1 q.2.2) := by
  have h1 : Continuous (fun q : ℝ × ℝ × ℝ => ![q.1, q.2.1, q.2.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun q : ℝ × ℝ × ℝ => q.1)
      exact continuous_fst
    · change Continuous (fun q : ℝ × ℝ × ℝ => q.2.1)
      exact continuous_fst.comp continuous_snd
    · change Continuous (fun q : ℝ × ℝ × ℝ => q.2.2)
      exact continuous_snd.comp continuous_snd
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h1

private lemma continuous_sphereParam_joint :
    Continuous (fun q : ℝ × (ℝ × ℝ) => sphereParam q.1 q.2) := by
  have hunit : Continuous (fun p : ℝ × ℝ =>
      vec3 (Real.sin p.1 * Real.cos p.2) (Real.sin p.1 * Real.sin p.2) (Real.cos p.1)) := by
    refine continuous_vec3.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
    · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
    · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
    · exact Real.continuous_cos.comp continuous_fst
  exact continuous_fst.smul (hunit.comp continuous_snd)

private lemma continuous_sphereParam (R : ℝ) : Continuous (sphereParam R) :=
  continuous_sphereParam_joint.comp (Continuous.prodMk continuous_const continuous_id)

private lemma sphereParam_norm_sq (R : ℝ) (p : ℝ × ℝ) :
    ‖sphereParam R p‖ ^ 2 = R ^ 2 := by
  dsimp [sphereParam]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_E3_eq]
  simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2]
  have h1 : (Real.sin p.1 * Real.cos p.2) ^ 2 + (Real.sin p.1 * Real.sin p.2) ^ 2 =
      Real.sin p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq, mul_one]

private lemma measurableSet_sphereBox : MeasurableSet sphereBox :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma lintegral_sin_Ioo_pi :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ) ∂volume =
      ENNReal.ofReal 2 := by
  have hftc : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ = 2 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt (fun x => -Real.cos x) (Real.sin θ) θ := by
      intro θ _
      have h1 := (Real.hasDerivAt_cos θ).neg
      rw [neg_neg] at h1
      exact h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Real.continuous_sin.intervalIntegrable _ _)]
    simp [Real.cos_pi, Real.cos_zero]
    norm_num
  have hIoc_eq : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, Real.sin θ = 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt Real.pi_pos)]
    exact hftc
  have hint : IntegrableOn Real.sin (Set.Ioo (0 : ℝ) Real.pi) volume :=
    ((Real.continuous_sin.intervalIntegrable 0 Real.pi).1).mono_set Set.Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] Real.sin := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact le_of_lt (Real.sin_pos_of_mem_Ioo hθ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hIoc_eq]

/-- Total surface area of the round 2-sphere of radius `R > 0` is `4 π R^2`. -/
theorem sphereSurfaceMeasure_univ_eq {R : ℝ} (hR : 0 < R) :
    sphereSurfaceMeasure R Set.univ = ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  unfold sphereSurfaceMeasure
  rw [Measure.map_apply (continuous_sphereParam R).measurable MeasurableSet.univ,
    Set.preimage_univ]
  unfold sphereDensityMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hprod : volume.restrict sphereBox =
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) := by
    unfold sphereBox
    rw [Measure.prod_restrict]
    rfl
  rw [hprod]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (R ^ 2 * Real.sin p.1))
      ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))) :=
    ((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).measurable.ennreal_ofReal).aemeasurable
  rw [lintegral_prod _ hmeas]
  have hinner : ∀ θ : ℝ,
      (∫⁻ _φ in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (R ^ 2 * Real.sin θ) ∂volume) =
        ENNReal.ofReal (R ^ 2 * Real.sin θ) * ENNReal.ofReal (2 * Real.pi) := by
    intro θ
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
  simp_rw [hinner]
  have hfactor : ∀ θ : ℝ,
      ENNReal.ofReal (R ^ 2 * Real.sin θ) * ENNReal.ofReal (2 * Real.pi) =
        (ENNReal.ofReal (2 * Real.pi * R ^ 2)) * ENNReal.ofReal (Real.sin θ) := by
    intro θ
    rcases le_or_gt 0 (Real.sin θ) with hsin | hsin
    · rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg R) hsin),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have h1 : R ^ 2 * Real.sin θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) (le_of_lt hsin)
      rw [ENNReal.ofReal_eq_zero.mpr h1, ENNReal.ofReal_eq_zero.mpr (le_of_lt hsin),
        zero_mul, mul_zero]
  simp_rw [hfactor]
  rw [lintegral_const_mul _ (Real.continuous_sin.measurable.ennreal_ofReal),
    lintegral_sin_Ioo_pi, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-! ## Coordinate-Free Continuous Representations on the Shrinking Sphere -/

/-- Orthonormal frame identity on `E3`: for any orthonormal triple `{e₁, e₂, ν}` and any `u, v`,
`⟨u, e₁⟩ ⟨v, e₁⟩ + ⟨u, e₂⟩ ⟨v, e₂⟩ + ⟨u, ν⟩ ⟨v, ν⟩ = ⟨u, v⟩`. -/
private lemma orthonormal_basis_inner_sum {e₁ e₂ ν : E3}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hν : ‖ν‖ = 1)
    (he₁₂ : inner ℝ e₁ e₂ = 0) (he₁ν : inner ℝ e₁ ν = 0) (he₂ν : inner ℝ e₂ ν = 0)
    (u v : E3) :
    inner ℝ u e₁ * inner ℝ v e₁ + inner ℝ u e₂ * inner ℝ v e₂ + inner ℝ u ν * inner ℝ v ν =
      inner ℝ u v := by
  have hνe₁ : inner ℝ ν e₁ = 0 := by rw [real_inner_comm]; exact he₁ν
  have he₂e₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he₁₂
  set w := cross3 ν e₁
  have hcross_sq : ‖w‖ ^ 2 = 1 := by
    dsimp [w]
    rw [norm_sq_cross3, hν, he₁, hνe₁]
    norm_num
  have htriple : ∀ x y z : E3,
      cross3 x (cross3 y z) = (inner ℝ x z) • y - (inner ℝ x y) • z := by
    intro x y z
    ext i
    fin_cases i <;>
      simp [cross3, inner_E3_eq, vec3] <;> ring
  have hw_e₂_col : cross3 e₂ w = 0 := by
    have ht := htriple e₂ ν e₁
    rw [he₂e₁, he₂ν, zero_smul, zero_smul, sub_zero] at ht
    exact ht
  have he₂_eq : e₂ = (inner ℝ e₂ w) • w := by
    have ht := htriple w e₂ w
    have hwe₂ : inner ℝ w e₂ = inner ℝ e₂ w := real_inner_comm e₂ w
    rw [hw_e₂_col, real_inner_self_eq_norm_sq, hcross_sq, one_smul, hwe₂] at ht
    have h0 : cross3 w 0 = 0 := by
      ext i; fin_cases i <;> simp [cross3, vec3]
    rw [h0] at ht
    exact sub_eq_zero.mp ht.symm
  have hcsq : (inner ℝ e₂ w) ^ 2 = 1 := by
    have h1 : ‖e₂‖ ^ 2 = ‖(inner ℝ e₂ w) • w‖ ^ 2 := by rw [← he₂_eq]
    rw [he₂, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hcross_sq, mul_one] at h1
    linarith
  have hterm2 : inner ℝ u e₂ * inner ℝ v e₂ = inner ℝ u w * inner ℝ v w := by
    rw [he₂_eq, inner_smul_right, inner_smul_right]
    calc (inner ℝ e₂ w * inner ℝ u w) * (inner ℝ e₂ w * inner ℝ v w)
        = (inner ℝ e₂ w) ^ 2 * (inner ℝ u w * inner ℝ v w) := by ring
      _ = inner ℝ u w * inner ℝ v w := by rw [hcsq, one_mul]
  have hexpand : ∀ x : E3, x = (inner ℝ x e₁) • e₁ + (inner ℝ x ν) • ν + (inner ℝ x w) • w := by
    intro x
    have h1 : cross3 x w = (inner ℝ x e₁) • ν - (inner ℝ x ν) • e₁ := htriple x ν e₁
    have h2 : cross3 w (cross3 x w) = x - (inner ℝ x w) • w := by
      have ht := htriple w x w
      have hwx : inner ℝ w x = inner ℝ x w := real_inner_comm x w
      rw [real_inner_self_eq_norm_sq, hcross_sq, one_smul, hwx] at ht
      exact ht
    have h3 : cross3 w ((inner ℝ x e₁) • ν - (inner ℝ x ν) • e₁) =
        (inner ℝ x e₁) • (cross3 w ν) - (inner ℝ x ν) • (cross3 w e₁) := by
      ext i
      fin_cases i <;>
        simp [cross3, vec3] <;> ring
    have hwn : cross3 w ν = e₁ := by
      have ht := htriple ν ν e₁
      rw [hνe₁, zero_smul, real_inner_self_eq_norm_sq, hν, one_pow,
        one_smul, zero_sub] at ht
      have hanti : cross3 w ν = -cross3 ν w := by
        ext i; fin_cases i <;> simp [cross3, vec3] <;> ring
      rw [hanti, ht, neg_neg]
    have hwe : cross3 w e₁ = -ν := by
      have ht := htriple e₁ ν e₁
      rw [real_inner_self_eq_norm_sq, he₁, one_pow, one_smul, he₁ν, zero_smul, sub_zero] at ht
      have hanti : cross3 w e₁ = -cross3 e₁ w := by
        ext i; fin_cases i <;> simp [cross3, vec3] <;> ring
      rw [hanti, ht]
    rw [h1] at h2
    rw [h3, hwn, hwe, smul_neg, sub_neg_eq_add] at h2
    calc x = (x - (inner ℝ x w) • w) + (inner ℝ x w) • w := (sub_add_cancel _ _).symm
      _ = (inner ℝ x e₁) • e₁ + (inner ℝ x ν) • ν + (inner ℝ x w) • w := by rw [← h2]
  conv_rhs => rw [hexpand u]
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have he₁v : inner ℝ e₁ v = inner ℝ v e₁ := real_inner_comm v e₁
  have hνv : inner ℝ ν v = inner ℝ v ν := real_inner_comm v ν
  have hwv : inner ℝ w v = inner ℝ v w := real_inner_comm v w
  rw [he₁v, hνv, hwv, hterm2]
  ring

/-- Global continuous function on `E3` representing the drift dissipation integrand on `‖x‖^2 = R^2`:
`psiCutoff(x) * ‖-(2/R^2) x + (1/(2 τ)) ((x - x₀, ν) ν)‖^2 * wKernel 0 (dist x₀ x) τ`,
Wait: `f'(r) / (4 τ) * ∂_r^⊥ = (2 r / (4 τ)) * ⟨∂_r, ν⟩ ν = (1 / (2 τ)) ⟨r ∂_r, ν⟩ ν = (1 / (2 τ)) ⟨x - x₀, ν⟩ ν`!
Notice `r ∂_r = x - x₀` holds EVERYWHERE, INCLUDING AT `x = x₀` (`0 = 0`)!!
Let's check `x = x₀`: when `x = x₀`, `r = 0`, so `fQuadDeriv 0 0 = 0`, `VDrift = 0`, AND `x - x₀ = 0`! -/
private def smoothDriftIntegrand (x₀ : E3) (R τ : ℝ) (x : E3) : ℝ :=
  let ν : E3 := (R⁻¹) • x
  let H : E3 := (-(2 / R)) • ν
  let V : E3 := ((1 / (2 * τ)) * inner ℝ (x - x₀) ν) • ν
  psiCutoff canonicalCutoff 1 x₀ x * ‖H + V‖ ^ 2 * wKernel 0 (dist x₀ x) τ

/-- Helper: `psiCutoff canonicalCutoff 1 x₀ x = 0` whenever `¬ dist x₀ x < 1` (in fact for `dist x₀ x ≥ 3/4`). -/
private lemma psiRadial_eq_zero_of_ge {r : ℝ} (hr : 3 / 4 ≤ r) :
    psiRadial canonicalCutoff 1 r = 0 := by
  unfold psiRadial
  rw [div_one, canonicalCutoff.eq_zero r hr]
  norm_num

private lemma psiRadial'_eq_zero_of_ge {r : ℝ} (hr : 3 / 4 ≤ r) :
    psiRadial' canonicalCutoff 1 r = 0 := by
  unfold psiRadial'
  simp only [div_one]
  rw [canonicalCutoff.eq_zero r hr]
  norm_num

private lemma psiRadial'_eq_zero_of_le {r : ℝ} (hr : r ≤ 1 / 2) :
    psiRadial' canonicalCutoff 1 r = 0 := by
  unfold psiRadial'
  simp only [div_one]
  rw [radialCutoff_deriv_zero_of_le canonicalCutoff hr]
  ring

private lemma psiRadial''_eq_zero_of_ge {r : ℝ} (hr : 3 / 4 ≤ r) :
    psiRadial'' canonicalCutoff 1 r = 0 := by
  unfold psiRadial''
  simp only [div_one, one_pow]
  rw [canonicalCutoff.eq_zero r hr]
  norm_num

/-- Global continuous function on `E3` representing `boxStarPsiW` on `‖x‖^2 = R^2` (`K₀ = 0, r₀ = 1`):
every occurrences of `⟨e₁, ·⟩^2 + ⟨e₂, ·⟩^2` is replaced by `1 - ⟨ν, ·⟩^2`, and every `r ∂_r`
is replaced by `x - x₀` (eliminating `perpUnit`, `if x = x₀`, and `if dist x₀ x < 1`)! -/
private def smoothBoxStarIntegrand (x₀ : E3) (R τ : ℝ) (x : E3) : ℝ :=
  let r : ℝ := dist x₀ x
  let ν : E3 := (R⁻¹) • x
  let H : E3 := (-(2 / R)) • ν
  let xrel : E3 := x - x₀
  -- Tangential norm-squared of (x - x₀): ‖x - x₀‖^2 - ⟨x - x₀, ν⟩^2 = r^2 (1 - ⟨∂_r, ν⟩^2)
  let tangSq : ℝ := r ^ 2 - (inner ℝ xrel ν) ^ 2
  let w : ℝ := wKernel 0 r τ
  let dt_w : ℝ := (1 / τ - r ^ 2 / (4 * τ ^ 2)) * w
  -- hessW(e₁, e₁) + hessW(e₂, e₂) for K₀ = 0, hess_r2 = 2:
  -- = ((2 r)^2 / (16 τ^2) * (⟨∂_r, e₁⟩^2 + ⟨∂_r, e₂⟩^2) - (1 / (4 τ)) * (2 + 2)) * w
  -- = (tangSq / (4 τ^2) - 1 / τ) * w
  let tr_hessW : ℝ := (tangSq / (4 * τ ^ 2) - 1 / τ) * w
  -- ⟨gradW, H⟩ = -(2 r / (4 τ)) w ⟨∂_r, H⟩ = -(1 / (2 τ)) w ⟨x - x₀, H⟩
  let inner_gradW_H : ℝ := -(1 / (2 * τ)) * w * inner ℝ xrel H
  let boxW : ℝ := -dt_w - tr_hessW - 2 * inner_gradW_H + ‖H‖ ^ 2 * w
  -- Cutoff terms: note psi'(r) = 0 on r ≤ 1/2, so psi'(r) / r is continuous everywhere!
  let psi : ℝ := psiRadial canonicalCutoff 1 r
  let psi1_over_r : ℝ := if r ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r / r
  -- ⟨gradPsi, H⟩ = psi'(r) ⟨∂_r, H⟩ = (psi'(r) / r) ⟨x - x₀, H⟩
  let inner_gradPsi_H : ℝ := psi1_over_r * inner ℝ xrel H
  -- hessPsi(e₁, e₁) + hessPsi(e₂, e₂):
  -- For r > 1/2: psi''(r) (⟨∂_r, e₁⟩^2 + ⟨∂_r, e₂⟩^2) + psi'(r) ((2 - 2 ⟨∂_r, e₁⟩^2)/(2r) + (2 - 2 ⟨∂_r, e₂⟩^2)/(2r))
  -- = psi''(r) * (tangSq / r^2) + (psi'(r) / r) * (2 - tangSq / r^2)
  let tangUnitSq : ℝ := if r ≤ 1 / 4 then 0 else tangSq / r ^ 2
  let tr_hessPsi : ℝ :=
    psiRadial'' canonicalCutoff 1 r * tangUnitSq + psi1_over_r * (2 - tangUnitSq)
  -- ⟨tangProj gradPsi, tangProj gradW⟩ = psi'(r) * (-(r / (2 τ)) w) * (⟨∂_r, e₁⟩^2 + ⟨∂_r, e₂⟩^2)
  -- = -(psi'(r) / r) * (w / (2 τ)) * tangSq
  let inner_tang : ℝ := -psi1_over_r * (w / (2 * τ)) * tangSq
  psi * boxW - 2 * inner_gradPsi_H * w - tr_hessPsi * w - 2 * inner_tang

/-- Exact agreement of `smoothDriftIntegrand` with the slice drift integrand at every point
on `‖x‖^2 = 1 - 4 t` (`t ∈ [0, 1/8)`). -/
private lemma smoothDriftIntegrand_eq_on_sphere (x₀ : E3) (t₀ t : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) (1 / 8)) (x : E3)
    (hx : ‖x‖ ^ 2 = 1 - 4 * t) :
    (if _h : dist x₀ x < 1 then
      psiCutoff canonicalCutoff 1 x₀ x *
        ‖(shrinkingSphereFrameTotal x₀ x t).H + VDrift (t₀ - t) (shrinkingSphereFrameTotal x₀ x t)‖ ^ 2 *
        wKernel 0 (dist x₀ x) (t₀ - t)
    else 0) = smoothDriftIntegrand x₀ (Real.sqrt (1 - 4 * t)) (t₀ - t) x := by
  set R := Real.sqrt (1 - 4 * t)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [ht.2])
  have hR_sq : R ^ 2 = 1 - 4 * t := Real.sq_sqrt (by linarith [ht.2])
  have hx_norm : ‖x‖ = R := by
    have h1 : ‖x‖ ^ 2 = R ^ 2 := by rw [hx, hR_sq]
    nlinarith [norm_nonneg x, hR_pos]
  by_cases hr : dist x₀ x < 1
  · rw [dif_pos hr]
    unfold smoothDriftIntegrand
    have hframe : shrinkingSphereFrameTotal x₀ x t = shrinkingSphereFrame x₀ x t ht hx := by
      unfold shrinkingSphereFrameTotal
      exact dif_pos ⟨ht, hx⟩
    rw [hframe]
    set F := shrinkingSphereFrame x₀ x t ht hx
    -- Show F.ν = R⁻¹ • x and F.H = -(2 / R) • F.ν
    have hν_eq : F.ν = (R⁻¹) • x := by
      dsimp [F, shrinkingSphereFrame]; rw [hx_norm]
    have hH_eq : F.H = (-(2 / R)) • (R⁻¹ • x) := by
      dsimp [F, shrinkingSphereFrame]; rw [hx_norm]
    -- Show VDrift (t₀ - t) F = ((1 / (2 * (t₀ - t))) * inner ℝ (x - x₀) (R⁻¹ • x)) • (R⁻¹ • x)
    have hV_eq : VDrift (t₀ - t) F =
        ((1 / (2 * (t₀ - t))) * inner ℝ (x - x₀) (R⁻¹ • x)) • (R⁻¹ • x) := by
      unfold VDrift
      have hproj : radialNormalProj F.e₁ F.e₂ F.radDir = (inner ℝ F.radDir F.ν) • F.ν := by
        unfold radialNormalProj
        -- Expand F.radDir in the orthonormal basis {F.e₁, F.e₂, F.ν}!
        have horth : ∀ y : E3,
            inner ℝ F.radDir y =
              inner ℝ F.radDir F.e₁ * inner ℝ F.e₁ y +
              inner ℝ F.radDir F.e₂ * inner ℝ F.e₂ y +
              inner ℝ F.radDir F.ν * inner ℝ F.ν y := by
          intro y
          have h := orthonormal_basis_inner_sum F.he₁ F.he₂ F.hν F.he₁₂ F.he₁ν F.he₂ν F.radDir y
          have h1 : inner ℝ F.e₁ y = inner ℝ y F.e₁ := real_inner_comm y F.e₁
          have h2 : inner ℝ F.e₂ y = inner ℝ y F.e₂ := real_inner_comm y F.e₂
          have h3 : inner ℝ F.ν y = inner ℝ y F.ν := real_inner_comm y F.ν
          rw [h1, h2, h3]
          exact h.symm
        apply ext_inner_right ℝ
        intro y
        rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        linarith [horth y]
      rw [hproj, smul_smul, hν_eq]
      congr 1
      have hrad : dist x₀ x • F.radDir = x - x₀ := by
        dsimp [F, shrinkingSphereFrame]
        by_cases hxx : x = x₀
        · subst hxx; simp
        · rw [if_neg hxx, dist_comm, dist_eq_norm, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxx)), one_smul]
      have hinner : dist x₀ x * inner ℝ F.radDir (R⁻¹ • x) = inner ℝ (x - x₀) (R⁻¹ • x) := by
        rw [← hrad, inner_smul_left, RCLike.conj_to_real]
      change ((2 * dist x₀ x - 4 * (0 : ℝ) * dist x₀ x ^ 3) / (4 * (t₀ - t))) *
          inner ℝ F.radDir (R⁻¹ • x) =
        (1 / (2 * (t₀ - t))) * inner ℝ (x - x₀) (R⁻¹ • x)
      rw [← hinner]
      have hdiv : (2 * dist x₀ x - 4 * (0 : ℝ) * dist x₀ x ^ 3) / (4 * (t₀ - t)) =
          (1 / (2 * (t₀ - t))) * dist x₀ x := by
        calc (2 * dist x₀ x - 4 * (0 : ℝ) * dist x₀ x ^ 3) / (4 * (t₀ - t))
            = (2 * dist x₀ x) / (2 * (2 * (t₀ - t))) := by ring
          _ = dist x₀ x / (2 * (t₀ - t)) := mul_div_mul_left (dist x₀ x) (2 * (t₀ - t)) two_ne_zero
          _ = (1 / (2 * (t₀ - t))) * dist x₀ x := by ring
      rw [hdiv, mul_assoc]
    rw [hH_eq, hV_eq]
  · rw [dif_neg hr]
    unfold smoothDriftIntegrand psiCutoff
    have hge : 3 / 4 ≤ dist x₀ x := by linarith
    rw [psiRadial_eq_zero_of_ge hge]
    ring

/-- Exact agreement of `smoothBoxStarIntegrand` with the slice `boxStarPsiW` integrand at every
point on `‖x‖^2 = 1 - 4 t` (`t ∈ [0, 1/8)`). -/
private lemma smoothBoxStarIntegrand_eq_on_sphere (x₀ : E3) (t₀ t : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) (1 / 8)) (x : E3)
    (hx : ‖x‖ ^ 2 = 1 - 4 * t) :
    (if _h : dist x₀ x < 1 then
      boxStarPsiW canonicalCutoff (shrinkingSphereFrameTotal x₀ x t) (t₀ - t)
    else 0) = smoothBoxStarIntegrand x₀ (Real.sqrt (1 - 4 * t)) (t₀ - t) x := by
  set R := Real.sqrt (1 - 4 * t)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [ht.2])
  have hR_sq : R ^ 2 = 1 - 4 * t := Real.sq_sqrt (by linarith [ht.2])
  have hx_norm : ‖x‖ = R := by
    have h1 : ‖x‖ ^ 2 = R ^ 2 := by rw [hx, hR_sq]
    nlinarith [norm_nonneg x, hR_pos]
  set r := dist x₀ x
  set τ := t₀ - t
  by_cases hr : r < 1
  · rw [dif_pos hr]
    have hframe : shrinkingSphereFrameTotal x₀ x t = shrinkingSphereFrame x₀ x t ht hx := by
      unfold shrinkingSphereFrameTotal
      exact dif_pos ⟨ht, hx⟩
    rw [hframe]
    set F := shrinkingSphereFrame x₀ x t ht hx
    have hν_eq : F.ν = (R⁻¹) • x := by dsimp [F, shrinkingSphereFrame]; rw [hx_norm]
    have hH_eq : F.H = (-(2 / R)) • (R⁻¹ • x) := by dsimp [F, shrinkingSphereFrame]; rw [hx_norm]
    have hrad : r • F.radDir = x - x₀ := by
      dsimp [F, shrinkingSphereFrame, r]
      by_cases hxx : x = x₀
      · subst hxx; simp
      · rw [if_neg hxx, dist_comm, dist_eq_norm, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxx)), one_smul]
    -- Orthonormal relation: ⟨radDir, e₁⟩^2 + ⟨radDir, e₂⟩^2 = 1 - ⟨radDir, ν⟩^2
    have hrad_tang : (inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2 =
        1 - (inner ℝ F.radDir F.ν) ^ 2 := by
      have h1 := orthonormal_basis_inner_sum F.he₁ F.he₂ F.hν F.he₁₂ F.he₁ν F.he₂ν F.radDir F.radDir
      rw [real_inner_self_eq_norm_sq, F.hradDir, one_pow] at h1
      linarith [sq (inner ℝ F.radDir F.e₁), sq (inner ℝ F.radDir F.e₂), sq (inner ℝ F.radDir F.ν)]
    have htangSq : r ^ 2 * ((inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2) =
        r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2 := by
      rw [hrad_tang]
      have h1 : r * inner ℝ F.radDir F.ν = inner ℝ (x - x₀) (R⁻¹ • x) := by
        rw [← hν_eq, ← hrad, inner_smul_left, RCLike.conj_to_real]
      calc r ^ 2 * (1 - (inner ℝ F.radDir F.ν) ^ 2)
          = r ^ 2 - (r * inner ℝ F.radDir F.ν) ^ 2 := by ring
        _ = r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2 := by rw [h1]
    have hinner_H : r * inner ℝ F.radDir F.H = inner ℝ (x - x₀) F.H := by
      rw [← hrad, inner_smul_left, RCLike.conj_to_real]
    have hhess_fn : ∀ e : E3, F.hess_r2 e = 2 * ‖e‖ ^ 2 := fun _ => rfl
    have hhess1 : F.hess_r2 F.e₁ = 2 := by rw [hhess_fn, F.he₁]; norm_num
    have hhess2 : F.hess_r2 F.e₂ = 2 := by rw [hhess_fn, F.he₂]; norm_num
    -- 1. boxStarW equality
    have hboxW : boxStarW F τ =
        -((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) -
          (((r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) / (4 * τ ^ 2) - 1 / τ) * wKernel 0 r τ) -
          2 * (-(1 / (2 * τ)) * wKernel 0 r τ * inner ℝ (x - x₀) (-(2 / R) • (R⁻¹ • x))) +
          ‖(-(2 / R) : ℝ) • (R⁻¹ • x)‖ ^ 2 * wKernel 0 r τ := by
      change -((1 / τ - (r ^ 2 - (0 : ℝ) * r ^ 4) / (4 * τ ^ 2) - 16 * (0 : ℝ)) * wKernel 0 r τ) -
          ((((2 * r - 4 * (0 : ℝ) * r ^ 3) ^ 2 / (16 * τ ^ 2) * (inner ℝ F.radDir F.e₁) ^ 2 -
              1 / (4 * τ) * ((1 - 2 * (0 : ℝ) * r ^ 2) * F.hess_r2 F.e₁ -
                8 * (0 : ℝ) * r ^ 2 * (inner ℝ F.radDir F.e₁) ^ 2)) * wKernel 0 r τ) +
           (((2 * r - 4 * (0 : ℝ) * r ^ 3) ^ 2 / (16 * τ ^ 2) * (inner ℝ F.radDir F.e₂) ^ 2 -
              1 / (4 * τ) * ((1 - 2 * (0 : ℝ) * r ^ 2) * F.hess_r2 F.e₂ -
                8 * (0 : ℝ) * r ^ 2 * (inner ℝ F.radDir F.e₂) ^ 2)) * wKernel 0 r τ)) -
          2 * inner ℝ ((-((2 * r - 4 * (0 : ℝ) * r ^ 3) / (4 * τ)) * wKernel 0 r τ) • F.radDir) F.H +
          ‖F.H‖ ^ 2 * wKernel 0 r τ = _
      rw [hhess1, hhess2, inner_smul_left, RCLike.conj_to_real]
      simp only [zero_mul, mul_zero, sub_zero]
      have hgrad : -(2 * r / (4 * τ)) * wKernel 0 r τ * inner ℝ F.radDir F.H =
          -(1 / (2 * τ)) * wKernel 0 r τ * (r * inner ℝ F.radDir F.H) := by ring
      rw [hgrad, hinner_H, hH_eq]
      have h2r : (2 * r) ^ 2 / (16 * τ ^ 2) * (inner ℝ F.radDir F.e₁) ^ 2 - 1 / (4 * τ) * (1 * 2) +
          ((2 * r) ^ 2 / (16 * τ ^ 2) * (inner ℝ F.radDir F.e₂) ^ 2 - 1 / (4 * τ) * (1 * 2)) =
          (r ^ 2 * ((inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2)) / (4 * τ ^ 2) - 1 / τ := by
        ring
      have hsum : ((2 * r) ^ 2 / (16 * τ ^ 2) * (inner ℝ F.radDir F.e₁) ^ 2 - 1 / (4 * τ) * (1 * 2)) *
            wKernel 0 r τ +
          ((2 * r) ^ 2 / (16 * τ ^ 2) * (inner ℝ F.radDir F.e₂) ^ 2 - 1 / (4 * τ) * (1 * 2)) *
            wKernel 0 r τ =
          ((r ^ 2 * ((inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2)) / (4 * τ ^ 2) - 1 / τ) *
            wKernel 0 r τ := by
        rw [← add_mul, h2r]
      rw [hsum, htangSq]
    -- Unfold boxStarPsiW and smoothBoxStarIntegrand and fold dist x₀ x to r
    unfold boxStarPsiW smoothBoxStarIntegrand
    dsimp only []
    change psiRadial canonicalCutoff 1 r * boxStarW F τ -
        2 * inner ℝ (gradPsi canonicalCutoff 1 r F.radDir) F.H * wKernel 0 r τ -
        (hessPsi canonicalCutoff 1 r F.hess_r2 F.radDir F.e₁ +
          hessPsi canonicalCutoff 1 r F.hess_r2 F.radDir F.e₂) * wKernel 0 r τ -
        2 * inner ℝ (tangProj F.e₁ F.e₂ (gradPsi canonicalCutoff 1 r F.radDir))
          (tangProj F.e₁ F.e₂ (gradW 0 r τ F.radDir)) =
      psiRadial canonicalCutoff 1 r *
        (-((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) -
          (((r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) / (4 * τ ^ 2) - 1 / τ) * wKernel 0 r τ) -
          2 * (-(1 / (2 * τ)) * wKernel 0 r τ * inner ℝ (x - x₀) (-(2 / R) • (R⁻¹ • x))) +
          ‖(-(2 / R) : ℝ) • (R⁻¹ • x)‖ ^ 2 * wKernel 0 r τ) -
        2 * ((if r ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 r / r) *
          inner ℝ (x - x₀) (-(2 / R) • (R⁻¹ • x))) * wKernel 0 r τ -
        (psiRadial'' canonicalCutoff 1 r *
            (if r ≤ 1 / 4 then (0 : ℝ) else (r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) / r ^ 2) +
          (if r ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 r / r) *
            (2 - (if r ≤ 1 / 4 then (0 : ℝ) else (r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) / r ^ 2))) *
          wKernel 0 r τ -
        2 * (-(if r ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 r / r) *
          (wKernel 0 r τ / (2 * τ)) * (r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2))
    -- 2. Cutoff terms: split on r ≤ 1/2 vs r > 1/2!
    by_cases hle : r ≤ 1 / 2
    · -- On r ≤ 1/2: psiRadial' = 0, psiRadial'' = 0, hessPsi = 0!
      have hp1 : psiRadial' canonicalCutoff 1 r = 0 := psiRadial'_eq_zero_of_le hle
      have hp2 : psiRadial'' canonicalCutoff 1 r = 0 := by
        unfold psiRadial''
        simp only [div_one, one_pow]
        rw [radialCutoff_deriv_zero_of_le canonicalCutoff hle]
        have hphi'' : canonicalCutoff.φ'' r = 0 := by
          change canonPhi'' r = 0
          unfold canonPhi''
          rw [if_pos hle]
        rw [hphi'']; ring
      have hp1_div : (if r ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 r / r) = 0 := by
        split_ifs
        · rfl
        · rw [hp1, zero_div]
      have hhessPsi1 : hessPsi canonicalCutoff 1 r F.hess_r2 F.radDir F.e₁ = 0 := by
        unfold hessPsi; rw [if_pos (by linarith)]
      have hhessPsi2 : hessPsi canonicalCutoff 1 r F.hess_r2 F.radDir F.e₂ = 0 := by
        unfold hessPsi; rw [if_pos (by linarith)]
      have hgradPsi : gradPsi canonicalCutoff 1 r F.radDir = 0 := by
        unfold gradPsi; rw [hp1, zero_smul]
      have htang0 : tangProj F.e₁ F.e₂ (0 : E3) = 0 := by
        unfold tangProj; simp
      rw [hboxW, hgradPsi, hhessPsi1, hhessPsi2, htang0, hp1_div, hp2]
      simp only [inner_zero_left]
      ring
    · -- On r > 1/2: r > 1/4 and r ≠ 0!
      have hr_gt_half : 1 / 2 < r := lt_of_not_ge hle
      have hr_not_quarter : ¬ r ≤ 1 / 4 := by linarith
      have hr_ne : r ≠ 0 := by linarith
      -- Term 2: inner (gradPsi) H
      have hterm2 : inner ℝ (gradPsi canonicalCutoff 1 r F.radDir) F.H =
          (psiRadial' canonicalCutoff 1 r / r) * inner ℝ (x - x₀) (-(2 / R) • (R⁻¹ • x)) := by
        unfold gradPsi
        rw [inner_smul_left, RCLike.conj_to_real, ← hH_eq, ← hinner_H]
        field_simp [hr_ne]
      -- Term 3: hessPsi(e₁) + hessPsi(e₂)
      have hterm3 : hessPsi canonicalCutoff 1 r F.hess_r2 F.radDir F.e₁ +
          hessPsi canonicalCutoff 1 r F.hess_r2 F.radDir F.e₂ =
          psiRadial'' canonicalCutoff 1 r *
            ((r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) / r ^ 2) +
          (psiRadial' canonicalCutoff 1 r / r) *
            (2 - (r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) / r ^ 2) := by
        unfold hessPsi hessDist
        rw [if_neg (by linarith : ¬ r ≤ (1 : ℝ) / 2), if_neg (by linarith : ¬ r ≤ (1 : ℝ) / 2),
          hhess1, hhess2]
        have hu : (inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2 =
            (r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) / r ^ 2 := by
          rw [← htangSq]; field_simp [hr_ne]
        calc psiRadial'' canonicalCutoff 1 r * (inner ℝ F.radDir F.e₁) ^ 2 +
              psiRadial' canonicalCutoff 1 r * ((2 - 2 * (inner ℝ F.radDir F.e₁) ^ 2) / (2 * r)) +
              (psiRadial'' canonicalCutoff 1 r * (inner ℝ F.radDir F.e₂) ^ 2 +
                psiRadial' canonicalCutoff 1 r * ((2 - 2 * (inner ℝ F.radDir F.e₂) ^ 2) / (2 * r)))
            = psiRadial'' canonicalCutoff 1 r *
                ((inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2) +
              (psiRadial' canonicalCutoff 1 r / r) *
                (2 - ((inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2)) := by
              field_simp [hr_ne]; ring
          _ = _ := by rw [hu]
      -- Term 4: inner (tangProj gradPsi) (tangProj gradW)
      have hterm4 : inner ℝ (tangProj F.e₁ F.e₂ (gradPsi canonicalCutoff 1 r F.radDir))
          (tangProj F.e₁ F.e₂ (gradW 0 r τ F.radDir)) =
          -(psiRadial' canonicalCutoff 1 r / r) * (wKernel 0 r τ / (2 * τ)) *
            (r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) := by
        have he₂e₁ : inner ℝ F.e₂ F.e₁ = 0 := by rw [real_inner_comm]; exact F.he₁₂
        have hstep1 : inner ℝ (tangProj F.e₁ F.e₂ (gradPsi canonicalCutoff 1 r F.radDir))
            (tangProj F.e₁ F.e₂ (gradW 0 r τ F.radDir)) =
            -(psiRadial' canonicalCutoff 1 r / r) * (wKernel 0 r τ / (2 * τ)) *
              (r ^ 2 * ((inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2)) := by
          unfold tangProj gradPsi gradW fQuadDeriv
          simp only [inner_add_left, inner_add_right,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, F.he₁, F.he₂, F.he₁₂, he₂e₁]
          simp only [one_pow, mul_one, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
          have h24 : (2 * r) / (4 * τ) = r / (2 * τ) := by
            calc (2 * r) / (4 * τ) = (2 * r) / (2 * (2 * τ)) := by ring
              _ = r / (2 * τ) := mul_div_mul_left r (2 * τ) two_ne_zero
          rw [h24]
          field_simp [hr_ne]
          ring
        rw [hstep1, htangSq]
      simp only [if_neg hr_not_quarter]
      rw [hboxW, hterm2, hterm3, hterm4]
  · -- Outside r < 1 (so r ≥ 1 ≥ 3/4): psi = 0, psi' = 0, psi'' = 0!
    rw [dif_neg hr]
    unfold smoothBoxStarIntegrand
    have hge : 3 / 4 ≤ r := by linarith
    have hnotq : ¬ r ≤ 1 / 4 := by linarith
    dsimp only []
    change 0 = _
    rw [psiRadial_eq_zero_of_ge hge, psiRadial'_eq_zero_of_ge hge, psiRadial''_eq_zero_of_ge hge]
    simp [if_neg hnotq]

/-! ## Continuity of `psiRadial`, `psiRadial'`, `psiRadial''`, `wKernel`, and Smooth Integrands -/

private lemma continuous_psiRadial : Continuous (psiRadial canonicalCutoff 1) :=
  continuous_iff_continuousAt.mpr fun r =>
    (hasDerivAt_psiRadial canonicalCutoff one_pos r).continuousAt

private lemma continuous_psiRadial' : Continuous (psiRadial' canonicalCutoff 1) :=
  continuous_iff_continuousAt.mpr fun r =>
    (hasDerivAt_psiRadial' canonicalCutoff one_pos r).continuousAt

private lemma continuous_canonPhi'' : Continuous canonPhi'' := by
  -- canonPhi'' is 0 on (-∞, 1/2], 0 on [3/4, ∞), and 16 * hermitePoly''(4(s - 1/2)) on (1/2, 3/4),
  -- matching 0 at both s = 1/2 (u = 0) and s = 3/4 (u = 1)!
  have heq : canonPhi'' = fun s =>
      if s ≤ 1 / 2 then 0
      else if s ≤ 3 / 4 then 16 * hermitePoly'' (4 * (s - 1 / 2))
      else 0 := by
    ext s
    unfold canonPhi''
    by_cases h1 : s ≤ 1 / 2
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : 3 / 4 ≤ s
      · rw [if_pos h2]
        by_cases h3 : s ≤ 3 / 4
        · have hs : s = 3 / 4 := le_antisymm h3 h2
          subst hs
          rw [if_pos (le_refl _)]
          unfold hermitePoly''; norm_num
        · rw [if_neg h3]
      · have h3 : s ≤ 3 / 4 := le_of_not_ge h2
        rw [if_neg h2, if_pos h3]
  rw [heq]
  apply Continuous.if_le continuous_const
  · apply Continuous.if_le
    · unfold hermitePoly''; fun_prop
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · intro s hs
      rw [hs]; unfold hermitePoly''; norm_num
  · exact continuous_id
  · exact continuous_const
  · intro s hs
    rw [hs]
    rw [if_pos (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
    unfold hermitePoly''; norm_num

private lemma continuous_psiRadial'' : Continuous (psiRadial'' canonicalCutoff 1) := by
  unfold psiRadial''
  have hphi : Continuous canonicalCutoff.φ :=
    continuous_iff_continuousAt.mpr fun s => (canonicalCutoff.hasDeriv₁ s).continuousAt
  have hphi' : Continuous canonicalCutoff.φ' :=
    continuous_iff_continuousAt.mpr fun s => (canonicalCutoff.hasDeriv₂ s).continuousAt
  have hphi'' : Continuous canonicalCutoff.φ'' := continuous_canonPhi''
  fun_prop

private lemma continuous_psi1_over_r :
    Continuous (fun r : ℝ => if r ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 r / r) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hlt : r < 3 / 8
  · -- Near r < 3/8, the function is identically 0!
    have hev : (fun s : ℝ => if s ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 s / s)
        =ᶠ[nhds r] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds hlt] with s hs
      split_ifs with h1
      · rfl
      · rw [psiRadial'_eq_zero_of_le (by linarith), zero_div]
    exact continuousAt_const.congr hev.symm
  · -- For r ≥ 3/8 > 1/4, the function equals psiRadial'(s) / s on (1/4, ∞)!
    have hgt : 1 / 4 < r := by linarith
    have hev : (fun s : ℝ => if s ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 s / s)
        =ᶠ[nhds r] (fun s => psiRadial' canonicalCutoff 1 s / s) := by
      filter_upwards [lt_mem_nhds hgt] with s hs
      exact if_neg (not_le.mpr hs)
    have hca : ContinuousAt (fun s => psiRadial' canonicalCutoff 1 s / s) r :=
      (continuous_psiRadial'.continuousAt).div continuousAt_id (by linarith)
    exact hca.congr hev.symm

private lemma continuousOn_wKernel_zero :
    ContinuousOn (fun q : ℝ × ℝ => wKernel 0 q.1 q.2) {q : ℝ × ℝ | 0 < q.2} := by
  unfold wKernel fQuad
  intro q hq
  have hq_pos : 0 < q.2 := hq
  have h4pi : 4 * Real.pi * q.2 ≠ 0 := ne_of_gt (by positivity)
  have h4q : 4 * q.2 ≠ 0 := ne_of_gt (by positivity)
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.mul ?_ ?_
  · exact ((continuousAt_const.mul continuousAt_snd).inv₀ h4pi)
  · simp only [zero_mul, mul_zero, sub_zero, add_zero]
    have hinner : ContinuousAt (fun p : ℝ × ℝ => -(p.1 ^ 2) / (4 * p.2)) q :=
      (continuousAt_fst.pow 2).neg.div (continuousAt_const.mul continuousAt_snd) h4q
    exact ContinuousAt.comp (g := Real.exp) Real.continuous_exp.continuousAt hinner

/-- Joint continuity of `(t, x) ↦ smoothDriftIntegrand x₀ (√(1 - 4 t)) (t₀ - t) x` on
`{q : ℝ × E3 | q.1 < 1 / 8 ∧ q.1 < t₀}`. -/
private lemma continuousOn_smoothDrift_joint (x₀ : E3) (t₀ : ℝ) :
    ContinuousOn
      (fun q : ℝ × E3 => smoothDriftIntegrand x₀ (Real.sqrt (1 - 4 * q.1)) (t₀ - q.1) q.2)
      {q : ℝ × E3 | q.1 < 1 / 8 ∧ q.1 < t₀} := by
  intro q ⟨hq1, hq2⟩
  have hR_pos : 0 < Real.sqrt (1 - 4 * q.1) := Real.sqrt_pos.mpr (by linarith)
  have hτ_pos : 0 < t₀ - q.1 := by linarith
  refine ContinuousAt.continuousWithinAt ?_
  unfold smoothDriftIntegrand psiCutoff
  dsimp only []
  have hR_ca : ContinuousAt (fun p : ℝ × E3 => Real.sqrt (1 - 4 * p.1)) q :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul continuousAt_fst))
  have hRinv_ca : ContinuousAt (fun p : ℝ × E3 => (Real.sqrt (1 - 4 * p.1))⁻¹) q :=
    hR_ca.inv₀ (ne_of_gt hR_pos)
  have hν_ca : ContinuousAt (fun p : ℝ × E3 => (Real.sqrt (1 - 4 * p.1))⁻¹ • p.2) q :=
    hRinv_ca.smul continuousAt_snd
  have hτ_ca : ContinuousAt (fun p : ℝ × E3 => t₀ - p.1) q :=
    continuousAt_const.sub continuousAt_fst
  have hdist_ca : ContinuousAt (fun p : ℝ × E3 => dist x₀ p.2) q :=
    (continuous_const.dist continuous_snd).continuousAt
  have hpsi_ca : ContinuousAt (fun p : ℝ × E3 => psiRadial canonicalCutoff 1 (dist x₀ p.2)) q :=
    continuous_psiRadial.continuousAt.comp hdist_ca
  have hw_ca : ContinuousAt (fun p : ℝ × E3 => wKernel 0 (dist x₀ p.2) (t₀ - p.1)) q := by
    have hopen : IsOpen {r : ℝ × ℝ | 0 < r.2} := isOpen_lt continuous_const continuous_snd
    have hw0 : ContinuousAt (fun r : ℝ × ℝ => wKernel 0 r.1 r.2) (dist x₀ q.2, t₀ - q.1) :=
      (continuousOn_wKernel_zero (dist x₀ q.2, t₀ - q.1) hτ_pos).continuousAt
        (hopen.mem_nhds hτ_pos)
    exact ContinuousAt.comp (g := fun r : ℝ × ℝ => wKernel 0 r.1 r.2)
      (f := fun p : ℝ × E3 => (dist x₀ p.2, t₀ - p.1)) hw0 (hdist_ca.prodMk hτ_ca)
  have hH_ca : ContinuousAt (fun p : ℝ × E3 =>
      (-(2 / Real.sqrt (1 - 4 * p.1))) • ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) q :=
    ((continuousAt_const.div hR_ca (ne_of_gt hR_pos)).neg).smul hν_ca
  have hV_ca : ContinuousAt (fun p : ℝ × E3 =>
      ((1 / (2 * (t₀ - p.1))) * inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) •
        ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) q := by
    have h2τ : 2 * (t₀ - q.1) ≠ 0 := ne_of_gt (by positivity)
    have h1 : ContinuousAt (fun p : ℝ × E3 => 1 / (2 * (t₀ - p.1))) q :=
      continuousAt_const.div (continuousAt_const.mul hτ_ca) h2τ
    have h2 : ContinuousAt (fun p : ℝ × E3 => inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) q :=
      (continuousAt_snd.sub continuousAt_const).inner hν_ca
    exact (h1.mul h2).smul hν_ca
  exact (hpsi_ca.mul (((hH_ca.add hV_ca).norm).pow 2)).mul hw_ca

/-- Joint continuity of `(t, x) ↦ smoothBoxStarIntegrand x₀ (√(1 - 4 t)) (t₀ - t) x` on
`{q : ℝ × E3 | q.1 < 1 / 8 ∧ q.1 < t₀}`. -/
private lemma continuousOn_smoothBoxStar_joint (x₀ : E3) (t₀ : ℝ) :
    ContinuousOn
      (fun q : ℝ × E3 => smoothBoxStarIntegrand x₀ (Real.sqrt (1 - 4 * q.1)) (t₀ - q.1) q.2)
      {q : ℝ × E3 | q.1 < 1 / 8 ∧ q.1 < t₀} := by
  -- Note: in smoothBoxStarIntegrand, tangUnitSq has `if r ≤ 1/4 then 0 else tangSq / r^2`,
  -- which is multiplied by `psiRadial''` (vanishes for r ≤ 1/2!) and `psi1_over_r` (vanishes for r ≤ 1/2!).
  -- Let's check that `psiRadial'' * tangUnitSq` and `psi1_over_r * (2 - tangUnitSq)` are continuous at ALL q!
  intro q ⟨hq1, hq2⟩
  have hR_pos : 0 < Real.sqrt (1 - 4 * q.1) := Real.sqrt_pos.mpr (by linarith)
  have hτ_pos : 0 < t₀ - q.1 := by linarith
  refine ContinuousAt.continuousWithinAt ?_
  unfold smoothBoxStarIntegrand
  dsimp only []
  have hR_ca : ContinuousAt (fun p : ℝ × E3 => Real.sqrt (1 - 4 * p.1)) q :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul continuousAt_fst))
  have hRinv_ca : ContinuousAt (fun p : ℝ × E3 => (Real.sqrt (1 - 4 * p.1))⁻¹) q :=
    hR_ca.inv₀ (ne_of_gt hR_pos)
  have hν_ca : ContinuousAt (fun p : ℝ × E3 => (Real.sqrt (1 - 4 * p.1))⁻¹ • p.2) q :=
    hRinv_ca.smul continuousAt_snd
  have hτ_ca : ContinuousAt (fun p : ℝ × E3 => t₀ - p.1) q :=
    continuousAt_const.sub continuousAt_fst
  have hdist_ca : ContinuousAt (fun p : ℝ × E3 => dist x₀ p.2) q :=
    (continuous_const.dist continuous_snd).continuousAt
  have hpsi_ca : ContinuousAt (fun p : ℝ × E3 => psiRadial canonicalCutoff 1 (dist x₀ p.2)) q :=
    continuous_psiRadial.continuousAt.comp hdist_ca
  have hpsi1_ca : ContinuousAt (fun p : ℝ × E3 =>
      if dist x₀ p.2 ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 (dist x₀ p.2) / dist x₀ p.2) q :=
    continuous_psi1_over_r.continuousAt.comp hdist_ca
  have hτ_ne : t₀ - q.1 ≠ 0 := ne_of_gt hτ_pos
  have h2τ_ne : 2 * (t₀ - q.1) ≠ 0 := ne_of_gt (by positivity)
  have h4τ2_ne : 4 * (t₀ - q.1) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hw_ca : ContinuousAt (fun p : ℝ × E3 => wKernel 0 (dist x₀ p.2) (t₀ - p.1)) q := by
    have hopen : IsOpen {r : ℝ × ℝ | 0 < r.2} := isOpen_lt continuous_const continuous_snd
    have hw0 : ContinuousAt (fun r : ℝ × ℝ => wKernel 0 r.1 r.2) (dist x₀ q.2, t₀ - q.1) :=
      (continuousOn_wKernel_zero (dist x₀ q.2, t₀ - q.1) hτ_pos).continuousAt
        (hopen.mem_nhds hτ_pos)
    exact ContinuousAt.comp (g := fun r : ℝ × ℝ => wKernel 0 r.1 r.2)
      (f := fun p : ℝ × E3 => (dist x₀ p.2, t₀ - p.1)) hw0 (hdist_ca.prodMk hτ_ca)
  have hH_ca : ContinuousAt (fun p : ℝ × E3 =>
      (-(2 / Real.sqrt (1 - 4 * p.1))) • ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) q :=
    ((continuousAt_const.div hR_ca (ne_of_gt hR_pos)).neg).smul hν_ca
  have hxrel_ca : ContinuousAt (fun p : ℝ × E3 => p.2 - x₀) q :=
    continuousAt_snd.sub continuousAt_const
  have htangSq_ca : ContinuousAt (fun p : ℝ × E3 =>
      (dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2) q :=
    (hdist_ca.pow 2).sub ((hxrel_ca.inner hν_ca).pow 2)
  have hdtw_ca : ContinuousAt (fun p : ℝ × E3 =>
      (1 / (t₀ - p.1) - (dist x₀ p.2) ^ 2 / (4 * (t₀ - p.1) ^ 2)) *
        wKernel 0 (dist x₀ p.2) (t₀ - p.1)) q :=
    ((continuousAt_const.div hτ_ca hτ_ne).sub
      ((hdist_ca.pow 2).div (continuousAt_const.mul (hτ_ca.pow 2)) h4τ2_ne)).mul hw_ca
  have htrw_ca : ContinuousAt (fun p : ℝ × E3 =>
      (((dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2) /
          (4 * (t₀ - p.1) ^ 2) - 1 / (t₀ - p.1)) *
        wKernel 0 (dist x₀ p.2) (t₀ - p.1)) q :=
    ((htangSq_ca.div (continuousAt_const.mul (hτ_ca.pow 2)) h4τ2_ne).sub
      (continuousAt_const.div hτ_ca hτ_ne)).mul hw_ca
  have hgwH_ca : ContinuousAt (fun p : ℝ × E3 =>
      -(1 / (2 * (t₀ - p.1))) * wKernel 0 (dist x₀ p.2) (t₀ - p.1) *
        inner ℝ (p.2 - x₀) ((-(2 / Real.sqrt (1 - 4 * p.1))) • ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2))) q :=
    (((continuousAt_const.div (continuousAt_const.mul hτ_ca) h2τ_ne).neg).mul hw_ca).mul
      (hxrel_ca.inner hH_ca)
  have hboxW_ca : ContinuousAt (fun p : ℝ × E3 =>
      -((1 / (t₀ - p.1) - (dist x₀ p.2) ^ 2 / (4 * (t₀ - p.1) ^ 2)) *
          wKernel 0 (dist x₀ p.2) (t₀ - p.1)) -
        ((((dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2) /
            (4 * (t₀ - p.1) ^ 2) - 1 / (t₀ - p.1)) *
          wKernel 0 (dist x₀ p.2) (t₀ - p.1)) -
        2 * (-(1 / (2 * (t₀ - p.1))) * wKernel 0 (dist x₀ p.2) (t₀ - p.1) *
          inner ℝ (p.2 - x₀) ((-(2 / Real.sqrt (1 - 4 * p.1))) • ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2))) +
        ‖(-(2 / Real.sqrt (1 - 4 * p.1))) • ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)‖ ^ 2 *
          wKernel 0 (dist x₀ p.2) (t₀ - p.1)) q :=
    (((hdtw_ca.neg.sub htrw_ca).sub (continuousAt_const.mul hgwH_ca)).add
      (((hH_ca.norm).pow 2).mul hw_ca))
  -- Check continuity of tr_hessPsi at q (splitting on dist x₀ q.2 < 3/8 vs ≥ 3/8)!
  have htrPsi_ca : ContinuousAt (fun p : ℝ × E3 =>
      psiRadial'' canonicalCutoff 1 (dist x₀ p.2) *
        (if dist x₀ p.2 ≤ 1 / 4 then 0
         else ((dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2) /
           (dist x₀ p.2) ^ 2) +
      (if dist x₀ p.2 ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 (dist x₀ p.2) / dist x₀ p.2) *
        (2 - (if dist x₀ p.2 ≤ 1 / 4 then 0
              else ((dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2) /
                (dist x₀ p.2) ^ 2))) q := by
    by_cases hlt : dist x₀ q.2 < 3 / 8
    · -- Identically 0 near q because psiRadial' and psiRadial'' vanish on r ≤ 1/2!
      have hev : (fun p : ℝ × E3 =>
          psiRadial'' canonicalCutoff 1 (dist x₀ p.2) *
            (if dist x₀ p.2 ≤ 1 / 4 then 0
             else ((dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2) /
               (dist x₀ p.2) ^ 2) +
          (if dist x₀ p.2 ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 (dist x₀ p.2) / dist x₀ p.2) *
            (2 - (if dist x₀ p.2 ≤ 1 / 4 then 0
                  else ((dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2) /
                    (dist x₀ p.2) ^ 2))) =ᶠ[nhds q] (fun _ => 0) := by
        filter_upwards [hdist_ca.eventually (gt_mem_nhds hlt)] with p hp
        have hle : dist x₀ p.2 ≤ 1 / 2 := by linarith
        have hp1 : psiRadial' canonicalCutoff 1 (dist x₀ p.2) = 0 := psiRadial'_eq_zero_of_le hle
        have hp2 : psiRadial'' canonicalCutoff 1 (dist x₀ p.2) = 0 := by
          unfold psiRadial''
          simp only [div_one, one_pow]
          rw [radialCutoff_deriv_zero_of_le canonicalCutoff hle]
          have hphi'' : canonicalCutoff.φ'' (dist x₀ p.2) = 0 := by
            change canonPhi'' (dist x₀ p.2) = 0; unfold canonPhi''; rw [if_pos hle]
          rw [hphi'']; ring
        rw [hp1, hp2]
        split_ifs <;> ring
      exact continuousAt_const.congr hev.symm
    · have hgt : 1 / 4 < dist x₀ q.2 := by linarith
      have htu_ca : ContinuousAt (fun p : ℝ × E3 =>
          if dist x₀ p.2 ≤ 1 / 4 then 0
          else ((dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2) /
            (dist x₀ p.2) ^ 2) q := by
        have hev : (fun p : ℝ × E3 =>
            if dist x₀ p.2 ≤ 1 / 4 then 0
            else ((dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2) /
              (dist x₀ p.2) ^ 2) =ᶠ[nhds q]
            (fun p : ℝ × E3 =>
              ((dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2) /
                (dist x₀ p.2) ^ 2) := by
          filter_upwards [hdist_ca.eventually (lt_mem_nhds hgt)] with p hp
          exact if_neg (not_le.mpr hp)
        have hr2_ne : (dist x₀ q.2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
        exact (htangSq_ca.div (hdist_ca.pow 2) hr2_ne).congr hev.symm
      have hpsi2_ca : ContinuousAt (fun p : ℝ × E3 => psiRadial'' canonicalCutoff 1 (dist x₀ p.2)) q :=
        continuous_psiRadial''.continuousAt.comp hdist_ca
      exact (hpsi2_ca.mul htu_ca).add (hpsi1_ca.mul (continuousAt_const.sub htu_ca))
  have higpH_ca : ContinuousAt (fun p : ℝ × E3 =>
      (if dist x₀ p.2 ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 (dist x₀ p.2) / dist x₀ p.2) *
        inner ℝ (p.2 - x₀) ((-(2 / Real.sqrt (1 - 4 * p.1))) • ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2))) q :=
    hpsi1_ca.mul (hxrel_ca.inner hH_ca)
  have hitang_ca : ContinuousAt (fun p : ℝ × E3 =>
      -(if dist x₀ p.2 ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 (dist x₀ p.2) / dist x₀ p.2) *
        (wKernel 0 (dist x₀ p.2) (t₀ - p.1) / (2 * (t₀ - p.1))) *
        ((dist x₀ p.2) ^ 2 - (inner ℝ (p.2 - x₀) ((Real.sqrt (1 - 4 * p.1))⁻¹ • p.2)) ^ 2)) q :=
    ((hpsi1_ca.neg).mul (hw_ca.div (continuousAt_const.mul hτ_ca) h2τ_ne)).mul htangSq_ca
  exact (((hpsi_ca.mul hboxW_ca).sub ((continuousAt_const.mul higpH_ca).mul hw_ca)).sub
    (htrPsi_ca.mul hw_ca)).sub (continuousAt_const.mul hitang_ca)

/-! ## Pullback and Integrability Helpers for `sphereSurfaceMeasure` -/

/-- Almost-everywhere membership `‖x‖^2 = R^2` under `sphereSurfaceMeasure R`. -/
private lemma ae_sphereSurfaceMeasure_norm_sq (R : ℝ) :
    ∀ᵐ x ∂(sphereSurfaceMeasure R), ‖x‖ ^ 2 = R ^ 2 := by
  unfold sphereSurfaceMeasure
  have hms : MeasurableSet {x : E3 | ‖x‖ ^ 2 = R ^ 2} :=
    (isClosed_eq ((continuous_norm).pow 2) continuous_const).measurableSet
  exact (ae_map_iff (continuous_sphereParam R).aemeasurable hms).mpr
    (Filter.Eventually.of_forall (sphereParam_norm_sq R))

/-- Every continuous function `g : E3 → ℝ` is integrable against `sphereSurfaceMeasure R`
(`R > 0`) and pulls back cleanly to `∫ p in sphereBox, (R^2 * sin p.1) * g (sphereParam R p)`. -/
private lemma integrable_and_integral_sphereSurfaceMeasure {R : ℝ} (hR : 0 < R)
    {g : E3 → ℝ} (hg : Continuous g) :
    Integrable g (sphereSurfaceMeasure R) ∧
      ∫ x, g x ∂(sphereSurfaceMeasure R) =
        ∫ p in sphereBox, (R ^ 2 * Real.sin p.1) * g (sphereParam R p) ∂volume := by
  -- Pull back to compact rectangle K = [0, π] × [0, 2π] to get uniform bound on g (sphereParam R p)!
  let K : Set (ℝ × ℝ) := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_nonempty : K.Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, le_of_lt Real.pi_pos⟩, ⟨le_rfl, by positivity⟩⟩⟩
  have hcomp_cont : Continuous (fun p : ℝ × ℝ => g (sphereParam R p)) :=
    hg.comp (continuous_sphereParam R)
  obtain ⟨p_max, _, hp_max⟩ :=
    hK_compact.exists_isMaxOn hK_nonempty hcomp_cont.norm.continuousOn
  set M := ‖g (sphereParam R p_max)‖
  have hsub : sphereBox ⊆ K :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  -- Show Integrable g (sphereSurfaceMeasure R) via finite measure + uniform bound on sphereParam(sphereBox)!
  have hfin : IsFiniteMeasure (sphereSurfaceMeasure R) := by
    constructor
    rw [sphereSurfaceMeasure_univ_eq hR]
    exact ENNReal.ofReal_lt_top
  have hae_bound : ∀ᵐ x ∂(sphereSurfaceMeasure R), ‖g x‖ ≤ M := by
    -- Pull back via ae_map_iff!
    unfold sphereSurfaceMeasure
    have hms : MeasurableSet {x : E3 | ‖g x‖ ≤ M} :=
      (isClosed_le hg.norm continuous_const).measurableSet
    rw [ae_map_iff (continuous_sphereParam R).aemeasurable hms]
    unfold sphereDensityMeasure
    have hdm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (R ^ 2 * Real.sin p.1)) :=
      (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).measurable.ennreal_ofReal
    rw [ae_withDensity_iff hdm]
    filter_upwards [ae_restrict_mem measurableSet_sphereBox] with p hp _
    exact hp_max (hsub hp)
  have hint_g : Integrable g (sphereSurfaceMeasure R) :=
    Integrable.of_bound hg.aestronglyMeasurable M hae_bound
  refine ⟨hint_g, ?_⟩
  -- Compute integral via integral_map and integral_withDensity_eq_integral_smul!
  unfold sphereSurfaceMeasure
  rw [integral_map (continuous_sphereParam R).aemeasurable hg.aestronglyMeasurable]
  unfold sphereDensityMeasure
  -- Express ENNReal.ofReal (R^2 * sin p.1) as ↑(Real.toNNReal (R^2 * sin p.1))
  let ρ : ℝ × ℝ → NNReal := fun p => Real.toNNReal (R ^ 2 * Real.sin p.1)
  have hρ_meas : Measurable ρ :=
    (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).measurable.real_toNNReal
  have hd_eq : (fun p : ℝ × ℝ => ENNReal.ofReal (R ^ 2 * Real.sin p.1)) =
      (fun p : ℝ × ℝ => (ρ p : ENNReal)) := by
    ext p; rfl
  rw [hd_eq, integral_withDensity_eq_integral_smul hρ_meas]
  refine setIntegral_congr_ae measurableSet_sphereBox ?_
  filter_upwards with p hp
  have hnn : 0 ≤ R ^ 2 * Real.sin p.1 :=
    mul_nonneg (sq_nonneg R) (le_of_lt (Real.sin_pos_of_mem_Ioo hp.1))
  change (Real.toNNReal (R ^ 2 * Real.sin p.1) : ℝ) * g (sphereParam R p) = _
  rw [Real.coe_toNNReal _ hnn]

/-- Slice integrability of `ψ w`, drift dissipation, and `□^*(ψ w)` on `shrinkingSphereMu t`. -/
theorem shrinkingSphere_slice_integrable (x₀ : E3) (t₀ t : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) (1 / 8)) (hlt : t < t₀) :
    Integrable (fun x => psiCutoff canonicalCutoff 1 x₀ x * wKernel 0 (dist x₀ x) (t₀ - t))
      (shrinkingSphereMu t) ∧
    Integrable
      (fun x => if _h : dist x₀ x < 1 then
          psiCutoff canonicalCutoff 1 x₀ x *
            ‖(shrinkingSphereFrameTotal x₀ x t).H + VDrift (t₀ - t) (shrinkingSphereFrameTotal x₀ x t)‖ ^ 2 *
            wKernel 0 (dist x₀ x) (t₀ - t)
        else 0) (shrinkingSphereMu t) ∧
    Integrable
      (fun x => if _h : dist x₀ x < 1 then
          boxStarPsiW canonicalCutoff (shrinkingSphereFrameTotal x₀ x t) (t₀ - t)
        else 0) (shrinkingSphereMu t) := by
  set R := Real.sqrt (1 - 4 * t)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [ht.2])
  have hR_sq : R ^ 2 = 1 - 4 * t := Real.sq_sqrt (by linarith [ht.2])
  have hτ_pos : 0 < t₀ - t := by linarith
  have hopen : IsOpen {q : ℝ × E3 | q.1 < 1 / 8 ∧ q.1 < t₀} :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_fst continuous_const)
  -- 1. psiCutoff * wKernel is continuous on E3
  have hcont1 : Continuous (fun x : E3 =>
      psiCutoff canonicalCutoff 1 x₀ x * wKernel 0 (dist x₀ x) (t₀ - t)) := by
    unfold psiCutoff
    refine (continuous_psiRadial.comp (continuous_const.dist continuous_id)).mul ?_
    have hw : Continuous (fun r : ℝ => wKernel 0 r (t₀ - t)) := by
      unfold wKernel fQuad
      simp only [zero_mul, mul_zero, sub_zero, add_zero]
      exact continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))
    exact hw.comp (continuous_const.dist continuous_id)
  have hint1 : Integrable (fun x => psiCutoff canonicalCutoff 1 x₀ x * wKernel 0 (dist x₀ x) (t₀ - t))
      (shrinkingSphereMu t) :=
    (integrable_and_integral_sphereSurfaceMeasure hR_pos hcont1).1
  -- 2. smoothDriftIntegrand is continuous in x and agrees a.e. on shrinkingSphereMu t
  have hcont2 : Continuous (fun x : E3 => smoothDriftIntegrand x₀ R (t₀ - t) x) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hca := (continuousOn_smoothDrift_joint x₀ t₀ (t, x) ⟨ht.2, hlt⟩).continuousAt
      (hopen.mem_nhds ⟨ht.2, hlt⟩)
    exact hca.comp (Continuous.prodMk continuous_const continuous_id).continuousAt
  have hint2_smooth : Integrable (fun x => smoothDriftIntegrand x₀ R (t₀ - t) x)
      (shrinkingSphereMu t) :=
    (integrable_and_integral_sphereSurfaceMeasure hR_pos hcont2).1
  have hae2 : (fun x => smoothDriftIntegrand x₀ R (t₀ - t) x) =ᵐ[shrinkingSphereMu t]
      (fun x => if _h : dist x₀ x < 1 then
          psiCutoff canonicalCutoff 1 x₀ x *
            ‖(shrinkingSphereFrameTotal x₀ x t).H + VDrift (t₀ - t) (shrinkingSphereFrameTotal x₀ x t)‖ ^ 2 *
            wKernel 0 (dist x₀ x) (t₀ - t)
        else 0) := by
    filter_upwards [ae_sphereSurfaceMeasure_norm_sq R] with x hx
    rw [hR_sq] at hx
    exact (smoothDriftIntegrand_eq_on_sphere x₀ t₀ t ht x hx).symm
  -- 3. smoothBoxStarIntegrand is continuous in x and agrees a.e. on shrinkingSphereMu t
  have hcont3 : Continuous (fun x : E3 => smoothBoxStarIntegrand x₀ R (t₀ - t) x) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hca := (continuousOn_smoothBoxStar_joint x₀ t₀ (t, x) ⟨ht.2, hlt⟩).continuousAt
      (hopen.mem_nhds ⟨ht.2, hlt⟩)
    exact hca.comp (Continuous.prodMk continuous_const continuous_id).continuousAt
  have hint3_smooth : Integrable (fun x => smoothBoxStarIntegrand x₀ R (t₀ - t) x)
      (shrinkingSphereMu t) :=
    (integrable_and_integral_sphereSurfaceMeasure hR_pos hcont3).1
  have hae3 : (fun x => smoothBoxStarIntegrand x₀ R (t₀ - t) x) =ᵐ[shrinkingSphereMu t]
      (fun x => if _h : dist x₀ x < 1 then
          boxStarPsiW canonicalCutoff (shrinkingSphereFrameTotal x₀ x t) (t₀ - t)
        else 0) := by
    filter_upwards [ae_sphereSurfaceMeasure_norm_sq R] with x hx
    rw [hR_sq] at hx
    exact (smoothBoxStarIntegrand_eq_on_sphere x₀ t₀ t ht x hx).symm
  exact ⟨hint1, hint2_smooth.congr hae2, hint3_smooth.congr hae3⟩

/-- Helper: if `G : ℝ × E3 → ℝ` is continuous on `{q | q.1 < 1/8 ∧ q.1 < t₀}`, then
`t ↦ ∫ p in sphereBox, ((1 - 4 t) * sin p.1) * G (t, sphereParam (√(1 - 4 t)) p)` is continuous
on `[t₀ - τ₂, t₀ - τ₁]`. -/
private lemma continuousOn_pulledBack_sliceIntegral {G : ℝ × E3 → ℝ} {t₀ τ₁ τ₂ : ℝ}
    (hτ1 : 0 < τ₁) (hτ12 : τ₁ < τ₂)
    (hI : Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ Set.Ico (0 : ℝ) (1 / 8))
    (hG : ContinuousOn G {q : ℝ × E3 | q.1 < 1 / 8 ∧ q.1 < t₀}) :
    ContinuousOn
      (fun t => ∫ p in sphereBox,
        ((1 - 4 * t) * Real.sin p.1) * G (t, sphereParam (Real.sqrt (1 - 4 * t)) p) ∂volume)
      (Set.Icc (t₀ - τ₂) (t₀ - τ₁)) := by
  let J := Set.Icc (t₀ - τ₂) (t₀ - τ₁)
  let K : Set (ℝ × ℝ) := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)
  let F : ℝ → (ℝ × ℝ) → ℝ := fun t p =>
    ((1 - 4 * t) * Real.sin p.1) * G (t, sphereParam (Real.sqrt (1 - 4 * t)) p)
  -- Uncurried F is continuous on compact J ×ˢ K!
  have hJK_compact : IsCompact (J ×ˢ K) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hJK_nonempty : (J ×ˢ K).Nonempty :=
    ⟨(t₀ - τ₂, (0, 0)), ⟨⟨le_rfl, le_of_lt (by linarith)⟩,
      ⟨⟨le_rfl, le_of_lt Real.pi_pos⟩, ⟨le_rfl, by positivity⟩⟩⟩⟩
  have hFunc_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2) (J ×ˢ K) := by
    have hmap : Continuous (fun q : ℝ × (ℝ × ℝ) =>
        (q.1, sphereParam (Real.sqrt (1 - 4 * q.1)) q.2)) :=
      Continuous.prodMk continuous_fst
        (continuous_sphereParam_joint.comp
          (Continuous.prodMk
            (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul continuous_fst)))
            continuous_snd))
    have hmapsTo : Set.MapsTo (fun q : ℝ × (ℝ × ℝ) =>
        (q.1, sphereParam (Real.sqrt (1 - 4 * q.1)) q.2))
        (J ×ˢ K) {r : ℝ × E3 | r.1 < 1 / 8 ∧ r.1 < t₀} := by
      intro q hq
      have ht := hI hq.1
      exact ⟨ht.2, by linarith [hq.1.2]⟩
    have hG_comp : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
        G (q.1, sphereParam (Real.sqrt (1 - 4 * q.1)) q.2)) (J ×ˢ K) :=
      hG.comp hmap.continuousOn hmapsTo
    have hpref : Continuous (fun q : ℝ × (ℝ × ℝ) => (1 - 4 * q.1) * Real.sin q.2.1) :=
      (continuous_const.sub (continuous_const.mul continuous_fst)).mul
        (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
    exact hpref.continuousOn.mul hG_comp
  obtain ⟨q_max, _, hq_max⟩ :=
    hJK_compact.exists_isMaxOn hJK_nonempty hFunc_cont.norm
  set B := ‖F q_max.1 q_max.2‖
  have hsub : sphereBox ⊆ K := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hfin_box : IsFiniteMeasure (volume.restrict sphereBox) := by
    constructor
    rw [Measure.restrict_apply_univ]
    unfold sphereBox
    change (volume.prod volume) (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) < ⊤
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine continuousOn_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
  · intro t ht
    have hFt : Continuous (F t) := by
      have hopen : IsOpen {r : ℝ × E3 | r.1 < 1 / 8 ∧ r.1 < t₀} :=
        (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_fst continuous_const)
      rw [continuous_iff_continuousAt]
      intro p
      have h1 : ContinuousAt (fun p' : ℝ × ℝ => (1 - 4 * t) * Real.sin p'.1) p :=
        ((continuous_const.mul (Real.continuous_sin.comp continuous_fst)) :
          Continuous (fun p' : ℝ × ℝ => (1 - 4 * t) * Real.sin p'.1)).continuousAt
      have h2 : ContinuousAt (fun p' : ℝ × ℝ => G (t, sphereParam (Real.sqrt (1 - 4 * t)) p')) p := by
        have hmem : (t, sphereParam (Real.sqrt (1 - 4 * t)) p) ∈ {r : ℝ × E3 | r.1 < 1 / 8 ∧ r.1 < t₀} :=
          ⟨(hI ht).2, by linarith [ht.2]⟩
        have hG_ca : ContinuousAt G (t, sphereParam (Real.sqrt (1 - 4 * t)) p) :=
          (hG _ hmem).continuousAt (hopen.mem_nhds hmem)
        have hsp_ca : ContinuousAt (fun p' : ℝ × ℝ => (t, sphereParam (Real.sqrt (1 - 4 * t)) p')) p :=
          continuousAt_const.prodMk (continuous_sphereParam (Real.sqrt (1 - 4 * t))).continuousAt
        exact ContinuousAt.comp (g := G)
          (f := fun p' : ℝ × ℝ => (t, sphereParam (Real.sqrt (1 - 4 * t)) p')) hG_ca hsp_ca
      exact h1.mul h2
    exact hFt.aestronglyMeasurable
  · intro t ht
    filter_upwards [ae_restrict_mem measurableSet_sphereBox] with p hp
    have hmem : (t, p) ∈ J ×ˢ K := ⟨ht, hsub hp⟩
    exact hq_max hmem
  · filter_upwards [ae_restrict_mem measurableSet_sphereBox] with p hp
    intro t ht
    have hmem : (t, p) ∈ J ×ˢ K := ⟨ht, hsub hp⟩
    have h1 : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2) (J ×ˢ K) (t, p) :=
      hFunc_cont (t, p) hmem
    have h2 : ContinuousWithinAt (fun s : ℝ => (s, p)) J t :=
      (Continuous.prodMk continuous_id continuous_const).continuousWithinAt
    exact ContinuousWithinAt.comp (g := fun q : ℝ × (ℝ × ℝ) => F q.1 q.2)
      (f := fun s : ℝ => (s, p)) h1 h2 (fun s hs => ⟨hs, hsub hp⟩)

/-- Time integrability of the drift and `□^*(ψ w)` slice integrals over `[t₀ - τ₂, t₀ - τ₁]`. -/
theorem shrinkingSphere_time_integrable (x₀ : E3) (t₀ τ₁ τ₂ : ℝ)
    (hτ1 : 0 < τ₁) (hτ12 : τ₁ < τ₂) (hτ2 : τ₂ ≤ 1)
    (hI : Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ Set.Ico (0 : ℝ) (1 / 8)) :
    IntervalIntegrable
      (fun t => ∫ x,
        (if _h : dist x₀ x < 1 then
          psiCutoff canonicalCutoff 1 x₀ x *
            ‖(shrinkingSphereFrameTotal x₀ x t).H + VDrift (t₀ - t) (shrinkingSphereFrameTotal x₀ x t)‖ ^ 2 *
            wKernel 0 (dist x₀ x) (t₀ - t)
        else 0) ∂(shrinkingSphereMu t))
      volume (t₀ - τ₂) (t₀ - τ₁) ∧
    IntervalIntegrable
      (fun t => ∫ x,
        (if _h : dist x₀ x < 1 then
          boxStarPsiW canonicalCutoff (shrinkingSphereFrameTotal x₀ x t) (t₀ - t)
        else 0) ∂(shrinkingSphereMu t))
      volume (t₀ - τ₂) (t₀ - τ₁) := by
  have huIcc : Set.uIcc (t₀ - τ₂) (t₀ - τ₁) = Set.Icc (t₀ - τ₂) (t₀ - τ₁) :=
    Set.uIcc_of_le (by linarith)
  have hopen : IsOpen {q : ℝ × E3 | q.1 < 1 / 8 ∧ q.1 < t₀} :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_fst continuous_const)
  constructor
  · -- Drift time integrability via ContinuousOn.intervalIntegrable
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    have hcont := continuousOn_pulledBack_sliceIntegral hτ1 hτ12 hI
      (continuousOn_smoothDrift_joint x₀ t₀)
    refine hcont.congr ?_
    intro t ht
    have htI := hI ht
    have hlt : t < t₀ := by linarith [ht.2]
    set R := Real.sqrt (1 - 4 * t)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [htI.2])
    have hR_sq : R ^ 2 = 1 - 4 * t := Real.sq_sqrt (by linarith [htI.2])
    have hae : (fun x => if _h : dist x₀ x < 1 then
          psiCutoff canonicalCutoff 1 x₀ x *
            ‖(shrinkingSphereFrameTotal x₀ x t).H + VDrift (t₀ - t) (shrinkingSphereFrameTotal x₀ x t)‖ ^ 2 *
            wKernel 0 (dist x₀ x) (t₀ - t)
        else 0) =ᵐ[shrinkingSphereMu t]
        (fun x => smoothDriftIntegrand x₀ R (t₀ - t) x) := by
      filter_upwards [ae_sphereSurfaceMeasure_norm_sq R] with x hx
      rw [hR_sq] at hx
      exact smoothDriftIntegrand_eq_on_sphere x₀ t₀ t htI x hx
    have hcont_x : Continuous (fun x : E3 => smoothDriftIntegrand x₀ R (t₀ - t) x) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact ((continuousOn_smoothDrift_joint x₀ t₀ (t, x) ⟨htI.2, hlt⟩).continuousAt
        (hopen.mem_nhds ⟨htI.2, hlt⟩)).comp
        (Continuous.prodMk continuous_const continuous_id).continuousAt
    dsimp only []
    rw [integral_congr_ae hae]
    unfold shrinkingSphereMu
    rw [(integrable_and_integral_sphereSurfaceMeasure hR_pos hcont_x).2, hR_sq]
  · -- BoxStar time integrability via ContinuousOn.intervalIntegrable
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    have hcont := continuousOn_pulledBack_sliceIntegral hτ1 hτ12 hI
      (continuousOn_smoothBoxStar_joint x₀ t₀)
    refine hcont.congr ?_
    intro t ht
    have htI := hI ht
    have hlt : t < t₀ := by linarith [ht.2]
    set R := Real.sqrt (1 - 4 * t)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [htI.2])
    have hR_sq : R ^ 2 = 1 - 4 * t := Real.sq_sqrt (by linarith [htI.2])
    have hae : (fun x => if _h : dist x₀ x < 1 then
          boxStarPsiW canonicalCutoff (shrinkingSphereFrameTotal x₀ x t) (t₀ - t)
        else 0) =ᵐ[shrinkingSphereMu t]
        (fun x => smoothBoxStarIntegrand x₀ R (t₀ - t) x) := by
      filter_upwards [ae_sphereSurfaceMeasure_norm_sq R] with x hx
      rw [hR_sq] at hx
      exact smoothBoxStarIntegrand_eq_on_sphere x₀ t₀ t htI x hx
    have hcont_x : Continuous (fun x : E3 => smoothBoxStarIntegrand x₀ R (t₀ - t) x) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact ((continuousOn_smoothBoxStar_joint x₀ t₀ (t, x) ⟨htI.2, hlt⟩).continuousAt
        (hopen.mem_nhds ⟨htI.2, hlt⟩)).comp
        (Continuous.prodMk continuous_const continuous_id).continuousAt
    dsimp only []
    rw [integral_congr_ae hae]
    unfold shrinkingSphereMu
    rw [(integrable_and_integral_sphereSurfaceMeasure hR_pos hcont_x).2, hR_sq]

/-! ## Proof of `shrinkingSphere_brakke_psiW` via Spherical Coordinates and 1D FTC -/

/-- Unit radial direction `ω(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
private def sphereOmega (p : ℝ × ℝ) : E3 :=
  vec3 (Real.sin p.1 * Real.cos p.2) (Real.sin p.1 * Real.sin p.2) (Real.cos p.1)

/-- Unit polar tangent vector `e_θ(θ, φ) = (cos θ cos φ, cos θ sin φ, -sin θ)`. -/
private def sphereETheta (p : ℝ × ℝ) : E3 :=
  vec3 (Real.cos p.1 * Real.cos p.2) (Real.cos p.1 * Real.sin p.2) (-Real.sin p.1)

/-- Unit azimuthal tangent vector `e_φ(φ) = (-sin φ, cos φ, 0)`. -/
private def sphereEPhi (φ : ℝ) : E3 :=
  vec3 (-Real.sin φ) (Real.cos φ) 0

private lemma continuous_sphereOmega : Continuous sphereOmega := by
  refine continuous_vec3.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  · exact Real.continuous_cos.comp continuous_fst

private lemma continuous_sphereETheta : Continuous sphereETheta := by
  refine continuous_vec3.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · exact (Real.continuous_cos.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_cos.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  · exact (Real.continuous_sin.comp continuous_fst).neg

private lemma continuous_sphereEPhi : Continuous sphereEPhi :=
  continuous_vec3.comp (Continuous.prodMk Real.continuous_sin.neg
    (Continuous.prodMk Real.continuous_cos continuous_const))

/-- Ambient test function `u(x, τ) = ψ_{x₀}(x) w(dist x₀ x, τ)` (`K₀ = 0, r₀ = 1`). -/
private def psiWVal (x₀ : E3) (τ : ℝ) (x : E3) : ℝ :=
  psiRadial canonicalCutoff 1 (dist x₀ x) * wKernel 0 (dist x₀ x) τ

/-- Radial derivative coefficient `c_1(r, τ) := (ψ'(r)/r) w(r, τ) - ψ(r) w(r, τ)/(2 τ)` so that
`∇_x u(x, τ) = c_1(dist x₀ x, τ) • (x - x₀)` globally on `E3` (including at `x = x₀`). -/
private def psiWCoeff1 (τ r : ℝ) : ℝ :=
  (if r ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r / r) * wKernel 0 r τ -
    psiRadial canonicalCutoff 1 r * (wKernel 0 r τ / (2 * τ))

/-- Second radial coefficient `c_2(r, τ)` so that for any `v ∈ E3`,
`Hess_x u(v, v) = c_1(r, τ) ‖v‖^2 + c_2(r, τ) ⟨x - x₀, v⟩^2` globally on `E3`. -/
private def psiWCoeff2 (τ r : ℝ) : ℝ :=
  let w := wKernel 0 r τ
  let psi := psiRadial canonicalCutoff 1 r
  let p1 := if r ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 r / r
  let p2 := if r ≤ 1 / 4 then (0 : ℝ) else
    (psiRadial'' canonicalCutoff 1 r - p1) / r ^ 2
  p2 * w - p1 * (w / τ) + psi * (w / (4 * τ ^ 2))

/-- Ambient spatial gradient `∇_x u(x, τ) = c_1(dist x₀ x, τ) • (x - x₀)`. -/
private def psiWGrad (x₀ : E3) (τ : ℝ) (x : E3) : E3 :=
  psiWCoeff1 τ (dist x₀ x) • (x - x₀)

/-- Total `t`-derivative of `(1 - 4 t) * u(Φ_{√(1 - 4 t)}(p), t₀ - t)` at `(t, p)`. -/
private def pulledBackTimeDeriv (x₀ : E3) (t₀ t : ℝ) (p : ℝ × ℝ) : ℝ :=
  let R := Real.sqrt (1 - 4 * t)
  let τ := t₀ - t
  let x := sphereParam R p
  let r := dist x₀ x
  let dt_u := psiRadial canonicalCutoff 1 r *
    ((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ)
  (-4) * psiWVal x₀ τ x +
    (1 - 4 * t) * (dt_u + inner ℝ (psiWGrad x₀ τ x) ((-(2 / R)) • sphereOmega p))

/-- Spherical divergence term in the polar angle `θ` (smooth everywhere). -/
private def sphereDivTheta (x₀ : E3) (R τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let x := sphereParam R p
  let r := dist x₀ x
  let c1 := psiWCoeff1 τ r
  let c2 := psiWCoeff2 τ r
  R * (Real.cos p.1 * (c1 * inner ℝ (x - x₀) (sphereETheta p)) +
    Real.sin p.1 * (R * (c1 + c2 * (inner ℝ (x - x₀) (sphereETheta p)) ^ 2) -
      c1 * inner ℝ (x - x₀) (sphereOmega p)))

/-- Spherical divergence term for the azimuthal derivative `R * d/dφ ⟨∇u(Φ_R(p)), e_φ(p.2)⟩`. -/
private def sphereDivPhi (x₀ : E3) (R τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let x := sphereParam R p
  let r := dist x₀ x
  let c1 := psiWCoeff1 τ r
  let c2 := psiWCoeff2 τ r
  R * (R * Real.sin p.1 * (c1 + c2 * (inner ℝ (x - x₀) (sphereEPhi p.2)) ^ 2) -
    c1 * inner ℝ (x - x₀) (vec3 (Real.cos p.2) (Real.sin p.2) 0))

/-- Helper: coordinate projection `γ(s) ↦ (γ s) i` differentiates cleanly along `HasDerivAt γ v s₀`. -/
private lemma hasDerivAt_E3_coord {γ : ℝ → E3} {v : E3} {s₀ : ℝ}
    (hγ : HasDerivAt γ v s₀) (i : Fin 3) :
    HasDerivAt (fun s => γ s i) (v i) s₀ := by
  let proj : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := HasFDerivAt.hasDerivAt (proj.hasFDerivAt.comp s₀ hγ.hasFDerivAt)
  exact hd.congr_deriv (by simp [proj])

/-- Helper: assemble `HasDerivAt` of `s ↦ vec3 (a s) (b s) (c s)` from coordinate derivatives. -/
private lemma hasDerivAt_vec3 {a b c : ℝ → ℝ} {da db dc s₀ : ℝ}
    (ha : HasDerivAt a da s₀) (hb : HasDerivAt b db s₀) (hc : HasDerivAt c dc s₀) :
    HasDerivAt (fun s => vec3 (a s) (b s) (c s)) (vec3 da db dc) s₀ := by
  have heq : (fun s => vec3 (a s) (b s) (c s)) =
      fun s => a s • vec3 1 0 0 + b s • vec3 0 1 0 + c s • vec3 0 0 1 := by
    ext s i; fin_cases i <;> simp [vec3]
  rw [heq]
  have hd := ((ha.smul_const (vec3 1 0 0)).add (hb.smul_const (vec3 0 1 0))).add
    (hc.smul_const (vec3 0 0 1))
  refine hd.congr_deriv ?_
  ext i; fin_cases i <;> simp [vec3]

/-- Helper: inner product rule for two `E3`-valued curves. -/
private lemma hasDerivAt_inner_E3 {f g : ℝ → E3} {df dg : E3} {s₀ : ℝ}
    (hf : HasDerivAt f df s₀) (hg : HasDerivAt g dg s₀) :
    HasDerivAt (fun s => inner ℝ (f s) (g s))
      (inner ℝ df (g s₀) + inner ℝ (f s₀) dg) s₀ := by
  have heq : (fun s => inner ℝ (f s) (g s)) =
      fun s => f s 0 * g s 0 + f s 1 * g s 1 + f s 2 * g s 2 := by
    ext s; exact inner_E3_eq (f s) (g s)
  rw [heq]
  have h0 := (hasDerivAt_E3_coord hf 0).mul (hasDerivAt_E3_coord hg 0)
  have h1 := (hasDerivAt_E3_coord hf 1).mul (hasDerivAt_E3_coord hg 1)
  have h2 := (hasDerivAt_E3_coord hf 2).mul (hasDerivAt_E3_coord hg 2)
  refine ((h0.add h1).add h2).congr_deriv ?_
  rw [inner_E3_eq df (g s₀), inner_E3_eq (f s₀) dg]
  ring

private lemma continuous_p2_coeff :
    Continuous (fun r : ℝ =>
      if r ≤ 1 / 4 then (0 : ℝ) else
        (psiRadial'' canonicalCutoff 1 r -
          (if r ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r / r)) / r ^ 2) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hlt : r < 3 / 8
  · have hev : (fun s : ℝ =>
        if s ≤ 1 / 4 then (0 : ℝ) else
          (psiRadial'' canonicalCutoff 1 s -
            (if s ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 s / s)) / s ^ 2)
        =ᶠ[nhds r] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds hlt] with s hs
      split_ifs with h1
      · rfl
      · have hle : s ≤ 1 / 2 := by linarith
        have hp1 : psiRadial' canonicalCutoff 1 s = 0 := psiRadial'_eq_zero_of_le hle
        have hp2 : psiRadial'' canonicalCutoff 1 s = 0 := by
          unfold psiRadial''; simp only [div_one, one_pow]
          rw [radialCutoff_deriv_zero_of_le canonicalCutoff hle]
          have hphi'' : canonicalCutoff.φ'' s = 0 := by
            change canonPhi'' s = 0; unfold canonPhi''; rw [if_pos hle]
          rw [hphi'']; ring
        rw [hp1, hp2]; ring
    exact continuousAt_const.congr hev.symm
  · have hgt : 1 / 4 < r := by linarith
    have hev : (fun s : ℝ =>
        if s ≤ 1 / 4 then (0 : ℝ) else
          (psiRadial'' canonicalCutoff 1 s -
            (if s ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 s / s)) / s ^ 2)
        =ᶠ[nhds r]
        (fun s : ℝ => (psiRadial'' canonicalCutoff 1 s - psiRadial' canonicalCutoff 1 s / s) / s ^ 2) := by
      filter_upwards [lt_mem_nhds hgt] with s hs
      have hns : ¬ s ≤ 1 / 4 := not_le.mpr hs
      rw [if_neg hns, if_neg hns]
    have hr_ne : r ≠ 0 := by linarith
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
    have hca : ContinuousAt
        (fun s : ℝ => (psiRadial'' canonicalCutoff 1 s - psiRadial' canonicalCutoff 1 s / s) / s ^ 2) r :=
      (continuous_psiRadial''.continuousAt.sub
        (continuous_psiRadial'.continuousAt.div continuousAt_id hr_ne)).div
        (continuousAt_id.pow 2) hr2_ne
    exact hca.congr hev.symm

private lemma continuous_psiWCoeff1 {τ : ℝ} (hτ : 0 < τ) : Continuous (psiWCoeff1 τ) := by
  unfold psiWCoeff1
  have hw : Continuous (fun r : ℝ => wKernel 0 r τ) := by
    unfold wKernel fQuad
    simp only [zero_mul, mul_zero, sub_zero, add_zero]
    exact continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))
  exact (continuous_psi1_over_r.mul hw).sub (continuous_psiRadial.mul (hw.div_const _))

private lemma continuous_psiWCoeff2 {τ : ℝ} (hτ : 0 < τ) : Continuous (psiWCoeff2 τ) := by
  unfold psiWCoeff2
  have hw : Continuous (fun r : ℝ => wKernel 0 r τ) := by
    unfold wKernel fQuad
    simp only [zero_mul, mul_zero, sub_zero, add_zero]
    exact continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))
  exact ((continuous_p2_coeff.mul hw).sub (continuous_psi1_over_r.mul (hw.div_const _))).add
    (continuous_psiRadial.mul (hw.div_const _))

private lemma continuous_sphereDivTheta (x₀ : E3) {R τ : ℝ} (hτ : 0 < τ) :
    Continuous (sphereDivTheta x₀ R τ) := by
  unfold sphereDivTheta
  have hx : Continuous (sphereParam R) := continuous_sphereParam R
  have hr : Continuous (fun p : ℝ × ℝ => dist x₀ (sphereParam R p)) :=
    continuous_const.dist hx
  have hc1 : Continuous (fun p : ℝ × ℝ => psiWCoeff1 τ (dist x₀ (sphereParam R p))) :=
    (continuous_psiWCoeff1 hτ).comp hr
  have hc2 : Continuous (fun p : ℝ × ℝ => psiWCoeff2 τ (dist x₀ (sphereParam R p))) :=
    (continuous_psiWCoeff2 hτ).comp hr
  have hxrel : Continuous (fun p : ℝ × ℝ => sphereParam R p - x₀) := hx.sub continuous_const
  have hin_th : Continuous (fun p : ℝ × ℝ => inner ℝ (sphereParam R p - x₀) (sphereETheta p)) :=
    hxrel.inner continuous_sphereETheta
  have hin_om : Continuous (fun p : ℝ × ℝ => inner ℝ (sphereParam R p - x₀) (sphereOmega p)) :=
    hxrel.inner continuous_sphereOmega
  exact continuous_const.mul
    (((Real.continuous_cos.comp continuous_fst).mul (hc1.mul hin_th)).add
      ((Real.continuous_sin.comp continuous_fst).mul
        ((continuous_const.mul (hc1.add (hc2.mul (hin_th.pow 2)))).sub (hc1.mul hin_om))))

private lemma continuous_sphereDivPhi (x₀ : E3) {R τ : ℝ} (hτ : 0 < τ) :
    Continuous (sphereDivPhi x₀ R τ) := by
  unfold sphereDivPhi
  have hx : Continuous (sphereParam R) := continuous_sphereParam R
  have hr : Continuous (fun p : ℝ × ℝ => dist x₀ (sphereParam R p)) :=
    continuous_const.dist hx
  have hc1 : Continuous (fun p : ℝ × ℝ => psiWCoeff1 τ (dist x₀ (sphereParam R p))) :=
    (continuous_psiWCoeff1 hτ).comp hr
  have hc2 : Continuous (fun p : ℝ × ℝ => psiWCoeff2 τ (dist x₀ (sphereParam R p))) :=
    (continuous_psiWCoeff2 hτ).comp hr
  have hxrel : Continuous (fun p : ℝ × ℝ => sphereParam R p - x₀) := hx.sub continuous_const
  have hin_ph : Continuous (fun p : ℝ × ℝ => inner ℝ (sphereParam R p - x₀) (sphereEPhi p.2)) :=
    hxrel.inner (continuous_sphereEPhi.comp continuous_snd)
  have hcs : Continuous (fun p : ℝ × ℝ => vec3 (Real.cos p.2) (Real.sin p.2) 0) :=
    continuous_vec3.comp (Continuous.prodMk (Real.continuous_cos.comp continuous_snd)
      (Continuous.prodMk (Real.continuous_sin.comp continuous_snd) continuous_const))
  have hin_cs : Continuous (fun p : ℝ × ℝ =>
      inner ℝ (sphereParam R p - x₀) (vec3 (Real.cos p.2) (Real.sin p.2) 0)) :=
    hxrel.inner hcs
  exact continuous_const.mul
    (((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
      (hc1.add (hc2.mul (hin_ph.pow 2)))).sub (hc1.mul hin_cs))

/-- 1D directional chain rule for `psiWVal` and `psiWCoeff1`: along any curve `γ : ℝ → E3` with
`HasDerivAt γ v s₀`, we have:
1. `HasDerivAt (fun s => psiWVal x₀ τ (γ s)) (inner ℝ (psiWGrad x₀ τ (γ s₀)) v) s₀`, and
2. `HasDerivAt (fun s => psiWCoeff1 τ (dist x₀ (γ s))) (psiWCoeff2 τ (dist x₀ (γ s₀)) * inner ℝ (γ s₀ - x₀) v) s₀`. -/
private lemma hasDerivAt_psiW_along_curve (x₀ : E3) {τ : ℝ} (hτ : 0 < τ)
    {γ : ℝ → E3} {v : E3} {s₀ : ℝ} (hγ : HasDerivAt γ v s₀) :
    HasDerivAt (fun s => psiWVal x₀ τ (γ s)) (inner ℝ (psiWGrad x₀ τ (γ s₀)) v) s₀ ∧
    HasDerivAt (fun s => psiWCoeff1 τ (dist x₀ (γ s)))
      (psiWCoeff2 τ (dist x₀ (γ s₀)) * inner ℝ (γ s₀ - x₀) v) s₀ := by
  -- Helper: HasDerivAt of s ↦ ‖γ s - x₀‖^2 is 2 * inner ℝ (γ s₀ - x₀) v
  have hnorm_sq : HasDerivAt (fun s => ‖γ s - x₀‖ ^ 2) (2 * inner ℝ (γ s₀ - x₀) v) s₀ := by
    have hsub : HasDerivAt (fun s => γ s - x₀) v s₀ := hγ.sub_const x₀
    have heq : (fun s => ‖γ s - x₀‖ ^ 2) =
        fun s => inner ℝ (γ s - x₀) (γ s - x₀) := by
      ext s; exact (real_inner_self_eq_norm_sq (γ s - x₀)).symm
    rw [heq]
    refine (hasDerivAt_inner_E3 hsub hsub).congr_deriv ?_
    rw [real_inner_comm v (γ s₀ - x₀)]
    ring
  -- Helper: w(s) = (4πτ)⁻¹ * exp(-‖γ s - x₀‖^2 / (4 τ)) is smooth EVERYWHERE (even at γ s₀ = x₀)!
  set r₀ := dist x₀ (γ s₀)
  have hr_sq_eq : ∀ s, (dist x₀ (γ s)) ^ 2 = ‖γ s - x₀‖ ^ 2 := by
    intro s; rw [dist_comm, dist_eq_norm]
  have hw_eq : (fun s => wKernel 0 (dist x₀ (γ s)) τ) =
      fun s => (4 * Real.pi * τ)⁻¹ * Real.exp (-(‖γ s - x₀‖ ^ 2) / (4 * τ)) := by
    ext s; unfold wKernel fQuad; simp [hr_sq_eq s]
  have hw_deriv : HasDerivAt (fun s => wKernel 0 (dist x₀ (γ s)) τ)
      (-(wKernel 0 r₀ τ / (2 * τ)) * inner ℝ (γ s₀ - x₀) v) s₀ := by
    rw [hw_eq]
    have hexp_arg : HasDerivAt (fun s => -(‖γ s - x₀‖ ^ 2) / (4 * τ))
        (-(2 * inner ℝ (γ s₀ - x₀) v) / (4 * τ)) s₀ :=
      (hnorm_sq.neg).div_const (4 * τ)
    have hexp : HasDerivAt (fun s => Real.exp (-(‖γ s - x₀‖ ^ 2) / (4 * τ)))
        (Real.exp (-(‖γ s₀ - x₀‖ ^ 2) / (4 * τ)) * (-(2 * inner ℝ (γ s₀ - x₀) v) / (4 * τ))) s₀ :=
      hexp_arg.exp
    have hmul := hexp.const_mul (4 * Real.pi * τ)⁻¹
    refine hmul.congr_deriv ?_
    have hw0 : wKernel 0 r₀ τ = (4 * Real.pi * τ)⁻¹ * Real.exp (-(‖γ s₀ - x₀‖ ^ 2) / (4 * τ)) :=
      congr_fun hw_eq s₀
    rw [hw0]
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    field_simp [hτ_ne]
    ring
  -- Split on r₀ < 3/8 (where ψ ≡ 1, ψ' ≡ 0, ψ'' ≡ 0 on a neighborhood!) vs r₀ ≥ 3/8 (where r > 1/4 > 0!)
  by_cases hsmall : r₀ < 3 / 8
  · have hcont_r : ContinuousAt (fun s => dist x₀ (γ s)) s₀ :=
      (continuous_const.dist continuous_id).continuousAt.comp hγ.continuousAt
    have hnhds : ∀ᶠ s : ℝ in nhds s₀, dist x₀ (γ s) < 3 / 8 :=
      hcont_r.eventually (gt_mem_nhds hsmall)
    have hle₀ : r₀ ≤ 1 / 2 := by linarith
    have hpsi₀ : psiRadial canonicalCutoff 1 r₀ = 1 := by
      unfold psiRadial; rw [div_one, canonicalCutoff.eq_one r₀ hle₀]; norm_num
    have hp1₀ : (if r₀ ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 r₀ / r₀) = 0 := by
      split_ifs
      · rfl
      · rw [psiRadial'_eq_zero_of_le hle₀, zero_div]
    have hp2₀ : (if r₀ ≤ 1 / 4 then (0 : ℝ) else
        (psiRadial'' canonicalCutoff 1 r₀ -
          (if r₀ ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r₀ / r₀)) / r₀ ^ 2) = 0 := by
      split_ifs
      · rfl
      · have hp2_z : psiRadial'' canonicalCutoff 1 r₀ = 0 := by
          unfold psiRadial''; simp only [div_one, one_pow]
          rw [radialCutoff_deriv_zero_of_le canonicalCutoff hle₀]
          have hphi'' : canonicalCutoff.φ'' r₀ = 0 := by
            change canonPhi'' r₀ = 0; unfold canonPhi''; rw [if_pos hle₀]
          rw [hphi'']; ring
        rw [hp2_z, psiRadial'_eq_zero_of_le hle₀]; ring
    -- Locally psiWVal = wKernel and psiWCoeff1 = -wKernel / (2 τ)
    have hev_val : (fun s => psiWVal x₀ τ (γ s)) =ᶠ[nhds s₀]
        (fun s => wKernel 0 (dist x₀ (γ s)) τ) := by
      filter_upwards [hnhds] with s hs
      unfold psiWVal psiRadial
      rw [div_one, canonicalCutoff.eq_one _ (by linarith), one_pow, one_mul]
    have hev_c1 : (fun s => psiWCoeff1 τ (dist x₀ (γ s))) =ᶠ[nhds s₀]
        (fun s => -(wKernel 0 (dist x₀ (γ s)) τ / (2 * τ))) := by
      filter_upwards [hnhds] with s hs
      unfold psiWCoeff1
      have hpsi_s : psiRadial canonicalCutoff 1 (dist x₀ (γ s)) = 1 := by
        unfold psiRadial; rw [div_one, canonicalCutoff.eq_one _ (by linarith)]; norm_num
      have hp1_s : (if dist x₀ (γ s) ≤ 1 / 4 then (0 : ℝ)
          else psiRadial' canonicalCutoff 1 (dist x₀ (γ s)) / dist x₀ (γ s)) = 0 := by
        split_ifs
        · rfl
        · rw [psiRadial'_eq_zero_of_le (by linarith), zero_div]
      rw [hpsi_s, hp1_s]; ring
    refine ⟨?_, ?_⟩
    · refine (hw_deriv.congr_of_eventuallyEq hev_val).congr_deriv ?_
      unfold psiWGrad psiWCoeff1
      rw [inner_smul_left, RCLike.conj_to_real]
      change -(wKernel 0 r₀ τ / (2 * τ)) * inner ℝ (γ s₀ - x₀) v =
        ((if r₀ ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r₀ / r₀) * wKernel 0 r₀ τ -
          psiRadial canonicalCutoff 1 r₀ * (wKernel 0 r₀ τ / (2 * τ))) * inner ℝ (γ s₀ - x₀) v
      rw [hp1₀, hpsi₀]; ring
    · have hc1_d := (hw_deriv.div_const (2 * τ)).neg
      refine (hc1_d.congr_of_eventuallyEq hev_c1).congr_deriv ?_
      unfold psiWCoeff2
      dsimp only []
      change -(-(wKernel 0 r₀ τ / (2 * τ)) * inner ℝ (γ s₀ - x₀) v / (2 * τ)) =
        ((if r₀ ≤ 1 / 4 then (0 : ℝ) else
            (psiRadial'' canonicalCutoff 1 r₀ -
              (if r₀ ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r₀ / r₀)) / r₀ ^ 2) *
            wKernel 0 r₀ τ -
          (if r₀ ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r₀ / r₀) * (wKernel 0 r₀ τ / τ) +
          psiRadial canonicalCutoff 1 r₀ * (wKernel 0 r₀ τ / (4 * τ ^ 2))) *
          inner ℝ (γ s₀ - x₀) v
      rw [hp2₀, hp1₀, hpsi₀]
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ
      field_simp [hτ_ne]
      ring
  · -- Case r₀ ≥ 3/8 > 1/4 > 0: dist x₀ (γ s) = √(‖γ s - x₀‖^2) is smooth!
    have hr₀_gt : 1 / 4 < r₀ := by linarith
    have hr₀_pos : 0 < r₀ := by linarith
    have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
    have hnot_q : ¬ r₀ ≤ 1 / 4 := not_le.mpr hr₀_gt
    have hcont_r : ContinuousAt (fun s => dist x₀ (γ s)) s₀ :=
      (continuous_const.dist continuous_id).continuousAt.comp hγ.continuousAt
    have hnhds : ∀ᶠ s : ℝ in nhds s₀, 1 / 4 < dist x₀ (γ s) :=
      hcont_r.eventually (lt_mem_nhds hr₀_gt)
    have hr_deriv : HasDerivAt (fun s => dist x₀ (γ s)) ((inner ℝ (γ s₀ - x₀) v) / r₀) s₀ := by
      have heq_sqrt : (fun s => dist x₀ (γ s)) = fun s => Real.sqrt (‖γ s - x₀‖ ^ 2) := by
        ext s; rw [dist_comm, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
      rw [heq_sqrt]
      have hsq_pos : ‖γ s₀ - x₀‖ ^ 2 ≠ 0 := by
        rw [← hr_sq_eq s₀]; exact pow_ne_zero 2 hr₀_ne
      have hd := hnorm_sq.sqrt hsq_pos
      refine hd.congr_deriv ?_
      have hsqrt_r₀ : Real.sqrt (‖γ s₀ - x₀‖ ^ 2) = r₀ := by
        rw [← hr_sq_eq s₀, Real.sqrt_sq (le_of_lt hr₀_pos)]
      rw [hsqrt_r₀]
      field_simp [hr₀_ne]
    have hpsi_d : HasDerivAt (fun s => psiRadial canonicalCutoff 1 (dist x₀ (γ s)))
        (psiRadial' canonicalCutoff 1 r₀ * ((inner ℝ (γ s₀ - x₀) v) / r₀)) s₀ :=
      HasDerivAt.comp (h₂ := psiRadial canonicalCutoff 1) (h := fun s => dist x₀ (γ s))
        s₀ (hasDerivAt_psiRadial canonicalCutoff one_pos r₀) hr_deriv
    have hpsi'_d : HasDerivAt (fun s => psiRadial' canonicalCutoff 1 (dist x₀ (γ s)))
        (psiRadial'' canonicalCutoff 1 r₀ * ((inner ℝ (γ s₀ - x₀) v) / r₀)) s₀ :=
      HasDerivAt.comp (h₂ := psiRadial' canonicalCutoff 1) (h := fun s => dist x₀ (γ s))
        s₀ (hasDerivAt_psiRadial' canonicalCutoff one_pos r₀) hr_deriv
    refine ⟨?_, ?_⟩
    · -- Derivative of psiWVal = psiRadial * wKernel
      have hprod := hpsi_d.mul hw_deriv
      refine hprod.congr_deriv ?_
      unfold psiWGrad psiWCoeff1
      rw [inner_smul_left, RCLike.conj_to_real]
      change psiRadial' canonicalCutoff 1 r₀ * (inner ℝ (γ s₀ - x₀) v / r₀) * wKernel 0 r₀ τ +
          psiRadial canonicalCutoff 1 r₀ * (-(wKernel 0 r₀ τ / (2 * τ)) * inner ℝ (γ s₀ - x₀) v) =
        ((if r₀ ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r₀ / r₀) * wKernel 0 r₀ τ -
          psiRadial canonicalCutoff 1 r₀ * (wKernel 0 r₀ τ / (2 * τ))) * inner ℝ (γ s₀ - x₀) v
      rw [if_neg hnot_q]
      field_simp [hr₀_ne]
      ring
    · -- Derivative of psiWCoeff1 = (psiRadial' / r) * wKernel - psiRadial * (wKernel / (2 τ))
      have hev_c1 : (fun s => psiWCoeff1 τ (dist x₀ (γ s))) =ᶠ[nhds s₀]
          (fun s => (psiRadial' canonicalCutoff 1 (dist x₀ (γ s)) / dist x₀ (γ s)) *
              wKernel 0 (dist x₀ (γ s)) τ -
            psiRadial canonicalCutoff 1 (dist x₀ (γ s)) *
              (wKernel 0 (dist x₀ (γ s)) τ / (2 * τ))) := by
        filter_upwards [hnhds] with s hs
        unfold psiWCoeff1
        rw [if_neg (not_le.mpr hs)]
      have hquot := hpsi'_d.div hr_deriv hr₀_ne
      have hd_main := (hquot.mul hw_deriv).sub (hpsi_d.mul (hw_deriv.div_const (2 * τ)))
      refine (hd_main.congr_of_eventuallyEq hev_c1).congr_deriv ?_
      unfold psiWCoeff2
      dsimp only [Pi.div_apply]
      change (psiRadial'' canonicalCutoff 1 r₀ * (inner ℝ (γ s₀ - x₀) v / r₀) * r₀ -
              psiRadial' canonicalCutoff 1 r₀ * (inner ℝ (γ s₀ - x₀) v / r₀)) / r₀ ^ 2 *
            wKernel 0 r₀ τ +
          (psiRadial' canonicalCutoff 1 r₀ / r₀) * (-(wKernel 0 r₀ τ / (2 * τ)) * inner ℝ (γ s₀ - x₀) v) -
        (psiRadial' canonicalCutoff 1 r₀ * (inner ℝ (γ s₀ - x₀) v / r₀) * (wKernel 0 r₀ τ / (2 * τ)) +
          psiRadial canonicalCutoff 1 r₀ * (-(wKernel 0 r₀ τ / (2 * τ)) * inner ℝ (γ s₀ - x₀) v / (2 * τ))) =
        ((if r₀ ≤ 1 / 4 then (0 : ℝ) else
            (psiRadial'' canonicalCutoff 1 r₀ -
              (if r₀ ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r₀ / r₀)) / r₀ ^ 2) *
            wKernel 0 r₀ τ -
          (if r₀ ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r₀ / r₀) * (wKernel 0 r₀ τ / τ) +
          psiRadial canonicalCutoff 1 r₀ * (wKernel 0 r₀ τ / (4 * τ ^ 2))) *
          inner ℝ (γ s₀ - x₀) v
      rw [if_neg hnot_q, if_neg hnot_q]
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ
      field_simp [hr₀_ne, hτ_ne]
      ring

/-- Derivative of `θ ↦ sin θ * ⟨∇u(Φ_R(θ, φ)), e_θ(θ, φ)⟩` equals `(1 / R) * sphereDivTheta`. -/
private lemma hasDerivAt_theta_flux (x₀ : E3) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (θ φ : ℝ) :
    HasDerivAt
      (fun s => Real.sin s * inner ℝ (psiWGrad x₀ τ (sphereParam R (s, φ))) (sphereETheta (s, φ)))
      ((1 / R) * sphereDivTheta x₀ R τ (θ, φ)) θ := by
  -- 1. HasDerivAt of s ↦ sphereParam R (s, φ) is R • sphereETheta (θ, φ)
  have hparam : HasDerivAt (fun s => sphereParam R (s, φ)) (R • sphereETheta (θ, φ)) θ := by
    have h0 : HasDerivAt (fun s => Real.sin s * Real.cos φ) (Real.cos θ * Real.cos φ) θ :=
      (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
    have h1 : HasDerivAt (fun s => Real.sin s * Real.sin φ) (Real.cos θ * Real.sin φ) θ :=
      (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
    have h2 : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
    exact (hasDerivAt_vec3 h0 h1 h2).const_smul R
  -- 2. HasDerivAt of s ↦ sphereETheta (s, φ) is -sphereOmega (θ, φ)
  have heth : HasDerivAt (fun s => sphereETheta (s, φ)) (-sphereOmega (θ, φ)) θ := by
    have h0 : HasDerivAt (fun s => Real.cos s * Real.cos φ) (-Real.sin θ * Real.cos φ) θ :=
      (Real.hasDerivAt_cos θ).mul_const (Real.cos φ)
    have h1 : HasDerivAt (fun s => Real.cos s * Real.sin φ) (-Real.sin θ * Real.sin φ) θ :=
      (Real.hasDerivAt_cos θ).mul_const (Real.sin φ)
    have h2 : HasDerivAt (fun s => -Real.sin s) (-Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).neg
    refine (hasDerivAt_vec3 h0 h1 h2).congr_deriv ?_
    ext i; fin_cases i <;> simp [sphereOmega, vec3]
  -- 3. Inner product derivative: s ↦ inner (sphereParam R (s, φ) - x₀) (sphereETheta (s, φ))
  have heth_norm_sq : ‖sphereETheta (θ, φ)‖ ^ 2 = 1 := by
    rw [norm_sq_E3_eq]; simp only [sphereETheta, vec3_apply_0, vec3_apply_1, vec3_apply_2]
    have h1 : (Real.cos θ * Real.cos φ) ^ 2 + (Real.cos θ * Real.sin φ) ^ 2 =
        Real.cos θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    rw [h1, Real.cos_sq_add_sin_sq, mul_one, neg_sq, Real.cos_sq_add_sin_sq]
  have hinner_d : HasDerivAt
      (fun s => inner ℝ (sphereParam R (s, φ) - x₀) (sphereETheta (s, φ)))
      (R - inner ℝ (sphereParam R (θ, φ) - x₀) (sphereOmega (θ, φ))) θ := by
    refine (hasDerivAt_inner_E3 (hparam.sub_const x₀) heth).congr_deriv ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, heth_norm_sq,
      mul_one, inner_neg_right]
    ring
  -- 4. Combine c1 derivative and sin derivative
  have hc1_d := (hasDerivAt_psiW_along_curve x₀ hτ hparam).2
  have hflux_eq : (fun s => Real.sin s *
      inner ℝ (psiWGrad x₀ τ (sphereParam R (s, φ))) (sphereETheta (s, φ))) =
      fun s => Real.sin s * (psiWCoeff1 τ (dist x₀ (sphereParam R (s, φ))) *
        inner ℝ (sphereParam R (s, φ) - x₀) (sphereETheta (s, φ))) := by
    ext s; unfold psiWGrad; rw [inner_smul_left, RCLike.conj_to_real]
  rw [hflux_eq]
  have hd := (Real.hasDerivAt_sin θ).mul (hc1_d.mul hinner_d)
  refine hd.congr_deriv ?_
  unfold sphereDivTheta
  dsimp only [Pi.mul_apply]
  rw [inner_smul_right]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  field_simp [hR_ne]
  ring

/-- Derivative of `φ ↦ ⟨∇u(Φ_R(θ, φ)), e_φ(φ)⟩` equals `(1 / R) * sphereDivPhi`. -/
private lemma hasDerivAt_phi_flux (x₀ : E3) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (θ φ : ℝ) :
    HasDerivAt
      (fun s => inner ℝ (psiWGrad x₀ τ (sphereParam R (θ, s))) (sphereEPhi s))
      ((1 / R) * sphereDivPhi x₀ R τ (θ, φ)) φ := by
  -- 1. HasDerivAt of s ↦ sphereParam R (θ, s) is (R * sin θ) • sphereEPhi φ
  have hparam : HasDerivAt (fun s => sphereParam R (θ, s)) ((R * Real.sin θ) • sphereEPhi φ) φ := by
    have h0 : HasDerivAt (fun s => Real.sin θ * Real.cos s) (Real.sin θ * (-Real.sin φ)) φ :=
      (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
    have h1 : HasDerivAt (fun s => Real.sin θ * Real.sin s) (Real.sin θ * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
    have h2 : HasDerivAt (fun _ : ℝ => Real.cos θ) 0 φ := hasDerivAt_const φ _
    refine ((hasDerivAt_vec3 h0 h1 h2).const_smul R).congr_deriv ?_
    ext i; fin_cases i <;> simp [sphereEPhi, vec3] <;> ring
  -- 2. HasDerivAt of s ↦ sphereEPhi s is -vec3 (cos φ) (sin φ) 0
  have heph : HasDerivAt sphereEPhi (-vec3 (Real.cos φ) (Real.sin φ) 0) φ := by
    have h0 : HasDerivAt (fun s => -Real.sin s) (-Real.cos φ) φ := (Real.hasDerivAt_sin φ).neg
    have h1 : HasDerivAt Real.cos (-Real.sin φ) φ := Real.hasDerivAt_cos φ
    have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 φ := hasDerivAt_const φ 0
    refine (hasDerivAt_vec3 h0 h1 h2).congr_deriv ?_
    ext i; fin_cases i <;> simp [vec3]
  have heph_norm_sq : ‖sphereEPhi φ‖ ^ 2 = 1 := by
    rw [norm_sq_E3_eq]; simp [sphereEPhi, neg_sq, Real.sin_sq_add_cos_sq]
  have hinner_d : HasDerivAt
      (fun s => inner ℝ (sphereParam R (θ, s) - x₀) (sphereEPhi s))
      (R * Real.sin θ - inner ℝ (sphereParam R (θ, φ) - x₀) (vec3 (Real.cos φ) (Real.sin φ) 0)) φ := by
    refine (hasDerivAt_inner_E3 (hparam.sub_const x₀) heph).congr_deriv ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, heph_norm_sq,
      mul_one, inner_neg_right]
    ring
  have hc1_d := (hasDerivAt_psiW_along_curve x₀ hτ hparam).2
  have hflux_eq : (fun s => inner ℝ (psiWGrad x₀ τ (sphereParam R (θ, s))) (sphereEPhi s)) =
      fun s => psiWCoeff1 τ (dist x₀ (sphereParam R (θ, s))) *
        inner ℝ (sphereParam R (θ, s) - x₀) (sphereEPhi s) := by
    ext s; unfold psiWGrad; rw [inner_smul_left, RCLike.conj_to_real]
  rw [hflux_eq]
  have hd := hc1_d.mul hinner_d
  refine hd.congr_deriv ?_
  unfold sphereDivPhi
  dsimp only [Pi.mul_apply]
  rw [inner_smul_right]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  field_simp [hR_ne]
  ring

/-- Spherical divergence theorem on `S_R`: `∫ p in sphereBox, (sphereDivTheta + sphereDivPhi) = 0`! -/
private lemma integral_sphereDiv_eq_zero (x₀ : E3) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) :
    ∫ p in sphereBox, (sphereDivTheta x₀ R τ p + sphereDivPhi x₀ R τ p) ∂volume = 0 := by
  have hfin_box : IsFiniteMeasure (volume.restrict sphereBox) := by
    constructor
    rw [Measure.restrict_apply_univ]
    unfold sphereBox
    change (volume.prod volume) (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) < ⊤
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- Both sphereDivTheta and sphereDivPhi are continuous on ℝ × ℝ, hence bounded on compact [0, π] × [0, 2π],
  -- hence integrable on sphereBox!
  let K : Set (ℝ × ℝ) := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, le_of_lt Real.pi_pos⟩, ⟨le_rfl, by positivity⟩⟩⟩
  have hsub : sphereBox ⊆ K := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hint_of_cont : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → IntegrableOn f sphereBox volume := by
    intro f hf
    obtain ⟨p_m, _, hpm⟩ := hK_compact.exists_isMaxOn hK_ne hf.norm.continuousOn
    refine Integrable.of_bound hf.aestronglyMeasurable ‖f p_m‖ ?_
    filter_upwards [ae_restrict_mem measurableSet_sphereBox] with p hp
    exact hpm (hsub hp)
  have hint1 : IntegrableOn (sphereDivTheta x₀ R τ) sphereBox volume :=
    hint_of_cont (continuous_sphereDivTheta x₀ hτ)
  have hint2 : IntegrableOn (sphereDivPhi x₀ R τ) sphereBox volume :=
    hint_of_cont (continuous_sphereDivPhi x₀ hτ)
  rw [integral_add hint1 hint2]
  have hprod : volume.restrict sphereBox =
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) := by
    unfold sphereBox; rw [Measure.prod_restrict]; rfl
  -- Part 1: ∫ sphereDivTheta = 0 by Fubini (swap to dθ inside) + 1D FTC (sin 0 = sin π = 0)
  have hzero1 : ∫ p in sphereBox, sphereDivTheta x₀ R τ p ∂volume = 0 := by
    change ∫ p, sphereDivTheta x₀ R τ p ∂(volume.restrict sphereBox) = 0
    have hint1' : Integrable (sphereDivTheta x₀ R τ)
        ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod
          (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))) := by
      rw [← hprod]; exact hint1
    rw [hprod, integral_prod_symm _ hint1']
    have hinner0 : ∀ φ : ℝ, ∫ θ in Set.Ioo (0 : ℝ) Real.pi, sphereDivTheta x₀ R τ (θ, φ) ∂volume = 0 := by
      intro φ
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt Real.pi_pos)]
      have hcont_θ : Continuous (fun θ => sphereDivTheta x₀ R τ (θ, φ)) :=
        (continuous_sphereDivTheta x₀ hτ).comp (Continuous.prodMk continuous_id continuous_const)
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt
          (fun s => R * (Real.sin s *
            inner ℝ (psiWGrad x₀ τ (sphereParam R (s, φ))) (sphereETheta (s, φ))))
          (sphereDivTheta x₀ R τ (θ, φ)) θ := by
        intro θ _
        have h1 := (hasDerivAt_theta_flux x₀ hR hτ θ φ).const_mul R
        have hR_ne : R ≠ 0 := ne_of_gt hR
        convert h1 using 1
        field_simp [hR_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_θ.intervalIntegrable _ _)]
      simp [Real.sin_pi, Real.sin_zero]
    simp_rw [hinner0, integral_zero]
  -- Part 2: ∫ sphereDivPhi = 0 by Fubini (dφ inside) + 1D FTC (2π-periodicity in φ)
  have hzero2 : ∫ p in sphereBox, sphereDivPhi x₀ R τ p ∂volume = 0 := by
    change ∫ p, sphereDivPhi x₀ R τ p ∂(volume.restrict sphereBox) = 0
    have hint2' : Integrable (sphereDivPhi x₀ R τ)
        ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod
          (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))) := by
      rw [← hprod]; exact hint2
    rw [hprod, integral_prod _ hint2']
    have hinner0 : ∀ θ : ℝ, ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), sphereDivPhi x₀ R τ (θ, φ) ∂volume = 0 := by
      intro θ
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hcont_φ : Continuous (fun φ => sphereDivPhi x₀ R τ (θ, φ)) :=
        (continuous_sphereDivPhi x₀ hτ).comp (Continuous.prodMk continuous_const continuous_id)
      have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt
          (fun s => R * inner ℝ (psiWGrad x₀ τ (sphereParam R (θ, s))) (sphereEPhi s))
          (sphereDivPhi x₀ R τ (θ, φ)) φ := by
        intro φ _
        have h1 := (hasDerivAt_phi_flux x₀ hR hτ θ φ).const_mul R
        have hR_ne : R ≠ 0 := ne_of_gt hR
        convert h1 using 1
        field_simp [hR_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_φ.intervalIntegrable _ _)]
      have hsp_per : sphereParam R (θ, 2 * Real.pi) = sphereParam R (θ, 0) := by
        unfold sphereParam; simp [Real.cos_two_pi, Real.sin_two_pi]
      have heph_per : sphereEPhi (2 * Real.pi) = sphereEPhi 0 := by
        unfold sphereEPhi; simp [Real.cos_two_pi, Real.sin_two_pi]
      rw [hsp_per, heph_per, sub_self]
    simp_rw [hinner0, integral_zero]
  rw [hzero1, hzero2, add_zero]

/-- **Pointwise algebraic identity on the shrinking sphere:**
`sin θ * pulledBackTimeDeriv = -((1 - 4 t) * sin θ) * smoothBoxStarIntegrand - (sphereDivTheta + sphereDivPhi)`. -/
private lemma pulledBackTimeDeriv_eq_neg_boxStar_sub_div (x₀ : E3) (t₀ t : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) (1 / 8)) (hlt : t < t₀) (p : ℝ × ℝ) :
    Real.sin p.1 * pulledBackTimeDeriv x₀ t₀ t p =
      -((1 - 4 * t) * Real.sin p.1) *
        smoothBoxStarIntegrand x₀ (Real.sqrt (1 - 4 * t)) (t₀ - t)
          (sphereParam (Real.sqrt (1 - 4 * t)) p) -
      (sphereDivTheta x₀ (Real.sqrt (1 - 4 * t)) (t₀ - t) p +
        sphereDivPhi x₀ (Real.sqrt (1 - 4 * t)) (t₀ - t) p) := by
  set R := Real.sqrt (1 - 4 * t)
  set τ := t₀ - t
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [ht.2])
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hR_sq : R ^ 2 = 1 - 4 * t := Real.sq_sqrt (by linarith [ht.2])
  have hτ_pos : 0 < τ := by linarith
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
  set x := sphereParam R p
  set r := dist x₀ x
  -- Orthonormal triple {sphereETheta p, sphereEPhi p.2, sphereOmega p} at p = (θ, φ)!
  have heth : ‖sphereETheta p‖ = 1 := by
    have hsq : ‖sphereETheta p‖ ^ 2 = 1 := by
      rw [norm_sq_E3_eq]; simp only [sphereETheta, vec3_apply_0, vec3_apply_1, vec3_apply_2]
      have h1 : (Real.cos p.1 * Real.cos p.2) ^ 2 + (Real.cos p.1 * Real.sin p.2) ^ 2 =
          Real.cos p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      rw [h1, Real.cos_sq_add_sin_sq, mul_one, neg_sq, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (sphereETheta p)]
  have heph : ‖sphereEPhi p.2‖ = 1 := by
    have hsq : ‖sphereEPhi p.2‖ ^ 2 = 1 := by
      rw [norm_sq_E3_eq]; simp [sphereEPhi, neg_sq, Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg (sphereEPhi p.2)]
  have hom : ‖sphereOmega p‖ = 1 := by
    have hsq : ‖sphereOmega p‖ ^ 2 = 1 := by
      rw [norm_sq_E3_eq]; simp only [sphereOmega, vec3_apply_0, vec3_apply_1, vec3_apply_2]
      have h1 : (Real.sin p.1 * Real.cos p.2) ^ 2 + (Real.sin p.1 * Real.sin p.2) ^ 2 =
          Real.sin p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      rw [h1, Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg (sphereOmega p)]
  have horth12 : inner ℝ (sphereETheta p) (sphereEPhi p.2) = 0 := by
    rw [inner_E3_eq]; simp [sphereETheta, sphereEPhi]; ring
  have horth13 : inner ℝ (sphereETheta p) (sphereOmega p) = 0 := by
    rw [inner_E3_eq]; simp only [sphereETheta, sphereOmega, vec3_apply_0, vec3_apply_1, vec3_apply_2]
    have h1 : Real.cos p.1 * Real.cos p.2 * (Real.sin p.1 * Real.cos p.2) +
        Real.cos p.1 * Real.sin p.2 * (Real.sin p.1 * Real.sin p.2) =
        Real.cos p.1 * Real.sin p.1 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    rw [h1, Real.cos_sq_add_sin_sq]; ring
  have horth23 : inner ℝ (sphereEPhi p.2) (sphereOmega p) = 0 := by
    rw [inner_E3_eq]; simp [sphereEPhi, sphereOmega]; ring
  -- Key identities connecting sphereOmega p with R⁻¹ • x and tangSq!
  have hν_om : R⁻¹ • x = sphereOmega p := by
    dsimp [x, sphereParam, sphereOmega]
    rw [smul_smul, inv_mul_cancel₀ hR_ne, one_smul]
  have htang_sum : (inner ℝ (x - x₀) (sphereETheta p)) ^ 2 +
      (inner ℝ (x - x₀) (sphereEPhi p.2)) ^ 2 =
      r ^ 2 - (inner ℝ (x - x₀) (sphereOmega p)) ^ 2 := by
    have h1 := orthonormal_basis_inner_sum heth heph hom horth12 horth13 horth23 (x - x₀) (x - x₀)
    have hr2 : inner ℝ (x - x₀) (x - x₀) = r ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; dsimp [r]; rw [dist_comm, dist_eq_norm]
    rw [hr2] at h1
    linarith [sq (inner ℝ (x - x₀) (sphereETheta p)),
      sq (inner ℝ (x - x₀) (sphereEPhi p.2)),
      sq (inner ℝ (x - x₀) (sphereOmega p))]
  -- Cancellation identity: cos θ e_θ + sin θ ω = (cos φ, sin φ, 0)!
  have hcs_decomp : vec3 (Real.cos p.2) (Real.sin p.2) 0 =
      Real.cos p.1 • sphereETheta p + Real.sin p.1 • sphereOmega p := by
    ext i
    fin_cases i
    · simp only [vec3_apply_0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        sphereETheta, sphereOmega]
      calc Real.cos p.2 = (Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2) * Real.cos p.2 := by
            rw [Real.cos_sq_add_sin_sq, one_mul]
        _ = Real.cos p.1 * (Real.cos p.1 * Real.cos p.2) +
            Real.sin p.1 * (Real.sin p.1 * Real.cos p.2) := by ring
    · simp only [vec3_apply_1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        sphereETheta, sphereOmega]
      calc Real.sin p.2 = (Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2) * Real.sin p.2 := by
            rw [Real.cos_sq_add_sin_sq, one_mul]
        _ = Real.cos p.1 * (Real.cos p.1 * Real.sin p.2) +
            Real.sin p.1 * (Real.sin p.1 * Real.sin p.2) := by ring
    · simp [sphereETheta, sphereOmega]; ring
  have hinner_cs : inner ℝ (x - x₀) (vec3 (Real.cos p.2) (Real.sin p.2) 0) =
      Real.cos p.1 * inner ℝ (x - x₀) (sphereETheta p) +
        Real.sin p.1 * inner ℝ (x - x₀) (sphereOmega p) := by
    rw [hcs_decomp, inner_add_right, inner_smul_right, inner_smul_right]
  have hH_norm_sq : ‖(-(2 / R) : ℝ) • sphereOmega p‖ ^ 2 = 4 / R ^ 2 := by
    rw [norm_smul, hom, mul_one, Real.norm_eq_abs, sq_abs]; ring
  -- Simplify sphereDivTheta + sphereDivPhi using hinner_cs and htang_sum!
  have hdiv_sum : sphereDivTheta x₀ R τ p + sphereDivPhi x₀ R τ p =
      R ^ 2 * Real.sin p.1 *
        (2 * psiWCoeff1 τ r + psiWCoeff2 τ r * (r ^ 2 - (inner ℝ (x - x₀) (sphereOmega p)) ^ 2)) -
      2 * R * Real.sin p.1 * psiWCoeff1 τ r * inner ℝ (x - x₀) (sphereOmega p) := by
    unfold sphereDivTheta sphereDivPhi
    dsimp only []
    change R * (Real.cos p.1 * (psiWCoeff1 τ r * inner ℝ (x - x₀) (sphereETheta p)) +
          Real.sin p.1 * (R * (psiWCoeff1 τ r + psiWCoeff2 τ r * (inner ℝ (x - x₀) (sphereETheta p)) ^ 2) -
            psiWCoeff1 τ r * inner ℝ (x - x₀) (sphereOmega p))) +
        R * (R * Real.sin p.1 * (psiWCoeff1 τ r + psiWCoeff2 τ r * (inner ℝ (x - x₀) (sphereEPhi p.2)) ^ 2) -
          psiWCoeff1 τ r * inner ℝ (x - x₀) (vec3 (Real.cos p.2) (Real.sin p.2) 0)) = _
    rw [hinner_cs]
    have h1 : R * (Real.cos p.1 * (psiWCoeff1 τ r * inner ℝ (x - x₀) (sphereETheta p)) +
          Real.sin p.1 * (R * (psiWCoeff1 τ r + psiWCoeff2 τ r * (inner ℝ (x - x₀) (sphereETheta p)) ^ 2) -
            psiWCoeff1 τ r * inner ℝ (x - x₀) (sphereOmega p))) +
        R * (R * Real.sin p.1 * (psiWCoeff1 τ r + psiWCoeff2 τ r * (inner ℝ (x - x₀) (sphereEPhi p.2)) ^ 2) -
          psiWCoeff1 τ r * (Real.cos p.1 * inner ℝ (x - x₀) (sphereETheta p) +
            Real.sin p.1 * inner ℝ (x - x₀) (sphereOmega p))) =
        R ^ 2 * Real.sin p.1 * (2 * psiWCoeff1 τ r + psiWCoeff2 τ r *
          ((inner ℝ (x - x₀) (sphereETheta p)) ^ 2 + (inner ℝ (x - x₀) (sphereEPhi p.2)) ^ 2)) -
        2 * R * Real.sin p.1 * psiWCoeff1 τ r * inner ℝ (x - x₀) (sphereOmega p) := by ring
    rw [h1, htang_sum]
  -- Now compare pulledBackTimeDeriv, smoothBoxStarIntegrand, and hdiv_sum!
  rw [hdiv_sum]
  unfold pulledBackTimeDeriv smoothBoxStarIntegrand psiWVal psiWGrad
  dsimp only []
  -- Fold dist x₀ (sphereParam ...) to r, R⁻¹ • x to sphereOmega p, 1 - 4 t to R^2
  change Real.sin p.1 *
      (-4 * (psiRadial canonicalCutoff 1 r * wKernel 0 r τ) +
        (1 - 4 * t) * (psiRadial canonicalCutoff 1 r * ((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) +
          inner ℝ (psiWCoeff1 τ r • (x - x₀)) ((-(2 / R)) • sphereOmega p))) =
    -((1 - 4 * t) * Real.sin p.1) *
      (psiRadial canonicalCutoff 1 r *
          (-((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) -
            (((r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) / (4 * τ ^ 2) - 1 / τ) * wKernel 0 r τ) -
            2 * (-(1 / (2 * τ)) * wKernel 0 r τ * inner ℝ (x - x₀) (-(2 / R) • (R⁻¹ • x))) +
            ‖(-(2 / R) : ℝ) • (R⁻¹ • x)‖ ^ 2 * wKernel 0 r τ) -
        2 * ((if r ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r / r) *
          inner ℝ (x - x₀) (-(2 / R) • (R⁻¹ • x))) * wKernel 0 r τ -
        (psiRadial'' canonicalCutoff 1 r *
            (if r ≤ 1 / 4 then 0 else (r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) / r ^ 2) +
          (if r ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r / r) *
            (2 - (if r ≤ 1 / 4 then 0 else (r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2) / r ^ 2))) *
          wKernel 0 r τ -
        2 * (-(if r ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r / r) *
          (wKernel 0 r τ / (2 * τ)) * (r ^ 2 - (inner ℝ (x - x₀) (R⁻¹ • x)) ^ 2))) -
    (R ^ 2 * Real.sin p.1 *
        (2 * psiWCoeff1 τ r + psiWCoeff2 τ r * (r ^ 2 - (inner ℝ (x - x₀) (sphereOmega p)) ^ 2)) -
      2 * R * Real.sin p.1 * psiWCoeff1 τ r * inner ℝ (x - x₀) (sphereOmega p))
  rw [hν_om, ← hR_sq, hH_norm_sq, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  unfold psiWCoeff1 psiWCoeff2
  dsimp only []
  by_cases hq : r ≤ 1 / 4
  · have hle : r ≤ 1 / 2 := by linarith
    have hp2 : psiRadial'' canonicalCutoff 1 r = 0 := by
      unfold psiRadial''; simp only [div_one, one_pow]
      rw [radialCutoff_deriv_zero_of_le canonicalCutoff hle]
      have hphi'' : canonicalCutoff.φ'' r = 0 := by
        change canonPhi'' r = 0; unfold canonPhi''; rw [if_pos hle]
      rw [hphi'']; ring
    simp only [if_pos hq, hp2]
    field_simp [hR_ne, hτ_ne]
    ring
  · have hr_ne : r ≠ 0 := by linarith
    simp only [if_neg hq]
    field_simp [hR_ne, hτ_ne, hr_ne]
    ring

/-- Pointwise `t`-derivative of `(1 - 4 t) * sin p.1 * u(Φ_{√(1 - 4 t)}(p), t₀ - t)` for fixed `p`. -/
private lemma hasDerivAt_pulledBack_psiW_time (x₀ : E3) {t₀ t : ℝ}
    (ht_lt : t < 1 / 8) (hτ_pos : 0 < t₀ - t) (p : ℝ × ℝ) :
    HasDerivAt
      (fun s => ((1 - 4 * s) * Real.sin p.1) *
        psiWVal x₀ (t₀ - s) (sphereParam (Real.sqrt (1 - 4 * s)) p))
      (Real.sin p.1 * pulledBackTimeDeriv x₀ t₀ t p) t := by
  set R := Real.sqrt (1 - 4 * t)
  set τ := t₀ - t
  have h14_pos : 0 < 1 - 4 * t := by linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr h14_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  -- 1. HasDerivAt of s ↦ √(1 - 4 s) is -(2 / R)
  have hR_d : HasDerivAt (fun s => Real.sqrt (1 - 4 * s)) (-(2 / R)) t := by
    have hlin : HasDerivAt (fun s => 1 - 4 * s) (-4) t := by
      have := ((hasDerivAt_id t).const_mul 4).const_sub 1
      simpa using this
    have hd := hlin.sqrt (ne_of_gt h14_pos)
    refine hd.congr_deriv ?_
    change -4 / (2 * R) = -(2 / R)
    field_simp [hR_ne]; ring
  -- 2. HasDerivAt of γ(s) = sphereParam (√(1 - 4 s)) p is (-(2 / R)) • sphereOmega p
  have hγ_d : HasDerivAt (fun s => sphereParam (Real.sqrt (1 - 4 * s)) p)
      ((-(2 / R)) • sphereOmega p) t := by
    unfold sphereParam
    exact hR_d.smul_const (sphereOmega p)
  -- 3. HasDerivAt of s ↦ psiWVal x₀ (t₀ - s) (γ s):
  -- Note psiWVal x₀ (t₀ - s) (γ s) = psiRadial(dist x₀ (γ s)) * wKernel 0 (dist x₀ (γ s)) (t₀ - s).
  -- Let's differentiate s ↦ wKernel 0 (dist x₀ (γ s)) (t₀ - s) directly!
  set x := sphereParam R p
  set r := dist x₀ x
  have hnorm_sq : HasDerivAt (fun s => ‖sphereParam (Real.sqrt (1 - 4 * s)) p - x₀‖ ^ 2)
      (2 * inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p)) t := by
    have hsub := hγ_d.sub_const x₀
    have heq : (fun s => ‖sphereParam (Real.sqrt (1 - 4 * s)) p - x₀‖ ^ 2) =
        fun s => inner ℝ (sphereParam (Real.sqrt (1 - 4 * s)) p - x₀)
          (sphereParam (Real.sqrt (1 - 4 * s)) p - x₀) := by
      ext s; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    refine (hasDerivAt_inner_E3 hsub hsub).congr_deriv ?_
    change inner ℝ ((-(2 / R)) • sphereOmega p) (x - x₀) +
        inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p) =
      2 * inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p)
    rw [real_inner_comm ((-(2 / R)) • sphereOmega p) (x - x₀)]
    ring
  have hw_joint : HasDerivAt
      (fun s => wKernel 0 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * s)) p)) (t₀ - s))
      (((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) -
        (wKernel 0 r τ / (2 * τ)) * inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p)) t := by
    have hw_eq : (fun s => wKernel 0 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * s)) p)) (t₀ - s)) =
        fun s => (4 * Real.pi * (t₀ - s))⁻¹ *
          Real.exp (-(‖sphereParam (Real.sqrt (1 - 4 * s)) p - x₀‖ ^ 2) / (4 * (t₀ - s))) := by
      ext s; unfold wKernel fQuad; simp [dist_comm x₀, dist_eq_norm]
    rw [hw_eq]
    have hτ_d : HasDerivAt (fun s => t₀ - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub t₀
    have h4pi_d : HasDerivAt (fun s => (4 * Real.pi * (t₀ - s))⁻¹)
        ((4 * Real.pi * τ)⁻¹ / τ) t := by
      have h1 := (hτ_d.const_mul (4 * Real.pi)).inv (ne_of_gt (by positivity : 0 < 4 * Real.pi * τ))
      refine h1.congr_deriv ?_
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
      change -(4 * Real.pi * -1) / (4 * Real.pi * τ) ^ 2 = (4 * Real.pi * τ)⁻¹ / τ
      field_simp [hpi_ne, hτ_ne]
    have h4τ_ne : 4 * τ ≠ 0 := ne_of_gt (by positivity)
    have hexp_arg : HasDerivAt
        (fun s => -(‖sphereParam (Real.sqrt (1 - 4 * s)) p - x₀‖ ^ 2) / (4 * (t₀ - s)))
        (-(r ^ 2) / (4 * τ ^ 2) -
          (1 / (2 * τ)) * inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p)) t := by
      have hd := (hnorm_sq.neg).div (hτ_d.const_mul 4) h4τ_ne
      refine hd.congr_deriv ?_
      have hr2 : ‖x - x₀‖ ^ 2 = r ^ 2 := by dsimp [r]; rw [dist_comm, dist_eq_norm]
      change (-(2 * inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p)) * (4 * τ) -
          -(‖x - x₀‖ ^ 2) * (4 * -1)) / (4 * τ) ^ 2 = _
      rw [hr2]
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
      field_simp [hτ_ne]
      ring
    have hexp : HasDerivAt
        (fun s => Real.exp (-(‖sphereParam (Real.sqrt (1 - 4 * s)) p - x₀‖ ^ 2) / (4 * (t₀ - s))))
        (Real.exp (-(‖x - x₀‖ ^ 2) / (4 * τ)) *
          (-(r ^ 2) / (4 * τ ^ 2) -
            (1 / (2 * τ)) * inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p))) t :=
      hexp_arg.exp
    have hmul := h4pi_d.mul hexp
    refine hmul.congr_deriv ?_
    have hw0 : wKernel 0 r τ = (4 * Real.pi * τ)⁻¹ * Real.exp (-(‖x - x₀‖ ^ 2) / (4 * τ)) :=
      congr_fun hw_eq t
    change ((4 * Real.pi * τ)⁻¹ / τ) * Real.exp (-(‖x - x₀‖ ^ 2) / (4 * τ)) +
        (4 * Real.pi * τ)⁻¹ *
          (Real.exp (-(‖x - x₀‖ ^ 2) / (4 * τ)) *
            (-(r ^ 2) / (4 * τ ^ 2) - (1 / (2 * τ)) * inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p))) = _
    rw [hw0]
    ring
  -- 4. Multiply by psiRadial(dist x₀ (γ s)) (splitting on r < 3/8 vs r ≥ 3/8!)
  have hu_d : HasDerivAt
      (fun s => psiWVal x₀ (t₀ - s) (sphereParam (Real.sqrt (1 - 4 * s)) p))
      (psiRadial canonicalCutoff 1 r * ((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) +
        inner ℝ (psiWGrad x₀ τ x) ((-(2 / R)) • sphereOmega p)) t := by
    by_cases hsmall : r < 3 / 8
    · have hcont_r : ContinuousAt (fun s => dist x₀ (sphereParam (Real.sqrt (1 - 4 * s)) p)) t :=
        (continuous_const.dist continuous_id).continuousAt.comp hγ_d.continuousAt
      have hev : (fun s => psiWVal x₀ (t₀ - s) (sphereParam (Real.sqrt (1 - 4 * s)) p)) =ᶠ[nhds t]
          (fun s => wKernel 0 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * s)) p)) (t₀ - s)) := by
        filter_upwards [hcont_r.eventually (gt_mem_nhds hsmall)] with s hs
        unfold psiWVal psiRadial
        rw [div_one, canonicalCutoff.eq_one _ (by linarith), one_pow, one_mul]
      have hpsi₀ : psiRadial canonicalCutoff 1 r = 1 := by
        unfold psiRadial; rw [div_one, canonicalCutoff.eq_one _ (by linarith)]; norm_num
      have hp1₀ : (if r ≤ 1 / 4 then (0 : ℝ) else psiRadial' canonicalCutoff 1 r / r) = 0 := by
        split_ifs
        · rfl
        · rw [psiRadial'_eq_zero_of_le (by linarith), zero_div]
      refine (hw_joint.congr_of_eventuallyEq hev).congr_deriv ?_
      unfold psiWGrad psiWCoeff1
      rw [inner_smul_left, RCLike.conj_to_real]
      change ((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) -
          (wKernel 0 r τ / (2 * τ)) * inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p) =
        psiRadial canonicalCutoff 1 r * ((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) +
          ((if r ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r / r) * wKernel 0 r τ -
            psiRadial canonicalCutoff 1 r * (wKernel 0 r τ / (2 * τ))) *
            inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p)
      rw [hpsi₀, hp1₀]; ring
    · have hr_gt : 1 / 4 < r := by linarith
      have hr_pos : 0 < r := by linarith
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_deriv : HasDerivAt (fun s => dist x₀ (sphereParam (Real.sqrt (1 - 4 * s)) p))
          (inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p) / r) t := by
        have heq_sqrt : (fun s => dist x₀ (sphereParam (Real.sqrt (1 - 4 * s)) p)) =
            fun s => Real.sqrt (‖sphereParam (Real.sqrt (1 - 4 * s)) p - x₀‖ ^ 2) := by
          ext s; rw [dist_comm, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
        rw [heq_sqrt]
        have hsq_ne : ‖x - x₀‖ ^ 2 ≠ 0 := by
          have hr2 : ‖x - x₀‖ ^ 2 = r ^ 2 := by dsimp [r]; rw [dist_comm, dist_eq_norm]
          rw [hr2]; exact pow_ne_zero 2 hr_ne
        have hd := hnorm_sq.sqrt hsq_ne
        refine hd.congr_deriv ?_
        have hsqrt_r : Real.sqrt (‖x - x₀‖ ^ 2) = r := by
          dsimp [r]; rw [dist_comm, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
        change 2 * inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p) / (2 * Real.sqrt (‖x - x₀‖ ^ 2)) = _
        rw [hsqrt_r]; field_simp [hr_ne]
      have hpsi_d : HasDerivAt
          (fun s => psiRadial canonicalCutoff 1 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * s)) p)))
          (psiRadial' canonicalCutoff 1 r *
            (inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p) / r)) t :=
        HasDerivAt.comp (h₂ := psiRadial canonicalCutoff 1)
          (h := fun s => dist x₀ (sphereParam (Real.sqrt (1 - 4 * s)) p))
          t (hasDerivAt_psiRadial canonicalCutoff one_pos r) hr_deriv
      have hprod := hpsi_d.mul hw_joint
      refine hprod.congr_deriv ?_
      unfold psiWGrad psiWCoeff1
      rw [inner_smul_left, RCLike.conj_to_real]
      change psiRadial' canonicalCutoff 1 r *
            (inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p) / r) * wKernel 0 r τ +
          psiRadial canonicalCutoff 1 r *
            (((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) -
              (wKernel 0 r τ / (2 * τ)) * inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p)) =
        psiRadial canonicalCutoff 1 r * ((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) +
          ((if r ≤ 1 / 4 then 0 else psiRadial' canonicalCutoff 1 r / r) * wKernel 0 r τ -
            psiRadial canonicalCutoff 1 r * (wKernel 0 r τ / (2 * τ))) *
            inner ℝ (x - x₀) ((-(2 / R)) • sphereOmega p)
      rw [if_neg (not_le.mpr hr_gt)]
      field_simp [hr_ne]
      ring
  -- 5. Product rule with (1 - 4 s) * sin p.1
  have hpref_d : HasDerivAt (fun s => (1 - 4 * s) * Real.sin p.1) (-4 * Real.sin p.1) t := by
    have hlin : HasDerivAt (fun s => 1 - 4 * s) (-4) t := by
      simpa using ((hasDerivAt_id t).const_mul 4).const_sub 1
    exact hlin.mul_const (Real.sin p.1)
  have htotal := hpref_d.mul hu_d
  refine htotal.congr_deriv ?_
  unfold pulledBackTimeDeriv
  change -4 * Real.sin p.1 * psiWVal x₀ τ x +
      (1 - 4 * t) * Real.sin p.1 *
        (psiRadial canonicalCutoff 1 r * ((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) +
          inner ℝ (psiWGrad x₀ τ x) ((-(2 / R)) • sphereOmega p)) =
    Real.sin p.1 *
      ((-4) * psiWVal x₀ τ x +
        (1 - 4 * t) *
          (psiRadial canonicalCutoff 1 r * ((1 / τ - r ^ 2 / (4 * τ ^ 2)) * wKernel 0 r τ) +
            inner ℝ (psiWGrad x₀ τ x) ((-(2 / R)) • sphereOmega p)))
  ring

/-- Joint continuity of `(t, p) ↦ sin p.1 * pulledBackTimeDeriv x₀ t₀ t p` on
`{q : ℝ × (ℝ × ℝ) | q.1 < 1 / 8 ∧ q.1 < t₀}`. -/
private lemma continuousOn_sin_pulledBackTimeDeriv (x₀ : E3) (t₀ : ℝ) :
    ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) => Real.sin q.2.1 * pulledBackTimeDeriv x₀ t₀ q.1 q.2)
      {q : ℝ × (ℝ × ℝ) | q.1 < 1 / 8 ∧ q.1 < t₀} := by
  intro q ⟨hq1, hq2⟩
  have hR_pos : 0 < Real.sqrt (1 - 4 * q.1) := Real.sqrt_pos.mpr (by linarith)
  have hτ_pos : 0 < t₀ - q.1 := by linarith
  have hτ_ne : t₀ - q.1 ≠ 0 := ne_of_gt hτ_pos
  have h2τ_ne : 2 * (t₀ - q.1) ≠ 0 := ne_of_gt (by positivity)
  have h4τ2_ne : 4 * (t₀ - q.1) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  refine ContinuousAt.continuousWithinAt ?_
  unfold pulledBackTimeDeriv psiWVal psiWGrad psiWCoeff1
  dsimp only []
  have hR_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => Real.sqrt (1 - 4 * z.1)) q :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul continuousAt_fst))
  have hτ_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => t₀ - z.1) q :=
    continuousAt_const.sub continuousAt_fst
  have hx_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      sphereParam (Real.sqrt (1 - 4 * z.1)) z.2) q :=
    continuous_sphereParam_joint.continuousAt.comp (hR_ca.prodMk continuousAt_snd)
  have hr_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) q :=
    (continuous_const.dist continuous_id).continuousAt.comp hx_ca
  have hpsi_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      psiRadial canonicalCutoff 1 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2))) q :=
    continuous_psiRadial.continuousAt.comp hr_ca
  have hp1_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      if dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2) ≤ 1 / 4 then (0 : ℝ)
      else psiRadial' canonicalCutoff 1 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) /
        dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) q :=
    continuous_psi1_over_r.continuousAt.comp hr_ca
  have hw_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      wKernel 0 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) (t₀ - z.1)) q := by
    have hopen : IsOpen {r : ℝ × ℝ | 0 < r.2} := isOpen_lt continuous_const continuous_snd
    have hw0 : ContinuousAt (fun r : ℝ × ℝ => wKernel 0 r.1 r.2)
        (dist x₀ (sphereParam (Real.sqrt (1 - 4 * q.1)) q.2), t₀ - q.1) :=
      (continuousOn_wKernel_zero _ hτ_pos).continuousAt (hopen.mem_nhds hτ_pos)
    exact ContinuousAt.comp (g := fun r : ℝ × ℝ => wKernel 0 r.1 r.2)
      (f := fun z : ℝ × (ℝ × ℝ) =>
        (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2), t₀ - z.1))
      hw0 (hr_ca.prodMk hτ_ca)
  have hc1_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      (if dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2) ≤ 1 / 4 then 0
       else psiRadial' canonicalCutoff 1 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) /
         dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) *
        wKernel 0 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) (t₀ - z.1) -
      psiRadial canonicalCutoff 1 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) *
        (wKernel 0 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) (t₀ - z.1) /
          (2 * (t₀ - z.1)))) q :=
    (hp1_ca.mul hw_ca).sub (hpsi_ca.mul (hw_ca.div (continuousAt_const.mul hτ_ca) h2τ_ne))
  have hxrel_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      sphereParam (Real.sqrt (1 - 4 * z.1)) z.2 - x₀) q :=
    hx_ca.sub continuousAt_const
  have hgrad_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      ((if dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2) ≤ 1 / 4 then 0
        else psiRadial' canonicalCutoff 1 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) /
          dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) *
         wKernel 0 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) (t₀ - z.1) -
       psiRadial canonicalCutoff 1 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) *
         (wKernel 0 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) (t₀ - z.1) /
           (2 * (t₀ - z.1)))) •
        (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2 - x₀)) q :=
    hc1_ca.smul hxrel_ca
  have hom_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => sphereOmega z.2) q :=
    continuous_sphereOmega.continuousAt.comp continuousAt_snd
  have hH_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      (-(2 / Real.sqrt (1 - 4 * z.1))) • sphereOmega z.2) q :=
    ((continuousAt_const.div hR_ca (ne_of_gt hR_pos)).neg).smul hom_ca
  have hdtu_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      psiRadial canonicalCutoff 1 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) *
        ((1 / (t₀ - z.1) -
            (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) ^ 2 / (4 * (t₀ - z.1) ^ 2)) *
          wKernel 0 (dist x₀ (sphereParam (Real.sqrt (1 - 4 * z.1)) z.2)) (t₀ - z.1))) q :=
    hpsi_ca.mul
      (((continuousAt_const.div hτ_ca hτ_ne).sub
        ((hr_ca.pow 2).div (continuousAt_const.mul (hτ_ca.pow 2)) h4τ2_ne)).mul hw_ca)
  have hsin_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => Real.sin z.2.1) q :=
    Real.continuous_sin.continuousAt.comp (continuous_fst.comp continuous_snd).continuousAt
  have h14_ca : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => 1 - 4 * z.1) q :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_fst)
  exact hsin_ca.mul
    (((continuousAt_const.mul (hpsi_ca.mul hw_ca)).add
      (h14_ca.mul (hdtu_ca.add (hgrad_ca.inner hH_ca)))))

set_option maxHeartbeats 800000 in
/-- **Exact Brakke identity `brakke_psiW` on the shrinking round 2-sphere:**
Proved via spherical coordinates `(θ, φ) ∈ (0, π) × (0, 2π)`:
1. For any `C^2` function `u : E3 → ℝ`, the spherical Laplacian
   `Δ_{S_R} u = R^{-2} (sin θ)^{-1} ∂_θ(sin θ ∂_θ f) + R^{-2} (sin θ)^{-2} ∂_φ^2 f`
   integrates to `0` over `(0, π) × (0, 2π)` by Fubini + 1D FTC (`sin 0 = sin π = 0`,
   `2π`-periodicity in `φ`).
2. Differentiating `t ↦ ∫_0^π ∫_0^{2π} u(Φ_{R(t)}(θ, φ), t) R(t)^2 sin θ dφ dθ` using
   `R'(t) = -2 / R(t)` and `(R(t)^2)' = -4 = -|H|^2 R(t)^2` gives
   `∂_t^{amb} u + ⟨∇u, H⟩ - |H|^2 u = -boxStarPsiW - Δ_{S_R} u`, and 1D FTC in `t` yields `brakke_psiW`. -/
theorem shrinkingSphere_brakke_psiW (x₀ : E3) (t₀ τ₁ τ₂ : ℝ)
    (hτ1 : 0 < τ₁) (hτ12 : τ₁ < τ₂) (hτ2 : τ₂ ≤ 1)
    (hI : Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ Set.Ico (0 : ℝ) (1 / 8)) :
    ThetaTilde canonicalCutoff 0 1 shrinkingSphereMu x₀ t₀ τ₂ -
      ThetaTilde canonicalCutoff 0 1 shrinkingSphereMu x₀ t₀ τ₁ =
      ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if _h : dist x₀ x < 1 then
          boxStarPsiW canonicalCutoff (shrinkingSphereFrameTotal x₀ x t) (t₀ - t)
        else 0) ∂(shrinkingSphereMu t) := by
  -- Define F(t) := ∫ p in sphereBox, ((1 - 4 t) * sin p.1) * psiWVal x₀ (t₀ - t) (sphereParam (√(1 - 4 t)) p)
  set a := t₀ - τ₂
  set b := t₀ - τ₁
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb_mem : b ∈ Set.Ico (0 : ℝ) (1 / 8) := hI ⟨hab, le_rfl⟩
  -- Choose a compact neighborhood [a - δ, b + δ] ⊂ (-∞, 1/8) ∩ (-∞, t₀) so every t ∈ [a, b]
  -- has an open ball inside it for hasDerivAt_integral_of_dominated_loc_of_deriv_le!
  set δ := (min (1 / 8 - b) τ₁) / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have h1 : 0 < 1 / 8 - b := by linarith [hb_mem.2]
    positivity
  have hbδ_18 : b + δ < 1 / 8 := by
    have : δ ≤ (1 / 8 - b) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [hb_mem.2]
  have hbδ_t₀ : b + δ < t₀ := by
    have : δ ≤ τ₁ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp [b] at *; linarith
  let J_ext := Set.Icc (a - δ) (b + δ)
  let K : Set (ℝ × ℝ) := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)
  have hsub_K : sphereBox ⊆ K := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hJK_compact : IsCompact (J_ext ×ˢ K) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hJK_ne : (J_ext ×ˢ K).Nonempty :=
    ⟨(a, (0, 0)), ⟨⟨by linarith, by linarith⟩,
      ⟨⟨le_rfl, le_of_lt Real.pi_pos⟩, ⟨le_rfl, by positivity⟩⟩⟩⟩
  let Φ : ℝ → (ℝ × ℝ) → ℝ := fun s p =>
    ((1 - 4 * s) * Real.sin p.1) * psiWVal x₀ (t₀ - s) (sphereParam (Real.sqrt (1 - 4 * s)) p)
  let Φ' : ℝ → (ℝ × ℝ) → ℝ := fun s p =>
    Real.sin p.1 * pulledBackTimeDeriv x₀ t₀ s p
  -- Uniform bound B on ‖Φ' s p‖ over compact J_ext ×ˢ K!
  have hΦ'_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Φ' q.1 q.2) (J_ext ×ˢ K) := by
    refine (continuousOn_sin_pulledBackTimeDeriv x₀ t₀).mono ?_
    intro q hq
    exact ⟨by linarith [hq.1.2], by linarith [hq.1.2]⟩
  obtain ⟨q_max, _, hq_max⟩ := hJK_compact.exists_isMaxOn hJK_ne hΦ'_cont.norm
  set B := ‖Φ' q_max.1 q_max.2‖
  have hfin_box : IsFiniteMeasure (volume.restrict sphereBox) := by
    constructor
    rw [Measure.restrict_apply_univ]
    unfold sphereBox
    change (volume.prod volume) (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) < ⊤
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- Continuity of Φ s and Φ' s in p for any s < min (1/8) t₀
  have hΦ_cont_p : ∀ s : ℝ, s < 1 / 8 → s < t₀ → Continuous (Φ s) := by
    intro s hs1 hs2
    unfold Φ psiWVal
    have hsp : Continuous (sphereParam (Real.sqrt (1 - 4 * s))) := continuous_sphereParam _
    have hr : Continuous (fun p : ℝ × ℝ => dist x₀ (sphereParam (Real.sqrt (1 - 4 * s)) p)) :=
      continuous_const.dist hsp
    have hw : Continuous (fun r : ℝ => wKernel 0 r (t₀ - s)) := by
      unfold wKernel fQuad; simp only [zero_mul, mul_zero, sub_zero, add_zero]
      exact continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))
    exact (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
      ((continuous_psiRadial.comp hr).mul (hw.comp hr))
  have hΦ'_cont_p : ∀ s : ℝ, s < 1 / 8 → s < t₀ → Continuous (Φ' s) := by
    intro s hs1 hs2
    have hopen : IsOpen {q : ℝ × (ℝ × ℝ) | q.1 < 1 / 8 ∧ q.1 < t₀} :=
      (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_fst continuous_const)
    rw [continuous_iff_continuousAt]
    intro p
    have hmem : (s, p) ∈ {q : ℝ × (ℝ × ℝ) | q.1 < 1 / 8 ∧ q.1 < t₀} := ⟨hs1, hs2⟩
    have hca := ((continuousOn_sin_pulledBackTimeDeriv x₀ t₀) (s, p) hmem).continuousAt
      (hopen.mem_nhds hmem)
    exact ContinuousAt.comp (g := fun q : ℝ × (ℝ × ℝ) => Φ' q.1 q.2)
      (f := fun p' : ℝ × ℝ => (s, p')) hca (continuousAt_const.prodMk continuousAt_id)
  -- Differentiate t ↦ ∫ p in sphereBox, Φ t p under the integral sign for every t ∈ [a, b]!
  let boxInt : ℝ → ℝ := fun t =>
    ∫ x, (if _h : dist x₀ x < 1 then
      boxStarPsiW canonicalCutoff (shrinkingSphereFrameTotal x₀ x t) (t₀ - t)
    else 0) ∂(shrinkingSphereMu t)
  have hderiv_F : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => ∫ p in sphereBox, Φ s p ∂volume) (-boxInt t) t := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have htI := hI ht
    have ht_lt_t₀ : t < t₀ := by dsimp [b] at ht; linarith [ht.2]
    have hJ_nhds : J_ext ∈ nhds t :=
      Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    -- Integrability of Φ t on sphereBox
    have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_ne : K.Nonempty :=
      ⟨(0, 0), ⟨⟨le_rfl, le_of_lt Real.pi_pos⟩, ⟨le_rfl, by positivity⟩⟩⟩
    have hint_of_cont : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → IntegrableOn f sphereBox volume := by
      intro f hf
      obtain ⟨p_m, _, hpm⟩ := hK_compact.exists_isMaxOn hK_ne hf.norm.continuousOn
      refine Integrable.of_bound hf.aestronglyMeasurable ‖f p_m‖ ?_
      filter_upwards [ae_restrict_mem measurableSet_sphereBox] with p hp
      exact hpm (hsub_K hp)
    have hΦt_int : Integrable (Φ t) (volume.restrict sphereBox) :=
      hint_of_cont (hΦ_cont_p t htI.2 ht_lt_t₀)
    have hmeas_ev : ∀ᶠ s : ℝ in nhds t, AEStronglyMeasurable (Φ s) (volume.restrict sphereBox) := by
      filter_upwards [hJ_nhds] with s hs
      exact (hΦ_cont_p s (by linarith [hs.2]) (by linarith [hs.2])).aestronglyMeasurable
    have hbound_ae : ∀ᵐ p ∂(volume.restrict sphereBox), ∀ s ∈ J_ext, ‖Φ' s p‖ ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_sphereBox] with p hp s hs
      have hmem_JK : (s, p) ∈ J_ext ×ˢ K := ⟨hs, hsub_K hp⟩
      exact hq_max hmem_JK
    have hdiff_ae : ∀ᵐ p ∂(volume.restrict sphereBox), ∀ s ∈ J_ext, HasDerivAt (fun u => Φ u p) (Φ' s p) s := by
      filter_upwards [ae_restrict_mem measurableSet_sphereBox] with p _ s hs
      exact hasDerivAt_pulledBack_psiW_time x₀ (by linarith [hs.2]) (by linarith [hs.2]) p
    have hd : HasDerivAt (fun s => ∫ p in sphereBox, Φ s p ∂volume)
        (∫ p in sphereBox, Φ' t p ∂volume) t :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ') (bound := fun _ => B)
        hJ_nhds hmeas_ev hΦt_int (hΦ'_cont_p t htI.2 ht_lt_t₀).aestronglyMeasurable
        hbound_ae (integrable_const B) hdiff_ae).2
    -- Identify ∫ p in sphereBox, Φ' t p = -boxInt t using pulledBackTimeDeriv_eq_neg_boxStar_sub_div + integral_sphereDiv_eq_zero!
    refine hd.congr_deriv ?_
    set R := Real.sqrt (1 - 4 * t)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [htI.2])
    have hR_sq : R ^ 2 = 1 - 4 * t := Real.sq_sqrt (by linarith [htI.2])
    let bsTerm : ℝ × ℝ → ℝ := fun p =>
      ((1 - 4 * t) * Real.sin p.1) * smoothBoxStarIntegrand x₀ R (t₀ - t) (sphereParam R p)
    let divTerm : ℝ × ℝ → ℝ := fun p =>
      sphereDivTheta x₀ R (t₀ - t) p + sphereDivPhi x₀ R (t₀ - t) p
    have hΦ'_eq : Φ' t = fun p => -bsTerm p - divTerm p := by
      funext p
      dsimp only [Φ', bsTerm, divTerm]
      rw [pulledBackTimeDeriv_eq_neg_boxStar_sub_div x₀ t₀ t htI ht_lt_t₀ p]
      ring
    rw [hΦ'_eq]
    have hopen : IsOpen {q : ℝ × E3 | q.1 < 1 / 8 ∧ q.1 < t₀} :=
      (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_fst continuous_const)
    have hcont_bs : Continuous (fun x : E3 => smoothBoxStarIntegrand x₀ R (t₀ - t) x) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact ((continuousOn_smoothBoxStar_joint x₀ t₀ (t, x) ⟨htI.2, ht_lt_t₀⟩).continuousAt
        (hopen.mem_nhds ⟨htI.2, ht_lt_t₀⟩)).comp
        (Continuous.prodMk continuous_const continuous_id).continuousAt
    have hint_bs : IntegrableOn (fun p => -bsTerm p) sphereBox volume :=
      (hint_of_cont ((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
        (hcont_bs.comp (continuous_sphereParam R)))).neg
    have hint_div : IntegrableOn divTerm sphereBox volume :=
      hint_of_cont ((continuous_sphereDivTheta x₀ (by linarith)).add
        (continuous_sphereDivPhi x₀ (by linarith)))
    rw [integral_sub hint_bs hint_div,
      show ∫ p in sphereBox, divTerm p ∂volume = 0 from
        integral_sphereDiv_eq_zero x₀ hR_pos (by linarith),
      sub_zero, integral_neg]
    congr 1
    change ∫ p in sphereBox, bsTerm p ∂volume = boxInt t
    have hae : (fun x => if _h : dist x₀ x < 1 then
          boxStarPsiW canonicalCutoff (shrinkingSphereFrameTotal x₀ x t) (t₀ - t)
        else 0) =ᵐ[shrinkingSphereMu t]
        (fun x => smoothBoxStarIntegrand x₀ R (t₀ - t) x) := by
      filter_upwards [ae_sphereSurfaceMeasure_norm_sq R] with x hx
      rw [hR_sq] at hx
      exact smoothBoxStarIntegrand_eq_on_sphere x₀ t₀ t htI x hx
    have hbox_eq : boxInt t = ∫ p in sphereBox, bsTerm p ∂volume := by
      dsimp only [boxInt]
      rw [integral_congr_ae hae]
      unfold shrinkingSphereMu
      rw [(integrable_and_integral_sphereSurfaceMeasure hR_pos hcont_bs).2, hR_sq]
    exact hbox_eq.symm
  -- Apply 1D FTC on [a, b] = [t₀ - τ₂, t₀ - τ₁]!
  have hint_time : IntervalIntegrable (fun t => -boxInt t) volume a b :=
    ((shrinkingSphere_time_integrable x₀ t₀ τ₁ τ₂ hτ1 hτ12 hτ2 hI).2).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F hint_time
  rw [intervalIntegral.integral_neg] at hftc
  -- Identify ThetaTilde(τ₂) = ∫ p in sphereBox, Φ a p and ThetaTilde(τ₁) = ∫ p in sphereBox, Φ b p!
  have hTheta : ∀ τ : ℝ, 0 < τ → t₀ - τ ∈ Set.Ico (0 : ℝ) (1 / 8) →
      ThetaTilde canonicalCutoff 0 1 shrinkingSphereMu x₀ t₀ τ =
        ∫ p in sphereBox, Φ (t₀ - τ) p ∂volume := by
    intro τ hτ ht_mem
    unfold ThetaTilde shrinkingSphereMu
    set R := Real.sqrt (1 - 4 * (t₀ - τ))
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [ht_mem.2])
    have hR_sq : R ^ 2 = 1 - 4 * (t₀ - τ) := Real.sq_sqrt (by linarith [ht_mem.2])
    have hcont_u : Continuous (fun x : E3 =>
        psiCutoff canonicalCutoff 1 x₀ x * wKernel 0 (dist x₀ x) τ) := by
      unfold psiCutoff
      have hw : Continuous (fun r : ℝ => wKernel 0 r τ) := by
        unfold wKernel fQuad; simp only [zero_mul, mul_zero, sub_zero, add_zero]
        exact continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))
      exact (continuous_psiRadial.comp (continuous_const.dist continuous_id)).mul
        (hw.comp (continuous_const.dist continuous_id))
    rw [(integrable_and_integral_sphereSurfaceMeasure hR_pos hcont_u).2, hR_sq]
    dsimp [Φ, psiWVal, psiCutoff]
    have hsub_τ : t₀ - (t₀ - τ) = τ := by ring
    rw [hsub_τ]
  have hTh2 : ThetaTilde canonicalCutoff 0 1 shrinkingSphereMu x₀ t₀ τ₂ =
      ∫ p in sphereBox, Φ a p ∂volume :=
    hTheta τ₂ (lt_trans hτ1 hτ12) (hI ⟨le_rfl, hab⟩)
  have hTh1 : ThetaTilde canonicalCutoff 0 1 shrinkingSphereMu x₀ t₀ τ₁ =
      ∫ p in sphereBox, Φ b p ∂volume :=
    hTheta τ₁ hτ1 hb_mem
  rw [hTh2, hTh1]
  change (∫ p in sphereBox, Φ a p ∂volume) - (∫ p in sphereBox, Φ b p ∂volume) =
    ∫ t in a..b, boxInt t
  linarith

/-- Concrete, non-empty `CurvedBrakkeFlowData` witness on the flat `ℝ³` shrinking round 2-sphere
`‖x‖^2 = 1 - 4 t` (`t ∈ [0, 1/8)`), instantiating Proposition 2.6 cleanly. -/
def shrinkingSphereBrakkeFlow : CurvedBrakkeFlowData flatR3Geom canonicalCutoff where
  I := Set.Ico (0 : ℝ) (1 / 8)
  μ := shrinkingSphereMu
  A₀ := 4 * Real.pi
  hA₀_nonneg := by positivity
  hμ_finite := fun t ht => by
    have hR : 0 < Real.sqrt (1 - 4 * t) := Real.sqrt_pos.mpr (by linarith [ht.2])
    rw [shrinkingSphereMu, sphereSurfaceMeasure_univ_eq hR]
    exact ENNReal.ofReal_ne_top
  hμ_area_le := fun t ht => by
    have hR : 0 < Real.sqrt (1 - 4 * t) := Real.sqrt_pos.mpr (by linarith [ht.2])
    rw [shrinkingSphereMu, sphereSurfaceMeasure_univ_eq hR,
      ENNReal.toReal_ofReal (by positivity), Real.sq_sqrt (by linarith [ht.2])]
    nlinarith [ht.1, Real.pi_pos]
  frameAt := fun x₀ x t _ => shrinkingSphereFrameTotal x₀ x t
  hInt_psiW := fun x₀ t₀ t ht hlt => (shrinkingSphere_slice_integrable x₀ t₀ t ht hlt).1
  hInt_drift_slice := fun x₀ t₀ => Filter.Eventually.of_forall fun t ht hlt =>
    (shrinkingSphere_slice_integrable x₀ t₀ t ht hlt).2.1
  hInt_boxStar_slice := fun x₀ t₀ => Filter.Eventually.of_forall fun t ht hlt =>
    (shrinkingSphere_slice_integrable x₀ t₀ t ht hlt).2.2
  hInt_drift_time := fun x₀ t₀ τ₁ τ₂ h1 h12 h2 hI =>
    (shrinkingSphere_time_integrable x₀ t₀ τ₁ τ₂ h1 h12 (by simpa [flatR3Geom] using h2) hI).1
  hInt_boxStar_time := fun x₀ t₀ τ₁ τ₂ h1 h12 h2 hI =>
    (shrinkingSphere_time_integrable x₀ t₀ τ₁ τ₂ h1 h12 (by simpa [flatR3Geom] using h2) hI).2
  brakke_psiW := fun x₀ t₀ τ₁ τ₂ h1 h12 h2 hI =>
    shrinkingSphere_brakke_psiW x₀ t₀ τ₁ τ₂ h1 h12 (by simpa [flatR3Geom] using h2) hI

/-- Concrete non-vacuity check: `prop26_monotonicity` applies directly to `shrinkingSphereBrakkeFlow`
on `[t₀ - τ₂, t₀ - τ₁] ⊆ [0, 1/8)` (e.g. `t₀ = 1/8`, `τ₁ = 1/32`, `τ₂ = 1/16`), yielding a concrete
strictly nonnegative monotonicity difference on the shrinking round 2-sphere in `ℝ³`. -/
theorem witness_prop26_monotonicity_on_shrinking_sphere (x₀ : E3) :
    ThetaHat canonicalCutoff flatR3Geom.K₀ flatR3Geom.r₀
      shrinkingSphereBrakkeFlow.A₀ shrinkingSphereBrakkeFlow.μ x₀ (1 / 8) (1 / 16) -
    ThetaHat canonicalCutoff flatR3Geom.K₀ flatR3Geom.r₀
      shrinkingSphereBrakkeFlow.A₀ shrinkingSphereBrakkeFlow.μ x₀ (1 / 8) (1 / 32) ≥ 0 := by
  have hsub : Set.Icc ((1 / 8 : ℝ) - 1 / 16) ((1 / 8 : ℝ) - 1 / 32) ⊆
      shrinkingSphereBrakkeFlow.I := by
    intro t ht
    change t ∈ Set.Ico (0 : ℝ) (1 / 8)
    constructor <;> linarith [ht.1, ht.2]
  have hm := prop26_monotonicity shrinkingSphereBrakkeFlow x₀ (1 / 8) (1 / 32) (1 / 16)
    (by norm_num) (by norm_num) (by norm_num [flatR3Geom]) hsub
  linarith [hm.1, hm.2]

end CurvedMCFMult1

end
