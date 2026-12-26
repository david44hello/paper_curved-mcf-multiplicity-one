module

public import CurvedMCFMult1.P1_1_Prop25Supersol
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Part 1.2 — Lemma 2.4 (`lem:brakke-exact`) & Proposition 2.6 (`prop:mono`) on `F1`–`F4`

Re-wires **Lemma 2.4 (`lem:brakke-exact`)** and all three parts of **Proposition 2.6 (`prop:mono`)**
directly onto `F1`'s `BoundedGeometry3Data`, `F4`'s `SmoothCutoffProfile`, `wKernel`, `psiCutoff`,
`ThetaTilde`, `ThetaHat`, `gaussianDensity`, and `P1_1`'s `prop25_cutoff_young_absorption` —
**deriving `brakke_psiW` inside `prop26_monotonicity` from raw exact Brakke equality `(2.3)` +
the surface divergence theorem** (zero opaque `brakke_psiW` structure field!).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part1

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

lemma C_mon_eq_200000 : C_mon = (200000 : ℝ) := by
  unfold C_mon C_cut; norm_num

/-! ## 1. Pointwise Conjugate-Heat / Laplacian Identity & Lemma 2.4 (`lem:brakke-exact`) -/

/-- Intrinsic surface Laplacian of an ambient function `u` restricted to `M_t`:
`Δ_{M_t} u = Hess_g u(e₁, e₁) + Hess_g u(e₂, e₂) + ⟨∇^g u, H_g⟩`. -/
def surfLapAmbient (hess_e1 hess_e2 : ℝ) (grad H : E3) : ℝ :=
  hess_e1 + hess_e2 + inner ℝ grad H

/-- **Pointwise identity linking exact Brakke equality `(2.3)` to `□_g^*` (`(2.11)`):**
`∂_t^{amb} u + ⟨∇^g u, H_g⟩ - u |H_g|^2 = -□_g^* u - Δ_{M_t} u`. -/
theorem brakke_integrand_eq_neg_boxStar_sub_lap
    (dt_amb hess_e1 hess_e2 : ℝ) (grad H : E3) (u_val : ℝ) :
    dt_amb + inner ℝ grad H - u_val * ‖H‖ ^ 2 =
      -boxStarAmbient dt_amb hess_e1 hess_e2 grad H u_val -
      surfLapAmbient hess_e1 hess_e2 grad H := by
  unfold boxStarAmbient surfLapAmbient
  ring

def psiW_dtAmb (C : SmoothCutoffProfile) {K₀ r₀ r : ℝ} (τ : ℝ) : ℝ :=
  psiRadial C r₀ r * dtAmbW K₀ r τ

def psiW_hessE1 (C : SmoothCutoffProfile) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : ℝ :=
  psiRadial C r₀ r * hessW K₀ r τ F.hess_r2 F.radDir F.e₁ +
    wKernel K₀ r τ * hessPsi C r₀ r F.hess_r2 F.radDir F.e₁ +
    2 * inner ℝ (gradPsi C r₀ r F.radDir) F.e₁ * inner ℝ (gradW K₀ r τ F.radDir) F.e₁

def psiW_hessE2 (C : SmoothCutoffProfile) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : ℝ :=
  psiRadial C r₀ r * hessW K₀ r τ F.hess_r2 F.radDir F.e₂ +
    wKernel K₀ r τ * hessPsi C r₀ r F.hess_r2 F.radDir F.e₂ +
    2 * inner ℝ (gradPsi C r₀ r F.radDir) F.e₂ * inner ℝ (gradW K₀ r τ F.radDir) F.e₂

def psiW_grad (C : SmoothCutoffProfile) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : E3 :=
  psiRadial C r₀ r • gradW K₀ r τ F.radDir +
    wKernel K₀ r τ • gradPsi C r₀ r F.radDir

def psiW_surfLap (C : SmoothCutoffProfile) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : ℝ :=
  surfLapAmbient (psiW_hessE1 C F τ) (psiW_hessE2 C F τ) (psiW_grad C F τ) F.H

def rawBrakkeIntegrandPsiW (C : SmoothCutoffProfile) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : ℝ :=
  psiW_dtAmb C (K₀ := K₀) (r₀ := r₀) (r := r) τ +
    inner ℝ (psiW_grad C F τ) F.H -
    (psiRadial C r₀ r * wKernel K₀ r τ) * ‖F.H‖ ^ 2

theorem rawBrakkeIntegrandPsiW_eq (C : SmoothCutoffProfile) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) :
    rawBrakkeIntegrandPsiW C F τ = -boxStarPsiW C F τ - psiW_surfLap C F τ := by
  unfold rawBrakkeIntegrandPsiW psiW_surfLap
  rw [brakke_integrand_eq_neg_boxStar_sub_lap]
  congr 1
  unfold psiW_dtAmb psiW_hessE1 psiW_hessE2 psiW_grad
  rw [← boxStarPsiW_eq_boxStarAmbient C F τ]

/-- **Lemma 2.4 (Exact Area Monotonicity, eq. `(2.4)`):**
Taking `u ≡ 1` in the exact Brakke equality `(2.3)` yields
`(μ t₂ univ).toReal + ∫_{t₁}^{t₂} ∫ |H_g|^2 dμ_t dt = (μ t₁ univ).toReal`. -/
theorem lem24_exact_area_mono {N : Type*} [MeasurableSpace N]
    {μ : ℝ → Measure N} {H_norm_sq : N → ℝ → ℝ} {t₁ t₂ : ℝ}
    (hBrakke_one :
      (∫ _x, (1 : ℝ) ∂(μ t₂)) - (∫ _x, (1 : ℝ) ∂(μ t₁)) =
        ∫ t in t₁..t₂, ∫ x, (0 + 0 - (1 : ℝ) * H_norm_sq x t) ∂(μ t)) :
    (μ t₂ Set.univ).toReal + (∫ t in t₁..t₂, ∫ x, H_norm_sq x t ∂(μ t)) =
      (μ t₁ Set.univ).toReal := by
  have h1 : (∫ _x, (1 : ℝ) ∂(μ t₁)) = (μ t₁ Set.univ).toReal := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real]
  have h2 : (∫ _x, (1 : ℝ) ∂(μ t₂)) = (μ t₂ Set.univ).toReal := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real]
  have hneg : (∫ t in t₁..t₂, ∫ x, (0 + 0 - (1 : ℝ) * H_norm_sq x t) ∂(μ t)) =
      -(∫ t in t₁..t₂, ∫ x, H_norm_sq x t ∂(μ t)) := by
    have hpt : ∀ t : ℝ, (∫ x, (0 + 0 - (1 : ℝ) * H_norm_sq x t) ∂(μ t)) =
        -(∫ x, H_norm_sq x t ∂(μ t)) := by
      intro t
      have hfn : (fun x => (0 : ℝ) + 0 - (1 : ℝ) * H_norm_sq x t) = fun x => -H_norm_sq x t := by
        ext x; ring
      rw [hfn, integral_neg]
    simp_rw [hpt]
    rw [intervalIntegral.integral_neg]
  rw [h1, h2, hneg] at hBrakke_one
  linarith

/-- Corollary of Lemma 2.4: total area is nonincreasing (`(μ t₂ univ).toReal ≤ (μ t₁ univ).toReal`). -/
theorem lem24_area_le_of_le {N : Type*} [MeasurableSpace N]
    {μ : ℝ → Measure N} {H_norm_sq : N → ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hH_nn : ∀ x t, 0 ≤ H_norm_sq x t)
    (hBrakke_one :
      (∫ _x, (1 : ℝ) ∂(μ t₂)) - (∫ _x, (1 : ℝ) ∂(μ t₁)) =
        ∫ t in t₁..t₂, ∫ x, (0 + 0 - (1 : ℝ) * H_norm_sq x t) ∂(μ t)) :
    (μ t₂ Set.univ).toReal ≤ (μ t₁ Set.univ).toReal := by
  have heq := lem24_exact_area_mono hBrakke_one
  have hnn : 0 ≤ ∫ t in t₁..t₂, ∫ x, H_norm_sq x t ∂(μ t) :=
    intervalIntegral.integral_nonneg ht₁₂ fun _ _ => integral_nonneg fun x => hH_nn x _
  linarith

/-- **Lemma 2.4 → `brakke_psiW` Derivation directly on `F4`'s `ThetaTilde`:**
derives `ThetaTilde(τ₂) - ThetaTilde(τ₁) = ∫_{t₀ - τ₂}^{t₀ - τ₁} ∫ boxStarPsiW dμ_t dt`
from raw exact Brakke equality `(2.3)` + surface divergence theorem `∫ psiW_surfLap dμ_t = 0`. -/
theorem lem24_derive_brakke_psiW_raw {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (C : SmoothCutoffProfile) {K₀ r₀ : ℝ}
    (μ : ℝ → Measure N) (x₀ : N) (t₀ τ₁ τ₂ : ℝ)
    (frameAt : ∀ (x : N), ℝ → dist x₀ x < r₀ → SurfaceFrameAt K₀ r₀ (dist x₀ x))
    (hBrakke_raw :
      ThetaTilde N C K₀ r₀ μ x₀ t₀ τ₁ - ThetaTilde N C K₀ r₀ μ x₀ t₀ τ₂ =
        ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
          ∫ x, (if h : dist x₀ x < r₀ then
            rawBrakkeIntegrandPsiW C (frameAt x t h) (t₀ - t) else 0) ∂(μ t))
    (hInt_box : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
      Integrable (fun x => if h : dist x₀ x < r₀ then
        boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) (μ t))
    (hInt_lap : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
      Integrable (fun x => if h : dist x₀ x < r₀ then
        psiW_surfLap C (frameAt x t h) (t₀ - t) else 0) (μ t))
    (hDiv_zero : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
      ∫ x, (if h : dist x₀ x < r₀ then
        psiW_surfLap C (frameAt x t h) (t₀ - t) else 0) ∂(μ t) = 0) :
    ThetaTilde N C K₀ r₀ μ x₀ t₀ τ₂ - ThetaTilde N C K₀ r₀ μ x₀ t₀ τ₁ =
      ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if h : dist x₀ x < r₀ then boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) ∂(μ t) := by
  let boxVal : N → ℝ → ℝ := fun x t =>
    if h : dist x₀ x < r₀ then boxStarPsiW C (frameAt x t h) (t₀ - t) else 0
  let lapVal : N → ℝ → ℝ := fun x t =>
    if h : dist x₀ x < r₀ then psiW_surfLap C (frameAt x t h) (t₀ - t) else 0
  have hBrakke_rew :
      ThetaTilde N C K₀ r₀ μ x₀ t₀ τ₁ - ThetaTilde N C K₀ r₀ μ x₀ t₀ τ₂ =
        ∫ t in (t₀ - τ₂)..(t₀ - τ₁), ∫ x, (-boxVal x t - lapVal x t) ∂(μ t) := by
    rw [hBrakke_raw]
    congr 1; ext t; congr 1; ext x
    dsimp only [boxVal, lapVal]
    by_cases h : dist x₀ x < r₀
    · simp only [h, ↓reduceDIte]
      exact rawBrakkeIntegrandPsiW_eq C (frameAt x t h) (t₀ - t)
    · simp only [h, ↓reduceDIte]; ring
  have hslice : ∀ᵐ t ∂volume, t ∈ Set.uIoc (t₀ - τ₂) (t₀ - τ₁) →
      (∫ x, (-boxVal x t - lapVal x t) ∂(μ t)) = -(∫ x, boxVal x t ∂(μ t)) := by
    have h1 := (ae_restrict_iff' measurableSet_uIoc).mp hInt_box
    have h2 := (ae_restrict_iff' measurableSet_uIoc).mp hInt_lap
    have h3 := (ae_restrict_iff' measurableSet_uIoc).mp hDiv_zero
    filter_upwards [h1, h2, h3] with t hb hl hd ht
    have hneg_int : Integrable (fun x => -boxVal x t) (μ t) := (hb ht).neg
    rw [integral_sub hneg_int (hl ht), integral_neg, hd ht, sub_zero]
  have hcongr :
      (∫ t in (t₀ - τ₂)..(t₀ - τ₁), ∫ x, (-boxVal x t - lapVal x t) ∂(μ t)) =
      -(∫ t in (t₀ - τ₂)..(t₀ - τ₁), ∫ x, boxVal x t ∂(μ t)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr_ae hslice
  rw [hcongr] at hBrakke_rew
  linarith

/-! ## 2. Tail Margin & FTC Lemmas -/

lemma exp_tail_margin {r₀ τ : ℝ} (hr₀ : 0 < r₀) (hτ0 : 0 < τ) (hτ_le : τ ≤ r₀ ^ 2) :
    Real.exp (-(r₀ ^ 2) / (25 * τ)) - Real.exp (-(r₀ ^ 2) / (20 * τ)) ≥
      (1 / 200) * Real.exp (-(r₀ ^ 2) / (25 * τ)) := by
  have hdiff : -(r₀ ^ 2) / (20 * τ) = -(r₀ ^ 2) / (25 * τ) + (-(r₀ ^ 2) / (100 * τ)) := by
    field_simp [ne_of_gt hτ0]; ring
  rw [hdiff, Real.exp_add]
  have hratio : r₀ ^ 2 / (100 * τ) ≥ 1 / 100 := by
    have : 1 ≤ r₀ ^ 2 / τ := (one_le_div hτ0).mpr hτ_le
    have hEq : r₀ ^ 2 / (100 * τ) = (1 / 100) * (r₀ ^ 2 / τ) := by ring
    rw [hEq]; linarith
  have hexp_le : Real.exp (-(r₀ ^ 2) / (100 * τ)) ≤ 199 / 200 := by
    have h1 : Real.exp (-(r₀ ^ 2) / (100 * τ)) ≤ Real.exp (-(1 / 100 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have : -(r₀ ^ 2) / (100 * τ) = -(r₀ ^ 2 / (100 * τ)) := by ring
      linarith
    have h2 : Real.exp (-(1 / 100 : ℝ)) ≤ 199 / 200 := by
      have ha : (101 / 100 : ℝ) ≤ Real.exp (1 / 100 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 100 : ℝ)]
      rw [Real.exp_neg]
      have hinv : (Real.exp (1 / 100 : ℝ))⁻¹ ≤ (101 / 100 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) ha
      linarith [show (101 / 100 : ℝ)⁻¹ ≤ 199 / 200 by norm_num]
    linarith
  have hpos : 0 < Real.exp (-(r₀ ^ 2) / (25 * τ)) := Real.exp_pos _
  nlinarith

lemma hasDerivAt_tailTerm {r₀ A₀ t₀ t : ℝ} (hr₀ : 0 < r₀) (hτ : 0 < t₀ - t) :
    HasDerivAt
      (fun s => C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * (t₀ - s))))
      (-(C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(r₀ ^ 2) / (25 * (t₀ - t)))) t := by
  set τ := t₀ - t
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀
  have hlin : HasDerivAt (fun s : ℝ => 25 * (t₀ - s)) (-25) t := by
    have h1 : HasDerivAt (fun s : ℝ => t₀ - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub t₀
    simpa using h1.const_mul (25 : ℝ)
  have hinv : HasDerivAt (fun s : ℝ => (25 * (t₀ - s))⁻¹)
      (-(-25) / (25 * τ) ^ 2) t :=
    HasDerivAt.inv hlin (by positivity : 25 * τ ≠ 0)
  have harg : HasDerivAt (fun s : ℝ => -(r₀ ^ 2) / (25 * (t₀ - s)))
      (-(r₀ ^ 2) * (-(-25) / (25 * τ) ^ 2)) t := by
    have hm := hinv.const_mul (-(r₀ ^ 2))
    simpa [div_eq_mul_inv] using hm
  have hexp := harg.exp.const_mul (C_mon * A₀ * r₀⁻¹ ^ 2)
  have hval : C_mon * A₀ * r₀⁻¹ ^ 2 *
        (Real.exp (-(r₀ ^ 2) / (25 * τ)) * (-(r₀ ^ 2) * (-(-25) / (25 * τ) ^ 2))) =
      -(C_cut * A₀ / τ ^ 2) * Real.exp (-(r₀ ^ 2) / (25 * τ)) := by
    unfold C_mon
    field_simp [hτ_ne, hr₀_ne]
  rw [hval] at hexp
  exact hexp

lemma integral_tailTerm_eq {r₀ A₀ t₀ τ₁ τ₂ : ℝ}
    (hr₀ : 0 < r₀) (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) :
    ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
      (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(r₀ ^ 2) / (25 * (t₀ - t))) =
      C_mon * A₀ * r₀⁻¹ ^ 2 *
        (Real.exp (-(r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(r₀ ^ 2) / (25 * τ₁))) := by
  have hab : t₀ - τ₂ ≤ t₀ - τ₁ := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (t₀ - τ₂) (t₀ - τ₁),
      HasDerivAt
        (fun s => -(C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * (t₀ - s)))))
        ((C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(r₀ ^ 2) / (25 * (t₀ - t)))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hτ : 0 < t₀ - t := by linarith [ht.2]
    convert (hasDerivAt_tailTerm (A₀ := A₀) hr₀ hτ).neg using 1
    ring
  have hcont : ContinuousOn
      (fun t => (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(r₀ ^ 2) / (25 * (t₀ - t))))
      (Set.uIcc (t₀ - τ₂) (t₀ - τ₁)) := by
    rw [Set.uIcc_of_le hab]
    have hsub : ContinuousOn (fun t : ℝ => t₀ - t) (Set.Icc (t₀ - τ₂) (t₀ - τ₁)) :=
      continuousOn_const.sub continuousOn_id
    have hne : ∀ t ∈ Set.Icc (t₀ - τ₂) (t₀ - τ₁), t₀ - t ≠ 0 := fun t ht => by
      linarith [ht.2]
    exact (continuousOn_const.div (hsub.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul hsub)
          (fun t ht => mul_ne_zero (by norm_num) (hne t ht))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1 : t₀ - (t₀ - τ₁) = τ₁ := by ring
  have h2 : t₀ - (t₀ - τ₂) = τ₂ := by ring
  rw [h1, h2]; ring

/-! ## 3. Proposition 2.6(1) (`prop:mono`, eq. `(2.16)`) Directly on `F1`–`F4` (`brakke_psiW` Derived!) -/

/-- **Proposition 2.6(1) (`prop:mono`, eq. `(2.16)`):**
Exact scale-invariant curved monotonicity directly on `F1`'s `BoundedGeometry3Data` and
`F4`'s `ThetaHat`, deriving `brakke_psiW` from Lemma `2.4` (raw exact Brakke equality `(2.3)` +
surface divergence theorem) and applying Proposition `2.5(2)`! -/
theorem prop26_monotonicity
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C : SmoothCutoffProfile)
    {I : Set ℝ} {μ : ℝ → Measure N} {A₀ : ℝ}
    (hA₀_nn : 0 ≤ A₀)
    (hμ_fin : ∀ t ∈ I, μ t Set.univ ≠ ⊤)
    (hμ_area : ∀ t ∈ I, (μ t Set.univ).toReal ≤ A₀)
    (x₀ : N) (t₀ τ₁ τ₂ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂ : τ₂ ≤ G.r₀ ^ 2)
    (hsub : Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ I)
    (frameAt : ∀ (x : N), ℝ → dist x₀ x < G.r₀ → SurfaceFrameAt (G.K 0) G.r₀ (dist x₀ x))
    -- Lemma 2.4 inputs (raw exact Brakke equality (2.3) + a.e. divergence theorem):
    (hBrakke_raw :
      ThetaTilde N C (G.K 0) G.r₀ μ x₀ t₀ τ₁ - ThetaTilde N C (G.K 0) G.r₀ μ x₀ t₀ τ₂ =
        ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
          ∫ x, (if h : dist x₀ x < G.r₀ then
            rawBrakkeIntegrandPsiW C (frameAt x t h) (t₀ - t) else 0) ∂(μ t))
    (hInt_drift_slice : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
      Integrable (fun x => if h : dist x₀ x < G.r₀ then
        psiCutoff N C G.r₀ x₀ x *
          ‖(frameAt x t h).H + VDrift (t₀ - t) (frameAt x t h)‖ ^ 2 *
          wKernel (G.K 0) (dist x₀ x) (t₀ - t) else 0) (μ t))
    (hInt_box_slice : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
      Integrable (fun x => if h : dist x₀ x < G.r₀ then
        boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) (μ t))
    (hInt_lap_slice : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
      Integrable (fun x => if h : dist x₀ x < G.r₀ then
        psiW_surfLap C (frameAt x t h) (t₀ - t) else 0) (μ t))
    (hDiv_zero : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
      ∫ x, (if h : dist x₀ x < G.r₀ then
        psiW_surfLap C (frameAt x t h) (t₀ - t) else 0) ∂(μ t) = 0)
    (hInt_drift_time : IntervalIntegrable
      (fun t => ∫ x, (if h : dist x₀ x < G.r₀ then
        psiCutoff N C G.r₀ x₀ x *
          ‖(frameAt x t h).H + VDrift (t₀ - t) (frameAt x t h)‖ ^ 2 *
          wKernel (G.K 0) (dist x₀ x) (t₀ - t) else 0) ∂(μ t))
      volume (t₀ - τ₂) (t₀ - τ₁))
    (hInt_box_time : IntervalIntegrable
      (fun t => ∫ x, (if h : dist x₀ x < G.r₀ then
        boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) ∂(μ t))
      volume (t₀ - τ₂) (t₀ - τ₁)) :
    ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ₂ - ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ₁ ≥
      ((1 / 2 : ℝ) * (∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if h : dist x₀ x < G.r₀ then
          psiCutoff N C G.r₀ x₀ x *
            ‖(frameAt x t h).H + VDrift (t₀ - t) (frameAt x t h)‖ ^ 2 *
            wKernel (G.K 0) (dist x₀ x) (t₀ - t) else 0) ∂(μ t)))
      + (1 / 200 : ℝ) * C_mon * A₀ * G.r₀⁻¹ ^ 2 *
          (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) ∧
    ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ₁ ≤ ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ₂ := by
  have hab : t₀ - τ₂ ≤ t₀ - τ₁ := by linarith
  -- Derive brakke_psiW directly via Lemma 2.4!
  have hbrakke := lem24_derive_brakke_psiW_raw C μ x₀ t₀ τ₁ τ₂ frameAt
    hBrakke_raw hInt_box_slice hInt_lap_slice hDiv_zero
  -- Slice lower bound from Proposition 2.5(2)
  have hslice_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (t₀ - τ₂) (t₀ - τ₁))),
      (1 / 2 : ℝ) * (∫ x, (if h : dist x₀ x < G.r₀ then
        psiCutoff N C G.r₀ x₀ x *
          ‖(frameAt x t h).H + VDrift (t₀ - t) (frameAt x t h)‖ ^ 2 *
          wKernel (G.K 0) (dist x₀ x) (t₀ - t) else 0) ∂(μ t))
      - (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))) ≤
      ∫ x, (if h : dist x₀ x < G.r₀ then
        boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) ∂(μ t) := by
    have hEq_uIoc : Set.uIoc (t₀ - τ₂) (t₀ - τ₁) = Set.Ioc (t₀ - τ₂) (t₀ - τ₁) :=
      Set.uIoc_of_le hab
    rw [hEq_uIoc] at hInt_drift_slice hInt_box_slice
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hInt_drift_slice, hInt_box_slice]
      with t ht hId hIb
    have ht_Icc : t ∈ Set.Icc (t₀ - τ₂) (t₀ - τ₁) := ⟨le_of_lt ht.1, ht.2⟩
    have ht_I : t ∈ I := hsub ht_Icc
    have hτ_pos : 0 < t₀ - t := by linarith [ht.2]
    have hτ_le : t₀ - t ≤ G.r₀ ^ 2 := by linarith [ht.1]
    have : IsFiniteMeasure (μ t) := ⟨lt_top_iff_ne_top.mpr (hμ_fin t ht_I)⟩
    set c_err : ℝ := (C_cut / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t)))
    have hc_nn : 0 ≤ c_err := by dsimp [c_err, C_cut]; positivity
    have hpt : ∀ x : N,
        (1 / 2 : ℝ) * (if h : dist x₀ x < G.r₀ then
          psiCutoff N C G.r₀ x₀ x *
            ‖(frameAt x t h).H + VDrift (t₀ - t) (frameAt x t h)‖ ^ 2 *
            wKernel (G.K 0) (dist x₀ x) (t₀ - t) else 0) - c_err ≤
        (if h : dist x₀ x < G.r₀ then boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) := by
      intro x
      by_cases hx : dist x₀ x < G.r₀
      · simp only [hx, ↓reduceDIte]
        have h25 := prop25_cutoff_young_absorption C (G.hK_nonneg 0) G.hr₀_pos G.hr₀_curv
          dist_nonneg hx hτ_pos hτ_le (frameAt x t hx)
        have hind_le : annulusInd G.r₀ (dist x₀ x) ≤ 1 := by
          unfold annulusInd; split_ifs <;> norm_num
        have hmul_le : c_err * annulusInd G.r₀ (dist x₀ x) ≤ c_err := by nlinarith
        dsimp only [c_err] at hmul_le ⊢
        rw [psiCutoff_eq_psiRadial]
        linarith
      · simp only [hx, ↓reduceDIte]; linarith
    have hint_lhs : Integrable (fun x =>
        (1 / 2 : ℝ) * (if h : dist x₀ x < G.r₀ then
          psiCutoff N C G.r₀ x₀ x *
            ‖(frameAt x t h).H + VDrift (t₀ - t) (frameAt x t h)‖ ^ 2 *
            wKernel (G.K 0) (dist x₀ x) (t₀ - t) else 0) - c_err) (μ t) :=
      (hId.const_mul (1 / 2 : ℝ)).sub (integrable_const c_err)
    have hmono := integral_mono hint_lhs hIb hpt
    rw [integral_sub (hId.const_mul (1 / 2 : ℝ)) (integrable_const c_err),
      integral_const_mul, integral_const] at hmono
    simp only [Measure.real, smul_eq_mul] at hmono
    have harea := hμ_area t ht_I
    have herr_le : (μ t Set.univ).toReal * c_err ≤
        (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))) := by
      have h1 : (μ t Set.univ).toReal * c_err ≤ A₀ * c_err :=
        mul_le_mul_of_nonneg_right harea hc_nn
      have h2 : A₀ * c_err = (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))) := by
        dsimp [c_err]; ring
      linarith
    linarith
  have hcont20 : ContinuousOn
      (fun t => (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))))
      (Set.uIcc (t₀ - τ₂) (t₀ - τ₁)) := by
    rw [Set.uIcc_of_le hab]
    have hsub_c : ContinuousOn (fun t : ℝ => t₀ - t) (Set.Icc (t₀ - τ₂) (t₀ - τ₁)) :=
      continuousOn_const.sub continuousOn_id
    have hne : ∀ t ∈ Set.Icc (t₀ - τ₂) (t₀ - τ₁), t₀ - t ≠ 0 := fun t ht => by linarith [ht.2]
    exact (continuousOn_const.div (hsub_c.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul hsub_c)
          (fun t ht => mul_ne_zero (by norm_num) (hne t ht))))
  have hcont25 : ContinuousOn
      (fun t => (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (25 * (t₀ - t))))
      (Set.uIcc (t₀ - τ₂) (t₀ - τ₁)) := by
    rw [Set.uIcc_of_le hab]
    have hsub_c : ContinuousOn (fun t : ℝ => t₀ - t) (Set.Icc (t₀ - τ₂) (t₀ - τ₁)) :=
      continuousOn_const.sub continuousOn_id
    have hne : ∀ t ∈ Set.Icc (t₀ - τ₂) (t₀ - τ₁), t₀ - t ≠ 0 := fun t ht => by linarith [ht.2]
    exact (continuousOn_const.div (hsub_c.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul hsub_c)
          (fun t ht => mul_ne_zero (by norm_num) (hne t ht))))
  have hint_20 : IntervalIntegrable
      (fun t => (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))))
      volume (t₀ - τ₂) (t₀ - τ₁) := hcont20.intervalIntegrable
  have hint_25 : IntervalIntegrable
      (fun t => (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (25 * (t₀ - t))))
      volume (t₀ - τ₂) (t₀ - τ₁) := hcont25.intervalIntegrable
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hslice_ae
  have hInt_mono := intervalIntegral.integral_mono_ae_restrict hab
    ((hInt_drift_time.const_mul (1 / 2 : ℝ)).sub hint_20) hInt_box_time hslice_ae
  rw [intervalIntegral.integral_sub (hInt_drift_time.const_mul (1 / 2 : ℝ)) hint_20,
    intervalIntegral.integral_const_mul] at hInt_mono
  have htail_pt : ∀ t ∈ Set.Icc (t₀ - τ₂) (t₀ - τ₁),
      (1 / 200 : ℝ) * ((C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (25 * (t₀ - t)))) ≤
      (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (25 * (t₀ - t))) -
        (C_cut * A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))) := by
    intro t ht
    have hm := exp_tail_margin (τ := t₀ - t) G.hr₀_pos (by linarith [ht.2]) (by linarith [ht.1])
    have hfac : 0 ≤ C_cut * A₀ / (t₀ - t) ^ 2 := by
      unfold C_cut; exact div_nonneg (mul_nonneg (by norm_num) hA₀_nn) (sq_nonneg _)
    nlinarith
  have htail_int := intervalIntegral.integral_mono_on hab (hint_25.const_mul (1 / 200 : ℝ))
    (hint_25.sub hint_20) htail_pt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_25 hint_20] at htail_int
  have hftc := integral_tailTerm_eq (A₀ := A₀) (t₀ := t₀) G.hr₀_pos hτ₁ hτ₁₂
  have hmain :
      ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ₂ - ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ₁ ≥
        ((1 / 2 : ℝ) * (∫ t in (t₀ - τ₂)..(t₀ - τ₁),
          ∫ x, (if h : dist x₀ x < G.r₀ then
            psiCutoff N C G.r₀ x₀ x *
              ‖(frameAt x t h).H + VDrift (t₀ - t) (frameAt x t h)‖ ^ 2 *
              wKernel (G.K 0) (dist x₀ x) (t₀ - t) else 0) ∂(μ t)))
        + (1 / 200 : ℝ) * C_mon * A₀ * G.r₀⁻¹ ^ 2 *
            (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) := by
    unfold ThetaHat
    rw [← C_mon_eq_200000]
    rw [hftc] at htail_int
    have hfact1 : C_mon * A₀ * G.r₀⁻¹ ^ 2 * Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) -
        C_mon * A₀ * G.r₀⁻¹ ^ 2 * Real.exp (-(G.r₀ ^ 2) / (25 * τ₁)) =
        C_mon * A₀ * G.r₀⁻¹ ^ 2 *
          (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) := by ring
    have hfact2 : (1 / 200 : ℝ) * (C_mon * A₀ * G.r₀⁻¹ ^ 2 *
        (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁)))) =
        (1 / 200 : ℝ) * C_mon * A₀ * G.r₀⁻¹ ^ 2 *
          (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) := by ring
    linarith
  have hdrift_nonneg : 0 ≤ ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
      ∫ x, (if h : dist x₀ x < G.r₀ then
        psiCutoff N C G.r₀ x₀ x *
          ‖(frameAt x t h).H + VDrift (t₀ - t) (frameAt x t h)‖ ^ 2 *
          wKernel (G.K 0) (dist x₀ x) (t₀ - t) else 0) ∂(μ t) := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    apply integral_nonneg
    intro x
    dsimp only
    split_ifs with hx
    · have hψ : 0 ≤ psiCutoff N C G.r₀ x₀ x := by unfold psiCutoff; positivity
      exact mul_nonneg (mul_nonneg hψ (sq_nonneg _)) (le_of_lt (wKernel_pos (by linarith [ht.2])))
    · exact le_rfl
  have htail_nonneg : 0 ≤ (1 / 200 : ℝ) * C_mon * A₀ * G.r₀⁻¹ ^ 2 *
      (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) := by
    have hexp_diff : 0 ≤ Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁)) := by
      have harg : -(G.r₀ ^ 2) / (25 * τ₁) ≤ -(G.r₀ ^ 2) / (25 * τ₂) := by
        have hdiv : G.r₀ ^ 2 / (25 * τ₂) ≤ G.r₀ ^ 2 / (25 * τ₁) :=
          div_le_div_of_nonneg_left (sq_nonneg G.r₀) (by positivity) (by linarith)
        have h1 : -(G.r₀ ^ 2) / (25 * τ₁) = -(G.r₀ ^ 2 / (25 * τ₁)) := by ring
        have h2 : -(G.r₀ ^ 2) / (25 * τ₂) = -(G.r₀ ^ 2 / (25 * τ₂)) := by ring
        linarith
      linarith [Real.exp_le_exp.mpr harg]
    have hc : 0 ≤ (1 / 200 : ℝ) * C_mon * A₀ * G.r₀⁻¹ ^ 2 := by
      unfold C_mon C_cut
      exact mul_nonneg (mul_nonneg (by norm_num) hA₀_nn) (sq_nonneg _)
    exact mul_nonneg hc hexp_diff
  exact ⟨hmain, by linarith [hdrift_nonneg, htail_nonneg]⟩

/-! ## 4. Proposition 2.6(2) — Exact Parabolic Rescaling & `τ ↓ 0` Limit → `gaussianDensity` -/

theorem wKernel_parabolic_rescale {K₀ r τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    lam ^ 2 * wKernel (K₀ / lam ^ 2) (lam * r) (lam ^ 2 * τ) = wKernel K₀ r τ := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  unfold wKernel fQuad
  have hexp_arg : -((lam * r) ^ 2 - K₀ / lam ^ 2 * (lam * r) ^ 4) / (4 * (lam ^ 2 * τ)) +
      16 * (K₀ / lam ^ 2) * (lam ^ 2 * τ) =
      -(r ^ 2 - K₀ * r ^ 4) / (4 * τ) + 16 * K₀ * τ := by
    field_simp [hlam_ne, hτ_ne]
  rw [hexp_arg]
  field_simp [hlam_ne, hτ_ne, ne_of_gt Real.pi_pos]

theorem psiRadial_parabolic_rescale (C : SmoothCutoffProfile) {r₀ r lam : ℝ}
    (_hr₀ : 0 < r₀) (hlam : 0 < lam) :
    psiRadial C (lam * r₀) (lam * r) = psiRadial C r₀ r := by
  unfold psiRadial
  rw [mul_div_mul_left r r₀ (ne_of_gt hlam)]

theorem prop26_thetaHat_parabolic_rescaling
    {N : Type*} [MeasurableSpace N]
    (C : SmoothCutoffProfile) {K₀ r₀ A₀ τ lam : ℝ}
    (hr₀ : 0 < r₀) (hτ : 0 < τ) (hlam : 0 < lam)
    (d_x0 : N → ℝ) (μ : Measure N) :
    (∫ x, psiRadial C (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) ∂(ENNReal.ofReal (lam ^ 2) • μ)) +
      (200000 : ℝ) * (lam ^ 2 * A₀) * (lam * r₀)⁻¹ ^ 2 *
        Real.exp (-((lam * r₀) ^ 2) / (25 * (lam ^ 2 * τ))) =
    (∫ x, psiRadial C r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ ∂μ) +
      (200000 : ℝ) * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ)) := by
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hint_pt : ∀ x : N,
      psiRadial C (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) =
      (lam ^ 2)⁻¹ * (psiRadial C r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ) := by
    intro x
    have hw0 := wKernel_parabolic_rescale (K₀ := K₀) (r := d_x0 x) (τ := τ) hτ hlam
    have hw : wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) =
        (lam ^ 2)⁻¹ * wKernel K₀ (d_x0 x) τ :=
      (eq_inv_mul_iff_mul_eq₀ (ne_of_gt hlam2_pos)).mpr hw0
    rw [psiRadial_parabolic_rescale C hr₀ hlam, hw]
    ring
  have hint_eq :
      (∫ x, psiRadial C (lam * r₀) (lam * d_x0 x) *
          wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) ∂(ENNReal.ofReal (lam ^ 2) • μ)) =
      ∫ x, psiRadial C r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ ∂μ := by
    simp_rw [hint_pt]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt hlam2_pos),
      integral_const_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam2_pos), one_mul]
  have htail_eq :
      (200000 : ℝ) * (lam ^ 2 * A₀) * (lam * r₀)⁻¹ ^ 2 *
        Real.exp (-((lam * r₀) ^ 2) / (25 * (lam ^ 2 * τ))) =
      (200000 : ℝ) * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ)) := by
    have hexp : -((lam * r₀) ^ 2) / (25 * (lam ^ 2 * τ)) = -(r₀ ^ 2) / (25 * τ) := by
      field_simp [ne_of_gt hlam, ne_of_gt hτ]
    rw [hexp]
    field_simp [ne_of_gt hlam, ne_of_gt hr₀]
  rw [hint_eq, htail_eq]

theorem prop26_additive_tail_tendsto_zero {A₀ r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (fun τ : ℝ => (200000 : ℝ) * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun τ : ℝ => τ⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hpos_c : (0 : ℝ) < r₀ ^ 2 / 25 := by positivity
  have hscaled : Tendsto (fun τ : ℝ => (r₀ ^ 2 / 25) * τ⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop hpos_c hinv
  have hneg : Tendsto (fun τ : ℝ => -((r₀ ^ 2 / 25) * τ⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
    tendsto_neg_atTop_atBot.comp hscaled
  have hexp : Tendsto (fun τ : ℝ => Real.exp (-(r₀ ^ 2) / (25 * τ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : (fun τ : ℝ => Real.exp (-(r₀ ^ 2) / (25 * τ))) =
        fun τ => Real.exp (-((r₀ ^ 2 / 25) * τ⁻¹)) := by
      ext τ; congr 1; ring
    rw [heq]
    exact Real.tendsto_exp_atBot.comp hneg
  have hmul := hexp.const_mul ((200000 : ℝ) * A₀ * r₀⁻¹ ^ 2)
  rwa [mul_zero] at hmul

/-- **Proposition 2.6(2) (`lim_{τ ↓ 0} Θ̂ = Θ_g` & exact match with `F4`'s `gaussianDensity : ℝ≥0∞`):** -/
theorem prop26_thetaHat_small_scale_limit
    {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (C : SmoothCutoffProfile) {K₀ r₀ A₀ Θ_g : ℝ} (hr₀ : 0 < r₀)
    (μ : ℝ → Measure N) (x₀ : N) (t₀ : ℝ)
    (hTilde : Tendsto (fun τ : ℝ => ThetaTilde N C K₀ r₀ μ x₀ t₀ τ) (𝓝[>] (0 : ℝ)) (𝓝 Θ_g)) :
    Tendsto (fun τ : ℝ => ThetaHat N C K₀ r₀ A₀ μ x₀ t₀ τ) (𝓝[>] (0 : ℝ)) (𝓝 Θ_g) ∧
    gaussianDensity N C K₀ r₀ μ x₀ t₀ = ENNReal.ofReal Θ_g := by
  constructor
  · unfold ThetaHat
    simpa [add_zero] using hTilde.add (prop26_additive_tail_tendsto_zero (A₀ := A₀) hr₀)
  · unfold gaussianDensity
    exact ((ENNReal.continuous_ofReal.tendsto Θ_g).comp hTilde).liminf_eq

/-! ## 5. Proposition 2.6(3) — Local Area Ratio `(2.18)` & Non-Circular Global Ceiling `(2.17)` -/

/-- **Proposition 2.6(3) (`prop:mono`, eq. `(2.18)`):** Local quadratic area-ratio bound
directly from `F4`'s `ThetaHat`: `(μ t (Metric.ball x ρ)).toReal ≤ 4 π e^{1/4} A ρ^2`. -/
theorem prop26_area_ratio
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C : SmoothCutoffProfile)
    {I : Set ℝ} {μ : ℝ → Measure N} {A₀ A : ℝ} (hA₀_nn : 0 ≤ A₀)
    (hμ_fin : ∀ t ∈ I, μ t Set.univ ≠ ⊤)
    (hInt_psiW : ∀ (x₀ : N) (t₀ t : ℝ), t ∈ I → t < t₀ →
      Integrable (fun y => psiCutoff N C G.r₀ x₀ y * wKernel (G.K 0) (dist x₀ y) (t₀ - t)) (μ t))
    (hCeil : ∀ (x₀ : N) (t₀ τ : ℝ),
      0 < τ → τ ≤ G.r₀ ^ 2 → t₀ - τ ∈ I →
      ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ ≤ A)
    (x : N) {t ρ : ℝ} (ht : t ∈ I) (hρ0 : 0 < ρ) (hρ_le : ρ ≤ G.r₀ / 2) :
    (μ t (Metric.ball x ρ)).toReal ≤ 4 * Real.pi * Real.exp (1 / 4) * A * ρ ^ 2 := by
  have hτ0 : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hτ_le : ρ ^ 2 ≤ G.r₀ ^ 2 := by nlinarith [G.hr₀_pos]
  have hsub_eq : (t + ρ ^ 2) - ρ ^ 2 = t := by ring
  have hhat := hCeil x (t + ρ ^ 2) (ρ ^ 2) hτ0 hτ_le (by rwa [hsub_eq])
  have htail_nonneg : 0 ≤ (200000 : ℝ) * A₀ * G.r₀⁻¹ ^ 2 * Real.exp (-(G.r₀ ^ 2) / (25 * ρ ^ 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA₀_nn) (sq_nonneg _))
      (le_of_lt (Real.exp_pos _))
  have htilde_le : ThetaTilde N C (G.K 0) G.r₀ μ x (t + ρ ^ 2) (ρ ^ 2) ≤ A := by
    unfold ThetaHat at hhat; linarith
  set c : ℝ := (4 * Real.pi * ρ ^ 2)⁻¹ * Real.exp (-(1 / 4 : ℝ))
  have : IsFiniteMeasure (μ t) := ⟨lt_top_iff_ne_top.mpr (hμ_fin t ht)⟩
  have hInt := hInt_psiW x (t + ρ ^ 2) t ht (by linarith)
  have hBall_int : IntegrableOn
      (fun y => psiCutoff N C G.r₀ x y * wKernel (G.K 0) (dist x y) (ρ ^ 2))
      (Metric.ball x ρ) (μ t) := by
    simpa [hsub_eq] using hInt.integrableOn
  have hNonneg : ∀ y : N, 0 ≤ psiCutoff N C G.r₀ x y * wKernel (G.K 0) (dist x y) (ρ ^ 2) := by
    intro y
    have hψ : 0 ≤ psiCutoff N C G.r₀ x y := by unfold psiCutoff; positivity
    exact mul_nonneg hψ (le_of_lt (wKernel_pos hτ0))
  have hSet_le : ∫ y in Metric.ball x ρ,
      psiCutoff N C G.r₀ x y * wKernel (G.K 0) (dist x y) (ρ ^ 2) ∂(μ t) ≤
      ThetaTilde N C (G.K 0) G.r₀ μ x (t + ρ ^ 2) (ρ ^ 2) := by
    unfold ThetaTilde
    rw [hsub_eq]
    exact setIntegral_le_integral (by simpa [hsub_eq] using hInt)
      (Filter.Eventually.of_forall hNonneg)
  have hPt_ball : ∀ y ∈ Metric.ball x ρ,
      c ≤ psiCutoff N C G.r₀ x y * wKernel (G.K 0) (dist x y) (ρ ^ 2) := by
    intro y hy
    rw [Metric.mem_ball, dist_comm] at hy
    have hψ1 : psiCutoff N C G.r₀ x y = 1 := by
      unfold psiCutoff
      have hdiv : dist x y / G.r₀ ≤ 1 / 2 := by rw [div_le_iff₀ G.hr₀_pos]; linarith
      rw [C.hEqOne _ hdiv]; norm_num
    rw [hψ1, one_mul]
    unfold wKernel fQuad c
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hK0 : 0 ≤ G.K 0 := G.hK_nonneg 0
    have hquad_le : dist x y ^ 2 - G.K 0 * dist x y ^ 4 ≤ ρ ^ 2 := by
      have hd2 : dist x y ^ 2 ≤ ρ ^ 2 := by nlinarith [dist_nonneg (x := x) (y := y)]
      have h4 : 0 ≤ G.K 0 * dist x y ^ 4 := by positivity
      linarith
    have hdiv : (dist x y ^ 2 - G.K 0 * dist x y ^ 4) / (4 * ρ ^ 2) ≤ 1 / 4 := by
      have : (dist x y ^ 2 - G.K 0 * dist x y ^ 4) / (4 * ρ ^ 2) ≤ ρ ^ 2 / (4 * ρ ^ 2) :=
        div_le_div_of_nonneg_right hquad_le (by positivity)
      have hsimp : ρ ^ 2 / (4 * ρ ^ 2) = 1 / 4 := by field_simp [ne_of_gt hτ0]
      linarith
    have h16 : 0 ≤ 16 * G.K 0 * ρ ^ 2 := by positivity
    have hneg : -(dist x y ^ 2 - G.K 0 * dist x y ^ 4) / (4 * ρ ^ 2) =
        -((dist x y ^ 2 - G.K 0 * dist x y ^ 4) / (4 * ρ ^ 2)) := by ring
    linarith
  have hConst_le : (μ t (Metric.ball x ρ)).toReal * c ≤
      ∫ y in Metric.ball x ρ,
        psiCutoff N C G.r₀ x y * wKernel (G.K 0) (dist x y) (ρ ^ 2) ∂(μ t) := by
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (μ t) _))
      hBall_int measurableSet_ball hPt_ball
    rw [setIntegral_const] at hmono
    simpa [Measure.real, smul_eq_mul] using hmono
  have hprod_le : (μ t (Metric.ball x ρ)).toReal * c ≤ A := by linarith
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hfactor : 4 * Real.pi * Real.exp (1 / 4) * ρ ^ 2 = c⁻¹ := by
    dsimp [c]
    rw [mul_inv, inv_inv, Real.exp_neg, inv_inv]
    ring
  calc (μ t (Metric.ball x ρ)).toReal
      = ((μ t (Metric.ball x ρ)).toReal * c) * c⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), mul_one]
    _ ≤ A * c⁻¹ := mul_le_mul_of_nonneg_right hprod_le (le_of_lt (inv_pos.mpr hc_pos))
    _ = 4 * Real.pi * Real.exp (1 / 4) * A * ρ ^ 2 := by rw [← hfactor]; ring

/-- **Proposition 2.6(3) (`prop:mono`, eq. `(2.17)`):** Non-circular global ceiling on `I = [0, T)`
independent of `T`, directly on `F4`'s `ThetaHat`. -/
theorem prop26_global_ceiling
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C : SmoothCutoffProfile)
    {T A₀ M0_bound : ℝ} {μ : ℝ → Measure N}
    (hA₀_nn : 0 ≤ A₀)
    (hμ_fin : ∀ t ∈ Set.Ico 0 T, μ t Set.univ ≠ ⊤)
    (hμ_area : ∀ t ∈ Set.Ico 0 T, (μ t Set.univ).toReal ≤ A₀)
    (hInt_psiW : ∀ (x₀ : N) (t₀ t : ℝ), t ∈ Set.Ico 0 T → t < t₀ →
      Integrable (fun y => psiCutoff N C G.r₀ x₀ y * wKernel (G.K 0) (dist x₀ y) (t₀ - t)) (μ t))
    (hMono : ∀ (x₀ : N) (t₀ τ₁ τ₂ : ℝ),
      0 < τ₁ → τ₁ < τ₂ → τ₂ ≤ G.r₀ ^ 2 → Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ Set.Ico 0 T →
      ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ₁ ≤ ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ₂)
    (hM0 : ∀ (x₀ : N) (τ : ℝ), 0 < τ → τ ≤ G.r₀ ^ 2 →
      ThetaTilde N C (G.K 0) G.r₀ μ x₀ τ τ ≤ M0_bound)
    (x₀ : N) (t₀ τ : ℝ)
    (hτ0 : 0 < τ) (hτ_le : τ ≤ min t₀ (G.r₀ ^ 2))
    (ht_mem : t₀ - τ ∈ Set.Ico 0 T) :
    ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ ≤
      max M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * A₀) +
        C_mon * A₀ * G.r₀⁻¹ ^ 2 := by
  set τ_star := min t₀ (G.r₀ ^ 2)
  have hτ_star_le_r₀ : τ_star ≤ G.r₀ ^ 2 := min_le_right _ _
  have hτ_star_le_t₀ : τ_star ≤ t₀ := min_le_left _ _
  have hτ_star_pos : 0 < τ_star := lt_of_lt_of_le hτ0 hτ_le
  have ht_star_mem : t₀ - τ_star ∈ Set.Ico 0 T :=
    ⟨by linarith, lt_of_le_of_lt (by linarith) ht_mem.2⟩
  have hmon : ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ ≤
      ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ_star := by
    rcases eq_or_lt_of_le hτ_le with heq | hlt
    · rw [heq]
    · have hsub : Set.Icc (t₀ - τ_star) (t₀ - τ) ⊆ Set.Ico 0 T := fun s hs =>
        ⟨le_trans ht_star_mem.1 hs.1, lt_of_le_of_lt hs.2 ht_mem.2⟩
      exact hMono x₀ t₀ τ τ_star hτ0 hlt hτ_star_le_r₀ hsub
  have htail_le : (200000 : ℝ) * A₀ * G.r₀⁻¹ ^ 2 * Real.exp (-(G.r₀ ^ 2) / (25 * τ_star)) ≤
      C_mon * A₀ * G.r₀⁻¹ ^ 2 := by
    rw [C_mon_eq_200000]
    have hexp1 : Real.exp (-(G.r₀ ^ 2) / (25 * τ_star)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hc : 0 ≤ (200000 : ℝ) * A₀ * G.r₀⁻¹ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hA₀_nn) (sq_nonneg _)
    nlinarith
  have htilde_star : ThetaTilde N C (G.K 0) G.r₀ μ x₀ t₀ τ_star ≤
      max M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * A₀) := by
    by_cases hcase : t₀ ≤ G.r₀ ^ 2
    · have hEq : τ_star = t₀ := min_eq_left hcase
      rw [hEq]
      exact (hM0 x₀ t₀ (by linarith) hcase).trans (le_max_left _ _)
    · push Not at hcase
      have hEq : τ_star = G.r₀ ^ 2 := min_eq_right (le_of_lt hcase)
      rw [hEq]
      have : IsFiniteMeasure (μ (t₀ - G.r₀ ^ 2)) :=
        ⟨lt_top_iff_ne_top.mpr (hμ_fin _ (by rwa [← hEq]))⟩
      set B : ℝ := Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)
      have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
      have hpt : ∀ y : N,
          psiCutoff N C G.r₀ x₀ y * wKernel (G.K 0) (dist x₀ y) (G.r₀ ^ 2) ≤ B := by
        intro y
        by_cases hy : dist x₀ y < G.r₀
        · have hψ_le : psiCutoff N C G.r₀ x₀ y ≤ 1 := by
            unfold psiCutoff; exact pow_le_one₀ (C.hNonneg _) (C.hLeOne _)
          have hw_le : wKernel (G.K 0) (dist x₀ y) (G.r₀ ^ 2) ≤ B := by
            unfold wKernel fQuad B
            rw [div_eq_mul_inv (Real.exp (16 / 100)), mul_comm (Real.exp (16 / 100))]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hKr : G.K 0 * dist x₀ y ^ 2 ≤ 1 / 100 := by
              have : dist x₀ y ^ 2 ≤ G.r₀ ^ 2 := by nlinarith [dist_nonneg (x := x₀) (y := y)]
              nlinarith [G.hK_nonneg 0, G.hr₀_curv]
            have hf_nonneg : 0 ≤ dist x₀ y ^ 2 - G.K 0 * dist x₀ y ^ 4 := by
              have : dist x₀ y ^ 2 - G.K 0 * dist x₀ y ^ 4 =
                  dist x₀ y ^ 2 * (1 - G.K 0 * dist x₀ y ^ 2) := by ring
              rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith)
            have hneg : -(dist x₀ y ^ 2 - G.K 0 * dist x₀ y ^ 4) / (4 * G.r₀ ^ 2) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf_nonneg) (by positivity)
            have h16 : 16 * G.K 0 * G.r₀ ^ 2 ≤ 16 / 100 := by linarith [G.hr₀_curv]
            linarith
          calc psiCutoff N C G.r₀ x₀ y * wKernel (G.K 0) (dist x₀ y) (G.r₀ ^ 2)
              ≤ 1 * B := mul_le_mul hψ_le hw_le
                  (le_of_lt (wKernel_pos (sq_pos_of_pos G.hr₀_pos))) (by norm_num)
            _ = B := one_mul B
        · push Not at hy
          have hψ0 : psiCutoff N C G.r₀ x₀ y = 0 := by
            unfold psiCutoff
            have hdiv : 3 / 4 ≤ dist x₀ y / G.r₀ := by
              rw [le_div_iff₀ G.hr₀_pos]; linarith [G.hr₀_pos]
            rw [C.hEqZero _ hdiv]; norm_num
          rw [hψ0, zero_mul]
          exact hB_nonneg
      have hInt_l := hInt_psiW x₀ t₀ (t₀ - G.r₀ ^ 2) (by rwa [← hEq])
        (by linarith [sq_pos_of_pos G.hr₀_pos])
      have hInt_l' : Integrable
          (fun y => psiCutoff N C G.r₀ x₀ y * wKernel (G.K 0) (dist x₀ y) (G.r₀ ^ 2))
          (μ (t₀ - G.r₀ ^ 2)) := by
        simpa [show t₀ - (t₀ - G.r₀ ^ 2) = G.r₀ ^ 2 by ring] using hInt_l
      have hmono := integral_mono hInt_l' (integrable_const B) hpt
      rw [integral_const] at hmono
      simp only [Measure.real, smul_eq_mul] at hmono
      have harea := hμ_area (t₀ - G.r₀ ^ 2) (by rwa [← hEq])
      have hbound : ThetaTilde N C (G.K 0) G.r₀ μ x₀ t₀ (G.r₀ ^ 2) ≤ B * A₀ := by
        unfold ThetaTilde; nlinarith
      exact hbound.trans (le_max_right _ _)
  unfold ThetaHat at hmon ⊢
  linarith

end CurvedMCFMult1.Part1

end
