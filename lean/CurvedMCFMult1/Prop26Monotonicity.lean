module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop25Supersol
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proposition 2.6 — Scale-Invariant Curved Monotonicity and Non-Circular Global Ceiling

This file proves all three parts of **Proposition 2.6 (`prop:mono`)**:
1. `prop26_monotonicity`: exact monotonicity `(2.16)` of `Θ̂_{(x₀,t₀)}(τ)` with both the
   positive drift dissipation integral `(1/2) ∫∫ ψ |H + V|^2 w` and the strict positive tail
   increment `(1/200) C_mon A₀ r₀^(-2) (exp(-r₀^2/(25 τ₂)) - exp(-r₀^2/(25 τ₁)))`.
2. `wKernel_parabolic_rescale`, `psiRadial_parabolic_rescale`, `thetaHat_tail_parabolic_rescale`:
   pointwise parabolic rescaling factors (assembled into full integral-level `ThetaHat` parabolic
   rescaling invariance `prop26_thetaHat_parabolic_rescaling` and `τ ↓ 0` limit `→ Θ_g`
   `prop26_thetaHat_small_scale_limit` in `CurvedMCFMult1/Lem24AndProp26Full.lean`).
3. `prop26_global_ceiling` & `prop26_area_ratio`: non-circular global ceiling `(2.17)`
   independent of `T`, and the uniform local quadratic area-ratio bound `(2.18)`:
   `μ_t(B_g(x, ρ)) ≤ 4π e^(1/4) A ρ^2` for all `ρ ∈ (0, r₀/2]`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set

/-! ## 1. Elementary Tail Calculus and Exponential Margin Lemmas -/

/-- Exact exponential margin `e^(-r₀^2/(25τ)) - e^(-r₀^2/(20τ)) ≥ (1/200) e^(-r₀^2/(25τ))`
for all `τ ∈ (0, r₀^2]`. -/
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

/-- Derivative of the monotone completion tail `t ↦ C_mon A₀ r₀^(-2) exp(-r₀^2 / (25 (t₀ - t)))`. -/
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

/-- Fundamental theorem of calculus for the tail integral over `[t₀ - τ₂, t₀ - τ₁]`. -/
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
    have h1 : ContinuousOn (fun t : ℝ => C_cut * A₀ / (t₀ - t) ^ 2)
        (Set.Icc (t₀ - τ₂) (t₀ - τ₁)) :=
      continuousOn_const.div (hsub.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))
    have h2 : ContinuousOn (fun t : ℝ => Real.exp (-(r₀ ^ 2) / (25 * (t₀ - t))))
        (Set.Icc (t₀ - τ₂) (t₀ - τ₁)) :=
      Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul hsub)
          (fun t ht => mul_ne_zero (by norm_num) (hne t ht)))
    exact h1.mul h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  rw [hftc]
  have h1 : t₀ - (t₀ - τ₁) = τ₁ := by ring
  have h2 : t₀ - (t₀ - τ₂) = τ₂ := by ring
  rw [h1, h2]
  ring

/-! ## 2. Proposition 2.6(1) — Exact Monotonicity with Drift Dissipation and Tail Increment -/

/-- **Proposition 2.6(1) (`prop:mono`, eq. `(2.16)`):** Exact monotonicity of `Θ̂_{(x₀,t₀)}(τ)`
with drift dissipation and strict positive tail increment. -/
theorem prop26_monotonicity
    {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N]
    {G : BoundedGeomData N} {C : RadialCutoffData}
    (F : CurvedBrakkeFlowData G C)
    (x₀ : N) (t₀ τ₁ τ₂ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂ : τ₂ ≤ G.r₀ ^ 2)
    (hsub : Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ F.I) :
    ThetaHat C G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ₂ - ThetaHat C G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ₁ ≥
      ((1 / 2) * (∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if h : dist x₀ x < G.r₀ then
          psiCutoff C G.r₀ x₀ x *
            ‖(F.frameAt x₀ x t h).H + VDrift (t₀ - t) (F.frameAt x₀ x t h)‖ ^ 2 *
            wKernel G.K₀ (dist x₀ x) (t₀ - t)
        else 0) ∂(F.μ t)))
      + (1 / 200) * C_mon * F.A₀ * G.r₀⁻¹ ^ 2 *
          (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) ∧
    ((1 / 2) * (∫ t in (t₀ - τ₂)..(t₀ - τ₁),
      ∫ x, (if h : dist x₀ x < G.r₀ then
        psiCutoff C G.r₀ x₀ x *
          ‖(F.frameAt x₀ x t h).H + VDrift (t₀ - t) (F.frameAt x₀ x t h)‖ ^ 2 *
          wKernel G.K₀ (dist x₀ x) (t₀ - t)
      else 0) ∂(F.μ t)))
    + (1 / 200) * C_mon * F.A₀ * G.r₀⁻¹ ^ 2 *
        (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) ≥ 0 := by
  have hab : t₀ - τ₂ ≤ t₀ - τ₁ := by linarith
  -- Step 1: A.e.-slicewise inequality from Proposition 2.5(2) (valid on regular times `T_reg`,
  -- allowing singular slices where `∫ |H_g|^2 dμ_t = ∞`!)
  have hslice_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (t₀ - τ₂) (t₀ - τ₁))),
      (1 / 2) * (∫ x, (if h : dist x₀ x < G.r₀ then
        psiCutoff C G.r₀ x₀ x *
          ‖(F.frameAt x₀ x t h).H + VDrift (t₀ - t) (F.frameAt x₀ x t h)‖ ^ 2 *
          wKernel G.K₀ (dist x₀ x) (t₀ - t)
      else 0) ∂(F.μ t))
      - (C_cut * F.A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))) ≤
      ∫ x, (if h : dist x₀ x < G.r₀ then
        boxStarPsiW C (F.frameAt x₀ x t h) (t₀ - t) else 0) ∂(F.μ t) := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Icc (t₀ - τ₂) (t₀ - τ₁))),
        t ∈ F.I → t < t₀ →
        Integrable (fun x => if h : dist x₀ x < G.r₀ then
            psiCutoff C G.r₀ x₀ x *
              ‖(F.frameAt x₀ x t h).H + VDrift (t₀ - t) (F.frameAt x₀ x t h)‖ ^ 2 *
              wKernel G.K₀ (dist x₀ x) (t₀ - t)
          else 0) (F.μ t) :=
      ae_restrict_of_ae (F.hInt_drift_slice x₀ t₀)
    have h2 : ∀ᵐ t ∂(volume.restrict (Set.Icc (t₀ - τ₂) (t₀ - τ₁))),
        t ∈ F.I → t < t₀ →
        Integrable (fun x => if h : dist x₀ x < G.r₀ then
            boxStarPsiW C (F.frameAt x₀ x t h) (t₀ - t) else 0) (F.μ t) :=
      ae_restrict_of_ae (F.hInt_boxStar_slice x₀ t₀)
    filter_upwards [ae_restrict_mem measurableSet_Icc, h1, h2] with t ht hInt_d hInt_b
    have htI : t ∈ F.I := hsub ht
    have hτ_pos : 0 < t₀ - t := by linarith [ht.2]
    have hτ_le : t₀ - t ≤ G.r₀ ^ 2 := by linarith [ht.1]
    haveI : IsFiniteMeasure (F.μ t) := ⟨lt_top_iff_ne_top.mpr (F.hμ_finite t htI)⟩
    set c : ℝ := (C_cut / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t)))
    have hc_nonneg : 0 ≤ c := by dsimp [c]; unfold C_cut; positivity
    have hpt : ∀ x : N,
        (1 / 2) * (if h : dist x₀ x < G.r₀ then
            psiCutoff C G.r₀ x₀ x *
              ‖(F.frameAt x₀ x t h).H + VDrift (t₀ - t) (F.frameAt x₀ x t h)‖ ^ 2 *
              wKernel G.K₀ (dist x₀ x) (t₀ - t)
          else 0) - c ≤
        (if h : dist x₀ x < G.r₀ then
          boxStarPsiW C (F.frameAt x₀ x t h) (t₀ - t) else 0) := by
      intro x
      by_cases hx : dist x₀ x < G.r₀
      · simp only [hx, ↓reduceDIte]
        have h25 := prop25_cutoff_young_absorption C G.K₀_nonneg G.hr₀_pos G.hr₀_curv
          dist_nonneg hx hτ_pos hτ_le (F.frameAt x₀ x t hx)
        have hind_le : annulusInd G.r₀ (dist x₀ x) ≤ 1 := by
          unfold annulusInd; split_ifs <;> norm_num
        have hc_le : c * annulusInd G.r₀ (dist x₀ x) ≤ c := by nlinarith
        dsimp [psiCutoff] at h25 ⊢
        linarith
      · simp only [hx, ↓reduceDIte, mul_zero, zero_sub]
        linarith
    have hId : Integrable (fun x => if h : dist x₀ x < G.r₀ then
            psiCutoff C G.r₀ x₀ x *
              ‖(F.frameAt x₀ x t h).H + VDrift (t₀ - t) (F.frameAt x₀ x t h)‖ ^ 2 *
              wKernel G.K₀ (dist x₀ x) (t₀ - t)
          else 0) (F.μ t) := hInt_d htI (by linarith)
    have hint_lhs : Integrable
        (fun x => (1 / 2) * (if h : dist x₀ x < G.r₀ then
            psiCutoff C G.r₀ x₀ x *
              ‖(F.frameAt x₀ x t h).H + VDrift (t₀ - t) (F.frameAt x₀ x t h)‖ ^ 2 *
              wKernel G.K₀ (dist x₀ x) (t₀ - t)
          else 0) - c) (F.μ t) :=
      (hId.const_mul (1 / 2)).sub (integrable_const c)
    have hint_rhs := hInt_b htI (by linarith)
    have hmono := integral_mono hint_lhs hint_rhs hpt
    rw [integral_sub (hId.const_mul (1 / 2)) (integrable_const c),
      integral_const_mul, integral_const] at hmono
    simp only [Measure.real, smul_eq_mul] at hmono
    have harea := F.hμ_area_le t htI
    have hc_area : (F.μ t Set.univ).toReal * c ≤ F.A₀ * c :=
      mul_le_mul_of_nonneg_right harea hc_nonneg
    have hEq : F.A₀ * c = (C_cut * F.A₀ / (t₀ - t) ^ 2) *
        Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))) := by
      dsimp [c]; ring
    linarith
  -- Step 2: Integrate over [t₀ - τ₂, t₀ - τ₁] and add the FTC tail identity
  have hcont20 : ContinuousOn
      (fun t => (C_cut * F.A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))))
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
      (fun t => (C_cut * F.A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (25 * (t₀ - t))))
      (Set.uIcc (t₀ - τ₂) (t₀ - τ₁)) := by
    rw [Set.uIcc_of_le hab]
    have hsub_c : ContinuousOn (fun t : ℝ => t₀ - t) (Set.Icc (t₀ - τ₂) (t₀ - τ₁)) :=
      continuousOn_const.sub continuousOn_id
    have hne : ∀ t ∈ Set.Icc (t₀ - τ₂) (t₀ - τ₁), t₀ - t ≠ 0 := fun t ht => by linarith [ht.2]
    exact (continuousOn_const.div (hsub_c.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul hsub_c)
          (fun t ht => mul_ne_zero (by norm_num) (hne t ht))))
  have hint_drift := F.hInt_drift_time x₀ t₀ τ₁ τ₂ hτ₁ hτ₁₂ hτ₂ hsub
  have hint_box := F.hInt_boxStar_time x₀ t₀ τ₁ τ₂ hτ₁ hτ₁₂ hτ₂ hsub
  have hint_20 : IntervalIntegrable
      (fun t => (C_cut * F.A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))))
      volume (t₀ - τ₂) (t₀ - τ₁) := hcont20.intervalIntegrable
  have hint_25 : IntervalIntegrable
      (fun t => (C_cut * F.A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (25 * (t₀ - t))))
      volume (t₀ - τ₂) (t₀ - τ₁) := hcont25.intervalIntegrable
  have hInt_mono := intervalIntegral.integral_mono_ae_restrict hab
    ((hint_drift.const_mul (1 / 2)).sub hint_20) hint_box hslice_ae
  rw [intervalIntegral.integral_sub (hint_drift.const_mul (1 / 2)) hint_20,
    intervalIntegral.integral_const_mul] at hInt_mono
  -- Tail difference bound via exp_tail_margin
  have htail_pt : ∀ t ∈ Set.Icc (t₀ - τ₂) (t₀ - τ₁),
      (1 / 200) * ((C_cut * F.A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (25 * (t₀ - t)))) ≤
      (C_cut * F.A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (25 * (t₀ - t))) -
        (C_cut * F.A₀ / (t₀ - t) ^ 2) * Real.exp (-(G.r₀ ^ 2) / (20 * (t₀ - t))) := by
    intro t ht
    have hτ_pos : 0 < t₀ - t := by linarith [ht.2]
    have hτ_le : t₀ - t ≤ G.r₀ ^ 2 := by linarith [ht.1]
    have hm := exp_tail_margin G.hr₀_pos hτ_pos hτ_le
    have hfac : 0 ≤ C_cut * F.A₀ / (t₀ - t) ^ 2 := by
      unfold C_cut; exact div_nonneg (mul_nonneg (by norm_num) F.hA₀_nonneg) (sq_nonneg _)
    nlinarith
  have htail_int := intervalIntegral.integral_mono_on hab (hint_25.const_mul (1 / 200))
    (hint_25.sub hint_20) htail_pt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_25 hint_20] at htail_int
  have hftc := integral_tailTerm_eq (A₀ := F.A₀) (t₀ := t₀) G.hr₀_pos hτ₁ hτ₁₂
  have hbrakke := F.brakke_psiW x₀ t₀ τ₁ τ₂ hτ₁ hτ₁₂ hτ₂ hsub
  have hmain :
      ThetaHat C G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ₂ - ThetaHat C G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ₁ ≥
        ((1 / 2) * (∫ t in (t₀ - τ₂)..(t₀ - τ₁),
          ∫ x, (if h : dist x₀ x < G.r₀ then
            psiCutoff C G.r₀ x₀ x *
              ‖(F.frameAt x₀ x t h).H + VDrift (t₀ - t) (F.frameAt x₀ x t h)‖ ^ 2 *
              wKernel G.K₀ (dist x₀ x) (t₀ - t)
          else 0) ∂(F.μ t)))
        + (1 / 200) * C_mon * F.A₀ * G.r₀⁻¹ ^ 2 *
            (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) := by
    unfold ThetaHat
    rw [hftc] at htail_int
    have hfact1 : C_mon * F.A₀ * G.r₀⁻¹ ^ 2 * Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) -
        C_mon * F.A₀ * G.r₀⁻¹ ^ 2 * Real.exp (-(G.r₀ ^ 2) / (25 * τ₁)) =
        C_mon * F.A₀ * G.r₀⁻¹ ^ 2 *
          (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) := by ring
    have hfact2 : (1 / 200) * (C_mon * F.A₀ * G.r₀⁻¹ ^ 2 *
        (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁)))) =
        (1 / 200) * C_mon * F.A₀ * G.r₀⁻¹ ^ 2 *
          (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) := by ring
    linarith
  -- Nonnegativity of RHS
  have hdrift_nonneg : 0 ≤ ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
      ∫ x, (if h : dist x₀ x < G.r₀ then
        psiCutoff C G.r₀ x₀ x *
          ‖(F.frameAt x₀ x t h).H + VDrift (t₀ - t) (F.frameAt x₀ x t h)‖ ^ 2 *
          wKernel G.K₀ (dist x₀ x) (t₀ - t)
      else 0) ∂(F.μ t) := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    apply integral_nonneg
    intro x
    dsimp only
    split_ifs with hx
    · have hτ_pos : 0 < t₀ - t := by linarith [ht.2]
      have hψ : 0 ≤ psiCutoff C G.r₀ x₀ x := by unfold psiCutoff psiRadial; positivity
      exact mul_nonneg (mul_nonneg hψ (sq_nonneg _)) (le_of_lt (wKernel_pos hτ_pos))
    · exact le_rfl
  have htail_nonneg : 0 ≤ (1 / 200) * C_mon * F.A₀ * G.r₀⁻¹ ^ 2 *
      (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) := by
    have hexp_diff : 0 ≤ Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁)) := by
      have harg : -(G.r₀ ^ 2) / (25 * τ₁) ≤ -(G.r₀ ^ 2) / (25 * τ₂) := by
        have hdiv : G.r₀ ^ 2 / (25 * τ₂) ≤ G.r₀ ^ 2 / (25 * τ₁) :=
          div_le_div_of_nonneg_left (sq_nonneg G.r₀) (by positivity) (by linarith)
        have h1 : -(G.r₀ ^ 2) / (25 * τ₁) = -(G.r₀ ^ 2 / (25 * τ₁)) := by ring
        have h2 : -(G.r₀ ^ 2) / (25 * τ₂) = -(G.r₀ ^ 2 / (25 * τ₂)) := by ring
        linarith
      linarith [Real.exp_le_exp.mpr harg]
    have hc : 0 ≤ (1 / 200) * C_mon * F.A₀ * G.r₀⁻¹ ^ 2 := by
      unfold C_mon C_cut
      exact mul_nonneg (mul_nonneg (by norm_num) F.hA₀_nonneg) (sq_nonneg _)
    exact mul_nonneg hc hexp_diff
  exact ⟨hmain, by linarith [hdrift_nonneg, htail_nonneg]⟩

/-! ## 3. Proposition 2.6(2) — Exact Parabolic Rescaling Invariance -/

/-- Pointwise parabolic rescaling identity for `wKernel`:
`λ^2 * wKernel (K₀ / λ^2) (λ * r) (λ^2 * τ) = wKernel K₀ r τ`. -/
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

/-- Pointwise parabolic rescaling identity for `psiRadial`:
`psiRadial C (λ * r₀) (λ * r) = psiRadial C r₀ r`. -/
theorem psiRadial_parabolic_rescale (C : RadialCutoffData) {r₀ r lam : ℝ}
    (_hr₀ : 0 < r₀) (hlam : 0 < lam) :
    psiRadial C (lam * r₀) (lam * r) = psiRadial C r₀ r := by
  unfold psiRadial
  rw [mul_div_mul_left r r₀ (ne_of_gt hlam)]

/-- Exact parabolic rescaling invariance of the additive tail in `Θ̂`:
`C_mon * (λ^2 A₀) * (λ r₀)^(-2) * exp(-(λ r₀)^2 / (25 λ^2 τ)) = C_mon A₀ r₀^(-2) exp(-r₀^2 / (25 τ))`. -/
theorem thetaHat_tail_parabolic_rescale {r₀ A₀ τ lam : ℝ}
    (hr₀ : 0 < r₀) (hτ : 0 < τ) (hlam : 0 < lam) :
    C_mon * (lam ^ 2 * A₀) * (lam * r₀)⁻¹ ^ 2 *
      Real.exp (-((lam * r₀) ^ 2) / (25 * (lam ^ 2 * τ))) =
    C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ)) := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀
  have harg : -((lam * r₀) ^ 2) / (25 * (lam ^ 2 * τ)) = -(r₀ ^ 2) / (25 * τ) := by
    field_simp [hlam_ne, hτ_ne]
  rw [harg]
  field_simp [hlam_ne, hr₀_ne]

/-! ## 4. Proposition 2.6(3) — Non-Circular Global Ceiling `(2.17)` and Area Ratio `(2.18)` -/

/-- **Proposition 2.6(3) (`prop:mono`, eq. `(2.18)`):** Local quadratic area-ratio bound
from any uniform ceiling `Θ̂ ≤ A`: for every `x ∈ N`, `t ∈ F.I`, and `ρ ∈ (0, r₀/2]`,
`μ_t(B_g(x, ρ)) ≤ 4π e^(1/4) A ρ^2`. -/
theorem prop26_area_ratio
    {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N]
    {G : BoundedGeomData N} {C : RadialCutoffData}
    (F : CurvedBrakkeFlowData G C) {A : ℝ}
    (hCeil : ∀ (x₀ : N) (t₀ τ : ℝ),
      0 < τ → τ ≤ G.r₀ ^ 2 → t₀ - τ ∈ F.I →
      ThetaHat C G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ ≤ A)
    (x : N) {t ρ : ℝ} (ht : t ∈ F.I) (hρ0 : 0 < ρ) (hρ_le : ρ ≤ G.r₀ / 2) :
    (F.μ t (Metric.ball x ρ)).toReal ≤ 4 * Real.pi * Real.exp (1 / 4) * A * ρ ^ 2 := by
  have hτ0 : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hτ_le : ρ ^ 2 ≤ G.r₀ ^ 2 := by nlinarith [G.hr₀_pos]
  have hsub_eq : (t + ρ ^ 2) - ρ ^ 2 = t := by ring
  have hhat := hCeil x (t + ρ ^ 2) (ρ ^ 2) hτ0 hτ_le (by rwa [hsub_eq])
  have htail_nonneg : 0 ≤ C_mon * F.A₀ * G.r₀⁻¹ ^ 2 * Real.exp (-(G.r₀ ^ 2) / (25 * ρ ^ 2)) := by
    unfold C_mon C_cut
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) F.hA₀_nonneg) (sq_nonneg _))
      (le_of_lt (Real.exp_pos _))
  have htilde_le : ThetaTilde C G.K₀ G.r₀ F.μ x (t + ρ ^ 2) (ρ ^ 2) ≤ A := by
    unfold ThetaHat at hhat; linarith
  -- Lower bound integrand on Metric.ball x ρ
  set c : ℝ := (4 * Real.pi * ρ ^ 2)⁻¹ * Real.exp (-(1 / 4 : ℝ))
  haveI : IsFiniteMeasure (F.μ t) := ⟨lt_top_iff_ne_top.mpr (F.hμ_finite t ht)⟩
  have hInt := F.hInt_psiW x (t + ρ ^ 2) t ht (by linarith)
  have hBall_int : IntegrableOn
      (fun y => psiCutoff C G.r₀ x y * wKernel G.K₀ (dist x y) (ρ ^ 2))
      (Metric.ball x ρ) (F.μ t) := by
    simpa [hsub_eq] using hInt.integrableOn
  have hNonneg : ∀ y : N, 0 ≤ psiCutoff C G.r₀ x y * wKernel G.K₀ (dist x y) (ρ ^ 2) := by
    intro y
    have hψ : 0 ≤ psiCutoff C G.r₀ x y := by unfold psiCutoff psiRadial; positivity
    exact mul_nonneg hψ (le_of_lt (wKernel_pos hτ0))
  have hSet_le : ∫ y in Metric.ball x ρ,
      psiCutoff C G.r₀ x y * wKernel G.K₀ (dist x y) (ρ ^ 2) ∂(F.μ t) ≤
      ThetaTilde C G.K₀ G.r₀ F.μ x (t + ρ ^ 2) (ρ ^ 2) := by
    unfold ThetaTilde
    rw [hsub_eq]
    exact setIntegral_le_integral (by simpa [hsub_eq] using hInt)
      (Filter.Eventually.of_forall hNonneg)
  have hPt_ball : ∀ y ∈ Metric.ball x ρ,
      c ≤ psiCutoff C G.r₀ x y * wKernel G.K₀ (dist x y) (ρ ^ 2) := by
    intro y hy
    rw [Metric.mem_ball, dist_comm] at hy
    have hψ1 : psiCutoff C G.r₀ x y = 1 := by
      unfold psiCutoff psiRadial
      have hdiv : dist x y / G.r₀ ≤ 1 / 2 := by
        rw [div_le_iff₀ G.hr₀_pos]; linarith
      rw [C.eq_one _ hdiv]; norm_num
    rw [hψ1, one_mul]
    unfold wKernel fQuad c
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hK0 : 0 ≤ G.K₀ := G.K₀_nonneg
    have hquad_le : dist x y ^ 2 - G.K₀ * dist x y ^ 4 ≤ ρ ^ 2 := by
      have hd2 : dist x y ^ 2 ≤ ρ ^ 2 := by nlinarith [dist_nonneg (x := x) (y := y)]
      have h4 : 0 ≤ G.K₀ * dist x y ^ 4 := by positivity
      linarith
    have hdiv : (dist x y ^ 2 - G.K₀ * dist x y ^ 4) / (4 * ρ ^ 2) ≤ 1 / 4 := by
      have : (dist x y ^ 2 - G.K₀ * dist x y ^ 4) / (4 * ρ ^ 2) ≤ ρ ^ 2 / (4 * ρ ^ 2) :=
        div_le_div_of_nonneg_right hquad_le (by positivity)
      have hsimp : ρ ^ 2 / (4 * ρ ^ 2) = 1 / 4 := by field_simp [ne_of_gt hτ0]
      linarith
    have h16 : 0 ≤ 16 * G.K₀ * ρ ^ 2 := by positivity
    have hneg : -(dist x y ^ 2 - G.K₀ * dist x y ^ 4) / (4 * ρ ^ 2) =
        -((dist x y ^ 2 - G.K₀ * dist x y ^ 4) / (4 * ρ ^ 2)) := by ring
    linarith
  have hConst_le : (F.μ t (Metric.ball x ρ)).toReal * c ≤
      ∫ y in Metric.ball x ρ,
        psiCutoff C G.r₀ x y * wKernel G.K₀ (dist x y) (ρ ^ 2) ∂(F.μ t) := by
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (F.μ t) _))
      hBall_int measurableSet_ball hPt_ball
    rw [setIntegral_const] at hmono
    simpa [Measure.real, smul_eq_mul] using hmono
  have hprod_le : (F.μ t (Metric.ball x ρ)).toReal * c ≤ A := by linarith
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hfactor : 4 * Real.pi * Real.exp (1 / 4) * ρ ^ 2 = c⁻¹ := by
    dsimp [c]
    rw [mul_inv, inv_inv, Real.exp_neg, inv_inv]
    ring
  calc (F.μ t (Metric.ball x ρ)).toReal
      = ((F.μ t (Metric.ball x ρ)).toReal * c) * c⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), mul_one]
    _ ≤ A * c⁻¹ := mul_le_mul_of_nonneg_right hprod_le (le_of_lt (inv_pos.mpr hc_pos))
    _ = 4 * Real.pi * Real.exp (1 / 4) * A * ρ ^ 2 := by rw [← hfactor]; ring

/-- **Proposition 2.6(3) (`prop:mono`, eq. `(2.17)`):** Non-circular global ceiling on `I = [0, T)`
independent of `T`, given an initial-slice Gaussian bound `M0_bound` for `t₀ ∈ (0, r₀^2]`. -/
theorem prop26_global_ceiling
    {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N]
    {G : BoundedGeomData N} {C : RadialCutoffData}
    (F : CurvedBrakkeFlowData G C) {T M0_bound : ℝ}
    (hI : F.I = Set.Ico 0 T)
    (hM0 : ∀ (x₀ : N) (τ : ℝ), 0 < τ → τ ≤ G.r₀ ^ 2 →
      ThetaTilde C G.K₀ G.r₀ F.μ x₀ τ τ ≤ M0_bound)
    (x₀ : N) (t₀ τ : ℝ)
    (hτ0 : 0 < τ) (hτ_le : τ ≤ min t₀ (G.r₀ ^ 2))
    (ht_mem : t₀ - τ ∈ F.I) :
    ThetaHat C G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ ≤
      max M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * F.A₀) +
        C_mon * F.A₀ * G.r₀⁻¹ ^ 2 := by
  set τ_star := min t₀ (G.r₀ ^ 2)
  have hτ_star_le_r₀ : τ_star ≤ G.r₀ ^ 2 := min_le_right _ _
  have hτ_star_le_t₀ : τ_star ≤ t₀ := min_le_left _ _
  have hτ_star_pos : 0 < τ_star := lt_of_lt_of_le hτ0 hτ_le
  have ht_star_mem : t₀ - τ_star ∈ F.I := by
    rw [hI] at ht_mem ⊢
    exact ⟨by linarith, lt_of_le_of_lt (by linarith) ht_mem.2⟩
  -- Step 1: ThetaHat(τ) ≤ ThetaHat(τ_star) via prop26_monotonicity
  have hmon : ThetaHat C G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ ≤
      ThetaHat C G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ_star := by
    rcases eq_or_lt_of_le hτ_le with heq | hlt
    · rw [heq]
    · have hsub : Set.Icc (t₀ - τ_star) (t₀ - τ) ⊆ F.I := by
        intro s hs
        rw [hI] at ht_mem ht_star_mem ⊢
        exact ⟨le_trans ht_star_mem.1 hs.1, lt_of_le_of_lt hs.2 ht_mem.2⟩
      have hm := prop26_monotonicity F x₀ t₀ τ τ_star hτ0 hlt hτ_star_le_r₀ hsub
      linarith
  -- Step 2: Bound the additive tail by C_mon * A₀ * r₀⁻¹ ^ 2
  have htail_le : C_mon * F.A₀ * G.r₀⁻¹ ^ 2 * Real.exp (-(G.r₀ ^ 2) / (25 * τ_star)) ≤
      C_mon * F.A₀ * G.r₀⁻¹ ^ 2 := by
    have hexp1 : Real.exp (-(G.r₀ ^ 2) / (25 * τ_star)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hc : 0 ≤ C_mon * F.A₀ * G.r₀⁻¹ ^ 2 := by
      unfold C_mon C_cut
      exact mul_nonneg (mul_nonneg (by norm_num) F.hA₀_nonneg) (sq_nonneg _)
    nlinarith
  -- Step 3: Bound ThetaTilde(τ_star) in both cases t₀ ≤ r₀^2 and r₀^2 < t₀
  have htilde_star : ThetaTilde C G.K₀ G.r₀ F.μ x₀ t₀ τ_star ≤
      max M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * F.A₀) := by
    by_cases hcase : t₀ ≤ G.r₀ ^ 2
    · have hEq : τ_star = t₀ := min_eq_left hcase
      rw [hEq]
      exact (hM0 x₀ t₀ (by linarith) hcase).trans (le_max_left _ _)
    · push_neg at hcase
      have hEq : τ_star = G.r₀ ^ 2 := min_eq_right (le_of_lt hcase)
      rw [hEq]
      haveI : IsFiniteMeasure (F.μ (t₀ - G.r₀ ^ 2)) :=
        ⟨lt_top_iff_ne_top.mpr (F.hμ_finite _ (by rwa [← hEq]))⟩
      set B : ℝ := Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)
      have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
      have hpt : ∀ y : N,
          psiCutoff C G.r₀ x₀ y * wKernel G.K₀ (dist x₀ y) (G.r₀ ^ 2) ≤ B := by
        intro y
        by_cases hy : dist x₀ y < G.r₀
        · have hψ_le : psiCutoff C G.r₀ x₀ y ≤ 1 := by
            unfold psiCutoff psiRadial
            exact pow_le_one₀ (C.nonneg _) (C.le_one _)
          have hw_le : wKernel G.K₀ (dist x₀ y) (G.r₀ ^ 2) ≤ B := by
            unfold wKernel fQuad B
            rw [div_eq_mul_inv (Real.exp (16 / 100)), mul_comm (Real.exp (16 / 100))]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hKr : G.K₀ * dist x₀ y ^ 2 ≤ 1 / 100 := by
              have : dist x₀ y ^ 2 ≤ G.r₀ ^ 2 := by nlinarith [dist_nonneg (x := x₀) (y := y)]
              nlinarith [G.K₀_nonneg, G.K₀_r₀_sq_le]
            have hf_nonneg : 0 ≤ dist x₀ y ^ 2 - G.K₀ * dist x₀ y ^ 4 := by
              have : dist x₀ y ^ 2 - G.K₀ * dist x₀ y ^ 4 =
                  dist x₀ y ^ 2 * (1 - G.K₀ * dist x₀ y ^ 2) := by ring
              rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith)
            have hneg : -(dist x₀ y ^ 2 - G.K₀ * dist x₀ y ^ 4) / (4 * G.r₀ ^ 2) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf_nonneg) (by positivity)
            have h16 : 16 * G.K₀ * G.r₀ ^ 2 ≤ 16 / 100 := by linarith [G.K₀_r₀_sq_le]
            linarith
          calc psiCutoff C G.r₀ x₀ y * wKernel G.K₀ (dist x₀ y) (G.r₀ ^ 2)
              ≤ 1 * B := mul_le_mul hψ_le hw_le
                  (le_of_lt (wKernel_pos (sq_pos_of_pos G.hr₀_pos))) (by norm_num)
            _ = B := one_mul B
        · push_neg at hy
          have hψ0 : psiCutoff C G.r₀ x₀ y = 0 := by
            unfold psiCutoff psiRadial
            have hdiv : 3 / 4 ≤ dist x₀ y / G.r₀ := by
              rw [le_div_iff₀ G.hr₀_pos]; linarith [G.hr₀_pos]
            rw [C.eq_zero _ hdiv]; norm_num
          rw [hψ0, zero_mul]
          exact hB_nonneg
      have hInt_l := F.hInt_psiW x₀ t₀ (t₀ - G.r₀ ^ 2) (by rwa [← hEq])
        (by linarith [sq_pos_of_pos G.hr₀_pos])
      have hInt_l' : Integrable
          (fun y => psiCutoff C G.r₀ x₀ y * wKernel G.K₀ (dist x₀ y) (G.r₀ ^ 2))
          (F.μ (t₀ - G.r₀ ^ 2)) := by
        simpa [show t₀ - (t₀ - G.r₀ ^ 2) = G.r₀ ^ 2 by ring] using hInt_l
      have hmono := integral_mono hInt_l' (integrable_const B) hpt
      rw [integral_const] at hmono
      simp only [Measure.real, smul_eq_mul] at hmono
      have harea := F.hμ_area_le (t₀ - G.r₀ ^ 2) (by rwa [← hEq])
      have hbound : ThetaTilde C G.K₀ G.r₀ F.μ x₀ t₀ (G.r₀ ^ 2) ≤ B * F.A₀ := by
        unfold ThetaTilde
        nlinarith
      exact hbound.trans (le_max_right _ _)
  unfold ThetaHat at hmon ⊢
  linarith

end CurvedMCFMult1

end
