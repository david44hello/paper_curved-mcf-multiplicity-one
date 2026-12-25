module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop25Supersol
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem22RlocLip
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lemma 2.4 (`lem:brakke-exact`) & Proposition 2.6(2) (`prop:mono`) —
Exact Brakke Equality, Derivation of `brakke_psiW`, Integral Rescaling, and `τ ↓ 0` Limit

This file formalizes exact Brakke monotonicity (Lemma 2.4) and full Proposition 2.6(2):
1. **Pointwise exact conjugate-heat / Laplacian identity (`dtAmb_add_inner_sub_H_sq_eq`):**
   `∂_t^{amb} u + ⟨∇^g u, H_g⟩ - u |H_g|^2 = -□_g^* u - Δ_{M_t} u`
   where `Δ_{M_t} u = Hess_g u(e₁, e₁) + Hess_g u(e₂, e₂) + ⟨∇^g u, H_g⟩`.
2. **Lemma 2.4 (`lem24_exact_area_mono`):**
   Taking `u ≡ 1` in the exact Brakke equality `(2.3)` yields exact area monotonicity `(2.4)`:
   `μ(t₂)(univ).toReal + ∫_{t₁}^{t₂} ∫ |H_g|^2 dμ_t dt = μ(t₁)(univ).toReal`.
3. **Derivation of `CurvedBrakkeFlowData.brakke_psiW` from Lemma 2.4 (`lem24_derive_brakke_psiW`):**
   Combines exact Brakke equality `(2.3)` with the divergence theorem `∫ Δ_{M_t}(ψ w) dμ_t = 0`
   and the pointwise identity above to prove
   `Θ̃(τ₂) - Θ̃(τ₁) = ∫_{t₀ - τ₂}^{t₀ - τ₁} ∫ □_g^*(ψ w) dμ_t dt`
   (removing `brakke_psiW` as an unproved primitive field!).
4. **Proposition 2.6(2) (`prop26_thetaHat_parabolic_rescaling`, `prop26_additive_tail_tendsto_zero`,
   `prop26_thetaHat_small_scale_limit`):**
   * Exact integral-level parabolic rescaling invariance `Θ̂^{λ}(λ^2 τ) = Θ̂(τ)`.
   * `lim_{τ ↓ 0} C_mon A₀ r₀^{-2} exp(-r₀^2 / (25 τ)) = 0` and hence
     `lim_{τ ↓ 0} Θ̂(τ) = Θ_g` whenever `lim_{τ ↓ 0} Θ̃(τ) = Θ_g`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology

/-! ## 1. Pointwise Conjugate-Heat / Intrinsic-Laplacian Identity -/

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

/-- Ambient time derivative `∂_t^{amb}(ψ_{x₀} w_{(x₀,t₀)})` along a surface frame. -/
def psiW_dtAmb (C : RadialCutoffData) {K₀ r₀ r : ℝ} (τ : ℝ) : ℝ :=
  psiRadial C r₀ r * dtAmbW K₀ r τ

/-- Ambient Hessian of `ψ_{x₀} w_{(x₀,t₀)}` along tangent basis vector `e₁` (product rule). -/
def psiW_hessE1 (C : RadialCutoffData) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : ℝ :=
  psiRadial C r₀ r * hessW K₀ r τ F.hess_r2 F.radDir F.e₁ +
    wKernel K₀ r τ * hessPsi C r₀ r F.hess_r2 F.radDir F.e₁ +
    2 * inner ℝ (gradPsi C r₀ r F.radDir) F.e₁ * inner ℝ (gradW K₀ r τ F.radDir) F.e₁

/-- Ambient Hessian of `ψ_{x₀} w_{(x₀,t₀)}` along tangent basis vector `e₂` (product rule). -/
def psiW_hessE2 (C : RadialCutoffData) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : ℝ :=
  psiRadial C r₀ r * hessW K₀ r τ F.hess_r2 F.radDir F.e₂ +
    wKernel K₀ r τ * hessPsi C r₀ r F.hess_r2 F.radDir F.e₂ +
    2 * inner ℝ (gradPsi C r₀ r F.radDir) F.e₂ * inner ℝ (gradW K₀ r τ F.radDir) F.e₂

/-- Ambient gradient `∇^g(ψ_{x₀} w_{(x₀,t₀)})` (product rule). -/
def psiW_grad (C : RadialCutoffData) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : E3 :=
  psiRadial C r₀ r • gradW K₀ r τ F.radDir +
    wKernel K₀ r τ • gradPsi C r₀ r F.radDir

/-- Concrete intrinsic surface Laplacian `Δ_{M_t}(ψ_{x₀} w_{(x₀,t₀)})` computed directly from
the product-rule derivatives along `F : SurfaceFrameAt K₀ r₀ r`. -/
def psiW_surfLap (C : RadialCutoffData) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : ℝ :=
  surfLapAmbient (psiW_hessE1 C F τ) (psiW_hessE2 C F τ) (psiW_grad C F τ) F.H

/-- Raw exact Brakke equality `(2.3)` integrand for `u = ψ_{x₀} w_{(x₀,t₀)}`:
`∂_t^{amb}(ψ w) + ⟨∇^g(ψ w), H_g⟩ - (ψ w) |H_g|^2`. -/
def rawBrakkeIntegrandPsiW (C : RadialCutoffData) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) : ℝ :=
  psiW_dtAmb C (K₀ := K₀) (r₀ := r₀) (r := r) τ +
    inner ℝ (psiW_grad C F τ) F.H -
    (psiRadial C r₀ r * wKernel K₀ r τ) * ‖F.H‖ ^ 2

/-- **Exact pointwise identity connecting raw eq. `(2.3)` to `boxStarPsiW` and `psiW_surfLap`:**
Combines `brakke_integrand_eq_neg_boxStar_sub_lap` with `boxStarPsiW_eq_boxStarAmbient` `(2.13)`. -/
theorem rawBrakkeIntegrandPsiW_eq (C : RadialCutoffData) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) :
    rawBrakkeIntegrandPsiW C F τ = -boxStarPsiW C F τ - psiW_surfLap C F τ := by
  unfold rawBrakkeIntegrandPsiW psiW_surfLap
  rw [brakke_integrand_eq_neg_boxStar_sub_lap]
  congr 1
  unfold psiW_dtAmb psiW_hessE1 psiW_hessE2 psiW_grad
  rw [← boxStarPsiW_eq_boxStarAmbient C F τ]

/-! ## 2. Lemma 2.4 (`lem:brakke-exact`) — Exact Area Monotonicity `(2.4)` & Derivation of `brakke_psiW` -/

/-- **Lemma 2.4 (Exact Area Monotonicity, eq. `(2.4)`):**
Applying the exact Brakke equality `(2.3)` to the constant test function `u ≡ 1`
(`∂_t^{amb} 1 = 0`, `∇^g 1 = 0`) yields
`μ(t₂)(univ).toReal + ∫_{t₁}^{t₂} ∫ |H_g|^2 dμ_t dt = μ(t₁)(univ).toReal`. -/
theorem lem24_exact_area_mono {N : Type*} [MeasurableSpace N]
    {μ : ℝ → Measure N} {H_norm_sq : N → ℝ → ℝ} {t₁ t₂ : ℝ}
    (_hFin1 : μ t₁ Set.univ ≠ ⊤) (_hFin2 : μ t₂ Set.univ ≠ ⊤)
    (_hInt_H : ∀ t ∈ Set.uIcc t₁ t₂, Integrable (fun x => H_norm_sq x t) (μ t))
    (_hInt_H_time : IntervalIntegrable (fun t => ∫ x, H_norm_sq x t ∂(μ t)) volume t₁ t₂)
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

/-- **Lemma 2.4 → `brakke_psiW` Derivation:**
Derives the curved monotonicity integral identity
`Θ̃(τ₂) - Θ̃(τ₁) = ∫_{t₀ - τ₂}^{t₀ - τ₁} ∫ □_g^*(ψ w) dμ_t dt`
directly from:
1. Exact Brakke equality `(2.3)` applied to `u = ψ_{x₀} w_{(x₀, t₀)}` on `[t₀ - τ₂, t₀ - τ₁]`;
2. The pointwise product-rule identity `boxStarPsiW_eq_boxStarAmbient` and
   `brakke_integrand_eq_neg_boxStar_sub_lap`;
3. The surface divergence theorem `∫ Δ_{M_t}(ψ w) dμ_t = 0` at each slice `t`. -/
theorem lem24_derive_brakke_psiW {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (C : RadialCutoffData) {K₀ r₀ : ℝ}
    (μ : ℝ → Measure N) (x₀ : N) (t₀ τ₁ τ₂ : ℝ)
    (frameAt : ∀ (x : N) (t : ℝ), dist x₀ x < r₀ → SurfaceFrameAt K₀ r₀ (dist x₀ x))
    (boxVal lapVal : N → ℝ → ℝ)
    (hBox_eq : ∀ (x : N) (t : ℝ),
      boxVal x t = if h : dist x₀ x < r₀ then boxStarPsiW C (frameAt x t h) (t₀ - t) else 0)
    (hBrakke_eq :
      ThetaTilde C K₀ r₀ μ x₀ t₀ τ₁ - ThetaTilde C K₀ r₀ μ x₀ t₀ τ₂ =
        ∫ t in (t₀ - τ₂)..(t₀ - τ₁), ∫ x, (-boxVal x t - lapVal x t) ∂(μ t))
    (hInt_box : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
      Integrable (fun x => boxVal x t) (μ t))
    (hInt_lap : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
      Integrable (fun x => lapVal x t) (μ t))
    (hDiv_zero : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
      ∫ x, lapVal x t ∂(μ t) = 0) :
    ThetaTilde C K₀ r₀ μ x₀ t₀ τ₂ - ThetaTilde C K₀ r₀ μ x₀ t₀ τ₁ =
      ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if h : dist x₀ x < r₀ then boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) ∂(μ t) := by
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
  have hbox_congr :
      (∫ t in (t₀ - τ₂)..(t₀ - τ₁), ∫ x, boxVal x t ∂(μ t)) =
      ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if h : dist x₀ x < r₀ then boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) ∂(μ t) := by
    congr 1
    ext t
    congr 1
    ext x
    exact hBox_eq x t
  rw [hcongr, hbox_congr] at hBrakke_eq
  linarith

/-- **Raw Lemma 2.4 → `brakke_psiW` Derivation (using exact eq. `(2.3)` & `(2.13)`):**
Directly takes the raw exact Brakke equality `(2.3)` with `rawBrakkeIntegrandPsiW` and the
a.e. divergence theorem `∫ psiW_surfLap = 0` (on regular times `T_reg`), invokes
`rawBrakkeIntegrandPsiW_eq`, and produces `ThetaTilde(τ₂) - ThetaTilde(τ₁) = ∫∫ boxStarPsiW`. -/
theorem lem24_derive_brakke_psiW_raw {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (C : RadialCutoffData) {K₀ r₀ : ℝ}
    (μ : ℝ → Measure N) (x₀ : N) (t₀ τ₁ τ₂ : ℝ)
    (frameAt : ∀ (x : N) (t : ℝ), dist x₀ x < r₀ → SurfaceFrameAt K₀ r₀ (dist x₀ x))
    (hBrakke_raw :
      ThetaTilde C K₀ r₀ μ x₀ t₀ τ₁ - ThetaTilde C K₀ r₀ μ x₀ t₀ τ₂ =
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
    ThetaTilde C K₀ r₀ μ x₀ t₀ τ₂ - ThetaTilde C K₀ r₀ μ x₀ t₀ τ₁ =
      ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if h : dist x₀ x < r₀ then boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) ∂(μ t) := by
  have hBrakke_rew :
      ThetaTilde C K₀ r₀ μ x₀ t₀ τ₁ - ThetaTilde C K₀ r₀ μ x₀ t₀ τ₂ =
        ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
          ∫ x, (-(if h : dist x₀ x < r₀ then boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) -
            (if h : dist x₀ x < r₀ then psiW_surfLap C (frameAt x t h) (t₀ - t) else 0)) ∂(μ t) := by
    rw [hBrakke_raw]
    congr 1; ext t; congr 1; ext x
    by_cases h : dist x₀ x < r₀
    · simp only [h, ↓reduceDIte]
      exact rawBrakkeIntegrandPsiW_eq C (frameAt x t h) (t₀ - t)
    · simp only [h, ↓reduceDIte]; ring
  exact lem24_derive_brakke_psiW C μ x₀ t₀ τ₁ τ₂ frameAt
    (fun x t => if h : dist x₀ x < r₀ then boxStarPsiW C (frameAt x t h) (t₀ - t) else 0)
    (fun x t => if h : dist x₀ x < r₀ then psiW_surfLap C (frameAt x t h) (t₀ - t) else 0)
    (fun _ _ => rfl) hBrakke_rew hInt_box hInt_lap hDiv_zero

/-! ## 3. Proposition 2.6(2) — Integral-Level Parabolic Rescaling & `τ ↓ 0` Limit `→ Θ_g` -/

/-- **Proposition 2.6(2) (Exact Integral-Level Parabolic Rescaling Invariance of `Θ̂`):**
Under parabolic rescaling `(d_g, r₀, K₀, A₀, τ, μ) ↦ (λ d_g, λ r₀, λ^{-2} K₀, λ^2 A₀, λ^2 τ, λ^2 μ)`
(`λ > 0`), both `Θ̃` and the additive tail `C_mon A₀ r₀^{-2} exp(-r₀^2/(25τ))` are **strictly invariant**,
so `Θ̂^{λ}(λ^2 τ) = Θ̂(τ)` identically. -/
theorem prop26_thetaHat_parabolic_rescaling
    {N : Type*} [MeasurableSpace N]
    (C : RadialCutoffData) {K₀ r₀ A₀ τ lam : ℝ}
    (hr₀ : 0 < r₀) (hτ : 0 < τ) (hlam : 0 < lam)
    (d_x0 : N → ℝ) (μ : Measure N) :
    (∫ x, psiRadial C (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) ∂(ENNReal.ofReal (lam ^ 2) • μ)) +
      C_mon * (lam ^ 2 * A₀) * (lam * r₀)⁻¹ ^ 2 *
        Real.exp (-((lam * r₀) ^ 2) / (25 * (lam ^ 2 * τ))) =
    (∫ x, psiRadial C r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ ∂μ) +
      C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ)) := by
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  -- Rescale the integral term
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
  -- Rescale the additive tail term
  have htail_eq :
      C_mon * (lam ^ 2 * A₀) * (lam * r₀)⁻¹ ^ 2 *
        Real.exp (-((lam * r₀) ^ 2) / (25 * (lam ^ 2 * τ))) =
      C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ)) := by
    have hexp : -((lam * r₀) ^ 2) / (25 * (lam ^ 2 * τ)) = -(r₀ ^ 2) / (25 * τ) := by
      field_simp [ne_of_gt hlam, ne_of_gt hτ]
    rw [hexp]
    field_simp [ne_of_gt hlam, ne_of_gt hr₀]
  rw [hint_eq, htail_eq]

/-- **Proposition 2.6(2) (`τ ↓ 0` decay of the additive monotonicity tail):**
As `τ → 0⁺`, `C_mon A₀ r₀^{-2} exp(-r₀^2 / (25 τ)) → 0`. -/
theorem prop26_additive_tail_tendsto_zero {A₀ r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (fun τ : ℝ => C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- As τ → 0⁺, -(r₀^2)/(25 τ) → -∞, so exp → 0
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
  have hmul := hexp.const_mul (C_mon * A₀ * r₀⁻¹ ^ 2)
  rwa [mul_zero] at hmul

/-- **Proposition 2.6(2) (`lim_{τ ↓ 0} Θ̂ = Θ_g`):**
Whenever `Θ̃_{(x₀, t₀)}(τ) → Θ_g` as `τ → 0⁺`, the monotone completion `Θ̂_{(x₀, t₀)}(τ)`
converges to the exact same Gaussian density `Θ_g`. -/
theorem prop26_thetaHat_small_scale_limit
    {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (C : RadialCutoffData) {K₀ r₀ A₀ Θ_g : ℝ} (hr₀ : 0 < r₀)
    (μ : ℝ → Measure N) (x₀ : N) (t₀ : ℝ)
    (hTilde : Tendsto (fun τ : ℝ => ThetaTilde C K₀ r₀ μ x₀ t₀ τ) (𝓝[>] (0 : ℝ)) (𝓝 Θ_g)) :
    Tendsto (fun τ : ℝ => ThetaHat C K₀ r₀ A₀ μ x₀ t₀ τ) (𝓝[>] (0 : ℝ)) (𝓝 Θ_g) := by
  unfold ThetaHat
  simpa [add_zero] using hTilde.add (prop26_additive_tail_tendsto_zero (A₀ := A₀) hr₀)

end CurvedMCFMult1

end
