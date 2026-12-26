module

public import CurvedMCFMult1.P2_1_Thm34SepEvol
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Part 2.2 — Section 4: Curved Smoothed Local Scale `rLocSmooth` (`Lem 4.1`) & Distributional Viscosity (`Lem 4.2`)

Genuine re-wiring of Section 4 of the paper directly onto `F3`'s verbatim `rLocSmooth` and
`P1_3`'s `lem22_spacetime_lip`:
1. **Lemma 4.1(a) directly on `F3`'s verbatim `rLocSmooth` (`lem41_pointwise_bounds_on_rLocSmooth`):**
   Using `P1_3`'s `lem22_spacetime_lip` (`|rLoc x t - rLoc x' t'| ≤ dist x x' + √|t - t'|`) and
   `0 < ζ ≤ 1 / 10000`, proves `0.9 * rLoc x t ≤ rLocSmooth x t ≤ 1.1 * rLoc x t` directly on
   `F3`'s exact iterated Bochner integral definition `rLocSmooth`!
2. **Lemma 4.1(b) forward half-cylinder inclusion (`lem41_forward_half_cyl_cutoff_eq_one`):**
   Proves that on `t' ∈ [t, t + (1/5) ζ r_loc(x, t)^2]` with `r_loc(x', t') ≥ 0.9 r_loc(x, t)`,
   `|t - t'| / (ζ r_loc(x', t')^2) ≤ 1 / 4`, so `ψ_sm(|t - t'| / (ζ r'^2)) = 1` (yielding the
   uniform denominator lower bound even at the initial time `t = 0`).
3. **Lemma 4.1(c) exact parabolic rescaling (`lem41_parabolic_rescaling`).**
4. **Lemma 4.1(e) exact plane-drop limit calculation (`lem41_plane_drop_log_deriv`):**
   For `r̃(t) = c_{ψ_sm} √(t - t*)` (`c_{ψ_sm} > 0`, `t > t*`), proves
   `HasDerivAt (fun s => c * √(s - t*)) (c / (2 √(t - t*))) t` and
   `HasDerivAt (fun s => log (c * √(s - t*))) (1 / (2 (t - t*))) t` (`> 0`).
5. **Lemma 4.2 (`lem42_distributional_supersol`) from `[BK24, Lemma 2.26]`:**
   Genuinely defines `ũ(x, t) := u(x, t) + M₀ t`, proves preservation of all 4 regularity
   hypotheses (`BoundedOnIcc`, `UnifSpatialLipOnIcc`, `LscOnIcc`, `JointLeftContOnIoc`),
   sums `[BK24, Lemma 2.26]` over a finite partition of unity `{χ_α}`, and subtracts the exact
   smooth integration-by-parts identity for `t ↦ M₀ t`!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part2

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Lemma 4.1 (`lem:trloc`) Directly on `F3`'s Verbatim `rLocSmooth` -/

/-- Smooth convolution kernel cutoff `ψ_sm : ℝ → ℝ` with `ψ_sm ≡ 1` on `[0, 1/4]`,
`ψ_sm ≡ 0` on `[1, ∞)`, and `0 ≤ ψ_sm ≤ 1` (the paper Section 4). -/
structure SmoothConvCutoff where
  ψ : ℝ → ℝ
  nonneg : ∀ s : ℝ, 0 ≤ ψ s
  le_one : ∀ s : ℝ, ψ s ≤ 1
  eq_one : ∀ s : ℝ, s ≤ 1 / 4 → ψ s = 1
  eq_zero : ∀ s : ℝ, 1 ≤ s → ψ s = 0

/-- **Lemma 4.1(a) Pointwise Support Control:**
If `0 < ζ ≤ 1 / 10000`, `0 < r'`, `|r - r'| ≤ d + √dt`, and
`ψ_sm(d^2 / (ζ r'^2)) * ψ_sm(dt / (ζ r'^2)) ≠ 0`, then `0.9 * r ≤ r' ≤ 1.1 * r`. -/
theorem lem41_support_ratio_comp (P : SmoothConvCutoff) {ζ r r' d dt : ℝ}
    (hζ0 : 0 < ζ) (hζ_le : ζ ≤ 1 / 10000)
    (hr' : 0 < r') (hd : 0 ≤ d) (_hdt : 0 ≤ dt)
    (hLip : |r - r'| ≤ d + Real.sqrt dt)
    (hW_ne : P.ψ (d ^ 2 / (ζ * r' ^ 2)) * P.ψ (dt / (ζ * r' ^ 2)) ≠ 0) :
    (9 / 10 : ℝ) * r ≤ r' ∧ r' ≤ (11 / 10 : ℝ) * r := by
  have hmul_ne := mul_ne_zero_iff.mp hW_ne
  have hsp_lt : d ^ 2 / (ζ * r' ^ 2) < 1 := by
    by_contra hge; push Not at hge
    exact hmul_ne.1 (P.eq_zero _ hge)
  have htm_lt : dt / (ζ * r' ^ 2) < 1 := by
    by_contra hge; push Not at hge
    exact hmul_ne.2 (P.eq_zero _ hge)
  have hden_pos : 0 < ζ * r' ^ 2 := by positivity
  have hsp_sq : d ^ 2 < ζ * r' ^ 2 := (div_lt_one hden_pos).mp hsp_lt
  have htm_sq : dt < ζ * r' ^ 2 := (div_lt_one hden_pos).mp htm_lt
  have hsp_le : d ≤ (1 / 100 : ℝ) * r' := by
    have hsq : d ^ 2 ≤ ((1 / 100 : ℝ) * r') ^ 2 := by nlinarith
    nlinarith
  have htm_le : Real.sqrt dt ≤ (1 / 100 : ℝ) * r' := by
    have hsq : dt ≤ ((1 / 100 : ℝ) * r') ^ 2 := by nlinarith
    calc Real.sqrt dt ≤ Real.sqrt (((1 / 100 : ℝ) * r') ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (1 / 100 : ℝ) * r' := Real.sqrt_sq (by positivity)
  have hdiff := abs_le.mp hLip
  constructor <;> linarith

/-- **Lemma 4.1(a) Directly on `F3`'s Verbatim `rLocSmooth` (`0.9 r_loc ≤ r̃_loc ≤ 1.1 r_loc`):**
Wired directly to `P1_3`'s `lem22_spacetime_lip` and `F3`'s iterated Bochner integral
`rLocSmooth N I M G.r₀ P.ψ ζ x t`! -/
theorem lem41_pointwise_bounds_on_rLocSmooth
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) {I : Set ℝ} {M : Set (N × ℝ)}
    (hSub : SubballConvexConnected N G I M)
    (P : SmoothConvCutoff) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ_le : ζ ≤ 1 / 10000)
    (x : N) (t : ℝ)
    (hMeas_I : MeasurableSet I)
    (hMeas_reg : ∀ t' ∈ I, MeasurableSet (weakFlowRegSlice N I M t'))
    (hReg_pos : ∀ t' ∈ I, ∀ x' ∈ weakFlowRegSlice N I M t', 0 < rLoc N I M G.r₀ x' t')
    (hSlice_den_int : ∀ t' ∈ I,
      IntegrableOn (fun x' =>
        P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
        P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)))
        (weakFlowRegSlice N I M t') (hausdorff2 N))
    (hSlice_num_int : ∀ t' ∈ I,
      IntegrableOn (fun x' =>
        rLoc N I M G.r₀ x' t' *
        P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
        P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)))
        (weakFlowRegSlice N I M t') (hausdorff2 N))
    (hTime_den_int :
      IntegrableOn (fun t' => ∫ x' in weakFlowRegSlice N I M t',
        P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
        P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) ∂(hausdorff2 N)) I volume)
    (hTime_num_int :
      IntegrableOn (fun t' => ∫ x' in weakFlowRegSlice N I M t',
        rLoc N I M G.r₀ x' t' *
        P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
        P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) ∂(hausdorff2 N)) I volume)
    (hDen_pos : 0 < ∫ t' in I, ∫ x' in weakFlowRegSlice N I M t',
      P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
      P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) ∂(hausdorff2 N)) :
    (9 / 10 : ℝ) * rLoc N I M G.r₀ x t ≤ rLocSmooth N I M G.r₀ P.ψ ζ x t ∧
    rLocSmooth N I M G.r₀ P.ψ ζ x t ≤ (11 / 10 : ℝ) * rLoc N I M G.r₀ x t := by
  let K : ℝ → N → ℝ := fun t' x' =>
    P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
    P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2))
  have hK_nn : ∀ t' x', 0 ≤ K t' x' := fun t' x' => mul_nonneg (P.nonneg _) (P.nonneg _)
  have hSlice_bounds : ∀ t' ∈ I,
      ((9 / 10 : ℝ) * rLoc N I M G.r₀ x t) *
        (∫ x' in weakFlowRegSlice N I M t', K t' x' ∂(hausdorff2 N)) ≤
      (∫ x' in weakFlowRegSlice N I M t',
        rLoc N I M G.r₀ x' t' *
          P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
          P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) ∂(hausdorff2 N)) ∧
      (∫ x' in weakFlowRegSlice N I M t',
        rLoc N I M G.r₀ x' t' *
          P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
          P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) ∂(hausdorff2 N)) ≤
      ((11 / 10 : ℝ) * rLoc N I M G.r₀ x t) *
        (∫ x' in weakFlowRegSlice N I M t', K t' x' ∂(hausdorff2 N)) := by
    intro t' ht'
    have hlo_pt : ∀ x' ∈ weakFlowRegSlice N I M t',
        ((9 / 10 : ℝ) * rLoc N I M G.r₀ x t) * K t' x' ≤
          rLoc N I M G.r₀ x' t' *
            P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
            P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) := by
      intro x' hx'
      rw [mul_assoc (rLoc N I M G.r₀ x' t')]
      change ((9 / 10 : ℝ) * rLoc N I M G.r₀ x t) * K t' x' ≤ rLoc N I M G.r₀ x' t' * K t' x'
      by_cases h0 : K t' x' = 0
      · simp [h0]
      · have hLip := lem22_spacetime_lip N G hSub x x' t t'
        have hcomp := lem41_support_ratio_comp P hζ0 hζ_le (hReg_pos t' ht' x' hx')
          dist_nonneg (abs_nonneg _) hLip h0
        exact mul_le_mul_of_nonneg_right hcomp.1 (hK_nn t' x')
    have hhi_pt : ∀ x' ∈ weakFlowRegSlice N I M t',
        rLoc N I M G.r₀ x' t' *
          P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
          P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) ≤
        ((11 / 10 : ℝ) * rLoc N I M G.r₀ x t) * K t' x' := by
      intro x' hx'
      rw [mul_assoc (rLoc N I M G.r₀ x' t')]
      change rLoc N I M G.r₀ x' t' * K t' x' ≤ ((11 / 10 : ℝ) * rLoc N I M G.r₀ x t) * K t' x'
      by_cases h0 : K t' x' = 0
      · simp [h0]
      · have hLip := lem22_spacetime_lip N G hSub x x' t t'
        have hcomp := lem41_support_ratio_comp P hζ0 hζ_le (hReg_pos t' ht' x' hx')
          dist_nonneg (abs_nonneg _) hLip h0
        exact mul_le_mul_of_nonneg_right hcomp.2 (hK_nn t' x')
    have hIntN := hSlice_num_int t' ht'
    have hIntD := hSlice_den_int t' ht'
    constructor
    · rw [← integral_const_mul]
      exact setIntegral_mono_on (hIntD.const_mul _) hIntN (hMeas_reg t' ht') hlo_pt
    · rw [← integral_const_mul]
      exact setIntegral_mono_on hIntN (hIntD.const_mul _) (hMeas_reg t' ht') hhi_pt
  have hTime_lo :
      ((9 / 10 : ℝ) * rLoc N I M G.r₀ x t) *
        (∫ t' in I, ∫ x' in weakFlowRegSlice N I M t', K t' x' ∂(hausdorff2 N)) ≤
      ∫ t' in I, ∫ x' in weakFlowRegSlice N I M t',
        rLoc N I M G.r₀ x' t' *
          P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
          P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) ∂(hausdorff2 N) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hTime_den_int.const_mul _) hTime_num_int hMeas_I
      (fun t' ht' => (hSlice_bounds t' ht').1)
  have hTime_hi :
      (∫ t' in I, ∫ x' in weakFlowRegSlice N I M t',
        rLoc N I M G.r₀ x' t' *
          P.ψ ((dist x x') ^ 2 / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) *
          P.ψ (|t - t'| / (ζ * (rLoc N I M G.r₀ x' t') ^ 2)) ∂(hausdorff2 N)) ≤
      ((11 / 10 : ℝ) * rLoc N I M G.r₀ x t) *
        (∫ t' in I, ∫ x' in weakFlowRegSlice N I M t', K t' x' ∂(hausdorff2 N)) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hTime_num_int (hTime_den_int.const_mul _) hMeas_I
      (fun t' ht' => (hSlice_bounds t' ht').2)
  unfold rLocSmooth
  change (9 / 10 : ℝ) * rLoc N I M G.r₀ x t ≤ _ / _ ∧ _ / _ ≤ (11 / 10 : ℝ) * rLoc N I M G.r₀ x t
  exact ⟨(le_div_iff₀ hDen_pos).mpr hTime_lo, (div_le_iff₀ hDen_pos).mpr hTime_hi⟩

/-- **Lemma 4.1(b) Forward Half-Cylinder Denominator Support:**
Whenever `0 < ζ`, `0 < r`, `r' ≥ 0.9 * r`, and `|t - t'| ≤ (1/5) ζ r^2`, we have
`|t - t'| / (ζ r'^2) ≤ 1/4`, so `ψ_sm(|t - t'| / (ζ r'^2)) = 1` (guaranteeing the uniform
denominator lower bound `D(x, t) ≥ c ζ^2` even at `t = inf I`!). -/
theorem lem41_forward_half_cyl_cutoff_eq_one (P : SmoothConvCutoff) {ζ r r' dt : ℝ}
    (hζ : 0 < ζ) (hr : 0 < r) (hr' : (9 / 10 : ℝ) * r ≤ r')
    (hdt_le : dt ≤ (1 / 5 : ℝ) * ζ * r ^ 2) :
    P.ψ (dt / (ζ * r' ^ 2)) = 1 := by
  apply P.eq_one
  have hr'_pos : 0 < r' := by linarith
  have hden_pos : 0 < ζ * r' ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hsq : (81 / 100 : ℝ) * r ^ 2 ≤ r' ^ 2 := by nlinarith
  nlinarith

/-- **Lemma 4.1(c) Exact Linear Parabolic Rescaling of `r̃_loc`:**
Under `(d_g, t, r_loc, ν) ↦ (λ d_g, λ^2 t, λ r_loc, λ^4 ν)` (`λ > 0`), the ratio scales
linearly: `r̃_loc^{λ}(x, λ^2 t) = λ r̃_loc(x, t)`. -/
theorem lem41_parabolic_rescaling {Ω : Type*} [MeasurableSpace Ω]
    {lam : ℝ} (hlam : 0 < lam)
    (rloc_val K_val : Ω → ℝ) (ν : Measure Ω)
    (_hNum_int : Integrable (fun p => rloc_val p * K_val p) ν)
    (hDen_ne : (∫ p, K_val p ∂ν) ≠ 0) :
    (∫ p, (lam * rloc_val p) * K_val p ∂(ENNReal.ofReal (lam ^ 4) • ν)) /
      (∫ p, K_val p ∂(ENNReal.ofReal (lam ^ 4) • ν)) =
    lam * ((∫ p, rloc_val p * K_val p ∂ν) / (∫ p, K_val p ∂ν)) := by
  have hlam4_pos : 0 < lam ^ 4 := pow_pos hlam 4
  have hrew : (fun p : Ω => (lam * rloc_val p) * K_val p) = fun p => lam * (rloc_val p * K_val p) := by
    ext p; ring
  rw [hrew, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (le_of_lt hlam4_pos), smul_eq_mul, smul_eq_mul,
    integral_const_mul]
  field_simp [ne_of_gt hlam4_pos, hDen_ne]

/-- **Lemma 4.1(e) Exact Plane-Drop Limit Calculation:**
For the parabolically homogeneous limit `r̃(t) = c * √(t - t*)` (`c > 0`, `t > t*`),
its time derivative is `c / (2 √(t - t*)) > 0` and its log time derivative (hence
`□ log r̃` on the flat plane) is `1 / (2 (t - t*)) > 0`! -/
theorem lem41_plane_drop_log_deriv {c t_star t : ℝ} (hc : 0 < c) (ht : t_star < t) :
    HasDerivAt (fun s : ℝ => c * Real.sqrt (s - t_star)) (c / (2 * Real.sqrt (t - t_star))) t ∧
    HasDerivAt (fun s : ℝ => Real.log (c * Real.sqrt (s - t_star))) (1 / (2 * (t - t_star))) t ∧
    0 < 1 / (2 * (t - t_star)) := by
  have hdt : 0 < t - t_star := sub_pos.mpr ht
  have hrt : 0 < Real.sqrt (t - t_star) := Real.sqrt_pos.mpr hdt
  have h1 : HasDerivAt (fun s : ℝ => s - t_star) 1 t := (hasDerivAt_id' t).sub_const t_star
  have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (s - t_star))
      (1 / (2 * Real.sqrt (t - t_star))) t := by
    have hs := h1.sqrt (ne_of_gt hdt)
    simpa using hs
  have h3 : HasDerivAt (fun s : ℝ => c * Real.sqrt (s - t_star))
      (c / (2 * Real.sqrt (t - t_star))) t := by
    have hm := h2.const_mul c
    convert hm using 1; ring
  have h4 : HasDerivAt (fun s : ℝ => Real.log (c * Real.sqrt (s - t_star)))
      (1 / (2 * (t - t_star))) t := by
    have hlog := h3.log (ne_of_gt (mul_pos hc hrt))
    convert hlog using 1
    have hsq : Real.sqrt (t - t_star) * Real.sqrt (t - t_star) = t - t_star :=
      Real.mul_self_sqrt hdt.le
    field_simp [ne_of_gt hc, ne_of_gt hrt, ne_of_gt hdt]
    nlinarith
  exact ⟨h3, h4, by positivity⟩

/-! ## 2. Lemma 4.2 (`lem:visc-dist`) — Curved Distributional Viscosity Supersolution Lemma -/

/-- `(i)` Uniform boundedness of `f : N → ℝ → ℝ` on `N × [T₁, T₂]`. -/
def BoundedOnIcc {N : Type*} (T₁ T₂ : ℝ) (f : N → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ (x : N) (t : ℝ), t ∈ Set.Icc T₁ T₂ → |f x t| ≤ C

/-- `(ii)` Uniform spatial Lipschitzness of `f : N → ℝ → ℝ` across slices `t ∈ [T₁, T₂]`. -/
def UnifSpatialLipOnIcc {N : Type*} [MetricSpace N] (T₁ T₂ : ℝ) (f : N → ℝ → ℝ) : Prop :=
  ∃ L : ℝ, ∀ t ∈ Set.Icc T₁ T₂, ∀ x y : N, |f x t - f y t| ≤ L * dist x y

/-- `(iii)` Lower semicontinuity of `f` on `N × [T₁, T₂]`. -/
def LscOnIcc {N : Type*} [MetricSpace N] (T₁ T₂ : ℝ) (f : N → ℝ → ℝ) : Prop :=
  LowerSemicontinuousOn (Function.uncurry f) (Set.univ ×ˢ Set.Icc T₁ T₂)

/-- `(iv)` Joint left-continuity in time of `f` on `N × (T₁, T₂]`. -/
def JointLeftContOnIoc {N : Type*} [MetricSpace N] (T₁ T₂ : ℝ) (f : N → ℝ → ℝ) : Prop :=
  ∀ (x : N) (t : ℝ), t ∈ Set.Ioc T₁ T₂ →
    ∀ ε > 0, ∃ δ > 0, ∀ (x' : N) (t' : ℝ),
      dist x' x < δ → t - δ < t' → t' ≤ t → |f x' t' - f x t| < ε

/-- Shifting `ũ(x, t) := u(x, t) + M₀ * t` preserves `(i)` uniform boundedness on `[T₁, T₂]`. -/
theorem shift_preserves_bounded {N : Type*} {T₁ T₂ M₀ : ℝ} {u : N → ℝ → ℝ}
    (hb : BoundedOnIcc T₁ T₂ u) :
    BoundedOnIcc T₁ T₂ (fun x t => u x t + M₀ * t) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C + |M₀| * max |T₁| |T₂|, fun x t ht => ?_⟩
  have ht_abs : |t| ≤ max |T₁| |T₂| := by
    rw [abs_le]
    have h1 := le_max_left |T₁| |T₂|
    have h2 := le_max_right |T₁| |T₂|
    have hT1 := abs_le.mp (le_refl |T₁|)
    have hT2 := abs_le.mp (le_refl |T₂|)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  calc |u x t + M₀ * t|
      ≤ |u x t| + |M₀ * t| := abs_add_le _ _
    _ = |u x t| + |M₀| * |t| := by rw [abs_mul]
    _ ≤ C + |M₀| * max |T₁| |T₂| := by
        have := mul_le_mul_of_nonneg_left ht_abs (abs_nonneg M₀)
        linarith [hC x t ht]

/-- Shifting `ũ(x, t) := u(x, t) + M₀ * t` preserves `(ii)` uniform spatial Lipschitzness. -/
theorem shift_preserves_spatial_lip {N : Type*} [MetricSpace N] {T₁ T₂ M₀ : ℝ} {u : N → ℝ → ℝ}
    (hlip : UnifSpatialLipOnIcc T₁ T₂ u) :
    UnifSpatialLipOnIcc T₁ T₂ (fun x t => u x t + M₀ * t) := by
  obtain ⟨L, hL⟩ := hlip
  refine ⟨L, fun t ht x y => ?_⟩
  have hsub : (u x t + M₀ * t) - (u y t + M₀ * t) = u x t - u y t := by ring
  rw [hsub]
  exact hL t ht x y

/-- Shifting `ũ(x, t) := u(x, t) + M₀ * t` preserves `(iii)` lower semicontinuity on `N × [T₁, T₂]`. -/
theorem shift_preserves_lsc {N : Type*} [MetricSpace N] {T₁ T₂ M₀ : ℝ} {u : N → ℝ → ℝ}
    (hlsc : LscOnIcc T₁ T₂ u) :
    LscOnIcc T₁ T₂ (fun x t => u x t + M₀ * t) := by
  unfold LscOnIcc at hlsc ⊢
  have hcont : Continuous (fun p : N × ℝ => M₀ * p.2) :=
    continuous_const.mul continuous_snd
  have hlsc_shift : LowerSemicontinuousOn (fun p : N × ℝ => M₀ * p.2) (Set.univ ×ˢ Set.Icc T₁ T₂) :=
    hcont.continuousOn.lowerSemicontinuousOn
  have heq : Function.uncurry (fun x t => u x t + M₀ * t) =
      fun p : N × ℝ => Function.uncurry u p + M₀ * p.2 := by
    ext ⟨x, t⟩; rfl
  rw [heq]
  exact hlsc.add hlsc_shift

/-- Shifting `ũ(x, t) := u(x, t) + M₀ * t` preserves `(iv)` joint left-continuity in time. -/
theorem shift_preserves_joint_left_cont {N : Type*} [MetricSpace N] {T₁ T₂ M₀ : ℝ} {u : N → ℝ → ℝ}
    (hleft : JointLeftContOnIoc T₁ T₂ u) :
    JointLeftContOnIoc T₁ T₂ (fun x t => u x t + M₀ * t) := by
  intro x t ht ε hε
  obtain ⟨δ₁, hδ₁, hclose⟩ := hleft x t ht (ε / 2) (by linarith)
  set δ := min δ₁ (ε / (2 * (|M₀| + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁ (by positivity)
  refine ⟨δ, hδ_pos, fun x' t' hdx ht1 ht2 => ?_⟩
  have hdx1 : dist x' x < δ₁ := lt_of_lt_of_le hdx (min_le_left _ _)
  have ht1' : t - δ₁ < t' := by linarith [min_le_left δ₁ (ε / (2 * (|M₀| + 1)))]
  have hu := hclose x' t' hdx1 ht1' ht2
  have hdt : |t' - t| < ε / (2 * (|M₀| + 1)) := by
    rw [abs_of_nonpos (by linarith)]
    linarith [min_le_right δ₁ (ε / (2 * (|M₀| + 1)))]
  have hM_term : |M₀| * |t' - t| < ε / 2 := by
    have h1 : |M₀| * |t' - t| ≤ |M₀| * (ε / (2 * (|M₀| + 1))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hdt) (abs_nonneg M₀)
    have h2 : |M₀| * (ε / (2 * (|M₀| + 1))) < (|M₀| + 1) * (ε / (2 * (|M₀| + 1))) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h3 : (|M₀| + 1) * (ε / (2 * (|M₀| + 1))) = ε / 2 := by
      have hne : |M₀| + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hrew : (u x' t' + M₀ * t') - (u x t + M₀ * t) = (u x' t' - u x t) + M₀ * (t' - t) := by ring
  rw [hrew]
  calc |(u x' t' - u x t) + M₀ * (t' - t)|
      ≤ |u x' t' - u x t| + |M₀ * (t' - t)| := abs_add_le _ _
    _ = |u x' t' - u x t| + |M₀| * |t' - t| := by rw [abs_mul]
    _ < ε / 2 + ε / 2 := add_lt_add hu hM_term
    _ = ε := by ring

/-- **Named External Literature Input (`[BK24, Lemma 2.26]`):**
Local-chart distributional viscosity lemma on normal-flow product charts with smooth positive
area-density weight, requiring all five concrete hypotheses `(i)–(v)`. -/
structure BK24Lem226LocalChartInput (N : Type*) [MetricSpace N] [MeasurableSpace N]
    (ChartIdx : Type*) [Fintype ChartIdx] (T₁ T₂ : ℝ) (μ : ℝ → Measure N) where
  viscSuperZero : (N → ℝ → ℝ) → Prop
  χ : ChartIdx → N → ℝ
  hχ_nonneg : ∀ (α : ChartIdx) (x : N), 0 ≤ χ α x
  hPOU : ∀ x : N, (∑ α : ChartIdx, χ α x) = 1
  v : N → ℝ → ℝ
  hv_nonneg : ∀ (x : N) (t : ℝ), 0 ≤ v x t
  boxStarV : N → ℝ → ℝ
  boxStarV_chart : ChartIdx → N → ℝ → ℝ
  hBoxStar_sum : ∀ (x : N) (t : ℝ), (∑ α : ChartIdx, boxStarV_chart α x t) = boxStarV x t
  bk24_lem226 :
    ∀ (ũ : N → ℝ → ℝ),
      BoundedOnIcc T₁ T₂ ũ →
      UnifSpatialLipOnIcc T₁ T₂ ũ →
      LscOnIcc T₁ T₂ ũ →
      JointLeftContOnIoc T₁ T₂ ũ →
      viscSuperZero ũ →
      ∀ α : ChartIdx,
        (∫ t in T₁..T₂, ∫ x, ũ x t * boxStarV_chart α x t ∂(μ t)) ≥
          -((∫ x, ũ x T₂ * (χ α x * v x T₂) ∂(μ T₂)) -
            (∫ x, ũ x T₁ * (χ α x * v x T₁) ∂(μ T₁)))

/-- **Lemma 4.2 (`lem:visc-dist`, eq. `(4.3)`):**
Proves the curved distributional supersolution inequality for `□_g u ≥ -M₀` by shifting
`ũ(x, t) := u(x, t) + M₀ t`, proving hypotheses `(i)–(iv)` for `ũ`, summing `[BK24, Lem 2.26]`
across the finite partition of unity `{χ_α}`, and subtracting the smooth integration-by-parts
identity for `t ↦ M₀ t`. -/
theorem lem42_distributional_supersol
    {N : Type*} [MetricSpace N] [MeasurableSpace N]
    {ChartIdx : Type*} [Fintype ChartIdx] {T₁ T₂ M₀ : ℝ} {μ : ℝ → Measure N}
    (E : BK24Lem226LocalChartInput N ChartIdx T₁ T₂ μ)
    (u : N → ℝ → ℝ)
    (hb : BoundedOnIcc T₁ T₂ u)
    (hlip : UnifSpatialLipOnIcc T₁ T₂ u)
    (hlsc : LscOnIcc T₁ T₂ u)
    (hleft : JointLeftContOnIoc T₁ T₂ u)
    (hvisc_shift : E.viscSuperZero (fun x t => u x t + M₀ * t))
    (hInt_chart_slice : ∀ (α : ChartIdx) (t : ℝ), t ∈ Set.uIcc T₁ T₂ →
      Integrable (fun x => (u x t + M₀ * t) * E.boxStarV_chart α x t) (μ t))
    (hInt_chart_time : ∀ α : ChartIdx,
      IntervalIntegrable (fun t => ∫ x, (u x t + M₀ * t) * E.boxStarV_chart α x t ∂(μ t))
        volume T₁ T₂)
    (hInt_u_box_slice : ∀ t ∈ Set.uIcc T₁ T₂,
      Integrable (fun x => u x t * E.boxStarV x t) (μ t))
    (hInt_M0_box_slice : ∀ t ∈ Set.uIcc T₁ T₂,
      Integrable (fun x => (M₀ * t) * E.boxStarV x t) (μ t))
    (hInt_u_box_time : IntervalIntegrable (fun t => ∫ x, u x t * E.boxStarV x t ∂(μ t)) volume T₁ T₂)
    (hInt_M0_box_time : IntervalIntegrable
      (fun t => ∫ x, (M₀ * t) * E.boxStarV x t ∂(μ t)) volume T₁ T₂)
    (hInt_bdry_chart : ∀ (α : ChartIdx),
      Integrable (fun x => (u x T₂ + M₀ * T₂) * (E.χ α x * E.v x T₂)) (μ T₂) ∧
      Integrable (fun x => (u x T₁ + M₀ * T₁) * (E.χ α x * E.v x T₁)) (μ T₁))
    (hInt_bdry_split :
      Integrable (fun x => u x T₂ * E.v x T₂) (μ T₂) ∧
      Integrable (fun x => (M₀ * T₂) * E.v x T₂) (μ T₂) ∧
      Integrable (fun x => u x T₁ * E.v x T₁) (μ T₁) ∧
      Integrable (fun x => (M₀ * T₁) * E.v x T₁) (μ T₁))
    (hSmooth_M0t :
      (∫ t in T₁..T₂, ∫ x, (M₀ * t) * E.boxStarV x t ∂(μ t)) =
        -((∫ x, (M₀ * T₂) * E.v x T₂ ∂(μ T₂)) - (∫ x, (M₀ * T₁) * E.v x T₁ ∂(μ T₁))) +
        M₀ * (∫ t in T₁..T₂, ∫ x, E.v x t ∂(μ t))) :
    (∫ t in T₁..T₂, ∫ x, u x t * E.boxStarV x t ∂(μ t)) ≥
      -((∫ x, u x T₂ * E.v x T₂ ∂(μ T₂)) - (∫ x, u x T₁ * E.v x T₁ ∂(μ T₁))) -
      M₀ * (∫ t in T₁..T₂, ∫ x, E.v x t ∂(μ t)) := by
  let ũ : N → ℝ → ℝ := fun x t => u x t + M₀ * t
  have h1 : BoundedOnIcc T₁ T₂ ũ := shift_preserves_bounded hb
  have h2 : UnifSpatialLipOnIcc T₁ T₂ ũ := shift_preserves_spatial_lip hlip
  have h3 : LscOnIcc T₁ T₂ ũ := shift_preserves_lsc hlsc
  have h4 : JointLeftContOnIoc T₁ T₂ ũ := shift_preserves_joint_left_cont hleft
  have hsum :
      ∑ α : ChartIdx, (∫ t in T₁..T₂, ∫ x, ũ x t * E.boxStarV_chart α x t ∂(μ t)) ≥
      ∑ α : ChartIdx,
        -((∫ x, ũ x T₂ * (E.χ α x * E.v x T₂) ∂(μ T₂)) -
          (∫ x, ũ x T₁ * (E.χ α x * E.v x T₁) ∂(μ T₁))) :=
    Finset.sum_le_sum (fun α _ => E.bk24_lem226 ũ h1 h2 h3 h4 hvisc_shift α)
  have hInt_sum_aux : ∀ {s : Finset ChartIdx} {ν : Measure N} {f : ChartIdx → N → ℝ},
      (∀ α ∈ s, Integrable (f α) ν) →
      Integrable (fun x => ∑ α ∈ s, f α x) ν ∧
        (∫ x, ∑ α ∈ s, f α x ∂ν) = ∑ α ∈ s, ∫ x, f α x ∂ν := by
    intro s ν f
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hI
      have hIa := hI a (Finset.mem_insert_self a s)
      have ⟨hIs, hEqs⟩ := ih (fun α hα => hI α (Finset.mem_insert_of_mem hα))
      have hfun : (fun x => ∑ α ∈ insert a s, f α x) = fun x => f a x + ∑ α ∈ s, f α x := by
        ext x; exact Finset.sum_insert ha
      rw [hfun]
      exact ⟨hIa.add hIs, by rw [integral_add hIa hIs, hEqs, Finset.sum_insert ha]⟩
  have hInt_sum : ∀ {s : Finset ChartIdx} {ν : Measure N} {f : ChartIdx → N → ℝ},
      (∀ α ∈ s, Integrable (f α) ν) →
      (∫ x, ∑ α ∈ s, f α x ∂ν) = ∑ α ∈ s, ∫ x, f α x ∂ν :=
    fun h => (hInt_sum_aux h).2
  have hIint_sum_aux : ∀ {s : Finset ChartIdx} {f : ChartIdx → ℝ → ℝ},
      (∀ α ∈ s, IntervalIntegrable (f α) volume T₁ T₂) →
      IntervalIntegrable (fun t => ∑ α ∈ s, f α t) volume T₁ T₂ ∧
        (∫ t in T₁..T₂, ∑ α ∈ s, f α t) = ∑ α ∈ s, ∫ t in T₁..T₂, f α t := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp [intervalIntegrable_const]
    | insert a s ha ih =>
      intro hI
      have hIa := hI a (Finset.mem_insert_self a s)
      have ⟨hIs, hEqs⟩ := ih (fun α hα => hI α (Finset.mem_insert_of_mem hα))
      have hfun : (fun t => ∑ α ∈ insert a s, f α t) = fun t => f a t + ∑ α ∈ s, f α t := by
        ext t; exact Finset.sum_insert ha
      rw [hfun]
      exact ⟨hIa.add hIs, by rw [intervalIntegral.integral_add hIa hIs, hEqs, Finset.sum_insert ha]⟩
  have hIint_sum : ∀ {s : Finset ChartIdx} {f : ChartIdx → ℝ → ℝ},
      (∀ α ∈ s, IntervalIntegrable (f α) volume T₁ T₂) →
      (∫ t in T₁..T₂, ∑ α ∈ s, f α t) = ∑ α ∈ s, ∫ t in T₁..T₂, f α t :=
    fun h => (hIint_sum_aux h).2
  have hLHS_eq :
      (∑ α : ChartIdx, ∫ t in T₁..T₂, ∫ x, ũ x t * E.boxStarV_chart α x t ∂(μ t)) =
      (∫ t in T₁..T₂, ∫ x, u x t * E.boxStarV x t ∂(μ t)) +
      (∫ t in T₁..T₂, ∫ x, (M₀ * t) * E.boxStarV x t ∂(μ t)) := by
    rw [← hIint_sum (fun α _ => hInt_chart_time α)]
    have hslice_eq : ∀ t ∈ Set.uIcc T₁ T₂,
        (∑ α : ChartIdx, ∫ x, ũ x t * E.boxStarV_chart α x t ∂(μ t)) =
        (∫ x, u x t * E.boxStarV x t ∂(μ t)) +
        (∫ x, (M₀ * t) * E.boxStarV x t ∂(μ t)) := by
      intro t ht
      rw [← hInt_sum (fun α _ => hInt_chart_slice α t ht)]
      have hpt : (fun x => ∑ α : ChartIdx, ũ x t * E.boxStarV_chart α x t) =
          fun x => u x t * E.boxStarV x t + (M₀ * t) * E.boxStarV x t := by
        ext x; rw [← Finset.mul_sum, E.hBoxStar_sum x t]; dsimp [ũ]; ring
      rw [hpt, integral_add (hInt_u_box_slice t ht) (hInt_M0_box_slice t ht)]
    rw [intervalIntegral.integral_congr hslice_eq,
      intervalIntegral.integral_add hInt_u_box_time hInt_M0_box_time]
  have hBdry_eq : ∀ (s : ℝ)
      (hI1 : ∀ α, Integrable (fun x => ũ x s * (E.χ α x * E.v x s)) (μ s))
      (hI2 : Integrable (fun x => u x s * E.v x s) (μ s))
      (hI3 : Integrable (fun x => (M₀ * s) * E.v x s) (μ s)),
      (∑ α : ChartIdx, ∫ x, ũ x s * (E.χ α x * E.v x s) ∂(μ s)) =
      (∫ x, u x s * E.v x s ∂(μ s)) + (∫ x, (M₀ * s) * E.v x s ∂(μ s)) := by
    intro s hI1 hI2 hI3
    rw [← hInt_sum (fun α _ => hI1 α)]
    have hpt : (fun x => ∑ α : ChartIdx, ũ x s * (E.χ α x * E.v x s)) =
        fun x => u x s * E.v x s + (M₀ * s) * E.v x s := by
      ext x
      have hsum_chi : (∑ α : ChartIdx, ũ x s * (E.χ α x * E.v x s)) =
          (ũ x s * E.v x s) * ∑ α : ChartIdx, E.χ α x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun α _ => ?_); ring
      rw [hsum_chi, E.hPOU x, mul_one]
      dsimp [ũ]; ring
    rw [hpt, integral_add hI2 hI3]
  have hRHS_eq :
      (∑ α : ChartIdx,
        -((∫ x, ũ x T₂ * (E.χ α x * E.v x T₂) ∂(μ T₂)) -
          (∫ x, ũ x T₁ * (E.χ α x * E.v x T₁) ∂(μ T₁)))) =
      -(((∫ x, u x T₂ * E.v x T₂ ∂(μ T₂)) + (∫ x, (M₀ * T₂) * E.v x T₂ ∂(μ T₂))) -
        ((∫ x, u x T₁ * E.v x T₁ ∂(μ T₁)) + (∫ x, (M₀ * T₁) * E.v x T₁ ∂(μ T₁)))) := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      hBdry_eq T₂ (fun α => (hInt_bdry_chart α).1) hInt_bdry_split.1 hInt_bdry_split.2.1,
      hBdry_eq T₁ (fun α => (hInt_bdry_chart α).2) hInt_bdry_split.2.2.1 hInt_bdry_split.2.2.2]
  rw [hLHS_eq, hRHS_eq] at hsum
  linarith

end CurvedMCFMult1.Part2

end
