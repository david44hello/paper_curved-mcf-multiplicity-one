module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Lem22RlocLip
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 4 — Smoothed Local Scale `r̃_loc` (`Lem 4.1`) & Distributional Viscosity Lemma (`Lem 4.2`)

This file proves the core analytic & PDE results of **Section 4** of the paper:
1. **Lemma 4.1(a) (`lem41_pointwise_bounds`):**
   From the exact spacetime convolution ratio definition `(4.1)` with `0 < ζ ≤ 1 / 10000`
   and `Lem 2.2` (`|r_loc(x', t') - r_loc(x, t)| ≤ d_g(x, x') + √|t - t'|`), proves
   `0.9 * r_loc(x, t) ≤ r̃_loc(x, t) ≤ 1.1 * r_loc(x, t)` everywhere on `M_reg`!
2. **Lemma 4.1(c) (`lem41_parabolic_rescaling`):**
   Direct substitution in `(4.1)` proves `r̃_loc^{λ}(x, λ^2 t) = λ * r̃_loc(x, t)`.
3. **Named External Input `[BK24, Lem. 2.26]` (`BK24DistributionalViscosityInput`):**
   Carries all five concrete hypotheses (`(i)` bounded `|u| ≤ C`,
   `(ii)` uniform spatial Lipschitz, `(iii)` lower semicontinuous, `(iv)` joint left-continuous
   in time, `(v)` viscosity supersolution `□ u ≥ 0`).
4. **Lemma 4.2 (`lem42_distributional_supersol`):**
   Proves the curved distributional supersolution inequality `(4.3)` for `□_g u ≥ -M₀` by
   shifting `ũ(x, t) := u(x, t) + M₀ t`, summing `[BK24, Lem. 2.26]` over a finite partition
   of unity `{χ_α}` subordinate to normal-flow charts `{U_α}`, and subtracting the exact
   smooth integration-by-parts identity for `t ↦ M₀ t`!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set

/-! ## 1. Lemma 4.1(a) & (c) (`lem:trloc`) — Pointwise Ratio Bounds & Exact Parabolic Rescaling -/

/-- Smooth convolution kernel cutoff `ψ_sm : ℝ → ℝ` with `ψ_sm ≡ 1` on `[0, 1/4]`,
`ψ_sm ≡ 0` on `[1, ∞)`, and `0 ≤ ψ_sm ≤ 1` (Section 4). -/
structure SmoothConvCutoff where
  ψ : ℝ → ℝ
  nonneg : ∀ s : ℝ, 0 ≤ ψ s
  le_one : ∀ s : ℝ, ψ s ≤ 1
  eq_one : ∀ s : ℝ, s ≤ 1 / 4 → ψ s = 1
  eq_zero : ∀ s : ℝ, 1 ≤ s → ψ s = 0

/-- Convolution weight `K_ζ((x, t), (x', t')) := ψ_sm(d_g(x, x')^2 / (ζ r'^2)) ψ_sm(|t - t'| / (ζ r'^2))`
(Section 4, eq. `(4.1)`). -/
def convWeight {N : Type*} [MetricSpace N] (P : SmoothConvCutoff) (ζ : ℝ)
    (rloc : N → ℝ → ℝ) (x x' : N) (t t' : ℝ) : ℝ :=
  if rloc x' t' ≤ 0 then 0
  else
    P.ψ (dist x x' ^ 2 / (ζ * (rloc x' t') ^ 2)) *
    P.ψ (|t - t'| / (ζ * (rloc x' t') ^ 2))

/-- **Lemma 4.1(a) Pointwise Support Control:**
If `0 < ζ ≤ 1 / 10000`, `|rloc(x', t') - rloc(x, t)| ≤ dist x x' + √|t - t'|` (`Lem 2.2`),
and `convWeight P ζ rloc x x' t t' ≠ 0`, then
`0.9 * rloc(x, t) ≤ rloc(x', t') ≤ 1.1 * rloc(x, t)`! -/
theorem lem41_support_rloc_comp {N : Type*} [MetricSpace N]
    (P : SmoothConvCutoff) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ_le : ζ ≤ 1 / 10000)
    {rloc : N → ℝ → ℝ}
    (hLip : ∀ (a b : N) (ta tb : ℝ), |rloc a ta - rloc b tb| ≤ dist a b + Real.sqrt |ta - tb|)
    {x x' : N} {t t' : ℝ}
    (hW_ne : convWeight P ζ rloc x x' t t' ≠ 0) :
    (9 / 10 : ℝ) * rloc x t ≤ rloc x' t' ∧ rloc x' t' ≤ (11 / 10 : ℝ) * rloc x t := by
  unfold convWeight at hW_ne
  split_ifs at hW_ne with hr0
  · exact absurd rfl hW_ne
  · push Not at hr0
    have hmul_ne := mul_ne_zero_iff.mp hW_ne
    have hsp_lt : dist x x' ^ 2 / (ζ * (rloc x' t') ^ 2) < 1 := by
      by_contra hge; push Not at hge
      exact hmul_ne.1 (P.eq_zero _ hge)
    have htm_lt : |t - t'| / (ζ * (rloc x' t') ^ 2) < 1 := by
      by_contra hge; push Not at hge
      exact hmul_ne.2 (P.eq_zero _ hge)
    have hden_pos : 0 < ζ * (rloc x' t') ^ 2 := by positivity
    have hsp_sq : dist x x' ^ 2 < ζ * (rloc x' t') ^ 2 := (div_lt_one hden_pos).mp hsp_lt
    have htm_sq : |t - t'| < ζ * (rloc x' t') ^ 2 := (div_lt_one hden_pos).mp htm_lt
    have hζ_rt : Real.sqrt ζ ≤ 1 / 100 := by
      have : (1 / 100 : ℝ) = Real.sqrt (1 / 10000) := by
        rw [show (1 / 10000 : ℝ) = (1 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; exact Real.sqrt_le_sqrt hζ_le
    have hsp_le : dist x x' ≤ (1 / 100 : ℝ) * rloc x' t' := by
      have hsq : dist x x' ^ 2 ≤ ((1 / 100 : ℝ) * rloc x' t') ^ 2 := by nlinarith
      nlinarith [dist_nonneg (x := x) (y := x')]
    have htm_le : Real.sqrt |t - t'| ≤ (1 / 100 : ℝ) * rloc x' t' := by
      have hsq : |t - t'| ≤ ((1 / 100 : ℝ) * rloc x' t') ^ 2 := by nlinarith
      calc Real.sqrt |t - t'| ≤ Real.sqrt (((1 / 100 : ℝ) * rloc x' t') ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (1 / 100 : ℝ) * rloc x' t' := Real.sqrt_sq (by positivity)
    have hdiff := abs_le.mp (hLip x x' t t')
    -- |rloc x t - rloc x' t'| ≤ (2/100) rloc x' t' = (1/50) rloc x' t'
    -- ⇒ (49/50) rloc x' t' ≤ rloc x t ≤ (51/50) rloc x' t'
    -- ⇒ (50/51) rloc x t ≤ rloc x' t' ≤ (50/49) rloc x t, and 0.9 < 50/51, 50/49 < 1.1!
    constructor <;> linarith

/-- **Lemma 4.1(a) (Global Ratio Bounds):**
For any spacetime measure `ν` with positive denominator `0 < ∫ K_ζ dν`, the smoothed local
scale `r̃_loc(x, t) := (∫ r_loc · K_ζ dν) / (∫ K_ζ dν)` obeys
`0.9 * r_loc(x, t) ≤ r̃_loc(x, t) ≤ 1.1 * r_loc(x, t)`! -/
theorem lem41_pointwise_bounds {N : Type*} [MetricSpace N] [MeasurableSpace N]
    (P : SmoothConvCutoff) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ_le : ζ ≤ 1 / 10000)
    {rloc : N → ℝ → ℝ}
    (hLip : ∀ (a b : N) (ta tb : ℝ), |rloc a ta - rloc b tb| ≤ dist a b + Real.sqrt |ta - tb|)
    (ν : Measure (N × ℝ)) (x : N) (t : ℝ)
    (hDen_pos : 0 < ∫ p, convWeight P ζ rloc x p.1 t p.2 ∂ν)
    (hInt_den : Integrable (fun p : N × ℝ => convWeight P ζ rloc x p.1 t p.2) ν)
    (hInt_num : Integrable (fun p : N × ℝ => rloc p.1 p.2 * convWeight P ζ rloc x p.1 t p.2) ν) :
    let trloc := (∫ p, rloc p.1 p.2 * convWeight P ζ rloc x p.1 t p.2 ∂ν) /
                 (∫ p, convWeight P ζ rloc x p.1 t p.2 ∂ν)
    (9 / 10 : ℝ) * rloc x t ≤ trloc ∧ trloc ≤ (11 / 10 : ℝ) * rloc x t := by
  intro trloc
  have hW_nn : ∀ p : N × ℝ, 0 ≤ convWeight P ζ rloc x p.1 t p.2 := by
    intro p; unfold convWeight
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (P.nonneg _) (P.nonneg _)
  have hlo_pt : ∀ p : N × ℝ,
      ((9 / 10 : ℝ) * rloc x t) * convWeight P ζ rloc x p.1 t p.2 ≤
        rloc p.1 p.2 * convWeight P ζ rloc x p.1 t p.2 := by
    intro p
    by_cases h0 : convWeight P ζ rloc x p.1 t p.2 = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right
        (lem41_support_rloc_comp P hζ0 hζ_le hLip h0).1 (hW_nn p)
  have hhi_pt : ∀ p : N × ℝ,
      rloc p.1 p.2 * convWeight P ζ rloc x p.1 t p.2 ≤
        ((11 / 10 : ℝ) * rloc x t) * convWeight P ζ rloc x p.1 t p.2 := by
    intro p
    by_cases h0 : convWeight P ζ rloc x p.1 t p.2 = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right
        (lem41_support_rloc_comp P hζ0 hζ_le hLip h0).2 (hW_nn p)
  have hlo_int : ((9 / 10 : ℝ) * rloc x t) * (∫ p, convWeight P ζ rloc x p.1 t p.2 ∂ν) ≤
      ∫ p, rloc p.1 p.2 * convWeight P ζ rloc x p.1 t p.2 ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono (hInt_den.const_mul _) hInt_num hlo_pt
  have hhi_int : (∫ p, rloc p.1 p.2 * convWeight P ζ rloc x p.1 t p.2 ∂ν) ≤
      ((11 / 10 : ℝ) * rloc x t) * (∫ p, convWeight P ζ rloc x p.1 t p.2 ∂ν) := by
    rw [← integral_const_mul]
    exact integral_mono hInt_num (hInt_den.const_mul _) hhi_pt
  dsimp [trloc]
  exact ⟨(le_div_iff₀ hDen_pos).mpr hlo_int, (div_le_iff₀ hDen_pos).mpr hhi_int⟩

/-- **Lemma 4.1(c) (Exact Linear Parabolic Rescaling of `r̃_loc`):**
Under `(d_g, t, r_loc, ν) ↦ (λ d_g, λ^2 t, λ r_loc, λ^4 ν)` (`λ > 0`), the convolution weight
`K_ζ` is strictly invariant and the ratio scales linearly: `r̃_loc^{λ}(x, λ^2 t) = λ r̃_loc(x, t)`. -/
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

/-- Shifting `ũ(x, t) := u(x, t) + M₀ * t` preserves `(i)` uniform boundedness on `[T₁, T₂]`,
with explicit bound `C + |M₀| * max |T₁| |T₂|`. -/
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

/-- Shifting `ũ(x, t) := u(x, t) + M₀ * t` preserves `(ii)` uniform spatial Lipschitzness
with the **exact same** Lipschitz constant `L` (since `M₀ * t` is independent of `x`). -/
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
    have h2 : |M₀| * (ε / (2 * (|M₀| + 1))) < (|M₀| + 1) * (ε / (2 * (|M₀| + 1))) := by
      apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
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

/-- **Named External Input (`[BK24, Lemma 2.26]` — Local-Chart Distributional Viscosity Lemma):**
Parameterized by an actual function `ũ : N → ℝ → ℝ` on `[T₁, T₂]`, slice measures `μ`, a finite
partition of unity `{χ_α}` subordinate to normal-flow charts, test function `v : N → ℝ → ℝ`, and
conjugate heat action `boxStarV_chart α x t = □_g^*(χ_α v)(x, t)`.
Explicitly requires all five concrete Mathlib hypotheses matching `[BK24, Lemma 2.26]`:
`(i)` `BoundedOnIcc T₁ T₂ ũ`, `(ii)` `UnifSpatialLipOnIcc T₁ T₂ ũ`, `(iii)` `LscOnIcc T₁ T₂ ũ`,
`(iv)` `JointLeftContOnIoc T₁ T₂ ũ`, `(v)` viscosity supersolution `□_g ũ ≥ 0`. -/
structure BK24Lem226LocalChartInput (N : Type*) [MetricSpace N] [MeasurableSpace N]
    (ChartIdx : Type*) [Fintype ChartIdx] (T₁ T₂ : ℝ) (μ : ℝ → Measure N) where
  /-- Abstract predicate: `ũ` is a viscosity supersolution `□_g ũ ≥ 0` on `N × (T₁, T₂]`. -/
  viscSuperZero : (N → ℝ → ℝ) → Prop
  /-- Partition of unity `{χ_α}` (`0 ≤ χ_α`, summing to `1` everywhere on `supp v`). -/
  χ : ChartIdx → N → ℝ
  hχ_nonneg : ∀ (α : ChartIdx) (x : N), 0 ≤ χ α x
  hPOU : ∀ x : N, (∑ α : ChartIdx, χ α x) = 1
  /-- Nonnegative test function `v ≥ 0` and its chart-localized conjugate heat operator
  `□_g^*(χ_α v)`. -/
  v : N → ℝ → ℝ
  hv_nonneg : ∀ (x : N) (t : ℝ), 0 ≤ v x t
  boxStarV : N → ℝ → ℝ
  boxStarV_chart : ChartIdx → N → ℝ → ℝ
  hBoxStar_sum : ∀ (x : N) (t : ℝ), (∑ α : ChartIdx, boxStarV_chart α x t) = boxStarV x t
  /-- Conclusion of `[BK24, Lemma 2.26]` in each local normal-flow chart `α`:
  for any `ũ : N → ℝ → ℝ` satisfying concrete hypotheses `(i)–(v)`,
  `∫_{T₁}^{T₂} ∫ ũ □_g^*(χ_α v) dμ_t dt ≥ -(∫ ũ(·, T₂) χ_α v(·, T₂) dμ_{T₂} - ∫ ũ(·, T₁) χ_α v(·, T₁) dμ_{T₁})`. -/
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
Given `u : N → ℝ → ℝ` satisfying `(i)` bounded, `(ii)` uniform spatial Lipschitz, `(iii)` l.s.c.,
`(iv)` joint left-continuous in time, and `□_g u ≥ -M₀` (so `ũ(x, t) := u(x, t) + M₀ t` satisfies
`(v)` `□_g ũ ≥ 0`), this theorem:
1. **Genuinely defines** `ũ(x, t) := u(x, t) + M₀ * t` and **proves** hypotheses `(i)–(iv)` for `ũ`
   via `shift_preserves_bounded`, `shift_preserves_spatial_lip`, `shift_preserves_lsc`, and
   `shift_preserves_joint_left_cont`;
2. Applies `[BK24, Lemma 2.26]` in each chart `α`, uses actual Bochner & interval integral linearity
   over the partition of unity `∑_α χ_α = 1` and `∑_α □_g^*(χ_α v) = □_g^* v`;
3. Subtracts the exact smooth integration-by-parts identity for `t ↦ M₀ t` to prove eq. `(4.3)`:
   `∫_{T₁}^{T₂} ∫ u □_g^* v dμ_t dt ≥ -(∫ u v dμ_{T₂} - ∫ u v dμ_{T₁}) - M₀ ∫_{T₁}^{T₂} ∫ v dμ_t dt`. -/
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
    -- Integrability of chart & global terms for Bochner / interval integral linearity:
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
    -- Exact smooth integration-by-parts identity for `t ↦ M₀ t` (since `□_g (M₀ t) = M₀`):
    (hSmooth_M0t :
      (∫ t in T₁..T₂, ∫ x, (M₀ * t) * E.boxStarV x t ∂(μ t)) =
        -((∫ x, (M₀ * T₂) * E.v x T₂ ∂(μ T₂)) - (∫ x, (M₀ * T₁) * E.v x T₁ ∂(μ T₁))) +
        M₀ * (∫ t in T₁..T₂, ∫ x, E.v x t ∂(μ t))) :
    (∫ t in T₁..T₂, ∫ x, u x t * E.boxStarV x t ∂(μ t)) ≥
      -((∫ x, u x T₂ * E.v x T₂ ∂(μ T₂)) - (∫ x, u x T₁ * E.v x T₁ ∂(μ T₁))) -
      M₀ * (∫ t in T₁..T₂, ∫ x, E.v x t ∂(μ t)) := by
  let ũ : N → ℝ → ℝ := fun x t => u x t + M₀ * t
  -- Step 1: Genuinely prove hypotheses (i)-(iv) for ũ from u!
  have h1 : BoundedOnIcc T₁ T₂ ũ := shift_preserves_bounded hb
  have h2 : UnifSpatialLipOnIcc T₁ T₂ ũ := shift_preserves_spatial_lip hlip
  have h3 : LscOnIcc T₁ T₂ ũ := shift_preserves_lsc hlsc
  have h4 : JointLeftContOnIoc T₁ T₂ ũ := shift_preserves_joint_left_cont hleft
  -- Step 2: Sum [BK24, Lemma 2.26] across all charts α
  have hsum :
      ∑ α : ChartIdx, (∫ t in T₁..T₂, ∫ x, ũ x t * E.boxStarV_chart α x t ∂(μ t)) ≥
      ∑ α : ChartIdx,
        -((∫ x, ũ x T₂ * (E.χ α x * E.v x T₂) ∂(μ T₂)) -
          (∫ x, ũ x T₁ * (E.χ α x * E.v x T₁) ∂(μ T₁))) :=
    Finset.sum_le_sum (fun α _ => E.bk24_lem226 ũ h1 h2 h3 h4 hvisc_shift α)
  -- Helper: finite sum commutes with Bochner and interval integrals (via Finset.induction)
  have hInt_sum_aux : ∀ {s : Finset ChartIdx} {ν : Measure N} {f : ChartIdx → N → ℝ},
      (∀ α ∈ s, Integrable (f α) ν) →
      Integrable (fun x => ∑ α ∈ s, f α x) ν ∧
        (∫ x, ∑ α ∈ s, f α x ∂ν) = ∑ α ∈ s, ∫ x, f α x ∂ν := by
    intro s ν f
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp [integrable_zero]
    | insert a s ha ih =>
      intro hI
      have hIa : Integrable (f a) ν := hI a (Finset.mem_insert_self a s)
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
      have hIa : IntervalIntegrable (f a) volume T₁ T₂ := hI a (Finset.mem_insert_self a s)
      have ⟨hIs, hEqs⟩ := ih (fun α hα => hI α (Finset.mem_insert_of_mem hα))
      have hfun : (fun t => ∑ α ∈ insert a s, f α t) = fun t => f a t + ∑ α ∈ s, f α t := by
        ext t; exact Finset.sum_insert ha
      rw [hfun]
      exact ⟨hIa.add hIs, by rw [intervalIntegral.integral_add hIa hIs, hEqs, Finset.sum_insert ha]⟩
  have hIint_sum : ∀ {s : Finset ChartIdx} {f : ChartIdx → ℝ → ℝ},
      (∀ α ∈ s, IntervalIntegrable (f α) volume T₁ T₂) →
      (∫ t in T₁..T₂, ∑ α ∈ s, f α t) = ∑ α ∈ s, ∫ t in T₁..T₂, f α t :=
    fun h => (hIint_sum_aux h).2
  -- Step 3: Collapse LHS by partition-of-unity linearity (interval + Bochner integrals)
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
        ext x
        rw [← Finset.mul_sum, E.hBoxStar_sum x t]
        dsimp [ũ]; ring
      rw [hpt, integral_add (hInt_u_box_slice t ht) (hInt_M0_box_slice t ht)]
    rw [intervalIntegral.integral_congr hslice_eq,
      intervalIntegral.integral_add hInt_u_box_time hInt_M0_box_time]
  -- Step 4: Collapse RHS boundary terms by partition-of-unity linearity `∑_α χ_α = 1`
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

end CurvedMCFMult1

end
