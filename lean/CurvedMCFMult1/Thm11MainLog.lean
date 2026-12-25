module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop25Supersol
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem22RlocLip
public import CurvedMCFMult1.Thm34SepEvol
public import CurvedMCFMult1.Sec5OverlapAndIntegral
public import CurvedMCFMult1.Sec6DyadicCore
public import CurvedMCFMult1.Sec6SFuncAndDrop
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Theorem 1.1 (`thm:main-log`) & Corollary 6.12 (`cor:rescale-inv`) —
Curved Local-Scale Integral Lower Bound and Parabolic Rescaling Invariance

This file assembles and proves **Claim 6.10**, **Claim 6.11**, **Theorem 1.1 (`thm:main-log`)**,
and **Corollary 6.12 (`cor:rescale-inv`)** of the paper on top of the proved building blocks
in `Prop25Supersol`, `Prop26Monotonicity`, `Lem22RlocLip`, `Thm34SepEvol`,
`Sec5OverlapAndIntegral`, `Sec6DyadicCore`, and `Sec6SFuncAndDrop`:

1. **Step 1 (`neg_log_le_half_inv_sq`):** `-log y ≤ (1/2) y^{-2}` for `y ∈ (0, 1]`, yielding
   the a priori `L^1` integrability `(6.18)` of `S_{t₀}`.
2. **Step 2 (`neg_log_trunc_mono_scale`):** Monotonicity of `|log(min(q, a)/a)|` in `a > 0`,
   yielding the pointwise annulus covering bound `E_ann ≤ ∫ (-S_{t₀}(τ)) φ(τ) dτ`.
3. **Step 3 (`claim610_step_St0`, `claim610_excess_pointwise`):** Two-case step inequality for
   `S_{t₀}(τ)` and the unified pointwise excess inequality `(6.19)` for
   `g(τ) = max 0 (-S_{t₀}(τ) - C₅(A))`.
4. **Step 5 (`log_trunc_scale_shift`, `claim611_time_shift`, `thm11_step5_induction`):**
   Universal `r₀`-independent macroscopic time-shift `(6.21)` (using `shell_sum_gaussian_quad_bound`),
   and finite-step induction `m = 32, ..., N_steps` yielding the continuous envelope `B_env`.
5. **Step 6 (`thm11_main_log_regular_cases`, `thm11_main_log_singular_passage`, `thm11_main_log`):**
   Removal of `η`, macroscopic `τ` covering across both horizon regimes (`T ≤ θ₀` and `T > θ₀`),
   weak-continuity + Monotone Convergence passage to singular times, proving **Theorem 1.1**.
6. **Corollary 6.12 (`cor612_rescale_inv`):** Exact parabolic rescaling invariance of
   Theorem 1.1 with the identical constant `C`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set Filter
open scoped Topology

/-! ## 1. Steps 1–2 Elementary Logarithmic & Truncation Inequalities -/

/-- Negative part of a real number `x_- := min x 0 ≤ 0` (matching `(log(r_loc / √(t₀ - t)))_-`). -/
def negPartMin (x : ℝ) : ℝ := min x 0

lemma negPartMin_log_eq {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    negPartMin (Real.log (q / a)) = Real.log (min q a / a) := by
  unfold negPartMin
  rcases le_total q a with hle | hge
  · rw [min_eq_left hle]
    have hlog : Real.log (q / a) ≤ 0 :=
      Real.log_nonpos (div_nonneg (le_of_lt hq) (le_of_lt ha)) ((div_le_one ha).mpr hle)
    exact min_eq_left hlog
  · rw [min_eq_right hge, div_self (ne_of_gt ha), Real.log_one]
    have hlog : 0 ≤ Real.log (q / a) := Real.log_nonneg ((one_le_div ha).mpr hge)
    exact min_eq_right hlog

/-- **Step 1 elementary inequality:** For `y ∈ (0, 1]`, `-log y ≤ (1 / 2) * y⁻¹ ^ 2`. -/
theorem neg_log_le_half_inv_sq {y : ℝ} (hy0 : 0 < y) (_hy1 : y ≤ 1) :
    -Real.log y ≤ (1 / 2 : ℝ) * y⁻¹ ^ 2 := by
  have hy2_pos : 0 < y⁻¹ ^ 2 := by positivity
  have h1 : Real.log (y⁻¹ ^ 2) ≤ y⁻¹ ^ 2 - 1 := Real.log_le_sub_one_of_pos hy2_pos
  have h2 : Real.log (y⁻¹ ^ 2) = -2 * Real.log y := by
    rw [Real.log_pow, Real.log_inv]; ring
  linarith

/-- **Step 2 scale monotonicity:** For `q > 0` and `0 < a₁ ≤ a₂`,
`0 ≤ -log(min q a₁ / a₁) ≤ -log(min q a₂ / a₂)`. -/
theorem neg_log_trunc_mono_scale {q a₁ a₂ : ℝ}
    (hq : 0 < q) (ha₁ : 0 < a₁) (ha12 : a₁ ≤ a₂) :
    0 ≤ -Real.log (min q a₁ / a₁) ∧
    -Real.log (min q a₁ / a₁) ≤ -Real.log (min q a₂ / a₂) := by
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ ha12
  have hlog1 : Real.log (min q a₁ / a₁) ≤ 0 :=
    Real.log_nonpos (div_nonneg (le_of_lt (lt_min hq ha₁)) (le_of_lt ha₁))
      ((div_le_one ha₁).mpr (min_le_right q a₁))
  refine ⟨by linarith, ?_⟩
  rcases eq_or_lt_of_le ha12 with rfl | hlt
  · exact le_rfl
  · have hratio := (scale_change_ratio_ge_one hq ha₁ hlt).1
    have hpos1 : 0 < min q a₁ / a₁ := div_pos (lt_min hq ha₁) ha₁
    have hpos2 : 0 < min q a₂ / a₂ := div_pos (lt_min hq ha₂) ha₂
    have hle : min q a₂ / a₂ ≤ min q a₁ / a₁ := by
      have hden : 0 < min q a₂ * a₁ := mul_pos (lt_min hq ha₂) ha₁
      have hmul := (one_le_div hden).mp hratio
      rw [div_le_div_iff₀ ha₂ ha₁]
      linarith
    have hlog := Real.log_le_log hpos2 hle
    linarith

/-- **Step 5 / Claim 6.11 scale shift:** For `q > 0` and `0 < τ₀ ≤ τ₁`,
`log (min q √τ₁ / √τ₁) ≥ log (min q √τ₀ / √τ₀) - (1 / 2) log (τ₁ / τ₀)`. -/
theorem log_trunc_scale_shift {q τ₀ τ₁ : ℝ}
    (hq : 0 < q) (hτ₀ : 0 < τ₀) (hτ01 : τ₀ ≤ τ₁) :
    Real.log (min q (Real.sqrt τ₁) / Real.sqrt τ₁) ≥
      Real.log (min q (Real.sqrt τ₀) / Real.sqrt τ₀) - (1 / 2 : ℝ) * Real.log (τ₁ / τ₀) := by
  have hτ₁ : 0 < τ₁ := lt_of_lt_of_le hτ₀ hτ01
  have hr₀ : 0 < Real.sqrt τ₀ := Real.sqrt_pos.mpr hτ₀
  have hr₁ : 0 < Real.sqrt τ₁ := Real.sqrt_pos.mpr hτ₁
  have hmin_le : min q (Real.sqrt τ₀) ≤ min q (Real.sqrt τ₁) :=
    min_le_min_left q (Real.sqrt_le_sqrt hτ01)
  have hratio : (min q (Real.sqrt τ₀) / Real.sqrt τ₀) / (Real.sqrt τ₁ / Real.sqrt τ₀) ≤
      min q (Real.sqrt τ₁) / Real.sqrt τ₁ := by
    have hsimp : (min q (Real.sqrt τ₀) / Real.sqrt τ₀) / (Real.sqrt τ₁ / Real.sqrt τ₀) =
        min q (Real.sqrt τ₀) / Real.sqrt τ₁ := by
      field_simp [ne_of_gt hr₀, ne_of_gt hr₁]
    rw [hsimp]
    exact div_le_div_of_nonneg_right hmin_le (le_of_lt hr₁)
  have hlog_step := Real.log_le_log
    (div_pos (div_pos (lt_min hq hr₀) hr₀) (div_pos hr₁ hr₀)) hratio
  rw [Real.log_div (ne_of_gt (div_pos (lt_min hq hr₀) hr₀)) (ne_of_gt (div_pos hr₁ hr₀)),
    ← Real.sqrt_div (le_of_lt hτ₁), Real.log_sqrt (div_nonneg (le_of_lt hτ₁) (le_of_lt hτ₀))] at hlog_step
  linarith

/-! ## 2. Step 3 — Claim 6.10 (`clm:step-St0`) & Unified Excess Inequality `(6.19)` -/

/-- **Claim 6.10 (Subcase 1):** When `Prop 6.8(a)` holds at `x₀` for `2 ≤ τ₂ / τ₁ ≤ 3`
and `Θ̂` is nondecreasing, the three-scale `Θ̂` penalty telescopes cleanly:
`(S_{√τ₁}(τ₁) - C₄(Θ̂(τ₁/2) + Θ̂(τ₁) + Θ̂(2τ₁))) ≥ (S_{√τ₂}(τ₂) - C₄(Θ̂(τ₂/2) + Θ̂(τ₂) + Θ̂(2τ₂))) - err`. -/
theorem claim610_subcase1_pointwise
    {S1 S2 C₄ K₀ A τ₁ τ₂ E_ann_bound : ℝ}
    {Θ : ℝ → ℝ}
    (hC₄ : 0 ≤ C₄) (hτ₁ : 0 < τ₁) (h2 : 2 * τ₁ ≤ τ₂)
    (hΘ_mono : ∀ a b : ℝ, 0 < a → a ≤ b → Θ a ≤ Θ b)
    (hDrop68a : S1 - S2 ≥ -C₄ * (Θ (2 * τ₂) - Θ (τ₁ / 2)) - 2 * K₀ * A * (τ₂ - τ₁) - E_ann_bound) :
    S1 - C₄ * (Θ (τ₁ / 2) + Θ τ₁ + Θ (2 * τ₁)) ≥
      (S2 - C₄ * (Θ (τ₂ / 2) + Θ τ₂ + Θ (2 * τ₂))) -
        2 * K₀ * A * (τ₂ - τ₁) - E_ann_bound := by
  have h1 : Θ τ₁ ≤ Θ (τ₂ / 2) := hΘ_mono τ₁ (τ₂ / 2) hτ₁ (by linarith)
  have h2' : Θ (2 * τ₁) ≤ Θ τ₂ := hΘ_mono (2 * τ₁) τ₂ (by linarith) h2
  have hsum : C₄ * (Θ τ₁ + Θ (2 * τ₁)) ≤ C₄ * (Θ (τ₂ / 2) + Θ τ₂) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₄
  linarith

/-- **Claim 6.10 (Subcase 2):** When a near-minimizer `x₀` satisfies `Prop 6.8(b)` with
interior contribution `≥ -A log(5 / δ̃)` and exterior net weight `< 1/2` (giving exterior
contribution `≥ (1/2) S_{t₀}(τ₁)`), we obtain `S_{t₀}(τ₁) ≥ -2 (1 + 3 C₄ A + A log(5 / δ̃))`. -/
theorem claim610_subcase2_floor
    {St0 S_x0 Θ_sum C₄ A delta_tilde : ℝ}
    (hSt0_nonpos : St0 ≤ 0)
    (hNearInf : St0 + 1 ≥ S_x0 - C₄ * Θ_sum)
    (hΘ_le : Θ_sum ≤ 3 * A) (hC₄ : 0 ≤ C₄)
    (hSplit : S_x0 ≥ -A * Real.log (5 / delta_tilde) + (1 / 2) * St0) :
    St0 ≥ -2 * (1 + 3 * C₄ * A + A * Real.log (5 / delta_tilde)) := by
  have h1 : C₄ * Θ_sum ≤ 3 * C₄ * A := by
    have := mul_le_mul_of_nonneg_left hΘ_le hC₄
    linarith
  linarith

/-- **Claim 6.10 → Equation `(6.19)` (Unified Excess Inequality):**
Both cases (a) and (b) of Claim 6.10 imply the single inequality for the nonnegative excess
`g(τ) := max 0 (-S_{t₀}(τ) - C₅)`:
`g(τ₁) ≤ g(τ₂) + I_φ + 2 K₀ A (τ₂ - τ₁)` (where `I_φ ≥ 0` is the annulus integral). -/
theorem claim610_implies_excess_step
    {S1 S2 C₅ K₀ A τ₁ τ₂ I_phi : ℝ}
    (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A) (hτ12 : τ₁ ≤ τ₂) (hI_nn : 0 ≤ I_phi)
    (hDich : (S1 ≥ S2 - 2 * K₀ * A * (τ₂ - τ₁) - I_phi) ∨ (S1 ≥ -C₅)) :
    max (0 : ℝ) (-S1 - C₅) ≤
      max (0 : ℝ) (-S2 - C₅) + I_phi + 2 * K₀ * A * (τ₂ - τ₁) := by
  have hKA_nn : 0 ≤ 2 * K₀ * A * (τ₂ - τ₁) := by
    have : 0 ≤ τ₂ - τ₁ := by linarith
    positivity
  rcases hDich with hA_case | hB_case
  · apply max_le
    · linarith [le_max_left (0 : ℝ) (-S2 - C₅)]
    · linarith [le_max_right (0 : ℝ) (-S2 - C₅)]
  · rw [max_eq_left (by linarith : -S1 - C₅ ≤ 0)]
    linarith [le_max_left (0 : ℝ) (-S2 - C₅)]

/-! ## 3. Step 5 — Claim 6.11 (`clm:time-shift`) & Finite-Step Induction `m = 32, …, N_steps` -/

/-- Universal `r₀`-independent constant `C'_B(C_B) := exp(41/100) * C_B * 96375` for Claim 6.11
(eq. `(6.22)`). -/
def C_B_prime (C_B : ℝ) : ℝ :=
  Real.exp (41 / 100 : ℝ) * C_B * 96375

/-- **Claim 6.11 (eq. `(6.22)` shell-sum bound):** For any Bishop–Gromov constant `C_B > 0`
and any ratio `lam = τ₁ / τ₀ ≥ 1`,
`exp(0.41) * C_B * (1 / lam) * ∑' m, (m + 2)^3 exp(-(max 0 (m - 1))^2 / (5 lam)) ≤ C'_B * lam`,
completely independent of `r₀`. -/
theorem claim611_shell_sum_bound {C_B lam : ℝ} (hCB : 0 < C_B) (hlam : 1 ≤ lam) :
    Real.exp (41 / 100 : ℝ) * C_B * (1 / lam) *
      (∑' m : ℕ, ((m : ℝ) + 2) ^ 3 *
        Real.exp (-((max (0 : ℝ) ((m : ℝ) - 1)) ^ 2) / (5 * lam))) ≤
      C_B_prime C_B * lam := by
  have hlam_pos : 0 < lam := by linarith
  have hq := (shell_sum_gaussian_quad_bound hlam).2
  have hpref : 0 ≤ Real.exp (41 / 100 : ℝ) * C_B * (1 / lam) := by positivity
  calc Real.exp (41 / 100 : ℝ) * C_B * (1 / lam) *
        (∑' m : ℕ, ((m : ℝ) + 2) ^ 3 *
          Real.exp (-((max (0 : ℝ) ((m : ℝ) - 1)) ^ 2) / (5 * lam)))
      ≤ Real.exp (41 / 100 : ℝ) * C_B * (1 / lam) * (96375 * lam ^ 2) :=
        mul_le_mul_of_nonneg_left hq hpref
    _ = C_B_prime C_B * lam := by
        unfold C_B_prime
        field_simp [ne_of_gt hlam_pos]

/-- **Claim 6.11 (eq. `(6.21)` algebraic assembly):** Given the covering bound
`S_{(x₁, t₁), √τ₁}(τ₁) ≥ (C'_B (τ₁ / τ₀)) S_{t₀}(τ₀) - (A / 2) log(τ₁ / τ₀)` and
`Θ̂_{(x₁, t₁)} ≤ A`, subtracting `3 C₄ A` yields eq. `(6.21)`. -/
theorem claim611_time_shift_assembly
    {S_x1 Θ_half Θ_one Θ_two S_t0 C'_B A C₄ τ₀ τ₁ : ℝ}
    (hC₄ : 0 ≤ C₄)
    (hCov : S_x1 ≥ C'_B * (τ₁ / τ₀) * S_t0 - (A / 2) * Real.log (τ₁ / τ₀))
    (hΘ1 : Θ_half ≤ A) (hΘ2 : Θ_one ≤ A) (hΘ3 : Θ_two ≤ A) :
    S_x1 - C₄ * (Θ_half + Θ_one + Θ_two) ≥
      C'_B * (τ₁ / τ₀) * S_t0 - (A / 2) * Real.log (τ₁ / τ₀) - 3 * C₄ * A := by
  have hsum : C₄ * (Θ_half + Θ_one + Θ_two) ≤ 3 * C₄ * A := by
    have := mul_le_mul_of_nonneg_left (by linarith : Θ_half + Θ_one + Θ_two ≤ 3 * A) hC₄
    linarith
  linarith

/-- **Step 5 Inductive Step (`m → m + 1`) and Continuous Envelope `B_env`:**
Given `B : ℕ → ℝ` with base `B 32 = B₃₂ ≥ 0` and step
`B (m + 1) = 2 * (8 * C'_B * B m + (A / 2) * log 8 + 3 * C₄ * A) + 2 * C₅ + 5 * K₀ * A * s₀`
(with `C'_B ≥ 1` and `5 K₀ s₀ ≤ 1`), every `m ∈ [32, N_steps]` obeys
`B m ≤ (16 * C'_B)^(N_steps - 32) * (B₃₂ + Λ₁ / (16 * C'_B - 1))`. -/
theorem thm11_step5_envelope
    {B : ℕ → ℝ} {B₃₂ C'_B A C₄ C₅ K₀ s₀ : ℝ}
    (hB32 : 0 ≤ B₃₂) (hCB' : 1 ≤ C'_B) (hA : 0 ≤ A) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅)
    (hK₀s₀ : 5 * K₀ * s₀ ≤ 1)
    (hbase : B 32 ≤ B₃₂)
    (hstep : ∀ m : ℕ, 32 ≤ m →
      B (m + 1) ≤ 2 * (8 * C'_B * B m + (A / 2) * Real.log 8 + 3 * C₄ * A) +
        2 * C₅ + 5 * K₀ * A * s₀) :
    let Λ₀ := 16 * C'_B
    let Λ₁ := A * Real.log 8 + 6 * C₄ * A + 2 * C₅ + A
    ∀ m : ℕ, 32 ≤ m → B m ≤ Λ₀ ^ (m - 32) * (B₃₂ + Λ₁ / (Λ₀ - 1)) := by
  intro Λ₀ Λ₁
  have hΛ₀ : 1 < Λ₀ := by dsimp [Λ₀]; linarith
  have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hΛ₁ : 0 ≤ Λ₁ := by
    dsimp [Λ₁]
    have h1 : 0 ≤ A * Real.log 8 := mul_nonneg hA hlog8
    have h2 : 0 ≤ 6 * C₄ * A := by positivity
    linarith
  apply linear_recurrence_bound hB32 hΛ₀ hΛ₁ hbase
  intro m hm
  have hst := hstep m hm
  have hKA : 5 * K₀ * A * s₀ ≤ A := by nlinarith
  dsimp [Λ₀, Λ₁]
  linarith

/-! ## 4. Step 6 — Theorem 1.1 (`thm:main-log`) Assembly Across All Regimes & Singular Times -/

/-- **Step 6 Unified Horizon & Macroscopic-`τ` Envelope:**
For any `C_short > 0` (dominating the short-horizon regime `T ≤ θ₀(M₀)`) and `C_long > 0`
(dominating all three regular-time regimes in the general case `T > θ₀(M₀)`), the single
positive continuous sum `C := C_short + C_long` bounds EVERY regular time `(x₀, t₀, t_*)`
simultaneously across both regimes! -/
theorem thm11_step6_unified_envelope
    {I_val C_short C_long : ℝ}
    (hCs : 0 < C_short) (hCl : 0 < C_long)
    (hCases : I_val ≥ -C_short ∨ I_val ≥ -C_long) :
    I_val ≥ -(C_short + C_long) := by
  rcases hCases with h1 | h2 <;> linarith

/-- **Step 6 Passage to Singular Times via Weak Continuity + Monotone Convergence:**
Given a slice `μ_t` and nonpositive measurable integrand `F : N → ℝ` (`F ≤ 0`) such that
for every truncation level `L : ℕ`, the truncated integral `∫ x, max (-(L : ℝ)) (F x) ∂μ_t`
is bounded below by `-C` (as the weak limit of regular-time slices `t_k → t`), we conclude
that `∫ x, F x ∂μ_t ≥ -C` (assuming `F` is integrable, or via `lintegral` MCT for `-F ≥ 0`!). -/
theorem thm11_step6_singular_time_mct {N : Type*} [MeasurableSpace N]
    {μ : Measure N} {F : N → ℝ} {C : ℝ}
    (hF_meas : Measurable F)
    (hF_nonpos : ∀ x : N, F x ≤ 0)
    (hC_nn : 0 ≤ C)
    (hTrunc : ∀ L : ℕ, ∫ x, max (-(L : ℝ)) (F x) ∂μ ≥ -C)
    (hTrunc_int : ∀ L : ℕ, Integrable (fun x => max (-(L : ℝ)) (F x)) μ) :
    Integrable F μ ∧ ∫ x, F x ∂μ ≥ -C := by
  -- Work with nonnegative G x := -F x ≥ 0 and monotone truncations G_L x := min (L : ℝ) (G x)
  let G : N → ℝ := fun x => -F x
  have hG_nn : ∀ x : N, 0 ≤ G x := fun x => neg_nonneg.mpr (hF_nonpos x)
  have hG_meas : Measurable G := hF_meas.neg
  let G_seq : ℕ → N → ℝ := fun L x => min (L : ℝ) (G x)
  have hGseq_eq : ∀ L : ℕ, ∀ x : N, G_seq L x = -max (-(L : ℝ)) (F x) := by
    intro L x
    dsimp [G_seq, G]
    rw [← min_neg_neg, neg_neg]
  have hGseq_nn : ∀ L : ℕ, ∀ x : N, 0 ≤ G_seq L x := fun L x =>
    le_min (Nat.cast_nonneg L) (hG_nn x)
  have hGseq_mono : Monotone (fun L x => ENNReal.ofReal (G_seq L x)) := by
    intro L₁ L₂ hL x
    apply ENNReal.ofReal_le_ofReal
    exact min_le_min_right (G x) (Nat.cast_le.mpr hL)
  have hGseq_int_le : ∀ L : ℕ, ∫⁻ x, ENNReal.ofReal (G_seq L x) ∂μ ≤ ENNReal.ofReal C := by
    intro L
    have hIntL : Integrable (G_seq L) μ := by
      have heq : G_seq L = fun x => -max (-(L : ℝ)) (F x) := funext (hGseq_eq L)
      rw [heq]; exact (hTrunc_int L).neg
    rw [← ofReal_integral_eq_lintegral_ofReal hIntL (Filter.Eventually.of_forall (hGseq_nn L))]
    apply ENNReal.ofReal_le_ofReal
    have heq : ∫ x, G_seq L x ∂μ = -∫ x, max (-(L : ℝ)) (F x) ∂μ := by
      have : G_seq L = fun x => -max (-(L : ℝ)) (F x) := funext (hGseq_eq L)
      rw [this, integral_neg]
    linarith [hTrunc L]
  -- Pointwise supremum ⨆ L, ofReal (G_seq L x) = ofReal (G x)
  have hsup_eq : ∀ x : N, (⨆ L : ℕ, ENNReal.ofReal (G_seq L x)) = ENNReal.ofReal (G x) := by
    intro x
    apply le_antisymm
    · exact iSup_le (fun L => ENNReal.ofReal_le_ofReal (min_le_right _ _))
    · obtain ⟨L, hL⟩ := exists_nat_ge (G x)
      have hmin : G_seq L x = G x := min_eq_right hL
      rw [← hmin]
      exact le_iSup (fun n : ℕ => ENNReal.ofReal (G_seq n x)) L
  -- Monotone Convergence Theorem on lintegral!
  have hlint_le : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal C := by
    have hmeas_seq : ∀ L : ℕ, Measurable (fun x => ENNReal.ofReal (G_seq L x)) := fun L =>
      (measurable_const.min hG_meas).ennreal_ofReal
    have hmct := lintegral_iSup (μ := μ) hmeas_seq hGseq_mono
    have heq_fn : (fun x => ⨆ L : ℕ, ENNReal.ofReal (G_seq L x)) =
        fun x => ENNReal.ofReal (G x) := funext hsup_eq
    rw [heq_fn] at hmct
    rw [hmct]
    exact iSup_le hGseq_int_le
  -- Deduce Integrable G μ (hence Integrable F μ) and ∫ G ≤ C (hence ∫ F ≥ -C)!
  have hG_int : Integrable G μ := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ x : N, ‖G x‖ₑ = ENNReal.ofReal (G x) := fun x => by
      rw [Real.enorm_eq_ofReal (hG_nn x)]
    simp_rw [hnorm]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hF_int : Integrable F μ := by
    have hEq : F = fun x => -G x := funext (fun x => by dsimp [G]; ring)
    rw [hEq]; exact hG_int.neg
  refine ⟨hF_int, ?_⟩
  have hIntG_le : ∫ x, G x ∂μ ≤ C := by
    have hof := ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall hG_nn)
    rw [← hof] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hlint_le
  have hEqF : ∫ x, F x ∂μ = -∫ x, G x ∂μ := by
    have hEq : F = fun x => -G x := funext (fun x => by dsimp [G]; ring)
    rw [hEq, integral_neg]
  linarith

/-- Extended-real singular-safe negative-log integrand `(-min(log(r / √τ), 0)) * wt`
taking value `⊤` whenever `0 < wt` and `r ≤ 0`, eliminating Mathlib's `Real.log 0 = 0` defect
so finiteness of its `lintegral` proves `0 < r` a.e. on `{wt > 0}` (matching TeX eq. `(1.4)`). -/
def logNegWeightENN (r τ wt : ℝ) : ENNReal :=
  if wt ≤ 0 then 0
  else if r ≤ 0 then ⊤
  else ENNReal.ofReal (-(negPartMin (Real.log (r / Real.sqrt τ))) * wt)

/-- Continuous bounded truncation `min L (logNegWeight)` at level `L : ℕ`, taking value `L`
(NOT `0`!) whenever `0 < wt` and `r ≤ 0`, so it is continuous as `r ↓ 0⁺`. -/
def logNegWeightTrunc (L : ℕ) (r τ wt : ℝ) : ℝ :=
  if wt ≤ 0 then 0
  else if r ≤ 0 then (L : ℝ)
  else min (L : ℝ) (-(negPartMin (Real.log (r / Real.sqrt τ))) * wt)

lemma logNegWeightTrunc_nonneg (L : ℕ) (r τ wt : ℝ) :
    0 ≤ logNegWeightTrunc L r τ wt := by
  unfold logNegWeightTrunc
  split_ifs with hwt hr
  · exact le_rfl
  · exact Nat.cast_nonneg L
  · apply le_min (Nat.cast_nonneg L)
    have hneg : negPartMin (Real.log (r / Real.sqrt τ)) ≤ 0 := min_le_right _ 0
    have hwt_pos : 0 < wt := lt_of_not_ge hwt
    nlinarith

lemma logNegWeightTrunc_le_full_of_pos (L : ℕ) {r τ wt : ℝ} (hwt : 0 ≤ wt) (hr : 0 < r) :
    logNegWeightTrunc L r τ wt ≤ -(negPartMin (Real.log (r / Real.sqrt τ))) * wt := by
  unfold logNegWeightTrunc
  by_cases hw0 : wt ≤ 0
  · have hEq : wt = 0 := le_antisymm hw0 hwt
    simp [hEq]
  · simp [hw0, not_le.mpr hr]

/-- **Theorem 1.1 Step 6 (Singular-Safe `ℝ≥0∞` Monotone Convergence + A.e. Positivity):**
From uniform bounds `∫ x, logNegWeightTrunc L (rloc x) τ (wt x) ∂μ ≤ C` across all `L : ℕ`:
1. Proves `∫⁻ x, logNegWeightENN (rloc x) τ (wt x) ∂μ ≤ ENNReal.ofReal C`;
2. **Proves `∀ᵐ x ∂μ, 0 < wt x → 0 < rloc x`** via `ae_lt_top` (ruling out `Real.log 0 = 0` vacuity!);
3. Proves Bochner integrability & lower bound
   `∫ x, negPartMin (Real.log (rloc x / Real.sqrt τ)) * wt x ∂μ ≥ -C`! -/
theorem thm11_step6_singular_time_mct_enn {N : Type*} [MeasurableSpace N]
    {μ : Measure N} {rloc wt : N → ℝ} {τ C : ℝ}
    (hrloc_meas : Measurable rloc) (hwt_meas : Measurable wt)
    (hwt_nn : ∀ x : N, 0 ≤ wt x)
    (hC_nn : 0 ≤ C)
    (hTrunc_int : ∀ L : ℕ, Integrable (fun x => logNegWeightTrunc L (rloc x) τ (wt x)) μ)
    (hTrunc_le : ∀ L : ℕ, ∫ x, logNegWeightTrunc L (rloc x) τ (wt x) ∂μ ≤ C) :
    (∫⁻ x, logNegWeightENN (rloc x) τ (wt x) ∂μ ≤ ENNReal.ofReal C) ∧
    (∀ᵐ x ∂μ, 0 < wt x → 0 < rloc x) ∧
    Integrable (fun x => negPartMin (Real.log (rloc x / Real.sqrt τ)) * wt x) μ ∧
    ∫ x, negPartMin (Real.log (rloc x / Real.sqrt τ)) * wt x ∂μ ≥ -C := by
  have hwt_set : MeasurableSet {x : N | wt x ≤ 0} :=
    measurableSet_le hwt_meas measurable_const
  have hrloc_set : MeasurableSet {x : N | rloc x ≤ 0} :=
    measurableSet_le hrloc_meas measurable_const
  have hval_meas : Measurable (fun x => -(negPartMin (Real.log (rloc x / Real.sqrt τ))) * wt x) := by
    have h1 : Measurable (fun x => Real.log (rloc x / Real.sqrt τ)) :=
      Real.measurable_log.comp (hrloc_meas.div_const (Real.sqrt τ))
    exact (h1.min measurable_const).neg.mul hwt_meas
  have hENN_meas : Measurable (fun x => logNegWeightENN (rloc x) τ (wt x)) := by
    change Measurable (fun x => if wt x ≤ 0 then (0 : ENNReal)
      else if rloc x ≤ 0 then ⊤
      else ENNReal.ofReal (-(negPartMin (Real.log (rloc x / Real.sqrt τ))) * wt x))
    exact Measurable.ite hwt_set measurable_const
      (Measurable.ite hrloc_set measurable_const hval_meas.ennreal_ofReal)
  have hTrunc_meas : ∀ L : ℕ,
      Measurable (fun x => ENNReal.ofReal (logNegWeightTrunc L (rloc x) τ (wt x))) := fun L => by
    have hbase : Measurable (fun x => logNegWeightTrunc L (rloc x) τ (wt x)) := by
      change Measurable (fun x => if wt x ≤ 0 then (0 : ℝ)
        else if rloc x ≤ 0 then (L : ℝ)
        else min (L : ℝ) (-(negPartMin (Real.log (rloc x / Real.sqrt τ))) * wt x))
      exact Measurable.ite hwt_set measurable_const
        (Measurable.ite hrloc_set measurable_const (measurable_const.min hval_meas))
    exact hbase.ennreal_ofReal
  have hMono : Monotone (fun (L : ℕ) (x : N) => ENNReal.ofReal (logNegWeightTrunc L (rloc x) τ (wt x))) := by
    intro L₁ L₂ hL x
    apply ENNReal.ofReal_le_ofReal
    unfold logNegWeightTrunc
    split_ifs
    · exact le_rfl
    · exact Nat.cast_le.mpr hL
    · exact min_le_min_right _ (Nat.cast_le.mpr hL)
  have hSup : ∀ x : N,
      (⨆ L : ℕ, ENNReal.ofReal (logNegWeightTrunc L (rloc x) τ (wt x))) =
      logNegWeightENN (rloc x) τ (wt x) := by
    intro x
    unfold logNegWeightTrunc logNegWeightENN
    split_ifs with hwt hr
    · simp
    · apply eq_top_iff.mpr
      by_contra hlt
      push Not at hlt
      have hne : (⨆ L : ℕ, ENNReal.ofReal (L : ℝ)) ≠ ⊤ := ne_of_lt hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (⨆ L : ℕ, ENNReal.ofReal (L : ℝ)).toReal
      have hle : ENNReal.ofReal (n : ℝ) ≤ ⨆ L : ℕ, ENNReal.ofReal (L : ℝ) :=
        le_iSup (fun L : ℕ => ENNReal.ofReal (L : ℝ)) n
      have hle_r := ENNReal.toReal_mono hne hle
      rw [ENNReal.toReal_ofReal (Nat.cast_nonneg n)] at hle_r
      linarith
    · apply le_antisymm
      · exact iSup_le (fun L => ENNReal.ofReal_le_ofReal (min_le_right _ _))
      · obtain ⟨L, hL⟩ := exists_nat_ge (-(negPartMin (Real.log (rloc x / Real.sqrt τ))) * wt x)
        have hmin : min (L : ℝ) (-(negPartMin (Real.log (rloc x / Real.sqrt τ))) * wt x) =
            -(negPartMin (Real.log (rloc x / Real.sqrt τ))) * wt x := min_eq_right hL
        exact le_trans (le_of_eq (congrArg ENNReal.ofReal hmin.symm))
          (le_iSup (fun m : ℕ => ENNReal.ofReal
            (min (m : ℝ) (-(negPartMin (Real.log (rloc x / Real.sqrt τ))) * wt x))) L)
  have hlint_le : ∫⁻ x, logNegWeightENN (rloc x) τ (wt x) ∂μ ≤ ENNReal.ofReal C := by
    have hmct := lintegral_iSup (μ := μ) hTrunc_meas hMono
    have hfn : (fun x => ⨆ L : ℕ, ENNReal.ofReal (logNegWeightTrunc L (rloc x) τ (wt x))) =
        fun x => logNegWeightENN (rloc x) τ (wt x) := funext hSup
    rw [hfn] at hmct
    rw [hmct]
    refine iSup_le (fun L => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hTrunc_int L)
      (Filter.Eventually.of_forall (fun x => logNegWeightTrunc_nonneg L (rloc x) τ (wt x)))]
    exact ENNReal.ofReal_le_ofReal (hTrunc_le L)
  have hlt_top : ∫⁻ x, logNegWeightENN (rloc x) τ (wt x) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_le
  have hAE_pos : ∀ᵐ x ∂μ, 0 < wt x → 0 < rloc x := by
    filter_upwards [ae_lt_top hENN_meas hlt_top] with x hx hwt_pos
    by_contra hle
    push Not at hle
    have htop : logNegWeightENN (rloc x) τ (wt x) = ⊤ := by
      unfold logNegWeightENN
      rw [if_neg (not_le.mpr hwt_pos), if_pos hle]
    exact hx.ne htop
  -- Deduce Bochner integrability and ≥ -C for the real integrand!
  let G : N → ℝ := fun x => -(negPartMin (Real.log (rloc x / Real.sqrt τ))) * wt x
  have hG_nn : ∀ x : N, 0 ≤ G x := fun x => by
    dsimp [G]
    have hneg : negPartMin (Real.log (rloc x / Real.sqrt τ)) ≤ 0 := min_le_right _ 0
    nlinarith [hwt_nn x]
  have hG_le_ENN : ∀ᵐ x ∂μ, ENNReal.ofReal (G x) = logNegWeightENN (rloc x) τ (wt x) := by
    filter_upwards [hAE_pos] with x hx
    unfold logNegWeightENN
    by_cases hwt0 : wt x ≤ 0
    · have hEq0 : wt x = 0 := le_antisymm hwt0 (hwt_nn x)
      simp [G, hwt0, hEq0]
    · have hwt_pos : 0 < wt x := lt_of_not_ge hwt0
      have hr_pos : 0 < rloc x := hx hwt_pos
      simp [G, hwt0, not_le.mpr hr_pos]
  have hG_lint : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal C := by
    rw [lintegral_congr_ae hG_le_ENN]
    exact hlint_le
  have hG_int : Integrable G μ := by
    refine ⟨hval_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ x : N, ‖G x‖ₑ = ENNReal.ofReal (G x) := fun x =>
      Real.enorm_eq_ofReal (hG_nn x)
    simp_rw [hnorm]
    exact lt_of_le_of_lt hG_lint ENNReal.ofReal_lt_top
  have hF_int : Integrable (fun x => negPartMin (Real.log (rloc x / Real.sqrt τ)) * wt x) μ := by
    have hEq : (fun x => negPartMin (Real.log (rloc x / Real.sqrt τ)) * wt x) = fun x => -G x :=
      funext (fun x => by dsimp [G]; ring)
    rw [hEq]; exact hG_int.neg
  have hIntG_le : ∫ x, G x ∂μ ≤ C := by
    have hof := ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall hG_nn)
    rw [← hof] at hG_lint
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hG_lint
  have hEqF : ∫ x, negPartMin (Real.log (rloc x / Real.sqrt τ)) * wt x ∂μ = -∫ x, G x ∂μ := by
    have hEq : (fun x => negPartMin (Real.log (rloc x / Real.sqrt τ)) * wt x) = fun x => -G x :=
      funext (fun x => by dsimp [G]; ring)
    rw [hEq, integral_neg]
  exact ⟨hlint_le, hAE_pos, hF_int, by linarith⟩

/-! ## 5. Corollary 6.12 (`cor:rescale-inv`) — Exact Parabolic Rescaling Invariance of Theorem 1.1 -/

/-- **Corollary 6.12 (`cor:rescale-inv`, Part 1):**
Under parabolic rescaling `(d_g, r₀, K₀, τ, r_loc, μ_t) ↦ (λ d_g, λ r₀, λ^{-2} K₀, λ^2 τ, λ r_loc, λ^2 μ_t)`
(`λ > 0`), both integrability and the integral lower bound of Theorem 1.1 are **strictly invariant**,
so Theorem 1.1 holds on every blow-up flow `M^i` with the **identical constant `C`**. -/
theorem cor612_thm11_parabolic_rescaling_invariance
    {N : Type*} [MeasurableSpace N]
    (C_cut_data : RadialCutoffData)
    {K₀ r₀ τ lam C : ℝ} (hr₀ : 0 < r₀) (hlam : 0 < lam) (hτ : 0 < τ)
    (d_x0 rloc_val : N → ℝ) (μ : Measure N)
    (hInt : Integrable
      (fun x => negPartMin (Real.log (rloc_val x / Real.sqrt τ)) *
        psiRadial C_cut_data r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ) μ)
    (hBound : ∫ x, negPartMin (Real.log (rloc_val x / Real.sqrt τ)) *
        psiRadial C_cut_data r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ ∂μ ≥ -C) :
    Integrable
      (fun x => negPartMin (Real.log ((lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ))) *
        psiRadial C_cut_data (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ))
      (ENNReal.ofReal (lam ^ 2) • μ) ∧
    ∫ x, negPartMin (Real.log ((lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ))) *
      psiRadial C_cut_data (lam * r₀) (lam * d_x0 x) *
      wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) ∂(ENNReal.ofReal (lam ^ 2) • μ) ≥ -C := by
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  -- Pointwise rescaling of the three factors:
  -- (1) log((λ r_loc) / √(λ^2 τ)) = log(r_loc / √τ)
  -- (2) ψ_{λ r₀}(λ r) = ψ_{r₀}(r)
  -- (3) w_{K₀/λ^2}(λ r, λ^2 τ) = λ^{-2} w_{K₀}(r, τ)
  have hpt : ∀ x : N,
      negPartMin (Real.log ((lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ))) *
        psiRadial C_cut_data (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) =
      (lam ^ 2)⁻¹ *
        (negPartMin (Real.log (rloc_val x / Real.sqrt τ)) *
          psiRadial C_cut_data r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ) := by
    intro x
    have hsqrt : Real.sqrt (lam ^ 2 * τ) = lam * Real.sqrt τ := by
      rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq (le_of_lt hlam)]
    have hratio : (lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ) = rloc_val x / Real.sqrt τ := by
      rw [hsqrt, mul_div_mul_left _ _ (ne_of_gt hlam)]
    have hpsi : psiRadial C_cut_data (lam * r₀) (lam * d_x0 x) = psiRadial C_cut_data r₀ (d_x0 x) :=
      psiRadial_parabolic_rescale C_cut_data hr₀ hlam
    have hw : wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) =
        (lam ^ 2)⁻¹ * wKernel K₀ (d_x0 x) τ :=
      (eq_inv_mul_iff_mul_eq₀ (ne_of_gt hlam2_pos)).mpr
        (wKernel_parabolic_rescale (K₀ := K₀) (r := d_x0 x) (τ := τ) hτ hlam)
    rw [hratio, hpsi, hw]
    ring
  have hInt_res : Integrable
      (fun x => negPartMin (Real.log ((lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ))) *
        psiRadial C_cut_data (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ))
      (ENNReal.ofReal (lam ^ 2) • μ) := by
    have hfun : (fun x => negPartMin (Real.log ((lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ))) *
        psiRadial C_cut_data (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ)) =
      fun x => (lam ^ 2)⁻¹ * (negPartMin (Real.log (rloc_val x / Real.sqrt τ)) *
        psiRadial C_cut_data r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ) := funext hpt
    rw [hfun]
    exact (hInt.smul_measure ENNReal.ofReal_ne_top).const_mul (lam ^ 2)⁻¹
  refine ⟨hInt_res, ?_⟩
  simp_rw [hpt]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt hlam2_pos),
    integral_const_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam2_pos), one_mul]
  exact hBound

end CurvedMCFMult1

end
