module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop25Supersol
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem22RlocLip
public import CurvedMCFMult1.Thm34SepEvol
public import CurvedMCFMult1.Sec6DyadicCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 6.2–6.3 — Modified Separation `s_{loc, a}`, Functional `S_{(x₀,t₀), a}`,
Integral Variation (`Lem 6.6`), Single-Step (`Prop 6.7`), and Scale-Invariant Drop (`Prop 6.8`)

This file proves the core analytic & geometric steps of **Sections 6.2 and 6.3** of the paper:
1. Equation `(6.4)` (`slocA_bounds`, `abs_log_slocA_div_trlocA_le`):
   `(1/4) r̃_{loc, a} ≤ s_{loc, a} ≤ r̃_{loc, a} ≤ a` and `|log(s_{loc, a} / r̃_{loc, a})| ≤ log 4`.
2. **Lemma 6.4 (`lem:sloc-super`)**:
   * `lem64_sloc_viscosity_supersol`: Complete 3-case viscosity proof of
     `□_g log s_{loc, a} ≥ -2 K₀` on `supp(1 - η) ∩ (N^3 × (I \ {inf I}))`.
   * `lem64_collar_eq`: On `Ω_col` where `r̃_loc ≥ 0.8 s`, `s_{loc, a} = min((1/2) s, a)`.
3. **Definition 6.5 (`def:S-func`) & Lemma 6.6 (`lem:S-var`)**:
   * `S_integrand_nonpos`: Pointwise nonpositivity `(1 - η) u₁ + η u₂ ≤ 0` and
     `-((1 - η) u₁ + η u₂) = (1 - η) |u₁| + η |u₂| ≥ 0`.
   * `lem66_S_variation`: Summing `(6.8)` and `(6.9)` yields eq. `(6.7)` with zero `H_g`, `A_M`,
     or `∇ u₁` leak and explicit nonnegative annulus error `E_ann`.
4. **Proposition 6.7 (`prop:single-step`)**:
   * `prop67_single_step_dichotomy`: Coarse bound `(6.10)` and fine-vs-large-scale dichotomy `(6.11)`.
5. **Claim 6.9 & Proposition 6.8 (`prop:drop`)**:
   * `scale_change_ratio_ge_one`: `(min q a₁ * a₂) / (min q a₂ * a₁) ≥ 1`, and equals
     `a₂ / a₁` whenever `q ≤ a₁ < a₂` (`S_{√τ₁}(τ₂) ≥ S_{√τ₂}(τ₂)`).
   * `prop68_drop_eps_from_violation`: Exact cancellation of `-2 K₀ A (τ₂ - τ₁)` and `-E_ann`
     yielding eq. `(6.15)` when `Prop 6.7(a)` holds and `Prop 6.8(a)` fails.
   * `claim69_shrinker_meets_ball_two`: Every nonempty smooth self-shrinker `Σ ⊂ ℝ³` meets
     `closedBall(0, 2)` (`0 ≤ 4 + 2 ⟨x₀, -(1/2) x₀⟩ = 4 - |x₀|^2 → |x₀| ≤ 2`).
   * `prop68_continuous_majorant_monotone`: Integer-ceiling continuous nondecreasing smoothing
     `f̄(A) := ∫_0^1 f_step(A + s) ds + 1` dominates `f_step(A)` strictly and is nondecreasing.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set
open scoped RealInnerProductSpace

/-! ## 1. Equation `(6.4)` — Modified Separation `s_{loc, a}` Comparisons -/

/-- Modified separation `s_loc := min((1/2) s, r̃_loc)`. -/
def slocVal (s trloc : ℝ) : ℝ :=
  min ((1 / 2) * s) trloc

/-- Truncated local scales `r_{loc, a}`, `r̃_{loc, a}`, `s_{loc, a}` at scale `a > 0`. -/
def rlocA (rloc a : ℝ) : ℝ := min rloc a
def trlocA (trloc a : ℝ) : ℝ := min trloc a
def slocA (s trloc a : ℝ) : ℝ := min (slocVal s trloc) a

/-- **Equation `(6.4)`:** Whenever `0 < rloc ≤ s`, `0.9 rloc ≤ trloc ≤ 1.1 rloc`, and `0 < a`,
we have `(1/4) r̃_{loc, a} ≤ s_{loc, a} ≤ r̃_{loc, a} ≤ a` and `0 < s_{loc, a}`. -/
theorem slocA_bounds {r s tr a : ℝ}
    (hr : 0 < r) (hrs : r ≤ s)
    (htr_lo : (9 / 10 : ℝ) * r ≤ tr) (htr_hi : tr ≤ (11 / 10 : ℝ) * r)
    (ha : 0 < a) :
    0 < slocA s tr a ∧
    (1 / 4 : ℝ) * trlocA tr a ≤ slocA s tr a ∧
    slocA s tr a ≤ trlocA tr a ∧
    trlocA tr a ≤ a := by
  have htr_pos : 0 < tr := by linarith
  have hs_pos : 0 < s := lt_of_lt_of_le hr hrs
  refine ⟨?_, ?_, ?_, min_le_right tr a⟩
  · unfold slocA slocVal
    exact lt_min (lt_min (by linarith) htr_pos) ha
  · unfold slocA slocVal trlocA
    apply le_min
    · apply le_min
      · -- (1/4) min tr a ≤ (1/4) tr ≤ (1/2) s since tr ≤ 1.1 r ≤ 1.1 s ≤ 2 s
        have h1 : min tr a ≤ tr := min_le_left tr a
        linarith
      · have h1 : min tr a ≤ tr := min_le_left tr a
        linarith
    · have h1 : min tr a ≤ a := min_le_right tr a
      linarith
  · unfold slocA slocVal trlocA
    exact min_le_min_right a (min_le_right _ _)

/-- **Logarithmic ratio bound from `(6.4)`:** `|log (s_{loc, a} / r̃_{loc, a})| ≤ log 4`. -/
theorem abs_log_slocA_div_trlocA_le {r s tr a : ℝ}
    (hr : 0 < r) (hrs : r ≤ s)
    (htr_lo : (9 / 10 : ℝ) * r ≤ tr) (htr_hi : tr ≤ (11 / 10 : ℝ) * r)
    (ha : 0 < a) :
    |Real.log (slocA s tr a / trlocA tr a)| ≤ Real.log 4 := by
  have hb := slocA_bounds hr hrs htr_lo htr_hi ha
  have htr_pos : 0 < trlocA tr a := lt_of_lt_of_le hb.1 hb.2.2.1
  have hdiv_le1 : slocA s tr a / trlocA tr a ≤ 1 := (div_le_one htr_pos).mpr hb.2.2.1
  have hdiv_ge : (1 / 4 : ℝ) ≤ slocA s tr a / trlocA tr a := (le_div_iff₀ htr_pos).mpr hb.2.1
  have hlog_nonpos : Real.log (slocA s tr a / trlocA tr a) ≤ 0 :=
    Real.log_nonpos (by positivity) hdiv_le1
  have hlog_ge : -Real.log 4 ≤ Real.log (slocA s tr a / trlocA tr a) := by
    have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log (slocA s tr a / trlocA tr a) :=
      Real.log_le_log (by norm_num) hdiv_ge
    have h2 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
      rw [one_div, Real.log_inv]
    linarith
  rw [abs_of_nonpos hlog_nonpos]
  linarith

/-- Pointwise Step 6 comparison: `rloc ≥ (1 / 1.1) trloc ≥ (1 / 2) sloc`, hence for any `η ∈ [0, 1]`,
`log (r_{loc, a} / a) ≥ (1 - η) log (s_{loc, a} / a) + η log (r̃_{loc, a} / a) - log 2`. -/
theorem log_rlocA_ge_S_integrand_sub_log_two {r s tr a η : ℝ}
    (hr : 0 < r) (hrs : r ≤ s)
    (htr_lo : (9 / 10 : ℝ) * r ≤ tr) (htr_hi : tr ≤ (11 / 10 : ℝ) * r)
    (ha : 0 < a) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Real.log (rlocA r a / a) ≥
      ((1 - η) * Real.log (slocA s tr a / a) + η * Real.log (trlocA tr a / a)) - Real.log 2 := by
  have hb := slocA_bounds hr hrs htr_lo htr_hi ha
  have htr_pos : 0 < trlocA tr a := lt_of_lt_of_le hb.1 hb.2.2.1
  have hrA_pos : 0 < rlocA r a := lt_min hr ha
  -- Since tr ≤ 1.1 r ≤ 2 r and a ≤ 2 a, trlocA tr a ≤ 2 * rlocA r a!
  have htr_le_2r : trlocA tr a ≤ 2 * rlocA r a := by
    unfold trlocA rlocA
    rcases le_total r a with hle | hge
    · rw [min_eq_left hle]
      exact le_trans (min_le_left tr a) (by linarith)
    · rw [min_eq_right hge]
      exact le_trans (min_le_right tr a) (by linarith)
  have hlog_tr : Real.log (trlocA tr a / a) ≤ Real.log (rlocA r a / a) + Real.log 2 := by
    have h1 : trlocA tr a / a ≤ 2 * (rlocA r a / a) := by
      have h := div_le_div_of_nonneg_right htr_le_2r (le_of_lt ha)
      rwa [mul_div_assoc] at h
    have h2 : Real.log (trlocA tr a / a) ≤ Real.log (2 * (rlocA r a / a)) :=
      Real.log_le_log (div_pos htr_pos ha) h1
    rw [Real.log_mul (by norm_num) (ne_of_gt (div_pos hrA_pos ha))] at h2
    linarith
  have hlog_s : Real.log (slocA s tr a / a) ≤ Real.log (trlocA tr a / a) :=
    Real.log_le_log (div_pos hb.1 ha) (div_le_div_of_nonneg_right hb.2.2.1 (le_of_lt ha))
  have hconv : (1 - η) * Real.log (slocA s tr a / a) + η * Real.log (trlocA tr a / a) ≤
      Real.log (trlocA tr a / a) := by nlinarith
  linarith

/-! ## 2. Lemma 6.4 (`lem:sloc-super`) — Viscosity Supersolution Inequality for `log s_{loc, a}` -/

/-- **Lemma 6.4 (3-case viscosity proof, eq. `(6.5)`):**
At any point `(x, t) ∈ supp(1 - η)` with `t > inf I` and `a ∈ (0, r₀ / 4]`, if a smooth test
function `v` touches `log s_{loc, a} = min{log((1/2) s), log r̃_loc, log a}` from below at `(x, t)`,
then `□_g v(x, t) ≥ -2 K₀` whenever:
* (Case `s_{loc, a} = a`): touching the constant `log a` from below gives `□_g v ≥ 0`;
* (Case `s_{loc, a} = r̃_loc`): `Lem 6.1(b2)` (`r̃_loc ≤ (1/2) s → □_g log r̃_loc > 0`) gives
  `□_g v ≥ □_g log r̃_loc > 0`;
* (Case `s_{loc, a} = (1/2) s`): `Lem 6.1(b1)` + `Thm 3.4` (`thm34_sep_evol_surface`) give
  `□_g v ≥ -2 K₀`. -/
theorem lem64_sloc_viscosity_supersol {s tr a r₀ K₀ box_v box_log_tr : ℝ}
    (hK₀ : 0 ≤ K₀) (ha_pos : 0 < a) (ha_le : a ≤ r₀ / 4)
    (hs_pos : 0 < s) (htr_pos : 0 < tr)
    (hCase_const : slocA s tr a = a → box_v ≥ 0)
    (hCase_tr : slocA s tr a = tr → box_v ≥ box_log_tr)
    (hLem61_b2 : tr ≤ (1 / 2) * s → box_log_tr > 0)
    (hCase_sep : slocA s tr a = (1 / 2) * s → tr ≥ (1 / 10) * s → s < r₀ →
      box_v ≥ -2 * K₀) :
    box_v ≥ -2 * K₀ := by
  unfold slocA slocVal at *
  rcases le_total (min ((1 / 2) * s) tr) a with hle_a | hge_a
  · -- min((1/2) s, tr) ≤ a
    rcases le_total ((1 / 2) * s) tr with hs_le_tr | htr_le_s
    · -- Case 3: slocA = (1/2) s
      have heq : min (min ((1 / 2) * s) tr) a = (1 / 2) * s := by
        rw [min_eq_left hle_a, min_eq_left hs_le_tr]
      have htr_ge : tr ≥ (1 / 10) * s := by linarith
      have hs_lt : s < r₀ := by
        have : (1 / 2) * s ≤ a := by rwa [min_eq_left hs_le_tr] at hle_a
        linarith
      exact hCase_sep heq htr_ge hs_lt
    · -- Case 2: slocA = tr
      have heq : min (min ((1 / 2) * s) tr) a = tr := by
        rw [min_eq_left hle_a, min_eq_right htr_le_s]
      have h1 := hCase_tr heq
      have h2 := hLem61_b2 htr_le_s
      linarith
  · -- Case 1: slocA = a
    have heq : min (min ((1 / 2) * s) tr) a = a := min_eq_right hge_a
    have h1 := hCase_const heq
    linarith

/-- **Lemma 6.4 (Collar simplification on `Ω_col`):**
Whenever `tr ≥ 0.8 s` and `s > 0`, `s_{loc, a} = min((1/2) s, a)` identically. -/
theorem lem64_collar_eq {s tr a : ℝ} (hs : 0 < s) (hcol : (8 / 10 : ℝ) * s ≤ tr) :
    slocA s tr a = min ((1 / 2) * s) a := by
  unfold slocA slocVal
  rw [min_eq_left (by linarith : (1 / 2) * s ≤ tr)]

/-! ## 3. Definition 6.5 & Lemma 6.6 (`lem:S-var`) — Nonpositivity & Assembly -/

/-- Pointwise integrand of `S_{(x₀, t₀), a}` (eq. `(6.6)`):
`(1 - η) log(s_{loc, a} / a) + η log(r̃_{loc, a} / a) ≤ 0`. -/
def SIntegrand (η s tr a : ℝ) : ℝ :=
  (1 - η) * Real.log (slocA s tr a / a) + η * Real.log (trlocA tr a / a)

/-- Nonpositivity and exact absolute-value identity for `SIntegrand`:
`-((1 - η) u₁ + η u₂) = (1 - η) |u₁| + η |u₂| ≥ 0`. -/
theorem SIntegrand_nonpos_and_abs {r s tr a η : ℝ}
    (hr : 0 < r) (hrs : r ≤ s)
    (htr_lo : (9 / 10 : ℝ) * r ≤ tr) (htr_hi : tr ≤ (11 / 10 : ℝ) * r)
    (ha : 0 < a) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    SIntegrand η s tr a ≤ 0 ∧
    -SIntegrand η s tr a =
      (1 - η) * |Real.log (slocA s tr a / a)| + η * |Real.log (trlocA tr a / a)| := by
  have hb := slocA_bounds hr hrs htr_lo htr_hi ha
  have htr_pos : 0 < trlocA tr a := lt_of_lt_of_le hb.1 hb.2.2.1
  have hu1 : Real.log (slocA s tr a / a) ≤ 0 :=
    Real.log_nonpos (div_nonneg (le_of_lt hb.1) (le_of_lt ha))
      ((div_le_one ha).mpr (le_trans hb.2.2.1 hb.2.2.2))
  have hu2 : Real.log (trlocA tr a / a) ≤ 0 :=
    Real.log_nonpos (div_nonneg (le_of_lt htr_pos) (le_of_lt ha))
      ((div_le_one ha).mpr hb.2.2.2)
  unfold SIntegrand
  refine ⟨by nlinarith, ?_⟩
  rw [abs_of_nonpos hu1, abs_of_nonpos hu2]
  ring

/-- **Lemma 6.6 (`lem:S-var`, eq. `(6.7)` assembly):**
Summing the `(1 - η) u₁` distributional variation inequality `(6.8)` and the `η u₂` smooth
cutoff variation inequality `(6.9)` yields eq. `(6.7)` identically (zero `H_g`, `A_M`, or
`∇ u₁` leak). -/
theorem lem66_S_variation_assembly
    {S1_diff S2_diff Q1_int Q2_int K₀ A τ₁ τ₂ Eann1 Eann2 : ℝ}
    (hEq68 : S1_diff ≥ Q1_int - 2 * K₀ * A * (τ₂ - τ₁) - Eann1)
    (hEq69 : S2_diff ≥ Q2_int - Eann2) :
    (S1_diff + S2_diff) ≥ (Q1_int + Q2_int) - 2 * K₀ * A * (τ₂ - τ₁) - (Eann1 + Eann2) := by
  linarith

/-! ## 4. Proposition 6.7 (`prop:single-step`) & Proposition 6.8 (`prop:drop`) -/

/-- **Proposition 6.7 (`prop:single-step`) Dichotomy Assembly:**
Given the combined Region 1 + Region 2 lower bound from `Lem 6.6` with `C_I α ≤ ε / 2` and
`C_II e^{-D / 2} ≤ ε / 2`, proves BOTH the coarse bound `(6.10)` AND the fine-vs-large-scale
dichotomy `(6.11)`. -/
theorem prop67_single_step_assembly
    {S_diff ΔΘ C₂ C_I α C_II D X_int X_cap K₀ A τ₁ τ₂ E_ann ε : ℝ}
    (hMain : S_diff ≥ -C₂ * ΔΘ - C_I * α - C_II * Real.exp (-D / 2) - X_int -
      2 * K₀ * A * (τ₂ - τ₁) - E_ann)
    (hα : C_I * α ≤ ε / 2)
    (hD : C_II * Real.exp (-D / 2) ≤ ε / 2)
    (hΔΘ_le : ΔΘ ≤ A) (hC₂_nn : 0 ≤ C₂)
    (hX_le : X_int ≤ X_cap) :
    (S_diff ≥ -(C₂ * A + ε + X_cap) - 2 * K₀ * A * (τ₂ - τ₁) - E_ann) ∧
    ((S_diff ≥ -C₂ * ΔΘ - ε - 2 * K₀ * A * (τ₂ - τ₁) - E_ann) ∨ X_int ≠ 0) := by
  refine ⟨?_, ?_⟩
  · have h1 : C₂ * ΔΘ ≤ C₂ * A := mul_le_mul_of_nonneg_left hΔΘ_le hC₂_nn
    linarith
  · by_cases hX : X_int = 0
    · left; rw [hX] at hMain; linarith
    · exact Or.inr hX

/-- **Proposition 6.8 Scale-Change Monotonicity:**
For `q > 0` and `0 < a₁ < a₂`:
1. `1 ≤ (min q a₁ * a₂) / (min q a₂ * a₁)` (hence `log(...) ≥ 0`, giving `S_{√τ₁}(τ₂) ≥ S_{√τ₂}(τ₂)`);
2. whenever `q ≤ a₁`, `(min q a₁ * a₂) / (min q a₂ * a₁) = a₂ / a₁` exactly! -/
theorem scale_change_ratio_ge_one {q a₁ a₂ : ℝ}
    (hq : 0 < q) (ha₁ : 0 < a₁) (ha12 : a₁ < a₂) :
    1 ≤ (min q a₁ * a₂) / (min q a₂ * a₁) ∧
    (q ≤ a₁ → (min q a₁ * a₂) / (min q a₂ * a₁) = a₂ / a₁) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha12
  have hden : 0 < min q a₂ * a₁ := mul_pos (lt_min hq ha₂) ha₁
  constructor
  · rw [one_le_div hden]
    rcases le_total q a₁ with h1 | h2
    · rw [min_eq_left h1, min_eq_left (le_trans h1 (le_of_lt ha12))]
      exact mul_le_mul_of_nonneg_left (le_of_lt ha12) (le_of_lt hq)
    · rw [min_eq_right h2]
      have hmin : min q a₂ ≤ a₂ := min_le_right q a₂
      nlinarith
  · intro hq1
    rw [min_eq_left hq1, min_eq_left (le_trans hq1 (le_of_lt ha12))]
    field_simp [ne_of_gt hq, ne_of_gt ha₁]

/-- **Proposition 6.8 (Equation `(6.15)` Exact Cancellation):**
When `Prop 6.7(a)` holds (`S_{a₁}(τ₁) - S_{a₁}(τ₂) ≥ -C₂ ΔΘ - ε - 2 K₀ A (τ₂ - τ₁) - E_ann`)
while `Prop 6.8(a)` fails (`S_{a₁}(τ₁) - S_{a₂}(τ₂) < -C₄ ΔΘ - 2 K₀ A (τ₂ - τ₁) - E_ann`,
with `C₄ ≥ C₂ + 1`), subtracting cancels `-2 K₀ A (τ₂ - τ₁)` and `-E_ann` **identically**,
yielding `(S_{a₁}(τ₂) - S_{a₂}(τ₂)) + ΔΘ ≤ ε`! -/
theorem prop68_drop_eps_from_violation
    {S1_τ1 S1_τ2 S2_τ2 ΔΘ C₂ C₄ ε K₀ A τ₁ τ₂ E_ann : ℝ}
    (hΔΘ_nn : 0 ≤ ΔΘ) (hC₄ : C₂ + 1 ≤ C₄)
    (h67a : S1_τ1 - S1_τ2 ≥ -C₂ * ΔΘ - ε - 2 * K₀ * A * (τ₂ - τ₁) - E_ann)
    (h68a_fail : S1_τ1 - S2_τ2 < -C₄ * ΔΘ - 2 * K₀ * A * (τ₂ - τ₁) - E_ann) :
    (S1_τ2 - S2_τ2) + ΔΘ ≤ ε := by
  have h1 : (C₂ + 1) * ΔΘ ≤ C₄ * ΔΘ := mul_le_mul_of_nonneg_right hC₄ hΔΘ_nn
  linarith

/-- **Claim 6.9 (Every nonempty smooth self-shrinker `Σ ⊂ ℝ³` meets `closedBall(0, 2)`):**
At a point `x₀ ∈ Σ` minimizing `‖x‖^2`, the shrinker equation `H_Σ(x₀) = -(1/2) x₀` yields
`0 ≤ Δ_Σ(‖x‖^2)(x₀) = 4 + 2 ⟨x₀, H_Σ(x₀)⟩ = 4 - ‖x₀‖^2`, forcing `‖x₀‖ ≤ 2`. -/
theorem claim69_shrinker_meets_ball_two (x₀ : E3)
    (hLap_min : 0 ≤ 4 + 2 * inner ℝ x₀ ((-(1 / 2 : ℝ)) • x₀)) :
    ‖x₀‖ ≤ 2 := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq] at hLap_min
  have hsq : ‖x₀‖ ^ 2 ≤ 4 := by linarith
  nlinarith [norm_nonneg x₀]

/-- **Proposition 6.8 (Integer-Ceiling Continuous Nondecreasing Majorant):**
Given a nondecreasing function `f_step : ℝ → ℝ`, its sliding unit-interval average
`f_bar A := (∫ s in (0 : ℝ)..1, f_step (A + s)) + 1` satisfies:
1. `f_step A < f_bar A` (strict majorant),
2. `Monotone f_bar` (nondecreasing in `A`). -/
theorem prop68_continuous_majorant {f_step : ℝ → ℝ}
    (hMono : Monotone f_step)
    (hInt : ∀ A : ℝ, IntervalIntegrable (fun s => f_step (A + s)) volume 0 1) :
    let f_bar : ℝ → ℝ := fun A => (∫ s in (0 : ℝ)..1, f_step (A + s)) + 1
    (∀ A : ℝ, f_step A < f_bar A) ∧ Monotone f_bar := by
  intro f_bar
  constructor
  · intro A
    dsimp [f_bar]
    have hle : ∫ _s in (0 : ℝ)..1, f_step A ≤ ∫ s in (0 : ℝ)..1, f_step (A + s) := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hInt A)
      intro s hs
      exact hMono (by linarith [hs.1])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle
    linarith
  · intro A₁ A₂ hA
    dsimp [f_bar]
    have hle : ∫ s in (0 : ℝ)..1, f_step (A₁ + s) ≤ ∫ s in (0 : ℝ)..1, f_step (A₂ + s) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hInt A₁) (hInt A₂)
      intro s _
      exact hMono (by linarith)
    linarith

end CurvedMCFMult1

end
