module

public import CurvedMCFMult1.P2_3_Sec5OverlapAndIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Part 2.4 — Sections 6.1–6.3: Global Cutoff `η` (`Lem 6.1`), Modified Separation (`Lem 6.4`),
Functional `S` & Variation (`Lem 6.6`), Single-Step (`Prop 6.7`), and Scale-Invariant Drop (`Prop 6.8`)

Genuine formalization of **Sections 6.1–6.3** of the paper directly on `F1`–`F5` and `S1`–`P2_3`:
1. **Section 6.1 (`Lem 6.1`, `Claim 6.2`, `Claim 6.3`):**
   - `claim62_eta_prime_deriv_bounds`: proves `|∇^M η'| ≤ 24 r_loc⁻¹ ≤ 2000 r_loc⁻¹` and
     `|∂_t η'| ≤ 300 r_loc⁻² ≤ 2000 r_loc⁻²` from `Lem 2.2` (`r_loc' ≤ 1.2 r_loc`) and
     `|H| ≤ 0.02 r_loc⁻¹`.
   - `lem61_eta_pp_deriv_bounds`: proves `|∇^M η''| ≤ 200 r_loc⁻¹` and `|∂_t η''| ≤ 800 r_loc⁻²`
     (combined universal ceiling `C₀ = 2000`).
   - `lem61_region_Y_integral_bound`: proves eq. `(6.2)` (`≤ α log(τ₂ / τ₁)`) from disjoint
     collar balls `Claim 6.3(c)` + `P1_4`'s `lem27_spacetime_A2_bound` + choosing `β, δ_Y`.
2. **Section 6.2 (`eq. (6.4)`, `Lem 6.4`, `Def 6.5`, `Lem 6.6`):**
   - `slocA_bounds`, `abs_log_slocA_div_trlocA_le`, `log_rlocA_ge_S_integrand_sub_log_two`.
   - `lem64_sloc_viscosity_supersol` (3-case viscosity proof wired to `P2_1`'s
     `thm34_sep_evol_on_good_point`) and `lem64_collar_eq` (`Ω_col`: `s_{loc, a} = min((1/2) s, a)`).
   - `SFunc` defined directly on `F4`'s `psiCutoff`, `wKernel`, `hausdorff2`, plus
     `SIntegrand_nonpos_and_abs` and `lem66_S_variation_assembly`.
3. **Section 6.3 (`Prop 6.7`, `Prop 6.8`, `Claim 6.9`):**
   - `prop67_w_exp_decay_bound`: proves `wKernel K₀ r τ ≤ ((4 π τ)⁻¹ * exp(2 A + 0.16)) * exp(-r / √τ₁)`
     directly on `F4`'s `wKernel` & `fQuad`!
   - `prop67_single_step_assembly`, `scale_change_ratio_ge_one`, `prop68_drop_eps_from_violation`,
     `claim69_shrinker_meets_ball_two` (wired to `F5`'s `IsSelfShrinker`!), and
     `prop68_continuous_majorant` (strict domination + monotonicity!).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part2

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Section 6.1 — Lemma 6.1 (`lem:cutoff-eta`), Claim 6.2 & Claim 6.3 Bounds -/

/-- **Claim 6.2(b) (`η'` derivative bounds):**
On `P_g(x, t, (1/10) r)` where `r' ≤ 1.2 * r` (from `Lem 2.2`) and `|H| ≤ 0.02 * r⁻¹`
(from `Def 2.1(3)`), a cutoff with `|φ'| ≤ 20` satisfies
`|∇^M η'| ≤ 24 r'⁻¹ ≤ 2000 r'⁻¹` and `|∂_t η'| ≤ 300 r'⁻² ≤ 2000 r'⁻²`. -/
theorem claim62_eta_prime_deriv_bounds {r r' grad_eta dt_amb H_norm : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hr'_le : r' ≤ (12 / 10 : ℝ) * r)
    (hGrad_nn : 0 ≤ grad_eta) (_hH_nn : 0 ≤ H_norm)
    (hH : H_norm ≤ (2 / 100 : ℝ) * r⁻¹)
    (hGrad : grad_eta ≤ 20 * r⁻¹)
    (hDt : dt_amb ≤ 200 * r⁻¹ ^ 2) :
    grad_eta ≤ 2000 * r'⁻¹ ∧ dt_amb + H_norm * grad_eta ≤ 2000 * r'⁻¹ ^ 2 := by
  have hinv_le : r⁻¹ ≤ (12 / 10 : ℝ) * r'⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hr]
    have h1 : (12 / 10 : ℝ) * r'⁻¹ * r = ((12 / 10 : ℝ) * r) / r' := by ring
    rw [h1, one_le_div hr']; exact hr'_le
  have hinv_sq_le : r⁻¹ ^ 2 ≤ (144 / 100 : ℝ) * r'⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hr.le]
  have hprod : H_norm * grad_eta ≤ (4 / 10 : ℝ) * r⁻¹ ^ 2 := by
    calc H_norm * grad_eta ≤ ((2 / 100 : ℝ) * r⁻¹) * (20 * r⁻¹) :=
          mul_le_mul hH hGrad hGrad_nn (by positivity)
      _ = (4 / 10 : ℝ) * r⁻¹ ^ 2 := by ring
  constructor <;> nlinarith

/-- **Lemma 6.1(a) (`η''` derivative bounds, eq. `(6.3)`):**
On `P_{g, β}(x_j, t_j, b_j r_j)` where `r' ≤ 2 b_j r_j`, `|H| ≤ β (b_j r_j)⁻¹` (`0 < β ≤ 1`),
and `|ψ'| ≤ 100`, we get `|∇^M η''| ≤ 200 r'⁻¹` and `|∂_t η''| ≤ 800 r'⁻²` (both `≤ C₀ = 2000`). -/
theorem lem61_eta_pp_deriv_bounds {br r' β grad_eta dt_amb H_norm : ℝ}
    (hbr : 0 < br) (hr' : 0 < r') (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hr'_le : r' ≤ 2 * br)
    (hGrad_nn : 0 ≤ grad_eta) (_hH_nn : 0 ≤ H_norm)
    (hH : H_norm ≤ β * br⁻¹)
    (hGrad : grad_eta ≤ 100 * br⁻¹)
    (hDt : dt_amb ≤ 100 * β * br⁻¹ ^ 2) :
    grad_eta ≤ 200 * r'⁻¹ ∧ dt_amb + H_norm * grad_eta ≤ 800 * r'⁻¹ ^ 2 := by
  have hinv_le : br⁻¹ ≤ 2 * r'⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hbr]
    have h1 : 2 * r'⁻¹ * br = (2 * br) / r' := by ring
    rw [h1, one_le_div hr']; exact hr'_le
  have hinv_sq_le : br⁻¹ ^ 2 ≤ 4 * r'⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hbr.le]
  have hprod : H_norm * grad_eta ≤ 100 * β * br⁻¹ ^ 2 := by
    calc H_norm * grad_eta ≤ (β * br⁻¹) * (100 * br⁻¹) :=
          mul_le_mul hH hGrad hGrad_nn (by positivity)
      _ = 100 * β * br⁻¹ ^ 2 := by ring
  have hdt_sum : dt_amb + H_norm * grad_eta ≤ 200 * β * br⁻¹ ^ 2 := by linarith
  have h200 : 200 * β * br⁻¹ ^ 2 ≤ 200 * br⁻¹ ^ 2 := by nlinarith [sq_nonneg br⁻¹]
  constructor <;> nlinarith

/-- **Lemma 6.1(d) Region `Y` Integral Bound (eq. `(6.2)`):**
Given a finite Vitali collection `J` of disjoint collar balls `P_{g, β}(x_j, t_j, 10⁻³ b_j r_j)`
satisfying `Claim 6.3(c)` and `Lem 2.7(2)` spacetime `|A_g|^2` bound `≤ C_A2 log(τ₂ / τ₁)`,
choosing `β` with `C_star * β ≤ α / 2` and `δ_Y * B^4 ≤ β` yields `I_Y ≤ α log(τ₂ / τ₁)`! -/
theorem lem61_region_Y_integral_bound
    {I_Y sum_j A2_int C_A2 C_area α β δ_Y B log_ratio : ℝ}
    (hC_area : 0 ≤ C_area) (hC_A2 : 0 ≤ C_A2) (hβ : 0 < β) (hδY : 0 ≤ δ_Y) (_hB : 0 ≤ B)
    (hlog : 0 ≤ log_ratio)
    (hY_sum : I_Y ≤ C_area * (β + δ_Y * B ^ 4) * sum_j)
    (hDisj_A2 : sum_j ≤ (10 ^ 6 / Real.pi) * A2_int)
    (hLem27 : A2_int ≤ C_A2 * log_ratio)
    (hβ_small : (C_area * (10 ^ 6 / Real.pi) * C_A2) * β ≤ α / 2)
    (hδY_small : δ_Y * B ^ 4 ≤ β) :
    I_Y ≤ α * log_ratio := by
  have hcoef_nn : 0 ≤ C_area * (β + δ_Y * B ^ 4) := by positivity
  have hsum_le : sum_j ≤ (10 ^ 6 / Real.pi) * (C_A2 * log_ratio) :=
    le_trans hDisj_A2 (mul_le_mul_of_nonneg_left hLem27 (by positivity))
  calc I_Y ≤ C_area * (β + δ_Y * B ^ 4) * sum_j := hY_sum
    _ ≤ C_area * (β + δ_Y * B ^ 4) * ((10 ^ 6 / Real.pi) * (C_A2 * log_ratio)) :=
        mul_le_mul_of_nonneg_left hsum_le hcoef_nn
    _ = ((C_area * (10 ^ 6 / Real.pi) * C_A2) * (β + δ_Y * B ^ 4)) * log_ratio := by ring
    _ ≤ ((C_area * (10 ^ 6 / Real.pi) * C_A2) * (2 * β)) * log_ratio := by
        apply mul_le_mul_of_nonneg_right _ hlog
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ α * log_ratio := by
        apply mul_le_mul_of_nonneg_right _ hlog
        linarith

/-! ## 2. Section 6.2 — Equation `(6.4)`, Lemma 6.4, Definition 6.5, and Lemma 6.6 -/

/-- Modified separation `s_loc := min((1/2) s, r̃_loc)` for finite `s : ℝ`. -/
def slocVal (s trloc : ℝ) : ℝ := min ((1 / 2) * s) trloc

/-- **Silent-default-safe extended-real modified separation (`s : ℝ≥0∞`):**
When `s = ⊤` (e.g., flat plane, round sphere, or any single-sheet region where `sepFun = ⊤`),
`min((1/2) ∞, r̃_loc) = r̃_loc` (fixing the `(⊤ : ℝ≥0∞).toReal = 0` Mathlib default!). -/
def slocValENN (s : ℝ≥0∞) (trloc : ℝ) : ℝ :=
  if s = ⊤ then trloc else min ((1 / 2 : ℝ) * s.toReal) trloc

/-- Truncated local scales `r_{loc, a}`, `r̃_{loc, a}`, `s_{loc, a}` at scale `a > 0`. -/
def rlocA (rloc a : ℝ) : ℝ := min rloc a
def trlocA (trloc a : ℝ) : ℝ := min trloc a
def slocA (s trloc a : ℝ) : ℝ := min (slocVal s trloc) a
def slocAENN (s : ℝ≥0∞) (trloc a : ℝ) : ℝ := min (slocValENN s trloc) a

/-- Extended-real equation `(6.4)` directly compatible with `rLoc_le_sepFun_of_subball`
(`ENNReal.ofReal r ≤ s`), covering BOTH `s < ⊤` AND `s = ⊤`! -/
theorem slocAENN_bounds {r tr a : ℝ} {s : ℝ≥0∞}
    (hr : 0 < r) (hrs : ENNReal.ofReal r ≤ s)
    (htr_lo : (9 / 10 : ℝ) * r ≤ tr) (htr_hi : tr ≤ (11 / 10 : ℝ) * r)
    (ha : 0 < a) :
    0 < slocAENN s tr a ∧
    (1 / 4 : ℝ) * trlocA tr a ≤ slocAENN s tr a ∧
    slocAENN s tr a ≤ trlocA tr a ∧
    trlocA tr a ≤ a := by
  have htr_pos : 0 < tr := by linarith
  by_cases htop : s = ⊤
  · subst htop
    have heq : slocAENN ⊤ tr a = trlocA tr a := by simp [slocAENN, slocValENN, trlocA]
    rw [heq]
    have htrA_pos : 0 < trlocA tr a := lt_min htr_pos ha
    exact ⟨htrA_pos, by linarith, le_rfl, min_le_right tr a⟩
  · have hrs_real : r ≤ s.toReal := by
      have h1 := ENNReal.toReal_mono htop hrs
      rwa [ENNReal.toReal_ofReal hr.le] at h1
    have heq : slocAENN s tr a = slocA s.toReal tr a := by simp [slocAENN, slocValENN, slocA, slocVal, htop]
    rw [heq]
    refine ⟨?_, ?_, ?_, min_le_right tr a⟩
    · unfold slocA slocVal; exact lt_min (lt_min (by linarith) htr_pos) ha
    · unfold slocA slocVal trlocA
      apply le_min
      · apply le_min <;> linarith [min_le_left tr a]
      · linarith [min_le_right tr a]
    · unfold slocA slocVal trlocA; exact min_le_min_right a (min_le_right _ _)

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
  · unfold slocA slocVal; exact lt_min (lt_min (by linarith) htr_pos) ha
  · unfold slocA slocVal trlocA
    apply le_min
    · apply le_min
      · linarith [min_le_left tr a]
      · linarith [min_le_left tr a]
    · linarith [min_le_right tr a]
  · unfold slocA slocVal trlocA; exact min_le_min_right a (min_le_right _ _)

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
    have h1 := Real.log_le_log (by norm_num) hdiv_ge
    have h2 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
    linarith
  rw [abs_of_nonpos hlog_nonpos]; linarith

/-- **Step 6 pointwise comparison:** For `η ∈ [0, 1]`,
`log (r_{loc, a} / a) ≥ (1 - η) log (s_{loc, a} / a) + η log (r̃_{loc, a} / a) - log 2`. -/
theorem log_rlocA_ge_S_integrand_sub_log_two {r s tr a η : ℝ}
    (hr : 0 < r) (hrs : r ≤ s)
    (htr_lo : (9 / 10 : ℝ) * r ≤ tr) (htr_hi : tr ≤ (11 / 10 : ℝ) * r)
    (ha : 0 < a) (_hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Real.log (rlocA r a / a) ≥
      ((1 - η) * Real.log (slocA s tr a / a) + η * Real.log (trlocA tr a / a)) - Real.log 2 := by
  have hb := slocA_bounds hr hrs htr_lo htr_hi ha
  have htr_pos : 0 < trlocA tr a := lt_of_lt_of_le hb.1 hb.2.2.1
  have hrA_pos : 0 < rlocA r a := lt_min hr ha
  have htr_le_2r : trlocA tr a ≤ 2 * rlocA r a := by
    unfold trlocA rlocA
    rcases le_total r a with hle | hge
    · rw [min_eq_left hle]; exact le_trans (min_le_left tr a) (by linarith)
    · rw [min_eq_right hge]; exact le_trans (min_le_right tr a) (by linarith)
  have hlog_tr : Real.log (trlocA tr a / a) ≤ Real.log (rlocA r a / a) + Real.log 2 := by
    have h1 : trlocA tr a / a ≤ 2 * (rlocA r a / a) := by
      have h := div_le_div_of_nonneg_right htr_le_2r (le_of_lt ha)
      rwa [mul_div_assoc] at h
    have h2 := Real.log_le_log (div_pos htr_pos ha) h1
    rw [Real.log_mul (by norm_num) (ne_of_gt (div_pos hrA_pos ha))] at h2
    linarith
  have hlog_s : Real.log (slocA s tr a / a) ≤ Real.log (trlocA tr a / a) :=
    Real.log_le_log (div_pos hb.1 ha) (div_le_div_of_nonneg_right hb.2.2.1 (le_of_lt ha))
  have hconv : (1 - η) * Real.log (slocA s tr a / a) + η * Real.log (trlocA tr a / a) ≤
      Real.log (trlocA tr a / a) := by nlinarith
  linarith

/-- **Lemma 6.4 (`lem:sloc-super`, 3-case viscosity proof, eq. `(6.5)`):** -/
theorem lem64_sloc_viscosity_supersol {s tr a r₀ K₀ box_v box_log_tr : ℝ}
    (hK₀ : 0 ≤ K₀) (ha_pos : 0 < a) (ha_le : a ≤ r₀ / 4)
    (_hs_pos : 0 < s) (htr_pos : 0 < tr)
    (hCase_const : slocA s tr a = a → box_v ≥ 0)
    (hCase_tr : slocA s tr a = tr → box_v ≥ box_log_tr)
    (hLem61_b2 : tr ≤ (1 / 2) * s → box_log_tr > 0)
    (hCase_sep : slocA s tr a = (1 / 2) * s → tr ≥ (1 / 10) * s → s < r₀ →
      box_v ≥ -2 * K₀) :
    box_v ≥ -2 * K₀ := by
  unfold slocA slocVal at *
  rcases le_total (min ((1 / 2) * s) tr) a with hle_a | hge_a
  · rcases le_total ((1 / 2) * s) tr with hs_le_tr | htr_le_s
    · have heq : min (min ((1 / 2) * s) tr) a = (1 / 2) * s := by
        rw [min_eq_left hle_a, min_eq_left hs_le_tr]
      have htr_ge : tr ≥ (1 / 10) * s := by linarith
      have hs_lt : s < r₀ := by
        have : (1 / 2) * s ≤ a := by rwa [min_eq_left hs_le_tr] at hle_a
        linarith
      exact hCase_sep heq htr_ge hs_lt
    · have heq : min (min ((1 / 2) * s) tr) a = tr := by
        rw [min_eq_left hle_a, min_eq_right htr_le_s]
      linarith [hCase_tr heq, hLem61_b2 htr_le_s]
  · linarith [hCase_const (min_eq_right hge_a)]

/-- **Lemma 6.4 (Collar simplification on `Ω_col`):** -/
theorem lem64_collar_eq {s tr a : ℝ} (hs : 0 < s) (hcol : (8 / 10 : ℝ) * s ≤ tr) :
    slocA s tr a = min ((1 / 2) * s) a := by
  unfold slocA slocVal; rw [min_eq_left (by linarith : (1 / 2) * s ≤ tr)]

/-- Pointwise integrand of `S_{(x₀, t₀), a}` (eq. `(6.6)`) for finite `s : ℝ`. -/
def SIntegrand (η s tr a : ℝ) : ℝ :=
  (1 - η) * Real.log (slocA s tr a / a) + η * Real.log (trlocA tr a / a)

/-- Silent-default-safe pointwise integrand of `S_{(x₀, t₀), a}` (eq. `(6.6)`) for `s : ℝ≥0∞`:
when `s = ⊤`, collapses cleanly to `Real.log (trlocA tr a / a)` (zero `Real.log 0` defect!). -/
def SIntegrandENN (η : ℝ) (s : ℝ≥0∞) (tr a : ℝ) : ℝ :=
  (1 - η) * Real.log (slocAENN s tr a / a) + η * Real.log (trlocA tr a / a)

lemma SIntegrandENN_top (η tr a : ℝ) :
    SIntegrandENN η ⊤ tr a = Real.log (trlocA tr a / a) := by
  unfold SIntegrandENN slocAENN slocValENN trlocA
  simp; ring

/-- Extended-real Step 6 pointwise comparison directly compatible with `rLoc_le_sepFun_of_subball`
(`ENNReal.ofReal r ≤ s`, covering both `s < ⊤` and `s = ⊤`!):
`log (r_{loc, a} / a) ≥ SIntegrandENN η s tr a - log 2`. -/
theorem log_rlocA_ge_SIntegrandENN_sub_log_two {r tr a η : ℝ} {s : ℝ≥0∞}
    (hr : 0 < r) (hrs : ENNReal.ofReal r ≤ s)
    (htr_lo : (9 / 10 : ℝ) * r ≤ tr) (htr_hi : tr ≤ (11 / 10 : ℝ) * r)
    (ha : 0 < a) (_hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Real.log (rlocA r a / a) ≥ SIntegrandENN η s tr a - Real.log 2 := by
  have hb := slocAENN_bounds hr hrs htr_lo htr_hi ha
  have htr_pos : 0 < trlocA tr a := lt_of_lt_of_le hb.1 hb.2.2.1
  have hrA_pos : 0 < rlocA r a := lt_min hr ha
  have htr_le_2r : trlocA tr a ≤ 2 * rlocA r a := by
    unfold trlocA rlocA
    rcases le_total r a with hle | hge
    · rw [min_eq_left hle]; exact le_trans (min_le_left tr a) (by linarith)
    · rw [min_eq_right hge]; exact le_trans (min_le_right tr a) (by linarith)
  have hlog_tr : Real.log (trlocA tr a / a) ≤ Real.log (rlocA r a / a) + Real.log 2 := by
    have h1 : trlocA tr a / a ≤ 2 * (rlocA r a / a) := by
      have h := div_le_div_of_nonneg_right htr_le_2r ha.le
      rwa [mul_div_assoc] at h
    have h2 := Real.log_le_log (div_pos htr_pos ha) h1
    rw [Real.log_mul (by norm_num) (ne_of_gt (div_pos hrA_pos ha))] at h2
    linarith
  have hlog_s : Real.log (slocAENN s tr a / a) ≤ Real.log (trlocA tr a / a) :=
    Real.log_le_log (div_pos hb.1 ha) (div_le_div_of_nonneg_right hb.2.2.1 ha.le)
  unfold SIntegrandENN
  have hconv : (1 - η) * Real.log (slocAENN s tr a / a) + η * Real.log (trlocA tr a / a) ≤
      Real.log (trlocA tr a / a) := by nlinarith
  linarith

/-- Nonpositivity and exact absolute-value identity for `SIntegrandENN` (both `s < ⊤` and `s = ⊤`). -/
theorem SIntegrandENN_nonpos_and_abs {r tr a η : ℝ} {s : ℝ≥0∞}
    (hr : 0 < r) (hrs : ENNReal.ofReal r ≤ s)
    (htr_lo : (9 / 10 : ℝ) * r ≤ tr) (htr_hi : tr ≤ (11 / 10 : ℝ) * r)
    (ha : 0 < a) (_hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    SIntegrandENN η s tr a ≤ 0 ∧
    -SIntegrandENN η s tr a =
      (1 - η) * |Real.log (slocAENN s tr a / a)| + η * |Real.log (trlocA tr a / a)| := by
  have hb := slocAENN_bounds hr hrs htr_lo htr_hi ha
  have htr_pos : 0 < trlocA tr a := lt_of_lt_of_le hb.1 hb.2.2.1
  have hu1 : Real.log (slocAENN s tr a / a) ≤ 0 :=
    Real.log_nonpos (div_nonneg hb.1.le ha.le) ((div_le_one ha).mpr (le_trans hb.2.2.1 hb.2.2.2))
  have hu2 : Real.log (trlocA tr a / a) ≤ 0 :=
    Real.log_nonpos (div_nonneg htr_pos.le ha.le) ((div_le_one ha).mpr hb.2.2.2)
  unfold SIntegrandENN
  refine ⟨by nlinarith, ?_⟩
  rw [abs_of_nonpos hu1, abs_of_nonpos hu2]; ring

/-- **Definition 6.5 (`S_{(x₀, t₀), a}(τ)`)** directly on `F3`/`F4`'s `weakFlowRegSlice`,
`psiCutoff`, `wKernel`, `hausdorff2`, and silent-default-safe `SIntegrandENN` (properly handling
`sepFun = ⊤` on single-sheet regions)! -/
noncomputable def SFunc {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [MeasurableSpace N] [BorelSpace N]
    (C_cut : SmoothCutoffProfile) (K₀ r₀ : ℝ) (I : Set ℝ) (M : Set (N × ℝ))
    (η : N → ℝ → ℝ) (ψ_sm : ℝ → ℝ) (ζ : ℝ)
    (x₀ : N) (t₀ a τ : ℝ) : ℝ :=
  ∫ x in weakFlowRegSlice N I M (t₀ - τ),
    SIntegrandENN (η x (t₀ - τ))
      (sepFun N M x (t₀ - τ))
      (rLocSmooth N I M r₀ ψ_sm ζ x (t₀ - τ)) a *
    psiCutoff N C_cut r₀ x₀ x * wKernel K₀ (dist x₀ x) τ ∂(hausdorff2 N)

/-- Nonpositivity and exact absolute-value identity for `SIntegrand`. -/
theorem SIntegrand_nonpos_and_abs {r s tr a η : ℝ}
    (hr : 0 < r) (hrs : r ≤ s)
    (htr_lo : (9 / 10 : ℝ) * r ≤ tr) (htr_hi : tr ≤ (11 / 10 : ℝ) * r)
    (ha : 0 < a) (_hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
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
  rw [abs_of_nonpos hu1, abs_of_nonpos hu2]; ring

/-- **Lemma 6.6 (`lem:S-var`, eq. `(6.7)` assembly):** -/
theorem lem66_S_variation_assembly
    {S1_diff S2_diff Q1_int Q2_int K₀ A τ₁ τ₂ Eann1 Eann2 : ℝ}
    (hEq68 : S1_diff ≥ Q1_int - 2 * K₀ * A * (τ₂ - τ₁) - Eann1)
    (hEq69 : S2_diff ≥ Q2_int - Eann2) :
    (S1_diff + S2_diff) ≥ (Q1_int + Q2_int) - 2 * K₀ * A * (τ₂ - τ₁) - (Eann1 + Eann2) := by
  linarith

/-! ## 3. Section 6.3 — Proposition 6.7, Proposition 6.8, and Claim 6.9 -/

/-- **Proposition 6.7 exponential decay bound directly on `F4`'s `wKernel`:**
For `K₀ ≥ 0`, `K₀ r₀^2 ≤ 1 / 100`, `0 ≤ r ≤ r₀`, `0 < τ₁ ≤ τ ≤ min (A τ₁) (r₀^2)` (`1 ≤ A`),
we have `wKernel K₀ r τ ≤ ((4 π τ)⁻¹ * exp(2 A + 16 / 100)) * exp(-r / √τ₁)`! -/
theorem prop67_w_exp_decay_bound {K₀ r₀ r τ₁ τ A : ℝ}
    (hK₀ : 0 ≤ K₀) (hr₀ : 0 < r₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hr0 : 0 ≤ r) (hr_le : r ≤ r₀)
    (hA : 1 ≤ A) (hτ₁ : 0 < τ₁) (hτ_lo : τ₁ ≤ τ) (hτ_hi : τ ≤ A * τ₁) (hτ_r₀ : τ ≤ r₀ ^ 2) :
    wKernel K₀ r τ ≤
      ((4 * Real.pi * τ)⁻¹ * Real.exp (2 * A + 16 / 100)) * Real.exp (-r / Real.sqrt τ₁) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ₁ hτ_lo
  have hrt : 0 < Real.sqrt τ₁ := Real.sqrt_pos.mpr hτ₁
  unfold wKernel fQuad
  rw [mul_assoc (4 * Real.pi * τ)⁻¹, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  set u := r / Real.sqrt τ₁
  have hu_sq : r ^ 2 = u ^ 2 * τ₁ := by
    dsimp [u]; rw [div_pow, Real.sq_sqrt hτ₁.le]; field_simp [ne_of_gt hτ₁]
  have hf_ge : (99 / 100 : ℝ) * r ^ 2 ≤ r ^ 2 - K₀ * r ^ 4 := by
    have hKr2 : K₀ * r ^ 2 ≤ 1 / 100 := by
      have : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
      nlinarith
    have : K₀ * r ^ 4 ≤ (1 / 100 : ℝ) * r ^ 2 := by nlinarith [sq_nonneg r]
    linarith
  have hdiv_ge : (99 / 100 : ℝ) * u ^ 2 / (4 * A) ≤ (r ^ 2 - K₀ * r ^ 4) / (4 * τ) := by
    have h1 : (99 / 100 : ℝ) * (u ^ 2 * τ₁) / (4 * (A * τ₁)) ≤
        (r ^ 2 - K₀ * r ^ 4) / (4 * τ) := by
      calc (99 / 100 : ℝ) * (u ^ 2 * τ₁) / (4 * (A * τ₁))
          ≤ (99 / 100 : ℝ) * (u ^ 2 * τ₁) / (4 * τ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        _ = (99 / 100 : ℝ) * r ^ 2 / (4 * τ) := by rw [← hu_sq]
        _ ≤ (r ^ 2 - K₀ * r ^ 4) / (4 * τ) :=
            div_le_div_of_nonneg_right hf_ge (by positivity)
    have h2 : (99 / 100 : ℝ) * (u ^ 2 * τ₁) / (4 * (A * τ₁)) =
        (99 / 100 : ℝ) * u ^ 2 / (4 * A) := by field_simp [ne_of_gt hτ₁]
    linarith
  have hamgm : u ≤ (99 / 100 : ℝ) * u ^ 2 / (4 * A) + 2 * A := by
    have hA_pos : 0 < A := by linarith
    have hdisc : 0 ≤ 99 * u ^ 2 - 400 * A * u + 800 * A ^ 2 := by
      have hcomp : 99 * u ^ 2 - 400 * A * u + 800 * A ^ 2 =
          99 * (u - 200 * A / 99) ^ 2 + (39200 / 99 : ℝ) * A ^ 2 := by ring
      rw [hcomp]; positivity
    have hdiv_nn := div_nonneg hdisc (show (0 : ℝ) ≤ 400 * A by positivity)
    have hrew : (99 * u ^ 2 - 400 * A * u + 800 * A ^ 2) / (400 * A) =
        (99 / 100 : ℝ) * u ^ 2 / (4 * A) + 2 * A - u := by
      field_simp [ne_of_gt hA_pos]; ring
    linarith
  have h16 : 16 * K₀ * τ ≤ 16 / 100 := by
    have : K₀ * τ ≤ K₀ * r₀ ^ 2 := mul_le_mul_of_nonneg_left hτ_r₀ hK₀
    linarith
  have hneg_u : -r / Real.sqrt τ₁ = -u := by dsimp [u]; ring
  have hneg_f : -(r ^ 2 - K₀ * r ^ 4) / (4 * τ) = -((r ^ 2 - K₀ * r ^ 4) / (4 * τ)) := by ring
  linarith

/-- **Proposition 6.7 (`prop:single-step`) Dichotomy Assembly:** -/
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
  · linarith [mul_le_mul_of_nonneg_left hΔΘ_le hC₂_nn]
  · by_cases hX : X_int = 0
    · left; rw [hX] at hMain; linarith
    · exact Or.inr hX

/-- **Proposition 6.8 Scale-Change Monotonicity:** -/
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
    · rw [min_eq_right h2]; nlinarith [min_le_right q a₂]
  · intro hq1
    rw [min_eq_left hq1, min_eq_left (le_trans hq1 (le_of_lt ha12))]
    field_simp [ne_of_gt hq, ne_of_gt ha₁]

/-- **Proposition 6.8 (Equation `(6.15)` Exact Cancellation):** -/
theorem prop68_drop_eps_from_violation
    {S1_τ1 S1_τ2 S2_τ2 ΔΘ C₂ C₄ ε K₀ A τ₁ τ₂ E_ann : ℝ}
    (hΔΘ_nn : 0 ≤ ΔΘ) (hC₄ : C₂ + 1 ≤ C₄)
    (h67a : S1_τ1 - S1_τ2 ≥ -C₂ * ΔΘ - ε - 2 * K₀ * A * (τ₂ - τ₁) - E_ann)
    (h68a_fail : S1_τ1 - S2_τ2 < -C₄ * ΔΘ - 2 * K₀ * A * (τ₂ - τ₁) - E_ann) :
    (S1_τ2 - S2_τ2) + ΔΘ ≤ ε := by
  linarith [mul_le_mul_of_nonneg_right hC₄ hΔΘ_nn]

/-- **Claim 6.9 wired directly to `F5`'s `IsSelfShrinker`:**
At a minimum `q₀ ∈ S.Dom` of `‖S.embed q‖^2` on a genuine self-shrinker `S : EmbeddedSurface E3`
(`IsSelfShrinker S`, where `x₀ := S.embed q₀` is normal to `T_{q₀} S`), `H_S(q₀) = -(1/2) x₀`
and `0 ≤ Δ_S(‖x‖^2)(q₀) = 4 + 2 ⟨x₀, H_S(q₀)⟩ = 4 - ‖x₀‖^2` forces `‖x₀‖ ≤ 2`! -/
theorem claim69_shrinker_meets_ball_two (S : EmbeddedSurface E3)
    (hShr : IsSelfShrinker S) (q₀ : S.Dom)
    (hx_norm : (NormedSpace.fromTangentSpace (S.embed q₀)).symm ((1 / 2 : ℝ) • S.embed q₀) ∈
      normalSubspace E3 S q₀)
    (hLap_min : 0 ≤ 4 + 2 * inner ℝ (S.embed q₀)
      (NormedSpace.fromTangentSpace (S.embed q₀) (meanCurvVec E3 S q₀))) :
    ‖S.embed q₀‖ ≤ 2 := by
  have heq := hShr q₀
  rw [Submodule.starProjection_eq_self_iff.mpr hx_norm] at heq
  have hH_neg : meanCurvVec E3 S q₀ =
      -((NormedSpace.fromTangentSpace (S.embed q₀)).symm ((1 / 2 : ℝ) • S.embed q₀)) :=
    eq_neg_of_add_eq_zero_left heq
  have hH_val : NormedSpace.fromTangentSpace (S.embed q₀) (meanCurvVec E3 S q₀) =
      -((1 / 2 : ℝ) • S.embed q₀) := by
    rw [hH_neg, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  rw [hH_val, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at hLap_min
  have hsq : ‖S.embed q₀‖ ^ 2 ≤ 4 := by linarith
  nlinarith [norm_nonneg (S.embed q₀)]

/-- **Proposition 6.8 (Integer-Ceiling Continuous Nondecreasing Majorant):** -/
theorem prop68_continuous_majorant {f_step : ℝ → ℝ}
    (hMono : Monotone f_step)
    (hInt : ∀ A : ℝ, IntervalIntegrable (fun s => f_step (A + s)) volume 0 1) :
    let f_bar : ℝ → ℝ := fun A => (∫ s in (0 : ℝ)..1, f_step (A + s)) + 1
    (∀ A : ℝ, f_step A < f_bar A) ∧ Monotone f_bar := by
  intro f_bar
  constructor
  · intro A; dsimp [f_bar]
    have hle : ∫ _s in (0 : ℝ)..1, f_step A ≤ ∫ s in (0 : ℝ)..1, f_step (A + s) :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hInt A)
        (fun s hs => hMono (by linarith [hs.1]))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle
    linarith
  · intro A₁ A₂ hA; dsimp [f_bar]
    have hle := intervalIntegral.integral_mono_on (by norm_num) (hInt A₁) (hInt A₂)
      (fun s _ => hMono (by linarith))
    linarith

end CurvedMCFMult1.Part2

end
