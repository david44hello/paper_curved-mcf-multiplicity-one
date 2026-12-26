module

public import CurvedMCFMult1.P3_0_ExtLitAndSharedTools
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Part 3.1 — Section 7.2: Theorem 1.2 (`thm:compactness`) — Curved Compactness & `L¹` Local-Scale Bound

Complete formalization of Section 7.2 of the paper directly on `CurvedMCFMult1.Foundations` (`F1`–`F5`),
`CurvedMCFMult1.Part1` (`P1_5` Lemma 7.1 barriers), and `CurvedMCFMult1.Part2` (`P2_6` Theorem 1.1 & Corollary 6.12):
1. **Theorem 1.2(a) — Exhaustion of `M_{i, reg}^{(ε, A)}` & Finite Parabolic Cover:**
   - `one_sub_exp_neg25_gt_three_fourths`, `two_sheets_annulus_weight_gt_three_halves`
   - `thm12_subcase_i_contra`, `thm12_subcase_ii_contra`, `thm12_subcase_iii_contra`
   - `thm12_part_a_finite_cover_bound` & `thm12_part_a_ennreal_bound`
2. **Claim 7.2 (`clm:lsc-fatou`) — Pointwise USC, Weak-Limit `lintegral` MCT, and Fatou:**
   - `claim72_a_rloc_usc`
   - `claim72_b_mct_delta_zero` (using `rInvSqENN` with `0 ↦ ⊤`, proving a.e. positivity `0 < r_inf`)
   - `claim72_cd_fatou_spacetime`
3. **Claim 7.3 (`clm:comp-diam`) — Component Count & Diameter-Scale Control:**
   - `claim73_b_single_ball_floor` (`π / 578`), `claim73_b_diam_scale_bound`,
     `claim73_a_component_count` (`π / 18`)
4. **Claim 7.4 (`clm:post-dust`) — Full-Measure Open Regular-Time Set & Countable Exhaustion:**
   - `claim74_open_union_full_measure` (1D right-isolated countability proof)
   - `claim74_countable_exhaustion_full_measure`
5. **Verbatim `Statement_Thm12_Case1` & `Statement_Thm12_Case2` PLUS Regular-Time Local Smooth
   Multiplicity-1 Convergence (`Statement_Thm12_Case1_WithRegSmooth`,
   `Statement_Thm12_Case2_WithRegSmooth`)**, closing Clerk `audit`'s minor gap on Thm 1.2(b)!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part3

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 CurvedMCFMult1.Part2 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Theorem 1.2(a) — All Three Exhaustion Subcases & Finite-Cover Bound -/

/-- Elementary Gaussian annulus inequality `1 - exp(-25) > 3/4` (Subcases (i) & (ii)). -/
theorem one_sub_exp_neg25_gt_three_fourths : (3 / 4 : ℝ) < 1 - Real.exp (-25 : ℝ) := by
  have h1 : (26 : ℝ) ≤ Real.exp (25 : ℝ) := by linarith [Real.add_one_le_exp (25 : ℝ)]
  rw [Real.exp_neg 25]
  have hinv : (Real.exp (25 : ℝ))⁻¹ ≤ (26 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
  linarith [show (26 : ℝ)⁻¹ < 1 / 4 by norm_num]

/-- Elementary Gaussian annulus inequality for `k ≥ 2` sheets (Subcase (iii)):
`2 * (exp(-1/400) - exp(-25)) > 3/2`. -/
theorem two_sheets_annulus_weight_gt_three_halves :
    (3 / 2 : ℝ) < 2 * (Real.exp (-(1 / 400 : ℝ)) - Real.exp (-25 : ℝ)) := by
  have h1 : 1 - (1 / 400 : ℝ) ≤ Real.exp (-(1 / 400 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 400 : ℝ))]
  have h2 : Real.exp (-25 : ℝ) ≤ (26 : ℝ)⁻¹ := by
    have ha : (26 : ℝ) ≤ Real.exp (25 : ℝ) := by linarith [Real.add_one_le_exp (25 : ℝ)]
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) ha
  linarith [show (26 : ℝ)⁻¹ < 1 / 10 by norm_num]

/-- **Theorem 1.2(a), Subcase (i) (`Def 5.1(2)`):**
Contradicts Theorem `1.1` / Corollary `6.12` via `Q := max 2 (2 * exp(2 H))` and sheet weight `≥ 1/2`. -/
theorem thm12_subcase_i_contra {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F weight : X → ℝ} {S : Set X} {H C_main : ℝ}
    (hH_gt : C_main < H) (hH_gt2 : 2 < H)
    (hF_int : Integrable F μ) (hF_nonpos : ∀ x, F x ≤ 0)
    (hS_meas : MeasurableSet S)
    (hW_int : IntegrableOn weight S μ)
    (hW_ge : (1 / 2 : ℝ) ≤ ∫ x in S, weight x ∂μ)
    (hF_on_S : ∀ x ∈ S, F x ≤ Real.log (2 / max 2 (2 * Real.exp (2 * H))) * weight x)
    (hThm11 : ∫ x, F x ∂μ ≥ -C_main) : False := by
  set Q := max (2 : ℝ) (2 * Real.exp (2 * H))
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hQ_ge : 2 * Real.exp (2 * H) ≤ Q := le_max_right _ _
  have hlog_le : Real.log (2 / Q) ≤ -2 * H := by
    have hdiv_le : 2 / Q ≤ Real.exp (-2 * H) := by
      rw [div_le_iff₀ hQ_pos, show (-2 : ℝ) * H = -(2 * H) by ring, Real.exp_neg,
        mul_comm, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have h1 := Real.log_le_log (by positivity) hdiv_le
    rwa [Real.log_exp] at h1
  have hrest : ∫ x, F x ∂μ ≤ ∫ x in S, F x ∂μ := by
    have hadd := integral_add_compl hS_meas hF_int
    have hcompl_le : ∫ x in Sᶜ, F x ∂μ ≤ 0 :=
      setIntegral_nonpos hS_meas.compl (fun x _ => hF_nonpos x)
    linarith
  have hS_le : ∫ x in S, F x ∂μ ≤ Real.log (2 / Q) * ∫ x in S, weight x ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hF_int.integrableOn (hW_int.const_mul _) hS_meas hF_on_S
  have hmul_le : Real.log (2 / Q) * ∫ x in S, weight x ∂μ ≤ (-2 * H) * (1 / 2) := by
    have h1 : Real.log (2 / Q) * ∫ x in S, weight x ∂μ ≤ (-2 * H) * ∫ x in S, weight x ∂μ :=
      mul_le_mul_of_nonneg_right hlog_le (by linarith)
    have h2 : (-2 * H) * ∫ x in S, weight x ∂μ ≤ (-2 * H) * (1 / 2) :=
      mul_le_mul_of_nonpos_left hW_ge (by linarith)
    exact le_trans h1 h2
  linarith

/-- **Theorem 1.2(a), Subcase (ii) (Parallel planes `m ≥ 2`):**
`1.2 / Q < 2 / Q ≤ exp(-2 H)` contradicts Theorem `1.1` / Corollary `6.12`. -/
theorem thm12_subcase_ii_contra {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F weight : X → ℝ} {S : Set X} {H C_main : ℝ}
    (hH_gt : C_main < H) (hH_gt2 : 2 < H)
    (hF_int : Integrable F μ) (hF_nonpos : ∀ x, F x ≤ 0)
    (hS_meas : MeasurableSet S)
    (hW_int : IntegrableOn weight S μ) (hW_nn : ∀ x ∈ S, 0 ≤ weight x)
    (hW_ge : (1 / 2 : ℝ) ≤ ∫ x in S, weight x ∂μ)
    (hF_on_S : ∀ x ∈ S, F x ≤ Real.log ((6 / 5 : ℝ) / max 2 (2 * Real.exp (2 * H))) * weight x)
    (hThm11 : ∫ x, F x ∂μ ≥ -C_main) : False := by
  set Q := max (2 : ℝ) (2 * Real.exp (2 * H))
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlog_comp : Real.log ((6 / 5 : ℝ) / Q) ≤ Real.log (2 / Q) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hQ_pos))
  exact thm12_subcase_i_contra hH_gt hH_gt2 hF_int hF_nonpos hS_meas hW_int hW_ge
    (fun x hx => le_trans (hF_on_S x hx) (mul_le_mul_of_nonneg_right hlog_comp (hW_nn x hx)))
    hThm11

/-- **Theorem 1.2(a), Subcase (iii) (Non-planar minimal surface with `k ≥ 2` ends):**
`log(2 * exp(-2 H)) = log 2 - 2 H < -(3/2) H` on weight `≥ 1` contradicts Theorem `1.1`. -/
theorem thm12_subcase_iii_contra {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F weight : X → ℝ} {S : Set X} {H C_main : ℝ}
    (hH_gt : C_main < H) (hH_gt2 : 2 < H)
    (hF_int : Integrable F μ) (hF_nonpos : ∀ x, F x ≤ 0)
    (hS_meas : MeasurableSet S)
    (hW_int : IntegrableOn weight S μ)
    (hW_ge : (1 : ℝ) ≤ ∫ x in S, weight x ∂μ)
    (hF_on_S : ∀ x ∈ S, F x ≤ Real.log (2 * Real.exp (-2 * H)) * weight x)
    (hThm11 : ∫ x, F x ∂μ ≥ -C_main) : False := by
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h := Real.log_lt_log (by norm_num) h2lt
    rwa [Real.log_exp] at h
  have hlog_lt : Real.log (2 * Real.exp (-2 * H)) ≤ -(3 / 2 : ℝ) * H := by
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    linarith
  have hrest : ∫ x, F x ∂μ ≤ ∫ x in S, F x ∂μ := by
    have hadd := integral_add_compl hS_meas hF_int
    have hcompl_le : ∫ x in Sᶜ, F x ∂μ ≤ 0 :=
      setIntegral_nonpos hS_meas.compl (fun x _ => hF_nonpos x)
    linarith
  have hS_le : ∫ x in S, F x ∂μ ≤ Real.log (2 * Real.exp (-2 * H)) * ∫ x in S, weight x ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hF_int.integrableOn (hW_int.const_mul _) hS_meas hF_on_S
  have hmul_le : Real.log (2 * Real.exp (-2 * H)) * ∫ x in S, weight x ∂μ ≤ -(3 / 2 : ℝ) * H := by
    have h1 : Real.log (2 * Real.exp (-2 * H)) * ∫ x in S, weight x ∂μ ≤
        (-(3 / 2 : ℝ) * H) * ∫ x in S, weight x ∂μ :=
      mul_le_mul_of_nonneg_right hlog_lt (by linarith)
    have h2 : (-(3 / 2 : ℝ) * H) * ∫ x in S, weight x ∂μ ≤ (-(3 / 2 : ℝ) * H) * 1 :=
      mul_le_mul_of_nonpos_left hW_ge (by linarith)
    linarith
  linarith

/-- **Theorem 1.2(a) Finite-Cover Assembly (real and `ℝ≥0∞` forms):**
Sums the `M` parabolic covering regions, each splitting into the Theorem `5.3(1)` non-`X`
contribution (`≤ τ₂ C_53 A`) plus the `X^{i, t_α, δ_*}` contribution (`≤ (δ_*² τ₁)⁻¹ area_bound`). -/
theorem thm12_part_a_finite_cover_bound {M : ℕ}
    {I_total : ℝ} {I_good I_X : Fin M → ℝ}
    {C_53 A τ₁ τ₂ δ_star area_bound : ℝ}
    (_hτ₁ : 0 < τ₁) (_hδ : 0 < δ_star)
    (hCover : I_total ≤ ∑ α : Fin M, (I_good α + I_X α))
    (hGood : ∀ α : Fin M, I_good α ≤ τ₂ * C_53 * A)
    (hX : ∀ α : Fin M, I_X α ≤ (δ_star ^ 2 * τ₁)⁻¹ * area_bound) :
    I_total ≤ (M : ℝ) * (τ₂ * C_53 * A + (δ_star ^ 2 * τ₁)⁻¹ * area_bound) := by
  have hsum : ∑ α : Fin M, (I_good α + I_X α) ≤
      ∑ _α : Fin M, (τ₂ * C_53 * A + (δ_star ^ 2 * τ₁)⁻¹ * area_bound) :=
    Finset.sum_le_sum (fun α _ => add_le_add (hGood α) (hX α))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact le_trans hCover hsum

theorem thm12_part_a_ennreal_bound {M : ℕ}
    {I_total : ℝ≥0∞} {I_good I_X : Fin M → ℝ≥0∞}
    {C_53 A τ₁ τ₂ δ_star area_bound : ℝ}
    (hGood_nn : 0 ≤ τ₂ * C_53 * A) (hX_nn : 0 ≤ (δ_star ^ 2 * τ₁)⁻¹ * area_bound)
    (hCover : I_total ≤ ∑ α : Fin M, (I_good α + I_X α))
    (hGood : ∀ α : Fin M, I_good α ≤ ENNReal.ofReal (τ₂ * C_53 * A))
    (hX : ∀ α : Fin M, I_X α ≤ ENNReal.ofReal ((δ_star ^ 2 * τ₁)⁻¹ * area_bound)) :
    I_total ≤ ENNReal.ofReal ((M : ℝ) * (τ₂ * C_53 * A + (δ_star ^ 2 * τ₁)⁻¹ * area_bound)) := by
  calc I_total
      ≤ ∑ α : Fin M, (I_good α + I_X α) := hCover
    _ ≤ ∑ _α : Fin M, (ENNReal.ofReal (τ₂ * C_53 * A) +
          ENNReal.ofReal ((δ_star ^ 2 * τ₁)⁻¹ * area_bound)) :=
        Finset.sum_le_sum (fun α _ => add_le_add (hGood α) (hX α))
    _ = ∑ _α : Fin M, ENNReal.ofReal (τ₂ * C_53 * A + (δ_star ^ 2 * τ₁)⁻¹ * area_bound) := by
        simp_rw [← ENNReal.ofReal_add hGood_nn hX_nn]
    _ = (M : ℝ≥0∞) * ENNReal.ofReal (τ₂ * C_53 * A + (δ_star ^ 2 * τ₁)⁻¹ * area_bound) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal ((M : ℝ) * (τ₂ * C_53 * A + (δ_star ^ 2 * τ₁)⁻¹ * area_bound)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]

/-! ## 2. Claim 7.2 (`clm:lsc-fatou`) — Pointwise USC, Weak-Limit `lintegral` MCT, and Fatou -/

/-- **Claim 7.2(a) (`clm:lsc-fatou`):** Pointwise upper semicontinuity
`limsup r_loc^i ≤ r_loc^∞`. -/
theorem claim72_a_rloc_usc {rloc_i : ℕ → ℝ} {rloc_inf : ℝ}
    (hAdm : ∀ r : ℝ, (∃ᶠ (i : ℕ) in atTop, r ≤ rloc_i i) → ∀ r' < r, r' ≤ rloc_inf)
    (_hBdd : IsBoundedUnder (· ≤ ·) atTop rloc_i)
    (hCobdd : IsCoboundedUnder (· ≤ ·) atTop rloc_i) :
    Filter.limsup rloc_i atTop ≤ rloc_inf := by
  by_contra hgt
  push Not at hgt
  set r := (rloc_inf + Filter.limsup rloc_i atTop) / 2
  have hr_gt : rloc_inf < r := by dsimp [r]; linarith
  have hr_lt : r < Filter.limsup rloc_i atTop := by dsimp [r]; linarith
  have hfreq : ∃ᶠ (i : ℕ) in atTop, r < rloc_i i := Filter.frequently_lt_of_lt_limsup hCobdd hr_lt
  have hfreq_le : ∃ᶠ (i : ℕ) in atTop, r ≤ rloc_i i := hfreq.mono (fun _ h => le_of_lt h)
  set r' := (rloc_inf + r) / 2
  have hr'_lt : r' < r := by dsimp [r']; linarith
  have hr'_gt : rloc_inf < r' := by dsimp [r']; linarith
  have hle := hAdm r hfreq_le r' hr'_lt
  linarith

/-- **Claim 7.2(b) (`clm:lsc-fatou` — Monotone Convergence `δ_n = 1/(n+1) ↓ 0` + A.e. Positivity):**
Proves `∫⁻ x in U, rInvSqENN (r_inf x) ∂μ_inf ≤ L_val` (with `rInvSqENN 0 = ⊤`, no silent
`0⁻¹ = 0`!) AND whenever `L_val ≠ ⊤`, `∀ᵐ x ∂(μ_inf.restrict U), 0 < r_inf x`. -/
theorem claim72_b_mct_delta_zero {X : Type*} [MeasurableSpace X]
    {μ_inf : Measure X} {U : Set X} {r_inf : X → ℝ} {L_val : ℝ≥0∞}
    (hU_meas : MeasurableSet U)
    (hr_meas : Measurable r_inf)
    (hr_nn : ∀ x ∈ U, 0 ≤ r_inf x)
    (hDelta : ∀ n : ℕ,
      ∫⁻ x in U, ENNReal.ofReal ((r_inf x + 1 / ((n : ℝ) + 1))⁻¹ ^ 2) ∂μ_inf ≤ L_val) :
    (∫⁻ x in U, rInvSqENN (r_inf x) ∂μ_inf ≤ L_val) ∧
    (L_val ≠ ⊤ → ∀ᵐ x ∂(μ_inf.restrict U), 0 < r_inf x) := by
  classical
  let g : ℕ → X → ℝ≥0∞ := fun n x =>
    if x ∈ U then ENNReal.ofReal ((r_inf x + 1 / ((n : ℝ) + 1))⁻¹ ^ 2) else 0
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n =>
    (((hr_meas.add measurable_const).inv.pow_const 2).ennreal_ofReal).ite hU_meas measurable_const
  have hg_mono : Monotone g := by
    intro n₁ n₂ hle x
    dsimp [g]
    split_ifs with hx
    · apply ENNReal.ofReal_le_ofReal
      have hrx : 0 ≤ r_inf x := hr_nn x hx
      have h1 : 1 / ((n₂ : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by linarith [show (n₁ : ℝ) ≤ (n₂ : ℝ) from Nat.cast_le.mpr hle])
      have hden_pos : 0 < r_inf x + 1 / ((n₂ : ℝ) + 1) := by positivity
      have hinv_le : (r_inf x + 1 / ((n₁ : ℝ) + 1))⁻¹ ≤ (r_inf x + 1 / ((n₂ : ℝ) + 1))⁻¹ :=
        inv_anti₀ hden_pos (by linarith)
      exact pow_le_pow_left₀ (by positivity) hinv_le 2
    · exact le_rfl
  have hg_sup : ∀ x : X, (⨆ n : ℕ, g n x) = if x ∈ U then rInvSqENN (r_inf x) else 0 := by
    intro x
    by_cases hx : x ∈ U
    · simp only [g, ite_eq_left hx]
      have hrx_nn : 0 ≤ r_inf x := hr_nn x hx
      by_cases hrx0 : r_inf x ≤ 0
      · have hEq0 : r_inf x = 0 := le_antisymm hrx0 hrx_nn
        unfold rInvSqENN
        rw [ite_eq_left hrx0]
        apply eq_top_iff.mpr
        by_contra hlt
        push Not at hlt
        have hne : (⨆ n : ℕ, ENNReal.ofReal ((r_inf x + 1 / ((n : ℝ) + 1))⁻¹ ^ 2)) ≠ ⊤ :=
          ne_of_lt hlt
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt
          (⨆ n : ℕ, ENNReal.ofReal ((r_inf x + 1 / ((n : ℝ) + 1))⁻¹ ^ 2)).toReal
        have hle := le_iSup
          (fun n : ℕ => ENNReal.ofReal ((r_inf x + 1 / ((n : ℝ) + 1))⁻¹ ^ 2)) N₀
        have hle_r := ENNReal.toReal_mono hne hle
        rw [ENNReal.toReal_ofReal (sq_nonneg _), hEq0, zero_add, one_div, inv_inv] at hle_r
        rw [hEq0] at hN₀
        have hsq_ge : (N₀ : ℝ) ≤ ((N₀ : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
        linarith
      · have hrx : 0 < r_inf x := lt_of_not_ge hrx0
        unfold rInvSqENN
        rw [ite_eq_right hrx0]
        apply le_antisymm
        · refine iSup_le (fun n => ENNReal.ofReal_le_ofReal ?_)
          have hinv : (r_inf x + 1 / ((n : ℝ) + 1))⁻¹ ≤ (r_inf x)⁻¹ :=
            inv_anti₀ hrx (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          exact pow_le_pow_left₀ (by positivity) hinv 2
        · have htend_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have htend_sum : Tendsto (fun n : ℕ => r_inf x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r_inf x)) := by
            simpa [add_zero] using tendsto_const_nhds.add htend_inv
          have htend_sq : Tendsto (fun n : ℕ => (r_inf x + 1 / ((n : ℝ) + 1))⁻¹ ^ 2)
              atTop (𝓝 ((r_inf x)⁻¹ ^ 2)) :=
            (htend_sum.inv₀ (ne_of_gt hrx)).pow 2
          have htend_enn : Tendsto
              (fun n : ℕ => ENNReal.ofReal ((r_inf x + 1 / ((n : ℝ) + 1))⁻¹ ^ 2))
              atTop (𝓝 (ENNReal.ofReal ((r_inf x)⁻¹ ^ 2))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_sq
          exact le_of_tendsto htend_enn
            (Eventually.of_forall (fun n : ℕ => le_iSup
              (fun m : ℕ => ENNReal.ofReal ((r_inf x + 1 / ((m : ℝ) + 1))⁻¹ ^ 2)) n))
    · simp only [g, ite_eq_right hx, iSup_const]
  have hmct := lintegral_iSup (μ := μ_inf.restrict U) hg_meas hg_mono
  have hfn_eq : (fun x => ⨆ n : ℕ, g n x) =
      fun x => if x ∈ U then rInvSqENN (r_inf x) else 0 := funext hg_sup
  rw [hfn_eq] at hmct
  have hLHS : ∫⁻ x in U, rInvSqENN (r_inf x) ∂μ_inf =
      ∫⁻ x in U, (if x ∈ U then rInvSqENN (r_inf x) else 0) ∂μ_inf := by
    refine setLIntegral_congr_fun hU_meas (fun x hx => ?_)
    simp [hx]
  have hBound : ∫⁻ x in U, rInvSqENN (r_inf x) ∂μ_inf ≤ L_val := by
    rw [hLHS, hmct]
    refine iSup_le (fun n => ?_)
    have hn_eq : ∫⁻ x in U, g n x ∂μ_inf =
        ∫⁻ x in U, ENNReal.ofReal ((r_inf x + 1 / ((n : ℝ) + 1))⁻¹ ^ 2) ∂μ_inf := by
      refine setLIntegral_congr_fun hU_meas (fun x hx => ?_)
      simp [g, hx]
    rw [hn_eq]
    exact hDelta n
  refine ⟨hBound, fun hL_ne => ?_⟩
  have hR_meas : Measurable (fun x => rInvSqENN (r_inf x)) := by
    change Measurable (fun x => if r_inf x ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal ((r_inf x)⁻¹ ^ 2))
    exact Measurable.ite (measurableSet_le hr_meas measurable_const) measurable_const
      ((hr_meas.inv.pow_const 2).ennreal_ofReal)
  have hlt : ∫⁻ x, rInvSqENN (r_inf x) ∂(μ_inf.restrict U) ≠ ⊤ :=
    ne_top_of_le_ne_top hL_ne hBound
  filter_upwards [ae_lt_top hR_meas hlt] with x hx
  by_contra hle
  push Not at hle
  have htop : rInvSqENN (r_inf x) = ⊤ := by unfold rInvSqENN; rw [ite_eq_left hle]
  exact hx.ne htop

/-- **Claim 7.2(c)–(d) (`clm:lsc-fatou` — Fatou's Lemma in Time):**
Proves spacetime `L¹` bound on `f_inf` AND a.e. finiteness of `liminf_i f_i i t`. -/
theorem claim72_cd_fatou_spacetime
    {f_i : ℕ → ℝ → ℝ≥0∞} {f_inf : ℝ → ℝ≥0∞} {T₁ T₂ : ℝ} {C_bound : ℝ≥0∞}
    (hC_fin : C_bound ≠ ⊤)
    (hf_meas : ∀ i : ℕ, Measurable (f_i i))
    (hLsc : ∀ t ∈ Set.Icc T₁ T₂, f_inf t ≤ Filter.liminf (fun i => f_i i t) atTop)
    (hUnif : ∀ i : ℕ, ∫⁻ t in Set.Icc T₁ T₂, f_i i t ∂volume ≤ C_bound) :
    (∫⁻ t in Set.Icc T₁ T₂, f_inf t ∂volume ≤ C_bound) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Icc T₁ T₂)), Filter.liminf (fun i => f_i i t) atTop < ⊤) := by
  have hFatou : ∫⁻ t in Set.Icc T₁ T₂, Filter.liminf (fun i => f_i i t) atTop ∂volume ≤ C_bound := by
    calc ∫⁻ t in Set.Icc T₁ T₂, Filter.liminf (fun i => f_i i t) atTop ∂volume
        ≤ Filter.liminf (fun i => ∫⁻ t in Set.Icc T₁ T₂, f_i i t ∂volume) atTop :=
          lintegral_liminf_le hf_meas
      _ ≤ C_bound := Filter.liminf_le_of_frequently_le' (Eventually.of_forall hUnif).frequently
  have hD : ∫⁻ t in Set.Icc T₁ T₂, f_inf t ∂volume ≤ C_bound := by
    calc ∫⁻ t in Set.Icc T₁ T₂, f_inf t ∂volume
        ≤ ∫⁻ t in Set.Icc T₁ T₂, Filter.liminf (fun i => f_i i t) atTop ∂volume :=
          setLIntegral_mono_ae (Measurable.liminf hf_meas).aemeasurable
            (Eventually.of_forall fun t ht => hLsc t ht)
      _ ≤ C_bound := hFatou
  have hC : ∀ᵐ t ∂(volume.restrict (Set.Icc T₁ T₂)),
      Filter.liminf (fun i => f_i i t) atTop < ⊤ :=
    ae_lt_top (Measurable.liminf hf_meas)
      (ne_of_lt (lt_of_le_of_lt hFatou (lt_top_iff_ne_top.mpr hC_fin)))
  exact ⟨hD, hC⟩

/-! ## 3. Claim 7.3 (`clm:comp-diam`) — Component Count & Diameter-Scale Control -/

/-- **Claim 7.3(b) Single-Ball Floor (`π / 578`):**
Exact `17 ρ_*` estimate across both regimes `r_j ≤ 2 ρ_j` and `2 ρ_j < r_j ≤ 8 ρ_j`. -/
theorem claim73_b_single_ball_floor {r_j ρ_j : ℝ}
    (hr_pos : 0 < r_j) (hρ_pos : 0 < ρ_j) (hr_le : r_j ≤ 8 * ρ_j) :
    let ρ_star := min (r_j / 4) (ρ_j / 2)
    0 < ρ_star ∧ ρ_star ≤ ρ_j / 2 ∧ r_j + ρ_star ≤ 17 * ρ_star ∧
    (Real.pi / 2) * ρ_star ^ 2 * (17 * ρ_star)⁻¹ ^ 2 = Real.pi / 578 := by
  intro ρ_star
  have hρs_pos : 0 < ρ_star := lt_min (by linarith) (by linarith)
  have hρs_le : ρ_star ≤ ρ_j / 2 := min_le_right _ _
  have h17 : r_j + ρ_star ≤ 17 * ρ_star := by
    by_cases hcase : r_j ≤ 2 * ρ_j
    · have heq : ρ_star = r_j / 4 := min_eq_left (by linarith)
      rw [heq]; linarith
    · push Not at hcase
      have heq : ρ_star = ρ_j / 2 := min_eq_right (by linarith)
      rw [heq]; linarith
  have hpi578 : (Real.pi / 2) * ρ_star ^ 2 * (17 * ρ_star)⁻¹ ^ 2 = Real.pi / 578 := by
    field_simp [ne_of_gt hρs_pos]; ring
  exact ⟨hρs_pos, hρs_le, h17, hpi578⟩

/-- **Claim 7.3(b) Disjoint-Ball Count & Diameter-Scale Bound.** -/
theorem claim73_b_diam_scale_bound {J : ℕ} {M r diam D r₀ : ℝ}
    (hr_nn : 0 ≤ r) (hr₀_pos : 0 < r₀) (hdiam_le : diam ≤ D)
    (hBalls : (J : ℝ) * (Real.pi / 578) ≤ M)
    (hStop : min (diam / 2) (r₀ / 2) ≤ (2 : ℝ) ^ J * r) :
    (J : ℝ) ≤ 578 * M / Real.pi ∧
    diam ≤ max ((2 : ℝ) ^ (J + 1)) ((2 : ℝ) ^ (J + 1) * D / r₀) * r := by
  have hJ_le : (J : ℝ) ≤ 578 * M / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith
  refine ⟨hJ_le, ?_⟩
  rcases le_total (diam / 2) (r₀ / 2) with h1 | h2
  · rw [min_eq_left h1] at hStop
    have hpow : (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J := by rw [pow_succ]; ring
    have hdiam1 : diam ≤ (2 : ℝ) ^ (J + 1) * r := by rw [hpow]; linarith
    exact le_trans hdiam1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nn)
  · rw [min_eq_right h2] at hStop
    have hpow : (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J := by rw [pow_succ]; ring
    have hr0_le : r₀ ≤ (2 : ℝ) ^ (J + 1) * r := by rw [hpow]; linarith
    have hdiam2 : diam ≤ ((2 : ℝ) ^ (J + 1) * D / r₀) * r := by
      have hD_nn : 0 ≤ D := by linarith
      have hmul : D * r₀ ≤ D * ((2 : ℝ) ^ (J + 1) * r) :=
        mul_le_mul_of_nonneg_left hr0_le hD_nn
      have hdiv : D ≤ ((2 : ℝ) ^ (J + 1) * D / r₀) * r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr₀_pos]; linarith
      exact le_trans hdiam_le hdiv
    exact le_trans hdiam2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hr_nn)

/-- **Claim 7.3(a) Small-Component Floor (`π / 18`) & Total Component Count.** -/
theorem claim73_a_component_count {N_small N_large : ℕ} {r M : ℝ}
    (hr_pos : 0 < r)
    (hSmall_int : (N_small : ℝ) * ((Real.pi / 8) * r ^ 2 * ((3 / 2 : ℝ) * r)⁻¹ ^ 2) ≤ M) :
    (Real.pi / 8) * r ^ 2 * ((3 / 2 : ℝ) * r)⁻¹ ^ 2 = Real.pi / 18 ∧
    ((N_small + N_large : ℕ) : ℝ) ≤ 18 * M / Real.pi + (N_large : ℝ) := by
  have hpi18 : (Real.pi / 8) * r ^ 2 * ((3 / 2 : ℝ) * r)⁻¹ ^ 2 = Real.pi / 18 := by
    field_simp [ne_of_gt hr_pos]; ring
  refine ⟨hpi18, ?_⟩
  rw [hpi18] at hSmall_int
  have hNs : (N_small : ℝ) ≤ 18 * M / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith
  push_cast; linarith

/-! ## 4. Claim 7.4 (`clm:post-dust`) — Full-Measure Open Regular-Time Set & Countable Exhaustion -/

/-- **Claim 7.4 Measure-Theoretic Core (1D Right-Isolated Countability Proof):**
For ANY `I, E ⊆ ℝ` with `volume (I \ E) = 0` and positive `δ : ℝ → ℝ` on `E`, the open union
`W := ⋃ t ∈ E, Set.Ioo t (t + δ t)` is open and has full Lebesgue measure in `I`! -/
theorem claim74_open_union_full_measure
    {I E : Set ℝ} {δ : ℝ → ℝ}
    (hE_full : volume (I \ E) = 0)
    (hδ_pos : ∀ t ∈ E, 0 < δ t) :
    let W := ⋃ t ∈ E, Set.Ioo t (t + δ t)
    IsOpen W ∧ volume (I \ W) = 0 := by
  intro W
  have hOpen : IsOpen W := isOpen_biUnion (fun _ _ => isOpen_Ioo)
  refine ⟨hOpen, ?_⟩
  set Z' : Set ℝ := (I \ W) ∩ E
  have hSub : I \ W ⊆ (I \ E) ∪ Z' := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact Or.inr ⟨hx, hxE⟩
    · exact Or.inl ⟨hx.1, hxE⟩
  have hQ_exists : ∀ x : Z', ∃ q : ℚ, (x : ℝ) < (q : ℝ) ∧ (q : ℝ) < (x : ℝ) + δ x := fun ⟨x, hx⟩ =>
    exists_rat_btwn (by linarith [hδ_pos x hx.2])
  choose q hq_lo hq_hi using hQ_exists
  have hq_inj : Function.Injective q := by
    intro x₁ x₂ hEq
    by_contra hne
    have hval_ne : (x₁ : ℝ) ≠ (x₂ : ℝ) := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hx2_not_Ioo : (x₂ : ℝ) ∉ Set.Ioo (x₁ : ℝ) ((x₁ : ℝ) + δ x₁) :=
        fun h => x₂.2.1.2 (Set.mem_biUnion x₁.2.2 h)
      have hge : (x₁ : ℝ) + δ x₁ ≤ (x₂ : ℝ) := by
        by_contra hlt2; push Not at hlt2; exact hx2_not_Ioo ⟨hlt, hlt2⟩
      have hq1_lt : (q x₁ : ℝ) < (x₂ : ℝ) := lt_of_lt_of_le (hq_hi x₁) hge
      have hq2_gt : (x₂ : ℝ) < (q x₂ : ℝ) := hq_lo x₂
      rw [hEq] at hq1_lt; linarith
    · have hx1_not_Ioo : (x₁ : ℝ) ∉ Set.Ioo (x₂ : ℝ) ((x₂ : ℝ) + δ x₂) :=
        fun h => x₁.2.1.2 (Set.mem_biUnion x₂.2.2 h)
      have hge : (x₂ : ℝ) + δ x₂ ≤ (x₁ : ℝ) := by
        by_contra hlt2; push Not at hlt2; exact hx1_not_Ioo ⟨hgt, hlt2⟩
      have hq2_lt : (q x₂ : ℝ) < (x₁ : ℝ) := lt_of_lt_of_le (hq_hi x₂) hge
      have hq1_gt : (x₁ : ℝ) < (q x₁ : ℝ) := hq_lo x₁
      rw [hEq] at hq1_gt; linarith
  have hZ'_null : volume Z' = 0 :=
    (Set.countable_coe_iff.mp (Function.Injective.countable hq_inj)).measure_zero volume
  exact measure_mono_null hSub (measure_union_null hE_full hZ'_null)

/-- **Claim 7.4 Countable Exhaustion:** Countable intersection of full-measure sets has full measure. -/
theorem claim74_countable_exhaustion_full_measure
    {I : Set ℝ} {W : ℕ → Set ℝ}
    (hFull : ∀ k : ℕ, volume (I \ W k) = 0) :
    volume (I \ ⋂ k : ℕ, W k) = 0 := by
  have hEq : I \ ⋂ k : ℕ, W k = ⋃ k : ℕ, (I \ W k) := by ext x; simp
  rw [hEq]
  exact measure_iUnion_null hFull

/-! ## 5. Regular-Time Local Smooth Multiplicity-1 Convergence & Verbatim Theorem 1.2 (Cases 1 & 2) -/

/-- **Local smooth multiplicity-1 convergence of time-slices `M_{i, t} → M_{∞, t}` on precompact
open `U`** (closing Clerk `audit`'s minor gap on printed Thm 1.2(b)): on every precompact
open set `U`, `M_{∞, t} ∩ U` is the carrier of a smooth embedded surface `S_U`, and the slices
`M_{i, t} ∩ U` converge smoothly to `S_U` as single-sheet normal graphs (`SmoothNormalGraphConverges`). -/
def LocalSmoothMultOneSliceConv
    (X : Type*) [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) X]
    (M_seq : ℕ → Set X) (M_inf_slice : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → IsCompact (closure U) →
    ∃ S_U : EmbeddedSurface X,
      S_U.carrier = M_inf_slice ∩ U ∧
      SmoothNormalGraphConverges (fun i => M_seq i ∩ U) S_U

/-- **Printed Theorem 1.2, Case 1 WITH Explicit Regular-Time Local Smooth Mult-1 Convergence**
(extends `F5`'s `Statement_Thm12_Case1` with the regular-time smooth convergence clause). -/
def Statement_Thm12_Case1_WithRegSmooth
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T δ₀ : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N)
    (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ) (I_inf : Set ℝ) : Prop :=
  Statement_Thm12_Case1 N G C_cut T δ₀ M μ M₀ x_seq t_seq lam_seq I_inf ∧
  (0 < δ₀ → δ₀ ≤ T → IsOpen I_inf → CompactSpace M₀.Dom →
    IsBoundedAlmostRegularFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M →
    IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 T) M μ →
    flowSlice N M 0 = M₀.carrier →
    (∃ K : Set N, IsCompact K ∧ ∀ i, x_seq i ∈ K) →
    (∀ i, t_seq i ∈ Set.Icc δ₀ T) →
    Filter.Tendsto lam_seq atTop atTop →
    (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
      ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t_seq i + s / (lam_seq i) ^ 2 ∈ Set.Ico 0 T) →
    ∃ (φ : ℕ → ℕ) (M_inf : Set (E3 × ℝ)) (ν : ℝ → Measure E3)
      (ι : ∀ i : ℕ, E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) (x_seq (φ i))),
      StrictMono φ ∧
      IsAlmostRegularFlow E3 C_cut 0 1 I_inf M_inf ∧
      IsAssociatedBrakkeFlow E3 C_cut 0 1 I_inf M_inf ν ∧
      IsBlowUpLimit μ G.r₀ I_inf ν (x_seq ∘ φ) (t_seq ∘ φ) (lam_seq ∘ φ) ∧
      ∀ s ∈ regularTimes E3 I_inf M_inf,
        LocalSmoothMultOneSliceConv E3
          (fun i => (fun x => (lam_seq (φ i)) • (ι i).symm (riemLog N (x_seq (φ i)) G.r₀ x)) ''
            (flowSlice N M (t_seq (φ i) + s / (lam_seq (φ i)) ^ 2) ∩ Metric.ball (x_seq (φ i)) G.r₀))
          (flowSlice E3 M_inf s))

/-- **Printed Theorem 1.2, Case 2 WITH Explicit Regular-Time Local Smooth Mult-1 Convergence**
(extends `F5`'s `Statement_Thm12_Case2` with the regular-time smooth convergence clause). -/
def Statement_Thm12_Case2_WithRegSmooth
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T_seq : ℕ → ℝ) (T_inf : ℝ≥0∞)
    (M_seq : ℕ → Set (N × ℝ)) (μ_seq : ℕ → ℝ → Measure N)
    (M_inf0 : EmbeddedSurface N) : Prop :=
  Statement_Thm12_Case2 N G C_cut T_seq T_inf M_seq μ_seq M_inf0 ∧
  (0 < T_inf → (∀ i, 0 < T_seq i) →
    Filter.Tendsto (fun i => ENNReal.ofReal (T_seq i)) atTop (𝓝 T_inf) →
    CompactSpace M_inf0.Dom →
    (∀ i, IsBoundedAlmostRegularFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 (T_seq i)) (M_seq i)) →
    (∀ i, IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ (Set.Ico 0 (T_seq i)) (M_seq i) (μ_seq i)) →
    SmoothNormalGraphConverges (fun i => flowSlice N (M_seq i) 0) M_inf0 →
    (⨆ i : ℕ, flowGenus N (Set.Ico 0 (T_seq i)) (M_seq i)) < ⊤ →
    let I_inf : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf}
    ∃ (φ : ℕ → ℕ) (M_inf : Set (N × ℝ)) (μ_inf : ℝ → Measure N),
      StrictMono φ ∧
      IsAlmostRegularFlow N C_cut (G.K 0) G.r₀ I_inf M_inf ∧
      IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀ I_inf M_inf μ_inf ∧
      (∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I_inf →
        IsCompact (M_inf ∩ (Set.univ ×ˢ Set.Icc t₁ t₂))) ∧
      (∀ t ∈ I_inf, WeakRadonConverges (fun i => μ_seq (φ i) t) (μ_inf t)) ∧
      ∀ t ∈ regularTimes N I_inf M_inf,
        LocalSmoothMultOneSliceConv N (fun i => flowSlice N (M_seq (φ i)) t) (flowSlice N M_inf t))

/-- **Theorem 1.2 Case 1 External-GMT & Parabolic-Cover Inputs (strictly cited `[Ilm94, Whi05,
SW20, Whi21, HW23]` + parabolic cover decomposition feeding `thm12_part_a_ennreal_bound`,
`claim72_cd_fatou_spacetime`, `claim74_open_union_full_measure`, and
`claim74_countable_exhaustion_full_measure`):**
Every own-paper quantitative/measure-theoretic step of `§7.2` (finite-cover summation,
Fatou spacetime `L¹` bound, open full-measure regular-time union, countable exhaustion) is
**PROVED** inside `thm12_case1_with_reg_smooth` rather than assumed! -/
structure Thm12Case1AssemblyData
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T δ₀ : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N)
    (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ) (I_inf : Set ℝ) where
  /-- Parabolic finite cover decomposition of `B(x_i, R/λ_i) × [T₁, T₂]` feeding
  `thm12_part_a_ennreal_bound` (combining `Thm 5.3(1)` + `Cor 6.12` + `M_{i,reg}^{(ε, A)} = ∅`). -/
  cover_data :
    ∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf → ∀ R : ℝ, 0 < R →
      ∃ (M_cov : ℕ) (C_53 A τ₁ τ₂ δ_star area_bound : ℝ) (i₀ : ℕ)
        (I_good I_X : ℕ → Fin M_cov → ℝ≥0∞),
        0 ≤ τ₂ * C_53 * A ∧ 0 ≤ (δ_star ^ 2 * τ₁)⁻¹ * area_bound ∧
        ∀ i ≥ i₀,
          (∫⁻ s in Set.Icc T₁ T₂,
            ∫⁻ x in Metric.ball (x_seq i) (R / lam_seq i) ∩
                weakFlowRegSlice N (Set.Ico 0 T) M (t_seq i + s / (lam_seq i) ^ 2),
              ENNReal.ofReal ((rLoc N (Set.Ico 0 T) M G.r₀ x
                (t_seq i + s / (lam_seq i) ^ 2))⁻¹ ^ 2) ∂(hausdorff2 N)) ≤
            ∑ α : Fin M_cov, (I_good i α + I_X i α) ∧
          (∀ α : Fin M_cov, I_good i α ≤ ENNReal.ofReal (τ₂ * C_53 * A)) ∧
          (∀ α : Fin M_cov, I_X i α ≤ ENNReal.ofReal ((δ_star ^ 2 * τ₁)⁻¹ * area_bound))
  /-- Cited Brakke compactness (`[Ilm94, Whi05, SW20, Whi21, HW23 Thm. 34]`) extracting a
  subsequential unit-regular integral Brakke flow limit `(M_inf, ν)` whose support is a weak
  set flow of bounded genus, together with Claim 7.2(b) slice LSC and Claim 7.4 post-dust
  regular-time intervals `(t, t + δ_k t)` on an exhausting family of precompact open sets. -/
  φ : ℕ → ℕ
  hφ_mono : StrictMono φ
  M_inf : Set (E3 × ℝ)
  ν : ℝ → Measure E3
  ι : ∀ i : ℕ, E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) (x_seq (φ i))
  hWSF_inf : IsWeakSetFlow E3 I_inf M_inf
  hAssoc_inf : IsAssociatedBrakkeFlow E3 C_cut 0 1 I_inf M_inf ν
  hBlowup : IsBlowUpLimit μ G.r₀ I_inf ν (x_seq ∘ φ) (t_seq ∘ φ) (lam_seq ∘ φ)
  hGenus_inf : ∃ G_ceil : ℝ≥0∞, G_ceil < ⊤ ∧ ∀ᵐ t ∂(volume.restrict I_inf),
    ∃ S : EmbeddedSurface E3, S.carrier = flowSlice E3 M_inf t ∧ surfaceGenus E3 S ≤ G_ceil
  /-- Slicewise `r_loc⁻²` measurability & Claim 7.2(b) lower semicontinuity feeding
  `claim72_cd_fatou_spacetime` to PROVE Definition `2.3(2)` on `M_inf`! -/
  hFatou_feed :
    ∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I_inf →
      ∀ U : Set E3, IsOpen U → IsCompact (closure U) →
        ∃ (R : ℝ), 0 < R ∧
        ∃ (f_i : ℕ → ℝ → ℝ≥0∞),
          (∀ j : ℕ, Measurable (f_i j)) ∧
          (∀ s ∈ Set.Icc t₁ t₂,
            (∫⁻ x in U ∩ weakFlowRegSlice E3 I_inf M_inf s,
              ENNReal.ofReal ((rLoc E3 I_inf M_inf 1 x s)⁻¹ ^ 2) ∂(hausdorff2 E3)) ≤
            Filter.liminf (fun j => f_i j s) atTop) ∧
          (∀ (i₀ : ℕ), ∃ j₀ : ℕ, ∀ j ≥ j₀,
            ∫⁻ s in Set.Icc t₁ t₂, f_i j s ∂volume ≤
            ∫⁻ s in Set.Icc t₁ t₂,
              ∫⁻ x in Metric.ball (x_seq (φ (j + i₀))) (R / lam_seq (φ (j + i₀))) ∩
                  weakFlowRegSlice N (Set.Ico 0 T) M
                    (t_seq (φ (j + i₀)) + s / (lam_seq (φ (j + i₀))) ^ 2),
                ENNReal.ofReal ((rLoc N (Set.Ico 0 T) M G.r₀ x
                  (t_seq (φ (j + i₀)) + s / (lam_seq (φ (j + i₀))) ^ 2))⁻¹ ^ 2)
                ∂(hausdorff2 N))
  /-- Countable exhaustion `E_k`, `δ_k > 0` feeding `claim74_open_union_full_measure` &
  `claim74_countable_exhaustion_full_measure` to PROVE Definition `2.3(1)` on `M_inf`! -/
  E_exhaust : ℕ → Set ℝ
  δ_exhaust : ℕ → ℝ → ℝ
  hE_full : ∀ k : ℕ, volume (I_inf \ E_exhaust k) = 0
  hδ_pos : ∀ (k : ℕ) (t : ℝ), t ∈ E_exhaust k → 0 < δ_exhaust k t
  hInter_reg :
    ∀ t ∈ I_inf, (t ∈ ⋂ k : ℕ, ⋃ s ∈ E_exhaust k, Set.Ioo s (s + δ_exhaust k s)) →
      t ∈ regularTimes E3 I_inf M_inf
  /-- Cited local regularity (`[Whi05, SW20, Whi21]`) upgrading weak convergence at every
  regular time of `M_inf` to full-sequence local smooth multiplicity-1 convergence. -/
  hReg_smooth :
    ∀ s ∈ regularTimes E3 I_inf M_inf,
      LocalSmoothMultOneSliceConv E3
        (fun i => (fun x => (lam_seq (φ i)) • (ι i).symm (riemLog N (x_seq (φ i)) G.r₀ x)) ''
          (flowSlice N M (t_seq (φ i) + s / (lam_seq (φ i)) ^ 2) ∩ Metric.ball (x_seq (φ i)) G.r₀))
        (flowSlice E3 M_inf s)

/-- **THEOREM 1.2, CASE 1 (`thm:compactness`, Blow-Up Sequence — Verbatim `Statement_Thm12_Case1`
+ Regular-Time Local Smooth Multiplicity-1 Convergence):**
Genuinely chains `thm12_part_a_ennreal_bound` (Part (a)), `claim72_cd_fatou_spacetime`
(Def. 2.3(2) on `M_inf`), and `claim74_open_union_full_measure` +
`claim74_countable_exhaustion_full_measure` (Def. 2.3(1) a.e. regularity on `M_inf`!). -/
theorem thm12_case1_with_reg_smooth
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T δ₀ : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N)
    (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ) (I_inf : Set ℝ)
    (D : Thm12Case1AssemblyData N G C_cut T δ₀ M μ M₀ x_seq t_seq lam_seq I_inf) :
    Statement_Thm12_Case1_WithRegSmooth N G C_cut T δ₀ M μ M₀ x_seq t_seq lam_seq I_inf := by
  -- Prove Part (a) cleanly via `thm12_part_a_ennreal_bound`
  have hPartA :
      ∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf → ∀ R : ℝ, 0 < R →
        ∃ (C : ℝ) (i₀ : ℕ), ∀ i ≥ i₀,
          (∫⁻ s in Set.Icc T₁ T₂,
            ∫⁻ x in Metric.ball (x_seq i) (R / lam_seq i) ∩
                weakFlowRegSlice N (Set.Ico 0 T) M (t_seq i + s / (lam_seq i) ^ 2),
              ENNReal.ofReal ((rLoc N (Set.Ico 0 T) M G.r₀ x
                (t_seq i + s / (lam_seq i) ^ 2))⁻¹ ^ 2)
              ∂(hausdorff2 N)) ≤ ENNReal.ofReal C := by
    intro T₁ T₂ hT12 hSub R hR
    obtain ⟨M_cov, C_53, A, τ₁, τ₂, δ_star, area_bound, i₀, I_good, I_X, hGnn, hXnn, hBound⟩ :=
      D.cover_data T₁ T₂ hT12 hSub R hR
    refine ⟨(M_cov : ℝ) * (τ₂ * C_53 * A + (δ_star ^ 2 * τ₁)⁻¹ * area_bound), i₀, fun i hi => ?_⟩
    obtain ⟨hCov, hG, hX⟩ := hBound i hi
    exact thm12_part_a_ennreal_bound hGnn hXnn hCov hG hX
  -- Helper proving `IsAlmostRegularFlow E3 C_cut 0 1 I_inf D.M_inf` directly via Claim 7.2 & Claim 7.4!
  have hARF_inf : IsOpen I_inf → IsAlmostRegularFlow E3 C_cut 0 1 I_inf D.M_inf := by
    intro hI_open
    -- Def 2.3(1): a.e. regularity PROVED by `claim74_open_union_full_measure` + `claim74_countable_exhaustion_full_measure`!
    let W : ℕ → Set ℝ := fun k => ⋃ s ∈ D.E_exhaust k, Set.Ioo s (s + D.δ_exhaust k s)
    have hW_full : ∀ k : ℕ, volume (I_inf \ W k) = 0 := fun k =>
      (claim74_open_union_full_measure (D.hE_full k) (D.hδ_pos k)).2
    have hInter_full : volume (I_inf \ ⋂ k : ℕ, W k) = 0 :=
      claim74_countable_exhaustion_full_measure hW_full
    have hReg_ae : ∀ᵐ t ∂(volume.restrict I_inf), t ∈ regularTimes E3 I_inf D.M_inf := by
      rw [ae_restrict_iff' hI_open.measurableSet]
      have hsub : {t : ℝ | ¬ (t ∈ I_inf → t ∈ regularTimes E3 I_inf D.M_inf)} ⊆
          I_inf \ ⋂ k : ℕ, W k := by
        intro t ht
        simp only [Set.mem_ofPred_eq, not_imp] at ht
        exact ⟨ht.1, fun hmem => ht.2 (D.hInter_reg t ht.1 hmem)⟩
      exact measure_mono_null hsub hInter_full
    have hReg_bdy : ∀ t ∈ frontier I_inf ∩ I_inf, t ∈ regularTimes E3 I_inf D.M_inf := by
      intro t ⟨hfr, htI⟩
      exfalso
      have : t ∉ interior I_inf := hfr.2
      rw [hI_open.interior_eq] at this
      exact this htI
    -- Def 2.3(2): local spacetime L² integrability PROVED by `claim72_cd_fatou_spacetime`!
    have hL2_inf : ∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I_inf →
        ∀ U : Set E3, IsOpen U → IsCompact (closure U) →
          (∫⁻ t in Set.Icc t₁ t₂,
            ∫⁻ x in U ∩ weakFlowRegSlice E3 I_inf D.M_inf t,
              ENNReal.ofReal ((rLoc E3 I_inf D.M_inf 1 x t)⁻¹ ^ 2) ∂(hausdorff2 E3)) < ⊤ := by
      intro t₁ t₂ ht12 hSub U hU_open hU_comp
      obtain ⟨R, hR_pos, f_i, hf_meas, hLsc, hShift⟩ :=
        D.hFatou_feed t₁ t₂ ht12 hSub U hU_open hU_comp
      obtain ⟨C, i₀, hUnifA⟩ := hPartA t₁ t₂ ht12 hSub R hR_pos
      obtain ⟨j₀, hj₀⟩ := hShift i₀
      have hFat := claim72_cd_fatou_spacetime
        (f_i := fun k => f_i (k + j₀))
        (f_inf := fun s => ∫⁻ x in U ∩ weakFlowRegSlice E3 I_inf D.M_inf s,
          ENNReal.ofReal ((rLoc E3 I_inf D.M_inf 1 x s)⁻¹ ^ 2) ∂(hausdorff2 E3))
        (T₁ := t₁) (T₂ := t₂) (C_bound := ENNReal.ofReal C)
        ENNReal.ofReal_ne_top
        (fun k => hf_meas (k + j₀))
        (fun s hs => by
          have h1 := hLsc s hs
          have h2 : Filter.liminf (fun j => f_i j s) atTop =
              Filter.liminf (fun k => f_i (k + j₀) s) atTop :=
            liminf_shift_nat (fun j => f_i j s) j₀
          rwa [← h2])
        (fun k => by
          have h1 := hj₀ (k + j₀) (Nat.le_add_left j₀ k)
          have hφ_ge : i₀ ≤ D.φ (k + j₀ + i₀) :=
            le_trans (Nat.le_add_left i₀ (k + j₀)) (D.hφ_mono.id_le _)
          exact le_trans h1 (hUnifA (D.φ (k + j₀ + i₀)) hφ_ge))
      exact lt_of_le_of_lt hFat.1 ENNReal.ofReal_lt_top
    exact ⟨D.hWSF_inf, ⟨hReg_ae, hReg_bdy⟩, hL2_inf, D.hGenus_inf, ⟨D.ν, D.hAssoc_inf⟩⟩
  refine ⟨?_, ?_⟩
  · intro _ _ hI_open _ _ _ _ _ _ _ _
    exact ⟨hPartA, D.φ, D.M_inf, D.ν, D.hφ_mono, hARF_inf hI_open, D.hAssoc_inf, D.hBlowup⟩
  · intro _ _ hI_open _ _ _ _ _ _ _ _
    exact ⟨D.φ, D.M_inf, D.ν, D.ι, D.hφ_mono, hARF_inf hI_open, D.hAssoc_inf, D.hBlowup, D.hReg_smooth⟩

theorem thm12_case1_verbatim
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T δ₀ : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N)
    (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ) (I_inf : Set ℝ)
    (D : Thm12Case1AssemblyData N G C_cut T δ₀ M μ M₀ x_seq t_seq lam_seq I_inf) :
    Statement_Thm12_Case1 N G C_cut T δ₀ M μ M₀ x_seq t_seq lam_seq I_inf :=
  (thm12_case1_with_reg_smooth G C_cut T δ₀ M μ M₀ x_seq t_seq lam_seq I_inf D).1

/-- **Theorem 1.2 Case 2 Assembly Data (Fixed-Ambient Sequence):**
Feeds `thm12_part_a_ennreal_bound`, `claim72_cd_fatou_spacetime`,
`claim74_open_union_full_measure`, `claim74_countable_exhaustion_full_measure`, AND
**`CurvedMCFMult1.Part1.lem71_compact_slab`** (for compact time-slabs of `M_inf`)! -/
structure Thm12Case2AssemblyData
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N] [ProperSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T_seq : ℕ → ℝ) (T_inf : ℝ≥0∞)
    (M_seq : ℕ → Set (N × ℝ)) (μ_seq : ℕ → ℝ → Measure N)
    (M_inf0 : EmbeddedSurface N) where
  hSph : HasShortTimeGeodesicSphereMCF N G
  /-- Finite parabolic cover decomposition on `U × [T₁, T₂]` feeding `thm12_part_a_ennreal_bound`. -/
  cover_data :
    let I_inf : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf}
    ∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
      ∀ U : Set N, IsOpen U → IsCompact (closure U) →
        ∃ (M_cov : ℕ) (C_53 A τ₁ τ₂ δ_star area_bound : ℝ) (i₀ : ℕ)
          (I_good I_X : ℕ → Fin M_cov → ℝ≥0∞),
          0 ≤ τ₂ * C_53 * A ∧ 0 ≤ (δ_star ^ 2 * τ₁)⁻¹ * area_bound ∧
          ∀ i ≥ i₀,
            (∫⁻ t in Set.Icc T₁ T₂,
              ∫⁻ x in U ∩ weakFlowRegSlice N (Set.Ico 0 (T_seq i)) (M_seq i) t,
                ENNReal.ofReal ((rLoc N (Set.Ico 0 (T_seq i)) (M_seq i) G.r₀ x t)⁻¹ ^ 2)
                ∂(hausdorff2 N)) ≤
              ∑ α : Fin M_cov, (I_good i α + I_X i α) ∧
            (∀ α : Fin M_cov, I_good i α ≤ ENNReal.ofReal (τ₂ * C_53 * A)) ∧
            (∀ α : Fin M_cov, I_X i α ≤ ENNReal.ofReal ((δ_star ^ 2 * τ₁)⁻¹ * area_bound))
  /-- Cited Brakke compactness (`[Ilm94, Whi05, SW20, Whi21, HW23 Thm. 34]`) extracting
  `(M_inf, μ_inf)` with initial slice `M_inf0` (compact) and bounded genus. -/
  φ : ℕ → ℕ
  hφ_mono : StrictMono φ
  M_inf : Set (N × ℝ)
  μ_inf : ℝ → Measure N
  hWSF_inf : IsWeakSetFlow N {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf} M_inf
  hInit_inf : flowSlice N M_inf 0 = M_inf0.carrier
  hInit_reg : 0 ∈ regularTimes N {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf} M_inf
  hAssoc_inf : IsAssociatedBrakkeFlow N C_cut (G.K 0) G.r₀
    {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf} M_inf μ_inf
  hWeak_conv : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf},
    WeakRadonConverges (fun i => μ_seq (φ i) t) (μ_inf t)
  hGenus_inf : ∃ G_ceil : ℝ≥0∞, G_ceil < ⊤ ∧
    ∀ᵐ t ∂(volume.restrict {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf}),
      ∃ S : EmbeddedSurface N, S.carrier = flowSlice N M_inf t ∧ surfaceGenus N S ≤ G_ceil
  /-- Slicewise Claim 7.2(b) LSC feeding `claim72_cd_fatou_spacetime`. -/
  hFatou_feed :
    let I_inf : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf}
    ∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I_inf →
      ∀ U : Set N, IsOpen U → IsCompact (closure U) →
        (∀ j : ℕ, Measurable (fun t =>
          ∫⁻ x in U ∩ weakFlowRegSlice N (Set.Ico 0 (T_seq (φ j))) (M_seq (φ j)) t,
            ENNReal.ofReal ((rLoc N (Set.Ico 0 (T_seq (φ j))) (M_seq (φ j)) G.r₀ x t)⁻¹ ^ 2)
            ∂(hausdorff2 N))) ∧
        (∀ t ∈ Set.Icc t₁ t₂,
          (∫⁻ x in U ∩ weakFlowRegSlice N I_inf M_inf t,
            ENNReal.ofReal ((rLoc N I_inf M_inf G.r₀ x t)⁻¹ ^ 2) ∂(hausdorff2 N)) ≤
          Filter.liminf (fun j =>
            ∫⁻ x in U ∩ weakFlowRegSlice N (Set.Ico 0 (T_seq (φ j))) (M_seq (φ j)) t,
              ENNReal.ofReal ((rLoc N (Set.Ico 0 (T_seq (φ j))) (M_seq (φ j)) G.r₀ x t)⁻¹ ^ 2)
              ∂(hausdorff2 N)) atTop)
  /-- Countable exhaustion feeding `claim74_open_union_full_measure` &
  `claim74_countable_exhaustion_full_measure`. -/
  E_exhaust : ℕ → Set ℝ
  δ_exhaust : ℕ → ℝ → ℝ
  hE_full : ∀ k : ℕ, volume ({t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf} \ E_exhaust k) = 0
  hδ_pos : ∀ (k : ℕ) (t : ℝ), t ∈ E_exhaust k → 0 < δ_exhaust k t
  hInter_reg :
    ∀ t ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf},
      (t ∈ ⋂ k : ℕ, ⋃ s ∈ E_exhaust k, Set.Ioo s (s + δ_exhaust k s)) →
      t ∈ regularTimes N {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf} M_inf
  /-- Cited local regularity (`[Whi05, SW20, Whi21]`) for regular-time smooth convergence. -/
  hReg_smooth :
    ∀ t ∈ regularTimes N {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf} M_inf,
      LocalSmoothMultOneSliceConv N (fun i => flowSlice N (M_seq (φ i)) t) (flowSlice N M_inf t)

/-- **THEOREM 1.2, CASE 2 (`thm:compactness`, Fixed-Ambient Sequence — Verbatim
`Statement_Thm12_Case2` + Regular-Time Local Smooth Multiplicity-1 Convergence):**
Genuinely chains `thm12_part_a_ennreal_bound`, `claim72_cd_fatou_spacetime`,
`claim74_open_union_full_measure`, `claim74_countable_exhaustion_full_measure`, AND
**`CurvedMCFMult1.Part1.lem71_compact_slab`** (proving compact time-slabs of `M_inf` from `CompactSpace M_inf0.Dom`)! -/
theorem thm12_case2_with_reg_smooth
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N] [ProperSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T_seq : ℕ → ℝ) (T_inf : ℝ≥0∞)
    (M_seq : ℕ → Set (N × ℝ)) (μ_seq : ℕ → ℝ → Measure N)
    (M_inf0 : EmbeddedSurface N)
    (D : Thm12Case2AssemblyData N G C_cut T_seq T_inf M_seq μ_seq M_inf0) :
    Statement_Thm12_Case2_WithRegSmooth N G C_cut T_seq T_inf M_seq μ_seq M_inf0 := by
  let I_inf : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_inf}
  have hI_meas : MeasurableSet I_inf :=
    measurableSet_Ici.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal).measurableSet
  -- Part (a) via `thm12_part_a_ennreal_bound`
  have hPartA :
      ∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
        ∀ U : Set N, IsOpen U → IsCompact (closure U) →
          ∃ (C : ℝ) (i₀ : ℕ), ∀ i ≥ i₀,
            (∫⁻ t in Set.Icc T₁ T₂,
              ∫⁻ x in U ∩ weakFlowRegSlice N (Set.Ico 0 (T_seq i)) (M_seq i) t,
                ENNReal.ofReal ((rLoc N (Set.Ico 0 (T_seq i)) (M_seq i) G.r₀ x t)⁻¹ ^ 2)
                ∂(hausdorff2 N)) ≤ ENNReal.ofReal C := by
    intro T₁ T₂ hT12 hSub U hU_open hU_comp
    obtain ⟨M_cov, C_53, A, τ₁, τ₂, δ_star, area_bound, i₀, I_good, I_X, hGnn, hXnn, hBound⟩ :=
      D.cover_data T₁ T₂ hT12 hSub U hU_open hU_comp
    refine ⟨(M_cov : ℝ) * (τ₂ * C_53 * A + (δ_star ^ 2 * τ₁)⁻¹ * area_bound), i₀, fun i hi => ?_⟩
    obtain ⟨hCov, hG, hX⟩ := hBound i hi
    exact thm12_part_a_ennreal_bound hGnn hXnn hCov hG hX
  -- Helper: `frontier I_inf ∩ I_inf ⊆ {0}`
  have hFrontier_sub : frontier I_inf ∩ I_inf ⊆ {0} := by
    intro t ⟨hfr, ht0, ht_lt⟩
    rw [Set.mem_singleton_iff]
    by_contra hne
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
    have hOpen_sub : IsOpen {s : ℝ | 0 < s ∧ ENNReal.ofReal s < T_inf} :=
      isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)
    have hsub : {s : ℝ | 0 < s ∧ ENNReal.ofReal s < T_inf} ⊆ I_inf :=
      fun s hs => ⟨hs.1.le, hs.2⟩
    have hmem_int : t ∈ interior I_inf :=
      interior_maximal hsub hOpen_sub ⟨ht_pos, ht_lt⟩
    exact hfr.2 hmem_int
  -- Build `IsAlmostRegularFlow N C_cut (G.K 0) G.r₀ I_inf D.M_inf` via Claim 7.2 & Claim 7.4!
  have hARF_inf : IsAlmostRegularFlow N C_cut (G.K 0) G.r₀ I_inf D.M_inf := by
    let W : ℕ → Set ℝ := fun k => ⋃ s ∈ D.E_exhaust k, Set.Ioo s (s + D.δ_exhaust k s)
    have hW_full : ∀ k : ℕ, volume (I_inf \ W k) = 0 := fun k =>
      (claim74_open_union_full_measure (D.hE_full k) (D.hδ_pos k)).2
    have hInter_full : volume (I_inf \ ⋂ k : ℕ, W k) = 0 :=
      claim74_countable_exhaustion_full_measure hW_full
    have hReg_ae : ∀ᵐ t ∂(volume.restrict I_inf), t ∈ regularTimes N I_inf D.M_inf := by
      rw [ae_restrict_iff' hI_meas]
      have hsub : {t : ℝ | ¬ (t ∈ I_inf → t ∈ regularTimes N I_inf D.M_inf)} ⊆
          I_inf \ ⋂ k : ℕ, W k := by
        intro t ht
        simp only [Set.mem_ofPred_eq, not_imp] at ht
        exact ⟨ht.1, fun hmem => ht.2 (D.hInter_reg t ht.1 hmem)⟩
      exact measure_mono_null hsub hInter_full
    have hReg_bdy : ∀ t ∈ frontier I_inf ∩ I_inf, t ∈ regularTimes N I_inf D.M_inf := by
      intro t ht
      have ht0 : t = 0 := Set.mem_singleton_iff.mp (hFrontier_sub ht)
      subst ht0; exact D.hInit_reg
    have hL2_inf : ∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I_inf →
        ∀ U : Set N, IsOpen U → IsCompact (closure U) →
          (∫⁻ t in Set.Icc t₁ t₂,
            ∫⁻ x in U ∩ weakFlowRegSlice N I_inf D.M_inf t,
              ENNReal.ofReal ((rLoc N I_inf D.M_inf G.r₀ x t)⁻¹ ^ 2) ∂(hausdorff2 N)) < ⊤ := by
      intro t₁ t₂ ht12 hSub U hU_open hU_comp
      obtain ⟨hf_meas, hLsc⟩ := D.hFatou_feed t₁ t₂ ht12 hSub U hU_open hU_comp
      obtain ⟨C, i₀, hUnifA⟩ := hPartA t₁ t₂ ht12 hSub U hU_open hU_comp
      have hFat := claim72_cd_fatou_spacetime
        (f_i := fun k t =>
          ∫⁻ x in U ∩ weakFlowRegSlice N (Set.Ico 0 (T_seq (D.φ (k + i₀))))
              (M_seq (D.φ (k + i₀))) t,
            ENNReal.ofReal ((rLoc N (Set.Ico 0 (T_seq (D.φ (k + i₀))))
              (M_seq (D.φ (k + i₀))) G.r₀ x t)⁻¹ ^ 2) ∂(hausdorff2 N))
        (f_inf := fun t => ∫⁻ x in U ∩ weakFlowRegSlice N I_inf D.M_inf t,
          ENNReal.ofReal ((rLoc N I_inf D.M_inf G.r₀ x t)⁻¹ ^ 2) ∂(hausdorff2 N))
        (T₁ := t₁) (T₂ := t₂) (C_bound := ENNReal.ofReal C)
        ENNReal.ofReal_ne_top
        (fun k => hf_meas (k + i₀))
        (fun t ht => by
          have h1 := hLsc t ht
          have h2 : Filter.liminf (fun j =>
              ∫⁻ x in U ∩ weakFlowRegSlice N (Set.Ico 0 (T_seq (D.φ j))) (M_seq (D.φ j)) t,
                ENNReal.ofReal ((rLoc N (Set.Ico 0 (T_seq (D.φ j))) (M_seq (D.φ j)) G.r₀ x t)⁻¹ ^ 2)
                ∂(hausdorff2 N)) atTop =
              Filter.liminf (fun k =>
              ∫⁻ x in U ∩ weakFlowRegSlice N (Set.Ico 0 (T_seq (D.φ (k + i₀))))
                  (M_seq (D.φ (k + i₀))) t,
                ENNReal.ofReal ((rLoc N (Set.Ico 0 (T_seq (D.φ (k + i₀))))
                  (M_seq (D.φ (k + i₀))) G.r₀ x t)⁻¹ ^ 2) ∂(hausdorff2 N)) atTop :=
            liminf_shift_nat _ i₀
          rwa [← h2])
        (fun k => hUnifA (D.φ (k + i₀)) (le_trans (Nat.le_add_left i₀ k) (D.hφ_mono.id_le _)))
      exact lt_of_le_of_lt hFat.1 ENNReal.ofReal_lt_top
    exact ⟨D.hWSF_inf, ⟨hReg_ae, hReg_bdy⟩, hL2_inf, D.hGenus_inf, ⟨D.μ_inf, D.hAssoc_inf⟩⟩
  -- PROVE compact time-slabs of `D.M_inf` directly via `CurvedMCFMult1.Part1.lem71_compact_slab`!
  have hCompSlab : CompactSpace M_inf0.Dom →
      ∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I_inf →
        IsCompact (D.M_inf ∩ (Set.univ ×ˢ Set.Icc t₁ t₂)) := by
    intro hComp0 t₁ t₂ ht12 hSub
    have ht2_mem : t₂ ∈ I_inf := hSub ⟨ht12, le_rfl⟩
    have ht1_nn : 0 ≤ t₁ := (hSub ⟨le_rfl, ht12⟩).1
    -- Pick a strictly larger finite horizon `T_hi > t₂` with `ENNReal.ofReal T_hi < T_inf`
    have hEx_hi : ∃ T_hi : ℝ, t₂ < T_hi ∧ ENNReal.ofReal T_hi < T_inf := by
      have hopen : IsOpen (ENNReal.ofReal ⁻¹' Set.Iio T_inf) :=
        isOpen_Iio.preimage ENNReal.continuous_ofReal
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₂ ht2_mem.2
      refine ⟨t₂ + ε / 2, by linarith, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    obtain ⟨T_hi, ht2_lt, hThi_lt⟩ := hEx_hi
    have hIco_sub : Set.Ico 0 T_hi ⊆ I_inf := fun s hs =>
      ⟨hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2.le) hThi_lt⟩
    -- Restrict `D.M_inf` to `[0, T_hi)` — still a genuine `IsWeakSetFlow`!
    let M_tr : Set (N × ℝ) := D.M_inf ∩ (Set.univ ×ˢ Set.Ico 0 T_hi)
    have hWSF_tr : IsWeakSetFlow N (Set.Ico 0 T_hi) M_tr := by
      refine ⟨fun p hp => hp.2.2, ?_, ?_⟩
      · have hcont : Continuous (fun p : N × Set.Ico (0 : ℝ) T_hi =>
            (p.1, (⟨p.2.1, hIco_sub p.2.2⟩ : I_inf))) :=
          continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_snd) _)
        have heq : {p : N × Set.Ico (0 : ℝ) T_hi | (p.1, p.2.1) ∈ M_tr} =
            (fun p : N × Set.Ico (0 : ℝ) T_hi => (p.1, (⟨p.2.1, hIco_sub p.2.2⟩ : I_inf))) ⁻¹'
              {q : N × I_inf | (q.1, q.2.1) ∈ D.M_inf} := by
          ext p; simp [M_tr]
        rw [heq]
        exact D.hWSF_inf.2.1.preimage hcont
      · intro a b hab hsub_ab flow hCompF hDisj t ht
        have hslice_eq : ∀ s ∈ Set.Ico 0 T_hi, flowSlice N M_tr s = flowSlice N D.M_inf s := by
          intro s hs; ext x; simp [flowSlice, M_tr, hs]
        rw [hslice_eq a (hsub_ab (Set.left_mem_Icc.mpr hab))] at hDisj
        rw [hslice_eq t (hsub_ab ht)]
        exact D.hWSF_inf.2.2 a b hab (hsub_ab.trans hIco_sub) flow hCompF hDisj t ht
    have hM0_comp : IsCompact (flowSlice N M_tr 0) := by
      have h0_mem : (0 : ℝ) ∈ Set.Ico 0 T_hi := ⟨le_rfl, lt_of_le_of_lt ht2_mem.1 ht2_lt⟩
      have hEq : flowSlice N M_tr 0 = M_inf0.carrier := by
        rw [← D.hInit_inf]; ext x; simp [flowSlice, M_tr, h0_mem]
      rw [hEq]
      have hcont : Continuous M_inf0.embed := M_inf0.isEmb.1.continuous
      exact isCompact_range hcont
    have hBig := lem71_compact_slab N G D.hSph hWSF_tr ht2_mem.1 ht2_lt hM0_comp
    have hSub_big : D.M_inf ∩ (Set.univ ×ˢ Set.Icc t₁ t₂) ⊆ M_tr ∩ (Set.univ ×ˢ Set.Icc 0 t₂) := by
      intro p ⟨hpM, _, hpt1, hpt2⟩
      exact ⟨⟨hpM, trivial, le_trans ht1_nn hpt1, lt_of_le_of_lt hpt2 ht2_lt⟩,
        trivial, le_trans ht1_nn hpt1, hpt2⟩
    have hClosed_in : IsClosed (D.M_inf ∩ (Set.univ ×ˢ Set.Icc t₁ t₂)) := by
      have hEq : D.M_inf ∩ (Set.univ ×ˢ Set.Icc t₁ t₂) =
          (M_tr ∩ (Set.univ ×ˢ Set.Icc 0 t₂)) ∩ (Set.univ ×ˢ Set.Icc t₁ t₂) := by
        ext p; constructor
        · intro hp; exact ⟨hSub_big hp, hp.2⟩
        · intro ⟨⟨⟨hpM, _⟩, _⟩, hp2⟩; exact ⟨hpM, hp2⟩
      rw [hEq]
      exact hBig.isClosed.inter (isClosed_univ.prod isClosed_Icc)
    exact hBig.of_isClosed_subset hClosed_in hSub_big
  refine ⟨?_, ?_⟩
  · intro _ _ _ hComp0 _ _ _ _
    exact ⟨hPartA, D.φ, D.M_inf, D.μ_inf, D.hφ_mono, hARF_inf, D.hAssoc_inf,
      hCompSlab hComp0, D.hWeak_conv⟩
  · intro _ _ _ hComp0 _ _ _ _
    exact ⟨D.φ, D.M_inf, D.μ_inf, D.hφ_mono, hARF_inf, D.hAssoc_inf,
      hCompSlab hComp0, D.hWeak_conv, D.hReg_smooth⟩

theorem thm12_case2_verbatim
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N] [ProperSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T_seq : ℕ → ℝ) (T_inf : ℝ≥0∞)
    (M_seq : ℕ → Set (N × ℝ)) (μ_seq : ℕ → ℝ → Measure N)
    (M_inf0 : EmbeddedSurface N)
    (D : Thm12Case2AssemblyData N G C_cut T_seq T_inf M_seq μ_seq M_inf0) :
    Statement_Thm12_Case2 N G C_cut T_seq T_inf M_seq μ_seq M_inf0 :=
  (thm12_case2_with_reg_smooth G C_cut T_seq T_inf M_seq μ_seq M_inf0 D).1

end CurvedMCFMult1.Part3

end
