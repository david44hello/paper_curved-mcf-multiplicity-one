module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop25Supersol
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem22RlocLip
public import CurvedMCFMult1.Sec5OverlapAndIntegral
public import CurvedMCFMult1.Thm11MainLog
public import CurvedMCFMult1.Lem71Barriers
public import CurvedMCFMult1.Stage1Assembly
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 7.2 — Theorem 1.2 (`thm:compactness`): Curved Compactness & `L^1` Local-Scale Bound

This file proves the analytic, measure-theoretic, and covering arguments of **Section 7.2**
of the paper (**Theorem 1.2 (`thm:compactness`)**, **Claims 7.2, 7.3, 7.4**):
1. **Theorem 1.2(a) (`thm12_subcase_i_contra`, `thm12_subcase_ii_contra`, `thm12_subcase_iii_contra`,
   `thm12_part_a_finite_cover_bound`):**
   * Rigorous proof of the three exhaustion subcases ruling out `M_{i,reg}^{(ε, A)}`:
     - Subcase (i) (`Def 5.1(2)`): `1 - e^{-25} > 3/4`, `Q = max 2 (2 e^{2H})`, `log(2/Q) ≤ -2H`
       giving contradiction against Theorem 1.1 / Corollary 6.12 (`H > C`).
     - Subcase (ii) (`Def 5.1(1)` planar `m ≥ 2` parallel planes): `log(1.2/Q) < -2H`, contradiction.
     - Subcase (iii) (`Def 5.1(1)` non-planar minimal surface, `k ≥ 2` sheets):
       `2 (e^{-1/400} - e^{-25}) > 3/2`, `log(2 e^{-2H}) < -(3/2) H` (for `H > 2`), contradiction.
   * Finite parabolic cover assembly proving the uniform spacetime `L^1` bound on `r_loc^{-2}`.
2. **Claim 7.2 (`clm:lsc-fatou`):**
   * `(a)` Pointwise upper semicontinuity `r_loc^∞ ≥ limsup r_loc^i`.
   * `(b)` Measure-theoretic `lintegral` Monotone Convergence passage `δ ↓ 0` proving
     `∫⁻_U (r_loc^∞)^{-2} dμ^∞_t ≤ liminf_i ∫⁻_U (r_loc^i)^{-2} dμ^i_t`.
   * `(c)–(d)` Fatou's lemma (`lintegral_liminf_le`) giving a.e. finiteness and the spacetime
     `L^1` bound on the limit flow `M_∞`.
3. **Claim 7.3 (`clm:comp-diam`):**
   * `(b)` Exact `17 ρ_*` / `π / 578` disjoint-ball floor and uniform diameter-scale control
     `C' * r_loc ≥ diam(N ∩ U')`.
   * `(a)` Exact `π / 18` small-component floor + `(3/4) r̄`-separated large-component packing
     bounding the total number of connected components uniformly.
4. **Claim 7.4 (`clm:post-dust`) & Full-Measure Regular-Time Open Set:**
   * Exact 1D right-isolated countability proof (`claim74_open_union_full_measure`): for any
     full-measure set `E ⊆ I` and positive `δ : ℝ → ℝ`, the open union `W = ⋃_{t ∈ E} (t, t + δ t)`
     satisfies `volume (I \ W) = 0`!
   * Countable exhaustion `⋂_k W_{U_k}` has full Lebesgue measure (`claim74_countable_exhaustion_full_measure`).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set Filter
open scoped Topology ENNReal

/-! ## 1. Theorem 1.2(a) — All Three Subcases Ruling Out `M_{i, reg}^{(ε, A)}` -/

/-- Elementary Gaussian annulus inequality `1 - exp(-25) > 3/4` (used in Subcases (i) & (ii)). -/
theorem one_sub_exp_neg25_gt_three_fourths : (3 / 4 : ℝ) < 1 - Real.exp (-25 : ℝ) := by
  have h1 : (26 : ℝ) ≤ Real.exp (25 : ℝ) := by
    linarith [Real.add_one_le_exp (25 : ℝ)]
  have hexp : Real.exp (-25 : ℝ) = (Real.exp (25 : ℝ))⁻¹ := Real.exp_neg 25
  rw [hexp]
  have hinv : (Real.exp (25 : ℝ))⁻¹ ≤ (26 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h1
  linarith [show (26 : ℝ)⁻¹ < 1 / 4 by norm_num]

/-- Elementary Gaussian annulus inequality for `k ≥ 2` sheets (used in Subcase (iii)):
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
Given `H > max C_main 2`, `Q := max 2 (2 * exp(2 H))`, and a slice measure `μ` where a nonpositive
integrand `F ≤ 0` satisfies `F x ≤ log(2 / Q) * weight x` on a sheet `S` of Gaussian weight
`∫_S weight ≥ 1/2`, the full integral obeys `∫ F dμ ≤ -H < -C_main`, contradicting Theorem 1.1! -/
theorem thm12_subcase_i_contra {N : Type*} [MeasurableSpace N]
    {μ : Measure N} {F weight : N → ℝ} {S : Set N} {H C_main : ℝ}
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
      have : 2 * Real.exp (2 * H) ≤ Q := hQ_ge
      linarith
    have h1 := Real.log_le_log (by positivity) hdiv_le
    rwa [Real.log_exp] at h1
  -- Restrict nonpositive integral to S: ∫ F dμ ≤ ∫_S F dμ
  have hrest : ∫ x, F x ∂μ ≤ ∫ x in S, F x ∂μ := by
    have hadd := integral_add_compl hS_meas hF_int
    have hcompl_le : ∫ x in Sᶜ, F x ∂μ ≤ 0 :=
      setIntegral_nonpos hS_meas.compl (fun x _ => hF_nonpos x)
    linarith
  have hS_le : ∫ x in S, F x ∂μ ≤ Real.log (2 / Q) * ∫ x in S, weight x ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hF_int.integrableOn (hW_int.const_mul _) hS_meas hF_on_S
  have hmul_le : Real.log (2 / Q) * ∫ x in S, weight x ∂μ ≤ (-2 * H) * (1 / 2) := by
    have hlog_neg : Real.log (2 / Q) ≤ 0 := by linarith
    have h1 : Real.log (2 / Q) * ∫ x in S, weight x ∂μ ≤ (-2 * H) * ∫ x in S, weight x ∂μ :=
      mul_le_mul_of_nonneg_right hlog_le (by linarith)
    have h2 : (-2 * H) * ∫ x in S, weight x ∂μ ≤ (-2 * H) * (1 / 2) :=
      mul_le_mul_of_nonpos_left hW_ge (by linarith)
    exact le_trans h1 h2
  linarith

/-- **Theorem 1.2(a), Subcase (ii) (Parallel planes `m ≥ 2`):**
On the graphical sheet where `r_loc / (Q r_i) ≤ 1.2 / Q` (with `Q := max 2 (2 exp(2 H))`),
since `1.2 / Q < 2 / Q ≤ exp(-2 H)` and sheet weight `≥ 1/2`, we get `∫ F dμ ≤ -H < -C_main`,
contradicting Theorem 1.1! -/
theorem thm12_subcase_ii_contra {N : Type*} [MeasurableSpace N]
    {μ : Measure N} {F weight : N → ℝ} {S : Set N} {H C_main : ℝ}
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
For `H > max C_main 2`, `log(2 * exp(-2 H)) = log 2 - 2 H < -(3 / 2) H`, so integrating over
the `k ≥ 2` smooth sheets carrying Gaussian weight `≥ 1` gives `∫ F dμ ≤ -(3 / 2) H < -H < -C_main`,
contradicting Theorem 1.1! -/
theorem thm12_subcase_iii_contra {N : Type*} [MeasurableSpace N]
    {μ : Measure N} {F weight : N → ℝ} {S : Set N} {H C_main : ℝ}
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

/-- **Theorem 1.2(a) Finite-Cover Assembly:**
Given a finite parabolic cover indexed by `α : Fin M` of `Ū × [T₁, T₂]` where on each region `α`:
* the non-`X` contribution (outside `M_{i,reg}^{(ε, A)}`, which is empty by `eq:no-M-eps`) is bounded
  by `τ₂ * C_53 * A` (from `Theorem 5.3(1)`), and
* the `X^{i, t_α, δ_*}` contribution (where `r_loc ≥ δ_* √τ₁`) is bounded by
  `δ_*⁻² * τ₁⁻¹ * area_α`,
the total spacetime `L^1` integral of `r_loc^{-2}` is uniformly bounded independent of `i`! -/
theorem thm12_part_a_finite_cover_bound {M : ℕ}
    {I_total : ℝ} {I_good I_X : Fin M → ℝ}
    {C_53 A τ₁ τ₂ δ_star area_bound : ℝ}
    (hτ₁ : 0 < τ₁) (hδ : 0 < δ_star)
    (hCover : I_total ≤ ∑ α : Fin M, (I_good α + I_X α))
    (hGood : ∀ α : Fin M, I_good α ≤ τ₂ * C_53 * A)
    (hX : ∀ α : Fin M, I_X α ≤ (δ_star ^ 2 * τ₁)⁻¹ * area_bound) :
    I_total ≤ (M : ℝ) * (τ₂ * C_53 * A + (δ_star ^ 2 * τ₁)⁻¹ * area_bound) := by
  have hsum : ∑ α : Fin M, (I_good α + I_X α) ≤
      ∑ _α : Fin M, (τ₂ * C_53 * A + (δ_star ^ 2 * τ₁)⁻¹ * area_bound) :=
    Finset.sum_le_sum (fun α _ => add_le_add (hGood α) (hX α))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact le_trans hCover hsum

/-! ## 2. Claim 7.2 (`clm:lsc-fatou`) — Pointwise USC, Weak-Limit `lintegral` MCT, and Fatou -/

/-- **Claim 7.2(a) (`clm:lsc-fatou`):**
If every radius `r' < r` with `r` eventually/frequently admissible (`∃ᶠ i, r ≤ rloc_i i`)
obeys `r' ≤ rloc_inf`, then `rloc_inf` dominates every cluster radius `r` and hence
`limsup rloc_i ≤ rloc_inf` (when `rloc_i` is bounded above). -/
theorem claim72_a_rloc_usc {rloc_i : ℕ → ℝ} {rloc_inf : ℝ}
    (hAdm : ∀ r : ℝ, (∃ᶠ (i : ℕ) in atTop, r ≤ rloc_i i) → ∀ r' < r, r' ≤ rloc_inf)
    (hBdd : IsBoundedUnder (· ≤ ·) atTop rloc_i)
    (hCobdd : IsCoboundedUnder (· ≤ ·) atTop rloc_i) :
    Filter.limsup rloc_i atTop ≤ rloc_inf := by
  by_contra hgt
  push_neg at hgt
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

/-- Extended-real inverse-square `r⁻¹ ^ 2` taking value `⊤` whenever `r ≤ 0` (eliminating
`0⁻¹ = 0` so finite `lintegral` proves `0 < r` a.e.!). -/
def rInvSqENN (r : ℝ) : ℝ≥0∞ :=
  if r ≤ 0 then ⊤ else ENNReal.ofReal (r⁻¹ ^ 2)

/-- **Claim 7.2(b) (`clm:lsc-fatou` — Monotone Convergence `δ_n = 1/(n+1) ↓ 0` + A.e. Positivity):**
Given a measurable open set `U` and a **nonnegative** measurable `r_inf : N → ℝ` on `U` (allowing
`r_inf x = 0` on singular points!) such that for every `n : ℕ`,
`∫⁻ x in U, ofReal ((r_inf x + 1 / (n + 1))⁻¹ ^ 2) ∂μ_inf ≤ L_val`, sending `n → ∞` via Monotone
Convergence (`lintegral_iSup`) proves:
1. `∫⁻ x in U, rInvSqENN (r_inf x) ∂μ_inf ≤ L_val` (with `rInvSqENN 0 = ⊤`), AND
2. Whenever `L_val ≠ ⊤`, **`∀ᵐ x ∂(μ_inf.restrict U), 0 < r_inf x`** via `ae_lt_top`! -/
theorem claim72_b_mct_delta_zero {N : Type*} [MeasurableSpace N]
    {μ_inf : Measure N} {U : Set N} {r_inf : N → ℝ} {L_val : ℝ≥0∞}
    (hU_meas : MeasurableSet U)
    (hr_meas : Measurable r_inf)
    (hr_nn : ∀ x ∈ U, 0 ≤ r_inf x)
    (hDelta : ∀ n : ℕ,
      ∫⁻ x in U, ENNReal.ofReal ((r_inf x + 1 / ((n : ℝ) + 1))⁻¹ ^ 2) ∂μ_inf ≤ L_val) :
    (∫⁻ x in U, rInvSqENN (r_inf x) ∂μ_inf ≤ L_val) ∧
    (L_val ≠ ⊤ → ∀ᵐ x ∂(μ_inf.restrict U), 0 < r_inf x) := by
  classical
  let g : ℕ → N → ℝ≥0∞ := fun n x =>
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
        one_div_le_one_div_of_le (by positivity) (by linarith [show (n₁ : ℝ) ≤ (n₂ : ℝ) from Nat.cast_le.mpr hle])
      have hden_pos : 0 < r_inf x + 1 / ((n₂ : ℝ) + 1) := by positivity
      have hinv_le : (r_inf x + 1 / ((n₁ : ℝ) + 1))⁻¹ ≤ (r_inf x + 1 / ((n₂ : ℝ) + 1))⁻¹ :=
        inv_anti₀ hden_pos (by linarith)
      exact pow_le_pow_left₀ (by positivity) hinv_le 2
    · exact le_rfl
  have hg_sup : ∀ x : N, (⨆ n : ℕ, g n x) =
      if x ∈ U then rInvSqENN (r_inf x) else 0 := by
    intro x
    by_cases hx : x ∈ U
    · simp only [g, if_pos hx]
      have hrx_nn : 0 ≤ r_inf x := hr_nn x hx
      by_cases hrx0 : r_inf x ≤ 0
      · have hEq0 : r_inf x = 0 := le_antisymm hrx0 hrx_nn
        unfold rInvSqENN
        rw [if_pos hrx0]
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
        rw [if_neg hrx0]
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
    · simp only [g, if_neg hx, iSup_const]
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
  have htop : rInvSqENN (r_inf x) = ⊤ := by unfold rInvSqENN; rw [if_pos hle]
  exact hx.ne htop

/-- **Claim 7.2(c)–(d) (`clm:lsc-fatou` — Fatou's Lemma in Time):**
Given slice integrals `f_i : ℕ → ℝ → ℝ≥0∞` and `f_inf : ℝ → ℝ≥0∞` obeying
`f_inf t ≤ liminf_i f_i i t` (from Claim 7.2(b)) and uniform spacetime bound
`∫⁻ t in Icc T₁ T₂, f_i i t ≤ C_bound < ⊤` (from Theorem 1.2(a)), Fatou's lemma proves:
* `(d)` `∫⁻ t in Icc T₁ T₂, f_inf t ≤ C_bound`, and
* `(c)` for almost every `t ∈ [T₁, T₂]`, `liminf_i f_i i t < ⊤`! -/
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
    ae_lt_top (Measurable.liminf hf_meas) (ne_of_lt (lt_of_le_of_lt hFatou (lt_top_iff_ne_top.mpr hC_fin)))
  exact ⟨hD, hC⟩

/-! ## 3. Claim 7.3 (`clm:comp-diam`) — Component Count & Diameter-Scale Control -/

/-- **Claim 7.3(b) Single-Ball Floor (`π / 578`):**
If `0 < ρ_j`, `0 < r_j ≤ 8 ρ_j`, and `ρ_* := min (r_j / 4) (ρ_j / 2)`, then
`r_j + ρ_* ≤ 17 ρ_*` (in BOTH regimes `r_j ≤ 2 ρ_j` and `2 ρ_j < r_j ≤ 8 ρ_j`), and
`(π / 2) * ρ_*^2 * (17 * ρ_*)⁻¹ ^ 2 = π / 578 > 0`! -/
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
    · push_neg at hcase
      have heq : ρ_star = ρ_j / 2 := min_eq_right (by linarith)
      rw [heq]; linarith
  have hpi578 : (Real.pi / 2) * ρ_star ^ 2 * (17 * ρ_star)⁻¹ ^ 2 = Real.pi / 578 := by
    field_simp [ne_of_gt hρs_pos]
    ring
  exact ⟨hρs_pos, hρs_le, h17, hpi578⟩

/-- **Claim 7.3(b) Disjoint-Ball Count & Diameter-Scale Bound:**
If `J` disjoint balls each contribute at least `π / 578` to a total integral `≤ M`, then
`(J : ℝ) * (π / 578) ≤ M`, and if `2^J * r ≥ min (diam / 2) (r₀ / 2)` with `diam ≤ D`, then
`max (2^(J + 1)) (2^(J + 1) * D / r₀) * r ≥ diam`! -/
theorem claim73_b_diam_scale_bound {J : ℕ} {M r diam D r₀ : ℝ}
    (hr_nn : 0 ≤ r) (hr₀_pos : 0 < r₀) (hdiam_le : diam ≤ D)
    (hBalls : (J : ℝ) * (Real.pi / 578) ≤ M)
    (hStop : min (diam / 2) (r₀ / 2) ≤ (2 : ℝ) ^ J * r) :
    (J : ℝ) ≤ 578 * M / Real.pi ∧
    diam ≤ max ((2 : ℝ) ^ (J + 1)) ((2 : ℝ) ^ (J + 1) * D / r₀) * r := by
  have hJ_le : (J : ℝ) ≤ 578 * M / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith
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
        rw [div_mul_eq_mul_div, le_div_iff₀ hr₀_pos]
        linarith
      exact le_trans hdiam_le hdiv
    exact le_trans hdiam2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hr_nn)

/-- **Claim 7.3(a) Small-Component Floor (`π / 18`) & Total Component Count:**
Each small component (`r < r̄`) contributes `(π / 8) r^2 * ((3/2) r)⁻¹^2 = π / 18` to the
integral `≤ M`, bounding the number of small components by `18 M / π`; combining with `N_large`
separated large components yields total component count `≤ 18 M / π + N_large`! -/
theorem claim73_a_component_count {N_small N_large : ℕ} {r M : ℝ}
    (hr_pos : 0 < r)
    (hSmall_int : (N_small : ℝ) * ((Real.pi / 8) * r ^ 2 * ((3 / 2 : ℝ) * r)⁻¹ ^ 2) ≤ M) :
    (Real.pi / 8) * r ^ 2 * ((3 / 2 : ℝ) * r)⁻¹ ^ 2 = Real.pi / 18 ∧
    ((N_small + N_large : ℕ) : ℝ) ≤ 18 * M / Real.pi + (N_large : ℝ) := by
  have hpi18 : (Real.pi / 8) * r ^ 2 * ((3 / 2 : ℝ) * r)⁻¹ ^ 2 = Real.pi / 18 := by
    field_simp [ne_of_gt hr_pos]
    ring
  refine ⟨hpi18, ?_⟩
  rw [hpi18] at hSmall_int
  have hNs : (N_small : ℝ) ≤ 18 * M / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith
  push_cast
  linarith

/-! ## 4. Claim 7.4 (`clm:post-dust`) — Full-Measure Open Regular-Time Set & Countable Exhaustion -/

/-- **Claim 7.4 Measure-Theoretic Core (1D Right-Isolated Countability Proof):**
For ANY interval/set `I ⊆ ℝ`, ANY full-measure subset `E ⊆ I` (`volume (I \ E) = 0`), and ANY
positive radius function `δ : ℝ → ℝ` (`∀ t ∈ E, 0 < δ t`), the **open** union
`W := ⋃ t ∈ E, Set.Ioo t (t + δ t)` is open AND has full Lebesgue measure in `I`:
`volume (I \ W) = 0`!
(Proof: every `t ∈ (I \ W) ∩ E` is right-isolated since `(t, t + δ t) ⊆ W`, so picking a rational
`q(t) ∈ (t, t + δ t)` injects `(I \ W) ∩ E` into `ℚ`, proving `(I \ W) ∩ E` is countable and
hence has Lebesgue measure zero!) -/
theorem claim74_open_union_full_measure
    {I E : Set ℝ} {δ : ℝ → ℝ}
    (hE_full : volume (I \ E) = 0)
    (hδ_pos : ∀ t ∈ E, 0 < δ t) :
    let W := ⋃ t ∈ E, Set.Ioo t (t + δ t)
    IsOpen W ∧ volume (I \ W) = 0 := by
  intro W
  have hOpen : IsOpen W := isOpen_biUnion (fun _ _ => isOpen_Ioo)
  refine ⟨hOpen, ?_⟩
  -- Split I \ W ⊆ (I \ E) ∪ ((I \ W) ∩ E)
  set Z' : Set ℝ := (I \ W) ∩ E
  have hSub : I \ W ⊆ (I \ E) ∪ Z' := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact Or.inr ⟨hx, hxE⟩
    · exact Or.inl ⟨hx.1, hxE⟩
  -- Prove Z' is countable by injecting Z' into ℚ via x ↦ q(x) ∈ (x, x + δ x)!
  have hQ_exists : ∀ x : Z', ∃ q : ℚ, (x : ℝ) < (q : ℝ) ∧ (q : ℝ) < (x : ℝ) + δ x := by
    intro ⟨x, hx⟩
    exact exists_rat_btwn (by linarith [hδ_pos x hx.2])
  choose q hq_lo hq_hi using hQ_exists
  have hq_inj : Function.Injective q := by
    intro x₁ x₂ hEq
    by_contra hne
    have hval_ne : (x₁ : ℝ) ≠ (x₂ : ℝ) := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · -- x₁ < x₂ with x₁, x₂ ∈ Z' = (I \ W) ∩ E
      have hx2_not_W : (x₂ : ℝ) ∉ W := x₂.2.1.2
      have hx2_not_Ioo : (x₂ : ℝ) ∉ Set.Ioo (x₁ : ℝ) ((x₁ : ℝ) + δ x₁) :=
        fun h => hx2_not_W (Set.mem_biUnion x₁.2.2 h)
      have hge : (x₁ : ℝ) + δ x₁ ≤ (x₂ : ℝ) := by
        by_contra hlt2; push_neg at hlt2
        exact hx2_not_Ioo ⟨hlt, hlt2⟩
      have hq1_lt : (q x₁ : ℝ) < (x₂ : ℝ) := lt_of_lt_of_le (hq_hi x₁) hge
      have hq2_gt : (x₂ : ℝ) < (q x₂ : ℝ) := hq_lo x₂
      rw [hEq] at hq1_lt
      linarith
    · have hx1_not_W : (x₁ : ℝ) ∉ W := x₁.2.1.2
      have hx1_not_Ioo : (x₁ : ℝ) ∉ Set.Ioo (x₂ : ℝ) ((x₂ : ℝ) + δ x₂) :=
        fun h => hx1_not_W (Set.mem_biUnion x₂.2.2 h)
      have hge : (x₂ : ℝ) + δ x₂ ≤ (x₁ : ℝ) := by
        by_contra hlt2; push_neg at hlt2
        exact hx1_not_Ioo ⟨hgt, hlt2⟩
      have hq2_lt : (q x₂ : ℝ) < (x₁ : ℝ) := lt_of_lt_of_le (hq_hi x₂) hge
      have hq1_gt : (x₁ : ℝ) < (q x₁ : ℝ) := hq_lo x₁
      rw [hEq] at hq1_gt
      linarith
  have hZ'_count : Z'.Countable :=
    Set.countable_coe_iff.mp (Function.Injective.countable hq_inj)
  have hZ'_null : volume Z' = 0 := hZ'_count.measure_zero volume
  have hunion_null : volume ((I \ E) ∪ Z') = 0 :=
    measure_union_null hE_full hZ'_null
  exact measure_mono_null hSub hunion_null

/-- **Claim 7.4 Countable Exhaustion:**
If `W_k` (`k : ℕ`) is a countable family of open full-measure subsets of `I`
(`volume (I \ W_k) = 0`), then their intersection `⋂ k, W_k` has full Lebesgue measure in `I`! -/
theorem claim74_countable_exhaustion_full_measure
    {I : Set ℝ} {W : ℕ → Set ℝ}
    (hFull : ∀ k : ℕ, volume (I \ W k) = 0) :
    volume (I \ ⋂ k : ℕ, W k) = 0 := by
  have hEq : I \ ⋂ k : ℕ, W k = ⋃ k : ℕ, (I \ W k) := by
    ext x; simp
  rw [hEq]
  exact measure_iUnion_null hFull

end CurvedMCFMult1

end
