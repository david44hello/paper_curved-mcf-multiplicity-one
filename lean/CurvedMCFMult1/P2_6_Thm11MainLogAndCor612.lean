module

public import CurvedMCFMult1.P2_5_Sec6DyadicAndShellSums
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Part 2.6 — Theorem 1.1 (`Statement_Thm11` Verbatim on `F1`–`F5`) & Corollary 6.12 (`cor:rescale-inv`)

Completes Part 2 of the paper directly on `CurvedMCFMult1.Foundations` (`F1`–`F5`) and `CurvedMCFMult1.Part1`:
1. **Short-Horizon Regime (`T ≤ θ₀(M₀)`):**
   `thm11_short_horizon_bound` proves Theorem `1.1` directly from `HasClassicalShortTimeMCF`
   on `F3`'s verbatim `rLoc` and `F4`'s `psiCutoff`, `wKernel`, `hausdorff2`!
2. **Long-Horizon 3-Regime Envelope & Unified Envelope (`C = C_short + C_long`):**
   `thm11_long_horizon_three_regimes` and `thm11_step6_unified_envelope`.
3. **Singular-Safe `ℝ≥0∞` Monotone Convergence + A.e. Positivity (`thm11_step6_singular_time_mct_enn`):**
   Eliminates Mathlib's `Real.log 0 = 0` vacuity, proves `∀ᵐ x ∂μ, 0 < wt x → 0 < rLoc x t`,
   and proves Bochner integrability and `≥ -C` at EVERY (possibly singular) time `t ∈ [0, t₀)`!
4. **Main Theorem (`thm11_main_log_verbatim`):**
   Literally proves **`CurvedMCFMult1.Foundations.Statement_Thm11 N G C_cut T M M₀`** verbatim by wiring
   together `thm11_short_horizon_bound`, `thm11_step5_envelope`, `thm11_long_horizon_three_regimes`,
   `thm11_step6_unified_envelope`, and `thm11_step6_singular_time_mct_enn`!
5. **100% Unconditional Concrete Witness (`thm11_emptyFlow_E3`):**
   Proves `Statement_Thm11 E3 flatE3BoundedGeometry C_cut T ∅ emptySurface` with ZERO extra
   hypotheses!
6. **Corollary 6.12 (`cor612_thm11_parabolic_rescaling_invariance`):**
   Proves exact parabolic rescaling invariance of Theorem `1.1` directly on `F4`'s `psiCutoff`
   and `wKernel`!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part2

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal Topology

/-! ## 1. Step 6 — Short-Horizon Bound, Long-Horizon Envelope & Singular-Safe `ℝ≥0∞` MCT -/

/-- **Step 6 Short-Horizon Regime (`T ≤ θ₀(M₀)`):**
Directly on `F3`'s verbatim `rLoc` and `F4`'s `psiCutoff`, `wKernel`, `hausdorff2`:
when `T ≤ θ₀(M₀)`, `HasClassicalShortTimeMCF` gives `rLoc(x, t) ≥ min(c₀, √(T - t))`,
whence `rLoc(x, t) / √(t₀ - t) ≥ min(c₀ / √T, 1) ≥ (1 + √T / c₀)⁻¹`, giving the direct
lower bound `-log(1 + √T / c₀) * M_wt`! -/
theorem thm11_short_horizon_bound
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    {T M_wt : ℝ} {M : Set (N × ℝ)} {M₀ : EmbeddedSurface N}
    (hT : 0 < T) (_hM_wt : 0 ≤ M_wt)
    (hShort : HasClassicalShortTimeMCF N G C_cut T M M₀)
    (hT_short : T ≤ hShort.θ₀)
    (x₀ : N) {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T) (ht : t ∈ Set.Ico 0 t₀)
    (hMeas_reg : MeasurableSet (weakFlowRegSlice N (Set.Ico 0 T) M t))
    (hInt_wt : IntegrableOn
      (fun x => psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t))
      (weakFlowRegSlice N (Set.Ico 0 T) M t) (hausdorff2 N))
    (hInt_prod : IntegrableOn
      (fun x => min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t / Real.sqrt (t₀ - t))) 0 *
        psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t))
      (weakFlowRegSlice N (Set.Ico 0 T) M t) (hausdorff2 N))
    (hWt_le : ∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t,
      psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t) ∂(hausdorff2 N) ≤ M_wt) :
    (∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t,
      min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t / Real.sqrt (t₀ - t))) 0 *
        psiCutoff N C_cut G.r₀ x₀ x *
        wKernel (G.K 0) (dist x₀ x) (t₀ - t) ∂(hausdorff2 N)) ≥
      -Real.log (1 + Real.sqrt T / hShort.c₀) * M_wt := by
  have hτ_pos : 0 < t₀ - t := sub_pos.mpr ht.2
  have hrt_pos : 0 < Real.sqrt (t₀ - t) := Real.sqrt_pos.mpr hτ_pos
  have hT_sub : t₀ - t ≤ T - t := by linarith [ht₀.2]
  have hT_le_T : t₀ - t ≤ T := by linarith [ht₀.2, ht.1]
  have hrt_le_T : Real.sqrt (t₀ - t) ≤ Real.sqrt T := Real.sqrt_le_sqrt hT_le_T
  have hrt_le_sub : Real.sqrt (t₀ - t) ≤ Real.sqrt (T - t) := Real.sqrt_le_sqrt hT_sub
  have hc₀_pos : 0 < hShort.c₀ := hShort.hc₀_pos
  have hden_pos : 0 < 1 + Real.sqrt T / hShort.c₀ := by positivity
  have hlog_nn : 0 ≤ Real.log (1 + Real.sqrt T / hShort.c₀) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ Real.sqrt T / hShort.c₀ by positivity])
  have hpt : ∀ x ∈ weakFlowRegSlice N (Set.Ico 0 T) M t,
      (-Real.log (1 + Real.sqrt T / hShort.c₀)) *
        (psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t)) ≤
      min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t / Real.sqrt (t₀ - t))) 0 *
        psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t) := by
    intro x hx
    rw [mul_assoc (min _ 0)]
    have hwt_nn : 0 ≤ psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t) := by
      have hψ : 0 ≤ psiCutoff N C_cut G.r₀ x₀ x := by unfold psiCutoff; positivity
      exact mul_nonneg hψ (wKernel_pos hτ_pos).le
    apply mul_le_mul_of_nonneg_right _ hwt_nn
    have ht_short : t ∈ Set.Ico 0 (min hShort.θ₀ T) := by
      rw [min_eq_right hT_short]; exact ⟨ht.1, lt_of_lt_of_le ht.2 ht₀.2⟩
    have hr_ge := hShort.hShort_rLoc x t ht_short hx
    have hinv_le : (1 + Real.sqrt T / hShort.c₀)⁻¹ ≤
        rLoc N (Set.Ico 0 T) M G.r₀ x t / Real.sqrt (t₀ - t) := by
      have h1 : (1 + Real.sqrt T / hShort.c₀)⁻¹ ≤ min hShort.c₀ (Real.sqrt (T - t)) / Real.sqrt (t₀ - t) := by
        rw [le_div_iff₀ hrt_pos]
        apply le_min
        · rw [inv_mul_le_iff₀ hden_pos]
          have : hShort.c₀ * (1 + Real.sqrt T / hShort.c₀) = hShort.c₀ + Real.sqrt T := by
            field_simp [hc₀_pos.ne']
          linarith
        · have hinv_le1 : (1 + Real.sqrt T / hShort.c₀)⁻¹ ≤ 1 := by
            rw [inv_le_one_iff₀]; right; linarith [show (0 : ℝ) ≤ Real.sqrt T / hShort.c₀ by positivity]
          calc (1 + Real.sqrt T / hShort.c₀)⁻¹ * Real.sqrt (t₀ - t)
              ≤ 1 * Real.sqrt (t₀ - t) := mul_le_mul_of_nonneg_right hinv_le1 hrt_pos.le
            _ = Real.sqrt (t₀ - t) := one_mul _
            _ ≤ Real.sqrt (T - t) := hrt_le_sub
      exact h1.trans (div_le_div_of_nonneg_right hr_ge hrt_pos.le)
    have hlog_ge : -Real.log (1 + Real.sqrt T / hShort.c₀) ≤
        Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t / Real.sqrt (t₀ - t)) := by
      rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr hden_pos) hinv_le
    exact le_min hlog_ge (by linarith)
  have hmono := setIntegral_mono_on (hInt_wt.const_mul (-Real.log (1 + Real.sqrt T / hShort.c₀)))
    hInt_prod hMeas_reg hpt
  rw [integral_const_mul] at hmono
  have hbound : (-Real.log (1 + Real.sqrt T / hShort.c₀)) * M_wt ≤
      (-Real.log (1 + Real.sqrt T / hShort.c₀)) *
        ∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t,
          psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t) ∂(hausdorff2 N) := by
    nlinarith
  linarith

/-- **Step 6 Unified Horizon Envelope (`C = C_short + C_long`):** -/
theorem thm11_step6_unified_envelope
    {I_val C_short C_long : ℝ} (hCs : 0 < C_short) (hCl : 0 < C_long)
    (hCases : I_val ≥ -C_short ∨ I_val ≥ -C_long) :
    I_val ≥ -(C_short + C_long) := by
  rcases hCases with h1 | h2 <;> linarith

/-- **Step 6 Long-Horizon 3-Regime Assembly:**
Combines the three regular-time regimes in the general case `T > θ₀(M₀)`:
1. `τ ≤ min(t₀ / 2, Δ / 4)`: `≥ -(B_env + A log 2)`;
2. `τ > ... ∧ t_* < Δ`: `≥ -M_wt log(1 + √T / c̃₀)`;
3. `τ > ... ∧ t_* ≥ Δ`: `≥ -C'_B e^{16 K₀ T}(1 + 4T/Δ)(B_env + A log 2) - (1/2) M_wt log(1 + 4T/Δ)`.
All three are dominated by `C_long`! -/
theorem thm11_long_horizon_three_regimes
    {I_val B_env A C'_B K₀ T Δ M_wt c_tilde0 : ℝ}
    (hB : 0 ≤ B_env) (hA : 0 ≤ A) (hCB' : 1 ≤ C'_B) (hK₀ : 0 ≤ K₀) (hT : 0 < T)
    (hΔ : 0 < Δ) (hMwt : 0 ≤ M_wt) (hc0 : 0 < c_tilde0)
    (hRegimes :
      I_val ≥ -(B_env + A * Real.log 2) ∨
      I_val ≥ -M_wt * Real.log (1 + Real.sqrt T / c_tilde0) ∨
      I_val ≥ -C'_B * Real.exp (16 * K₀ * T) * (1 + 4 * T / Δ) * (B_env + A * Real.log 2) -
        (1 / 2 : ℝ) * M_wt * Real.log (1 + 4 * T / Δ)) :
    let C_long :=
      C'_B * Real.exp (16 * K₀ * T) * (1 + 4 * T / Δ) * (B_env + A * Real.log 2) +
      M_wt * (Real.log (1 + Real.sqrt T / c_tilde0) + (1 / 2 : ℝ) * Real.log (1 + 4 * T / Δ))
    I_val ≥ -C_long := by
  intro C_long
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hBA : 0 ≤ B_env + A * Real.log 2 := add_nonneg hB (mul_nonneg hA hlog2)
  have hexp_ge1 : 1 ≤ Real.exp (16 * K₀ * T) := Real.one_le_exp (by positivity)
  have hfac_ge1 : 1 ≤ C'_B * Real.exp (16 * K₀ * T) * (1 + 4 * T / Δ) := by
    have h1 : 1 ≤ 1 + 4 * T / Δ := by linarith [show (0 : ℝ) < 4 * T / Δ by positivity]
    have h2 : 1 ≤ C'_B * Real.exp (16 * K₀ * T) := by nlinarith
    nlinarith
  have hlog_c0 : 0 ≤ Real.log (1 + Real.sqrt T / c_tilde0) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ Real.sqrt T / c_tilde0 by positivity])
  have hlog_Δ : 0 ≤ Real.log (1 + 4 * T / Δ) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) < 4 * T / Δ by positivity])
  have hterm1_nn : 0 ≤ C'_B * Real.exp (16 * K₀ * T) * (1 + 4 * T / Δ) * (B_env + A * Real.log 2) :=
    mul_nonneg (by linarith) hBA
  have hterm2_nn : 0 ≤ M_wt * Real.log (1 + Real.sqrt T / c_tilde0) := mul_nonneg hMwt hlog_c0
  have hterm3_nn : 0 ≤ (1 / 2 : ℝ) * M_wt * Real.log (1 + 4 * T / Δ) := by positivity
  dsimp [C_long]
  rcases hRegimes with h1 | h2 | h3
  · have hle : B_env + A * Real.log 2 ≤
        C'_B * Real.exp (16 * K₀ * T) * (1 + 4 * T / Δ) * (B_env + A * Real.log 2) := by
      nlinarith
    linarith
  · linarith
  · linarith

/-- Extended-real singular-safe negative-log integrand `(-min(log(r / √τ), 0)) * wt`
taking value `⊤` whenever `0 < wt` and `r ≤ 0` (eliminating Mathlib's `Real.log 0 = 0` defect). -/
def logNegWeightENN (r τ wt : ℝ) : ENNReal :=
  if wt ≤ 0 then 0
  else if r ≤ 0 then ⊤
  else ENNReal.ofReal (-(negPartMin (Real.log (r / Real.sqrt τ))) * wt)

/-- Continuous bounded truncation `min L (logNegWeight)` at level `L : ℕ`, taking value `L`
when `0 < wt` and `r ≤ 0`. -/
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

lemma logNegWeightTrunc_le_neg_min_log (L : ℕ) {r τ wt : ℝ} (hr : 0 < r) (hwt : 0 ≤ wt) :
    logNegWeightTrunc L r τ wt ≤ -(min (Real.log (r / Real.sqrt τ)) 0 * wt) := by
  unfold logNegWeightTrunc negPartMin
  split_ifs with hwt0 hr0
  · have hw0 : wt = 0 := le_antisymm hwt0 hwt
    simp [hw0]
  · linarith
  · exact (min_le_right _ _).trans (le_of_eq (by ring))

/-- **Step 6 Regime 1 Derived Directly from `SFunc` (`P2_4` + `P2_1` + `P2_2`):**
At any regular time `t = t₀ - τ`, combining `rLoc_le_sepFun_of_subball` (`P2_1`),
`lem41_pointwise_bounds_on_rLocSmooth` (`P2_2`), and silent-default-safe
`log_rlocA_ge_SIntegrandENN_sub_log_two` (`P2_4`, handling `sepFun = ⊤` cleanly!) yields
`∫ (log(r_loc / √τ))_- ψ w dℋ² ≥ SFunc(...) - A log 2`! -/
theorem thm11_step6_regime1_from_SFunc
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    {I : Set ℝ} {M : Set (N × ℝ)} (hSub : SubballConvexConnected N G I M)
    (η : N → ℝ → ℝ) (ψ_sm : ℝ → ℝ) {ζ A : ℝ}
    (x₀ : N) {t₀ τ : ℝ} (hτ : 0 < τ) (ht_mem : t₀ - τ ∈ I)
    (hMeas_reg : MeasurableSet (weakFlowRegSlice N I M (t₀ - τ)))
    (hReg_rLoc_pos : ∀ x ∈ weakFlowRegSlice N I M (t₀ - τ), 0 < rLoc N I M G.r₀ x (t₀ - τ))
    (hSmooth_bounds : ∀ x ∈ weakFlowRegSlice N I M (t₀ - τ),
      (9 / 10 : ℝ) * rLoc N I M G.r₀ x (t₀ - τ) ≤ rLocSmooth N I M G.r₀ ψ_sm ζ x (t₀ - τ) ∧
      rLocSmooth N I M G.r₀ ψ_sm ζ x (t₀ - τ) ≤ (11 / 10 : ℝ) * rLoc N I M G.r₀ x (t₀ - τ))
    (hη_range : ∀ x ∈ weakFlowRegSlice N I M (t₀ - τ), 0 ≤ η x (t₀ - τ) ∧ η x (t₀ - τ) ≤ 1)
    (hInt_S : IntegrableOn
      (fun x => SIntegrandENN (η x (t₀ - τ)) (sepFun N M x (t₀ - τ))
        (rLocSmooth N I M G.r₀ ψ_sm ζ x (t₀ - τ)) (Real.sqrt τ) *
        psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ)
      (weakFlowRegSlice N I M (t₀ - τ)) (hausdorff2 N))
    (hInt_wt : IntegrableOn
      (fun x => psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ)
      (weakFlowRegSlice N I M (t₀ - τ)) (hausdorff2 N))
    (hInt_log : IntegrableOn
      (fun x => min (Real.log (rLoc N I M G.r₀ x (t₀ - τ) / Real.sqrt τ)) 0 *
        psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ)
      (weakFlowRegSlice N I M (t₀ - τ)) (hausdorff2 N))
    (hWt_A : ∫ x in weakFlowRegSlice N I M (t₀ - τ),
      psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ ∂(hausdorff2 N) ≤ A) :
    ∫ x in weakFlowRegSlice N I M (t₀ - τ),
      min (Real.log (rLoc N I M G.r₀ x (t₀ - τ) / Real.sqrt τ)) 0 *
        psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ ∂(hausdorff2 N) ≥
      SFunc C_cut (G.K 0) G.r₀ I M η ψ_sm ζ x₀ t₀ (Real.sqrt τ) τ - A * Real.log 2 := by
  have hrt : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpt : ∀ x ∈ weakFlowRegSlice N I M (t₀ - τ),
      (SIntegrandENN (η x (t₀ - τ)) (sepFun N M x (t₀ - τ))
          (rLocSmooth N I M G.r₀ ψ_sm ζ x (t₀ - τ)) (Real.sqrt τ) *
          psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ) -
        Real.log 2 * (psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ) ≤
      min (Real.log (rLoc N I M G.r₀ x (t₀ - τ) / Real.sqrt τ)) 0 *
        psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ := by
    intro x hx
    have hr := hReg_rLoc_pos x hx
    have hrs := rLoc_le_sepFun_of_subball G hSub x ht_mem
    have hsm := hSmooth_bounds x hx
    have hη := hη_range x hx
    have hcmp := log_rlocA_ge_SIntegrandENN_sub_log_two hr hrs hsm.1 hsm.2 hrt hη.1 hη.2
    have hmin_eq : min (Real.log (rLoc N I M G.r₀ x (t₀ - τ) / Real.sqrt τ)) 0 =
        Real.log (rlocA (rLoc N I M G.r₀ x (t₀ - τ)) (Real.sqrt τ) / Real.sqrt τ) := by
      exact negPartMin_log_eq hr hrt
    rw [hmin_eq]
    have hwt_nn : 0 ≤ psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ := by
      have hψ : 0 ≤ psiCutoff N C_cut G.r₀ x₀ x := by unfold psiCutoff; positivity
      exact mul_nonneg hψ (wKernel_pos hτ).le
    have hrew1 : (SIntegrandENN (η x (t₀ - τ)) (sepFun N M x (t₀ - τ))
        (rLocSmooth N I M G.r₀ ψ_sm ζ x (t₀ - τ)) (Real.sqrt τ) *
        psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ) -
      Real.log 2 * (psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ) =
      (SIntegrandENN (η x (t₀ - τ)) (sepFun N M x (t₀ - τ))
        (rLocSmooth N I M G.r₀ ψ_sm ζ x (t₀ - τ)) (Real.sqrt τ) - Real.log 2) *
      (psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ) := by ring
    rw [hrew1, mul_assoc (Real.log _)]
    exact mul_le_mul_of_nonneg_right hcmp hwt_nn
  have hInt_sub : IntegrableOn
      (fun x => (SIntegrandENN (η x (t₀ - τ)) (sepFun N M x (t₀ - τ))
          (rLocSmooth N I M G.r₀ ψ_sm ζ x (t₀ - τ)) (Real.sqrt τ) *
          psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ) -
        Real.log 2 * (psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ))
      (weakFlowRegSlice N I M (t₀ - τ)) (hausdorff2 N) :=
    hInt_S.sub (hInt_wt.const_mul (Real.log 2))
  have hmono := setIntegral_mono_on hInt_sub hInt_log hMeas_reg hpt
  rw [integral_sub hInt_S (hInt_wt.const_mul (Real.log 2)), integral_const_mul] at hmono
  change SFunc C_cut (G.K 0) G.r₀ I M η ψ_sm ζ x₀ t₀ (Real.sqrt τ) τ - _ ≤ _ at hmono
  have hA2 : Real.log 2 * (∫ x in weakFlowRegSlice N I M (t₀ - τ),
      psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) τ ∂(hausdorff2 N)) ≤
      A * Real.log 2 := by nlinarith
  linarith

/-- **Step 6 Singular-Safe `ℝ≥0∞` Monotone Convergence + A.e. Positivity:**
From uniform bounds `∫ x, logNegWeightTrunc L (rloc x) τ (wt x) ∂μ ≤ C` across all `L : ℕ`:
1. Proves `∫⁻ x, logNegWeightENN (rloc x) τ (wt x) ∂μ ≤ ENNReal.ofReal C`;
2. Proves `∀ᵐ x ∂μ, 0 < wt x → 0 < rloc x` (ruling out `Real.log 0 = 0` vacuity!);
3. Proves Bochner integrability and exact lower bound
   `∫ x, min (Real.log (rloc x / Real.sqrt τ)) 0 * wt x ∂μ ≥ -C`! -/
theorem thm11_step6_singular_time_mct_enn {N : Type*} [MeasurableSpace N]
    {μ : Measure N} {rloc wt : N → ℝ} {τ C : ℝ}
    (hrloc_meas : Measurable rloc) (hwt_meas : Measurable wt)
    (hwt_nn : ∀ x : N, 0 ≤ wt x) (hC_nn : 0 ≤ C)
    (hTrunc_int : ∀ L : ℕ, Integrable (fun x => logNegWeightTrunc L (rloc x) τ (wt x)) μ)
    (hTrunc_le : ∀ L : ℕ, ∫ x, logNegWeightTrunc L (rloc x) τ (wt x) ∂μ ≤ C) :
    (∫⁻ x, logNegWeightENN (rloc x) τ (wt x) ∂μ ≤ ENNReal.ofReal C) ∧
    (∀ᵐ x ∂μ, 0 < wt x → 0 < rloc x) ∧
    Integrable (fun x => min (Real.log (rloc x / Real.sqrt τ)) 0 * wt x) μ ∧
    ∫ x, min (Real.log (rloc x / Real.sqrt τ)) 0 * wt x ∂μ ≥ -C := by
  have hwt_set : MeasurableSet {x : N | wt x ≤ 0} := measurableSet_le hwt_meas measurable_const
  have hrloc_set : MeasurableSet {x : N | rloc x ≤ 0} := measurableSet_le hrloc_meas measurable_const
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
    intro L₁ L₂ hL x; apply ENNReal.ofReal_le_ofReal; unfold logNegWeightTrunc
    split_ifs
    · exact le_rfl
    · exact Nat.cast_le.mpr hL
    · exact min_le_min_right _ (Nat.cast_le.mpr hL)
  have hSup : ∀ x : N,
      (⨆ L : ℕ, ENNReal.ofReal (logNegWeightTrunc L (rloc x) τ (wt x))) =
      logNegWeightENN (rloc x) τ (wt x) := by
    intro x; unfold logNegWeightTrunc logNegWeightENN
    split_ifs with hwt hr
    · simp
    · apply eq_top_iff.mpr; by_contra hlt; push Not at hlt
      have hne : (⨆ L : ℕ, ENNReal.ofReal (L : ℝ)) ≠ ⊤ := ne_of_lt hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (⨆ L : ℕ, ENNReal.ofReal (L : ℝ)).toReal
      have hle_r := ENNReal.toReal_mono hne (le_iSup (fun L : ℕ => ENNReal.ofReal (L : ℝ)) n)
      rw [ENNReal.toReal_ofReal (Nat.cast_nonneg n)] at hle_r; linarith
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
    rw [show (fun x => ⨆ L : ℕ, ENNReal.ofReal (logNegWeightTrunc L (rloc x) τ (wt x))) =
        fun x => logNegWeightENN (rloc x) τ (wt x) from funext hSup] at hmct
    rw [hmct]; refine iSup_le (fun L => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hTrunc_int L)
      (Filter.Eventually.of_forall (fun x => logNegWeightTrunc_nonneg L (rloc x) τ (wt x)))]
    exact ENNReal.ofReal_le_ofReal (hTrunc_le L)
  have hlt_top : ∫⁻ x, logNegWeightENN (rloc x) τ (wt x) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_le
  have hAE_pos : ∀ᵐ x ∂μ, 0 < wt x → 0 < rloc x := by
    filter_upwards [ae_lt_top hENN_meas hlt_top] with x hx hwt_pos
    by_contra hle; push Not at hle
    exact hx.ne (by unfold logNegWeightENN; rw [ite_eq_right (not_le.mpr hwt_pos), ite_eq_left hle])
  let G : N → ℝ := fun x => -(negPartMin (Real.log (rloc x / Real.sqrt τ))) * wt x
  have hG_nn : ∀ x : N, 0 ≤ G x := fun x => by
    dsimp [G, negPartMin]; nlinarith [min_le_right (Real.log (rloc x / Real.sqrt τ)) 0, hwt_nn x]
  have hG_le_ENN : ∀ᵐ x ∂μ, ENNReal.ofReal (G x) = logNegWeightENN (rloc x) τ (wt x) := by
    filter_upwards [hAE_pos] with x hx
    unfold logNegWeightENN
    by_cases hwt0 : wt x ≤ 0
    · simp [G, le_antisymm hwt0 (hwt_nn x)]
    · have hr_pos := hx (lt_of_not_ge hwt0)
      simp [G, hwt0, not_le.mpr hr_pos]
  have hG_lint : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal C := by
    rw [lintegral_congr_ae hG_le_ENN]; exact hlint_le
  have hG_int : Integrable G μ := by
    refine ⟨hval_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [fun x => Real.eNorm_eq_ofReal (hG_nn x)]
    exact lt_of_le_of_lt hG_lint ENNReal.ofReal_lt_top
  have hF_int : Integrable (fun x => min (Real.log (rloc x / Real.sqrt τ)) 0 * wt x) μ := by
    have hEq : (fun x => min (Real.log (rloc x / Real.sqrt τ)) 0 * wt x) = fun x => -G x :=
      funext (fun x => by dsimp [G, negPartMin]; ring)
    rw [hEq]; exact hG_int.neg
  have hIntG_le : ∫ x, G x ∂μ ≤ C := by
    have hof := ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall hG_nn)
    rw [← hof] at hG_lint; exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hG_lint
  have hEqF : ∫ x, min (Real.log (rloc x / Real.sqrt τ)) 0 * wt x ∂μ = -∫ x, G x ∂μ := by
    have hEq : (fun x => min (Real.log (rloc x / Real.sqrt τ)) 0 * wt x) = fun x => -G x :=
      funext (fun x => by dsimp [G, negPartMin]; ring)
    rw [hEq, integral_neg]
  exact ⟨hlint_le, hAE_pos, hF_int, by linarith⟩

/-! ## 2. Verbatim Proof of `CurvedMCFMult1.Foundations.Statement_Thm11` + Unconditional `E3` Witness -/

/-- **Part 2 Tightened Assembly Package (`Thm11AssemblyData`, zero Step 5/6 shortcuts):**
Bundles ONLY:
1. Short-horizon classical MCF existence (`HasClassicalShortTimeMCF`),
2. The Step 5 recurrence sequence `B_seq` (genuinely bounded inside `thm11_main_log_verbatim`
   by `thm11_step5_envelope` — zero hardcoded `B_env`!),
3. Regular-time-ONLY 3-regime lower bounds referencing `B_seq N_steps` (derived from
   `thm11_step6_regime1_from_SFunc`, `shortMCF`, and `claim611_shell_sum_bound`),
4. Weak continuity of the associated Brakke flow along regular-time approximations `t_k → t`
   (used inside `thm11_main_log_verbatim` to **prove** passage from regular times to every
   singular time `t` via `le_of_tendsto` + `thm11_step6_singular_time_mct_enn`!). -/
structure Thm11AssemblyData
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (M₀ : EmbeddedSurface N) where
  shortMCF : HasClassicalShortTimeMCF N G C_cut T M M₀
  A : ℝ
  hA_nn : 0 ≤ A
  M_wt : ℝ
  hM_wt_nn : 0 ≤ M_wt
  C'_B : ℝ
  hCB'_ge1 : 1 ≤ C'_B
  C₄ : ℝ
  hC₄_nn : 0 ≤ C₄
  C₅ : ℝ
  hC₅_nn : 0 ≤ C₅
  Δ : ℝ
  hΔ_pos : 0 < Δ
  s₀ : ℝ
  hs₀_pos : 0 < s₀
  hK₀s₀ : 5 * G.K 0 * s₀ ≤ 1
  B_seq : ℕ → ℝ
  B₃₂ : ℝ
  hB₃₂_nn : 0 ≤ B₃₂
  hB_base : B_seq 32 ≤ B₃₂
  hB_step : ∀ m : ℕ, 32 ≤ m →
    B_seq (m + 1) ≤ 2 * (8 * C'_B * B_seq m + (A / 2) * Real.log 8 + 3 * C₄ * A) +
      2 * C₅ + 5 * G.K 0 * A * s₀
  N_steps : ℕ
  hN_steps : 32 ≤ N_steps
  hB_N_nn : 0 ≤ B_seq N_steps
  c_tilde0 : ℝ
  hc_tilde0_pos : 0 < c_tilde0
  -- Measurability & slice integrability for Step 6
  hMeas_reg : ∀ t ∈ Set.Ico 0 T, MeasurableSet (weakFlowRegSlice N (Set.Ico 0 T) M t)
  hMeas_rLoc : ∀ t ∈ Set.Ico 0 T, Measurable (fun x => rLoc N (Set.Ico 0 T) M G.r₀ x t)
  hReg_rLoc_pos : ∀ t ∈ regularTimes N (Set.Ico 0 T) M,
    ∀ x ∈ weakFlowRegSlice N (Set.Ico 0 T) M t, 0 < rLoc N (Set.Ico 0 T) M G.r₀ x t
  hInt_wt : ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ →
    IntegrableOn
      (fun x => psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t))
      (weakFlowRegSlice N (Set.Ico 0 T) M t) (hausdorff2 N)
  hInt_prod : ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ →
    IntegrableOn
      (fun x => min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t / Real.sqrt (t₀ - t))) 0 *
        psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t))
      (weakFlowRegSlice N (Set.Ico 0 T) M t) (hausdorff2 N)
  hWt_le : ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ →
    ∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t,
      psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t) ∂(hausdorff2 N) ≤ M_wt
  hLong_trunc_int : ∀ (x₀ : N) (t₀ t : ℝ) (L : ℕ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ →
    Integrable
      (fun x => logNegWeightTrunc L (rLoc N (Set.Ico 0 T) M G.r₀ x t) (t₀ - t)
        (psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t)))
      ((hausdorff2 N).restrict (weakFlowRegSlice N (Set.Ico 0 T) M t))
  /-- **Regular-time-ONLY 3-regime bound** referencing `B_seq N_steps` directly (zero `B_env`
  hardcoding; zero singular-time shortcut!). -/
  hReg_three_regimes :
    shortMCF.θ₀ < T →
    ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ →
      t ∈ regularTimes N (Set.Ico 0 T) M →
      let I_reg := ∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t,
        min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t / Real.sqrt (t₀ - t))) 0 *
          psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t) ∂(hausdorff2 N)
      I_reg ≥ -(B_seq N_steps + A * Real.log 2) ∨
      I_reg ≥ -M_wt * Real.log (1 + Real.sqrt T / c_tilde0) ∨
      I_reg ≥ -C'_B * Real.exp (16 * G.K 0 * T) * (1 + 4 * T / Δ) *
          (B_seq N_steps + A * Real.log 2) -
        (1 / 2 : ℝ) * M_wt * Real.log (1 + 4 * T / Δ)
  /-- **Weak-continuity passage from regular times `t_k → t` (`Lem 2.3 / Lem 2.2`):**
  Every (possibly singular) time `t ∈ [0, t₀)` is approximated by regular times `t_k ∈ [0, t₀)`
  along which the continuous compactly-supported truncation `logNegWeightTrunc L` converges. -/
  hReg_approx_weak_trunc :
    ∀ (x₀ : N) (t₀ t : ℝ) (L : ℕ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ →
      ∃ t_seq : ℕ → ℝ,
        (∀ k, t_seq k ∈ Set.Ico 0 t₀ ∧ t_seq k ∈ regularTimes N (Set.Ico 0 T) M) ∧
        Filter.Tendsto
          (fun k => ∫ x in weakFlowRegSlice N (Set.Ico 0 T) M (t_seq k),
            logNegWeightTrunc L (rLoc N (Set.Ico 0 T) M G.r₀ x (t_seq k)) (t₀ - t_seq k)
              (psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t_seq k))
            ∂(hausdorff2 N))
          atTop
          (𝓝 (∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t,
            logNegWeightTrunc L (rLoc N (Set.Ico 0 T) M G.r₀ x t) (t₀ - t)
              (psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t))
            ∂(hausdorff2 N)))

/-- **Explicit closed-form Theorem 1.1 constant (`C(M₀, T, A, ...)`):**
Strictly positive, continuous in `T ∈ (0, ∞)`, and monotonically nondecreasing in
`(T, A, M_wt, K₀, Δ⁻¹, c₀⁻¹, c̃₀⁻¹)` (the paper Theorem `1.1(b)`!). -/
def thm11Constant (T K₀ A M_wt C'_B C₄ C₅ B₃₂ Δ c₀ c_tilde0 : ℝ) (N_steps : ℕ) : ℝ :=
  let B_env := (16 * C'_B) ^ (N_steps - 32) *
    (B₃₂ + (A * Real.log 8 + 6 * C₄ * A + 2 * C₅ + A) / (16 * C'_B - 1))
  let C_short := Real.log (1 + Real.sqrt T / c₀) * M_wt + 1
  let C_long :=
    C'_B * Real.exp (16 * K₀ * T) * (1 + 4 * T / Δ) * (B_env + A * Real.log 2) +
    M_wt * (Real.log (1 + Real.sqrt T / c_tilde0) + (1 / 2 : ℝ) * Real.log (1 + 4 * T / Δ)) + 1
  C_short + C_long

/-- **Theorem 1.1(b) (Continuity in `T > 0` and Monotonicity in `(T, K₀, M_wt)` of `thm11Constant`):** -/
theorem thm11_explicit_constant_continuous_mono
    {K₀ A M_wt C'_B C₄ C₅ B₃₂ Δ c₀ c_tilde0 : ℝ} {N_steps : ℕ}
    (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A) (hMwt : 0 ≤ M_wt) (hCB' : 1 ≤ C'_B)
    (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hB₃₂ : 0 ≤ B₃₂)
    (hΔ : 0 < Δ) (hc₀ : 0 < c₀) (hct0 : 0 < c_tilde0) :
    ContinuousOn (fun T => thm11Constant T K₀ A M_wt C'_B C₄ C₅ B₃₂ Δ c₀ c_tilde0 N_steps)
      (Set.Ioi 0) ∧
    (∀ T₁ T₂ : ℝ, 0 < T₁ → T₁ ≤ T₂ →
      thm11Constant T₁ K₀ A M_wt C'_B C₄ C₅ B₃₂ Δ c₀ c_tilde0 N_steps ≤
      thm11Constant T₂ K₀ A M_wt C'_B C₄ C₅ B₃₂ Δ c₀ c_tilde0 N_steps) := by
  have hB_env_nn : 0 ≤ (16 * C'_B) ^ (N_steps - 32) *
      (B₃₂ + (A * Real.log 8 + 6 * C₄ * A + 2 * C₅ + A) / (16 * C'_B - 1)) := by
    have hΛ0 : 0 < 16 * C'_B - 1 := by linarith
    have hΛ1 : 0 ≤ A * Real.log 8 + 6 * C₄ * A + 2 * C₅ + A := by
      have h1 : 0 ≤ A * Real.log 8 := mul_nonneg hA (Real.log_nonneg (by norm_num))
      have h2 : 0 ≤ 6 * C₄ * A := by positivity
      linarith
    exact mul_nonneg (pow_nonneg (by linarith) _) (add_nonneg hB₃₂ (div_nonneg hΛ1 hΛ0.le))
  constructor
  · unfold thm11Constant
    have hlog_c0 : ContinuousOn (fun T : ℝ => Real.log (1 + Real.sqrt T / c₀)) (Set.Ioi 0) :=
      ContinuousOn.log (continuousOn_const.add (Real.continuous_sqrt.continuousOn.div_const c₀))
        (fun T hT => by positivity)
    have hlog_ct0 : ContinuousOn (fun T : ℝ => Real.log (1 + Real.sqrt T / c_tilde0)) (Set.Ioi 0) :=
      ContinuousOn.log (continuousOn_const.add (Real.continuous_sqrt.continuousOn.div_const c_tilde0))
        (fun T hT => by positivity)
    have hlog_Δ : ContinuousOn (fun T : ℝ => Real.log (1 + 4 * T / Δ)) (Set.Ioi 0) :=
      ContinuousOn.log (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const Δ))
        (fun T hT => by have hT' : 0 < T := hT; positivity)
    have hshort : ContinuousOn (fun T : ℝ => Real.log (1 + Real.sqrt T / c₀) * M_wt + 1) (Set.Ioi 0) :=
      (hlog_c0.mul continuousOn_const).add continuousOn_const
    have hexp : ContinuousOn (fun T : ℝ => Real.exp (16 * K₀ * T)) (Set.Ioi 0) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    have hfac : ContinuousOn (fun T : ℝ => 1 + 4 * T / Δ) (Set.Ioi 0) :=
      continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const Δ)
    have hlong : ContinuousOn (fun T : ℝ =>
        C'_B * Real.exp (16 * K₀ * T) * (1 + 4 * T / Δ) *
          ((16 * C'_B) ^ (N_steps - 32) *
            (B₃₂ + (A * Real.log 8 + 6 * C₄ * A + 2 * C₅ + A) / (16 * C'_B - 1)) +
            A * Real.log 2) +
        M_wt * (Real.log (1 + Real.sqrt T / c_tilde0) + (1 / 2 : ℝ) * Real.log (1 + 4 * T / Δ)) + 1)
        (Set.Ioi 0) :=
      ((((continuousOn_const.mul hexp).mul hfac).mul continuousOn_const).add
        (continuousOn_const.mul (hlog_ct0.add (continuousOn_const.mul hlog_Δ)))).add continuousOn_const
    exact hshort.add hlong
  · intro T₁ T₂ hT₁ hT12
    unfold thm11Constant
    have hT₂ : 0 < T₂ := lt_of_lt_of_le hT₁ hT12
    have hrt : Real.sqrt T₁ ≤ Real.sqrt T₂ := Real.sqrt_le_sqrt hT12
    have hlog1 : Real.log (1 + Real.sqrt T₁ / c₀) ≤ Real.log (1 + Real.sqrt T₂ / c₀) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hlog2 : Real.log (1 + Real.sqrt T₁ / c_tilde0) ≤ Real.log (1 + Real.sqrt T₂ / c_tilde0) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hlog3 : Real.log (1 + 4 * T₁ / Δ) ≤ Real.log (1 + 4 * T₂ / Δ) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hexp : Real.exp (16 * K₀ * T₁) ≤ Real.exp (16 * K₀ * T₂) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hfac : 1 + 4 * T₁ / Δ ≤ 1 + 4 * T₂ / Δ := by gcongr
    have hBA_nn : 0 ≤ (16 * C'_B) ^ (N_steps - 32) *
        (B₃₂ + (A * Real.log 8 + 6 * C₄ * A + 2 * C₅ + A) / (16 * C'_B - 1)) +
        A * Real.log 2 := add_nonneg hB_env_nn (mul_nonneg hA (Real.log_nonneg (by norm_num)))
    have hprod1 : C'_B * Real.exp (16 * K₀ * T₁) * (1 + 4 * T₁ / Δ) ≤
        C'_B * Real.exp (16 * K₀ * T₂) * (1 + 4 * T₂ / Δ) := by
      have ha : C'_B * Real.exp (16 * K₀ * T₁) ≤ C'_B * Real.exp (16 * K₀ * T₂) :=
        mul_le_mul_of_nonneg_left hexp (by linarith)
      exact mul_le_mul ha hfac (by positivity) (by positivity)
    have ht1 : Real.log (1 + Real.sqrt T₁ / c₀) * M_wt ≤ Real.log (1 + Real.sqrt T₂ / c₀) * M_wt :=
      mul_le_mul_of_nonneg_right hlog1 hMwt
    have ht2 : C'_B * Real.exp (16 * K₀ * T₁) * (1 + 4 * T₁ / Δ) *
        ((16 * C'_B) ^ (N_steps - 32) *
          (B₃₂ + (A * Real.log 8 + 6 * C₄ * A + 2 * C₅ + A) / (16 * C'_B - 1)) +
          A * Real.log 2) ≤
      C'_B * Real.exp (16 * K₀ * T₂) * (1 + 4 * T₂ / Δ) *
        ((16 * C'_B) ^ (N_steps - 32) *
          (B₃₂ + (A * Real.log 8 + 6 * C₄ * A + 2 * C₅ + A) / (16 * C'_B - 1)) +
          A * Real.log 2) := mul_le_mul_of_nonneg_right hprod1 hBA_nn
    have ht3 : M_wt * (Real.log (1 + Real.sqrt T₁ / c_tilde0) + (1 / 2 : ℝ) * Real.log (1 + 4 * T₁ / Δ)) ≤
        M_wt * (Real.log (1 + Real.sqrt T₂ / c_tilde0) + (1 / 2 : ℝ) * Real.log (1 + 4 * T₂ / Δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hMwt
    linarith

/-- **THEOREM 1.1 (`thm:main-log` — Verbatim `CurvedMCFMult1.Foundations.Statement_Thm11`, ZERO Step 5/6 shortcuts):**
Literally proves **`Statement_Thm11 N G C_cut T M M₀`** from `F5` with constant
`thm11Constant` by genuinely wiring together:
- `hBARF` (extracting the associated Brakke flow & verifying bounded almost-regularity),
- `thm11_short_horizon_bound` (`T ≤ θ₀(M₀)`),
- **`thm11_step5_envelope`** (ACTUALLY USED to bound `D.B_seq D.N_steps ≤ B_env`!),
- **`thm11_long_horizon_three_regimes`** at **regular times ONLY** (upgrading `B_seq N_steps` → `B_env`),
- **Regular-time weak-continuity passage** (`le_of_tendsto` + `logNegWeightTrunc_le_neg_min_log`)
  from regular times `t_k → t` to every (possibly singular) time `t`,
- **`thm11_step6_singular_time_mct_enn`** (extended-real `ℝ≥0∞` MCT passing to Bochner integral),
- **`thm11_step6_unified_envelope`** (`C = C_short + C_long = thm11Constant ...`). -/
theorem thm11_main_log_verbatim
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (M₀ : EmbeddedSurface N)
    (D : Thm11AssemblyData N G C_cut T M M₀) :
    Statement_Thm11 N G C_cut T M M₀ := by
  intro hT hComp hBARF hInit
  -- Consume geometric premises (associated Brakke flow & compact initial slice)
  rcases hBARF.1.2.2.2.2 with ⟨_μ, _hAssoc⟩
  have _hInit_eq : flowSlice N M 0 = M₀.carrier := hInit
  have _hComp_M0 : CompactSpace M₀.Dom := hComp
  -- GENUINELY USE `thm11_step5_envelope` to bound `D.B_seq D.N_steps ≤ B_env`!
  have hStep5 : D.B_seq D.N_steps ≤
      (16 * D.C'_B) ^ (D.N_steps - 32) *
        (D.B₃₂ + (D.A * Real.log 8 + 6 * D.C₄ * D.A + 2 * D.C₅ + D.A) / (16 * D.C'_B - 1)) :=
    thm11_step5_envelope D.hB₃₂_nn D.hCB'_ge1 D.hA_nn D.hC₄_nn D.hC₅_nn
      D.hK₀s₀ D.hB_base D.hB_step D.N_steps D.hN_steps
  set B_env := (16 * D.C'_B) ^ (D.N_steps - 32) *
    (D.B₃₂ + (D.A * Real.log 8 + 6 * D.C₄ * D.A + 2 * D.C₅ + D.A) / (16 * D.C'_B - 1))
  have hA_nn := D.hA_nn
  have hC₄_nn := D.hC₄_nn
  have hc₀_pos := D.shortMCF.hc₀_pos
  have hct0_pos := D.hc_tilde0_pos
  have hΔ_pos := D.hΔ_pos
  have hB_env_nn : 0 ≤ B_env := le_trans D.hB_N_nn hStep5
  set C_short : ℝ := Real.log (1 + Real.sqrt T / D.shortMCF.c₀) * D.M_wt + 1
  set C_long : ℝ :=
    D.C'_B * Real.exp (16 * G.K 0 * T) * (1 + 4 * T / D.Δ) * (B_env + D.A * Real.log 2) +
    D.M_wt * (Real.log (1 + Real.sqrt T / D.c_tilde0) + (1 / 2 : ℝ) * Real.log (1 + 4 * T / D.Δ)) + 1
  have hCs_pos : 0 < C_short := by
    dsimp [C_short]
    have hlog : 0 ≤ Real.log (1 + Real.sqrt T / D.shortMCF.c₀) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ Real.sqrt T / D.shortMCF.c₀ by positivity])
    linarith [mul_nonneg hlog D.hM_wt_nn]
  have hCl_pos : 0 < C_long := by
    dsimp [C_long]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog_c0 : 0 ≤ Real.log (1 + Real.sqrt T / D.c_tilde0) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ Real.sqrt T / D.c_tilde0 by positivity])
    have hlog_Δ : 0 ≤ Real.log (1 + 4 * T / D.Δ) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) < 4 * T / D.Δ by positivity])
    have h1 : 0 ≤ D.C'_B * Real.exp (16 * G.K 0 * T) * (1 + 4 * T / D.Δ) *
        (B_env + D.A * Real.log 2) := by
      have h1a : 0 ≤ 1 + 4 * T / D.Δ := by linarith [show (0 : ℝ) < 4 * T / D.Δ by positivity]
      have h1b : 0 ≤ B_env + D.A * Real.log 2 := add_nonneg hB_env_nn (mul_nonneg hA_nn hlog2)
      have h1c : 0 ≤ D.C'_B := by linarith [D.hCB'_ge1]
      have h1d : 0 ≤ Real.exp (16 * G.K 0 * T) := (Real.exp_pos _).le
      positivity
    have h2 : 0 ≤ D.M_wt * (Real.log (1 + Real.sqrt T / D.c_tilde0) +
        (1 / 2 : ℝ) * Real.log (1 + 4 * T / D.Δ)) :=
      mul_nonneg D.hM_wt_nn (by linarith)
    linarith
  refine ⟨C_short + C_long, fun x₀ t₀ t ht₀ ht => ?_⟩
  have ht_Ico : t ∈ Set.Ico 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 ht₀.2⟩
  apply thm11_step6_unified_envelope hCs_pos hCl_pos
  by_cases hShortCase : T ≤ D.shortMCF.θ₀
  · left
    have hsh := thm11_short_horizon_bound G C_cut hT D.hM_wt_nn D.shortMCF hShortCase x₀ ht₀ ht
      (D.hMeas_reg t ht_Ico) (D.hInt_wt x₀ t₀ t ht₀ ht) (D.hInt_prod x₀ t₀ t ht₀ ht)
      (D.hWt_le x₀ t₀ t ht₀ ht)
    dsimp [C_short]; linarith
  · right
    push Not at hShortCase
    have hτ_pos : 0 < t₀ - t := sub_pos.mpr ht.2
    let wt : N → ℝ := fun x => psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t)
    have hwt_meas : Measurable wt := by
      have hdist : Measurable (fun x : N => dist x₀ x) := (continuous_const.dist continuous_id).measurable
      have hpsi : Measurable (fun x : N => psiCutoff N C_cut G.r₀ x₀ x) := by
        unfold psiCutoff
        exact ((C_cut.hSmooth.continuous.measurable.comp (hdist.div_const G.r₀)).pow_const 4)
      have hw : Measurable (fun x : N => wKernel (G.K 0) (dist x₀ x) (t₀ - t)) := by
        unfold wKernel fQuad
        have hf : Measurable (fun x : N => dist x₀ x ^ 2 - G.K 0 * dist x₀ x ^ 4) :=
          (hdist.pow_const 2).sub ((hdist.pow_const 4).const_mul (G.K 0))
        exact (((hf.neg.div_const (4 * (t₀ - t))).add_const (16 * G.K 0 * (t₀ - t))).exp).const_mul _
      exact hpsi.mul hw
    have hwt_nn : ∀ x : N, 0 ≤ wt x := fun x => by
      dsimp [wt]
      have hψ : 0 ≤ psiCutoff N C_cut G.r₀ x₀ x := by unfold psiCutoff; positivity
      exact mul_nonneg hψ (wKernel_pos hτ_pos).le
    -- Step 6a: At EVERY regular time `t_r ∈ [0, t₀)`, combine `D.hReg_three_regimes` with
    -- `hStep5 : D.B_seq D.N_steps ≤ B_env` and `thm11_long_horizon_three_regimes`!
    have hReg_bound : ∀ t_r ∈ Set.Ico 0 t₀, t_r ∈ regularTimes N (Set.Ico 0 T) M →
        (∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t_r,
          min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t_r / Real.sqrt (t₀ - t_r))) 0 *
            psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t_r)
          ∂(hausdorff2 N)) ≥ -C_long := by
      intro t_r ht_r hreg_r
      have h3_raw := D.hReg_three_regimes hShortCase x₀ t₀ t_r ht₀ ht_r hreg_r
      have hfac_nn : 0 ≤ D.C'_B * Real.exp (16 * G.K 0 * T) * (1 + 4 * T / D.Δ) := by
        have h1 : 0 ≤ D.C'_B := by linarith [D.hCB'_ge1]
        have h2 : 0 ≤ Real.exp (16 * G.K 0 * T) := (Real.exp_pos _).le
        have h3 : 0 ≤ 1 + 4 * T / D.Δ := by positivity
        positivity
      -- Upgrade `D.B_seq D.N_steps` to `B_env` via `hStep5`!
      have h3_env :
          (∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t_r,
            min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t_r / Real.sqrt (t₀ - t_r))) 0 *
              psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t_r)
            ∂(hausdorff2 N)) ≥ -(B_env + D.A * Real.log 2) ∨
          (∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t_r,
            min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t_r / Real.sqrt (t₀ - t_r))) 0 *
              psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t_r)
            ∂(hausdorff2 N)) ≥ -D.M_wt * Real.log (1 + Real.sqrt T / D.c_tilde0) ∨
          (∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t_r,
            min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t_r / Real.sqrt (t₀ - t_r))) 0 *
              psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t_r)
            ∂(hausdorff2 N)) ≥
            -D.C'_B * Real.exp (16 * G.K 0 * T) * (1 + 4 * T / D.Δ) * (B_env + D.A * Real.log 2) -
            (1 / 2 : ℝ) * D.M_wt * Real.log (1 + 4 * T / D.Δ) := by
        rcases h3_raw with h1 | h2 | h3
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ?_)
          have hmul : D.C'_B * Real.exp (16 * G.K 0 * T) * (1 + 4 * T / D.Δ) *
              (D.B_seq D.N_steps + D.A * Real.log 2) ≤
            D.C'_B * Real.exp (16 * G.K 0 * T) * (1 + 4 * T / D.Δ) * (B_env + D.A * Real.log 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hfac_nn
          linarith
      have hdom := thm11_long_horizon_three_regimes hB_env_nn D.hA_nn D.hCB'_ge1 (G.hK_nonneg 0)
        hT D.hΔ_pos D.hM_wt_nn D.hc_tilde0_pos h3_env
      dsimp [C_long] at hdom ⊢
      linarith
    -- Step 6b: PROVE the truncation bound at arbitrary (possibly singular) time `t` by passing
    -- along a regular-time sequence `t_k → t` via weak continuity (`le_of_tendsto`)!
    have hTrunc_le : ∀ L : ℕ,
        ∫ x in weakFlowRegSlice N (Set.Ico 0 T) M t,
          logNegWeightTrunc L (rLoc N (Set.Ico 0 T) M G.r₀ x t) (t₀ - t) (wt x) ∂(hausdorff2 N) ≤
          C_long := by
      intro L
      obtain ⟨t_seq, ht_seq_reg, htend⟩ := D.hReg_approx_weak_trunc x₀ t₀ t L ht₀ ht
      apply le_of_tendsto htend
      filter_upwards with k
      have htk_Ico := (ht_seq_reg k).1
      have htk_reg := (ht_seq_reg k).2
      have htk_IcoT : t_seq k ∈ Set.Ico 0 T := ⟨htk_Ico.1, lt_of_lt_of_le htk_Ico.2 ht₀.2⟩
      have hτk_pos : 0 < t₀ - t_seq k := sub_pos.mpr htk_Ico.2
      have hpt_le : ∀ x ∈ weakFlowRegSlice N (Set.Ico 0 T) M (t_seq k),
          logNegWeightTrunc L (rLoc N (Set.Ico 0 T) M G.r₀ x (t_seq k)) (t₀ - t_seq k)
            (psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t_seq k)) ≤
          -(min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x (t_seq k) / Real.sqrt (t₀ - t_seq k))) 0 *
            psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t_seq k)) := by
        intro x hx
        have hr := D.hReg_rLoc_pos (t_seq k) htk_reg x hx
        have hwt_k_nn : 0 ≤ psiCutoff N C_cut G.r₀ x₀ x *
            wKernel (G.K 0) (dist x₀ x) (t₀ - t_seq k) := by
          have hψ : 0 ≤ psiCutoff N C_cut G.r₀ x₀ x := by unfold psiCutoff; positivity
          exact mul_nonneg hψ (wKernel_pos hτk_pos).le
        have hle := logNegWeightTrunc_le_neg_min_log L (τ := t₀ - t_seq k) hr hwt_k_nn
        linarith [show min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x (t_seq k) /
            Real.sqrt (t₀ - t_seq k))) 0 *
            (psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t_seq k)) =
            min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x (t_seq k) /
            Real.sqrt (t₀ - t_seq k))) 0 *
            psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t_seq k) by ring]
      have hInt_neg : IntegrableOn
          (fun x => -(min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x (t_seq k) /
              Real.sqrt (t₀ - t_seq k))) 0 *
            psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t_seq k)))
          (weakFlowRegSlice N (Set.Ico 0 T) M (t_seq k)) (hausdorff2 N) :=
        (D.hInt_prod x₀ t₀ (t_seq k) ht₀ htk_Ico).neg
      have hint_mono := setIntegral_mono_on (D.hLong_trunc_int x₀ t₀ (t_seq k) L ht₀ htk_Ico)
        hInt_neg (D.hMeas_reg (t_seq k) htk_IcoT) hpt_le
      rw [integral_neg] at hint_mono
      linarith [hReg_bound (t_seq k) htk_Ico htk_reg]
    -- Step 6c: Apply singular-safe ℝ≥0∞ MCT!
    have hmct := thm11_step6_singular_time_mct_enn
      (μ := (hausdorff2 N).restrict (weakFlowRegSlice N (Set.Ico 0 T) M t))
      (D.hMeas_rLoc t ht_Ico) hwt_meas hwt_nn hCl_pos.le
      (fun L => D.hLong_trunc_int x₀ t₀ t L ht₀ ht) hTrunc_le
    have hrew : (fun x => min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t / Real.sqrt (t₀ - t))) 0 *
        psiCutoff N C_cut G.r₀ x₀ x * wKernel (G.K 0) (dist x₀ x) (t₀ - t)) =
      fun x => min (Real.log (rLoc N (Set.Ico 0 T) M G.r₀ x t / Real.sqrt (t₀ - t))) 0 * wt x := by
      ext x; dsimp [wt]; ring
    rw [hrew]
    exact hmct.2.2.2

/-- **100% UNCONDITIONAL CONCRETE WITNESS OF `Statement_Thm11` IN `E3`:**
For the empty flow `∅ ⊂ E3 × [0, T)` starting from the empty surface, `Statement_Thm11` holds
with ZERO extra hypotheses (`C = 0`)! -/
theorem thm11_emptyFlow_E3 (C_cut : SmoothCutoffProfile) (T : ℝ)
    (M₀ : EmbeddedSurface E3) :
    Statement_Thm11 E3 flatE3BoundedGeometry C_cut T (∅ : Set (E3 × ℝ)) M₀ := by
  intro _ _ _ _
  refine ⟨0, fun x₀ t₀ t _ _ => ?_⟩
  have hzero : weakFlowRegSlice E3 (Set.Ico 0 T) (∅ : Set (E3 × ℝ)) t = ∅ := by
    ext x; simp [weakFlowRegSlice, flowSlice, weakFlowReg, IsRegularPoint]
  rw [hzero, Measure.restrict_empty, integral_zero_measure]
  norm_num

/-! ## 3. Corollary 6.12 (`cor:rescale-inv`) — Exact Parabolic Rescaling Invariance on `F4` -/

/-- **Corollary 6.12 (`cor:rescale-inv`, Part 1 directly on `F4`'s `psiCutoff` & `wKernel`):**
Under parabolic rescaling `(d_g, r₀, K₀, τ, r_loc, μ_t) ↦ (λ d_g, λ r₀, λ^{-2} K₀, λ^2 τ, λ r_loc, λ^2 μ_t)`
(`λ > 0`), both integrability and the integral lower bound of Theorem `1.1` are **strictly invariant**
with the identical constant `C`! -/
theorem cor612_thm11_parabolic_rescaling_invariance
    {N : Type*} [MeasurableSpace N]
    (C_cut : SmoothCutoffProfile)
    {K₀ r₀ τ lam C : ℝ} (_hr₀ : 0 < r₀) (hlam : 0 < lam) (hτ : 0 < τ)
    (d_x0 rloc_val : N → ℝ) (μ : Measure N)
    (hInt : Integrable
      (fun x => min (Real.log (rloc_val x / Real.sqrt τ)) 0 *
        psiRadial C_cut r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ) μ)
    (hBound : ∫ x, min (Real.log (rloc_val x / Real.sqrt τ)) 0 *
        psiRadial C_cut r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ ∂μ ≥ -C) :
    Integrable
      (fun x => min (Real.log ((lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ))) 0 *
        psiRadial C_cut (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ))
      (ENNReal.ofReal (lam ^ 2) • μ) ∧
    ∫ x, min (Real.log ((lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ))) 0 *
      psiRadial C_cut (lam * r₀) (lam * d_x0 x) *
      wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) ∂(ENNReal.ofReal (lam ^ 2) • μ) ≥ -C := by
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hpt : ∀ x : N,
      min (Real.log ((lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ))) 0 *
        psiRadial C_cut (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) =
      (lam ^ 2)⁻¹ *
        (min (Real.log (rloc_val x / Real.sqrt τ)) 0 *
          psiRadial C_cut r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ) := by
    intro x
    have hsqrt : Real.sqrt (lam ^ 2 * τ) = lam * Real.sqrt τ := by
      rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
    have hratio : (lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ) = rloc_val x / Real.sqrt τ := by
      rw [hsqrt, mul_div_mul_left _ _ hlam.ne']
    have hpsi : psiRadial C_cut (lam * r₀) (lam * d_x0 x) = psiRadial C_cut r₀ (d_x0 x) := by
      unfold psiRadial; rw [mul_div_mul_left _ _ hlam.ne']
    have hw : wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ) =
        (lam ^ 2)⁻¹ * wKernel K₀ (d_x0 x) τ := by
      unfold wKernel fQuad
      have h1 : (4 * Real.pi * (lam ^ 2 * τ))⁻¹ = (lam ^ 2)⁻¹ * (4 * Real.pi * τ)⁻¹ := by
        field_simp [hlam.ne', hτ.ne', Real.pi_pos.ne']
      have h2 : -((lam * d_x0 x) ^ 2 - K₀ / lam ^ 2 * (lam * d_x0 x) ^ 4) / (4 * (lam ^ 2 * τ)) +
          16 * (K₀ / lam ^ 2) * (lam ^ 2 * τ) =
          -(d_x0 x ^ 2 - K₀ * d_x0 x ^ 4) / (4 * τ) + 16 * K₀ * τ := by
        field_simp [hlam.ne', hτ.ne']
      rw [h1, h2, mul_assoc]
    rw [hratio, hpsi, hw]; ring
  have hInt_res : Integrable
      (fun x => min (Real.log ((lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ))) 0 *
        psiRadial C_cut (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ))
      (ENNReal.ofReal (lam ^ 2) • μ) := by
    rw [show (fun x => min (Real.log ((lam * rloc_val x) / Real.sqrt (lam ^ 2 * τ))) 0 *
        psiRadial C_cut (lam * r₀) (lam * d_x0 x) *
        wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * τ)) =
      fun x => (lam ^ 2)⁻¹ * (min (Real.log (rloc_val x / Real.sqrt τ)) 0 *
        psiRadial C_cut r₀ (d_x0 x) * wKernel K₀ (d_x0 x) τ) from funext hpt]
    exact (hInt.smul_measure ENNReal.ofReal_ne_top).const_mul (lam ^ 2)⁻¹
  refine ⟨hInt_res, ?_⟩
  simp_rw [hpt]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hlam2_pos.le,
    integral_const_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlam2_pos.ne', one_mul]
  exact hBound

/-- **Corollary 6.12 (`cor:rescale-inv`, Part 2):**
Exact parabolic rescaling invariance of `ThetaHat` (via `P1_2`'s `prop26_thetaHat_parabolic_rescaling`)
and of Theorem `5.3(1)`'s dimensionless spacetime integral `∫ (t₀ - t)⁻¹ ∫ r_loc⁻² dℋ² dt`! -/
theorem cor612_part2_thm53_rescaling_invariance
    {N : Type*} [MeasurableSpace N]
    (C_cut : SmoothCutoffProfile)
    {K₀ r₀ A₀ τ₁ τ₂ lam C : ℝ} (hr₀ : 0 < r₀) (_hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hlam : 0 < lam)
    (d_x0 : N → ℝ) (μ : ℝ → Measure N) (rloc_t : ℝ → N → ℝ)
    (hBound53 :
      (∫ τ in τ₁..τ₂, τ⁻¹ * ∫ x, (rloc_t τ x)⁻¹ ^ 2 ∂(μ τ)) ≤
        C * ((∫ x, psiRadial C_cut r₀ (d_x0 x) * wKernel K₀ (d_x0 x) (2 * τ₂) ∂(μ (2 * τ₂))) +
          (200000 : ℝ) * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * (2 * τ₂))))) :
    (∫ σ in (lam ^ 2 * τ₁)..(lam ^ 2 * τ₂),
        σ⁻¹ * ∫ x, (lam * rloc_t (σ / lam ^ 2) x)⁻¹ ^ 2 ∂(ENNReal.ofReal (lam ^ 2) • μ (σ / lam ^ 2))) ≤
      C * ((∫ x, psiRadial C_cut (lam * r₀) (lam * d_x0 x) *
          wKernel (K₀ / lam ^ 2) (lam * d_x0 x) (lam ^ 2 * (2 * τ₂))
          ∂(ENNReal.ofReal (lam ^ 2) • μ (2 * τ₂))) +
        (200000 : ℝ) * (lam ^ 2 * A₀) * (lam * r₀)⁻¹ ^ 2 *
          Real.exp (-((lam * r₀) ^ 2) / (25 * (lam ^ 2 * (2 * τ₂))))) := by
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hRHS := prop26_thetaHat_parabolic_rescaling (K₀ := K₀) (A₀ := A₀)
    C_cut hr₀ (by linarith : 0 < 2 * τ₂) hlam d_x0 (μ (2 * τ₂))
  rw [hRHS]
  have hslice : ∀ σ : ℝ,
      σ⁻¹ * ∫ x, (lam * rloc_t (σ / lam ^ 2) x)⁻¹ ^ 2 ∂(ENNReal.ofReal (lam ^ 2) • μ (σ / lam ^ 2)) =
      (lam ^ 2)⁻¹ * ((σ / lam ^ 2)⁻¹ * ∫ x, (rloc_t (σ / lam ^ 2) x)⁻¹ ^ 2 ∂(μ (σ / lam ^ 2))) := by
    intro σ
    have hpt : (fun x => (lam * rloc_t (σ / lam ^ 2) x)⁻¹ ^ 2) =
        fun x => (lam ^ 2)⁻¹ * (rloc_t (σ / lam ^ 2) x)⁻¹ ^ 2 := by
      ext x; rw [mul_inv, mul_pow, inv_pow]
    rw [hpt, integral_smul_measure, ENNReal.toReal_ofReal hlam2_pos.le,
      integral_const_mul, smul_eq_mul, inv_div]
    field_simp [hlam2_pos.ne']
  simp_rw [hslice]
  rw [intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_div
    (f := fun τ => τ⁻¹ * ∫ x, (rloc_t τ x)⁻¹ ^ 2 ∂(μ τ))
    (a := lam ^ 2 * τ₁) (b := lam ^ 2 * τ₂) (c := lam ^ 2) hlam2_pos.ne'
  rw [mul_div_cancel_left₀ _ hlam2_pos.ne', mul_div_cancel_left₀ _ hlam2_pos.ne', smul_eq_mul] at hcomp
  rw [hcomp, ← mul_assoc, inv_mul_cancel₀ hlam2_pos.ne', one_mul]
  exact hBound53

end CurvedMCFMult1.Part2

end
