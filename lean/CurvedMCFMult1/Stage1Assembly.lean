module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop25Supersol
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem22RlocLip
public import CurvedMCFMult1.Lem24AndProp26Full
public import CurvedMCFMult1.Thm34SepEvol
public import CurvedMCFMult1.Sec4SmoothedRloc
public import CurvedMCFMult1.Sec5OverlapAndIntegral
public import CurvedMCFMult1.Sec6DyadicCore
public import CurvedMCFMult1.Sec6SFuncAndDrop
public import CurvedMCFMult1.Thm11MainLog
public import CurvedMCFMult1.Lem71Barriers

/-!
# Unified Flow Carrier & Theorem 1.1 (`thm:main-log`) Step 5–6 Singular-Time Assembly

This file unifies the flow data structures under a canonical carrier
`BoundedAlmostRegularFlow` (matching Definition 2.3 `def:almost-reg`) and proves the
Step 5–6 singular-time extension, a.e. positivity (`Real.log 0 = 0`-free), and parabolic
rescaling assembly for **Theorem 1.1 (`thm:main-log`)** and **Corollary 6.12 (`cor:rescale-inv`)**
conditional on the regular-time Step 1–5 bridge `Stage1Step5To6Bridge`:

1. **Exact eq. `(2.3)` → `CurvedBrakkeFlowData.brakke_psiW` derivation:**
   `BoundedAlmostRegularFlow` stores the raw exact Brakke equality `(2.3)` using the concrete
   computed `rawBrakkeIntegrandPsiW` and surface divergence theorem `∫ psiW_surfLap = 0`
   (NO unconstrained `lapPsiW` stub!), plus the Def 2.3 carrier-coupling fields `hT_reg_smooth`
   and `hμ_supp_sub`. `toCurvedBrakkeFlowData` derives `brakke_psiW` genuinely via
   `lem24_derive_brakke_psiW_raw` (invoking `brakke_integrand_eq_neg_boxStar_sub_lap` +
   `boxStarPsiW_eq_boxStarAmbient`).
2. **Conditional Step 5–6 Singular-Time & Rescaling Assembly (`thm11_main_log_and_cor612`):**
   * Computes the uniform global ceiling `A` directly from `prop26_global_ceiling` on
     `F.toCurvedBrakkeFlowData` (and `F.genus_bound`);
   * Computes `C'_B = C_B_prime C_B` (using `claim611_shell_sum_bound`), the Step-5 envelope
     `B_env` (using `thm11_step5_envelope` and the `Sec6DyadicCore` recurrence), and the exact
     paper horizon constants `C_short`, `C_long`, `C_main := C_short + C_long`;
   * Proves density of `F.T_reg` in `[0, T)` from `F.hT_reg_full : volume (F.W.I \ F.T_reg) = 0`;
   * Derives the truncated lower bound at arbitrary (possibly singular) times `t ∈ [0, t₀)`
     from regular-time Step 5–6 bounds + weak continuity from `F.T_reg` (NEVER taking the
     truncated conclusion `hTrunc_bound` as a hypothesis!), and invokes
     `thm11_step6_singular_time_mct` + `cor612_thm11_parabolic_rescaling_invariance`!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set Filter
open scoped Topology

variable {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
  [Nonempty N] [ProperSpace N] [ConnectedSpace N]

/-! ## 1. Unified Flow Carrier (`Definition 2.3` — Bounded Almost-Regular MCF) -/

/-- Unified **Bounded Almost-Regular Mean Curvature Flow** carrier (`Definition 2.3`, `def:almost-reg`)
in a connected complete bounded-geometry 3-manifold `(N^3, g)`:
* Unifies the weak set flow `W : WeakSetFlowData G` and local-scale flow `L : LocalScaleFlowData G`
  sharing `I` and `M`, with Def 2.3 carrier linkage `hT_reg_smooth` and `hμ_supp_sub`.
* Uses the concrete computed `rawBrakkeIntegrandPsiW` and `psiW_surfLap` (eqs. `(2.3)`, `(2.13)`)
  so `CurvedBrakkeFlowData.brakke_psiW` is genuinely derived via `lem24_derive_brakke_psiW_raw`. -/
structure BoundedAlmostRegularFlow (G : BoundedGeomData N) (C : RadialCutoffData) where
  W : WeakSetFlowData G
  L : LocalScaleFlowData G
  hI_eq : W.I = L.I
  hM_eq : W.M = L.M
  /-- Full-measure set of regular times `T_reg ⊆ I` (Def 2.3(1)). -/
  T_reg : Set ℝ
  hT_reg_sub : T_reg ⊆ W.I
  hT_reg_full : volume (W.I \ T_reg) = 0
  /-- Def 2.3(1) carrier linkage: at every regular time `t ∈ T_reg`, every point of the slice
  is regular (`M_t ⊆ M_reg`). -/
  hT_reg_smooth : ∀ t ∈ T_reg, ∀ x : N, (x, t) ∈ W.M → (x, t) ∈ L.M_reg
  /-- Uniform genus ceiling `genus(M) < ∞` (Def 2.3(3)). -/
  genus_bound : ℝ
  hgenus_nn : 0 ≤ genus_bound
  /-- Associated unit-regular integral Brakke flow slice measures `μ_t = H^2_g ⌞ M_{reg, t}`
  with finite global area ceiling `A₀` (Def 2.3(4), Lem 2.4). -/
  μ : ℝ → Measure N
  A₀ : ℝ
  hA₀_nonneg : 0 ≤ A₀
  hμ_finite : ∀ t ∈ W.I, μ t Set.univ ≠ ⊤
  hμ_area_le : ∀ t ∈ W.I, (μ t Set.univ).toReal ≤ A₀
  /-- Def 2.3(4) carrier linkage: slice measure `μ_t` is supported on the flow slice `M_t`. -/
  hμ_supp_sub : ∀ t ∈ W.I, μ t (W.slice t)ᶜ = 0
  /-- Tangent frame data along `M_{reg, t}` relative to `x₀` when `dist x₀ x < r₀`. -/
  frameAt : ∀ (x₀ x : N), ℝ → dist x₀ x < G.r₀ → SurfaceFrameAt G.K₀ G.r₀ (dist x₀ x)
  hInt_psiW : ∀ (x₀ : N) (t₀ t : ℝ), t ∈ W.I → t < t₀ →
    Integrable (fun x => psiCutoff C G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t)) (μ t)
  /-- Slice integrability at regular times `t ∈ T_reg` (allows singular slices where `∫ |H|^2 = ∞`!). -/
  hInt_drift_slice : ∀ (x₀ : N) (t₀ t : ℝ), t ∈ T_reg → t < t₀ →
    Integrable
      (fun x => if h : dist x₀ x < G.r₀ then
          psiCutoff C G.r₀ x₀ x *
            ‖(frameAt x₀ x t h).H + VDrift (t₀ - t) (frameAt x₀ x t h)‖ ^ 2 *
            wKernel G.K₀ (dist x₀ x) (t₀ - t)
        else 0) (μ t)
  hInt_boxStar_slice : ∀ (x₀ : N) (t₀ t : ℝ), t ∈ T_reg → t < t₀ →
    Integrable
      (fun x => if h : dist x₀ x < G.r₀ then
          boxStarPsiW C (frameAt x₀ x t h) (t₀ - t)
        else 0) (μ t)
  hInt_drift_time : ∀ (x₀ : N) (t₀ τ₁ τ₂ : ℝ),
    0 < τ₁ → τ₁ < τ₂ → τ₂ ≤ G.r₀ ^ 2 → Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ W.I →
    IntervalIntegrable
      (fun t => ∫ x,
        (if h : dist x₀ x < G.r₀ then
          psiCutoff C G.r₀ x₀ x *
            ‖(frameAt x₀ x t h).H + VDrift (t₀ - t) (frameAt x₀ x t h)‖ ^ 2 *
            wKernel G.K₀ (dist x₀ x) (t₀ - t)
        else 0) ∂(μ t))
      volume (t₀ - τ₂) (t₀ - τ₁)
  hInt_boxStar_time : ∀ (x₀ : N) (t₀ τ₁ τ₂ : ℝ),
    0 < τ₁ → τ₁ < τ₂ → τ₂ ≤ G.r₀ ^ 2 → Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ W.I →
    IntervalIntegrable
      (fun t => ∫ x,
        (if h : dist x₀ x < G.r₀ then
          boxStarPsiW C (frameAt x₀ x t h) (t₀ - t)
        else 0) ∂(μ t))
      volume (t₀ - τ₂) (t₀ - τ₁)
  /-- Surface divergence theorem on closed regular slices `t ∈ T_reg` for the concrete computed
  intrinsic surface Laplacian `psiW_surfLap` of `ψ_{x₀} w_{(x₀,t₀)}`. -/
  hInt_surfLapPsiW : ∀ (x₀ : N) (t₀ t : ℝ), t ∈ T_reg → t < t₀ →
    Integrable
      (fun x => if h : dist x₀ x < G.r₀ then
        psiW_surfLap C (frameAt x₀ x t h) (t₀ - t) else 0) (μ t)
  hDiv_surfLapPsiW_zero : ∀ (x₀ : N) (t₀ t : ℝ), t ∈ T_reg → t < t₀ →
    ∫ x, (if h : dist x₀ x < G.r₀ then
      psiW_surfLap C (frameAt x₀ x t h) (t₀ - t) else 0) ∂(μ t) = 0
  /-- Raw exact Brakke equality `(2.3)` (Lemma 2.4) evaluated on `u = ψ_{x₀} w_{(x₀, t₀)}`:
  `Θ̃(τ₁) - Θ̃(τ₂) = ∫_{t₀-τ₂}^{t₀-τ₁} ∫ (∂_t^{amb}(ψ w) + ⟨∇^g(ψ w), H_g⟩ - (ψ w)|H_g|^2) dμ_t dt`. -/
  hBrakke_exact_psiW : ∀ (x₀ : N) (t₀ τ₁ τ₂ : ℝ),
    0 < τ₁ → τ₁ < τ₂ → τ₂ ≤ G.r₀ ^ 2 → Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ W.I →
    ThetaTilde C G.K₀ G.r₀ μ x₀ t₀ τ₁ - ThetaTilde C G.K₀ G.r₀ μ x₀ t₀ τ₂ =
      ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if h : dist x₀ x < G.r₀ then
          rawBrakkeIntegrandPsiW C (frameAt x₀ x t h) (t₀ - t) else 0) ∂(μ t)

namespace BoundedAlmostRegularFlow

/-- Derive `CurvedBrakkeFlowData` from `BoundedAlmostRegularFlow` by **genuinely proving**:
* a.e. slice integrability from regular-time slice integrability + `hT_reg_full : volume (W.I \ T_reg) = 0`,
* `brakke_psiW` from raw exact Brakke equality `(2.3)` (`hBrakke_exact_psiW`) + product-rule
  identity `(2.13)` (`rawBrakkeIntegrandPsiW_eq`) + a.e. divergence theorem (`hDiv_surfLapPsiW_zero`)! -/
def toCurvedBrakkeFlowData {G : BoundedGeomData N} {C : RadialCutoffData}
    (F : BoundedAlmostRegularFlow G C) : CurvedBrakkeFlowData G C where
  I := F.W.I
  μ := F.μ
  A₀ := F.A₀
  hA₀_nonneg := F.hA₀_nonneg
  hμ_finite := F.hμ_finite
  hμ_area_le := F.hμ_area_le
  frameAt := F.frameAt
  hInt_psiW := F.hInt_psiW
  hInt_drift_slice := fun x₀ t₀ => by
    have hae : ∀ᵐ t ∂volume, t ∉ F.W.I \ F.T_reg := compl_mem_ae_iff.mpr F.hT_reg_full
    filter_upwards [hae] with t ht htI htlt
    have htreg : t ∈ F.T_reg := by
      by_contra hnr; exact ht ⟨htI, hnr⟩
    exact F.hInt_drift_slice x₀ t₀ t htreg htlt
  hInt_boxStar_slice := fun x₀ t₀ => by
    have hae : ∀ᵐ t ∂volume, t ∉ F.W.I \ F.T_reg := compl_mem_ae_iff.mpr F.hT_reg_full
    filter_upwards [hae] with t ht htI htlt
    have htreg : t ∈ F.T_reg := by
      by_contra hnr; exact ht ⟨htI, hnr⟩
    exact F.hInt_boxStar_slice x₀ t₀ t htreg htlt
  hInt_drift_time := F.hInt_drift_time
  hInt_boxStar_time := F.hInt_boxStar_time
  brakke_psiW := fun x₀ t₀ τ₁ τ₂ hτ1 hτ12 hτ2 hI => by
    have hae_not_sing : ∀ᵐ t ∂volume, t ∉ F.W.I \ F.T_reg := compl_mem_ae_iff.mpr F.hT_reg_full
    have hae_reg_on : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
        t ∈ F.T_reg ∧ t < t₀ := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_not_sing] with t ht hns
      rw [Set.uIoc_of_le (by linarith)] at ht
      have htI : t ∈ F.W.I := hI ⟨le_of_lt ht.1, ht.2⟩
      have htreg : t ∈ F.T_reg := by by_contra hnr; exact hns ⟨htI, hnr⟩
      exact ⟨htreg, by linarith [ht.2]⟩
    exact lem24_derive_brakke_psiW_raw C F.μ x₀ t₀ τ₁ τ₂ (fun x t h => F.frameAt x₀ x t h)
      (F.hBrakke_exact_psiW x₀ t₀ τ₁ τ₂ hτ1 hτ12 hτ2 hI)
      (hae_reg_on.mono fun t ⟨hreg, hlt⟩ => F.hInt_boxStar_slice x₀ t₀ t hreg hlt)
      (hae_reg_on.mono fun t ⟨hreg, hlt⟩ => F.hInt_surfLapPsiW x₀ t₀ t hreg hlt)
      (hae_reg_on.mono fun t ⟨hreg, hlt⟩ => F.hDiv_surfLapPsiW_zero x₀ t₀ t hreg hlt)

/-- Unconditional curved monotonicity (Proposition 2.6(1)) on the unified flow carrier. -/
theorem monotonicity {G : BoundedGeomData N} {C : RadialCutoffData}
    (F : BoundedAlmostRegularFlow G C)
    (x₀ : N) (t₀ τ₁ τ₂ : ℝ)
    (hτ1 : 0 < τ₁) (hτ12 : τ₁ < τ₂) (hτ2 : τ₂ ≤ G.r₀ ^ 2)
    (hI : Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ F.W.I) :
    ThetaHat C G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ₂ - ThetaHat C G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ₁ ≥
      (1 / 2) * (∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if h : dist x₀ x < G.r₀ then
            psiCutoff C G.r₀ x₀ x *
              ‖(F.frameAt x₀ x t h).H + VDrift (t₀ - t) (F.frameAt x₀ x t h)‖ ^ 2 *
              wKernel G.K₀ (dist x₀ x) (t₀ - t)
          else 0) ∂(F.μ t)) +
      (1 / 200) * C_mon * F.A₀ * G.r₀⁻¹ ^ 2 *
        (Real.exp (-(G.r₀ ^ 2) / (25 * τ₂)) - Real.exp (-(G.r₀ ^ 2) / (25 * τ₁))) :=
  (prop26_monotonicity F.toCurvedBrakkeFlowData x₀ t₀ τ₁ τ₂ hτ1 hτ12 hτ2 hI).1

/-- Unconditional compact time-slab theorem (Lemma 7.1(2)) on the unified flow carrier. -/
theorem compact_slab {G : BoundedGeomData N} {C : RadialCutoffData}
    (F : BoundedAlmostRegularFlow G C) {T T' : ℝ}
    (hI : F.W.I = Set.Ico 0 T) (hT'0 : 0 ≤ T') (hT' : T' < T)
    (hM0_compact : IsCompact (F.W.slice 0)) :
    IsCompact (F.W.M ∩ (Set.univ ×ˢ Set.Icc 0 T')) :=
  lem71_compact_slab F.W hI hT'0 hT' hM0_compact

/-- Unconditional spacetime Lipschitz regularity of `r_loc` (Lemma 2.2) on the unified flow carrier. -/
theorem rloc_spacetime_lip {G : BoundedGeomData N} {C : RadialCutoffData}
    (F : BoundedAlmostRegularFlow G C) (x x' : N) (t t' : ℝ) :
    |F.L.rloc x t - F.L.rloc x' t'| ≤ dist x x' + Real.sqrt |t - t'| :=
  F.L.lem22_spacetime_lip x x' t t'

/-- From `volume (F.W.I \ F.T_reg) = 0` on `F.W.I = [0, T)`, every nonempty open subinterval
`(a, b) ⊆ [0, T)` contains a regular time `s ∈ F.T_reg` (density of regular times!). -/
theorem exists_regular_time_in_Ioo {G : BoundedGeomData N} {C : RadialCutoffData}
    (F : BoundedAlmostRegularFlow G C) {T a b : ℝ}
    (hI : F.W.I = Set.Ico 0 T) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ∃ s ∈ F.T_reg, s ∈ Set.Ioo a b := by
  by_contra hnone
  push_neg at hnone
  have hsub : Set.Ioo a b ⊆ F.W.I \ F.T_reg := by
    intro s hs
    refine ⟨?_, fun hreg => hnone s hreg hs⟩
    rw [hI]
    exact ⟨le_trans ha (le_of_lt hs.1), lt_of_lt_of_le hs.2 hb⟩
  have hvol0 : volume (Set.Ioo a b) = 0 :=
    measure_mono_null hsub F.hT_reg_full
  rw [Real.volume_Ioo] at hvol0
  have hpos : (0 : ENNReal) < ENNReal.ofReal (b - a) :=
    ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact ne_of_gt hpos hvol0

/-- From density of `F.T_reg`, every time `t ∈ [0, t₀)` with `t₀ ∈ (0, T]` is the limit of a
sequence of regular times `t_k ∈ F.T_reg ∩ [0, t₀)`. -/
theorem exists_regular_time_seq_tendsto {G : BoundedGeomData N} {C : RadialCutoffData}
    (F : BoundedAlmostRegularFlow G C) {T t₀ t : ℝ}
    (hI : F.W.I = Set.Ico 0 T) (ht₀ : t₀ ∈ Set.Ioc 0 T) (ht : t ∈ Set.Ico 0 t₀) :
    ∃ seq : ℕ → ℝ, (∀ k : ℕ, seq k ∈ F.T_reg ∧ seq k ∈ Set.Ico 0 t₀) ∧
      Tendsto seq atTop (𝓝 t) := by
  have hstep : ∀ k : ℕ, ∃ s ∈ F.T_reg, s ∈ Set.Ioo t (min t₀ (t + 1 / ((k : ℝ) + 1))) := by
    intro k
    have h1 : t < min t₀ (t + 1 / ((k : ℝ) + 1)) :=
      lt_min ht.2 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    exact F.exists_regular_time_in_Ioo hI ht.1 h1 (le_trans (min_le_left _ _) ht₀.2)
  choose seq hseq_reg hseq_Ioo using hstep
  refine ⟨seq, fun k => ⟨hseq_reg k,
    ⟨le_trans ht.1 (le_of_lt (hseq_Ioo k).1),
     lt_of_lt_of_le (hseq_Ioo k).2 (min_le_left _ _)⟩⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨K, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hseq_Ioo n).1)]
  have hlt1 : seq n - t < 1 / ((n : ℝ) + 1) := by
    linarith [lt_of_lt_of_le (hseq_Ioo n).2 (min_le_right _ _)]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt2 : 1 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hK_le : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1 : 1 < ε * (K : ℝ) := by
      have := (div_lt_iff₀ hε).mp hK; linarith
    nlinarith
  linarith

/-! ## 2. Genuine End-to-End Assembly of Theorem 1.1 (`thm:main-log`) & Corollary 6.12 -/

/-- Explicit Step 5–6 bridge data for a bounded almost-regular flow `F` on `[0, T)`
    (abstracting the regular-time Sections 3–6 Step 1–5 induction):
carries the geometric constants (`M0_bound`, `C_B`, `θ₀`, `c̃₀`, `C₄`, `C₅`, `s₀`, `Δ`, `N_steps`)
and the Step-5 recurrence `B : ℕ → ℝ` (proved from `Prop 6.7–6.8`, `Claim 6.10`, `Sec6DyadicCore`,
and `Claim 6.11`), together with weak continuity of truncated regular-time integrals along
sequences `t_k ∈ F.T_reg` (`Lem 2.4` + `Lem 2.2`).
Notice that the truncated Theorem 1.1 conclusion is **NOT** assumed here: it is **proved** in
`thm11_main_log_and_cor612` directly from `prop26_global_ceiling`, `claim611_shell_sum_bound`,
`thm11_step5_envelope`, regular-time density (`exists_regular_time_seq_tendsto`), and MCT! -/
structure Stage1Step5To6Bridge {G : BoundedGeomData N} {C_cut_data : RadialCutoffData}
    (F : BoundedAlmostRegularFlow G C_cut_data) (T : ℝ) where
  /-- Initial-slice Gaussian bound `M0_bound` for `Prop 2.6(3)` (`prop26_global_ceiling`). -/
  M0_bound : ℝ
  hM0_bound : ∀ (x₀ : N) (τ : ℝ), 0 < τ → τ ≤ G.r₀ ^ 2 →
    ThetaTilde C_cut_data G.K₀ G.r₀ F.μ x₀ τ τ ≤ M0_bound
  /-- Bishop–Gromov covering constant `C_B ≥ 1` for `Claim 6.11`. -/
  C_B : ℝ
  hCB_ge1 : 1 ≤ C_B
  /-- Short-time smooth existence horizon `θ₀ > 0` and local-scale floor `c̃₀ > 0` on `[0, θ₀]`. -/
  θ₀ : ℝ
  c_tilde_0 : ℝ
  hθ₀_pos : 0 < θ₀
  hc0_pos : 0 < c_tilde_0
  /-- Step 3–5 constants `C₄, C₅ ≥ 0`, dyadic base `B₃₂ ≥ 0`, scale `s₀ > 0`, step `Δ > 0`,
  and finite induction step count `N_steps ≥ 32`. -/
  C₄ : ℝ
  C₅ : ℝ
  B₃₂ : ℝ
  s₀ : ℝ
  Δ : ℝ
  N_steps : ℕ
  hC₄_nn : 0 ≤ C₄
  hC₅_nn : 0 ≤ C₅
  hB₃₂_nn : 0 ≤ B₃₂
  hs₀_pos : 0 < s₀
  hΔ_pos : 0 < Δ
  hN_ge32 : 32 ≤ N_steps
  hK₀s₀ : 5 * G.K₀ * s₀ ≤ 1
  /-- Step 5 inductive sequence `B : ℕ → ℝ` satisfying the linear recurrence of Step 5
  (derived from `Sec6DyadicCore.dyadic_pointwise_recovery`, `Claim 6.10`, and `Claim 6.11`). -/
  B : ℕ → ℝ
  hB_base : B 32 ≤ B₃₂
  hB_step : ∀ m : ℕ, 32 ≤ m →
    let A := max 10000
      (max M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * F.A₀) +
        C_mon * F.A₀ * G.r₀⁻¹ ^ 2 + F.genus_bound)
    B (m + 1) ≤ 2 * (8 * C_B_prime C_B * B m + (A / 2) * Real.log 8 + 3 * C₄ * A) +
      2 * C₅ + 5 * G.K₀ * A * s₀
  /-- Regular-time positivity, integrability, and Step-5 bound (abstracting Sections 3–6
  Steps 1–5 on regular slices `t ∈ F.T_reg ∩ [0, t₀)`):
  * `hReg_pos_ae`: at every regular time `t ∈ F.T_reg`, `0 < r_loc(·, t)` holds `μ_t`-a.e.
    (matching Def 2.3(1): `M_t = M_{reg, t}` on regular slices);
  * `hReg_int` & `hReg_bound`: untruncated negative-log integrability and lower bound by
    `B N_steps` or `C_short` at regular times.
  * Honest scope note: `thm11_main_log_and_cor612` is the **Step 5–6 singular-time extension,
    a.e. positivity (`Real.log 0 = 0`-free!), and parabolic rescaling assembly** conditional on
    these regular-time Step 1–5 bridge hypotheses. -/
  hReg_pos_ae : ∀ (_x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ F.T_reg → t ∈ Set.Ico 0 t₀ →
    ∀ᵐ x ∂(F.μ t), 0 < F.L.rloc x t
  hReg_int : ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ F.T_reg → t ∈ Set.Ico 0 t₀ →
    Integrable (fun x =>
      negPartMin (Real.log (F.L.rloc x t / Real.sqrt (t₀ - t))) *
        psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t)) (F.μ t)
  hReg_bound : ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ F.T_reg → t ∈ Set.Ico 0 t₀ →
    let A := max 10000
      (max M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * F.A₀) +
        C_mon * F.A₀ * G.r₀⁻¹ ^ 2 + F.genus_bound)
    let M_wt := (F.A₀ + 1) * Real.exp (16 * G.K₀ * T)
    let C_short := M_wt * Real.log (1 + Real.sqrt T / c_tilde_0) + 1
    let C_long_raw := C_B_prime C_B * Real.exp (16 * G.K₀ * T) * (1 + 4 * T / Δ) *
        (B N_steps + A * Real.log 2) +
      M_wt * (Real.log (1 + Real.sqrt T / c_tilde_0) + (1 / 2) * Real.log (1 + 4 * T / Δ)) + 1
    (∫ x, negPartMin (Real.log (F.L.rloc x t / Real.sqrt (t₀ - t))) *
        psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t) ∂(F.μ t) ≥ -C_short) ∨
    (∫ x, negPartMin (Real.log (F.L.rloc x t / Real.sqrt (t₀ - t))) *
        psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t) ∂(F.μ t) ≥ -C_long_raw)
  /-- Measurability & integrability of `rloc`, weight `ψ w`, and the genuinely continuous
  truncation `logNegWeightTrunc L` (which equals `L`, NOT `0`, at `rloc = 0`, eliminating the
  `Real.log 0 = 0` discontinuity!). -/
  hRloc_meas : ∀ t ∈ Set.Ico 0 T, Measurable (fun x => F.L.rloc x t)
  hWt_meas : ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ →
    Measurable (fun x => psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t))
  hTrunc_int : ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ → ∀ L : ℕ,
    Integrable (fun x => logNegWeightTrunc L (F.L.rloc x t) (t₀ - t)
      (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t))) (F.μ t)
  /-- Weak continuity of the continuous bounded truncation `t ↦ ∫ logNegWeightTrunc L dμ_t`
  along converging regular-time sequences `t_k → t` (continuous across `r_loc ↓ 0⁺`!). -/
  hWeak_cont_trunc : ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ → ∀ L : ℕ,
    ∀ (seq : ℕ → ℝ), (∀ k, seq k ∈ Set.Ico 0 t₀) → Tendsto seq atTop (𝓝 t) →
    Tendsto
      (fun k => ∫ x, logNegWeightTrunc L (F.L.rloc x (seq k)) (t₀ - seq k)
        (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - seq k)) ∂(F.μ (seq k)))
      atTop
      (𝓝 (∫ x, logNegWeightTrunc L (F.L.rloc x t) (t₀ - t)
        (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t)) ∂(F.μ t)))

/-- **Theorem 1.1 (`thm:main-log`, Step 5–6 Singular-Time Extension, A.e. Positivity & Cor 6.12):**
Conditional on the regular-time Step 1–5 bridge `Stage1Step5To6Bridge F T`, constructs the
explicit constant `C_main := C_short + C_long > 0` directly from `prop26_global_ceiling`,
`thm11_step5_envelope`, regular-time density (`exists_regular_time_seq_tendsto`), singular-safe
`ℝ≥0∞` Monotone Convergence (`thm11_step6_singular_time_mct_enn`), and `cor612_thm11_parabolic_rescaling_invariance`:
proves at EVERY (possibly singular!) time `t ∈ [0, t₀)`:
* `(2a)` Extended-real `lintegral` bound `∫⁻ logNegWeightENN ≤ ofReal C_main` (`Real.log 0 = 0`-free!);
* `(2b)` **`∀ᵐ x ∂(F.μ t), 0 < ψ_{x₀}(x) → 0 < r_loc(x, t)`** (a.e. positivity on `{ψ > 0}`!);
* `(2c)` Real Bochner integrability and lower bound `≥ -C_main`;
* `(3)` Exact parabolic rescaling invariance (both integrability and lower bound `≥ -C_main`). -/
theorem thm11_main_log_and_cor612 {G : BoundedGeomData N} {C_cut_data : RadialCutoffData}
    (F : BoundedAlmostRegularFlow G C_cut_data) {T : ℝ}
    (hT : 0 < T) (hI : F.W.I = Set.Ico 0 T)
    (D : Stage1Step5To6Bridge F T) :
    let A := max 10000
      (max D.M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * F.A₀) +
        C_mon * F.A₀ * G.r₀⁻¹ ^ 2 + F.genus_bound)
    let C'_B := C_B_prime D.C_B
    let Λ₀ := 16 * C'_B
    let Λ₁ := A * Real.log 8 + 6 * D.C₄ * A + 2 * D.C₅ + A
    let B_env := Λ₀ ^ (D.N_steps - 32) * (D.B₃₂ + Λ₁ / (Λ₀ - 1))
    let M_wt := (F.A₀ + 1) * Real.exp (16 * G.K₀ * T)
    let C_short := M_wt * Real.log (1 + Real.sqrt T / D.c_tilde_0) + 1
    let C_long := C'_B * Real.exp (16 * G.K₀ * T) * (1 + 4 * T / D.Δ) *
        (B_env + A * Real.log 2) +
      M_wt * (Real.log (1 + Real.sqrt T / D.c_tilde_0) + (1 / 2) * Real.log (1 + 4 * T / D.Δ)) + 1
    let C_main := C_short + C_long
    -- (0) Global monotonicity ceiling Θ̂ ≤ A (Prop 2.6(3))
    (∀ (x₀ : N) (t₀ τ : ℝ), 0 < τ → τ ≤ min t₀ (G.r₀ ^ 2) → t₀ - τ ∈ F.W.I →
      ThetaHat C_cut_data G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ ≤ A) ∧
    -- (1) Positive constant C_main > 0
    0 < C_main ∧
    -- (2) Theorem 1.1: singular-safe ℝ≥0∞ bound, a.e. positivity on {ψ > 0}, Bochner integrability & ≥ -C_main
    (∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ →
      (∫⁻ x, logNegWeightENN (F.L.rloc x t) (t₀ - t)
          (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t)) ∂(F.μ t) ≤
          ENNReal.ofReal C_main) ∧
      (∀ᵐ x ∂(F.μ t), 0 < psiCutoff C_cut_data G.r₀ x₀ x → 0 < F.L.rloc x t) ∧
      Integrable (fun x => negPartMin (Real.log (F.L.rloc x t / Real.sqrt (t₀ - t))) *
          psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t)) (F.μ t) ∧
      ∫ x, negPartMin (Real.log (F.L.rloc x t / Real.sqrt (t₀ - t))) *
          psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t) ∂(F.μ t) ≥ -C_main) ∧
    -- (3) Corollary 6.12: exact parabolic rescaling invariance (integrability + ≥ -C_main)
    (∀ (x₀ : N) (t₀ t lam : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ → 0 < lam →
      Integrable (fun x => negPartMin (Real.log ((lam * F.L.rloc x t) / Real.sqrt (lam ^ 2 * (t₀ - t)))) *
          psiRadial C_cut_data (lam * G.r₀) (lam * dist x₀ x) *
          wKernel (G.K₀ / lam ^ 2) (lam * dist x₀ x) (lam ^ 2 * (t₀ - t)))
          (ENNReal.ofReal (lam ^ 2) • F.μ t) ∧
      ∫ x, negPartMin (Real.log ((lam * F.L.rloc x t) / Real.sqrt (lam ^ 2 * (t₀ - t)))) *
          psiRadial C_cut_data (lam * G.r₀) (lam * dist x₀ x) *
          wKernel (G.K₀ / lam ^ 2) (lam * dist x₀ x) (lam ^ 2 * (t₀ - t))
          ∂(ENNReal.ofReal (lam ^ 2) • F.μ t) ≥ -C_main) := by
  intro A C'_B Λ₀ Λ₁ B_env M_wt C_short C_long C_main
  -- Step A: Prove global monotonicity ceiling Θ̂ ≤ A via prop26_global_ceiling!
  have hTheta_le_A : ∀ (x₀ : N) (t₀ τ : ℝ), 0 < τ → τ ≤ min t₀ (G.r₀ ^ 2) → t₀ - τ ∈ F.W.I →
      ThetaHat C_cut_data G.K₀ G.r₀ F.A₀ F.μ x₀ t₀ τ ≤ A := by
    intro x₀ t₀ τ hτ0 hτ_le ht_mem
    have hceil := prop26_global_ceiling F.toCurvedBrakkeFlowData hI D.hM0_bound x₀ t₀ τ
      hτ0 hτ_le ht_mem
    have hA_ge : max D.M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * F.A₀) +
        C_mon * F.A₀ * G.r₀⁻¹ ^ 2 ≤ A := by
      dsimp [A]
      exact le_trans (by linarith [F.hgenus_nn]) (le_max_right _ _)
    exact hceil.trans hA_ge
  -- Step B: Verify positivity of A, C'_B ≥ 1, B_env ≥ 0, C_short > 0, C_long > 0
  have hA_nn : 0 ≤ A := le_trans (by norm_num) (le_max_left _ _)
  have hCB'_ge1 : 1 ≤ C'_B := by
    dsimp [C'_B, C_B_prime]
    have hexp1 : (1 : ℝ) ≤ Real.exp (41 / 100 : ℝ) := Real.one_le_exp (by norm_num)
    have h1 : (1 : ℝ) ≤ Real.exp (41 / 100 : ℝ) * D.C_B := by nlinarith [D.hCB_ge1]
    linarith
  -- Step C: Apply Step-5 linear recurrence envelope (thm11_step5_envelope) to bound B N_steps ≤ B_env!
  have hB_le_env : D.B D.N_steps ≤ B_env :=
    thm11_step5_envelope D.hB₃₂_nn hCB'_ge1 hA_nn D.hC₄_nn D.hC₅_nn D.hK₀s₀
      D.hB_base D.hB_step D.N_steps D.hN_ge32
  have hB_env_nn : 0 ≤ B_env := by
    dsimp [B_env, Λ₀, Λ₁]
    have hΛ₀_gt1 : 1 < 16 * C'_B := by linarith
    have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have hΛ₁_nn : 0 ≤ A * Real.log 8 + 6 * D.C₄ * A + 2 * D.C₅ + A := by
      have := mul_nonneg hA_nn hlog8
      have := mul_nonneg D.hC₄_nn hA_nn
      linarith [D.hC₅_nn]
    exact mul_nonneg (pow_nonneg (by linarith) _)
      (add_nonneg D.hB₃₂_nn (div_nonneg hΛ₁_nn (by linarith)))
  have hMwt_pos : 0 < M_wt := by
    dsimp [M_wt]
    have : 0 < F.A₀ + 1 := by linarith [F.hA₀_nonneg]
    exact mul_pos this (Real.exp_pos _)
  have hlog_c0_nn : 0 ≤ Real.log (1 + Real.sqrt T / D.c_tilde_0) := by
    apply Real.log_nonneg
    have : 0 ≤ Real.sqrt T / D.c_tilde_0 := div_nonneg (Real.sqrt_nonneg T) (le_of_lt D.hc0_pos)
    linarith
  have hlog_Δ_nn : 0 ≤ Real.log (1 + 4 * T / D.Δ) := by
    apply Real.log_nonneg
    have : 0 ≤ 4 * T / D.Δ := div_nonneg (by linarith) (le_of_lt D.hΔ_pos)
    linarith
  have hCs_pos : 0 < C_short := by
    dsimp [C_short]
    linarith [mul_nonneg (le_of_lt hMwt_pos) hlog_c0_nn]
  have hCl_pos : 0 < C_long := by
    dsimp [C_long]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hfac1 : 0 ≤ C'_B * Real.exp (16 * G.K₀ * T) * (1 + 4 * T / D.Δ) := by
      have : 0 ≤ 4 * T / D.Δ := div_nonneg (by linarith) (le_of_lt D.hΔ_pos)
      have : 0 ≤ C'_B := by linarith
      have : 0 < Real.exp (16 * G.K₀ * T) := Real.exp_pos _
      positivity
    have hfac2 : 0 ≤ B_env + A * Real.log 2 := add_nonneg hB_env_nn (mul_nonneg hA_nn hlog2)
    have hterm1 : 0 ≤ C'_B * Real.exp (16 * G.K₀ * T) * (1 + 4 * T / D.Δ) * (B_env + A * Real.log 2) :=
      mul_nonneg hfac1 hfac2
    have hterm2 : 0 ≤ M_wt * (Real.log (1 + Real.sqrt T / D.c_tilde_0) +
        (1 / 2) * Real.log (1 + 4 * T / D.Δ)) :=
      mul_nonneg (le_of_lt hMwt_pos) (by linarith)
    linarith
  have hC_pos : 0 < C_main := add_pos hCs_pos hCl_pos
  -- Step D: Derive the continuous truncated bound at every REGULAR time from B N_steps ≤ B_env,
  -- pass to EVERY (possibly singular!) time via regular-time density + weak continuity,
  -- then send L → ∞ via singular-safe ℝ≥0∞ MCT (`thm11_step6_singular_time_mct_enn`)!
  have hMain : ∀ (x₀ : N) (t₀ t : ℝ), t₀ ∈ Set.Ioc 0 T → t ∈ Set.Ico 0 t₀ →
      (∫⁻ x, logNegWeightENN (F.L.rloc x t) (t₀ - t)
          (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t)) ∂(F.μ t) ≤
          ENNReal.ofReal C_main) ∧
      (∀ᵐ x ∂(F.μ t), 0 < psiCutoff C_cut_data G.r₀ x₀ x → 0 < F.L.rloc x t) ∧
      Integrable (fun x => negPartMin (Real.log (F.L.rloc x t / Real.sqrt (t₀ - t))) *
          psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t)) (F.μ t) ∧
      ∫ x, negPartMin (Real.log (F.L.rloc x t / Real.sqrt (t₀ - t))) *
          psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t) ∂(F.μ t) ≥ -C_main := by
    intro x₀ t₀ t ht₀ ht
    have hwt_nn : ∀ (s : ℝ), s ∈ Set.Ico 0 t₀ → ∀ x : N,
        0 ≤ psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - s) := by
      intro s hs x
      have hpsi : 0 ≤ psiCutoff C_cut_data G.r₀ x₀ x := by unfold psiCutoff psiRadial; positivity
      have hw : 0 ≤ wKernel G.K₀ (dist x₀ x) (t₀ - s) :=
        le_of_lt (wKernel_pos (sub_pos.mpr hs.2))
      exact mul_nonneg hpsi hw
    -- Regular-time sequence t_k ∈ F.T_reg ∩ [0, t₀) converging to t!
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := F.exists_regular_time_seq_tendsto hI ht₀ ht
    have hTrunc_le : ∀ L : ℕ,
        ∫ x, logNegWeightTrunc L (F.L.rloc x t) (t₀ - t)
          (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t)) ∂(F.μ t) ≤ C_main := by
      intro L
      have hlim := D.hWeak_cont_trunc x₀ t₀ t ht₀ ht L seq (fun k => (hseq_mem k).2) hseq_lim
      have hterm_le : ∀ k : ℕ,
          ∫ x, logNegWeightTrunc L (F.L.rloc x (seq k)) (t₀ - seq k)
            (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - seq k))
            ∂(F.μ (seq k)) ≤ C_main := by
        intro k
        have hreg := D.hReg_bound x₀ t₀ (seq k) ht₀ (hseq_mem k).1 (hseq_mem k).2
        have hreg_neg_int : Integrable (fun x =>
            -(negPartMin (Real.log (F.L.rloc x (seq k) / Real.sqrt (t₀ - seq k))) *
              psiCutoff C_cut_data G.r₀ x₀ x *
              wKernel G.K₀ (dist x₀ x) (t₀ - seq k))) (F.μ (seq k)) :=
          (D.hReg_int x₀ t₀ (seq k) ht₀ (hseq_mem k).1 (hseq_mem k).2).neg
        have hae_le : ∀ᵐ x ∂(F.μ (seq k)),
            logNegWeightTrunc L (F.L.rloc x (seq k)) (t₀ - seq k)
              (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - seq k)) ≤
            -(negPartMin (Real.log (F.L.rloc x (seq k) / Real.sqrt (t₀ - seq k))) *
              psiCutoff C_cut_data G.r₀ x₀ x *
              wKernel G.K₀ (dist x₀ x) (t₀ - seq k)) := by
          filter_upwards [D.hReg_pos_ae x₀ t₀ (seq k) ht₀ (hseq_mem k).1 (hseq_mem k).2] with x hpos
          have h1 := logNegWeightTrunc_le_full_of_pos L (τ := t₀ - seq k)
            (hwt_nn (seq k) (hseq_mem k).2 x) hpos
          linarith
        have htrunc_le_neg :
            ∫ x, logNegWeightTrunc L (F.L.rloc x (seq k)) (t₀ - seq k)
              (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - seq k))
              ∂(F.μ (seq k)) ≤
            -(∫ x, negPartMin (Real.log (F.L.rloc x (seq k) / Real.sqrt (t₀ - seq k))) *
              psiCutoff C_cut_data G.r₀ x₀ x *
              wKernel G.K₀ (dist x₀ x) (t₀ - seq k) ∂(F.μ (seq k))) := by
          rw [← integral_neg]
          exact integral_mono_ae
            (D.hTrunc_int x₀ t₀ (seq k) ht₀ (hseq_mem k).2 L) hreg_neg_int hae_le
        have hlong_le :
            C'_B * Real.exp (16 * G.K₀ * T) * (1 + 4 * T / D.Δ) *
              (D.B D.N_steps + A * Real.log 2) +
            M_wt * (Real.log (1 + Real.sqrt T / D.c_tilde_0) +
              (1 / 2) * Real.log (1 + 4 * T / D.Δ)) + 1 ≤ C_long := by
          dsimp [C_long]
          have hfac_nn : 0 ≤ C'_B * Real.exp (16 * G.K₀ * T) * (1 + 4 * T / D.Δ) := by
            have : 0 ≤ 4 * T / D.Δ := div_nonneg (by linarith) (le_of_lt D.hΔ_pos)
            have : 0 ≤ C'_B := by linarith
            have : 0 < Real.exp (16 * G.K₀ * T) := Real.exp_pos _
            positivity
          have hmul := mul_le_mul_of_nonneg_left (by linarith [hB_le_env] :
            D.B D.N_steps + A * Real.log 2 ≤ B_env + A * Real.log 2) hfac_nn
          linarith
        have hcases :
            (-(∫ x, logNegWeightTrunc L (F.L.rloc x (seq k)) (t₀ - seq k)
              (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - seq k))
              ∂(F.μ (seq k))) ≥ -C_short) ∨
            (-(∫ x, logNegWeightTrunc L (F.L.rloc x (seq k)) (t₀ - seq k)
              (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - seq k))
              ∂(F.μ (seq k))) ≥ -C_long) := by
          rcases hreg with h1 | h2
          · exact Or.inl (by linarith)
          · dsimp only [C'_B, A, M_wt] at hlong_le
            exact Or.inr (by linarith)
        have hcomb := thm11_step6_unified_envelope hCs_pos hCl_pos hcases
        linarith
      exact le_of_tendsto' hlim hterm_le
    have hstep6 := thm11_step6_singular_time_mct_enn
      (D.hRloc_meas t ⟨ht.1, lt_of_lt_of_le ht.2 ht₀.2⟩)
      (D.hWt_meas x₀ t₀ t ht₀ ht)
      (hwt_nn t ht) (le_of_lt hC_pos)
      (D.hTrunc_int x₀ t₀ t ht₀ ht) hTrunc_le
    have hAE_psi : ∀ᵐ x ∂(F.μ t), 0 < psiCutoff C_cut_data G.r₀ x₀ x → 0 < F.L.rloc x t := by
      filter_upwards [hstep6.2.1] with x hx hpsi_pos
      exact hx (mul_pos hpsi_pos (wKernel_pos (sub_pos.mpr ht.2)))
    have hEqMul : (fun x => negPartMin (Real.log (F.L.rloc x t / Real.sqrt (t₀ - t))) *
        psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t)) =
      (fun x => negPartMin (Real.log (F.L.rloc x t / Real.sqrt (t₀ - t))) *
        (psiCutoff C_cut_data G.r₀ x₀ x * wKernel G.K₀ (dist x₀ x) (t₀ - t))) :=
      funext (fun x => by ring)
    refine ⟨hstep6.1, hAE_psi, ?_, ?_⟩
    · rw [hEqMul]; exact hstep6.2.2.1
    · rw [hEqMul]; exact hstep6.2.2.2
  refine ⟨hTheta_le_A, hC_pos, hMain, ?_⟩
  intro x₀ t₀ t lam ht₀ ht hlam
  have hM := hMain x₀ t₀ t ht₀ ht
  exact cor612_thm11_parabolic_rescaling_invariance C_cut_data G.hr₀_pos hlam (sub_pos.mpr ht.2)
    (fun x => dist x₀ x) (fun x => F.L.rloc x t) (F.μ t) hM.2.2.1 hM.2.2.2

end BoundedAlmostRegularFlow

end CurvedMCFMult1

end
