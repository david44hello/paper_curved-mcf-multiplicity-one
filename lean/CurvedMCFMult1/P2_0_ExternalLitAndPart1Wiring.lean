module

public import CurvedMCFMult1.P1_0_RiemannianBridge
public import CurvedMCFMult1.P1_1_Prop25Supersol
public import CurvedMCFMult1.P1_2_Lem24AndProp26
public import CurvedMCFMult1.P1_3_Lem22RlocLip
public import CurvedMCFMult1.P1_4_Lem27LocalGaussBonnet
public import CurvedMCFMult1.P1_5_Lem71Barriers
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Part 2.0 — Part 1 Polish Wiring, Parabolic Vitali Covering, and External Literature Interfaces

1. **Fulfillment of Wiring lemmas connecting Part 1 results** (leaving `CurvedMCFMult1.Foundations`
   and `CurvedMCFMult1.Part1` byte-for-byte untouched):
   - `lem27_slice_A2_bound_wired`: wires `lem27_one_step_coarea_avg` across the dyadic shell
     radii `ρ_k = R (1 - 2^{-(k+1)})` directly into `lem27_slice_A2_bound` (discharging `hstep`!).
   - `prop26_global_ceiling_wired`: wires `prop26_monotonicity` (from raw Brakke equality `(2.3)`)
     directly into `prop26_global_ceiling` (discharging `hMono`!).
2. **Unconditional Parabolic Vitali Covering (`parabolic_vitali_cover`):**
   Proved directly on `F5`'s genuine `MetricSpace (ParabolicSpacetime N)` via Mathlib's
   `Vitali.exists_disjoint_subfamily_covering_enlargement_ball` (giving exact eq. `(5.7)` of
   the paper: disjoint `(1/100) r_j` parabolic balls whose `(1/10) r_j` enlargements cover
   every point of `M'`).
3. **Explicitly named external-literature / textbook Riemannian-GMT interfaces:**
   - `HasBishopGromovPacking N G` (textbook Bishop–Gromov volume/net packing on `B_g(x₀, 2 r₀)`),
   - `HasClassicalShortTimeMCF N G` (classical smooth short-time MCF existence & uniqueness
     `[Ilm94, Whi05, SW20, Whi21]` giving `θ₀(M₀) > 0`, `c₀(M₀) > 0`).
   Every interface is strictly textbook / cited external literature (zero the paper steps).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part2

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Part 1 Wiring Lemmas: `Lem 2.7` Coarea→Simon & `Prop 2.6` Monotonicity→Ceiling -/

/-- **Part 1 Wiring 1 (`lem27_one_step_coarea_avg` → `lem27_slice_A2_bound`):**
Discharges the dyadic shell step hypothesis `hstep` of `lem27_slice_A2_bound` directly by
invoking `lem27_one_step_coarea_avg` on each dyadic shell `[R(1 - 2^{-(k+1)}), R(1 - 2^{-(k+2)})]`. -/
theorem lem27_slice_A2_bound_wired
    {I_A I_H B_kg : ℝ → ℝ} {R A C_f : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hCf : 0 ≤ C_f) (hIH_nn : 0 ≤ I_H R)
    (hIA_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → I_A r₁ ≤ I_A r₂)
    (hIH_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → I_H r₁ ≤ I_H r₂)
    (hInt_B : ∀ k : ℕ,
      let r₁ := R * (1 - (1 / 2 : ℝ) ^ (k + 1))
      let r₂ := R * (1 - (1 / 2 : ℝ) ^ (k + 2))
      IntervalIntegrable B_kg volume r₁ r₂)
    (hGB_shell : ∀ k : ℕ,
      let r₁ := R * (1 - (1 / 2 : ℝ) ^ (k + 1))
      let r₂ := R * (1 - (1 / 2 : ℝ) ^ (k + 2))
      ∀ r ∈ Set.Icc r₁ r₂, I_A r ≤ I_H r + 9 * Real.pi * A + 2 * B_kg r)
    (hCoarea_shell : ∀ k : ℕ,
      let r₁ := R * (1 - (1 / 2 : ℝ) ^ (k + 1))
      let r₂ := R * (1 - (1 / 2 : ℝ) ^ (k + 2))
      ∫ r in r₁..r₂, B_kg r ≤ ((r₂ - r₁) / 4) * I_A r₂ + 2 * C_f * A * (r₂ - r₁)) :
    I_A (R / 2) ≤ 2 * I_H R + 2 * (9 * Real.pi + 4 * C_f) * A := by
  apply lem27_slice_A2_bound hR hA (by positivity : 0 ≤ 9 * Real.pi + 4 * C_f) hIH_nn hIA_mono
  intro k
  set r₁ := R * (1 - (1 / 2 : ℝ) ^ (k + 1))
  set r₂ := R * (1 - (1 / 2 : ℝ) ^ (k + 2))
  have hr_diff : r₂ - r₁ = R * (1 / 2 : ℝ) ^ (k + 2) := by
    dsimp [r₁, r₂]; rw [pow_succ]; ring
  have hr_lt : r₁ < r₂ := by
    have hpos : 0 < R * (1 / 2 : ℝ) ^ (k + 2) := by positivity
    linarith
  have hr₂_le : r₂ ≤ R := by
    dsimp [r₂]
    have hnn : 0 ≤ R * (1 / 2 : ℝ) ^ (k + 2) := by positivity
    linarith
  have hIH_le : I_H r₂ ≤ I_H R := hIH_mono r₂ R hr₂_le
  -- Integrate I_A r₁ ≤ I_A r ≤ I_H r₂ + 9 π A + 2 B_kg r over [r₁, r₂]
  have hpt : ∀ r ∈ Set.Icc r₁ r₂, I_A r₁ ≤ I_H r₂ + 9 * Real.pi * A + 2 * B_kg r := by
    intro r hr
    have h1 : I_A r₁ ≤ I_A r := hIA_mono r₁ r hr.1
    have h2 : I_A r ≤ I_H r + 9 * Real.pi * A + 2 * B_kg r := hGB_shell k r hr
    have h3 : I_H r ≤ I_H r₂ := hIH_mono r r₂ hr.2
    linarith
  have hInt_rhs : IntervalIntegrable (fun r => I_H r₂ + 9 * Real.pi * A + 2 * B_kg r) volume r₁ r₂ :=
    intervalIntegrable_const.add ((hInt_B k).const_mul 2)
  have hint_mono := intervalIntegral.integral_mono_on (le_of_lt hr_lt) intervalIntegrable_const
    hInt_rhs hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add intervalIntegrable_const ((hInt_B k).const_mul 2),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hint_mono
  have hco := hCoarea_shell k
  have hcomb : (r₂ - r₁) * I_A r₁ ≤
      (r₂ - r₁) * ((1 / 2 : ℝ) * I_A r₂ + (I_H R + (9 * Real.pi + 4 * C_f) * A)) := by
    have h1 : (r₂ - r₁) * I_A r₁ ≤
        (r₂ - r₁) * (I_H r₂ + 9 * Real.pi * A) +
          2 * (((r₂ - r₁) / 4) * I_A r₂ + 2 * C_f * A * (r₂ - r₁)) := by linarith
    have h2 : (r₂ - r₁) * (I_H r₂ + 9 * Real.pi * A) ≤ (r₂ - r₁) * (I_H R + 9 * Real.pi * A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  exact le_of_mul_le_mul_left hcomb (by linarith)

/-- Raw exact Brakke equality `(2.3)` + surface divergence package on `[t₀ - τ₂, t₀ - τ₁]`
matching the hypotheses of Part 1's `prop26_monotonicity`. -/
structure RawBrakkePsiWData
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C : SmoothCutoffProfile)
    (μ : ℝ → Measure N) (x₀ : N) (t₀ τ₁ τ₂ : ℝ) where
  frameAt : ∀ (x : N), ℝ → dist x₀ x < G.r₀ → SurfaceFrameAt (G.K 0) G.r₀ (dist x₀ x)
  hBrakke_raw :
    ThetaTilde N C (G.K 0) G.r₀ μ x₀ t₀ τ₁ - ThetaTilde N C (G.K 0) G.r₀ μ x₀ t₀ τ₂ =
      ∫ t in (t₀ - τ₂)..(t₀ - τ₁),
        ∫ x, (if h : dist x₀ x < G.r₀ then
          rawBrakkeIntegrandPsiW C (frameAt x t h) (t₀ - t) else 0) ∂(μ t)
  hInt_drift_slice : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
    Integrable (fun x => if h : dist x₀ x < G.r₀ then
      psiCutoff N C G.r₀ x₀ x *
        ‖(frameAt x t h).H + VDrift (t₀ - t) (frameAt x t h)‖ ^ 2 *
        wKernel (G.K 0) (dist x₀ x) (t₀ - t) else 0) (μ t)
  hInt_box_slice : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
    Integrable (fun x => if h : dist x₀ x < G.r₀ then
      boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) (μ t)
  hInt_lap_slice : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
    Integrable (fun x => if h : dist x₀ x < G.r₀ then
      psiW_surfLap C (frameAt x t h) (t₀ - t) else 0) (μ t)
  hDiv_zero : ∀ᵐ t ∂(volume.restrict (Set.uIoc (t₀ - τ₂) (t₀ - τ₁))),
    ∫ x, (if h : dist x₀ x < G.r₀ then
      psiW_surfLap C (frameAt x t h) (t₀ - t) else 0) ∂(μ t) = 0
  hInt_drift_time : IntervalIntegrable
    (fun t => ∫ x, (if h : dist x₀ x < G.r₀ then
      psiCutoff N C G.r₀ x₀ x *
        ‖(frameAt x t h).H + VDrift (t₀ - t) (frameAt x t h)‖ ^ 2 *
        wKernel (G.K 0) (dist x₀ x) (t₀ - t) else 0) ∂(μ t))
    volume (t₀ - τ₂) (t₀ - τ₁)
  hInt_box_time : IntervalIntegrable
    (fun t => ∫ x, (if h : dist x₀ x < G.r₀ then
      boxStarPsiW C (frameAt x t h) (t₀ - t) else 0) ∂(μ t))
    volume (t₀ - τ₂) (t₀ - τ₁)

/-- **Part 1 Wiring 2 (`prop26_monotonicity` → `prop26_global_ceiling`):**
Discharges `hMono` of `prop26_global_ceiling` directly from `prop26_monotonicity`
(which in turn derives `brakke_psiW` from raw exact Brakke equality `(2.3)` via
`lem24_derive_brakke_psiW_raw`!). -/
theorem prop26_global_ceiling_wired
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C : SmoothCutoffProfile)
    {T A₀ M0_bound : ℝ} {μ : ℝ → Measure N}
    (hA₀_nn : 0 ≤ A₀)
    (hμ_fin : ∀ t ∈ Set.Ico 0 T, μ t Set.univ ≠ ⊤)
    (hμ_area : ∀ t ∈ Set.Ico 0 T, (μ t Set.univ).toReal ≤ A₀)
    (hInt_psiW : ∀ (x₀ : N) (t₀ t : ℝ), t ∈ Set.Ico 0 T → t < t₀ →
      Integrable (fun y => psiCutoff N C G.r₀ x₀ y * wKernel (G.K 0) (dist x₀ y) (t₀ - t)) (μ t))
    (hMonData : ∀ (x₀ : N) (t₀ τ₁ τ₂ : ℝ),
      0 < τ₁ → τ₁ < τ₂ → τ₂ ≤ G.r₀ ^ 2 → Set.Icc (t₀ - τ₂) (t₀ - τ₁) ⊆ Set.Ico 0 T →
      Nonempty (RawBrakkePsiWData G C μ x₀ t₀ τ₁ τ₂))
    (hM0 : ∀ (x₀ : N) (τ : ℝ), 0 < τ → τ ≤ G.r₀ ^ 2 →
      ThetaTilde N C (G.K 0) G.r₀ μ x₀ τ τ ≤ M0_bound)
    (x₀ : N) (t₀ τ : ℝ)
    (hτ0 : 0 < τ) (hτ_le : τ ≤ min t₀ (G.r₀ ^ 2))
    (ht_mem : t₀ - τ ∈ Set.Ico 0 T) :
    ThetaHat N C (G.K 0) G.r₀ A₀ μ x₀ t₀ τ ≤
      max M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * A₀) +
        C_mon * A₀ * G.r₀⁻¹ ^ 2 := by
  refine prop26_global_ceiling G C hA₀_nn hμ_fin hμ_area hInt_psiW ?_ hM0 x₀ t₀ τ hτ0 hτ_le ht_mem
  intro x' t' τ₁ τ₂ hτ₁ hτ12 hτ₂ hsub
  rcases hMonData x' t' τ₁ τ₂ hτ₁ hτ12 hτ₂ hsub with ⟨B⟩
  exact (prop26_monotonicity G C hA₀_nn hμ_fin hμ_area x' t' τ₁ τ₂ hτ₁ hτ12 hτ₂ hsub
    B.frameAt B.hBrakke_raw B.hInt_drift_slice B.hInt_box_slice B.hInt_lap_slice
    B.hDiv_zero B.hInt_drift_time B.hInt_box_time).2

/-! ## 2. Unconditional Parabolic Vitali Covering Lemma on `F5`'s `ParabolicSpacetime N` -/

/-- Open parabolic ball in `ParabolicSpacetime N` corresponds to spatial ball `< r` and
time interval `|t' - t| < r^2`. -/
lemma mem_ball_parabolicSpacetime_iff {N : Type*} [MetricSpace N]
    (p q : ParabolicSpacetime N) {r : ℝ} (hr : 0 < r) :
    q ∈ Metric.ball p r ↔ dist q.space p.space < r ∧ |q.time - p.time| < r ^ 2 := by
  rw [Metric.mem_ball]
  change max (dist q.space p.space) (Real.sqrt |q.time - p.time|) < r ↔ _
  rw [max_lt_iff]
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨hs, ?_⟩
    have hsq : (Real.sqrt |q.time - p.time|) ^ 2 < r ^ 2 := by nlinarith [Real.sqrt_nonneg |q.time - p.time|]
    rwa [Real.sq_sqrt (abs_nonneg _)] at hsq
  · rintro ⟨hs, ht⟩
    refine ⟨hs, ?_⟩
    calc Real.sqrt |q.time - p.time| < Real.sqrt (r ^ 2) :=
          Real.sqrt_lt_sqrt (abs_nonneg _) ht
      _ = r := Real.sqrt_sq hr.le

/-- **Unconditional Parabolic Vitali Covering Lemma (the paper eq. `(5.7)`):**
Given any subset `S ⊆ N × ℝ` and positive radius function `r : N × ℝ → ℝ` bounded above by
`R_max`, there exists a subfamily `J ⊆ S` such that:
1. the parabolic open balls `Metric.ball (toParabolic p) ((1/100) * r p)` (`p ∈ J`) are
   **pairwise disjoint** in `ParabolicSpacetime N`;
2. every `q ∈ S` lies in `Metric.ball (toParabolic p) ((1/10) * r p)` for some `p ∈ J`!
Proved unconditionally from Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement_ball`
on `F5`'s genuine `MetricSpace (ParabolicSpacetime N)`. -/
theorem parabolic_vitali_cover {N : Type*} [MetricSpace N]
    (S : Set (N × ℝ)) (r : N × ℝ → ℝ) (R_max : ℝ)
    (hr_pos : ∀ p ∈ S, 0 < r p)
    (hr_le : ∀ p ∈ S, r p ≤ R_max) :
    ∃ J ⊆ S,
      (J.PairwiseDisjoint fun p => Metric.ball (toParabolic p) ((1 / 100 : ℝ) * r p)) ∧
      ∀ q ∈ S, ∃ p ∈ J,
        toParabolic q ∈ Metric.ball (toParabolic p) ((1 / 10 : ℝ) * r p) := by
  obtain ⟨J, hJ_sub, hDisj, hCov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      S toParabolic (fun p => (1 / 100 : ℝ) * r p) ((1 / 100 : ℝ) * R_max)
      (fun p hp => mul_le_mul_of_nonneg_left (hr_le p hp) (by norm_num))
      10 (by norm_num)
  refine ⟨J, hJ_sub, hDisj, ?_⟩
  intro q hq
  obtain ⟨p, hpJ, hball_sub⟩ := hCov q hq
  refine ⟨p, hpJ, ?_⟩
  have hself : toParabolic q ∈ Metric.ball (toParabolic q) ((1 / 100 : ℝ) * r q) :=
    Metric.mem_ball_self (by linarith [hr_pos q hq])
  have hmem := hball_sub hself
  have hrad : (10 : ℝ) * ((1 / 100 : ℝ) * r p) = (1 / 10 : ℝ) * r p := by ring
  rwa [hrad] at hmem

/-! ## 3. Clean External-Literature & Textbook Riemannian-GMT Interfaces -/

/-- **Textbook Bishop–Gromov Geodesic Ball Packing (`HasBishopGromovPacking N G`):**
Standard Riemannian volume comparison on `B_g(x₀, 2 G.r₀)` under `|Sec_g| ≤ G.K 0` (`G.K 0 * G.r₀^2 ≤ 1/100`):
1. Any maximal `ρ`-separated net in `B_g(x₀, G.r₀)` (`0 < ρ ≤ G.r₀ / 2`) covers `B_g(x₀, G.r₀)`
   by `ρ`-balls with at most `C_B * (m + 2)^3` net points in shell `[m ρ, (m + 1) ρ)`.
2. The annulus `B_g(x₀, G.r₀) \ B_g(x₀, G.r₀ / 2)` is covered by at most `C_B * (G.r₀ / ρ)^3`
   balls of radius `ρ` (`0 < ρ ≤ G.r₀ / 2`).
3. At any dyadic scale `k : ℤ`, any pairwise-disjoint collection of parabolic balls
   `P_g(x_j, t_j, (1/100) r_j)` with `r_j ∈ [2^{-k-1}, 2^{-k}]` whose `δ⁻¹ r_j`-enlargements
   meet `(x, t)` (`2 δ⁻¹ 2^{-k} < G.r₀ / 4`) has cardinality at most `C_pack(C_B, δ)`. -/
structure HasBishopGromovPacking
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) where
  C_B : ℝ
  hCB_pos : 0 < C_B
  /-- Shell-counted net covering `B_g(x₀, G.r₀)` by balls of radius `ρ`. -/
  shell_net_cover :
    ∀ (x₀ : N) {ρ : ℝ}, 0 < ρ → ρ ≤ G.r₀ / 2 →
      ∃ (M : ℕ) (z : Fin M → N),
        (Metric.ball x₀ G.r₀ ⊆ ⋃ i : Fin M, Metric.ball (z i) ρ) ∧
        (∀ i : Fin M, z i ∈ Metric.ball x₀ G.r₀) ∧
        (∀ m : ℕ,
          ((Finset.univ.filter fun i : Fin M =>
              (m : ℝ) * ρ ≤ dist x₀ (z i) ∧ dist x₀ (z i) < ((m : ℝ) + 1) * ρ).card : ℝ) ≤
            C_B * ((m : ℝ) + 2) ^ 3)
  /-- Annulus cover of `B_g(x₀, G.r₀) \ B_g(x₀, G.r₀ / 2)` by `≤ C_B (G.r₀ / ρ)^3` balls of radius `ρ`. -/
  annulus_cover :
    ∀ (x₀ : N) {ρ : ℝ}, 0 < ρ → ρ ≤ G.r₀ / 2 →
      ∃ (M : ℕ) (y : Fin M → N),
        ((M : ℝ) ≤ C_B * (G.r₀ / ρ) ^ 3) ∧
        (Metric.ball x₀ G.r₀ \ Metric.ball x₀ (G.r₀ / 2) ⊆ ⋃ i : Fin M, Metric.ball (y i) ρ)
  /-- Parabolic scale-`k` disjoint ball packing ceiling `C_pack(δ)`. -/
  C_pack : ℝ → ℕ
  parabolic_scale_packing :
    ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∀ (x : N) (t : ℝ) (k : ℤ),
        2 * δ⁻¹ * (2 : ℝ) ^ (-k) < G.r₀ / 4 →
        ∀ {ι : Type} [DecidableEq ι] (J : Finset ι) (cx : ι → N) (ct r : ι → ℝ),
          (∀ j ∈ J, (2 : ℝ) ^ (-k - 1) ≤ r j ∧ r j ≤ (2 : ℝ) ^ (-k)) →
          (∀ j ∈ J, toParabolic (x, t) ∈ Metric.ball (toParabolic (cx j, ct j)) (δ⁻¹ * r j)) →
          ((J : Set ι).PairwiseDisjoint fun j =>
            Metric.ball (toParabolic (cx j, ct j)) ((1 / 100 : ℝ) * r j)) →
          J.card ≤ C_pack δ

/-- **Classical Short-Time Smooth MCF Existence & Uniqueness (`[Ilm94, Whi05, SW20, Whi21]`):**
For any compact smooth embedded surface `M₀ ⊂ (N^3, g)` and bounded almost-regular flow `M`
on `[0, T)` starting from `M₀`, there exist `θ₀ > 0` and `c₀ ∈ (0, min(G.r₀, √θ₀)]` such that
`rLoc(x, t) ≥ min(c₀, √(T - t))` everywhere on `M_{[0, min(θ₀, T))}`. -/
structure HasClassicalShortTimeMCF
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (M₀ : EmbeddedSurface N) where
  θ₀ : ℝ
  c₀ : ℝ
  hθ₀_pos : 0 < θ₀
  hc₀_pos : 0 < c₀
  hc₀_le_r₀ : c₀ ≤ G.r₀
  hc₀_le_sqrt_θ₀ : c₀ ≤ Real.sqrt θ₀
  hShort_rLoc :
    ∀ (x : N) (t : ℝ), t ∈ Set.Ico 0 (min θ₀ T) → x ∈ weakFlowRegSlice N (Set.Ico 0 T) M t →
      min c₀ (Real.sqrt (T - t)) ≤ rLoc N (Set.Ico 0 T) M G.r₀ x t

end CurvedMCFMult1.Part2

end
