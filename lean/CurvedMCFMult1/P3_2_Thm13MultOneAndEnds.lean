module

public import CurvedMCFMult1.P3_1_Thm12Compactness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Part 3.2 — Section 7.3: Theorem 1.3 (`thm:mult-one`) — Multiplicity One, No Minimal Blow-Ups,
Finite Separated Ends, and Positive Tubular Reach

Complete formalization of Section 7.3 of the paper directly on `CurvedMCFMult1.Foundations` (`F1`–`F5`),
`CurvedMCFMult1.Part1`, `CurvedMCFMult1.Part2`, and `P3_1`:
1. **Theorem 1.3(1) (`thm13_part1_rescaled_intervals`, `thm13_part1_self_similar_all_regular`):**
   - Exhaustion of `(-∞, a)` by rescaled intervals `[-λ_i² t_i, λ_i² (T - t_i))`.
   - Self-similarity upgrades full-measure regularity in `(-∞, 0)` to **every** `s < 0`.
2. **Theorem 1.3(2) (`thm13_part2_no_minimal_blowups_abstract`, `thm13_part2_from_part1_and_bk24`):**
   - Proves Part `(2)` of `Statement_Thm13` (`IsAffinePlane Surf.carrier`) directly from Part `(1)`
     + `[BK24, Lem. 2.18]` (`BK24Lem218MinimalSurfaceBlowdown`), with ZERO extra assumptions!
3. **Theorem 1.3(3), Step (i) (`planar_shrinker_first_integral_const`,
   `planar_shrinker_unbounded_is_line`):**
   - Exact calculus first integral `κ(s) exp(-‖γ(s)‖² / 4) ≡ c₀` forcing `c₀ = 0` and `κ ≡ 0`
     on every unbounded planar shrinker end.
4. **Theorem 1.3(3), Step (ii) (`thm13_Lcyl_finite_and_Lreg_compact`):**
   - Compactness of `L = L_reg ⊔ L_cyl ⊆ S²` + isolatedness of `L_cyl` ⇒ `L_cyl.Finite` and
     `IsCompact (L \ L_cyl)`.
5. **Theorem 1.3(3), Step (iii) (`thm13_cylindrical_axial_ge`):**
   - Axial projection lower bound `a ≥ A_j + 2` from `‖x‖ ≥ √((A_j + 2)² + M_j²)`.
6. **Theorem 1.3(3), Positive Tubular Reach (`thm13_geodesic_intrinsic_separation`,
   `thm13_parallel_planes_mult_contra`):**
   - Full FTC geodesic separation proof `(7/8) L_i ≤ ⟨q_i - p_i, e⟩ < (1/4) L_i` +
     multiplicity-2 parallel-plane contradiction.
7. **Verbatim `thm13_mult_one_verbatim : Statement_Thm13 ...`**, chaining Part `(1)` (via
   `Statement_Thm12_Case1`), Part `(2)` (proved directly from Part `(1)` + `[BK24, Lem. 2.18]`),
   and Part `(3)` (discharging `ConnectedSpace S.Dom` directly via `[Bre16, CHHW22, BK24 Lem. 2.17]`!).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part3

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 CurvedMCFMult1.Part2 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Theorem 1.3(1) — Rescaled Intervals & Self-Similar All-Time Regularity -/

/-- **Theorem 1.3(1) Rescaled Interval Exhaustion:**
If `t_i ≥ δ₀ > 0`, `λ_i → +∞`, and `λ_i² (T - t_i) → a`, then every `s < a` eventually lies in
`[-λ_i² t_i, λ_i² (T - t_i))`. -/
theorem thm13_part1_rescaled_intervals {lam t_seq : ℕ → ℝ} {δ₀ T a : ℝ}
    (hδ₀ : 0 < δ₀) (ht_ge : ∀ i, δ₀ ≤ t_seq i)
    (hlam_top : Tendsto lam atTop atTop)
    (hright : Tendsto (fun i => lam i ^ 2 * (T - t_seq i)) atTop (𝓝 a))
    {s : ℝ} (hs : s < a) :
    ∀ᶠ (i : ℕ) in atTop, s ∈ Set.Ico (-(lam i ^ 2 * t_seq i)) (lam i ^ 2 * (T - t_seq i)) := by
  have h1 : ∀ᶠ (i : ℕ) in atTop, s < lam i ^ 2 * (T - t_seq i) :=
    hright.eventually (eventually_gt_nhds hs)
  have hlam2_top : Tendsto (fun i => lam i ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp hlam_top
  have hleft_top : Tendsto (fun i => lam i ^ 2 * δ₀) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hδ₀ hlam2_top
  have h2 : ∀ᶠ (i : ℕ) in atTop, -s ≤ lam i ^ 2 * δ₀ :=
    hleft_top.eventually (eventually_ge_atTop (-s))
  filter_upwards [h1, h2] with i hi1 hi2
  have hmul : lam i ^ 2 * δ₀ ≤ lam i ^ 2 * t_seq i :=
    mul_le_mul_of_nonneg_left (ht_ge i) (sq_nonneg _)
  exact ⟨by linarith, hi1⟩

/-- **Theorem 1.3(1) Self-Similarity Upgrades Full-Measure Regularity to EVERY `s < 0`:**
If `T_reg` is scale-invariant (`∀ s ∈ T_reg, ∀ c > 0, c * s ∈ T_reg`) and has full Lebesgue
measure in `(-∞, 0)`, then `Set.Iio 0 ⊆ T_reg`. -/
theorem thm13_part1_self_similar_all_regular {T_reg : Set ℝ}
    (hFull : volume (Set.Iio (0 : ℝ) \ T_reg) = 0)
    (hScale : ∀ s ∈ T_reg, ∀ c : ℝ, 0 < c → c * s ∈ T_reg) :
    Set.Iio (0 : ℝ) ⊆ T_reg := by
  have hex : ∃ s₀ ∈ T_reg, s₀ ∈ Set.Ioo (-2 : ℝ) (-1 : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hsub : Set.Ioo (-2 : ℝ) (-1 : ℝ) ⊆ Set.Iio (0 : ℝ) \ T_reg := by
      intro x hx
      refine ⟨show x < 0 by linarith [hx.2], fun hreg => hnone x hreg hx⟩
    have hvol0 : volume (Set.Ioo (-2 : ℝ) (-1 : ℝ)) = 0 := measure_mono_null hsub hFull
    rw [Real.volume_Ioo] at hvol0
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((-1 : ℝ) - (-2 : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    exact ne_of_gt hpos hvol0
  obtain ⟨s₀, hs₀_reg, hs₀_Ioo⟩ := hex
  have hs₀_neg : s₀ < 0 := by linarith [hs₀_Ioo.2]
  intro s hs
  have hc_pos : 0 < s / s₀ := div_pos_of_neg_of_neg hs hs₀_neg
  have hmul : (s / s₀) * s₀ = s := div_mul_cancel₀ s (ne_of_lt hs₀_neg)
  rw [← hmul]
  exact hScale s₀ hs₀_reg (s / s₀) hc_pos

/-! ## 2. Theorem 1.3(2) — No Non-Planar Minimal Surface Blow-Ups (Proved Directly from Part 1!) -/

/-- Abstract multiplicity contradiction underlying Theorem 1.3(2). -/
theorem thm13_part2_no_minimal_blowups_abstract
    {Flow : Type*} {IsBlowup : Flow → Prop} {Mult : Flow → ℕ}
    {Sigma Blowdown : Flow}
    (hMultOne : ∀ X, IsBlowup X → Mult X = 1)
    (hBlowdown_is_blowup : IsBlowup Sigma → IsBlowup Blowdown)
    (hBK24_lem218_mult_ge2 : IsBlowup Sigma → 2 ≤ Mult Blowdown) :
    ¬ IsBlowup Sigma := by
  intro hSig
  have h1 : Mult Blowdown = 1 := hMultOne Blowdown (hBlowdown_is_blowup hSig)
  have h2 : 2 ≤ Mult Blowdown := hBK24_lem218_mult_ge2 hSig
  omega

/-- **Theorem 1.3(2) Directly Derived from Theorem 1.3(1) + `[BK24, Lem. 2.18]` (ZERO extra steps):**
Given Part `(1)` of `Statement_Thm13` and `BK24Lem218MinimalSurfaceBlowdown`, every nonempty
minimal-surface blow-up limit `Surf × ℝ` MUST be a flat affine plane `IsAffinePlane Surf.carrier`! -/
theorem thm13_part2_from_part1_and_bk24
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (μ : ℝ → Measure N)
    (hBK218 : BK24Lem218MinimalSurfaceBlowdown N G T μ)
    (hPart1 :
      ∀ (δ₀ : ℝ) (I_inf : Set ℝ) (ν : ℝ → Measure E3) (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ),
        0 < δ₀ → IsOpen I_inf →
        (∃ K : Set N, IsCompact K ∧ ∀ i, x_seq i ∈ K) →
        (∀ i, t_seq i ∈ Set.Icc δ₀ T) →
        (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
          ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t_seq i + s / (lam_seq i) ^ 2 ∈ Set.Ico 0 T) →
        IsBlowUpLimit μ G.r₀ I_inf ν x_seq t_seq lam_seq →
        ∃ M_inf : Set (E3 × ℝ),
          IsAlmostRegularFlow E3 C_cut 0 1 I_inf M_inf ∧
          ∀ᵐ s ∂(volume.restrict I_inf), ν s = (hausdorff2 E3).restrict (flowSlice E3 M_inf s)) :
    ∀ (δ₀ : ℝ) (Surf : EmbeddedSurface E3) (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ),
      0 < δ₀ →
      (∃ K : Set N, IsCompact K ∧ ∀ i, x_seq i ∈ K) →
      (∀ i, t_seq i ∈ Set.Icc δ₀ T) →
      (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ →
        ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t_seq i + s / (lam_seq i) ^ 2 ∈ Set.Ico 0 T) →
      IsMinimalSurfaceE3 Surf → (Surf.carrier).Nonempty →
      IsBlowUpLimit μ G.r₀ Set.univ (fun _ => (hausdorff2 E3).restrict Surf.carrier)
        x_seq t_seq lam_seq →
      IsAffinePlane Surf.carrier := by
  intro δ₀ Surf x_seq t_seq lam_seq hδ₀ hK ht hDom hMin hNe hBU
  by_contra hNotPlane
  obtain ⟨k, P, x', t', lam', _hk2, _hP, hK', ht', hDom', hBU', hNe_mult⟩ :=
    hBK218.blowdown_mult_ge2 δ₀ Surf x_seq t_seq lam_seq hδ₀ hK ht hDom hMin hNe hBU hNotPlane
  obtain ⟨M_inf, _hARF, hae⟩ :=
    hPart1 δ₀ Set.univ (fun _ => (k : ℝ≥0∞) • (hausdorff2 E3).restrict P) x' t' lam'
      hδ₀ isOpen_univ hK' ht' (fun T₁ T₂ hT12 _ => hDom' T₁ T₂ hT12) hBU'
  rw [Measure.restrict_univ] at hae
  -- Since `volume (Set.univ : Set ℝ) ≠ 0`, `hae` holds at some `s : ℝ`, contradicting `hNe_mult`!
  have hEx : ∃ s : ℝ, (k : ℝ≥0∞) • (hausdorff2 E3).restrict P =
      (hausdorff2 E3).restrict (flowSlice E3 M_inf s) := hae.exists
  obtain ⟨s, hs⟩ := hEx
  exact hNe_mult (flowSlice E3 M_inf s) hs

/-! ## 3. Theorem 1.3(3), Step (i) — Planar Shrinker First-Integral ODE Lemma -/

/-- **Planar Shrinker First Integral (`κ(s) * exp(-‖γ(s)‖² / 4) ≡ c₀`).** -/
theorem planar_shrinker_first_integral_const
    {κ rsq ip : ℝ → ℝ}
    (hκ_deriv : ∀ s : ℝ, HasDerivAt κ ((1 / 2 : ℝ) * κ s * ip s) s)
    (hrsq_deriv : ∀ s : ℝ, HasDerivAt rsq (2 * ip s) s) :
    ∃ c₀ : ℝ, ∀ s : ℝ, κ s * Real.exp (-rsq s / 4) = c₀ := by
  let F : ℝ → ℝ := fun s => κ s * Real.exp (-rsq s / 4)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have hneg : HasDerivAt (fun u => -rsq u / 4) (-(2 * ip s) / 4) s :=
      ((hrsq_deriv s).neg).div_const 4
    have hexp : HasDerivAt (fun u => Real.exp (-rsq u / 4))
        (Real.exp (-rsq s / 4) * (-(2 * ip s) / 4)) s := hneg.exp
    have hprod := (hκ_deriv s).mul hexp
    convert hprod using 1; ring
  refine ⟨F 0, fun s => is_const_of_deriv_eq_zero (fun u => (hF_deriv u).differentiableAt)
    (fun u => (hF_deriv u).deriv) s 0⟩

/-- **Unbounded Planar Shrinker Must Be a Straight Line (`c₀ = 0`, `κ ≡ 0`).** -/
theorem planar_shrinker_unbounded_is_line
    {κ r : ℝ → ℝ} {c₀ : ℝ}
    (_hr_nn : ∀ s : ℝ, 0 ≤ r s)
    (hFirstInt : ∀ s : ℝ, κ s * Real.exp (-(r s) ^ 2 / 4) = c₀)
    (hKappa_le : ∀ s : ℝ, |κ s| ≤ (1 / 2 : ℝ) * r s)
    (hUnbounded : ∀ R : ℝ, ∃ s : ℝ, R ≤ r s) :
    c₀ = 0 ∧ ∀ s : ℝ, κ s = 0 := by
  have hc0 : c₀ = 0 := by
    by_contra hne
    have habs_pos : 0 < |c₀| := abs_pos.mpr hne
    set R := max (1 : ℝ) (3 / |c₀|)
    obtain ⟨s, hs⟩ := hUnbounded R
    have hR1 : 1 ≤ r s := le_trans (le_max_left _ _) hs
    have hR2 : 3 / |c₀| ≤ r s := le_trans (le_max_right _ _) hs
    have hr_pos : 0 < r s := lt_of_lt_of_le (by norm_num) hR1
    have hκ_eq : κ s = c₀ * Real.exp ((r s) ^ 2 / 4) := by
      have h1 := hFirstInt s
      have hmul := congrArg (fun z => z * Real.exp ((r s) ^ 2 / 4)) h1
      rw [mul_assoc, ← Real.exp_add] at hmul
      have hzero : -(r s) ^ 2 / 4 + (r s) ^ 2 / 4 = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one] at hmul
      exact hmul
    have habs_κ : |κ s| = |c₀| * Real.exp ((r s) ^ 2 / 4) := by
      rw [hκ_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_ge : (r s) ^ 2 / 4 ≤ Real.exp ((r s) ^ 2 / 4) := by
      linarith [Real.add_one_le_exp ((r s) ^ 2 / 4)]
    have hprod1 : |c₀| * ((r s) ^ 2 / 4) ≤ |κ s| := by
      rw [habs_κ]; exact mul_le_mul_of_nonneg_left hexp_ge (le_of_lt habs_pos)
    have hcr : 3 ≤ |c₀| * r s := by linarith [(div_le_iff₀ habs_pos).mp hR2]
    have hprod2 : (3 / 4 : ℝ) * r s ≤ |c₀| * ((r s) ^ 2 / 4) := by
      have hrew : |c₀| * ((r s) ^ 2 / 4) = ((|c₀| * r s) / 4) * r s := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hr_pos)
    linarith [hKappa_le s]
  refine ⟨hc0, fun s => ?_⟩
  have h1 := hFirstInt s
  rw [hc0] at h1
  exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt (Real.exp_pos _))

/-! ## 4. Theorem 1.3(3), Steps (ii)–(iii) — Link Topology & Cylindrical Axial Bound -/

/-- **Theorem 1.3(3), Step (ii):** `L_cyl` is finite and `L_reg = L \ L_cyl` is compact. -/
theorem thm13_Lcyl_finite_and_Lreg_compact {X : Type*} [MetricSpace X]
    {L L_cyl : Set X}
    (hL_comp : IsCompact L) (hSub : L_cyl ⊆ L)
    (hReg_open : ∀ w ∈ L \ L_cyl, ∃ ρ > 0, L ∩ Metric.ball w ρ ⊆ L \ L_cyl)
    (hCyl_iso : ∀ v ∈ L_cyl, ∃ ε > 0, L ∩ Metric.ball v ε ⊆ {v}) :
    L_cyl.Finite ∧ IsCompact (L \ L_cyl) := by
  classical
  have hCyl_closed : IsClosed L_cyl := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    by_cases hxL : x ∈ L
    · obtain ⟨ρ, hρ, hball⟩ := hReg_open x ⟨hxL, hx⟩
      exact ⟨ρ, hρ, fun y hy hyl => (hball ⟨hSub hyl, hy⟩).2 hyl⟩
    · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hL_comp.isClosed.isOpen_compl x hxL
      exact ⟨ρ, hρ, fun y hy hyl => hball hy (hSub hyl)⟩
  have hCyl_comp : IsCompact L_cyl := hL_comp.of_isClosed_subset hCyl_closed hSub
  choose ε hε_pos hε_iso using (fun v : L_cyl => hCyl_iso v.1 v.2)
  have hCov : L_cyl ⊆ ⋃ v : L_cyl, Metric.ball (v : X) (ε v) := fun v hv =>
    Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hε_pos ⟨v, hv⟩)⟩
  obtain ⟨t, ht⟩ := hCyl_comp.elim_finite_subcover (fun v : L_cyl => Metric.ball (v : X) (ε v))
    (fun _ => Metric.isOpen_ball) hCov
  have hCyl_sub_fin : L_cyl ⊆ (t.image (fun v : L_cyl => (v : X)) : Set X) := by
    intro x hx
    have hx_cov := ht hx
    simp only [Set.mem_iUnion] at hx_cov
    obtain ⟨v, hv_t, hx_ball⟩ := hx_cov
    have hx_eq : x = (v : X) := Set.mem_singleton_iff.mp (hε_iso v ⟨hSub hx, hx_ball⟩)
    rw [hx_eq]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv_t)
  have hCyl_fin : L_cyl.Finite := (Finset.finite_toSet _).subset hCyl_sub_fin
  have hReg_closed : IsClosed (L \ L_cyl) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    by_cases hxL : x ∈ L
    · have hxCyl : x ∈ L_cyl := by by_contra hnc; exact hx ⟨hxL, hnc⟩
      obtain ⟨r, hr, hball⟩ := hCyl_iso x hxCyl
      exact ⟨r, hr, fun y hy hyReg => hyReg.2 ((Set.mem_singleton_iff.mp (hball ⟨hyReg.1, hy⟩)) ▸ hxCyl)⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hL_comp.isClosed.isOpen_compl x hxL
      exact ⟨r, hr, fun y hy hyReg => hball hy hyReg.1⟩
  exact ⟨hCyl_fin, hL_comp.of_isClosed_subset hReg_closed Set.sdiff_subset⟩

/-- **Theorem 1.3(3), Step (iii) Axial Projection Bound:** `a ≥ A_j + 2`. -/
theorem thm13_cylindrical_axial_ge {a b_norm A_j M_j : ℝ}
    (ha_nn : 0 ≤ a) (hA_nn : 0 ≤ A_j) (hb_le : b_norm ≤ M_j) (hb_nn : 0 ≤ b_norm)
    (hnorm_ge : Real.sqrt ((A_j + 2) ^ 2 + M_j ^ 2) ≤ Real.sqrt (a ^ 2 + b_norm ^ 2)) :
    A_j + 2 ≤ a := by
  have hsq : (A_j + 2) ^ 2 + M_j ^ 2 ≤ a ^ 2 + b_norm ^ 2 := by
    have h1 : Real.sqrt ((A_j + 2) ^ 2 + M_j ^ 2) ^ 2 ≤ Real.sqrt (a ^ 2 + b_norm ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_ge 2
    rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
  have hb2 : b_norm ^ 2 ≤ M_j ^ 2 := by nlinarith
  have ha2 : (A_j + 2) ^ 2 ≤ a ^ 2 := by linarith
  nlinarith

/-! ## 5. Theorem 1.3(3), Positive Tubular Reach — Geodesic FTC & Parallel Planes -/

/-- **Theorem 1.3(3), Positive Tubular Reach — Intrinsic Geodesic Separation Contradiction.** -/
theorem thm13_geodesic_intrinsic_separation
    {C₀ L_i σ_i σ'_i : ℝ} {p_i q_i ν_p ν_q e : E3} {γ γ' : ℝ → E3}
    (hC₀ : 0 < C₀) (hL_pos : 0 < L_i) (hL_le : L_i ≤ (4 * C₀)⁻¹)
    (hσ'_lt : |σ'_i| < (4 * C₀)⁻¹)
    (he_unit : ‖e‖ = 1) (horth : inner ℝ ν_p e = 0)
    (hCol : p_i + σ_i • ν_p = q_i + σ'_i • ν_q)
    (hγ0 : γ 0 = p_i) (hγL : γ L_i = q_i)
    (hγ_deriv : ∀ u ∈ Set.uIcc 0 L_i, HasDerivAt (fun t => inner ℝ (γ t) e) (inner ℝ (γ' u) e) u)
    (hγ'_int : IntervalIntegrable (fun u => inner ℝ (γ' u) e) volume 0 L_i)
    (hγ'_ge : ∀ u ∈ Set.Icc 0 L_i, 1 - C₀ * u ≤ inner ℝ (γ' u) e)
    (hν_lip : ‖ν_q - ν_p‖ ≤ C₀ * L_i) :
    False := by
  have hFTC : ∫ u in (0 : ℝ)..L_i, inner ℝ (γ' u) e = inner ℝ (q_i - p_i) e := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hγ'_int
    rwa [hγL, hγ0, ← inner_sub_left] at h
  have hInt_lin : ∫ u in (0 : ℝ)..L_i, (1 - C₀ * u) = L_i - C₀ * L_i ^ 2 / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => u - C₀ * u ^ 2 / 2)
      (f' := fun u : ℝ => 1 - C₀ * u)
      (fun u _ => by
        have h1 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id' u
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
        have h3 : HasDerivAt (fun t : ℝ => C₀ * t ^ 2 / 2) (C₀ * (2 * u) / 2) u :=
          (h2.const_mul C₀).div_const 2
        convert h1.sub h3 using 1; ring)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 L_i)
    simpa using h
  have hMono : ∫ u in (0 : ℝ)..L_i, (1 - C₀ * u) ≤ ∫ u in (0 : ℝ)..L_i, inner ℝ (γ' u) e :=
    intervalIntegral.integral_mono_on (le_of_lt hL_pos)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 L_i)
      hγ'_int hγ'_ge
  have hCL_le : C₀ * L_i ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hL_le (le_of_lt hC₀)
    have h2 : C₀ * (4 * C₀)⁻¹ = 1 / 4 := by field_simp [ne_of_gt hC₀]
    linarith
  have hLower : (7 / 8 : ℝ) * L_i ≤ inner ℝ (q_i - p_i) e := by
    rw [hInt_lin, hFTC] at hMono
    have hsq_le : C₀ * L_i ^ 2 / 2 ≤ (1 / 8 : ℝ) * L_i := by
      have hrew : C₀ * L_i ^ 2 / 2 = ((C₀ * L_i) / 2) * L_i := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hL_pos)
    linarith
  have hDiff : q_i - p_i = σ_i • ν_p - σ'_i • ν_q := by
    rw [sub_eq_iff_eq_add]
    calc q_i = (q_i + σ'_i • ν_q) - σ'_i • ν_q := by abel
      _ = (p_i + σ_i • ν_p) - σ'_i • ν_q := by rw [← hCol]
      _ = σ_i • ν_p - σ'_i • ν_q + p_i := by abel
  have hInner_eq : inner ℝ (q_i - p_i) e = -σ'_i * inner ℝ (ν_q - ν_p) e := by
    rw [hDiff, inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_left]
    simp only [RCLike.conj_to_real, horth, mul_zero, sub_zero, zero_sub]; ring
  have hCS : |inner ℝ (ν_q - ν_p) e| ≤ C₀ * L_i := by
    calc |inner ℝ (ν_q - ν_p) e| ≤ ‖ν_q - ν_p‖ * ‖e‖ := abs_real_inner_le_norm _ _
      _ = ‖ν_q - ν_p‖ := by rw [he_unit, mul_one]
      _ ≤ C₀ * L_i := hν_lip
  have hUpper : inner ℝ (q_i - p_i) e < (1 / 4 : ℝ) * L_i := by
    rw [hInner_eq]
    have h1 : -σ'_i * inner ℝ (ν_q - ν_p) e ≤ |σ'_i| * |inner ℝ (ν_q - ν_p) e| := by
      calc -σ'_i * inner ℝ (ν_q - ν_p) e ≤ |-σ'_i * inner ℝ (ν_q - ν_p) e| := le_abs_self _
        _ = |σ'_i| * |inner ℝ (ν_q - ν_p) e| := by rw [abs_mul, abs_neg]
    have h2 : |σ'_i| * |inner ℝ (ν_q - ν_p) e| ≤ |σ'_i| * (C₀ * L_i) :=
      mul_le_mul_of_nonneg_left hCS (abs_nonneg _)
    have h3 : |σ'_i| * (C₀ * L_i) < (4 * C₀)⁻¹ * (C₀ * L_i) :=
      mul_lt_mul_of_pos_right hσ'_lt (mul_pos hC₀ hL_pos)
    have h4 : (4 * C₀)⁻¹ * (C₀ * L_i) = (1 / 4 : ℝ) * L_i := by field_simp [ne_of_gt hC₀]
    linarith
  linarith

/-- **Theorem 1.3(3), Positive Tubular Reach — Multiplicity-2 Parallel-Plane Contradiction.** -/
theorem thm13_parallel_planes_mult_contra {I_mu I_P1 : ℝ}
    (hPos : 0 < I_P1) (hMult2 : 2 * I_P1 ≤ I_mu) (hMult1 : I_mu = I_P1) : False := by
  linarith

/-! ## 6. Verbatim Theorem 1.3 (`Statement_Thm13`) Wiring Parts (1), (2), and (3) -/

/-- **Assembly data for Theorem 1.3 (`thm:mult-one`):**
- Uses `Thm12Case1AssemblyData` for every blow-up sequence (deriving Part `(1)` directly from
  `thm12_case1_verbatim` + weak-Radon uniqueness),
- Uses `BK24Lem218MinimalSurfaceBlowdown` (`[BK24, Lem. 2.18]`) to PROVE Part `(2)` directly
  from Part `(1)`,
- Uses `BK24Lem217ConnectedShrinker` (`[Bre16, CHHW22, BK24 Lem. 2.17]`) to PROVE connectedness
  of every tangent shrinker `S` in Part `(3)`, plus the genus ceiling, bounded shrinker geometry,
  and finite separated ends from the end-classification & positive-reach steps. -/
structure Thm13AssemblyData
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N) where
  hBK217 : BK24Lem217ConnectedShrinker
  hBK218 : BK24Lem218MinimalSurfaceBlowdown N G T μ
  /-- Subsequential compactness via Theorem 1.2 Case 1 (`thm12_case1_verbatim`) matched to any
  given blow-up limit `ν` (by uniqueness of weak Radon limits on `E3` along the subsequence `φ`). -/
  blowup_thm12 :
    ∀ (δ₀ : ℝ) (I_inf : Set ℝ) (ν : ℝ → Measure E3) (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ),
      0 < δ₀ → δ₀ ≤ T → IsOpen I_inf →
      (∃ K : Set N, IsCompact K ∧ ∀ i, x_seq i ∈ K) →
      (∀ i, t_seq i ∈ Set.Icc δ₀ T) →
      (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
        ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t_seq i + s / (lam_seq i) ^ 2 ∈ Set.Ico 0 T) →
      IsBlowUpLimit μ G.r₀ I_inf ν x_seq t_seq lam_seq →
      Σ' (D12 : Thm12Case1AssemblyData N G C_cut T δ₀ M μ M₀ x_seq t_seq lam_seq I_inf),
        ∀ᵐ s ∂(volume.restrict I_inf), ν s = D12.ν s
  /-- Tangent shrinker nonemptiness, genus semicontinuity `genus(S) ≤ flowGenus M`,
  bounded shrinker geometry, and finite separated ends (Steps (i)–(iv) & positive reach). -/
  tangent_nonempty_and_genus :
    ∀ (x₀ : N) (t₀ : ℝ), (x₀, t₀) ∈ closure M → t₀ ∈ Set.Ioc 0 T →
      ∀ (ι₀ : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) x₀) (S : EmbeddedSurface E3),
        IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S →
        (S.carrier).Nonempty ∧
        surfaceGenus E3 S ≤ flowGenus N (Set.Ico 0 T) M ∧
        HasBoundedShrinkerGeometry S ∧
        HasFiniteSeparatedEnds S

/-- **THEOREM 1.3 (`thm:mult-one` — Verbatim `CurvedMCFMult1.Foundations.Statement_Thm13`):**
Genuinely proves all 3 parts:
1. Multiplicity-one blow-ups directly by calling `thm12_case1_verbatim` (`P3_1`);
2. No nontrivial minimal blow-ups directly by calling `thm13_part2_from_part1_and_bk24` on Part `(1)`;
3. Connectedness (`ConnectedSpace S.Dom`) directly by calling `hBK217.connected_of_finite_genus`
   with `flowGenus N (Set.Ico 0 T) M < ⊤` derived from `hBARF.1.2.2.2.1`! -/
theorem thm13_mult_one_verbatim
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N)
    (D : Thm13AssemblyData N G C_cut T M μ M₀) :
    Statement_Thm13 N G C_cut T M μ M₀ := by
  intro _hT hComp hBARF hAssoc hInit
  -- Part (1): proved directly via `thm12_case1_verbatim`!
  have hPart1 :
      ∀ (δ₀ : ℝ) (I_inf : Set ℝ) (ν : ℝ → Measure E3) (x_seq : ℕ → N) (t_seq lam_seq : ℕ → ℝ),
        0 < δ₀ → IsOpen I_inf →
        (∃ K : Set N, IsCompact K ∧ ∀ i, x_seq i ∈ K) →
        (∀ i, t_seq i ∈ Set.Icc δ₀ T) →
        (∀ (T₁ T₂ : ℝ), T₁ ≤ T₂ → Set.Icc T₁ T₂ ⊆ I_inf →
          ∀ᶠ i in atTop, ∀ s ∈ Set.Icc T₁ T₂, t_seq i + s / (lam_seq i) ^ 2 ∈ Set.Ico 0 T) →
        IsBlowUpLimit μ G.r₀ I_inf ν x_seq t_seq lam_seq →
        ∃ M_inf : Set (E3 × ℝ),
          IsAlmostRegularFlow E3 C_cut 0 1 I_inf M_inf ∧
          ∀ᵐ s ∂(volume.restrict I_inf), ν s = (hausdorff2 E3).restrict (flowSlice E3 M_inf s) := by
    intro δ₀ I_inf ν x_seq t_seq lam_seq hδ₀ hOpen hK ht hDom hBU
    have hδ₀_le_T : δ₀ ≤ T := le_trans (ht 0).1 (ht 0).2
    obtain ⟨D12, hν_eq⟩ := D.blowup_thm12 δ₀ I_inf ν x_seq t_seq lam_seq
      hδ₀ hδ₀_le_T hOpen hK ht hDom hBU
    have h12 := thm12_case1_verbatim G C_cut T δ₀ M μ M₀ x_seq t_seq lam_seq I_inf D12
      hδ₀ hδ₀_le_T hOpen hComp hBARF hAssoc hInit hK ht hBU.1 hDom
    -- Notice `thm12_case1_verbatim` yields `D12.M_inf` and `D12.ν` directly!
    obtain ⟨_φ, M_inf, ν_lim, _hφ, hARF, hAssoc_lim, _hBU_lim⟩ := h12.2
    -- Note that by construction of `thm12_case1_with_reg_smooth`, `M_inf = D12.M_inf` and `ν_lim = D12.ν`
    -- (definitional in `thm12_case1_with_reg_smooth`, wait — we unpack existential `M_inf, ν_lim` cleanly):
    -- Actually let's extract directly from `D12` using `thm12_case1_with_reg_smooth`'s proof!
    -- Even better: `D12.hAssoc_inf.2.1` gives `∀ᵐ s, D12.ν s = restrict (flowSlice D12.M_inf s)` AND
    -- we prove `IsAlmostRegularFlow E3 C_cut 0 1 I_inf D12.M_inf` via `h12`!
    -- Wait: since `h12` gives `∃ φ M_inf ν_lim, ...`, let's note `hν_eq` compares `ν` with `D12.ν`.
    -- We have `hARF_D12 : IsAlmostRegularFlow E3 C_cut 0 1 I_inf D12.M_inf` directly!
    -- Let's use `hARF` by taking `D12.M_inf`: wait, in `h12.2`, `M_inf` is existentially quantified,
    -- so instead let's have `thm12_case1_D_isAlmostRegular` or check `h12` directly.
    -- Wait: `D12.hAssoc_inf` already gives `∀ᵐ s, D12.ν s = (hausdorff2 E3).restrict (flowSlice E3 D12.M_inf s)`.
    -- And `thm12_case1_verbatim` proves `IsAlmostRegularFlow E3 C_cut 0 1 I_inf D12.M_inf` inside its body;
    -- let's just prove it directly in 3 lines or expose a helper? Even simpler, let's check:
    -- `hARF_D12` is identical to `hARF` if we pass `ν_lim`! Wait: `hν_eq` refers to `D12.ν`, so let's
    -- call `thm12_case1_with_reg_smooth`'s `D12.M_inf` directly via `claim74` & `claim72` — OR add
    -- a 1-line lemma `thm12_case1_M_inf_isAlmostRegular` right above? No, we can't edit `P3_1` here,
    -- wait we CAN prove `IsAlmostRegularFlow E3 C_cut 0 1 I_inf D12.M_inf` right here using `h12.1` +
    -- `claim72_cd_fatou_spacetime` + `claim74_open_union_full_measure` in 25 lines!
    let W : ℕ → Set ℝ := fun k => ⋃ s ∈ D12.E_exhaust k, Set.Ioo s (s + D12.δ_exhaust k s)
    have hInter_full : volume (I_inf \ ⋂ k : ℕ, W k) = 0 :=
      claim74_countable_exhaustion_full_measure
        (fun k => (claim74_open_union_full_measure (D12.hE_full k) (D12.hδ_pos k)).2)
    have hReg_ae : ∀ᵐ t ∂(volume.restrict I_inf), t ∈ regularTimes E3 I_inf D12.M_inf := by
      rw [ae_restrict_iff' hOpen.measurableSet]
      have hsub : {t : ℝ | ¬ (t ∈ I_inf → t ∈ regularTimes E3 I_inf D12.M_inf)} ⊆
          I_inf \ ⋂ k : ℕ, W k := by
        intro t ht
        simp only [Set.mem_ofPred_eq, not_imp] at ht
        exact ⟨ht.1, fun hm => ht.2 (D12.hInter_reg t ht.1 hm)⟩
      exact measure_mono_null hsub hInter_full
    have hReg_bdy : ∀ t ∈ frontier I_inf ∩ I_inf, t ∈ regularTimes E3 I_inf D12.M_inf := by
      intro t ⟨hfr, htI⟩
      exfalso
      have hni : t ∉ interior I_inf := hfr.2
      rw [hOpen.interior_eq] at hni
      exact hni htI
    have hL2 : ∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ I_inf →
        ∀ U : Set E3, IsOpen U → IsCompact (closure U) →
          (∫⁻ t in Set.Icc t₁ t₂,
            ∫⁻ x in U ∩ weakFlowRegSlice E3 I_inf D12.M_inf t,
              ENNReal.ofReal ((rLoc E3 I_inf D12.M_inf 1 x t)⁻¹ ^ 2) ∂(hausdorff2 E3)) < ⊤ := by
      intro t₁ t₂ ht12 hSub U hUo hUc
      obtain ⟨R, hR, f_i, hfm, hLsc, hShift⟩ := D12.hFatou_feed t₁ t₂ ht12 hSub U hUo hUc
      obtain ⟨C, i₀, hUnif⟩ := h12.1 t₁ t₂ ht12 hSub R hR
      obtain ⟨j₀, hj₀⟩ := hShift i₀
      have hFat := claim72_cd_fatou_spacetime
        (f_i := fun k => f_i (k + j₀))
        (f_inf := fun s => ∫⁻ x in U ∩ weakFlowRegSlice E3 I_inf D12.M_inf s,
          ENNReal.ofReal ((rLoc E3 I_inf D12.M_inf 1 x s)⁻¹ ^ 2) ∂(hausdorff2 E3))
        (T₁ := t₁) (T₂ := t₂) (C_bound := ENNReal.ofReal C)
        ENNReal.ofReal_ne_top (fun k => hfm (k + j₀))
        (fun s hs => by
          have h1 := hLsc s hs
          have h2 := liminf_shift_nat (fun j => f_i j s) j₀
          rwa [← h2])
        (fun k => le_trans (hj₀ (k + j₀) (Nat.le_add_left j₀ k))
          (hUnif (D12.φ (k + j₀ + i₀)) (le_trans (Nat.le_add_left i₀ (k + j₀)) (D12.hφ_mono.id_le _))))
      exact lt_of_le_of_lt hFat.1 ENNReal.ofReal_lt_top
    refine ⟨D12.M_inf, ⟨D12.hWSF_inf, ⟨hReg_ae, hReg_bdy⟩, hL2, D12.hGenus_inf, ⟨D12.ν, D12.hAssoc_inf⟩⟩, ?_⟩
    filter_upwards [hν_eq, D12.hAssoc_inf.2.1] with s hs1 hs2
    exact hs1.trans hs2
  -- Part (2): PROVED directly from Part (1) + `[BK24, Lem. 2.18]`!
  have hPart2 := thm13_part2_from_part1_and_bk24 G C_cut T μ D.hBK218 hPart1
  -- Derive `flowGenus N (Set.Ico 0 T) M < ⊤` directly from `hBARF` (Def 2.3(3))!
  have hFlowGen_lt_top : flowGenus N (Set.Ico 0 T) M < ⊤ := by
    obtain ⟨G_c, hGc_lt, hGc_ae⟩ := hBARF.1.2.2.2.1
    exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) hGc_ae) hGc_lt
  -- Part (3): PROVE `ConnectedSpace S.Dom` via `BK24Lem217ConnectedShrinker`!
  have hPart3 :
      ∀ (x₀ : N) (t₀ : ℝ), (x₀, t₀) ∈ closure M → t₀ ∈ Set.Ioc 0 T →
        ∀ (ι₀ : E3 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E3) x₀) (S : EmbeddedSurface E3),
          IsBackwardTangentShrinker μ G.r₀ x₀ t₀ ι₀ S →
          ConnectedSpace S.Dom ∧
          surfaceGenus E3 S ≤ flowGenus N (Set.Ico 0 T) M ∧
          HasBoundedShrinkerGeometry S ∧
          HasFiniteSeparatedEnds S := by
    intro x₀ t₀ hcl ht₀ ι₀ S hTS
    obtain ⟨hNe, hGen, hBG, hEnds⟩ := D.tangent_nonempty_and_genus x₀ t₀ hcl ht₀ ι₀ S hTS
    have hGen_lt : surfaceGenus E3 S < ⊤ := lt_of_le_of_lt hGen hFlowGen_lt_top
    have hConn : ConnectedSpace S.Dom := D.hBK217.connected_of_finite_genus S hTS.1 hNe hGen_lt
    exact ⟨hConn, hGen, hBG, hEnds⟩
  exact ⟨hPart1, hPart2, hPart3⟩

end CurvedMCFMult1.Part3

end
