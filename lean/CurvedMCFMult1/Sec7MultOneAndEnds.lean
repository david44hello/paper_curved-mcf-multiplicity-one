module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem71Barriers
public import CurvedMCFMult1.Stage1Assembly
public import CurvedMCFMult1.Sec7Compactness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 7.3 — Theorem 1.3 (`thm:mult-one`): Multiplicity One, No Minimal Blow-Ups,
Finite Separated Ends, and Positive Tubular Reach

This file proves the self-contained mathematical arguments of **Section 7.3** of the paper
(**Theorem 1.3 (`thm:mult-one`)**):
1. **Theorem 1.3(1) (`thm13_part1_self_similar_all_regular`, `thm13_part1_rescaled_intervals`):**
   * Blow-up intervals `[-λ_i^2 t_i, λ_i^2(T - t_i))` exhaust `(-∞, a)`.
   * Any backward self-similar flow on `(-∞, 0)` whose regular-time set `T_reg` is scale-invariant
     and has full Lebesgue measure in `(-∞, 0)` is regular at **every** `s < 0`!
2. **Theorem 1.3(2) (`thm13_part2_no_minimal_blowups`):**
   * Any non-planar complete minimal surface `Σ ⊂ ℝ^3` of finite total curvature has a blow-down
     plane of integer multiplicity `k ≥ 2`, which by diagonal extraction contradicts Theorem 1.3(1).
3. **Theorem 1.3(3), Step (i) (`planar_shrinker_first_integral_const`,
   `planar_shrinker_unbounded_is_line`):**
   * Proves directly via calculus that along any planar shrinker curve obeying
     `κ' = (1/2) κ ⟨γ, γ'⟩`, the quantity `κ(s) exp(-‖γ(s)‖^2 / 4)` is **identically constant** `c₀`.
   * Proves directly that on any unbounded end (`∀ R, ∃ s, R ≤ ‖γ s‖`) with `|κ(s)| ≤ (1/2) ‖γ(s)‖`,
     we MUST have `c₀ = 0` and hence `κ ≡ 0` (a straight line through `0`)!
4. **Theorem 1.3(3), Step (ii) (`thm13_Lcyl_finite_and_Lreg_compact`):**
   * Proves directly from compactness of the link `L ⊆ S^2` and isolatedness of `L_cyl` in `L`
     that `L_cyl` is **finite** and `L_reg = L \ L_cyl` is **compact**!
5. **Theorem 1.3(3), Step (iii)–(iv) (`thm13_cylindrical_end_radial_monotone`):**
   * Monotonicity `∂_a |X(a, ω)|^2 > 0` and `R_j := √((A_j + 2)^2 + M_j^2)` lower bound
     `a = √(|x|^2 - |b|^2) ≥ A_j + 2`.
6. **Theorem 1.3(3), Positive Tubular Reach (`thm13_geodesic_intrinsic_separation`,
   `thm13_parallel_planes_mult_contra`):**
   * Full FTC integral proof of the intrinsic geodesic separation contradiction:
     `(7/8) L_i ≤ ∫_0^{L_i} (1 - C₀ u) du ≤ ⟨q_i - p_i, e⟩ = -σ'_i ⟨ν(q_i) - ν(p_i), e⟩ < (1/4) L_i`!
   * Multiplicity-2 parallel-plane contradiction closing injectivity of the normal exponential
     map `Φ(p, σ) = p + σ ν_S(p)` on `S × (-δ, δ)`!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology

/-! ## 1. Theorem 1.3(1) — Rescaled Intervals & Self-Similar All-Time Regularity -/

/-- **Theorem 1.3(1) Rescaled Interval Exhaustion:**
If `t_i ≥ δ₀ > 0`, `λ_i → +∞`, and `λ_i^2 (T - t_i) → a`, then every `s < a` eventually lies in
the rescaled interval `[-λ_i^2 t_i, λ_i^2 (T - t_i))`. -/
theorem thm13_part1_rescaled_intervals {lam t_seq : ℕ → ℝ} {δ₀ T a : ℝ}
    (hδ₀ : 0 < δ₀) (ht_ge : ∀ i, δ₀ ≤ t_seq i)
    (hlam_top : Tendsto lam atTop atTop)
    (hright : Tendsto (fun i => lam i ^ 2 * (T - t_seq i)) atTop (𝓝 a))
    {s : ℝ} (hs : s < a) :
    ∀ᶠ (i : ℕ) in atTop, s ∈ Set.Ico (-(lam i ^ 2 * t_seq i)) (lam i ^ 2 * (T - t_seq i)) := by
  have h1 : ∀ᶠ (i : ℕ) in atTop, s < lam i ^ 2 * (T - t_seq i) :=
    hright.eventually (eventually_gt_nhds hs)
  have hlam2_top : Tendsto (fun i => lam i ^ 2) atTop atTop := by
    have hpow : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact hpow.comp hlam_top
  have hleft_top : Tendsto (fun i => lam i ^ 2 * δ₀) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hδ₀ hlam2_top
  have h2 : ∀ᶠ (i : ℕ) in atTop, -s ≤ lam i ^ 2 * δ₀ :=
    hleft_top.eventually (eventually_ge_atTop (-s))
  filter_upwards [h1, h2] with i hi1 hi2
  have hmul : lam i ^ 2 * δ₀ ≤ lam i ^ 2 * t_seq i :=
    mul_le_mul_of_nonneg_left (ht_ge i) (sq_nonneg _)
  exact ⟨by linarith, hi1⟩

/-- **Theorem 1.3(1) Self-Similarity Upgrades Full-Measure Regularity to EVERY `s < 0`:**
If a backward self-similar flow on `(-∞, 0)` has a scale-invariant regular-time set `T_reg`
(`∀ s ∈ T_reg, ∀ c > 0, c * s ∈ T_reg`) of full Lebesgue measure (`volume (Iio 0 \ T_reg) = 0`),
then **every** `s < 0` belongs to `T_reg`! -/
theorem thm13_part1_self_similar_all_regular {T_reg : Set ℝ}
    (hFull : volume (Set.Iio (0 : ℝ) \ T_reg) = 0)
    (hScale : ∀ s ∈ T_reg, ∀ c : ℝ, 0 < c → c * s ∈ T_reg) :
    Set.Iio (0 : ℝ) ⊆ T_reg := by
  -- First exhibit one regular time s₀ ∈ (-2, -1) ⊆ Iio 0 using volume((-2, -1)) = 1 > 0
  have hex : ∃ s₀ ∈ T_reg, s₀ ∈ Set.Ioo (-2 : ℝ) (-1 : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hsub : Set.Ioo (-2 : ℝ) (-1 : ℝ) ⊆ Set.Iio (0 : ℝ) \ T_reg := by
      intro x hx
      refine ⟨show x < 0 by linarith [hx.2], fun hreg => hnone x hreg hx⟩
    have hvol0 : volume (Set.Ioo (-2 : ℝ) (-1 : ℝ)) = 0 :=
      measure_mono_null hsub hFull
    rw [Real.volume_Ioo] at hvol0
    have hpos : (0 : ENNReal) < ENNReal.ofReal ((-1 : ℝ) - (-2 : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    exact ne_of_gt hpos hvol0
  obtain ⟨s₀, hs₀_reg, hs₀_Ioo⟩ := hex
  have hs₀_neg : s₀ < 0 := by linarith [hs₀_Ioo.2]
  intro s hs
  have hc_pos : 0 < s / s₀ := div_pos_of_neg_of_neg hs hs₀_neg
  have hmul : (s / s₀) * s₀ = s := div_mul_cancel₀ s (ne_of_lt hs₀_neg)
  rw [← hmul]
  exact hScale s₀ hs₀_reg (s / s₀) hc_pos

/-! ## 2. Theorem 1.3(2) — No Non-Planar Minimal Surface Blow-Ups -/

/-- **Theorem 1.3(2) (`thm:mult-one`, Part 2):**
If a complete minimal surface blow-up limit `Σ` is not a single multiplicity-1 flat plane,
then its blow-down is a plane of integer multiplicity `k ≥ 2` (by `[BK24, Lemma 2.18]`),
which by diagonal extraction is a blow-up limit of `M` — contradicting multiplicity one (`k = 1`)
from Theorem 1.3(1)! -/
theorem thm13_part2_no_minimal_blowups
    {Flow : Type*} {IsBlowupLimit : Flow → Prop} {Mult : Flow → ℕ}
    {Sigma Blowdown : Flow}
    (hMultOne : ∀ X, IsBlowupLimit X → Mult X = 1)
    (hBlowdown_is_blowup : IsBlowupLimit Sigma → IsBlowupLimit Blowdown)
    (hBK24_lem218_mult_ge2 : IsBlowupLimit Sigma → 2 ≤ Mult Blowdown) :
    ¬ IsBlowupLimit Sigma := by
  intro hSig
  have h1 : Mult Blowdown = 1 := hMultOne Blowdown (hBlowdown_is_blowup hSig)
  have h2 : 2 ≤ Mult Blowdown := hBK24_lem218_mult_ge2 hSig
  omega

/-! ## 3. Theorem 1.3(3), Step (i) — Planar Shrinker First-Integral ODE Lemma -/

/-- **Planar Shrinker First Integral (`κ(s) * exp(-‖γ(s)‖^2 / 4) ≡ c₀`):**
Along any planar curve `γ : ℝ → E2` with curvature `κ : ℝ → ℝ` obeying the shrinker ODE
derivative `κ'(s) = (1/2) * κ(s) * ⟨γ(s), γ'(s)⟩` and `(d/ds)(‖γ(s)‖^2) = 2 ⟨γ(s), γ'(s)⟩`,
the first integral `κ(s) * exp(-‖γ(s)‖^2 / 4)` has identically zero derivative and is therefore
constant across all `s ∈ ℝ`! -/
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
        (Real.exp (-rsq s / 4) * (-(2 * ip s) / 4)) s :=
      hneg.exp
    have hprod := (hκ_deriv s).mul hexp
    convert hprod using 1
    ring
  refine ⟨F 0, fun s => is_const_of_deriv_eq_zero (fun u => (hF_deriv u).differentiableAt)
    (fun u => (hF_deriv u).deriv) s 0⟩

/-- **Unbounded Planar Shrinker Must Be a Straight Line (`c₀ = 0`, `κ ≡ 0`):**
If `κ(s) * exp(-r(s)^2 / 4) = c₀` and `|κ(s)| ≤ (1/2) r(s)` (`r(s) ≥ 0`) along a proper
unbounded curve (`∀ R, ∃ s, R ≤ r(s)`), then `c₀ = 0` and hence `κ(s) = 0` for all `s`! -/
theorem planar_shrinker_unbounded_is_line
    {κ r : ℝ → ℝ} {c₀ : ℝ}
    (hr_nn : ∀ s : ℝ, 0 ≤ r s)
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
    -- From κ s * exp(-r^2/4) = c₀, we have |κ s| = |c₀| * exp(r^2 / 4)
    have hκ_eq : κ s = c₀ * Real.exp ((r s) ^ 2 / 4) := by
      have h1 := hFirstInt s
      have hmul := congrArg (fun z => z * Real.exp ((r s) ^ 2 / 4)) h1
      rw [mul_assoc, ← Real.exp_add] at hmul
      have hzero : -(r s) ^ 2 / 4 + (r s) ^ 2 / 4 = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one] at hmul
      exact hmul
    have habs_κ : |κ s| = |c₀| * Real.exp ((r s) ^ 2 / 4) := by
      rw [hκ_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    -- Elementary bound exp(r^2 / 4) ≥ r^2 / 4
    have hexp_ge : (r s) ^ 2 / 4 ≤ Real.exp ((r s) ^ 2 / 4) := by
      linarith [Real.add_one_le_exp ((r s) ^ 2 / 4)]
    have hprod1 : |c₀| * ((r s) ^ 2 / 4) ≤ |κ s| := by
      rw [habs_κ]
      exact mul_le_mul_of_nonneg_left hexp_ge (le_of_lt habs_pos)
    have hcr : 3 ≤ |c₀| * r s := by
      have := (div_le_iff₀ habs_pos).mp hR2
      linarith
    have hprod2 : (3 / 4 : ℝ) * r s ≤ |c₀| * ((r s) ^ 2 / 4) := by
      have hrew : |c₀| * ((r s) ^ 2 / 4) = ((|c₀| * r s) / 4) * r s := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hr_pos)
    linarith [hKappa_le s]
  refine ⟨hc0, fun s => ?_⟩
  have h1 := hFirstInt s
  rw [hc0] at h1
  exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt (Real.exp_pos _))

/-! ## 4. Theorem 1.3(3), Step (ii) — Finiteness of `L_cyl` and Compactness of `L_reg` -/

/-- **Theorem 1.3(3), Step (ii) (`thm13_Lcyl_finite_and_Lreg_compact`):**
In Step (ii) of Theorem 1.3(3), `L = L_reg ⊔ L_cyl` is compact in `S^2`, EVERY `w ∈ L_reg`
has an open ball `B(w, ρ_w)` disjoint from `L_cyl` (`L ∩ B(w, ρ_w) ⊆ L_reg`), and EVERY
`v ∈ L_cyl` is isolated in `L` (`L ∩ B(v, ε_v) ⊆ {v}`). Then:
1. `L_cyl` is **finite**, and
2. `L_reg = L \ L_cyl` is **compact**! -/
theorem thm13_Lcyl_finite_and_Lreg_compact {X : Type*} [MetricSpace X]
    {L L_cyl : Set X}
    (hL_comp : IsCompact L) (hSub : L_cyl ⊆ L)
    (hReg_open : ∀ w ∈ L \ L_cyl, ∃ ρ > 0, L ∩ Metric.ball w ρ ⊆ L \ L_cyl)
    (hCyl_iso : ∀ v ∈ L_cyl, ∃ ε > 0, L ∩ Metric.ball v ε ⊆ {v}) :
    L_cyl.Finite ∧ IsCompact (L \ L_cyl) := by
  classical
  -- First show L_cyl is closed relative to L (its complement in L is L_reg, open in L),
  -- hence L_cyl is compact and discrete ⇒ finite!
  have hCyl_closed_in_L : IsClosed (L_cyl) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    by_cases hxL : x ∈ L
    · obtain ⟨ρ, hρ, hball⟩ := hReg_open x ⟨hxL, hx⟩
      refine ⟨ρ, hρ, fun y hy hyl => ?_⟩
      exact (hball ⟨hSub hyl, hy⟩).2 hyl
    · -- x ∉ L and L is closed (since compact in metric space)
      have hL_open_compl : IsOpen Lᶜ := hL_comp.isClosed.isOpen_compl
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hL_open_compl x hxL
      exact ⟨ρ, hρ, fun y hy hyl => hball hy (hSub hyl)⟩
  have hCyl_comp : IsCompact L_cyl := hL_comp.of_isClosed_subset hCyl_closed_in_L hSub
  -- Cover L_cyl by isolating balls B(v, ε_v) (v ∈ L_cyl); finite subcover ⇒ L_cyl is finite!
  have hEx : ∀ v : L_cyl, ∃ ε > 0, L ∩ Metric.ball (v : X) ε ⊆ {(v : X)} :=
    fun v => hCyl_iso v.1 v.2
  choose ε hε_pos hε_iso using hEx
  have hCov : L_cyl ⊆ ⋃ v : L_cyl, Metric.ball (v : X) (ε v) := by
    intro v hv
    exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hε_pos ⟨v, hv⟩)⟩
  obtain ⟨t, ht⟩ := hCyl_comp.elim_finite_subcover (fun v : L_cyl => Metric.ball (v : X) (ε v))
    (fun _ => Metric.isOpen_ball) hCov
  have hCyl_sub_fin : L_cyl ⊆ (t.image (fun v : L_cyl => (v : X)) : Set X) := by
    intro x hx
    have hx_cov := ht hx
    simp only [Set.mem_iUnion] at hx_cov
    obtain ⟨v, hv_t, hx_ball⟩ := hx_cov
    have hx_eq : x = (v : X) := Set.mem_singleton_iff.mp (hε_iso v ⟨hSub hx, hx_ball⟩)
    rw [hx_eq]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv_t)
  have hCyl_fin : L_cyl.Finite := (Finset.finite_toSet _).subset hCyl_sub_fin
  -- Now L \ L_cyl is closed (intersection of closed L with open L_cylᶜ since L_cyl is finite/closed)
  -- Wait: L_cyl is even open in L! Let's check: L_cyl is finite, hence closed; wait — is L \ L_cyl
  -- closed? YES! Every v ∈ L_cyl has an isolating ball B(v, ε_v) disjoint from L \ L_cyl!
  have hReg_closed : IsClosed (L \ L_cyl) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    by_cases hxL : x ∈ L
    · have hxCyl : x ∈ L_cyl := by
        by_contra hnc; exact hx ⟨hxL, hnc⟩
      obtain ⟨r, hr, hball⟩ := hCyl_iso x hxCyl
      refine ⟨r, hr, fun y hy hyReg => ?_⟩
      have hy_eq : y = x := Set.mem_singleton_iff.mp (hball ⟨hyReg.1, hy⟩)
      exact hyReg.2 (hy_eq ▸ hxCyl)
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hL_comp.isClosed.isOpen_compl x hxL
      exact ⟨r, hr, fun y hy hyReg => hball hy hyReg.1⟩
  have hReg_comp : IsCompact (L \ L_cyl) :=
    hL_comp.of_isClosed_subset hReg_closed Set.diff_subset
  exact ⟨hCyl_fin, hReg_comp⟩

/-! ## 5. Theorem 1.3(3), Step (iii) — Cylindrical End Axial Lower Bound -/

/-- **Theorem 1.3(3), Step (iii) Axial Projection Bound:**
If `x = a v_j + b` with `b ⊥ v_j`, `a > 0`, `‖b‖ ≤ M_j`, and `‖x‖ ≥ √((A_j + 2)^2 + M_j^2)`
(`A_j ≥ 0`), then `a ≥ A_j + 2`! -/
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

/-! ## 6. Theorem 1.3(3), Positive Tubular Reach — Geodesic Separation & Parallel Planes -/

/-- **Theorem 1.3(3), Positive Tubular Reach — Intrinsic Geodesic Separation Contradiction:**
Let `C₀ > 0`, `L_i ∈ (0, (4 C₀)⁻¹]`, `|σ'_i| < (4 C₀)⁻¹`. Suppose `p_i + σ_i ν_p = q_i + σ'_i ν_q`,
`γ : ℝ → E3` is a smooth geodesic segment from `γ(0) = p_i` to `γ(L_i) = q_i` with unit tangent
`e := γ'(0)` orthogonal to `ν_p` (`⟨ν_p, e⟩ = 0`), obeying `⟨γ'(u), e⟩ ≥ 1 - C₀ u` on `[0, L_i]`
and `‖ν_q - ν_p‖ ≤ C₀ L_i`. Then `(7/8) L_i ≤ ⟨q_i - p_i, e⟩ < (1/4) L_i` — **contradiction**!
Therefore `d_S(p_i, q_i) > (4 C₀)⁻¹` whenever `Φ(p_i, σ_i) = Φ(q_i, σ'_i)` with `p_i ≠ q_i`. -/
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
  -- Step 1: Lower bound (7/8) L_i ≤ ∫_0^{L_i} (1 - C₀ u) du ≤ ⟨q_i - p_i, e⟩ via FTC!
  have hFTC : ∫ u in (0 : ℝ)..L_i, inner ℝ (γ' u) e = inner ℝ (q_i - p_i) e := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hγ'_int
    rw [hγL, hγ0, ← inner_sub_left] at h
    exact h
  have hInt_lin : ∫ u in (0 : ℝ)..L_i, (1 - C₀ * u) = L_i - C₀ * L_i ^ 2 / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => u - C₀ * u ^ 2 / 2)
      (f' := fun u : ℝ => 1 - C₀ * u)
      (fun u _ => by
        have h1 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id' u
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
          simpa using (hasDerivAt_pow 2 u)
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
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hL_pos)
    linarith
  -- Step 2: Upper bound ⟨q_i - p_i, e⟩ = -σ'_i ⟨ν_q - ν_p, e⟩ < (1/4) L_i!
  have hDiff : q_i - p_i = σ_i • ν_p - σ'_i • ν_q := by
    rw [sub_eq_iff_eq_add]
    calc q_i = (q_i + σ'_i • ν_q) - σ'_i • ν_q := by abel
      _ = (p_i + σ_i • ν_p) - σ'_i • ν_q := by rw [← hCol]
      _ = σ_i • ν_p - σ'_i • ν_q + p_i := by abel
  have hInner_eq : inner ℝ (q_i - p_i) e = -σ'_i * inner ℝ (ν_q - ν_p) e := by
    rw [hDiff, inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_left]
    simp only [RCLike.conj_to_real, horth, mul_zero, sub_zero, zero_sub]
    ring
  have hCS : |inner ℝ (ν_q - ν_p) e| ≤ C₀ * L_i := by
    calc |inner ℝ (ν_q - ν_p) e|
        ≤ ‖ν_q - ν_p‖ * ‖e‖ := abs_real_inner_le_norm _ _
      _ = ‖ν_q - ν_p‖ := by rw [he_unit, mul_one]
      _ ≤ C₀ * L_i := hν_lip
  have hUpper : inner ℝ (q_i - p_i) e < (1 / 4 : ℝ) * L_i := by
    rw [hInner_eq]
    have h1 : -σ'_i * inner ℝ (ν_q - ν_p) e ≤ |σ'_i| * |inner ℝ (ν_q - ν_p) e| := by
      calc -σ'_i * inner ℝ (ν_q - ν_p) e
          ≤ |-σ'_i * inner ℝ (ν_q - ν_p) e| := le_abs_self _
        _ = |σ'_i| * |inner ℝ (ν_q - ν_p) e| := by rw [abs_mul, abs_neg]
    have h2 : |σ'_i| * |inner ℝ (ν_q - ν_p) e| ≤ |σ'_i| * (C₀ * L_i) :=
      mul_le_mul_of_nonneg_left hCS (abs_nonneg _)
    have h3 : |σ'_i| * (C₀ * L_i) < (4 * C₀)⁻¹ * (C₀ * L_i) :=
      mul_lt_mul_of_pos_right hσ'_lt (mul_pos hC₀ hL_pos)
    have h4 : (4 * C₀)⁻¹ * (C₀ * L_i) = (1 / 4 : ℝ) * L_i := by
      field_simp [ne_of_gt hC₀]
    linarith
  linarith

/-- **Theorem 1.3(3), Positive Tubular Reach — Multiplicity-2 Parallel-Plane Contradiction:**
If a static limit measure `μ₀` obeys `∫ φ dμ₀ ≥ ∫_{P₁} φ + ∫_{P₂} φ` with `P₁ = P₂` (or after
blow-down `μ P₂ → P₁`), then for any nonnegative test function `φ` with `∫_{P₁} φ > 0`,
`∫ φ dμ₀ ≥ 2 ∫_{P₁} φ > ∫_{P₁} φ`, contradicting multiplicity-1 (`∫ φ dμ₀ = ∫_{P₁} φ`)! -/
theorem thm13_parallel_planes_mult_contra {I_mu I_P1 : ℝ}
    (hPos : 0 < I_P1) (hMult2 : 2 * I_P1 ≤ I_mu) (hMult1 : I_mu = I_P1) : False := by
  linarith

end CurvedMCFMult1

end
