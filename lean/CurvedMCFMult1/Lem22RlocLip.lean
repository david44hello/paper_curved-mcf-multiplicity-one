module

public import CurvedMCFMult1.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Definition 2.1 & Lemma 2.2 — Capped Local Scale `r_loc` and Curved Spacetime Regularity

This file formalizes **Definition 2.1 (`def:rloc`)** and proves **Lemma 2.2 (`lem:rloc-lip`)**
of the paper:
1. Pointwise strict convexity eq. `(2.2)` (`hess_subball_lower`, `hess_subball_origin_lower`):
   on `M_* = B_g(x, r) ∩ M_{t''}` with `r ≤ r₀`, `K₀ r₀^2 ≤ 1/100`, and `|A_g| ≤ 10^{-2} r^{-1}`,
   the squared-distance functions `h(y) = (1/2) d_g(y, x')^2` (for `d_g(y, x') < 2 r`) and
   `h₀(y) = (1/2) d_g(y, x)^2` obey `Hess_{M_*} h(e, e) ≥ 0.96 > 0` and
   `Hess_{M_*} h₀(e, e) ≥ 0.98 > 0` directly from Hessian comparison `(2.1)`.
2. Exact capped local scale `rloc(x, t) := sSup {r ∈ (0, r₀] | Admissible ... r} ∈ [0, r₀]`.
3. **Lemma 2.2 (`lem:rloc-lip`)**:
   * Sub-cylinder monotonicity (`lem22_subcylinder`): `P_g(x', t', r') ⊆ P_g(x, t, rloc(x, t))`
     with `r' > 0` implies `rloc(x', t') ≥ r'`.
   * Spatial `1`-Lipschitzness (`lem22_lipschitz_space`): `|rloc(x, t) - rloc(x', t)| ≤ dist x x'`.
   * Joint parabolic regularity (`lem22_spacetime_lip`):
     `|rloc(x, t) - rloc(x', t')| ≤ dist x x' + √|t - t'|` and joint continuity on `N × I`.
   * Time `1`-Lipschitzness of `rloc^2` (`lem22_sq_lipschitz_time`):
     `|rloc(x, t)^2 - rloc(x, t')^2| ≤ |t - t'|`.
   * Exact linear parabolic rescaling (`lem22_parabolic_rescaling`).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open Real Set
open scoped RealInnerProductSpace

variable {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
  [Nonempty N] [ProperSpace N] [ConnectedSpace N] {G : BoundedGeomData N}

/-! ## 1. Equation `(2.2)` — Strict Intrinsic Convexity of Squared Geodesic Distance on Sub-Balls -/

/-- Intrinsic Hessian of `h(y) = (1/2) d_g(y, x')^2` on a smooth surface `M_* ⊂ (N^3, g)`:
`Hess_{M_*} h(e, e) = (1/2) Hess_g(r^2)(e, e) + ⟨r ∂_r, II_{M_*}(e, e)⟩_g`. -/
def intrinsicHessHalfDistSq (hess_r2_e ρ : ℝ) (radDir ii_ee : E3) : ℝ :=
  (1 / 2) * hess_r2_e + inner ℝ (ρ • radDir) ii_ee

/-- **Equation `(2.2)` (sub-ball center `x'`):** For `p ∈ B_g(x, r) ∩ M_{t''}` with `r ≤ r₀`,
`K₀ r₀^2 ≤ 1/100`, `ρ = d_g(p, x') < 2 r`, and `‖II(e, e)‖ ≤ |A_g| ≤ 10^{-2} r^{-1}`,
the intrinsic Hessian of `h(y) = (1/2) d_g(y, x')^2` obeys `Hess_{M_*} h(e, e) ≥ 0.96 > 0`. -/
theorem hess_subball_lower {K₀ r₀ r ρ hess_r2_e : ℝ}
    (hK₀ : 0 ≤ K₀) (hr0 : 0 < r) (hr_le : r ≤ r₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 2 * r)
    (hhess : 2 - K₀ * ρ ^ 2 ≤ hess_r2_e)
    (radDir ii_ee : E3) (hrad : ‖radDir‖ = 1)
    (hA : ‖ii_ee‖ ≤ (1 / 100) * r⁻¹) :
    (96 / 100 : ℝ) ≤ intrinsicHessHalfDistSq hess_r2_e ρ radDir ii_ee := by
  unfold intrinsicHessHalfDistSq
  have hKρ : K₀ * ρ ^ 2 ≤ 4 / 100 := by
    have hρ2 : ρ ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    have hr2 : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
    nlinarith
  have hcs : |inner ℝ (ρ • radDir) ii_ee| ≤ 2 / 100 := by
    calc |inner ℝ (ρ • radDir) ii_ee|
        ≤ ‖ρ • radDir‖ * ‖ii_ee‖ := abs_real_inner_le_norm _ _
      _ = ρ * ‖ii_ee‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ_nn, hrad, mul_one]
      _ ≤ (2 * r) * ((1 / 100) * r⁻¹) := by
          exact mul_le_mul (le_of_lt hρ_lt) hA (norm_nonneg _) (by positivity)
      _ = 2 / 100 := by field_simp [ne_of_gt hr0]
  have hinner_ge : -(2 / 100 : ℝ) ≤ inner ℝ (ρ • radDir) ii_ee := (abs_le.mp hcs).1
  linarith

/-- **Equation `(2.2)` (ambient ball center `x`):** For `ρ₀ = d_g(p, x) < r ≤ r₀`,
`Hess_{M_*} h₀(e, e) ≥ 0.98 > 0`. -/
theorem hess_subball_origin_lower {K₀ r₀ r ρ₀ hess_r2_e : ℝ}
    (hK₀ : 0 ≤ K₀) (hr0 : 0 < r) (hr_le : r ≤ r₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hρ_nn : 0 ≤ ρ₀) (hρ_lt : ρ₀ < r)
    (hhess : 2 - K₀ * ρ₀ ^ 2 ≤ hess_r2_e)
    (radDir ii_ee : E3) (hrad : ‖radDir‖ = 1)
    (hA : ‖ii_ee‖ ≤ (1 / 100) * r⁻¹) :
    (98 / 100 : ℝ) ≤ intrinsicHessHalfDistSq hess_r2_e ρ₀ radDir ii_ee := by
  unfold intrinsicHessHalfDistSq
  have hKρ : K₀ * ρ₀ ^ 2 ≤ 1 / 100 := by
    have hρ2 : ρ₀ ^ 2 ≤ r ^ 2 := by nlinarith
    have hr2 : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
    nlinarith
  have hcs : |inner ℝ (ρ₀ • radDir) ii_ee| ≤ 1 / 100 := by
    calc |inner ℝ (ρ₀ • radDir) ii_ee|
        ≤ ‖ρ₀ • radDir‖ * ‖ii_ee‖ := abs_real_inner_le_norm _ _
      _ = ρ₀ * ‖ii_ee‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ_nn, hrad, mul_one]
      _ ≤ r * ((1 / 100) * r⁻¹) := by
          exact mul_le_mul (le_of_lt hρ_lt) hA (norm_nonneg _) (by positivity)
      _ = 1 / 100 := by field_simp [ne_of_gt hr0]
  have hinner_ge : -(1 / 100 : ℝ) ≤ inner ℝ (ρ₀ • radDir) ii_ee := (abs_le.mp hcs).1
  linarith

/-! ## 2. Definition 2.1 — Capped Local Scale `r_loc` -/

/-- Local-scale regularity data on a flow `M ⊂ N × I` in `(N^3, g)`:
* `M_reg ⊆ M` is the regular part with second fundamental form norm `A_norm : N → ℝ → ℝ`;
* `subball_connected_of_convexity` records the Riemannian geodesic-convexity conclusion of
  eq. `(2.2)`: whenever `B_g(x, r) ∩ M_{t''}` (`0 < r ≤ r₀`) is smooth, connected, with
  `|A_g| ≤ 10^{-2} r^{-1}`, and `B_g(x', r'') ⊆ B_g(x, r)` (`0 < r''`), strict convexity
  `Hess_{M_*} h ≥ 0.96 > 0` and `Hess_{M_*} h₀ ≥ 0.98 > 0` (proved above) forces
  `B_g(x', r'') ∩ M_{t''}` to be connected. -/
structure LocalScaleFlowData (G : BoundedGeomData N) where
  I : Set ℝ
  M : Set (N × ℝ)
  M_reg : Set (N × ℝ)
  hM_sub : ∀ p ∈ M, p.2 ∈ I
  hReg_sub : M_reg ⊆ M
  A_norm : N → ℝ → ℝ
  hA_nonneg : ∀ (x : N) (t : ℝ), 0 ≤ A_norm x t
  /-- Riemannian sub-ball connectedness from strict convexity `Hess_{M_*} h ≥ 0.96 > 0`,
  `Hess_{M_*} h₀ ≥ 0.98 > 0` (proved in `hess_subball_lower` & `hess_subball_origin_lower`). -/
  subball_connected_of_convexity :
    ∀ (x x' : N) (t'' r r'' : ℝ),
      0 < r'' → r ≤ G.r₀ → dist x x' + r'' ≤ r → t'' ∈ I →
      (∀ y ∈ Metric.ball x r, (y, t'') ∈ M → (y, t'') ∈ M_reg) →
      (∀ y ∈ Metric.ball x r, (y, t'') ∈ M_reg → A_norm y t'' ≤ (1 / 100) * r⁻¹) →
      IsConnected ({y : N | (y, t'') ∈ M} ∩ Metric.ball x r) ∨
        ({y : N | (y, t'') ∈ M} ∩ Metric.ball x r = ∅) →
      IsConnected ({y : N | (y, t'') ∈ M} ∩ Metric.ball x' r'') ∨
        ({y : N | (y, t'') ∈ M} ∩ Metric.ball x' r'' = ∅)

namespace LocalScaleFlowData

/-- Time-slice `M_t = {y | (y, t) ∈ M}`. -/
def slice (F : LocalScaleFlowData G) (t : ℝ) : Set N :=
  {y : N | (y, t) ∈ F.M}

/-- **Definition 2.1 (`def:rloc`)** admissibility predicate for a radius `r ∈ (0, r₀]` at `(x, t)`:
1. `[t - r^2, t + r^2] ∩ I` is compact;
2. `P_g(x, t, r) ∩ M_sing = ∅` (every flow point in `P_g(x, t, r)` is regular);
3. `|A_g| ≤ 10^{-2} r^{-1}` on `P_g(x, t, r) ∩ M_reg`;
4. for every `t' ∈ [t - r^2, t + r^2] ∩ I`, `B_g(x, r) ∩ M_{t'}` is connected (possibly empty). -/
def IsAdmissible (F : LocalScaleFlowData G) (x : N) (t r : ℝ) : Prop :=
  0 < r ∧ r ≤ G.r₀ ∧
  IsCompact (Set.Icc (t - r ^ 2) (t + r ^ 2) ∩ F.I) ∧
  (∀ q ∈ parabolicCyl x t r, q ∈ F.M → q ∈ F.M_reg) ∧
  (∀ q ∈ parabolicCyl x t r, q ∈ F.M_reg → F.A_norm q.1 q.2 ≤ (1 / 100) * r⁻¹) ∧
  (∀ t' ∈ Set.Icc (t - r ^ 2) (t + r ^ 2) ∩ F.I,
    IsConnected (F.slice t' ∩ Metric.ball x r) ∨ F.slice t' ∩ Metric.ball x r = ∅)

/-- The set of admissible radii (plus `0`, so `sSup` is always `≥ 0` and defaults to `0` when
no positive radius is admissible). -/
def admissibleSet (F : LocalScaleFlowData G) (x : N) (t : ℝ) : Set ℝ :=
  {0} ∪ {r : ℝ | F.IsAdmissible x t r}

/-- **Capped local scale** `r_loc(x, t) ∈ [0, r₀]` (Definition 2.1). -/
def rloc (F : LocalScaleFlowData G) (x : N) (t : ℝ) : ℝ :=
  sSup (F.admissibleSet x t)

lemma admissibleSet_nonempty (F : LocalScaleFlowData G) (x : N) (t : ℝ) :
    (F.admissibleSet x t).Nonempty :=
  ⟨0, Or.inl rfl⟩

lemma admissibleSet_bddAbove (F : LocalScaleFlowData G) (x : N) (t : ℝ) :
    BddAbove (F.admissibleSet x t) := by
  refine ⟨G.r₀, fun r hr => ?_⟩
  rcases hr with rfl | h
  · exact le_of_lt G.hr₀_pos
  · exact h.2.1

theorem rloc_nonneg (F : LocalScaleFlowData G) (x : N) (t : ℝ) :
    0 ≤ F.rloc x t :=
  le_csSup (F.admissibleSet_bddAbove x t) (Or.inl rfl)

theorem rloc_le_r₀ (F : LocalScaleFlowData G) (x : N) (t : ℝ) :
    F.rloc x t ≤ G.r₀ :=
  csSup_le (F.admissibleSet_nonempty x t) fun r hr => by
    rcases hr with rfl | h
    · exact le_of_lt G.hr₀_pos
    · exact h.2.1

theorem le_rloc_of_isAdmissible (F : LocalScaleFlowData G) {x : N} {t r : ℝ}
    (h : F.IsAdmissible x t r) : r ≤ F.rloc x t :=
  le_csSup (F.admissibleSet_bddAbove x t) (Or.inr h)

/-! ## 3. Proof of Lemma 2.2 (`lem:rloc-lip`) -/

/-- Transfer admissibility from a larger parabolic cylinder `P_g(x, t, r)` to any contained
sub-cylinder `P_g(x', t', r'')` (`0 < r''`, `dist x x' + r'' ≤ r`, `|t - t'| + (r'')^2 ≤ r^2`). -/
private lemma isAdmissible_of_subcylinder (F : LocalScaleFlowData G)
    {x x' : N} {t t' r r'' : ℝ}
    (hAdm : F.IsAdmissible x t r)
    (hr''_pos : 0 < r'')
    (hsp : dist x x' + r'' ≤ r)
    (htm : |t - t'| + r'' ^ 2 ≤ r ^ 2) :
    F.IsAdmissible x' t' r'' := by
  rcases hAdm with ⟨hr_pos, hr_r₀, hComp, hReg, hA, hConn⟩
  have hr''_le_r : r'' ≤ r := by linarith [dist_nonneg (x := x) (y := x')]
  have hTime_sub : Set.Icc (t' - r'' ^ 2) (t' + r'' ^ 2) ⊆ Set.Icc (t - r ^ 2) (t + r ^ 2) := by
    intro s hs
    have habs := abs_le.mp (le_trans (le_add_of_nonneg_right (sq_nonneg r'')) htm)
    have h1 : t - t' ≤ r ^ 2 - r'' ^ 2 := by linarith [(abs_le.mp (by linarith : |t - t'| ≤ r ^ 2 - r'' ^ 2)).2]
    have h2 : -(r ^ 2 - r'' ^ 2) ≤ t - t' := by linarith [(abs_le.mp (by linarith : |t - t'| ≤ r ^ 2 - r'' ^ 2)).1]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hBall_sub : Metric.ball x' r'' ⊆ Metric.ball x r := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x ≤ dist y x' + dist x' x := dist_triangle y x' x
      _ = dist y x' + dist x x' := by rw [dist_comm x' x]
      _ < r'' + dist x x' := by linarith
      _ ≤ r := by linarith
  have hCyl_sub : parabolicCyl x' t' r'' ⊆ parabolicCyl x t r := by
    intro q hq
    exact ⟨hBall_sub hq.1, hTime_sub hq.2⟩
  refine ⟨hr''_pos, le_trans hr''_le_r hr_r₀, ?_, ?_, ?_, ?_⟩
  · -- Compactness of [t' - r''^2, t' + r''^2] ∩ I as a closed subset of compact [t - r^2, t + r^2] ∩ I
    have hEq : Set.Icc (t' - r'' ^ 2) (t' + r'' ^ 2) ∩ F.I =
        (Set.Icc (t - r ^ 2) (t + r ^ 2) ∩ F.I) ∩ Set.Icc (t' - r'' ^ 2) (t' + r'' ^ 2) := by
      ext s; constructor
      · intro ⟨hs1, hs2⟩; exact ⟨⟨hTime_sub hs1, hs2⟩, hs1⟩
      · intro ⟨⟨_, hs2⟩, hs1⟩; exact ⟨hs1, hs2⟩
    rw [hEq]
    exact hComp.inter_right isClosed_Icc
  · intro q hq hqM
    exact hReg q (hCyl_sub hq) hqM
  · intro q hq hqReg
    have h1 := hA q (hCyl_sub hq) hqReg
    have hinv : r⁻¹ ≤ r''⁻¹ := (inv_le_inv₀ hr_pos hr''_pos).mpr hr''_le_r
    nlinarith
  · intro t'' ht''
    have ht''_big : t'' ∈ Set.Icc (t - r ^ 2) (t + r ^ 2) ∩ F.I := ⟨hTime_sub ht''.1, ht''.2⟩
    exact F.subball_connected_of_convexity x x' t'' r r'' hr''_pos hr_r₀ hsp ht''.2
      (fun y hy hyM => hReg (y, t'') ⟨hy, ht''_big.1⟩ hyM)
      (fun y hy hyReg => hA (y, t'') ⟨hy, ht''_big.1⟩ hyReg)
      (hConn t'' ht''_big)

/-- **Lemma 2.2 (sub-cylinder monotonicity):** If `0 < r'`, `dist x x' + r' ≤ rloc(x, t)`, and
`|t - t'| + (r')^2 ≤ rloc(x, t)^2`, then `rloc(x', t') ≥ r'`. -/
theorem lem22_subcylinder (F : LocalScaleFlowData G)
    {x x' : N} {t t' r' : ℝ}
    (hr'_pos : 0 < r')
    (hsp : dist x x' + r' ≤ F.rloc x t)
    (htm : |t - t'| + r' ^ 2 ≤ (F.rloc x t) ^ 2) :
    r' ≤ F.rloc x' t' := by
  -- Suffices to show r'' ≤ rloc x' t' for every r'' ∈ (0, r')
  by_contra hlt
  push Not at hlt
  -- Pick r'' ∈ (max 0 (rloc x' t'), r')
  set m := max (0 : ℝ) (F.rloc x' t')
  have hm_lt : m < r' := max_lt hr'_pos hlt
  set r'' := (m + r') / 2 with hr''_def
  have hr''_pos : 0 < r'' := by
    have : 0 ≤ m := le_max_left _ _
    rw [hr''_def]; linarith
  have hr''_gt : F.rloc x' t' < r'' := by
    have : F.rloc x' t' ≤ m := le_max_right _ _
    rw [hr''_def]; linarith
  have hr''_lt : r'' < r' := by rw [hr''_def]; linarith
  -- Threshold strictly below rloc(x, t)
  set thresh := max (dist x x' + r'') (Real.sqrt (|t - t'| + r'' ^ 2))
  have hthresh_lt : thresh < F.rloc x t := by
    apply max_lt
    · linarith
    · have hsq : |t - t'| + r'' ^ 2 < (F.rloc x t) ^ 2 := by
        have : r'' ^ 2 < r' ^ 2 := by nlinarith
        linarith
      exact (Real.sqrt_lt' (by linarith [F.rloc_nonneg x t, dist_nonneg (x := x) (y := x')])).mpr hsq
  -- By definition of sSup, there exists an admissible r > thresh
  obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup (F.admissibleSet_nonempty x t) hthresh_lt
  have hthresh_pos : 0 < thresh := lt_of_lt_of_le (by linarith [dist_nonneg (x := x) (y := x')]) (le_max_left _ _)
  have hr_pos : 0 < r := lt_trans hthresh_pos hr_gt
  have hr_adm : F.IsAdmissible x t r := by
    rcases hr_mem with rfl | h
    · linarith
    · exact h
  have hsp_r : dist x x' + r'' ≤ r := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr_gt)
  have htm_r : |t - t'| + r'' ^ 2 ≤ r ^ 2 := by
    have h1 : Real.sqrt (|t - t'| + r'' ^ 2) < r := lt_of_le_of_lt (le_max_right _ _) hr_gt
    have h2 : 0 ≤ |t - t'| + r'' ^ 2 := by positivity
    have hsq := Real.sq_sqrt h2
    nlinarith [Real.sqrt_nonneg (|t - t'| + r'' ^ 2)]
  have hAdm' : F.IsAdmissible x' t' r'' := F.isAdmissible_of_subcylinder hr_adm hr''_pos hsp_r htm_r
  have hle := F.le_rloc_of_isAdmissible hAdm'
  linarith

/-- One-sided parabolic Lipschitz inequality for `rloc`:
`rloc(x, t) - rloc(x', t') ≤ dist x x' + √|t - t'|`. -/
private lemma lem22_spacetime_lip_one_side (F : LocalScaleFlowData G)
    (x x' : N) (t t' : ℝ) :
    F.rloc x t - F.rloc x' t' ≤ dist x x' + Real.sqrt |t - t'| := by
  by_cases h : dist x x' + Real.sqrt |t - t'| < F.rloc x t
  · set r' := F.rloc x t - dist x x' - Real.sqrt |t - t'|
    have hr'_pos : 0 < r' := by dsimp [r']; linarith
    have hsp : dist x x' + r' ≤ F.rloc x t := by
      dsimp [r']; linarith [Real.sqrt_nonneg |t - t'|]
    have htm : |t - t'| + r' ^ 2 ≤ (F.rloc x t) ^ 2 := by
      have hsum : r' + Real.sqrt |t - t'| ≤ F.rloc x t := by
        dsimp [r']; linarith [dist_nonneg (x := x) (y := x')]
      have hsq : |t - t'| + r' ^ 2 ≤ (r' + Real.sqrt |t - t'|) ^ 2 := by
        have hrt := Real.sq_sqrt (abs_nonneg (t - t'))
        nlinarith [Real.sqrt_nonneg |t - t'|]
      have hsq2 : (r' + Real.sqrt |t - t'|) ^ 2 ≤ (F.rloc x t) ^ 2 := by
        nlinarith [Real.sqrt_nonneg |t - t'|, F.rloc_nonneg x t]
      linarith
    have hge := F.lem22_subcylinder hr'_pos hsp htm
    dsimp [r'] at hge
    linarith
  · push Not at h
    linarith [F.rloc_nonneg x' t']

/-- **Lemma 2.2 (joint parabolic regularity):**
`|rloc(x, t) - rloc(x', t')| ≤ dist x x' + √|t - t'|`. -/
theorem lem22_spacetime_lip (F : LocalScaleFlowData G) (x x' : N) (t t' : ℝ) :
    |F.rloc x t - F.rloc x' t'| ≤ dist x x' + Real.sqrt |t - t'| := by
  rw [abs_le]
  constructor
  · have h := F.lem22_spacetime_lip_one_side x' x t' t
    rw [dist_comm x' x, abs_sub_comm t' t] at h
    linarith
  · exact F.lem22_spacetime_lip_one_side x x' t t'

/-- **Lemma 2.2 (spatial `1`-Lipschitzness):**
`|rloc(x, t) - rloc(x', t)| ≤ dist x x'`. -/
theorem lem22_lipschitz_space (F : LocalScaleFlowData G) (x x' : N) (t : ℝ) :
    |F.rloc x t - F.rloc x' t| ≤ dist x x' := by
  have h := F.lem22_spacetime_lip x x' t t
  simpa using h

/-- **Lemma 2.2 (time `1`-Lipschitzness of `rloc^2`):**
`|rloc(x, t)^2 - rloc(x, t')^2| ≤ |t - t'|`. -/
theorem lem22_sq_lipschitz_time (F : LocalScaleFlowData G) (x : N) (t t' : ℝ) :
    |(F.rloc x t) ^ 2 - (F.rloc x t') ^ 2| ≤ |t - t'| := by
  have hone : ∀ s s' : ℝ, (F.rloc x s) ^ 2 - (F.rloc x s') ^ 2 ≤ |s - s'| := by
    intro s s'
    by_cases h : |s - s'| < (F.rloc x s) ^ 2
    · set r' := Real.sqrt ((F.rloc x s) ^ 2 - |s - s'|)
      have hr'_pos : 0 < r' := Real.sqrt_pos.mpr (by linarith)
      have hr'_sq : r' ^ 2 = (F.rloc x s) ^ 2 - |s - s'| := Real.sq_sqrt (by linarith)
      have hsp : dist x x + r' ≤ F.rloc x s := by
        rw [dist_self, zero_add]
        have : r' ^ 2 ≤ (F.rloc x s) ^ 2 := by linarith [abs_nonneg (s - s')]
        nlinarith [F.rloc_nonneg x s]
      have htm : |s - s'| + r' ^ 2 ≤ (F.rloc x s) ^ 2 := by linarith
      have hge := F.lem22_subcylinder hr'_pos hsp htm
      have hsq : r' ^ 2 ≤ (F.rloc x s') ^ 2 := by nlinarith [F.rloc_nonneg x s']
      linarith
    · push Not at h
      nlinarith [sq_nonneg (F.rloc x s')]
  rw [abs_le]
  constructor
  · have h := hone t' t; rw [abs_sub_comm] at h; linarith
  · exact hone t t'

/-- **Lemma 2.2 (joint spacetime continuity of `rloc`):** `(x, t) ↦ rloc(x, t)` is continuous
on `N × ℝ`. -/
theorem lem22_continuous (F : LocalScaleFlowData G) :
    Continuous (fun p : N × ℝ => F.rloc p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨min (ε / 2) ((ε / 2) ^ 2), lt_min (by linarith) (by positivity), ?_⟩
  intro q hq
  rw [Prod.dist_eq, max_lt_iff] at hq
  have h1 : dist q.1 p.1 < ε / 2 := lt_of_lt_of_le hq.1 (min_le_left _ _)
  have h2 : |q.2 - p.2| < (ε / 2) ^ 2 := by
    have := lt_of_lt_of_le hq.2 (min_le_right _ _)
    simpa [Real.dist_eq] using this
  have hrt : Real.sqrt |q.2 - p.2| < ε / 2 := (Real.sqrt_lt' (by linarith)).mpr h2
  rw [Real.dist_eq]
  calc |F.rloc q.1 q.2 - F.rloc p.1 p.2|
      ≤ dist q.1 p.1 + Real.sqrt |q.2 - p.2| := F.lem22_spacetime_lip q.1 p.1 q.2 p.2
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- **Definition 2.1 (linear parabolic rescaling):** If admissible radii scale linearly by `λ > 0`
(`IsAdmissible^λ (x, λ^2 t) (λ r) ↔ IsAdmissible (x, t) r`), then `rloc^λ (x, λ^2 t) = λ rloc(x, t)`. -/
theorem lem22_parabolic_rescaling {Adm Adm_scaled : ℝ → Prop}
    {lam : ℝ} (hlam : 0 < lam)
    (hAdm_bdd : BddAbove ({0} ∪ {r : ℝ | Adm r}))
    (hScaled_bdd : BddAbove ({0} ∪ {r : ℝ | Adm_scaled r}))
    (hEquiv : ∀ r : ℝ, Adm_scaled (lam * r) ↔ Adm r)
    (_hPos : ∀ r : ℝ, Adm_scaled r → 0 < r) :
    sSup ({0} ∪ {r : ℝ | Adm_scaled r}) = lam * sSup ({0} ∪ {r : ℝ | Adm r}) := by
  have hne1 : ({0} ∪ {r : ℝ | Adm r}).Nonempty := ⟨0, Or.inl rfl⟩
  have hne2 : ({0} ∪ {r : ℝ | Adm_scaled r}).Nonempty := ⟨0, Or.inl rfl⟩
  apply le_antisymm
  · apply csSup_le hne2
    intro r hr
    rcases hr with rfl | h
    · exact mul_nonneg (le_of_lt hlam) (le_csSup hAdm_bdd (Or.inl rfl))
    · have hdiv : Adm (r / lam) := (hEquiv (r / lam)).mp (by rwa [mul_div_cancel₀ _ (ne_of_gt hlam)])
      have hle : r / lam ≤ sSup ({0} ∪ {r : ℝ | Adm r}) := le_csSup hAdm_bdd (Or.inr hdiv)
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hlam)
      rwa [mul_div_cancel₀ _ (ne_of_gt hlam)] at hmul
  · rw [← le_div_iff₀' hlam]
    apply csSup_le hne1
    intro r hr
    rcases hr with rfl | h
    · exact div_nonneg (le_csSup hScaled_bdd (Or.inl rfl)) (le_of_lt hlam)
    · have hsc : Adm_scaled (lam * r) := (hEquiv r).mpr h
      have hle : lam * r ≤ sSup ({0} ∪ {r : ℝ | Adm_scaled r}) := le_csSup hScaled_bdd (Or.inr hsc)
      exact (le_div_iff₀' hlam).mpr (by linarith)

end LocalScaleFlowData

end CurvedMCFMult1

end
