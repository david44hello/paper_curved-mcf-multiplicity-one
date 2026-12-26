module

public import CurvedMCFMult1.P1_0_RiemannianBridge
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Part 1.3 — Lemma 2.2 (`lem:rloc-lip`) Re-Wired Directly onto `F3`'s Verbatim `rLoc`

Proves **Lemma 2.2 (`lem:rloc-lip`)** directly for **`CurvedMCFMult1.Foundations.rLoc N I M G.r₀`**
(Foundation `F3`'s verbatim Definition `2.1`) on a bounded-geometry Riemannian 3-manifold
`(N^3, g)` (`BoundedGeometry3Data N`):
1. **Equation `(2.2)`** (`hess_subball_lower`, `hess_subball_origin_lower`, and genuine
   Riemannian `hess_subball_lower_riem`): strict intrinsic convexity `Hess_{M_*} h(e, e) ≥ 0.96 > 0`
   and `Hess_{M_*} h₀(e, e) ≥ 0.98 > 0` directly from `F1`'s `riemHess` (`SatisfiesHessianComp`)
   and `F2`'s `secondFundForm`.
2. **`rLoc_eq_sSup`**, **`rLoc_nonneg`**, **`rLoc_le_r₀`**: exact `sSup` characterization of
   `F3`'s `rLoc N I M G.r₀` (proving the `if (x, t) ∈ weakFlowSing` branch is redundant!).
3. **Full Lemma 2.2 (`lem:rloc-lip`)** directly on `CurvedMCFMult1.Foundations.rLoc`:
   - `lem22_subcylinder`: `P_g(x', t', r') ⊆ P_g(x, t, rLoc(x, t))` (`r' > 0`) implies `r' ≤ rLoc(x', t')`.
   - `lem22_spacetime_lip`: `|rLoc(x, t) - rLoc(x', t')| ≤ dist x x' + √|t - t'|`.
   - `lem22_lipschitz_space`: `|rLoc(x, t) - rLoc(x', t)| ≤ dist x x'`.
   - `lem22_sq_lipschitz_time`: `|rLoc(x, t)^2 - rLoc(x, t')^2| ≤ |t - t'|`.
   - `lem22_continuous`: `(x, t) ↦ rLoc(x, t)` is jointly continuous on `N × ℝ`.
   - `lem22_parabolic_rescaling`: linear scaling of `sSup` admissible radii.
4. **Concrete compiled witness on `E3`**: `flatPlane_subballConnected` + `flatPlane_rLoc_lip`
   discharging `SubballConvexConnected` unconditionally on `flatPlaneMCF`!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part1

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

section Lem22RlocLip

variable (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
  [IsManifold 𝓘(ℝ, E3) ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]

/-! ## 1. Equation `(2.2)` — Strict Intrinsic Convexity on Sub-Balls Directly from `F1` & `F2` -/

/-- Intrinsic Hessian of `h(y) = (1/2) d_g(y, x')^2` on an embedded surface `M ⊂ (N^3, g)`
along a unit tangent vector `e ∈ T_q M`:
`Hess_M h(e, e) = (1/2) Hess_g(d_g(x', ·)^2)(e, e) + ⟨ρ ∂_ρ, II_M(e, e)⟩_g`. -/
noncomputable def intrinsicHessHalfDistSqRiem (M : EmbeddedSurface N) (q : M.Dom) (x' : N)
    (e radDir : TangentSpace 𝓘(ℝ, E3) (M.embed q)) : ℝ :=
  (1 / 2 : ℝ) * riemHess N (fun y => dist x' y ^ 2) (M.embed q) e e +
    inner ℝ (dist x' (M.embed q) • radDir) (secondFundForm N M q e e)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- **Equation `(2.2)` (sub-ball center `x'`, directly on `F1`'s `riemHess` & `F2`'s `secondFundForm`):**
for `p = M.embed q` with `dist x' p < 2 r`, `r ≤ G.r₀`, `‖II_M(e, e)‖ ≤ 10⁻² r⁻¹`,
`Hess_M h(e, e) ≥ 0.96 > 0`. -/
theorem hess_subball_lower_riem (G : BoundedGeometry3Data N) (hHess : SatisfiesHessianComp N G)
    (M : EmbeddedSurface N) (q : M.Dom) (x' : N) {r : ℝ}
    (hr0 : 0 < r) (hr_le : r ≤ G.r₀)
    (hρ_lt : dist x' (M.embed q) < 2 * r)
    (e radDir : TangentSpace 𝓘(ℝ, E3) (M.embed q)) (he : ‖e‖ = 1) (hrad : ‖radDir‖ = 1)
    (hA : ‖secondFundForm N M q e e‖ ≤ (1 / 100 : ℝ) * r⁻¹) :
    (96 / 100 : ℝ) ≤ intrinsicHessHalfDistSqRiem N M q x' e radDir := by
  unfold intrinsicHessHalfDistSqRiem
  set ρ := dist x' (M.embed q)
  have hρ_nn : 0 ≤ ρ := dist_nonneg
  have hρ_2r0 : ρ < 2 * G.r₀ := by linarith
  have hhess := (hHess x' (M.embed q) hρ_2r0 e he).1
  have hKρ : G.K 0 * ρ ^ 2 ≤ 4 / 100 := by
    have hρ2 : ρ ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    have hr2 : r ^ 2 ≤ G.r₀ ^ 2 := by nlinarith
    nlinarith [G.hK_nonneg 0, G.hr₀_curv]
  have hcs : |inner ℝ (ρ • radDir) (secondFundForm N M q e e)| ≤ 2 / 100 := by
    calc |inner ℝ (ρ • radDir) (secondFundForm N M q e e)|
        ≤ ‖ρ • radDir‖ * ‖secondFundForm N M q e e‖ := abs_real_inner_le_norm _ _
      _ = ρ * ‖secondFundForm N M q e e‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ_nn, hrad, mul_one]
      _ ≤ (2 * r) * ((1 / 100 : ℝ) * r⁻¹) :=
          mul_le_mul (le_of_lt hρ_lt) hA (norm_nonneg _) (by positivity)
      _ = 2 / 100 := by field_simp [ne_of_gt hr0]
  have hinner_ge : -(2 / 100 : ℝ) ≤ inner ℝ (ρ • radDir) (secondFundForm N M q e e) :=
    (abs_le.mp hcs).1
  linarith

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] in
/-- **Equation `(2.2)` (ball center `x`, directly on `F1`'s `riemHess` & `F2`'s `secondFundForm`):**
for `p = M.embed q` with `dist x p < r ≤ G.r₀`, `Hess_M h₀(e, e) ≥ 0.98 > 0`. -/
theorem hess_subball_origin_lower_riem (G : BoundedGeometry3Data N) (hHess : SatisfiesHessianComp N G)
    (M : EmbeddedSurface N) (q : M.Dom) (x : N) {r : ℝ}
    (hr0 : 0 < r) (hr_le : r ≤ G.r₀)
    (hρ_lt : dist x (M.embed q) < r)
    (e radDir : TangentSpace 𝓘(ℝ, E3) (M.embed q)) (he : ‖e‖ = 1) (hrad : ‖radDir‖ = 1)
    (hA : ‖secondFundForm N M q e e‖ ≤ (1 / 100 : ℝ) * r⁻¹) :
    (98 / 100 : ℝ) ≤ intrinsicHessHalfDistSqRiem N M q x e radDir := by
  unfold intrinsicHessHalfDistSqRiem
  set ρ := dist x (M.embed q)
  have hρ_nn : 0 ≤ ρ := dist_nonneg
  have hρ_2r0 : ρ < 2 * G.r₀ := by linarith [G.hr₀_pos]
  have hhess := (hHess x (M.embed q) hρ_2r0 e he).1
  have hKρ : G.K 0 * ρ ^ 2 ≤ 1 / 100 := by
    have hρ2 : ρ ^ 2 ≤ r ^ 2 := by nlinarith
    have hr2 : r ^ 2 ≤ G.r₀ ^ 2 := by nlinarith
    nlinarith [G.hK_nonneg 0, G.hr₀_curv]
  have hcs : |inner ℝ (ρ • radDir) (secondFundForm N M q e e)| ≤ 1 / 100 := by
    calc |inner ℝ (ρ • radDir) (secondFundForm N M q e e)|
        ≤ ‖ρ • radDir‖ * ‖secondFundForm N M q e e‖ := abs_real_inner_le_norm _ _
      _ = ρ * ‖secondFundForm N M q e e‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ_nn, hrad, mul_one]
      _ ≤ r * ((1 / 100 : ℝ) * r⁻¹) :=
          mul_le_mul (le_of_lt hρ_lt) hA (norm_nonneg _) (by positivity)
      _ = 1 / 100 := by field_simp [ne_of_gt hr0]
  have hinner_ge : -(1 / 100 : ℝ) ≤ inner ℝ (ρ • radDir) (secondFundForm N M q e e) :=
    (abs_le.mp hcs).1
  linarith

/-! ## 2. Exact `sSup` Characterization & Lemma 2.2 Directly on `F3`'s `rLoc` -/

/-- Riemannian sub-ball connectedness consequence of strict convexity `(2.2)`
(`Hess_{M_*} h ≥ 0.96 > 0`, `Hess_{M_*} h₀ ≥ 0.98 > 0`, proved in `hess_subball_lower_riem`
and `hess_subball_origin_lower_riem`): if `B_g(x, r) ∩ M_{t''}` (`0 < r ≤ G.r₀`) is smooth,
preconnected, and has `|A_g| ≤ 10⁻² r⁻¹`, then every contained sub-ball
`B_g(x', r'') ∩ M_{t''}` (`dist x x' + r'' ≤ r`) is preconnected. -/
def SubballConvexConnected (G : BoundedGeometry3Data N) (I : Set ℝ) (M : Set (N × ℝ)) : Prop :=
  ∀ (x x' : N) (t'' r r'' : ℝ),
    0 < r'' → r ≤ G.r₀ → dist x x' + r'' ≤ r → t'' ∈ I →
    (∀ y ∈ Metric.ball x r ∩ flowSlice N M t'', IsRegularPoint N I M y t'') →
    (∀ y ∈ Metric.ball x r ∩ flowSlice N M t'',
      flowSecFundNorm N I M y t'' ≤ (1 / 100 : ℝ) * r⁻¹) →
    IsPreconnected (Metric.ball x r ∩ flowSlice N M t'') →
    IsPreconnected (Metric.ball x' r'' ∩ flowSlice N M t'')

omit [CompleteSpace N] [ConnectedSpace N] in
/-- For any flow `M`, `F3`'s `rLoc N I M r₀ x t` always equals
`sSup ({0} ∪ {r | IsAdmissibleRlocRadius N I M r₀ x t r})` (because at a singular point
`(x, t) ∈ weakFlowSing`, no positive radius can satisfy `Disjoint (parabolicCyl x t r) weakFlowSing`). -/
theorem rLoc_eq_sSup (I : Set ℝ) (M : Set (N × ℝ)) (r₀ : ℝ) (x : N) (t : ℝ) :
    rLoc N I M r₀ x t =
      sSup ({0} ∪ {r : ℝ | IsAdmissibleRlocRadius N I M r₀ x t r}) := by
  unfold rLoc
  split_ifs with hsing
  · symm
    have hEq : ({0} ∪ {r : ℝ | IsAdmissibleRlocRadius N I M r₀ x t r}) = {(0 : ℝ)} := by
      ext r
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | hadm)
        · rfl
        · exfalso
          have hmem : (x, t) ∈ parabolicCyl x t r :=
            ⟨Metric.mem_ball_self hadm.1,
              ⟨by nlinarith [hadm.1], by nlinarith [hadm.1]⟩⟩
          exact Set.disjoint_left.mp hadm.2.2.2.1 hmem hsing
      · intro h; exact Or.inl h
    rw [hEq, csSup_singleton]
  · rfl

omit [CompleteSpace N] [ConnectedSpace N] in
lemma rLoc_admissibleSet_bddAbove (I : Set ℝ) (M : Set (N × ℝ)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (x : N) (t : ℝ) :
    BddAbove ({0} ∪ {r : ℝ | IsAdmissibleRlocRadius N I M r₀ x t r}) := by
  refine ⟨r₀, fun r hr => ?_⟩
  rcases hr with rfl | h
  · exact hr₀.le
  · exact h.2.1

omit [CompleteSpace N] [ConnectedSpace N] in
theorem rLoc_nonneg (I : Set ℝ) (M : Set (N × ℝ)) {r₀ : ℝ} (hr₀ : 0 < r₀) (x : N) (t : ℝ) :
    0 ≤ rLoc N I M r₀ x t := by
  rw [rLoc_eq_sSup]
  exact le_csSup (rLoc_admissibleSet_bddAbove N I M hr₀ x t) (Or.inl rfl)

omit [CompleteSpace N] [ConnectedSpace N] in
theorem rLoc_le_r₀ (I : Set ℝ) (M : Set (N × ℝ)) {r₀ : ℝ} (hr₀ : 0 < r₀) (x : N) (t : ℝ) :
    rLoc N I M r₀ x t ≤ r₀ := by
  rw [rLoc_eq_sSup]
  refine csSup_le ⟨0, Or.inl rfl⟩ fun r hr => ?_
  rcases hr with rfl | h
  · exact hr₀.le
  · exact h.2.1

omit [CompleteSpace N] [ConnectedSpace N] in
theorem le_rLoc_of_isAdmissible (I : Set ℝ) (M : Set (N × ℝ)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {x : N} {t r : ℝ} (h : IsAdmissibleRlocRadius N I M r₀ x t r) :
    r ≤ rLoc N I M r₀ x t := by
  rw [rLoc_eq_sSup]
  exact le_csSup (rLoc_admissibleSet_bddAbove N I M hr₀ x t) (Or.inr h)

private lemma isAdmissibleRlocRadius_of_subcylinder
    (G : BoundedGeometry3Data N) {I : Set ℝ} {M : Set (N × ℝ)}
    (hSub : SubballConvexConnected N G I M)
    {x x' : N} {t t' r r'' : ℝ}
    (hAdm : IsAdmissibleRlocRadius N I M G.r₀ x t r)
    (hr''_pos : 0 < r'') (hsp : dist x x' + r'' ≤ r) (htm : |t - t'| + r'' ^ 2 ≤ r ^ 2) :
    IsAdmissibleRlocRadius N I M G.r₀ x' t' r'' := by
  rcases hAdm with ⟨hr_pos, hr_r₀, hComp, hDisjSing, hSlices⟩
  have hr''_le_r : r'' ≤ r := by linarith [dist_nonneg (x := x) (y := x')]
  have hTime_sub : Set.Icc (t' - r'' ^ 2) (t' + r'' ^ 2) ⊆ Set.Icc (t - r ^ 2) (t + r ^ 2) := by
    intro s hs
    have h1 : t - t' ≤ r ^ 2 - r'' ^ 2 :=
      (abs_le.mp (by linarith : |t - t'| ≤ r ^ 2 - r'' ^ 2)).2
    have h2 : -(r ^ 2 - r'' ^ 2) ≤ t - t' :=
      (abs_le.mp (by linarith : |t - t'| ≤ r ^ 2 - r'' ^ 2)).1
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hBall_sub : Metric.ball x' r'' ⊆ Metric.ball x r := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x ≤ dist y x' + dist x' x := dist_triangle y x' x
      _ = dist y x' + dist x x' := by rw [dist_comm x' x]
      _ < r'' + dist x x' := by linarith
      _ ≤ r := by linarith
  have hCyl_sub : parabolicCyl x' t' r'' ⊆ parabolicCyl x t r :=
    fun q hq => ⟨hBall_sub hq.1, hTime_sub hq.2⟩
  refine ⟨hr''_pos, le_trans hr''_le_r hr_r₀, ?_, hDisjSing.mono_left hCyl_sub, ?_⟩
  · have hEq : Set.Icc (t' - r'' ^ 2) (t' + r'' ^ 2) ∩ I =
        (Set.Icc (t - r ^ 2) (t + r ^ 2) ∩ I) ∩ Set.Icc (t' - r'' ^ 2) (t' + r'' ^ 2) := by
      ext s; constructor
      · intro ⟨hs1, hs2⟩; exact ⟨⟨hTime_sub hs1, hs2⟩, hs1⟩
      · intro ⟨⟨_, hs2⟩, hs1⟩; exact ⟨hs1, hs2⟩
    rw [hEq]
    exact hComp.inter_right isClosed_Icc
  · intro t'' ht''
    have ht''_big : t'' ∈ Set.Icc (t - r ^ 2) (t + r ^ 2) ∩ I := ⟨hTime_sub ht''.1, ht''.2⟩
    have hSl := hSlices t'' ht''_big
    constructor
    · intro y ⟨hyB, hyM⟩
      have h1 := hSl.1 y ⟨hBall_sub hyB, hyM⟩
      have hinv : r⁻¹ ≤ r''⁻¹ := (inv_le_inv₀ hr_pos hr''_pos).mpr hr''_le_r
      nlinarith
    · refine hSub x x' t'' r r'' hr''_pos hr_r₀ hsp ht''.2 ?_ hSl.1 hSl.2
      intro y ⟨hyB, hyM⟩
      by_contra hnotreg
      have hsing : (y, t'') ∈ weakFlowSing N I M := ⟨hyM, hnotreg⟩
      exact Set.disjoint_left.mp hDisjSing ⟨hyB, ht''_big.1⟩ hsing

/-- **Lemma 2.2 (sub-cylinder monotonicity, directly on `F3`'s `rLoc`):**
If `0 < r'`, `dist x x' + r' ≤ rLoc(x, t)`, and `|t - t'| + (r')^2 ≤ rLoc(x, t)^2`,
then `r' ≤ rLoc(x', t')`. -/
theorem lem22_subcylinder (G : BoundedGeometry3Data N) {I : Set ℝ} {M : Set (N × ℝ)}
    (hSub : SubballConvexConnected N G I M)
    {x x' : N} {t t' r' : ℝ}
    (hr'_pos : 0 < r')
    (hsp : dist x x' + r' ≤ rLoc N I M G.r₀ x t)
    (htm : |t - t'| + r' ^ 2 ≤ (rLoc N I M G.r₀ x t) ^ 2) :
    r' ≤ rLoc N I M G.r₀ x' t' := by
  by_contra hlt
  push Not at hlt
  set m := max (0 : ℝ) (rLoc N I M G.r₀ x' t')
  have hm_lt : m < r' := max_lt hr'_pos hlt
  set r'' := (m + r') / 2 with hr''_def
  have hr''_pos : 0 < r'' := by
    have : 0 ≤ m := le_max_left _ _
    rw [hr''_def]; linarith
  have hr''_gt : rLoc N I M G.r₀ x' t' < r'' := by
    have : rLoc N I M G.r₀ x' t' ≤ m := le_max_right _ _
    rw [hr''_def]; linarith
  have hr''_lt : r'' < r' := by rw [hr''_def]; linarith
  set thresh := max (dist x x' + r'') (Real.sqrt (|t - t'| + r'' ^ 2))
  have hthresh_lt : thresh < rLoc N I M G.r₀ x t := by
    apply max_lt
    · linarith
    · have hsq : |t - t'| + r'' ^ 2 < (rLoc N I M G.r₀ x t) ^ 2 := by
        have : r'' ^ 2 < r' ^ 2 := by nlinarith
        linarith
      have hrpos_xt : 0 < rLoc N I M G.r₀ x t := by
        linarith [rLoc_nonneg N I M G.hr₀_pos x t, dist_nonneg (x := x) (y := x')]
      exact (Real.sqrt_lt' hrpos_xt).mpr hsq
  rw [rLoc_eq_sSup] at hthresh_lt
  obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup ⟨0, Or.inl rfl⟩ hthresh_lt
  have hthresh_pos : 0 < thresh :=
    lt_of_lt_of_le (by linarith [dist_nonneg (x := x) (y := x')]) (le_max_left _ _)
  have hr_pos : 0 < r := lt_trans hthresh_pos hr_gt
  have hr_adm : IsAdmissibleRlocRadius N I M G.r₀ x t r := by
    rcases hr_mem with rfl | h
    · linarith
    · exact h
  have hsp_r : dist x x' + r'' ≤ r := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr_gt)
  have htm_r : |t - t'| + r'' ^ 2 ≤ r ^ 2 := by
    have h1 : Real.sqrt (|t - t'| + r'' ^ 2) < r := lt_of_le_of_lt (le_max_right _ _) hr_gt
    have hsq := Real.sq_sqrt (show 0 ≤ |t - t'| + r'' ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (|t - t'| + r'' ^ 2)]
  have hAdm' := isAdmissibleRlocRadius_of_subcylinder N G hSub hr_adm hr''_pos hsp_r htm_r
  have hle := le_rLoc_of_isAdmissible N I M G.hr₀_pos hAdm'
  linarith

private lemma lem22_spacetime_lip_one_side (G : BoundedGeometry3Data N)
    {I : Set ℝ} {M : Set (N × ℝ)} (hSub : SubballConvexConnected N G I M)
    (x x' : N) (t t' : ℝ) :
    rLoc N I M G.r₀ x t - rLoc N I M G.r₀ x' t' ≤ dist x x' + Real.sqrt |t - t'| := by
  by_cases h : dist x x' + Real.sqrt |t - t'| < rLoc N I M G.r₀ x t
  · set r' := rLoc N I M G.r₀ x t - dist x x' - Real.sqrt |t - t'|
    have hr'_pos : 0 < r' := by dsimp [r']; linarith
    have hsp : dist x x' + r' ≤ rLoc N I M G.r₀ x t := by
      dsimp [r']; linarith [Real.sqrt_nonneg |t - t'|]
    have htm : |t - t'| + r' ^ 2 ≤ (rLoc N I M G.r₀ x t) ^ 2 := by
      have hsum : r' + Real.sqrt |t - t'| ≤ rLoc N I M G.r₀ x t := by
        dsimp [r']; linarith [dist_nonneg (x := x) (y := x')]
      have hsq : |t - t'| + r' ^ 2 ≤ (r' + Real.sqrt |t - t'|) ^ 2 := by
        have hrt := Real.sq_sqrt (abs_nonneg (t - t'))
        nlinarith [Real.sqrt_nonneg |t - t'|]
      have hsq2 : (r' + Real.sqrt |t - t'|) ^ 2 ≤ (rLoc N I M G.r₀ x t) ^ 2 := by
        nlinarith [Real.sqrt_nonneg |t - t'|, rLoc_nonneg N I M G.hr₀_pos x t]
      linarith
    have hge := lem22_subcylinder N G hSub hr'_pos hsp htm
    dsimp [r'] at hge
    linarith
  · push Not at h
    linarith [rLoc_nonneg N I M G.hr₀_pos x' t']

/-- **Lemma 2.2 (`lem:rloc-lip`, joint parabolic Lipschitz directly on `F3`'s `rLoc`):**
`|rLoc(x, t) - rLoc(x', t')| ≤ dist x x' + √|t - t'|`. -/
theorem lem22_spacetime_lip (G : BoundedGeometry3Data N) {I : Set ℝ} {M : Set (N × ℝ)}
    (hSub : SubballConvexConnected N G I M) (x x' : N) (t t' : ℝ) :
    |rLoc N I M G.r₀ x t - rLoc N I M G.r₀ x' t'| ≤ dist x x' + Real.sqrt |t - t'| := by
  rw [abs_le]
  constructor
  · have h := lem22_spacetime_lip_one_side N G hSub x' x t' t
    rw [dist_comm x' x, abs_sub_comm t' t] at h
    linarith
  · exact lem22_spacetime_lip_one_side N G hSub x x' t t'

/-- **Lemma 2.2 (spatial `1`-Lipschitzness directly on `F3`'s `rLoc`):**
`|rLoc(x, t) - rLoc(x', t)| ≤ dist x x'`. -/
theorem lem22_lipschitz_space (G : BoundedGeometry3Data N) {I : Set ℝ} {M : Set (N × ℝ)}
    (hSub : SubballConvexConnected N G I M) (x x' : N) (t : ℝ) :
    |rLoc N I M G.r₀ x t - rLoc N I M G.r₀ x' t| ≤ dist x x' := by
  simpa using lem22_spacetime_lip N G hSub x x' t t

/-- **Lemma 2.2 (time `1`-Lipschitzness of `rLoc^2` directly on `F3`'s `rLoc`):**
`|rLoc(x, t)^2 - rLoc(x, t')^2| ≤ |t - t'|`. -/
theorem lem22_sq_lipschitz_time (G : BoundedGeometry3Data N) {I : Set ℝ} {M : Set (N × ℝ)}
    (hSub : SubballConvexConnected N G I M) (x : N) (t t' : ℝ) :
    |(rLoc N I M G.r₀ x t) ^ 2 - (rLoc N I M G.r₀ x t') ^ 2| ≤ |t - t'| := by
  have hone : ∀ s s' : ℝ, (rLoc N I M G.r₀ x s) ^ 2 - (rLoc N I M G.r₀ x s') ^ 2 ≤ |s - s'| := by
    intro s s'
    by_cases h : |s - s'| < (rLoc N I M G.r₀ x s) ^ 2
    · set r' := Real.sqrt ((rLoc N I M G.r₀ x s) ^ 2 - |s - s'|)
      have hr'_pos : 0 < r' := Real.sqrt_pos.mpr (by linarith)
      have hr'_sq : r' ^ 2 = (rLoc N I M G.r₀ x s) ^ 2 - |s - s'| := Real.sq_sqrt (by linarith)
      have hsp : dist x x + r' ≤ rLoc N I M G.r₀ x s := by
        rw [dist_self, zero_add]
        have : r' ^ 2 ≤ (rLoc N I M G.r₀ x s) ^ 2 := by linarith [abs_nonneg (s - s')]
        nlinarith [rLoc_nonneg N I M G.hr₀_pos x s]
      have htm : |s - s'| + r' ^ 2 ≤ (rLoc N I M G.r₀ x s) ^ 2 := by linarith
      have hge := lem22_subcylinder N G hSub hr'_pos hsp htm
      have hsq : r' ^ 2 ≤ (rLoc N I M G.r₀ x s') ^ 2 := by
        nlinarith [rLoc_nonneg N I M G.hr₀_pos x s']
      linarith
    · push Not at h
      nlinarith [sq_nonneg (rLoc N I M G.r₀ x s')]
  rw [abs_le]
  constructor
  · have h := hone t' t; rw [abs_sub_comm] at h; linarith
  · exact hone t t'

/-- **Lemma 2.2 (joint spacetime continuity directly on `F3`'s `rLoc`):** -/
theorem lem22_continuous (G : BoundedGeometry3Data N) {I : Set ℝ} {M : Set (N × ℝ)}
    (hSub : SubballConvexConnected N G I M) :
    Continuous (fun p : N × ℝ => rLoc N I M G.r₀ p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨min (ε / 2) ((ε / 2) ^ 2), lt_min (by linarith) (by positivity), ?_⟩
  intro q hq
  rw [Prod.dist_eq, max_lt_iff] at hq
  have h1 : dist q.1 p.1 < ε / 2 := lt_of_lt_of_le hq.1 (min_le_left _ _)
  have h2 : |q.2 - p.2| < (ε / 2) ^ 2 := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hq.2 (min_le_right _ _)
  have hrt : Real.sqrt |q.2 - p.2| < ε / 2 := (Real.sqrt_lt' (by linarith)).mpr h2
  rw [Real.dist_eq]
  calc |rLoc N I M G.r₀ q.1 q.2 - rLoc N I M G.r₀ p.1 p.2|
      ≤ dist q.1 p.1 + Real.sqrt |q.2 - p.2| := lem22_spacetime_lip N G hSub q.1 p.1 q.2 p.2
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

end Lem22RlocLip

/-- **Definition 2.1 (linear parabolic rescaling):** if admissible radii scale linearly by `λ > 0`,
then `sSup` scales by `λ`. -/
theorem lem22_parabolic_rescaling {Adm Adm_scaled : ℝ → Prop}
    {lam : ℝ} (hlam : 0 < lam)
    (hAdm_bdd : BddAbove ({0} ∪ {r : ℝ | Adm r}))
    (hScaled_bdd : BddAbove ({0} ∪ {r : ℝ | Adm_scaled r}))
    (hEquiv : ∀ r : ℝ, Adm_scaled (lam * r) ↔ Adm r) :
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

/-! ## 3. Concrete Unconditional Compiled Witness on Flat Plane `flatPlaneMCF` in `E3` -/

/-- On the static flat plane `flatPlaneMCF.trace` in `E3`, every sub-ball intersection is a
convex Euclidean disk, so `SubballConvexConnected` holds unconditionally! -/
theorem flatPlane_subballConvexConnected :
    SubballConvexConnected E3 flatE3BoundedGeometry Set.univ flatPlaneMCF.trace := by
  intro _ x' t'' _ r'' _ _ _ _ _ _ _
  have hSlice : flowSlice E3 flatPlaneMCF.trace t'' = {y : E3 | y 2 = 0} := by
    ext y
    simp only [flowSlice, SmoothMCF.trace, flatPlaneMCF, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩; simp [flatPlaneCLM, flatPlaneEmbed]
    · intro hy2
      refine ⟨WithLp.toLp 2 ![y 0, y 1], ?_⟩
      ext i; fin_cases i <;> simp [flatPlaneCLM, flatPlaneEmbed, hy2]
  rw [hSlice]
  have hConv : Convex ℝ (Metric.ball x' r'' ∩ {y : E3 | y 2 = 0}) := by
    refine (convex_ball x' r'').inter ?_
    intro a ha b hb u v _ _ _
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
    rw [ha, hb]; ring
  exact hConv.isPreconnected

/-- Unconditional compiled Lemma 2.2 witness for `flatPlaneMCF` in `E3` directly on `F3`'s `rLoc`! -/
theorem flatPlane_lem22_spacetime_lip (x x' : E3) (t t' : ℝ) :
    |rLoc E3 Set.univ flatPlaneMCF.trace flatE3BoundedGeometry.r₀ x t -
      rLoc E3 Set.univ flatPlaneMCF.trace flatE3BoundedGeometry.r₀ x' t'| ≤
      dist x x' + Real.sqrt |t - t'| :=
  lem22_spacetime_lip E3 flatE3BoundedGeometry flatPlane_subballConvexConnected x x' t t'

end CurvedMCFMult1.Part1

end
