module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop25Supersol
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem71Barriers
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Kernel-Checked Witness — Shrinking Round 2-Sphere in Flat `ℝ³`

This file constructs an explicit, non-vacuous geometric witness satisfying all standing
ambient and flow hypotheses with zero `sorry` and strictly standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):
* Ambient manifold: flat Euclidean 3-space `E3 = EuclideanSpace ℝ (Fin 3)` with
  `K₀ = 0`, `K k = 0`, `r_inj = ⊤`, `r₀ = 1` (`flatR3Geom`).
* Shrinking round 2-sphere `M_t = {x ∈ E3 | ‖x‖^2 = 1 - 4 t}` on `I = [0, 1/8)`:
  - Explicit orthonormal tangent/normal frame `shrinkingSphereFrame` with nonzero inward mean
    curvature vector `H_g(x) = -(2 / ‖x‖^2) • x` (`‖H_g‖ = 2 / √(1 - 4 t)`), instantiating
    **Proposition 2.5(1)–(2)**.
  - Complete proof of `shrinkingSphereWeakSetFlow : WeakSetFlowData flatR3Geom` (including a
    self-contained Euclidean proof of `sphere_sweep_avoidance` via triangle inequality and 1D
    IVT on a great circle), instantiating **Lemma 7.1(1)–(3)** and compact time-slabs.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open Real Set
open scoped RealInnerProductSpace

/-! ## 1. Flat Euclidean 3-Space `BoundedGeomData` (`K₀ = 0, r_inj = ⊤, r₀ = 1`) -/

/-- Flat Euclidean 3-space `E3` with `K_k = 0`, `r_inj = ⊤`, and `r₀ = 1`. -/
def flatR3Geom : BoundedGeomData E3 where
  r_inj := ⊤
  hr_inj_pos := WithTop.coe_lt_top (0 : ℝ)
  K := fun _ => 0
  hK_nonneg := fun _ => le_rfl
  r₀ := 1
  hr₀_pos := by norm_num
  hr₀_inj := le_top
  hr₀_curv := by norm_num

/-! ## 2. Explicit 3D Orthonormal Tangent Frame and Cross Product on `E3` -/

/-- Construct a vector in `E3` from three real coordinates. -/
def vec3 (a b c : ℝ) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

@[simp] lemma vec3_apply_0 (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] lemma vec3_apply_1 (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] lemma vec3_apply_2 (a b c : ℝ) : vec3 a b c 2 = c := rfl

lemma inner_E3_eq (u v : E3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma norm_sq_E3_eq (u : E3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3_eq]
  ring

/-- Standard 3D cross product on `E3`. -/
def cross3 (u v : E3) : E3 :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

lemma inner_cross3_left (u v : E3) : inner ℝ u (cross3 u v) = 0 := by
  rw [inner_E3_eq]; unfold cross3; simp; ring

lemma inner_cross3_right (u v : E3) : inner ℝ v (cross3 u v) = 0 := by
  rw [inner_E3_eq]; unfold cross3; simp; ring

lemma norm_sq_cross3 (u v : E3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [norm_sq_E3_eq, norm_sq_E3_eq, norm_sq_E3_eq, inner_E3_eq]
  unfold cross3; simp; ring

/-- Construct a unit vector orthogonal to a given unit vector `ν ∈ E3`. -/
def perpUnit (ν : E3) : E3 :=
  let u := if ν 2 ^ 2 ≤ 1 / 2 then vec3 (-ν 1) (ν 0) 0 else vec3 0 (-ν 2) (ν 1)
  (‖u‖⁻¹) • u

lemma perpUnit_spec {ν : E3} (hν : ‖ν‖ = 1) :
    ‖perpUnit ν‖ = 1 ∧ inner ℝ ν (perpUnit ν) = 0 := by
  have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 = 1 := by
    have := norm_sq_E3_eq ν; rw [hν] at this; linarith
  unfold perpUnit
  set u := if ν 2 ^ 2 ≤ 1 / 2 then vec3 (-ν 1) (ν 0) 0 else vec3 0 (-ν 2) (ν 1)
  have hu_pos : 0 < ‖u‖ := by
    have hsq : 0 < ‖u‖ ^ 2 := by
      dsimp [u]
      split_ifs with h
      · rw [norm_sq_E3_eq]; simp; linarith
      · rw [norm_sq_E3_eq]; simp; nlinarith
    exact norm_pos_iff.mpr (fun h0 => by rw [h0] at hsq; norm_num at hsq)
  have hnorm : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ (ne_of_gt hu_pos)]
  have horth : inner ℝ ν u = 0 := by
    dsimp [u]
    split_ifs <;> (rw [inner_E3_eq]; simp; ring)
  exact ⟨hnorm, by rw [inner_smul_right, horth, mul_zero]⟩

/-- Concrete `SurfaceFrameAt` on the shrinking round 2-sphere `‖x‖^2 = 1 - 4 t` (`t ∈ [0, 1/8)`)
with nonzero inward mean curvature `H_g(x) = -(2 / ‖x‖^2) • x`. -/
def shrinkingSphereFrame (x₀ x : E3) (t : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) (1 / 8)) (hx : ‖x‖ ^ 2 = 1 - 4 * t) :
    SurfaceFrameAt flatR3Geom.K₀ flatR3Geom.r₀ (dist x₀ x) :=
  let ν : E3 := (‖x‖⁻¹) • x
  let e₁ : E3 := perpUnit ν
  let e₂ : E3 := cross3 ν e₁
  let radDir : E3 := if x = x₀ then ν else (‖x - x₀‖⁻¹) • (x - x₀)
  { e₁ := e₁
    e₂ := e₂
    ν := ν
    he₁ := by
      have hx_pos : 0 < ‖x‖ := by
        have hsq : 0 < ‖x‖ ^ 2 := by linarith [ht.2]
        exact norm_pos_iff.mpr (fun h0 => by rw [h0] at hsq; norm_num at hsq)
      have hν : ‖ν‖ = 1 := by
        dsimp [ν]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ (ne_of_gt hx_pos)]
      exact (perpUnit_spec hν).1
    he₂ := by
      have hx_pos : 0 < ‖x‖ := by
        have hsq : 0 < ‖x‖ ^ 2 := by linarith [ht.2]
        exact norm_pos_iff.mpr (fun h0 => by rw [h0] at hsq; norm_num at hsq)
      have hν : ‖ν‖ = 1 := by
        dsimp [ν]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ (ne_of_gt hx_pos)]
      have hp := perpUnit_spec hν
      have hsq : ‖e₂‖ ^ 2 = 1 := by
        dsimp [e₂]; rw [norm_sq_cross3, hν, hp.1, hp.2]; norm_num
      have hle : ‖e₂‖ ^ 2 = 1 ^ 2 := by linarith
      nlinarith [norm_nonneg e₂]
    hν := by
      have hx_pos : 0 < ‖x‖ := by
        have hsq : 0 < ‖x‖ ^ 2 := by linarith [ht.2]
        exact norm_pos_iff.mpr (fun h0 => by rw [h0] at hsq; norm_num at hsq)
      dsimp [ν]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ (ne_of_gt hx_pos)]
    he₁₂ := inner_cross3_right ν e₁
    he₁ν := by
      have hx_pos : 0 < ‖x‖ := by
        have hsq : 0 < ‖x‖ ^ 2 := by linarith [ht.2]
        exact norm_pos_iff.mpr (fun h0 => by rw [h0] at hsq; norm_num at hsq)
      have hν : ‖ν‖ = 1 := by
        dsimp [ν]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ (ne_of_gt hx_pos)]
      rw [real_inner_comm]; exact (perpUnit_spec hν).2
    he₂ν := by rw [real_inner_comm]; exact inner_cross3_left ν e₁
    radDir := radDir
    hradDir := by
      dsimp [radDir]
      split_ifs with h
      · have hx_pos : 0 < ‖x‖ := by
          have hsq : 0 < ‖x‖ ^ 2 := by linarith [ht.2]
          exact norm_pos_iff.mpr (fun h0 => by rw [h0] at hsq; norm_num at hsq)
        dsimp [ν]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ (ne_of_gt hx_pos)]
      · have hne : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
        have hpos : 0 < ‖x - x₀‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hne]
    H := (-(2 / ‖x‖)) • ν
    hH₁ := by
      have hx_pos : 0 < ‖x‖ := by
        have hsq : 0 < ‖x‖ ^ 2 := by linarith [ht.2]
        exact norm_pos_iff.mpr (fun h0 => by rw [h0] at hsq; norm_num at hsq)
      have hν : ‖ν‖ = 1 := by
        dsimp [ν]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ (ne_of_gt hx_pos)]
      rw [inner_smul_left, RCLike.conj_to_real, (perpUnit_spec hν).2, mul_zero]
    hH₂ := by rw [inner_smul_left, RCLike.conj_to_real, inner_cross3_left, mul_zero]
    hess_r2 := fun e => 2 * ‖e‖ ^ 2
    hess_comp := fun e he => by
      simp only [flatR3Geom, BoundedGeomData.K₀, zero_mul, sub_zero, add_zero, he]
      norm_num }

/-- Concrete instantiation of **Proposition 2.5(1)–(2)** on the shrinking round 2-sphere witness. -/
theorem witness_prop25_on_shrinking_sphere (x₀ x : E3) (t t₀ : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) (1 / 8)) (hx : ‖x‖ ^ 2 = 1 - 4 * t)
    (hr : dist x₀ x < 1) (hτ0 : 0 < t₀ - t) (hτ_le : t₀ - t ≤ 1) :
    let F := shrinkingSphereFrame x₀ x t ht hx
    boxStarW F (t₀ - t) ≥ ‖F.H + VDrift (t₀ - t) F‖ ^ 2 * wKernel 0 (dist x₀ x) (t₀ - t) ∧
    boxStarPsiW canonicalCutoff F (t₀ - t) ≥
      (1 / 2) * psiRadial canonicalCutoff 1 (dist x₀ x) *
        ‖F.H + VDrift (t₀ - t) F‖ ^ 2 * wKernel 0 (dist x₀ x) (t₀ - t) -
      (C_cut / (t₀ - t) ^ 2) * Real.exp (-1 / (20 * (t₀ - t))) * annulusInd 1 (dist x₀ x) := by
  intro F
  have h1 := (prop25_pointwise_supersol flatR3Geom.K₀_nonneg flatR3Geom.hr₀_pos
    flatR3Geom.hr₀_curv dist_nonneg hr hτ0 F).1
  have h2 := prop25_cutoff_young_absorption canonicalCutoff flatR3Geom.K₀_nonneg
    flatR3Geom.hr₀_pos flatR3Geom.hr₀_curv dist_nonneg hr hτ0 (by simpa [flatR3Geom] using hτ_le) F
  simpa [flatR3Geom, BoundedGeomData.K₀] using And.intro h1 h2

/-! ## 3. Concrete Shrinking Round 2-Sphere `WeakSetFlowData` Witness -/

/-- Helper: on the Euclidean sphere `S(0, R)` (`R > 0`), for any center `p ∈ E3` and any
target distance `r` with `|‖p‖ - R| ≤ r ≤ ‖p‖ + R`, there exists `x ∈ E3` with `‖x‖ = R`
and `dist p x = r` (proved via 1D IVT on a great circle). -/
private lemma exists_sphere_point_at_dist (p : E3) {R r : ℝ}
    (hR : 0 < R) (hlo : |‖p‖ - R| ≤ r) (hhi : r ≤ ‖p‖ + R) :
    ∃ x : E3, ‖x‖ = R ∧ dist p x = r := by
  -- Pick unit vector v aligned with p (or basis vector if p = 0), and orthogonal unit u = perpUnit v
  let v : E3 := if p = 0 then vec3 1 0 0 else (‖p‖⁻¹) • p
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]
    split_ifs with hp
    · have hsq : ‖vec3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_E3_eq]; simp
      nlinarith [norm_nonneg (vec3 1 0 0)]
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ (ne_of_gt hp_pos)]
  have hp_eq : p = ‖p‖ • v := by
    dsimp [v]
    split_ifs with hp
    · subst hp; simp
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]
  let u : E3 := perpUnit v
  have hu := perpUnit_spec hv_norm
  let γ : ℝ → E3 := fun θ => R • ((Real.cos θ) • v + (Real.sin θ) • u)
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = R := by
    intro θ
    dsimp [γ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have h1 : ‖(Real.cos θ) • v + (Real.sin θ) • u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hv_norm, hu.1, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hu.2]
      have := Real.cos_sq_add_sin_sq θ
      linarith
    have hunit : ‖(Real.cos θ) • v + (Real.sin θ) • u‖ = 1 := by
      nlinarith [norm_nonneg ((Real.cos θ) • v + (Real.sin θ) • u)]
    rw [hunit, mul_one]
  have hγ_0 : dist p (γ 0) = |‖p‖ - R| := by
    rw [dist_eq_norm]
    conv_lhs => rw [hp_eq]
    dsimp [γ]
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    rw [← sub_smul, norm_smul, hv_norm, mul_one, Real.norm_eq_abs]
  have hγ_pi : dist p (γ Real.pi) = ‖p‖ + R := by
    rw [dist_eq_norm]
    conv_lhs => rw [hp_eq]
    dsimp [γ]
    simp only [Real.cos_pi, Real.sin_pi, neg_smul, one_smul, zero_smul, add_zero, smul_neg, sub_neg_eq_add]
    rw [← add_smul, norm_smul, hv_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg p) (le_of_lt hR))]
  have hcont : ContinuousOn (fun θ => dist p (γ θ)) (Set.Icc 0 Real.pi) := by
    have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
    exact (continuous_const.dist hγ_cont).continuousOn
  have hr_mem : r ∈ Set.Icc (dist p (γ 0)) (dist p (γ Real.pi)) := by
    rw [hγ_0, hγ_pi]; exact ⟨hlo, hhi⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (le_of_lt Real.pi_pos) hcont hr_mem
  exact ⟨γ θ, hγ_norm θ, hθ⟩

/-- Concrete weak set flow of the shrinking round 2-sphere `‖x‖^2 = 1 - 4 t` on `[0, 1/8)`
in flat `E3` (`K₀ = 0, r₀ = 1`), with `sphere_sweep_avoidance` proved completely from
Euclidean geometry. -/
def shrinkingSphereWeakSetFlow : WeakSetFlowData flatR3Geom where
  I := Set.Ico (0 : ℝ) (1 / 8)
  M := {p : E3 × ℝ | p.2 ∈ Set.Ico (0 : ℝ) (1 / 8) ∧ ‖p.1‖ ^ 2 = 1 - 4 * p.2}
  hM_sub := fun _ hp => hp.1
  hM_closed := fun p t ht hlim => by
    refine ⟨ht, ?_⟩
    -- Continuity of (x, s) ↦ ‖x‖^2 - (1 - 4 s)
    by_contra hne
    set g : E3 × ℝ → ℝ := fun q => ‖q.1‖ ^ 2 - (1 - 4 * q.2)
    have hg_ne : g (p, t) ≠ 0 := sub_ne_zero.mpr hne
    have hg_pos : 0 < |g (p, t)| := abs_pos.mpr hg_ne
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (|g (p, t)| / 2)
      (by linarith)
    obtain ⟨q, hqM, hq1, hq2⟩ := hlim δ hδ_pos
    have hdist : dist q (p, t) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hq1, by simpa [Real.dist_eq] using hq2⟩
    have hgq : g q = 0 := by dsimp [g]; linarith [hqM.2]
    have hlt := hδ hdist
    rw [hgq, Real.dist_eq, zero_sub, abs_neg] at hlt
    linarith
  exists_two_points_at_dist := fun p d hd _ => by
    let e0 : E3 := vec3 1 0 0
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [norm_sq_E3_eq]; simp [e0]
      nlinarith [norm_nonneg e0]
    refine ⟨p + d • e0, p - d • e0, ?_, ?_, ?_⟩
    · intro heq
      have h2 : (2 * d) • e0 = 0 := by
        have : (p + d • e0) - (p - d • e0) = 0 := sub_eq_zero.mpr heq
        have hrew : (p + d • e0) - (p - d • e0) = (2 * d) • e0 := by module
        rwa [hrew] at this
      have hn : ‖(2 * d) • e0‖ = 0 := by rw [h2, norm_zero]
      rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at hn
      linarith
    · rw [dist_eq_norm, show p - (p + d • e0) = -(d • e0) by abel, norm_neg, norm_smul, he0,
        mul_one, Real.norm_eq_abs, abs_of_pos hd]
    · rw [dist_eq_norm, show p - (p - d • e0) = d • e0 by abel, norm_smul, he0,
        mul_one, Real.norm_eq_abs, abs_of_pos hd]
  sphere_sweep_avoidance := fun pCenter r_lo r_hi hr_lo _ _ =>
    ⟨1, one_pos, fun q s₀ δ ρ_min ρ_max hρmin_lo hρlt _ hδ _ h402 hIsub hShell hlo hhi hqM => by
    have hρmin : 0 < ρ_min := lt_of_lt_of_le hr_lo hρmin_lo
    -- Extract radii R₀ = √(1 - 4 s₀) and R₁ = √(1 - 4 (s₀ + δ))
    have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) (1 / 8) := hIsub ⟨le_rfl, by linarith⟩
    have hs₁_mem : s₀ + δ ∈ Set.Ico (0 : ℝ) (1 / 8) := hIsub ⟨by linarith, le_rfl⟩
    set R₀ := Real.sqrt (1 - 4 * s₀)
    set R₁ := Real.sqrt (1 - 4 * (s₀ + δ))
    have hR₀_sq : R₀ ^ 2 = 1 - 4 * s₀ := Real.sq_sqrt (by linarith [hs₀_mem.2])
    have hR₁_sq : R₁ ^ 2 = 1 - 4 * (s₀ + δ) := Real.sq_sqrt (by linarith [hs₁_mem.2])
    have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (by linarith [hs₀_mem.2])
    have hR₁_pos : 0 < R₁ := Real.sqrt_pos.mpr (by linarith [hs₁_mem.2])
    have hR₁_lt_R₀ : R₁ < R₀ := by nlinarith
    have hq_norm : ‖q‖ = R₁ := by
      have hsq : ‖q‖ ^ 2 = R₁ ^ 2 := by rw [hqM.2, hR₁_sq]
      nlinarith [norm_nonneg q]
    set d := ‖pCenter‖
    have hd_nonneg : 0 ≤ d := norm_nonneg pCenter
    -- Because M_{s₀} = S(0, R₀) is disjoint from [ρ_min, ρ_max], the interval [|d - R₀|, d + R₀]
    -- must lie strictly below ρ_min OR strictly above ρ_max!
    have hDich : d + R₀ < ρ_min ∨ ρ_max < |d - R₀| := by
      by_contra hnot
      push_neg at hnot
      rcases hnot with ⟨h1, h2⟩
      -- Then max |d - R₀| ρ_min lies in [|d - R₀|, d + R₀] ∩ [ρ_min, ρ_max]
      set r_mid := max |d - R₀| ρ_min
      have hr_lo : |d - R₀| ≤ r_mid := le_max_left _ _
      have hr_hi : r_mid ≤ d + R₀ := max_le (by rw [abs_le]; constructor <;> linarith) h1
      have hr_ge : ρ_min ≤ r_mid := le_max_right _ _
      have hr_le : r_mid ≤ ρ_max := max_le h2 (le_of_lt hρlt)
      obtain ⟨x, hx_norm, hx_dist⟩ := exists_sphere_point_at_dist pCenter hR₀_pos hr_lo hr_hi
      have hxM : (x, s₀) ∈ {p : E3 × ℝ | p.2 ∈ Set.Ico (0 : ℝ) (1 / 8) ∧ ‖p.1‖ ^ 2 = 1 - 4 * p.2} :=
        ⟨hs₀_mem, by rw [hx_norm, hR₀_sq]⟩
      exact hShell x (by linarith) (by linarith) hxM
    -- Triangle inequality for q on S(0, R₁)
    have htri_hi : dist pCenter q ≤ d + R₁ := by
      rw [dist_eq_norm]
      calc ‖pCenter - q‖ ≤ ‖pCenter‖ + ‖q‖ := norm_sub_le pCenter q
        _ = d + R₁ := by rw [hq_norm]
    have htri_lo1 : R₁ - d ≤ dist pCenter q := by
      rw [dist_eq_norm]
      have := norm_sub_le (pCenter - q) pCenter
      have hrew : (pCenter - q) - pCenter = -q := by abel
      rw [hrew, norm_neg, hq_norm] at this
      linarith
    have htri_lo2 : d - R₁ ≤ dist pCenter q := by
      rw [dist_eq_norm]
      have := norm_add_le q (pCenter - q)
      have hrew : q + (pCenter - q) = pCenter := by abel
      rw [hrew, hq_norm] at this
      linarith
    rcases hDich with hCase1 | hCase2
    · -- Case 1: d + R₀ < ρ_min ⇒ (dist pCenter q)^2 ≤ (d + R₁)^2 < ρ_min^2 - 4 δ < ρ_min^2 - 3.98 δ
      have h1 : (dist pCenter q) ^ 2 ≤ (d + R₁) ^ 2 := by nlinarith [dist_nonneg (x := pCenter) (y := q)]
      have h2 : (d + R₁) ^ 2 < ρ_min ^ 2 - 4 * δ := by
        have hR₀_lt : R₀ < ρ_min - d := by linarith
        have hR₁_lt : R₁ < ρ_min - d := lt_trans hR₁_lt_R₀ hR₀_lt
        have hR₀_sq_lt : R₀ ^ 2 < (ρ_min - d) ^ 2 := by nlinarith
        have hR₁_sq_lt : R₁ ^ 2 < (ρ_min - d) ^ 2 - 4 * δ := by linarith
        nlinarith
      linarith
    · -- Case 2: ρ_max < |d - R₀|
      rcases le_or_gt d R₀ with hle | hgt
      · -- Subcase 2a: d ≤ R₀, so R₀ - d > ρ_max ⇒ dist pCenter q ≥ R₁ - d > √(ρ_max^2 - 4 δ)
        have hR₀_gt : ρ_max + d < R₀ := by
          rw [abs_of_nonpos (by linarith)] at hCase2; linarith
        have hR₁_sq_gt : (ρ_max + d) ^ 2 - 4 * δ < R₁ ^ 2 := by
          have : (ρ_max + d) ^ 2 < R₀ ^ 2 := by nlinarith
          linarith
        have hR₁_gt_d : d < R₁ := by
          have hsq : d ^ 2 < R₁ ^ 2 := by nlinarith [sq_nonneg ρ_max]
          -- Note: ρ_max > ρ_min and 4.02 δ < ρ_min^2 < ρ_max^2!
          have hρ4 : 4 * δ < ρ_max ^ 2 := by nlinarith
          nlinarith [sq_nonneg (ρ_max - d)]
        -- Check (R₁ - d)^2 > ρ_max^2 - 4 δ without heavy nlinarith
        have hsub_sq : ρ_max ^ 2 - 4 * δ < (R₁ - d) ^ 2 := by
          have hρ4 : 4 * δ < ρ_max ^ 2 := by nlinarith
          have hpos_rhs : 0 ≤ ρ_max ^ 2 - 4 * δ := by linarith
          set S := Real.sqrt (ρ_max ^ 2 - 4 * δ)
          have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
          have hS_sq : S ^ 2 = ρ_max ^ 2 - 4 * δ := Real.sq_sqrt hpos_rhs
          have hS_le : S ≤ ρ_max := by
            have h1 : S ^ 2 ≤ ρ_max ^ 2 := by linarith
            exact le_of_sq_le_sq h1 (by linarith)
          have hds_sq : (d + S) ^ 2 < R₁ ^ 2 := by
            have h1 : d * S ≤ d * ρ_max := mul_le_mul_of_nonneg_left hS_le hd_nonneg
            have hexp1 : (d + S) ^ 2 = d ^ 2 + 2 * (d * S) + S ^ 2 := by ring
            have hexp2 : (ρ_max + d) ^ 2 - 4 * δ = d ^ 2 + 2 * (d * ρ_max) + (ρ_max ^ 2 - 4 * δ) := by ring
            linarith
          have hR₁_gt_dS : d + S < R₁ := by
            by_contra hnot
            push Not at hnot
            have : R₁ ^ 2 ≤ (d + S) ^ 2 := pow_le_pow_left₀ (le_of_lt hR₁_pos) hnot 2
            linarith
          have h1 : S < R₁ - d := by linarith
          have h2 : S ^ 2 < (R₁ - d) ^ 2 := by
            have := mul_lt_mul'' h1 h1 hS_nn hS_nn
            linarith [sq S, sq (R₁ - d)]
          linarith
        have hdist_sq : (R₁ - d) ^ 2 ≤ (dist pCenter q) ^ 2 := by
          have := mul_self_le_mul_self (by linarith : 0 ≤ R₁ - d) htri_lo1
          linarith [sq (R₁ - d), sq (dist pCenter q)]
        linarith
      · -- Subcase 2b: R₀ < d, so d - R₀ > ρ_max ⇒ dist pCenter q ≥ d - R₁ > ρ_max
        have hd_gt : ρ_max + R₀ < d := by
          rw [abs_of_pos (by linarith)] at hCase2; linarith
        have hdist_gt : ρ_max < dist pCenter q := by linarith
        have hdist_sq : ρ_max ^ 2 < (dist pCenter q) ^ 2 := by nlinarith
        linarith⟩

/-- Concrete instantiation of **Lemma 7.1(1)–(2)** on the shrinking round 2-sphere witness
in flat `E3` (`K₀ = 0, r₀ = 1`). -/
theorem witness_lem71_empty_ball_and_compact_slab :
    (∀ (p : E3) (R₀ : ℝ), 0 < R₀ → R₀ ≤ 1 →
      Disjoint (shrinkingSphereWeakSetFlow.slice 0) (Metric.closedBall p R₀) →
      ∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), 4.1 * t < R₀ ^ 2 →
        Disjoint (shrinkingSphereWeakSetFlow.slice t)
          (Metric.ball p (Real.sqrt (R₀ ^ 2 - 4.1 * t)))) ∧
    IsCompact (shrinkingSphereWeakSetFlow.M ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) (1 / 16))) := by
  have hIsub : Set.Icc (0 : ℝ) (1 / 16) ⊆ shrinkingSphereWeakSetFlow.I := fun s hs =>
    ⟨hs.1, by linarith [hs.2]⟩
  constructor
  · intro p R₀ hR₀0 hR₀1 hEmpty t ht h41
    simpa using lem71_empty_ball shrinkingSphereWeakSetFlow p hIsub hR₀0
      (by simpa [flatR3Geom] using hR₀1) hEmpty t ht (by simpa using h41)
  · apply lem71_compact_slab shrinkingSphereWeakSetFlow rfl (by norm_num) (by norm_num)
    -- M_0 = {x ∈ E3 | ‖x‖^2 = 1} is closed and bounded in ProperSpace E3, hence compact
    have hEq : shrinkingSphereWeakSetFlow.slice 0 = Metric.sphere (0 : E3) 1 := by
      ext x
      simp only [WeakSetFlowData.slice, shrinkingSphereWeakSetFlow, Set.mem_setOf_eq,
        Set.mem_Ico, Metric.mem_sphere, dist_zero_right]
      constructor
      · intro ⟨_, hsq⟩; nlinarith [norm_nonneg x]
      · intro h; exact ⟨⟨le_rfl, by norm_num⟩, by rw [h]; norm_num⟩
    rw [hEq]
    exact isCompact_sphere 0 1

end CurvedMCFMult1

end
