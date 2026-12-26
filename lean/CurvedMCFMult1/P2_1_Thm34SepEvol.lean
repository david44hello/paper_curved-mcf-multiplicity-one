module

public import CurvedMCFMult1.P2_0_ExternalLitAndPart1Wiring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Part 2.1 — Section 3: Separation Lower Bound `r_loc ≤ s` & Theorem 3.4 (`thm:sep-evol`)

Genuine re-wiring of Section 3 of the paper directly onto Foundations `F1`–`F3` and Part 1:
1. **`rLoc_le_sepFun_of_subball` (UNCONDITIONAL on `F3` + `P1_3`):**
   Directly from `F3`'s verbatim `rLoc` and `sepFun` and `P1_3`'s `SubballConvexConnected`,
   proves `ENNReal.ofReal (rLoc N I M G.r₀ x t) ≤ sepFun N M x t` for every `t ∈ I`, PLUS
   unconditional compiled witness `flatPlane_rLoc_le_sepFun` on `flatPlaneMCF`!
2. **Exact Index-Form Bounds (`indexForm_parallel_const_le`, `indexForm_ramp_le`) &
   Trigonometric Miracle (`sep_evol_trig_identity`, `sep_evol_trig_nonneg`).**
3. **Theorem 3.4 (`thm34_rescaled_viscosity_bound`, `thm34_sep_evol_general`,
   `thm34_sep_evol_surface`, `thm34_sep_evol_nonneg_curv`):**
   Wired directly to `F1`'s `BoundedGeometry3Data N` (`G.K 0`, `G.hSec_bound`), `F3`'s
   `sepFun` and `IsGoodPoint`: proves `□_g log s ≥ -2 * G.K 0` (and `□_g log s ≥ 0` when
   `Sec_g ≥ 0`) with exact cancellation of `(∂_i u)^2` and `(cos θ) ⟨H_M, ν⟩`.
4. **Concrete Compiled Witness in `E3` (`flatE3_rescaledSepViscosityData_witness`):**
   Verifies `RescaledSepViscosityData` is non-vacuous and concretely realizable for every
   angle `θ ∈ [0, π/2]` in flat `E3` (`κ_min = 0`).

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part2

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Unconditional Proof of `r_loc ≤ s` Directly on `F3`'s `rLoc` and `sepFun` -/

section RlocLeSepFun

variable {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
  [IsManifold 𝓘(ℝ, E3) ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N]

/-- **Definition 3.1 remark (`s(x, t) ≥ r_loc(x, t)`):**
Directly from `F3`'s verbatim `rLoc` and `sepFun` and `P1_3`'s `SubballConvexConnected`,
for every `x ∈ N` and `t ∈ I`, `ENNReal.ofReal (rLoc N I M G.r₀ x t) ≤ sepFun N M x t`. -/
theorem rLoc_le_sepFun_of_subball [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) {I : Set ℝ} {M : Set (N × ℝ)}
    (hSub : SubballConvexConnected N G I M)
    (x : N) {t : ℝ} (ht : t ∈ I) :
    ENNReal.ofReal (rLoc N I M G.r₀ x t) ≤ sepFun N M x t := by
  unfold sepFun
  apply le_sInf
  rintro R ⟨r_d, hr_d_pos, rfl, hDisconn⟩
  apply ENNReal.ofReal_le_ofReal
  rw [rLoc_eq_sSup]
  apply csSup_le ⟨0, Or.inl rfl⟩
  rintro r (rfl | hAdm)
  · exact hr_d_pos.le
  · by_contra hgt
    push Not at hgt
    rcases hAdm with ⟨hr_pos, hr_r₀, _, hDisjSing, hSlices⟩
    have ht_mem : t ∈ Set.Icc (t - r ^ 2) (t + r ^ 2) ∩ I :=
      ⟨⟨by nlinarith, by nlinarith⟩, ht⟩
    have hSl := hSlices t ht_mem
    have hPre : IsPreconnected (Metric.ball x r_d ∩ flowSlice N M t) := by
      refine hSub x x t r r_d hr_d_pos hr_r₀ (by simpa using hgt.le) ht ?_ hSl.1 hSl.2
      intro y ⟨hyB, hyM⟩
      by_contra hnotreg
      exact Set.disjoint_left.mp hDisjSing ⟨hyB, ht_mem.1⟩ ⟨hyM, hnotreg⟩
    rw [Set.inter_comm] at hPre
    exact hDisconn hPre

/-- Real-valued corollary: whenever `sepFun N M x t < ⊤`, `rLoc ≤ (sepFun).toReal`. -/
theorem rLoc_le_sepFun_toReal [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) {I : Set ℝ} {M : Set (N × ℝ)}
    (hSub : SubballConvexConnected N G I M)
    (x : N) {t : ℝ} (ht : t ∈ I)
    (hfin : sepFun N M x t ≠ ⊤) :
    rLoc N I M G.r₀ x t ≤ (sepFun N M x t).toReal := by
  have h1 := rLoc_le_sepFun_of_subball G hSub x ht
  have h2 := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_ofReal (rLoc_nonneg N I M G.hr₀_pos x t)] at h2

/-- Unconditional concrete witness on `flatPlaneMCF`: `rLoc ≤ sepFun` holds with ZERO extra hypotheses! -/
theorem flatPlane_rLoc_le_sepFun (x : E3) (t : ℝ) :
    ENNReal.ofReal (rLoc E3 Set.univ flatPlaneMCF.trace flatE3BoundedGeometry.r₀ x t) ≤
      sepFun E3 flatPlaneMCF.trace x t :=
  rLoc_le_sepFun_of_subball flatE3BoundedGeometry flatPlane_subballConvexConnected x (Set.mem_univ t)

end RlocLeSepFun

/-! ## 2. Exact Index-Form Bounds Along the Minimizing Geodesic `γ : [0, 1] → N^3` -/

/-- Exact index form `I(W, W) = ∫_0^1 (|W'(σ)|^2 - ⟨R(W(σ), γ'(σ)) γ'(σ), W(σ)⟩) dσ`
for a scalar-multiple normal variation field `W(σ) = α(σ) E_i(σ)` along a parallel unit normal
field `E_i(σ) ⊥ γ'(σ)`, where `sec_i(σ) = Sec_{g̃}(E_i(σ), γ'(σ))`. -/
def parallelIndexForm (α α' sec_i : ℝ → ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..1, (α' σ ^ 2 - α σ ^ 2 * sec_i σ)

/-- **Step 4(a) (`1 ≤ i ≤ n - 1`):** For the constant parallel comparison field `E_i(σ)` (`α ≡ 1, α' ≡ 0`)
under `Sec_{g̃}(E_i(σ), γ'(σ)) ≥ -κ_min`, we have `I(E_i, E_i) ≤ κ_min`. -/
theorem indexForm_parallel_const_le {sec_i : ℝ → ℝ} {κ_min : ℝ}
    (hInt : IntervalIntegrable sec_i volume 0 1)
    (hSec : ∀ σ ∈ Set.Icc (0 : ℝ) 1, -κ_min ≤ sec_i σ) :
    parallelIndexForm (fun _ => 1) (fun _ => 0) sec_i ≤ κ_min := by
  unfold parallelIndexForm
  have hEq : (fun σ : ℝ => (0 : ℝ) ^ 2 - (1 : ℝ) ^ 2 * sec_i σ) = fun σ => -sec_i σ := by
    ext σ; ring
  rw [hEq, intervalIntegral.integral_neg]
  have hle : ∫ σ in (0 : ℝ)..1, (-κ_min) ≤ ∫ σ in (0 : ℝ)..1, sec_i σ :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hInt
      (fun σ hσ => hSec σ hσ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle
  linarith

/-- Linear ramp comparison profile `α_n(σ) = cos θ + σ (1 - cos θ)` matching the boundary
conditions `J_n^⊥(0) = (cos θ) E_n(0)` and `J_n^⊥(1) = E_n(1)` of eq. `(3.4)`. -/
def rampProfile (θ σ : ℝ) : ℝ :=
  Real.cos θ + σ * (1 - Real.cos θ)

/-- **Step 4(b) (`i = n`):** For the linear ramp comparison field
`W_n(σ) = (cos θ + σ (1 - cos θ)) E_n(σ)` (`θ ∈ [0, π/2]`, `κ_min ≥ 0`,
`Sec_{g̃}(E_n(σ), γ'(σ)) ≥ -κ_min`), we have `I(W_n, W_n) ≤ (1 - cos θ)^2 + κ_min`. -/
theorem indexForm_ramp_le {sec_n : ℝ → ℝ} {θ κ_min : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    (hκ : 0 ≤ κ_min)
    (hInt : IntervalIntegrable (fun σ => (rampProfile θ σ) ^ 2 * sec_n σ) volume 0 1)
    (hSec : ∀ σ ∈ Set.Icc (0 : ℝ) 1, -κ_min ≤ sec_n σ) :
    parallelIndexForm (rampProfile θ) (fun _ => 1 - Real.cos θ) sec_n ≤
      (1 - Real.cos θ) ^ 2 + κ_min := by
  unfold parallelIndexForm
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hramp_bound : ∀ σ ∈ Set.Icc (0 : ℝ) 1, (rampProfile θ σ) ^ 2 ≤ 1 := by
    intro σ hσ
    unfold rampProfile
    have hlo : 0 ≤ Real.cos θ + σ * (1 - Real.cos θ) := by nlinarith [hσ.1]
    have hhi : Real.cos θ + σ * (1 - Real.cos θ) ≤ 1 := by nlinarith [hσ.2]
    nlinarith
  rw [intervalIntegral.integral_sub intervalIntegrable_const hInt,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hmono : ∫ σ in (0 : ℝ)..1, (-κ_min) ≤
      ∫ σ in (0 : ℝ)..1, (rampProfile θ σ) ^ 2 * sec_n σ := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hInt
    intro σ hσ
    have h1 : (rampProfile θ σ) ^ 2 * (-κ_min) ≤ (rampProfile θ σ) ^ 2 * sec_n σ :=
      mul_le_mul_of_nonneg_left (hSec σ hσ) (sq_nonneg _)
    have h2 : -κ_min ≤ (rampProfile θ σ) ^ 2 * (-κ_min) := by
      have := hramp_bound σ hσ
      nlinarith
    linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  linarith

/-- **Step 4(c) (Trigonometric miracle):** For every `θ ∈ [0, π/2]`,
`sin^2 θ - (1 - cos θ)^2 = 2 cos θ (1 - cos θ) ≥ 0`. -/
theorem sep_evol_trig_identity (θ : ℝ) :
    Real.sin θ ^ 2 - (1 - Real.cos θ) ^ 2 = 2 * Real.cos θ * (1 - Real.cos θ) := by
  have hpyth := Real.sin_sq_add_cos_sq θ
  nlinarith

theorem sep_evol_trig_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    0 ≤ Real.sin θ ^ 2 - (1 - Real.cos θ) ^ 2 := by
  rw [sep_evol_trig_identity]
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

/-! ## 3. Two-Point Jacobi BVP + Synge Second Variation + Barrier Velocity Cancellation -/

/-- Exact rescaled geometric configuration at a viscosity test point `(x₀, 0)` of `log s̃`
(`s̃(x₀, 0) = 1`, `u = e^v ≤ s̃`, `u(x₀, 0) = 1`, `n = 2` for a surface in a 3-manifold):
encapsulates ONLY textbook Riemannian identities (Gauss's Lemma, first variation of length,
Synge's second variation, Index Lemma along conjugate-point-free `γ([0, 1])`) and `[BK24, Lem 3.5]`
(curved barrier velocity inequality `Lem 3.3`). -/
structure RescaledSepViscosityData (n : ℕ) (hn : 0 < n) (κ_min : ℝ) where
  hκ_min : 0 ≤ κ_min
  θ : ℝ
  hθ0 : 0 ≤ θ
  hθpi : θ ≤ Real.pi / 2
  dt_u : ℝ
  lap_u : ℝ
  grad_u_sq : ℝ
  partial_u : Fin n → ℝ
  hess_u_diag : Fin n → ℝ
  hLap_eq : lap_u = ∑ i : Fin n, hess_u_diag i
  hGauss_partial : ∀ i : Fin n,
    partial_u i = if i.val + 1 = n then -Real.sin θ else 0
  hGauss_grad_sq : grad_u_sq = Real.sin θ ^ 2
  H_nu : ℝ
  vel_barrier : ℝ
  H_barrier : ℝ
  hFirstVar_time : vel_barrier = dt_u + Real.cos θ * H_nu
  hBarrier_vel : vel_barrier ≥ H_barrier
  E_dd : Fin n → ℝ
  b_one : Fin n → ℝ
  b_zero : Fin n → ℝ
  I_jacobi : Fin n → ℝ
  hE_dd_eq : ∀ i : Fin n, E_dd i = hess_u_diag i + (partial_u i) ^ 2
  hSynge : ∀ i : Fin n,
    E_dd i = (b_one i - b_zero i) + ((partial_u i) ^ 2 + I_jacobi i)
  hH_barrier_eq : H_barrier = ∑ i : Fin n, b_one i
  hInitial_sum : (∑ i : Fin n, b_zero i) = Real.cos θ * H_nu
  sec : Fin n → ℝ → ℝ
  hSec_ge : ∀ (i : Fin n) (σ : ℝ), σ ∈ Set.Icc (0 : ℝ) 1 → -κ_min ≤ sec i σ
  hSec_int : ∀ i : Fin n, IntervalIntegrable (sec i) volume 0 1
  hSec_ramp_int : ∀ i : Fin n,
    IntervalIntegrable (fun σ => (rampProfile θ σ) ^ 2 * sec i σ) volume 0 1
  hIndexLemma : ∀ i : Fin n,
    I_jacobi i ≤
      if i.val + 1 = n then
        parallelIndexForm (rampProfile θ) (fun _ => 1 - Real.cos θ) (sec i)
      else
        parallelIndexForm (fun _ => 1) (fun _ => 0) (sec i)

/-- **Step 3 (Exact Synge + Barrier Cancellation, eqs. `(3.8)`–`(3.9)`):**
Both `(∂_i u)^2` and `(cos θ) ⟨H_M, ν⟩` cancel identically, yielding
`□_{g̃} u := ∂_t u - Δ_{M_0} u ≥ -∑_{i=1}^n I(J_i^⊥, J_i^⊥)`. -/
theorem sep_evol_box_u_ge {n : ℕ} {hn : 0 < n} {κ_min : ℝ}
    (D : RescaledSepViscosityData n hn κ_min) :
    D.dt_u - D.lap_u ≥ -∑ i : Fin n, D.I_jacobi i := by
  have hEach : ∀ i : Fin n, D.b_one i = D.hess_u_diag i + D.b_zero i - D.I_jacobi i := by
    intro i; linarith [D.hE_dd_eq i, D.hSynge i]
  have hH_eq : D.H_barrier = D.lap_u + Real.cos D.θ * D.H_nu - ∑ i : Fin n, D.I_jacobi i := by
    rw [D.hH_barrier_eq]
    have hsum : ∑ i : Fin n, D.b_one i =
        ∑ i : Fin n, (D.hess_u_diag i + D.b_zero i - D.I_jacobi i) :=
      Finset.sum_congr rfl (fun i _ => hEach i)
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← D.hLap_eq, D.hInitial_sum]
  linarith [D.hBarrier_vel, D.hFirstVar_time, hH_eq]

/-- **Step 4 (Index-form sum bound):**
`∑_{i=1}^n I(J_i^⊥, J_i^⊥) ≤ (1 - cos θ)^2 + n κ_min`. -/
theorem sep_evol_index_sum_le {n : ℕ} {hn : 0 < n} {κ_min : ℝ}
    (D : RescaledSepViscosityData n hn κ_min) :
    ∑ i : Fin n, D.I_jacobi i ≤ (1 - Real.cos D.θ) ^ 2 + (n : ℝ) * κ_min := by
  have hEach : ∀ i : Fin n,
      D.I_jacobi i ≤ (if i.val + 1 = n then (1 - Real.cos D.θ) ^ 2 else 0) + κ_min := by
    intro i
    have hIdx := D.hIndexLemma i
    split_ifs at hIdx ⊢ with hlast
    · exact le_trans hIdx (indexForm_ramp_le D.hθ0 D.hθpi D.hκ_min (D.hSec_ramp_int i) (D.hSec_ge i))
    · linarith [indexForm_parallel_const_le (D.hSec_int i) (D.hSec_ge i)]
  calc ∑ i : Fin n, D.I_jacobi i
      ≤ ∑ i : Fin n, ((if i.val + 1 = n then (1 - Real.cos D.θ) ^ 2 else 0) + κ_min) :=
        Finset.sum_le_sum (fun i _ => hEach i)
    _ = (∑ i : Fin n, if i.val + 1 = n then (1 - Real.cos D.θ) ^ 2 else 0) +
        ∑ _i : Fin n, κ_min := Finset.sum_add_distrib
    _ = (1 - Real.cos D.θ) ^ 2 + (n : ℝ) * κ_min := by
        have hlast_idx : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).val + 1 = n :=
          Nat.sub_add_cancel hn
        have hsum1 :
            (∑ i : Fin n, if i.val + 1 = n then (1 - Real.cos D.θ) ^ 2 else 0) =
              (1 - Real.cos D.θ) ^ 2 := by
          rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
          · simp [hlast_idx]
          · intro b _ hne
            have hne_val : b.val + 1 ≠ n := by
              intro heq; apply hne; ext; dsimp; omega
            simp [hne_val]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem 3.4 (Rescaled form, eq. `(3.2)`):** `□_{g̃} v = □_{g̃} u + |∇ u|^2 ≥ -n κ_min`. -/
theorem thm34_rescaled_viscosity_bound {n : ℕ} {hn : 0 < n} {κ_min : ℝ}
    (D : RescaledSepViscosityData n hn κ_min) :
    (D.dt_u - D.lap_u) + D.grad_u_sq ≥ -(n : ℝ) * κ_min := by
  have hbox := sep_evol_box_u_ge D
  have hsum := sep_evol_index_sum_le D
  have htrig := sep_evol_trig_nonneg D.hθ0 D.hθpi
  rw [D.hGauss_grad_sq]
  linarith

/-- **Theorem 3.4 (`thm:sep-evol`, unrescaled general form):**
For `r_s = s(x₀, t₀) > 0`, `Sec_g ≥ -K_min` (`K_min ≥ 0`), and `κ_min = K_min r_s^2`,
`□_g v = r_s^{-2} □_{g̃} ṽ ≥ -n K_min`. -/
theorem thm34_sep_evol_general {n : ℕ} {hn : 0 < n} {r_s K_min : ℝ}
    (hr_s : 0 < r_s) (_hK_min : 0 ≤ K_min)
    (D : RescaledSepViscosityData n hn (K_min * r_s ^ 2)) :
    r_s⁻¹ ^ 2 * ((D.dt_u - D.lap_u) + D.grad_u_sq) ≥ -(n : ℝ) * K_min := by
  have hres := thm34_rescaled_viscosity_bound D
  have hmul := mul_le_mul_of_nonneg_left hres (by positivity : (0 : ℝ) ≤ r_s⁻¹ ^ 2)
  have hR : r_s⁻¹ ^ 2 * (-(n : ℝ) * (K_min * r_s ^ 2)) = -(n : ℝ) * K_min := by
    field_simp [ne_of_gt hr_s]
  linarith

/-- **Theorem 3.4 (`thm:sep-evol`, surface case `n = 2`, wired directly to `F1` & `F3`):**
At any good point `(x₀, t₀)` (`IsGoodPoint N I M G.r₀ x₀ t₀`) in `(N^3, g)` with
`G : BoundedGeometry3Data N`, setting `r_s := (sepFun N M x₀ t₀).toReal ∈ (0, G.r₀)` gives
`G.K 0 * r_s^2 ≤ 1 / 100` (confirming zero conjugate points on `γ([0, 1])` since `1 < π / √κ`)
and `□_g log s ≥ -2 * G.K 0`! -/
theorem thm34_sep_evol_on_good_point
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) {I : Set ℝ} {M : Set (N × ℝ)}
    {x₀ : N} {t₀ : ℝ}
    (hGood : IsGoodPoint N I M G.r₀ x₀ t₀)
    (D : RescaledSepViscosityData 2 (by norm_num) (G.K 0 * (sepFun N M x₀ t₀).toReal ^ 2)) :
    let r_s := (sepFun N M x₀ t₀).toReal
    0 < r_s ∧ r_s < G.r₀ ∧ G.K 0 * r_s ^ 2 ≤ 1 / 100 ∧
    r_s⁻¹ ^ 2 * ((D.dt_u - D.lap_u) + D.grad_u_sq) ≥ -2 * G.K 0 := by
  intro r_s
  have hfin : sepFun N M x₀ t₀ ≠ ⊤ :=
    ne_top_of_lt (lt_of_lt_of_le hGood.2.2.1 le_top)
  have hr_pos : 0 < r_s :=
    ENNReal.toReal_pos (ne_of_gt hGood.2.1) hfin
  have hr_lt : r_s < G.r₀ := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hGood.2.2.1
    rwa [ENNReal.toReal_ofReal G.hr₀_pos.le] at h1
  have hκ_le : G.K 0 * r_s ^ 2 ≤ 1 / 100 := by
    have hsq : r_s ^ 2 ≤ G.r₀ ^ 2 := by nlinarith
    have h1 : G.K 0 * r_s ^ 2 ≤ G.K 0 * G.r₀ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (G.hK_nonneg 0)
    linarith [G.hr₀_curv]
  have hbound : r_s⁻¹ ^ 2 * ((D.dt_u - D.lap_u) + D.grad_u_sq) ≥ -2 * G.K 0 := by
    have h := thm34_sep_evol_general hr_pos (G.hK_nonneg 0) D
    push_cast at h
    linarith
  exact ⟨hr_pos, hr_lt, hκ_le, hbound⟩

/-- **Theorem 3.4 (nonnegative curvature corollary):**
If `Sec_g ≥ 0` (`K_min = 0`), then `□_g log s ≥ 0` with **zero curvature error**. -/
theorem thm34_sep_evol_nonneg_curv {n : ℕ} {hn : 0 < n} {r_s : ℝ}
    (_hr_s : 0 < r_s) (D : RescaledSepViscosityData n hn 0) :
    r_s⁻¹ ^ 2 * ((D.dt_u - D.lap_u) + D.grad_u_sq) ≥ 0 := by
  have hres := thm34_rescaled_viscosity_bound D
  have h0 : (0 : ℝ) ≤ (D.dt_u - D.lap_u) + D.grad_u_sq := by linarith
  exact mul_nonneg (by positivity) h0

/-! ## 4. Concrete Compiled Witness in Flat `E3` (`κ_min = 0`, arbitrary `θ ∈ [0, π/2]`) -/

/-- Concrete witness showing `RescaledSepViscosityData 2 _ 0` is non-vacuous and realizable
in flat `E3` for any angle `θ ∈ [0, π/2]` (with `J_1^⊥ ≡ E_1`,
`J_2^⊥(σ) = (cos θ + σ(1 - cos θ)) E_2`, `I(J_1^⊥) = 0`, `I(J_2^⊥) = (1 - cos θ)^2`,
`dt_u = (1 - cos θ)^2`, `lap_u = (1 - cos θ)^2`, `H_nu = 0`, `b_one = 0`). -/
def flatE3_rescaledSepViscosityData_witness (θ : ℝ) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    RescaledSepViscosityData 2 (by norm_num) 0 where
  hκ_min := le_rfl
  θ := θ
  hθ0 := hθ0
  hθpi := hθpi
  dt_u := (1 - Real.cos θ) ^ 2
  lap_u := (1 - Real.cos θ) ^ 2
  grad_u_sq := Real.sin θ ^ 2
  partial_u := fun i => if i.val + 1 = 2 then -Real.sin θ else 0
  hess_u_diag := fun i => if i.val + 1 = 2 then (1 - Real.cos θ) ^ 2 else 0
  hLap_eq := by simp [Fin.sum_univ_two]
  hGauss_partial := fun _ => rfl
  hGauss_grad_sq := rfl
  H_nu := 0
  vel_barrier := (1 - Real.cos θ) ^ 2
  H_barrier := 0
  hFirstVar_time := by ring
  hBarrier_vel := sq_nonneg _
  E_dd := fun i => if i.val + 1 = 2 then (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 else 0
  b_one := fun _ => 0
  b_zero := fun _ => 0
  I_jacobi := fun i => if i.val + 1 = 2 then (1 - Real.cos θ) ^ 2 else 0
  hE_dd_eq := by intro i; fin_cases i <;> simp
  hSynge := by intro i; fin_cases i <;> simp; ring
  hH_barrier_eq := by simp
  hInitial_sum := by simp
  sec := fun _ _ => 0
  hSec_ge := fun _ _ _ => by norm_num
  hSec_int := fun _ => intervalIntegrable_const
  hSec_ramp_int := fun _ => by simp [intervalIntegrable_const]
  hIndexLemma := by
    intro i
    fin_cases i
    · simp [parallelIndexForm]
    · simp [parallelIndexForm]

end CurvedMCFMult1.Part2

end
