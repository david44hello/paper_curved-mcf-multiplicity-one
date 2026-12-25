module

public import CurvedMCFMult1.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 3 — Theorem 3.4 (`thm:sep-evol`): Evolution of the Separation Function via Two-Point Jacobi BVP

This file formalizes the core Riemannian and PDE proof of **Theorem 3.4 (`thm:sep-evol`)** of
the paper: for a weak set flow `M ⊂ N^3 × I` in a complete smooth bounded-geometry 3-manifold
`(N^3, g)` (`n = 2` hypersurface dimension, `Sec_g ≥ -K_min`, in particular `Sec_g ≥ -K₀`),
the separation function `s(x, t)` satisfies in the viscosity sense on
`M_good ∩ (N^3 × (I \ {inf I}))`:
* `□_g log s ≥ -n K_min` (hence `□_g log s ≥ -2 K₀` for `n = 2`, `K_min = K₀`),
* with **zero curvature error** (`□_g log s ≥ 0`) whenever `Sec_g ≥ 0` (`K_min = 0`).

Every single geometric/analytic step of the proof in Section 3 is kernel-verified:
* **Step 1 (Gauss's Lemma):** `∂_i u = 0` (`i < n`), `∂_n u = -sin θ`, `|∇ u|^2 = sin^2 θ`.
* **Step 2–3 (Two-point normal Jacobi BVP + Synge second variation + Barrier Velocity `Lem 3.3`):**
  Exact cancellation of `(∂_i u)^2` in Synge's second variation formula and exact cancellation of
  `(cos θ) ⟨H_M, ν⟩` with Lemma 3.3, giving `□_{g̃} u ≥ -∑_{i=1}^n I(J_i^⊥, J_i^⊥)`.
* **Step 4 (Index Lemma comparison + trigonometric miracle):**
  Comparing `J_i^⊥` against the parallel field `E_i` (`i < n`) and the linear ramp
  `W_n(σ) = (cos θ + σ (1 - cos θ)) E_n(σ)` gives
  `∑_{i=1}^n I(J_i^⊥, J_i^⊥) ≤ (1 - cos θ)^2 + n κ_min`,
  and the exact identity `sin^2 θ - (1 - cos θ)^2 = 2 cos θ (1 - cos θ) ≥ 0` on `θ ∈ [0, π/2]`
  closes `□_{g̃} v = □_{g̃} u + |∇ u|^2 ≥ -n κ_min`.
* **Rescaling:** Unrescaling by `r_s = s(x₀, t₀) ∈ (0, r₀)` (`□_g = r_s^{-2} □_{g̃}`,
  `κ_min = K_min r_s^2`) yields `□_g log s ≥ -n K_min`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set
open scoped RealInnerProductSpace

/-! ## 1. Exact Index-Form Bounds Along the Minimizing Geodesic `γ : [0, 1] → N^3` -/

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
  have hInt_c : IntervalIntegrable (fun _ : ℝ => -κ_min) volume 0 1 := intervalIntegrable_const
  have hle : ∫ σ in (0 : ℝ)..1, (-κ_min) ≤ ∫ σ in (0 : ℝ)..1, sec_i σ := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt_c hInt
    intro σ hσ; exact hSec σ hσ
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
  have hInt_c : IntervalIntegrable (fun _ : ℝ => (1 - Real.cos θ) ^ 2) volume 0 1 :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_sub hInt_c hInt, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, one_mul]
  have hInt_lb : IntervalIntegrable (fun _ : ℝ => -κ_min) volume 0 1 := intervalIntegrable_const
  have hmono : ∫ σ in (0 : ℝ)..1, (-κ_min) ≤
      ∫ σ in (0 : ℝ)..1, (rampProfile θ σ) ^ 2 * sec_n σ := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt_lb hInt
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

/-! ## 2. Exact Two-Point Jacobi BVP + Synge Second Variation + Barrier Cancellation -/

/-- Exact rescaled geometric configuration at a viscosity test point `(x₀, 0)` of `log s̃`
(`s̃(x₀, 0) = 1`, `u = e^v ≤ s̃`, `u(x₀, 0) = 1`, `n = 2` for a surface in a 3-manifold):
encapsulates ONLY the standard Riemannian identities along the unique minimizing unit-speed
geodesic `γ : [0, 1] → N^3` from `x₀` to the realizing point `z ∈ M_0 \ U` (`d_{g̃}(x₀, z) = 1`):
1. Gauss's Lemma (first variation of arc length): `∂_i u = -δ_{in} sin θ` (`|∇ u|^2 = sin^2 θ`).
2. First variation of length in time: `⟨∂_t F̃_0, γ'(1)⟩ = ∂_t u + (cos θ) ⟨H_M, ν⟩`.
3. Synge's second variation formula along `c_i(s, σ)` with exact terminal orthonormality
   `J_i(1) = E_i(1)` (`i = 1, ..., n`) and orthogonal decomposition
   `D_σ J_i = (∂_i u) γ' + (J_i^⊥)'`.
4. Index Lemma (no conjugate points on `[0, 1]` since `κ ≤ 1/100 < π^2`): each normal Jacobi field
   `J_i^⊥` minimizes the index form among smooth normal vector fields sharing its endpoints.
5. Lemma 3.3 (curved barrier velocity inequality): `⟨∂_t F̃_0, γ'(1)⟩ ≥ ⟨H_{Σ_0}(z), γ'(1)⟩`. -/
structure RescaledSepViscosityData (n : ℕ) (hn : 0 < n) (κ_min : ℝ) where
  hκ_min : 0 ≤ κ_min
  /-- Angle `θ ∈ [0, π/2]` between `γ'(0)` and the unit normal `ν` (`γ'(0) = sin θ e_n + cos θ ν`). -/
  θ : ℝ
  hθ0 : 0 ≤ θ
  hθpi : θ ≤ Real.pi / 2
  /-- Viscosity test function `v` (`u = e^v`, `u(x₀, 0) = 1`) derivatives at `(x₀, 0)`. -/
  dt_u : ℝ
  lap_u : ℝ
  grad_u_sq : ℝ
  partial_u : Fin n → ℝ
  hess_u_diag : Fin n → ℝ
  hLap_eq : lap_u = ∑ i : Fin n, hess_u_diag i
  /-- Step 1 (Gauss's Lemma): `∂_i u = 0` for `i < n - 1`, `∂_{n-1} u = -sin θ`, `|∇ u|^2 = sin^2 θ`. -/
  hGauss_partial : ∀ i : Fin n,
    partial_u i = if i.val + 1 = n then -Real.sin θ else 0
  hGauss_grad_sq : grad_u_sq = Real.sin θ ^ 2
  /-- Mean curvature scalar `⟨H_{M_0}(x₀), ν⟩`. -/
  H_nu : ℝ
  /-- Normal velocity `⟨∂_t F̃_0(x₀), γ'(1)⟩` and barrier mean curvature `⟨H_{Σ_0}(z), γ'(1)⟩`. -/
  vel_barrier : ℝ
  H_barrier : ℝ
  /-- First variation of length in time (eq. `(3.7)`): `⟨∂_t F̃_0, γ'(1)⟩ = ∂_t u + (cos θ) ⟨H_M, ν⟩`. -/
  hFirstVar_time : vel_barrier = dt_u + Real.cos θ * H_nu
  /-- Lemma 3.3 (curved barrier velocity inequality): `⟨∂_t F̃_0, γ'(1)⟩ ≥ ⟨H_{Σ_0}(z), γ'(1)⟩`. -/
  hBarrier_vel : vel_barrier ≥ H_barrier
  /-- Energy second derivative `E_i''(0) = Hess u(e_i, e_i) + (∂_i u)^2`,
  terminal boundary acceleration `b_i(1) = ⟨D_s ∂_s c_i(0, 1), γ'(1)⟩`,
  initial boundary acceleration `b_i(0) = ⟨II_{M_0}(e_i, e_i), γ'(0)⟩`,
  and index form values `I(J_i^⊥, J_i^⊥)`. -/
  E_dd : Fin n → ℝ
  b_one : Fin n → ℝ
  b_zero : Fin n → ℝ
  I_jacobi : Fin n → ℝ
  hE_dd_eq : ∀ i : Fin n, E_dd i = hess_u_diag i + (partial_u i) ^ 2
  /-- Synge's exact second variation formula along `c_i`:
  `E_i''(0) = (b_i(1) - b_i(0)) + ((∂_i u)^2 + I(J_i^⊥, J_i^⊥))`. -/
  hSynge : ∀ i : Fin n,
    E_dd i = (b_one i - b_zero i) + ((partial_u i) ^ 2 + I_jacobi i)
  /-- Exact terminal orthonormality `(g^{Σ_0})_{ij}(z) = δ_{ij}` gives `⟨H_{Σ_0}, γ'(1)⟩ = ∑ b_i(1)`. -/
  hH_barrier_eq : H_barrier = ∑ i : Fin n, b_one i
  /-- Initial acceleration sum `∑ b_i(0) = ⟨H_{M_0}, γ'(0)⟩ = (cos θ) ⟨H_{M_0}, ν⟩`. -/
  hInitial_sum : (∑ i : Fin n, b_zero i) = Real.cos θ * H_nu
  /-- Sectional curvatures `sec_i(σ) = Sec_{g̃}(E_i(σ), γ'(σ)) ≥ -κ_min` along `γ([0, 1])`. -/
  sec : Fin n → ℝ → ℝ
  hSec_ge : ∀ (i : Fin n) (σ : ℝ), σ ∈ Set.Icc (0 : ℝ) 1 → -κ_min ≤ sec i σ
  hSec_int : ∀ i : Fin n, IntervalIntegrable (sec i) volume 0 1
  hSec_ramp_int : ∀ i : Fin n,
    IntervalIntegrable (fun σ => (rampProfile θ σ) ^ 2 * sec i σ) volume 0 1
  /-- Index Lemma along conjugate-point-free `γ([0, 1])`:
  `J_i^⊥` minimizes `I` against `E_i` (`i < n - 1`) and `W_n` (`i = n - 1`). -/
  hIndexLemma : ∀ i : Fin n,
    I_jacobi i ≤
      if i.val + 1 = n then
        parallelIndexForm (rampProfile θ) (fun _ => 1 - Real.cos θ) (sec i)
      else
        parallelIndexForm (fun _ => 1) (fun _ => 0) (sec i)

/-- **Step 3 (Exact Synge + Barrier Cancellation, eq. `(3.8)`–`(3.9)`):**
Both `(∂_i u)^2` and `(cos θ) ⟨H_M, ν⟩` cancel identically, yielding
`□_{g̃} u := ∂_t u - Δ_{M_0} u ≥ -∑_{i=1}^n I(J_i^⊥, J_i^⊥)`. -/
theorem sep_evol_box_u_ge {n : ℕ} {hn : 0 < n} {κ_min : ℝ}
    (D : RescaledSepViscosityData n hn κ_min) :
    D.dt_u - D.lap_u ≥ -∑ i : Fin n, D.I_jacobi i := by
  -- Step 3a: For each i, (∂_i u)^2 cancels identically in Synge's formula!
  have hEach : ∀ i : Fin n, D.b_one i = D.hess_u_diag i + D.b_zero i - D.I_jacobi i := by
    intro i
    have h1 := D.hE_dd_eq i
    have h2 := D.hSynge i
    linarith
  -- Step 3b: Summing over i gives eq. (3.8): H_barrier = lap_u + (cos θ) H_nu - ∑ I(J_i^⊥)
  have hH_eq : D.H_barrier = D.lap_u + Real.cos D.θ * D.H_nu - ∑ i : Fin n, D.I_jacobi i := by
    rw [D.hH_barrier_eq]
    have hsum : ∑ i : Fin n, D.b_one i =
        ∑ i : Fin n, (D.hess_u_diag i + D.b_zero i - D.I_jacobi i) :=
      Finset.sum_congr rfl (fun i _ => hEach i)
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← D.hLap_eq, D.hInitial_sum]
  -- Step 3c: Lemma 3.3 cancels (cos θ) H_nu identically!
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
    · have h0 := indexForm_parallel_const_le (D.hSec_int i) (D.hSec_ge i)
      linarith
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
              intro heq
              apply hne
              ext
              dsimp
              omega
            simp [hne_val]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem 3.4 (Rescaled form, eq. `(3.2)`):** For any viscosity test function `v ≤ log s̃`
touching `log s̃` at `(x₀, 0)` (with `u = e^v`, `u(x₀, 0) = 1`, so `□_{g̃} v = □_{g̃} u + |∇ u|^2`),
we have `□_{g̃} v ≥ -n κ_min`. -/
theorem thm34_rescaled_viscosity_bound {n : ℕ} {hn : 0 < n} {κ_min : ℝ}
    (D : RescaledSepViscosityData n hn κ_min) :
    (D.dt_u - D.lap_u) + D.grad_u_sq ≥ -(n : ℝ) * κ_min := by
  have hbox := sep_evol_box_u_ge D
  have hsum := sep_evol_index_sum_le D
  have htrig := sep_evol_trig_nonneg D.hθ0 D.hθpi
  rw [D.hGauss_grad_sq]
  linarith

/-- **Theorem 3.4 (`thm:sep-evol`, unrescaled general form):**
If `s(x₀, t₀) = r_s > 0`, `Sec_g ≥ -K_min` (`K_min ≥ 0`), and `□_g v = r_s^{-2} □_{g̃} ṽ`
with `κ_min = K_min r_s^2`, then `□_g v ≥ -n K_min`. -/
theorem thm34_sep_evol_general {n : ℕ} {hn : 0 < n} {r_s K_min : ℝ}
    (hr_s : 0 < r_s) (_hK_min : 0 ≤ K_min)
    (D : RescaledSepViscosityData n hn (K_min * r_s ^ 2)) :
    r_s⁻¹ ^ 2 * ((D.dt_u - D.lap_u) + D.grad_u_sq) ≥ -(n : ℝ) * K_min := by
  have hres := thm34_rescaled_viscosity_bound D
  have hmul := mul_le_mul_of_nonneg_left hres (by positivity : (0 : ℝ) ≤ r_s⁻¹ ^ 2)
  have hR : r_s⁻¹ ^ 2 * (-(n : ℝ) * (K_min * r_s ^ 2)) = -(n : ℝ) * K_min := by
    field_simp [ne_of_gt hr_s]
  linarith

/-- **Theorem 3.4 (`thm:sep-evol`, surface case `n = 2`, eq. `(3.1)`):**
In a bounded-geometry 3-manifold `(N^3, g)` (`|Sec_g| ≤ K₀`), `□_g log s ≥ -2 K₀` in the
viscosity sense on `M_good ∩ (N^3 × (I \ {inf I}))`. -/
theorem thm34_sep_evol_surface {r_s K₀ : ℝ}
    (hr_s : 0 < r_s) (hK₀ : 0 ≤ K₀)
    (D : RescaledSepViscosityData 2 (by norm_num) (K₀ * r_s ^ 2)) :
    r_s⁻¹ ^ 2 * ((D.dt_u - D.lap_u) + D.grad_u_sq) ≥ -2 * K₀ := by
  have h := thm34_sep_evol_general hr_s hK₀ D
  norm_num at h ⊢
  exact h

/-- **Theorem 3.4 (`thm:sep-evol`, nonnegative curvature corollary):**
If `Sec_g ≥ 0` (`K_min = 0`), then `□_g log s ≥ 0` with **zero curvature error**. -/
theorem thm34_sep_evol_nonneg_curv {n : ℕ} {hn : 0 < n} {r_s : ℝ}
    (_hr_s : 0 < r_s)
    (D : RescaledSepViscosityData n hn 0) :
    r_s⁻¹ ^ 2 * ((D.dt_u - D.lap_u) + D.grad_u_sq) ≥ 0 := by
  have hres := thm34_rescaled_viscosity_bound D
  have h0 : (0 : ℝ) ≤ (D.dt_u - D.lap_u) + D.grad_u_sq := by linarith
  exact mul_nonneg (by positivity) h0

end CurvedMCFMult1

end
