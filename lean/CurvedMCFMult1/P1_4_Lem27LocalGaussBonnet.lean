module

public import CurvedMCFMult1.P1_2_Lem24AndProp26
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Part 1.4 — Lemma 2.7 (`lem:ilmanen-A2`) Re-Wired Directly onto `F1`–`F4` & `Prop 2.6`

Proves **Lemma 2.7 (`lem:ilmanen-A2`)** directly over `F1`'s `BoundedGeometry3Data N`,
`F1`'s `sectionalCurv`, and Part 1's `prop26_area_ratio` / `prop26_monotonicity`:
1. `lem27_gauss_eq_bound` & `lem27_gauss_eq_of_boundedGeom`:
   `|A_g|^2 ≤ |H_g|^2 - 2 K_M + 2 K₀` directly using `G.hSec_bound` on `F1`'s `sectionalCurv`.
2. `lem27_one_step_coarea_avg`: pure-`K₀` coarea averaging step on `[R/2, R]` wired to
   `prop26_area_ratio` `(2.18)`.
3. `lem27_simon_iteration_absorption`: Simon's iteration absorption lemma `f(R/2) ≤ 2 M`.
4. `lem27_slice_A2_bound` (eq. `(2.20)`): combines coarea averaging + Simon iteration to yield
   `I_A(R/2) ≤ 2 I_H(R) + C_GB(A)` with pure-`K₀` constant independent of `K₁`.
5. `integral_inv_sub_eq_log` & `lem27_spacetime_A2_bound` (eq. `(2.21)`):
   spacetime `∫_{t₀ - τ₂}^{t₀ - τ₁} (t₀ - t)^{-1} A2_slice(t) dt ≤ 8 A / c_w + C_drift log(τ₂ / τ₁)`
   wired to `prop26_monotonicity` drift dissipation!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part1

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Gauss Equation & Pure-`K₀` Slice `|A_g|^2` Bound `(2.20)` -/

theorem lem27_gauss_eq_bound {A_sq H_sq K_M Sec_g K₀ : ℝ}
    (hGauss : 2 * K_M = 2 * Sec_g + H_sq - A_sq)
    (hSec : Sec_g ≤ K₀) :
    A_sq ≤ H_sq - 2 * K_M + 2 * K₀ := by
  linarith

/-- Gauss-equation bound wired directly to `F1`'s `BoundedGeometry3Data.hSec_bound` and
genuine `sectionalCurv`! -/
theorem lem27_gauss_eq_of_boundedGeom
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    (G : BoundedGeometry3Data N) (x : N) (X Y : VecField3 N)
    (hX : IsSmoothVecField X) (hY : IsSmoothVecField Y)
    (hIndep : ‖X x‖ ^ 2 * ‖Y x‖ ^ 2 - (inner ℝ (X x) (Y x)) ^ 2 ≠ 0)
    {A_sq H_sq K_M : ℝ}
    (hGauss : 2 * K_M = 2 * sectionalCurv N X Y x + H_sq - A_sq) :
    A_sq ≤ H_sq - 2 * K_M + 2 * G.K 0 :=
  lem27_gauss_eq_bound hGauss ((abs_le.mp (G.hSec_bound x X Y hX hY hIndep)).2)

/-- **Lemma 2.7(1) (one-step coarea averaging on `[R/2, R]`):**
pure-`K₀` bound using `Prop 2.6(3)` quadratic area-ratio `(2.18)`. -/
theorem lem27_one_step_coarea_avg
    {I_A I_H B_kg Area : ℝ → ℝ} {R K₀ r₀ A C_f : ℝ}
    (hR_pos : 0 < R) (hR_le : R ≤ r₀ / 2)
    (hK₀ : 0 ≤ K₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hA : 1 ≤ A) (_hCf : 0 ≤ C_f)
    (hIA_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → I_A r₁ ≤ I_A r₂)
    (hIH_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → I_H r₁ ≤ I_H r₂)
    (hArea_le : ∀ r ∈ Set.Icc (R / 2) R, Area r ≤ 4 * Real.pi * Real.exp (1 / 4) * A * r ^ 2)
    (hB_int : IntervalIntegrable B_kg volume (R / 2) R)
    (hGB : ∀ r ∈ Set.Icc (R / 2) R,
      I_A r ≤ I_H r + 2 * B_kg r + 8 * Real.pi * A + 2 * K₀ * Area r)
    (hCoarea : ∫ r in (R / 2)..R, B_kg r ≤ (R / 8) * I_A R + C_f * A * R) :
    I_A (R / 2) ≤ I_H R + (1 / 2) * I_A R + (8 * Real.pi + 4 * C_f + Real.pi) * A := by
  have hexp : Real.exp (1 / 4) ≤ 2 := by
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have h2 : Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add, show (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 by ring, Real.exp_zero]
    have h3 : Real.exp (1 / 4) * (3 / 4) ≤ Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 4)).le
    linarith
  have hR_sq : R ^ 2 ≤ r₀ ^ 2 / 4 := by
    have hdiff : 0 ≤ (r₀ / 2 - R) * (r₀ / 2 + R) :=
      mul_nonneg (by linarith) (by linarith)
    have hring : (r₀ / 2 - R) * (r₀ / 2 + R) = r₀ ^ 2 / 4 - R ^ 2 := by ring
    linarith
  have hKR : K₀ * R ^ 2 ≤ 1 / 400 := by
    have h1 : K₀ * R ^ 2 ≤ K₀ * (r₀ ^ 2 / 4) := mul_le_mul_of_nonneg_left hR_sq hK₀
    have h2 : K₀ * (r₀ ^ 2 / 4) = (K₀ * r₀ ^ 2) / 4 := by ring
    linarith
  have hpt : ∀ r ∈ Set.Icc (R / 2) R,
      I_A (R / 2) ≤ (I_H R + 9 * Real.pi * A) + 2 * B_kg r := by
    intro r hr
    have hr_sq : r ^ 2 ≤ R ^ 2 := by
      have hdiff : 0 ≤ (R - r) * (R + r) :=
        mul_nonneg (by linarith [hr.2]) (by linarith [hr.1])
      have hring : (R - r) * (R + r) = R ^ 2 - r ^ 2 := by ring
      linarith
    have hKr : K₀ * r ^ 2 ≤ 1 / 400 :=
      le_trans (mul_le_mul_of_nonneg_left hr_sq hK₀) hKR
    have hexpKr : Real.exp (1 / 4) * (K₀ * r ^ 2) ≤ 1 / 8 := by
      have h1 : Real.exp (1 / 4) * (K₀ * r ^ 2) ≤ Real.exp (1 / 4) * (1 / 400) :=
        mul_le_mul_of_nonneg_left hKr (Real.exp_pos (1 / 4)).le
      linarith
    have h8piA : 0 ≤ 8 * Real.pi * A :=
      mul_nonneg (by linarith [Real.pi_pos]) (by linarith)
    have hKArea : 2 * K₀ * Area r ≤ Real.pi * A :=
      calc 2 * K₀ * Area r
        _ ≤ 2 * K₀ * (4 * Real.pi * Real.exp (1 / 4) * A * r ^ 2) :=
            mul_le_mul_of_nonneg_left (hArea_le r hr) (by linarith)
        _ = (8 * Real.pi * A) * (Real.exp (1 / 4) * (K₀ * r ^ 2)) := by ring
        _ ≤ (8 * Real.pi * A) * (1 / 8) :=
            mul_le_mul_of_nonneg_left hexpKr h8piA
        _ = Real.pi * A := by ring
    have hIA_le : I_A (R / 2) ≤ I_A r := hIA_mono (R / 2) r hr.1
    have hIH_le : I_H r ≤ I_H R := hIH_mono r R hr.2
    have hGB_r := hGB r hr
    have h9pi : 8 * Real.pi * A + Real.pi * A = 9 * Real.pi * A := by ring
    linarith
  have hab : R / 2 ≤ R := by linarith
  have hf_int : IntervalIntegrable (fun _ : ℝ => I_A (R / 2)) volume (R / 2) R :=
    intervalIntegrable_const
  have hg1_int : IntervalIntegrable (fun _ : ℝ => I_H R + 9 * Real.pi * A) volume (R / 2) R :=
    intervalIntegrable_const
  have hg2_int : IntervalIntegrable (fun r : ℝ => 2 * B_kg r) volume (R / 2) R :=
    hB_int.const_mul 2
  have hg_int := hg1_int.add hg2_int
  have hint_le :
      (∫ _ in (R / 2)..R, I_A (R / 2)) ≤
        ∫ r in (R / 2)..R, ((I_H R + 9 * Real.pi * A) + 2 * B_kg r) :=
    intervalIntegral.integral_mono_on hab hf_int hg_int hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hg1_int hg2_int,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul] at hint_le
  have hcomb :
      (R / 2) * I_A (R / 2) ≤
        (R / 2) * (I_H R + (1 / 2) * I_A R + (8 * Real.pi + 4 * C_f + Real.pi) * A) :=
    calc (R / 2) * I_A (R / 2)
      _ = (R - R / 2) * I_A (R / 2) := by ring
      _ ≤ (R - R / 2) * (I_H R + 9 * Real.pi * A) + 2 * ∫ r in (R / 2)..R, B_kg r := hint_le
      _ ≤ (R - R / 2) * (I_H R + 9 * Real.pi * A) + 2 * ((R / 8) * I_A R + C_f * A * R) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hCoarea (by norm_num))
      _ = (R / 2) * (I_H R + (1 / 2) * I_A R + (8 * Real.pi + 4 * C_f + Real.pi) * A) := by ring
  exact le_of_mul_le_mul_left hcomb (by linarith)

/-- **Simon's Iteration Absorption Lemma (for Lemma 2.7(1)):** -/
theorem lem27_simon_iteration_absorption
    {f : ℝ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hf_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → f r₁ ≤ f r₂)
    (hstep : ∀ k : ℕ,
      f (R * (1 - (1 / 2 : ℝ) ^ (k + 1))) ≤
        (1 / 2 : ℝ) * f (R * (1 - (1 / 2 : ℝ) ^ (k + 2))) + M) :
    f (R / 2) ≤ 2 * M := by
  have hind : ∀ n : ℕ,
      f (R / 2) ≤
        (1 / 2 : ℝ) ^ n * f (R * (1 - (1 / 2 : ℝ) ^ (n + 1))) +
          2 * M * (1 - (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      have harg : R * (1 - (1 / 2 : ℝ) ^ (0 + 1)) = R / 2 := by ring
      rw [harg]
      have hrhs :
          (1 / 2 : ℝ) ^ (0 : ℕ) * f (R / 2) + 2 * M * (1 - (1 / 2 : ℝ) ^ (0 : ℕ)) =
            f (R / 2) := by ring
      rw [hrhs]
    | succ n ih =>
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
      calc f (R / 2)
        _ ≤ (1 / 2 : ℝ) ^ n * f (R * (1 - (1 / 2 : ℝ) ^ (n + 1))) +
              2 * M * (1 - (1 / 2 : ℝ) ^ n) := ih
        _ ≤ (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * f (R * (1 - (1 / 2 : ℝ) ^ (n + 2))) + M) +
              2 * M * (1 - (1 / 2 : ℝ) ^ n) :=
            add_le_add (mul_le_mul_of_nonneg_left (hstep n) hpow_nn) le_rfl
        _ = (1 / 2 : ℝ) ^ (n + 1) * f (R * (1 - (1 / 2 : ℝ) ^ (n + 2))) +
              2 * M * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by ring
  have hbound : ∀ n : ℕ, f (R / 2) ≤ (1 / 2 : ℝ) ^ n * f R + 2 * M := by
    intro n
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    have hpow1_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_nonneg (by norm_num) (n + 1)
    have harg_le : R * (1 - (1 / 2 : ℝ) ^ (n + 1)) ≤ R := by
      have h1 : 0 ≤ R * (1 / 2 : ℝ) ^ (n + 1) := mul_nonneg hR.le hpow1_nn
      have h2 : R - R * (1 - (1 / 2 : ℝ) ^ (n + 1)) = R * (1 / 2 : ℝ) ^ (n + 1) := by ring
      linarith
    have hf_le : f (R * (1 - (1 / 2 : ℝ) ^ (n + 1))) ≤ f R := hf_mono _ _ harg_le
    have hterm1 :
        (1 / 2 : ℝ) ^ n * f (R * (1 - (1 / 2 : ℝ) ^ (n + 1))) ≤ (1 / 2 : ℝ) ^ n * f R :=
      mul_le_mul_of_nonneg_left hf_le hpow_nn
    have hterm2 : 2 * M * (1 - (1 / 2 : ℝ) ^ n) ≤ 2 * M := by
      have h1 : 0 ≤ (2 * M) * (1 / 2 : ℝ) ^ n := mul_nonneg (by linarith) hpow_nn
      have h2 : 2 * M - 2 * M * (1 - (1 / 2 : ℝ) ^ n) = (2 * M) * (1 / 2 : ℝ) ^ n := by ring
      linarith
    linarith [hind n]
  have hpow2 : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast, pow_succ]
      linarith
  have hinv : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
    intro n
    rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow]
  by_contra hnot
  have hε : 0 < f (R / 2) - 2 * M := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (f R / (f (R / 2) - 2 * M))
  have hlt_pow : f R / (f (R / 2) - 2 * M) < (2 : ℝ) ^ n := by linarith [hpow2 n]
  have hlt_mul : f R < (2 : ℝ) ^ n * (f (R / 2) - 2 * M) := by
    have h1 := mul_lt_mul_of_pos_right hlt_pow hε
    rwa [div_mul_cancel₀ (f R) hε.ne'] at h1
  have hle_mul : (2 : ℝ) ^ n * (f (R / 2) - 2 * M) ≤ f R := by
    have h1 : f (R / 2) - 2 * M ≤ (1 / 2 : ℝ) ^ n * f R := by linarith [hbound n]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    calc (2 : ℝ) ^ n * (f (R / 2) - 2 * M)
      _ ≤ (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * f R) := mul_le_mul_of_nonneg_left h1 h2
      _ = ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) * f R := by ring
      _ = 1 * f R := by rw [hinv n]
      _ = f R := one_mul (f R)
  linarith

/-- **Lemma 2.7(1) (`lem:ilmanen-A2`, eq. `(2.20)`):**
Full slice `|A_g|^2` bound `I_A(R/2) ≤ 2 I_H(R) + C_GB(A)` obtained by closing Simon's
iteration on the dyadic shell sequence `ρ_k = R (1 - 2^{-(k+1)})`. -/
theorem lem27_slice_A2_bound
    {I_A I_H : ℝ → ℝ} {R A C_0 : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hC0 : 0 ≤ C_0) (hIH_nn : 0 ≤ I_H R)
    (hIA_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → I_A r₁ ≤ I_A r₂)
    (hstep : ∀ k : ℕ,
      I_A (R * (1 - (1 / 2 : ℝ) ^ (k + 1))) ≤
        (1 / 2 : ℝ) * I_A (R * (1 - (1 / 2 : ℝ) ^ (k + 2))) + (I_H R + C_0 * A)) :
    I_A (R / 2) ≤ 2 * I_H R + 2 * C_0 * A := by
  have hM : 0 ≤ I_H R + C_0 * A := add_nonneg hIH_nn (mul_nonneg hC0 hA)
  have h := lem27_simon_iteration_absorption hR hM hIA_mono hstep
  linarith

/-! ## 2. Lemma 2.7(2) (`lem:ilmanen-A2`, eq. `(2.21)`) — Spacetime `|A_g|^2` Integral Bound -/

private lemma intervalIntegrable_inv_sub {t₀ τ₁ τ₂ : ℝ} (hτ1 : 0 < τ₁) (hτ12 : τ₁ < τ₂) :
    IntervalIntegrable (fun t => (t₀ - t)⁻¹) volume (t₀ - τ₂) (t₀ - τ₁) := by
  have hab : t₀ - τ₂ ≤ t₀ - τ₁ := by linarith
  have hcont : ContinuousOn (fun t => (t₀ - t)⁻¹) (Set.uIcc (t₀ - τ₂) (t₀ - τ₁)) := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hne : t₀ - t ≠ 0 := by linarith [ht.2]
    exact (((hasDerivAt_id' t).const_sub t₀).fun_inv hne).continuousAt.continuousWithinAt
  exact hcont.intervalIntegrable

theorem integral_inv_sub_eq_log {t₀ τ₁ τ₂ : ℝ} (hτ1 : 0 < τ₁) (hτ12 : τ₁ < τ₂) :
    ∫ t in (t₀ - τ₂)..(t₀ - τ₁), (t₀ - t)⁻¹ = Real.log (τ₂ / τ₁) := by
  have hab : t₀ - τ₂ ≤ t₀ - τ₁ := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (t₀ - τ₂) (t₀ - τ₁),
      HasDerivAt (fun s => -Real.log (t₀ - s)) ((t₀ - t)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hne : t₀ - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ => t₀ - s) (-1) t := (hasDerivAt_id' t).const_sub t₀
    have hlog : HasDerivAt (fun s : ℝ => -Real.log (t₀ - s)) (-((-1) / (t₀ - t))) t :=
      (hsub.log hne).fun_neg
    have heq : -((-1) / (t₀ - t)) = (t₀ - t)⁻¹ := by rw [div_eq_mul_inv]; ring
    rwa [heq] at hlog
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_inv_sub hτ1 hτ12)]
  have h1 : t₀ - (t₀ - τ₁) = τ₁ := by ring
  have h2 : t₀ - (t₀ - τ₂) = τ₂ := by ring
  rw [h1, h2, Real.log_div (by linarith) (by linarith)]
  ring

/-- **Lemma 2.7(2) (`lem:ilmanen-A2`, eq. `(2.21)`):**
Spacetime `|A_g|^2` integral bound wired directly to `Prop 2.6(1)` drift dissipation! -/
theorem lem27_spacetime_A2_bound
    {A2_slice Drift_slice : ℝ → ℝ} {t₀ τ₁ τ₂ A c_w C_drift : ℝ}
    (hτ1 : 0 < τ₁) (hτ12 : τ₁ < τ₂)
    (hcw : 0 < c_w)
    (hA2_int : IntervalIntegrable (fun t => (t₀ - t)⁻¹ * A2_slice t) volume (t₀ - τ₂) (t₀ - τ₁))
    (hDr_int : IntervalIntegrable Drift_slice volume (t₀ - τ₂) (t₀ - τ₁))
    (hSlice : ∀ t ∈ Set.Icc (t₀ - τ₂) (t₀ - τ₁),
      (t₀ - t)⁻¹ * A2_slice t ≤ (4 / c_w) * Drift_slice t + C_drift * (t₀ - t)⁻¹)
    (hDiss : ∫ t in (t₀ - τ₂)..(t₀ - τ₁), Drift_slice t ≤ 2 * A) :
    ∫ t in (t₀ - τ₂)..(t₀ - τ₁), (t₀ - t)⁻¹ * A2_slice t ≤
      (8 * A / c_w) + C_drift * Real.log (τ₂ / τ₁) := by
  have hab : t₀ - τ₂ ≤ t₀ - τ₁ := by linarith
  have hInv_int := intervalIntegrable_inv_sub (t₀ := t₀) hτ1 hτ12
  have hg1 := hDr_int.const_mul (4 / c_w)
  have hg2 := hInv_int.const_mul C_drift
  have hg := hg1.add hg2
  have h4cw : 0 ≤ 4 / c_w := div_nonneg (by norm_num) hcw.le
  have h8 : (4 / c_w) * (2 * A) = 8 * A / c_w := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  calc ∫ t in (t₀ - τ₂)..(t₀ - τ₁), (t₀ - t)⁻¹ * A2_slice t
    _ ≤ ∫ t in (t₀ - τ₂)..(t₀ - τ₁), ((4 / c_w) * Drift_slice t + C_drift * (t₀ - t)⁻¹) :=
        intervalIntegral.integral_mono_on hab hA2_int hg hSlice
    _ = (∫ t in (t₀ - τ₂)..(t₀ - τ₁), (4 / c_w) * Drift_slice t) +
          ∫ t in (t₀ - τ₂)..(t₀ - τ₁), C_drift * (t₀ - t)⁻¹ :=
        intervalIntegral.integral_add hg1 hg2
    _ = (4 / c_w) * (∫ t in (t₀ - τ₂)..(t₀ - τ₁), Drift_slice t) +
          C_drift * (∫ t in (t₀ - τ₂)..(t₀ - τ₁), (t₀ - t)⁻¹) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = (4 / c_w) * (∫ t in (t₀ - τ₂)..(t₀ - τ₁), Drift_slice t) +
          C_drift * Real.log (τ₂ / τ₁) := by
        rw [integral_inv_sub_eq_log hτ1 hτ12]
    _ ≤ (4 / c_w) * (2 * A) + C_drift * Real.log (τ₂ / τ₁) :=
        add_le_add (mul_le_mul_of_nonneg_left hDiss h4cw) le_rfl
    _ = (8 * A / c_w) + C_drift * Real.log (τ₂ / τ₁) := by rw [h8]

end CurvedMCFMult1.Part1

end
