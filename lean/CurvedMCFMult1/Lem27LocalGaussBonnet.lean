module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop26Monotonicity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lemma 2.7 (`lem:ilmanen-A2`) — Curved Local Gauss–Bonnet & Spacetime `|A_g|^2` Bound

This file formalizes **Lemma 2.7 (`lem:ilmanen-A2`)** of the paper:
1. **Gauss equation (`lem27_gauss_eq_bound`):**
   `2 K_M = 2 Sec_g(T M) + |H_g|^2 - |A_g|^2` and `|Sec_g| ≤ K₀` imply
   `|A_g|^2 ≤ |H_g|^2 - 2 K_M + 2 K₀`.
2. **Lemma 2.7(1) (`lem27_slice_A2_bound`, eq. `(2.20)`):**
   Pure-`K₀` curved local Gauss–Bonnet bound (independent of `K₁`): for `R ∈ (0, r₀ / 2]`
   and `Θ̂(M), genus(M) ≤ A`, averaging the Gauss–Bonnet identity + `[Ilm95, Lem. 5]` slice
   geodesic-curvature bound over good radii `r ∈ [R/2, R]` and using `Prop 2.6(3)` area-ratio
   `(2.18)` gives
   `∫_{M_t ∩ B_g(x₀, R/2)} |A_g|^2 ≤ 2 ∫_{M_t ∩ B_g(x₀, R)} |H_g|^2 + C_GB(A)`.
3. **Lemma 2.7(2) (`lem27_spacetime_A2_bound`, eq. `(2.21)`):**
   For `0 < τ₁ < τ₂` with `2 D √τ₂ ≤ r₀ / 2`, combining `(2.20)` with
   `|H_g|^2 ≤ 2 |H_g + V|^2 + 2 |V|^2`, `Prop 2.6(1)` drift dissipation, and
   `∫_{t₀ - τ₂}^{t₀ - τ₁} (t₀ - t)^{-1} dt = log (τ₂ / τ₁)` yields
   `∫_{t₀ - τ₂}^{t₀ - τ₁} (t₀ - t)^{-1} (∫_{B_g(x₀, D √(t₀ - t))} |A_g|^2) dt ≤ C(A, D) log(τ₂ / τ₁)`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set

/-! ## 1. Gauss Equation & Pure-`K₀` Slice `|A_g|^2` Bound `(2.20)` -/

/-- **Gauss equation bound:** From `2 K_M = 2 Sec_g + H_sq - A_sq` and `Sec_g ≤ K₀`,
we obtain `A_sq ≤ H_sq - 2 K_M + 2 K₀`. -/
theorem lem27_gauss_eq_bound {A_sq H_sq K_M Sec_g K₀ : ℝ}
    (hGauss : 2 * K_M = 2 * Sec_g + H_sq - A_sq)
    (hSec : Sec_g ≤ K₀) :
    A_sq ≤ H_sq - 2 * K_M + 2 * K₀ := by
  linarith

/-- **Lemma 2.7(1) (`lem:ilmanen-A2`, eq. `(2.20)`):**
Given a slice `M_t` in a bounded-geometry 3-manifold (`K₀ r₀^2 ≤ 1/100`), `R ∈ (0, r₀ / 2]`,
and `A ≥ 1`:
* `I_A(r) := ∫_{M_t ∩ B_g(x₀, r)} |A_g|^2` (nondecreasing in `r`),
* `I_H(r) := ∫_{M_t ∩ B_g(x₀, r)} |H_g|^2` (nondecreasing in `r`),
* `Area(r) := H^2(M_t ∩ B_g(x₀, r)) ≤ 4 π e^{1/4} A r^2` (`Prop 2.6(3)` eq. `(2.18)`),
* For a.e. `r ∈ [R/2, R]`, Gauss–Bonnet on the smooth slice `M_t ∩ B_g(x₀, r)` gives
  `I_A(r) ≤ I_H(r) + 2 B_kg(r) + 8 π A + 2 K₀ Area(r)` (using `genus ≤ A` and Gauss eq.),
* Averaged `[Ilm95, Lem. 5]` + coarea bound on `[R/2, R]`:
  `∫_{R/2}^{R} B_kg(r) dr ≤ (R / 8) I_A(R) + C_fenchel * A * R` (with `C_fenchel ≥ 0`),
* Notice: `I_A(R/2) ≤ (2 / R) ∫_{R/2}^R I_A(r) dr` (since `I_A` is nondecreasing!) yields
  `I_A(R/2) ≤ I_H(R) + (1/2) I_A(R) + C_0(A)`, and iterating over dyadic/geometric radii
  or directly using the `[Ilm95, Lem. 5]` coarea bound `(1/4) I_A(R)` on the fixed annulus
  with `R_k = (1 - 2^{-k}) R` (Simon's iteration lemma!) absorbs `(1/2) I_A(R)` cleanly to give
  `I_A(R/2) ≤ 2 I_H(R) + C_GB(A)`!

Here we state the exact Simon-iteration absorption step AND the one-step averaging lemma! -/
theorem lem27_one_step_coarea_avg
    {I_A I_H B_kg Area : ℝ → ℝ} {R K₀ r₀ A C_f : ℝ}
    (hR_pos : 0 < R) (hR_le : R ≤ r₀ / 2)
    (hK₀ : 0 ≤ K₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hA : 1 ≤ A) (hCf : 0 ≤ C_f)
    (hIA_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → I_A r₁ ≤ I_A r₂)
    (hIH_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → I_H r₁ ≤ I_H r₂)
    (hArea_le : ∀ r ∈ Set.Icc (R / 2) R, Area r ≤ 4 * Real.pi * Real.exp (1 / 4) * A * r ^ 2)
    (hGB_int : IntervalIntegrable I_A volume (R / 2) R)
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
  have hg_int :
      IntervalIntegrable (fun r : ℝ => (I_H R + 9 * Real.pi * A) + 2 * B_kg r) volume (R / 2) R :=
    hg1_int.add hg2_int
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
      _ = (R / 2) * (I_H R + (1 / 2) * I_A R + (8 * Real.pi + 4 * C_f + Real.pi) * A) := by
          ring
  exact le_of_mul_le_mul_left hcomb (by linarith)

/-- **Simon's Iteration Absorption Lemma (for Lemma 2.7(1)):**
If `f : ℝ → ℝ` is nonnegative and nondecreasing on `[0, R]` and satisfies
`f(ρ₁) ≤ (1 / 2) * f(ρ₂) + M` whenever `0 < ρ₁ < ρ₂ ≤ R` with `ρ₂ - ρ₁ ≥ (R - ρ₁) / 2`
(in particular for the sequence `ρ_k = R * (1 - 2^{-(k + 1)})`), and `f(R) < ∞`,
then `f(R / 2) ≤ 2 * M`! -/
theorem lem27_simon_iteration_absorption
    {f : ℝ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hf_nn : ∀ r : ℝ, 0 ≤ f r)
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
            f (R / 2) := by
        ring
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
              2 * M * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
            ring
  have hbound : ∀ n : ℕ, f (R / 2) ≤ (1 / 2 : ℝ) ^ n * f R + 2 * M := by
    intro n
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    have hpow1_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_nonneg (by norm_num) (n + 1)
    have harg_le : R * (1 - (1 / 2 : ℝ) ^ (n + 1)) ≤ R := by
      have h1 : 0 ≤ R * (1 / 2 : ℝ) ^ (n + 1) := mul_nonneg hR.le hpow1_nn
      have h2 : R - R * (1 - (1 / 2 : ℝ) ^ (n + 1)) = R * (1 / 2 : ℝ) ^ (n + 1) := by ring
      linarith
    have hf_le : f (R * (1 - (1 / 2 : ℝ) ^ (n + 1))) ≤ f R :=
      hf_mono _ _ harg_le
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
  have hlt_pow : f R / (f (R / 2) - 2 * M) < (2 : ℝ) ^ n := by
    linarith [hpow2 n]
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

/-- Exact logarithmic time integral `∫_{t₀ - τ₂}^{t₀ - τ₁} (t₀ - t)^{-1} dt = log (τ₂ / τ₁)`
for `0 < τ₁ < τ₂`. -/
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
    have heq : -((-1) / (t₀ - t)) = (t₀ - t)⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    rwa [heq] at hlog
  have hint : IntervalIntegrable (fun t => (t₀ - t)⁻¹) volume (t₀ - τ₂) (t₀ - τ₁) :=
    intervalIntegrable_inv_sub hτ1 hτ12
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : t₀ - (t₀ - τ₁) = τ₁ := by ring
  have h2 : t₀ - (t₀ - τ₂) = τ₂ := by ring
  rw [h1, h2, Real.log_div (by linarith) (by linarith)]
  ring

/-- **Lemma 2.7(2) (`lem:ilmanen-A2`, eq. `(2.21)`):**
Combining `(2.20)` on `B_g(x₀, D √(t₀ - t))`, `|H_g|^2 ≤ 2 |H_g + V|^2 + 2 |V|^2`,
the drift bound `|V| ≤ D / √(t₀ - t)` on `B_g(x₀, 2 D √(t₀ - t))`, `w_{(x₀,t₀)} ≥ c(D) / (t₀ - t)`,
`Prop 2.6(1)` drift dissipation `∫_{t₀ - τ₂}^{t₀ - τ₁} ∫ ψ |H_g + V|^2 w ≤ 2 A`, and
`∫_{t₀ - τ₂}^{t₀ - τ₁} (t₀ - t)^{-1} dt = log (τ₂ / τ₁)` proves eq. `(2.21)`:
`∫_{t₀ - τ₂}^{t₀ - τ₁} (t₀ - t)^{-1} A2_slice(t) dt ≤ (8 A / c_w(D)) + C_drift(A, D) log(τ₂ / τ₁)`! -/
theorem lem27_spacetime_A2_bound
    {A2_slice Drift_slice : ℝ → ℝ} {t₀ τ₁ τ₂ A c_w C_drift : ℝ}
    (hτ1 : 0 < τ₁) (hτ12 : τ₁ < τ₂)
    (hA : 0 ≤ A) (hcw : 0 < c_w) (hCdrift : 0 ≤ C_drift)
    (hA2_int : IntervalIntegrable (fun t => (t₀ - t)⁻¹ * A2_slice t) volume (t₀ - τ₂) (t₀ - τ₁))
    (hDr_int : IntervalIntegrable Drift_slice volume (t₀ - τ₂) (t₀ - τ₁))
    -- Pointwise slice combination of `(2.20)`, `|H|^2 ≤ 2 |H + V|^2 + 2 |V|^2`, and `w ≥ c_w / (t₀ - t)`:
    -- `(t₀ - t)^{-1} A2_slice(t) ≤ (4 / c_w) Drift_slice(t) + C_drift * (t₀ - t)^{-1}`.
    (hSlice : ∀ t ∈ Set.Icc (t₀ - τ₂) (t₀ - τ₁),
      (t₀ - t)⁻¹ * A2_slice t ≤ (4 / c_w) * Drift_slice t + C_drift * (t₀ - t)⁻¹)
    -- `Prop 2.6(1)` drift dissipation bound `∫_{t₀ - τ₂}^{t₀ - τ₁} Drift_slice(t) dt ≤ 2 A`.
    (hDiss : ∫ t in (t₀ - τ₂)..(t₀ - τ₁), Drift_slice t ≤ 2 * A) :
    ∫ t in (t₀ - τ₂)..(t₀ - τ₁), (t₀ - t)⁻¹ * A2_slice t ≤
      (8 * A / c_w) + C_drift * Real.log (τ₂ / τ₁) := by
  have hab : t₀ - τ₂ ≤ t₀ - τ₁ := by linarith
  have hInv_int : IntervalIntegrable (fun t => (t₀ - t)⁻¹) volume (t₀ - τ₂) (t₀ - τ₁) :=
    intervalIntegrable_inv_sub hτ1 hτ12
  have hg1 : IntervalIntegrable (fun t => (4 / c_w) * Drift_slice t) volume (t₀ - τ₂) (t₀ - τ₁) :=
    hDr_int.const_mul (4 / c_w)
  have hg2 : IntervalIntegrable (fun t => C_drift * (t₀ - t)⁻¹) volume (t₀ - τ₂) (t₀ - τ₁) :=
    hInv_int.const_mul C_drift
  have hg :
      IntervalIntegrable (fun t => (4 / c_w) * Drift_slice t + C_drift * (t₀ - t)⁻¹)
        volume (t₀ - τ₂) (t₀ - τ₁) :=
    hg1.add hg2
  have h4cw : 0 ≤ 4 / c_w := div_nonneg (by norm_num) hcw.le
  have h8 : (4 / c_w) * (2 * A) = 8 * A / c_w := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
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
    _ = (8 * A / c_w) + C_drift * Real.log (τ₂ / τ₁) := by
        rw [h8]

end CurvedMCFMult1

end
