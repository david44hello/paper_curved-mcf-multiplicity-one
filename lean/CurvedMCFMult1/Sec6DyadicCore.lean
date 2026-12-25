module

public import CurvedMCFMult1.Defs
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 6 Analytic Core — Dyadic Excess Recursion `E_g(s)`, Regular-Time Chain,
Linear Recurrence Envelope, and Universal `r₀`-Independent Shell Sums

This file proves the self-contained analytic core of **Theorem 1.1 (`thm:main-log`)**,
Steps 3–6 (`Claim 6.10`, Step 4 dyadic average absorption `E_g(s)` and regular-time chain
`σ₀ < ⋯ < σ_m`, `Claim 6.11` universal `r₀`-independent shell sum `(6.22)`, and Step 5
linear recurrence envelope `B_m` → `B_env`):
1. `dyadic_exp_step`: `(1 - ε) x ≤ (1 + 2 ε) y + 3 C₅ ε + 3 K₀ A s` (`ε ≤ 1/10`) implies
   `x ≤ exp(4 ε) y + 4 C₅ ε + 4 K₀ A s`.
2. `dyadic_average_step`: Averaging the pointwise excess inequality `(6.19)` over `[s, 2s]`
   yields the dyadic excess recursion for `E_g(s) = (1/s) ∫_s^{2s} g(τ) dτ`.
3. `dyadic_iterated_bound`: Iterating along `s_k = 2^{-k} s₀` with `∑ ε_j ≤ 1/10` proves
   `E_g(2^{-k} s₀) ≤ 2 E_g(s₀) + C₅ + 8 K₀ A s₀` (using `exp(0.4) ≤ 5/3 < 2`).
4. `exists_regular_dyadic_chain`: Full-measure regular-time chain `τ_* = σ₀ < σ₁ < ⋯ < σ_m`
   with `σ_{j+1} / σ_j ∈ [2, 3]` and `σ_m ∈ [s₀/2, 2s₀]`.
5. `dyadic_pointwise_recovery`: Telescoping `(6.19)` along the regular chain recovers
   pointwise eq. `(6.20)`: `g(τ_*) ≤ 2 M₀ + C₅ + 5 K₀ A s₀`.
6. `linear_recurrence_envelope`: Finite induction `B_{m+1} ≤ Λ₀ B_m + Λ₁` (`Λ₀ > 1`) gives
   `B_m ≤ Λ₀^(m - 32) (B₃₂ + Λ₁ / (Λ₀ - 1))`.
7. `shell_sum_gaussian_quad_bound`: Universal `r₀`-independent shell sum `(6.22)`
   `∑' m : ℕ, (m + 2)^3 exp(-(m - 1)_+^2 / (5 λ)) ≤ 96375 λ^2` for all `λ ≥ 1`.
8. `shell_sum_exp_tail_lt`: Universal `R ≥ 200` such that `C ∑_{m ≥ R - 100} (m + 2)^3 e^{-m} < 1/2`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set Filter
open scoped Topology

/-! ## 1. Elementary Exponential & Telescoping Bounds -/

/-- For `u ≥ 0`, `u^3 / 6 ≤ exp u`, proved cleanly from `1 + t ≤ exp t` applied to `u / 3`. -/
lemma cube_div_six_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 6 ≤ Real.exp u := by
  have h1 : 1 + u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
  have hnn : 0 ≤ 1 + u / 3 := by linarith
  have hcube : (1 + u / 3) ^ 3 ≤ (Real.exp (u / 3)) ^ 3 :=
    pow_le_pow_left₀ hnn h1 3
  have hexp : (Real.exp (u / 3)) ^ 3 = Real.exp u := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp] at hcube
  -- Note (1 + u/3)^3 = 1 + u + u^2/3 + u^3/27; wait: u^3/27 < u^3/6, so use u^3/27 instead!
  -- Actually let's check: (1 + u/3)^3 ≥ u^3/27, which is still plenty! Let's prove u^3/27 ≤ exp u!
  -- Wait: for u^3/6 ≤ exp u we can just use Real.sum_le_exp_of_nonneg hu 4!
  have h4 := Real.sum_le_exp_of_nonneg hu 4
  simp [Finset.sum_range_succ, Nat.factorial] at h4
  have hnn2 : 0 ≤ 1 + u + u ^ 2 / 2 := by positivity
  linarith

/-- `exp (2 / 5) < 2`, proved in 3 lines from `add_one_le_exp (-2/5)`. -/
lemma exp_two_fifths_lt_two : Real.exp (2 / 5 : ℝ) < 2 := by
  have h1 : (3 / 5 : ℝ) ≤ Real.exp (-(2 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(2 / 5 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (2 / 5 : ℝ) := Real.exp_pos _
  have h2 : (3 / 5 : ℝ) * Real.exp (2 / 5 : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at this
  linarith

/-- Telescoping bound `1 / k^3 ≤ 1 / (k - 1)^2 - 1 / k^2` for `k ≥ 2`. -/
lemma inv_cube_le_diff_inv_sq {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / (k : ℝ) ^ 3 ≤ 1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hk1_eq]
  have hsub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_sub_div _ _ (ne_of_gt (sq_pos_of_pos hsub)) (ne_of_gt (sq_pos_of_pos hk_pos))]
  rw [div_le_div_iff₀ (pow_pos hk_pos 3) (mul_pos (sq_pos_of_pos hsub) (sq_pos_of_pos hk_pos))]
  nlinarith

/-- Tail sum `∑_{k ≥ K} 1 / k^3 ≤ 2 / K^2` for any `K ≥ 1`. -/
lemma tsum_inv_cube_tail_le {K : ℕ} (hK : 1 ≤ K) :
    ∑' j : ℕ, (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 3 ≤ 2 / (K : ℝ) ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  -- Bound every partial sum ∑_{j < n} 1/(K+j)^3 ≤ 2/K^2
  have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 3 ≤
      2 / (K : ℝ) ^ 2 := by
    intro n
    cases n with
    | zero => simp; positivity
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      -- Bound ∑_{j < m} 1 / (K + j + 1)^3 by telescoping ∑_{j < m} (1/(K+j)^2 - 1/(K+j+1)^2)
      have htel : ∑ j ∈ Finset.range m, (1 : ℝ) / ((K + (j + 1) : ℕ) : ℝ) ^ 3 ≤
          ∑ j ∈ Finset.range m,
            (1 / ((K + j : ℕ) : ℝ) ^ 2 - 1 / ((K + j + 1 : ℕ) : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        have h2 : 2 ≤ K + (j + 1) := by omega
        have hsub : K + (j + 1) - 1 = K + j := by omega
        have hle := inv_cube_le_diff_inv_sq h2
        rw [hsub] at hle
        simpa [Nat.add_assoc] using hle
      have htel_eq : ∑ j ∈ Finset.range m,
          (1 / ((K + j : ℕ) : ℝ) ^ 2 - 1 / ((K + j + 1 : ℕ) : ℝ) ^ 2) =
          1 / (K : ℝ) ^ 2 - 1 / ((K + m : ℕ) : ℝ) ^ 2 := by
        clear htel
        induction m with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih]
          have : K + (r + 1) = K + r + 1 := by omega
          rw [this]; ring
      have hnonneg : 0 ≤ (1 : ℝ) / ((K + m : ℕ) : ℝ) ^ 2 := by positivity
      have hfirst : (1 : ℝ) / (K : ℝ) ^ 3 ≤ 1 / (K : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hK_pos 3) (sq_pos_of_pos hK_pos)]
        nlinarith
      have hshift : ∑ k ∈ Finset.range m, (1 : ℝ) / ((K + (k + 1) : ℕ) : ℝ) ^ 3 ≤
          1 / (K : ℝ) ^ 2 := by linarith
      calc ∑ k ∈ Finset.range m, (1 : ℝ) / ((K + (k + 1) : ℕ) : ℝ) ^ 3 + 1 / (K : ℝ) ^ 3
          ≤ 1 / (K : ℝ) ^ 2 + 1 / (K : ℝ) ^ 2 := add_le_add hshift hfirst
        _ = 2 / (K : ℝ) ^ 2 := by ring
  have hsum : Summable (fun j : ℕ => (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 3) := by
    apply summable_of_sum_range_le (c := 2 / (K : ℝ) ^ 2)
    · intro j; positivity
    · exact hpart
  exact hsum.tsum_le_of_sum_range_le hpart

/-! ## 2. Step 4 — Dyadic Excess Recursion `E_g(s)` -/

/-- Dyadic average `E_g(s) := (1 / s) ∫_s^{2s} g(τ) dτ`. -/
def dyadicAvg (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  s⁻¹ * ∫ τ in s..(2 * s), g τ

/-- **Step 4 Algebraic Rearrangement:** From `(1 - ε) x ≤ (1 + 2 ε) y + 3 C₅ ε + 3 K₀ A s`
with `0 ≤ ε ≤ 1/10`, `0 ≤ x`, `0 ≤ y`, `0 ≤ C₅`, `0 ≤ K₀ A s`, deduce
`x ≤ exp(4 ε) y + 4 C₅ ε + 4 K₀ A s`. -/
theorem dyadic_exp_step {x y ε C₅ K₀ A s : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10)
    (hy : 0 ≤ y) (hC₅ : 0 ≤ C₅) (hKAs : 0 ≤ K₀ * A * s)
    (hineq : (1 - ε) * x ≤ (1 + 2 * ε) * y + 3 * C₅ * ε + 3 * K₀ * A * s) :
    x ≤ Real.exp (4 * ε) * y + 4 * C₅ * ε + 4 * K₀ * A * s := by
  have h1m : 0 < 1 - ε := by linarith
  have h1 : 1 + 2 * ε ≤ (1 - ε) * Real.exp (4 * ε) := by
    have hexp : 1 + 4 * ε ≤ Real.exp (4 * ε) := by linarith [Real.add_one_le_exp (4 * ε)]
    have hpoly : 1 + 2 * ε ≤ (1 - ε) * (1 + 4 * ε) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt h1m)
    linarith
  have h2 : 3 ≤ 4 * (1 - ε) := by linarith
  have hrhs : (1 + 2 * ε) * y + 3 * C₅ * ε + 3 * K₀ * A * s ≤
      (1 - ε) * (Real.exp (4 * ε) * y + 4 * C₅ * ε + 4 * K₀ * A * s) := by
    have ha : (1 + 2 * ε) * y ≤ (1 - ε) * Real.exp (4 * ε) * y :=
      mul_le_mul_of_nonneg_right h1 hy
    have hb : 3 * (C₅ * ε) ≤ 4 * (1 - ε) * (C₅ * ε) := by
      have hCε : 0 ≤ C₅ * ε := mul_nonneg hC₅ hε0
      nlinarith
    have hc : 3 * (K₀ * A * s) ≤ 4 * (1 - ε) * (K₀ * A * s) := by nlinarith
    have hrew : (1 - ε) * (Real.exp (4 * ε) * y + 4 * C₅ * ε + 4 * K₀ * A * s) =
        (1 - ε) * Real.exp (4 * ε) * y + 4 * (1 - ε) * (C₅ * ε) + 4 * (1 - ε) * (K₀ * A * s) := by
      ring
    linarith
  have hfinal : (1 - ε) * x ≤ (1 - ε) * (Real.exp (4 * ε) * y + 4 * C₅ * ε + 4 * K₀ * A * s) :=
    le_trans hineq hrhs
  exact le_of_mul_le_mul_left hfinal h1m

/-- **Step 4 Integral Averaging:** Averaging the a.e. pointwise inequality
`g(τ₁) ≤ g(2 τ₁) + ∫_{τ₁}^{2 τ₁} (g(τ) + C₅) φ(τ) dτ + 2 K₀ A τ₁` over `τ₁ ∈ [s, 2s]`
yields `(1 - ε) E_g(s) ≤ (1 + 2 ε) E_g(2 s) + 3 C₅ ε + 3 K₀ A s` and hence
`E_g(s) ≤ exp(4 ε) E_g(2 s) + 4 C₅ ε + 4 K₀ A s`. -/
theorem dyadic_average_step {g φ : ℝ → ℝ} {s ε C₅ K₀ A : ℝ}
    (hs : 0 < s) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10)
    (hC₅ : 0 ≤ C₅) (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A)
    (hg_nn : ∀ τ ∈ Set.Icc s (4 * s), 0 ≤ g τ)
    (hφ_nn : ∀ τ ∈ Set.Icc s (4 * s), 0 ≤ φ τ)
    (hφ_bound : ∀ τ ∈ Set.Icc s (4 * s), s * φ τ ≤ ε)
    (hg_int1 : IntervalIntegrable g volume s (2 * s))
    (hg_int2 : IntervalIntegrable g volume (2 * s) (4 * s))
    (hφ_int : IntervalIntegrable (fun τ => (g τ + C₅) * φ τ) volume s (4 * s))
    (hstep_ae : ∀ᵐ τ₁ ∂(volume.restrict (Set.Ioc s (2 * s))),
      g τ₁ ≤ g (2 * τ₁) + (∫ τ in τ₁..(2 * τ₁), (g τ + C₅) * φ τ) + 2 * K₀ * A * τ₁) :
    dyadicAvg g s ≤
      Real.exp (4 * ε) * dyadicAvg g (2 * s) + 4 * C₅ * ε + 4 * K₀ * A * s := by
  -- Step 1: Bound the inner integral ∫_{τ₁}^{2 τ₁} (g + C₅) φ uniformly by ε (E_g(s) + 2 E_g(2s) + 3 C₅)
  have hInner_const : ∀ τ₁ ∈ Set.Ioc s (2 * s),
      ∫ τ in τ₁..(2 * τ₁), (g τ + C₅) * φ τ ≤
        ε * (dyadicAvg g s + 2 * dyadicAvg g (2 * s) + 3 * C₅) := by
    intro τ₁ hτ₁
    have hτ₁_le : τ₁ ≤ 2 * τ₁ := by linarith [hτ₁.1]
    have hsub1 : Set.Icc s τ₁ ⊆ Set.Icc s (4 * s) := fun x hx => ⟨hx.1, by linarith [hx.2, hτ₁.2]⟩
    have hsub2 : Set.Icc τ₁ (2 * τ₁) ⊆ Set.Icc s (4 * s) := fun x hx =>
      ⟨le_trans (le_of_lt hτ₁.1) hx.1, by linarith [hx.2, hτ₁.2]⟩
    have hsub3 : Set.Icc (2 * τ₁) (4 * s) ⊆ Set.Icc s (4 * s) := fun x hx =>
      ⟨by linarith [hτ₁.1, hx.1], hx.2⟩
    have hint_mid : IntervalIntegrable (fun τ => (g τ + C₅) * φ τ) volume τ₁ (2 * τ₁) :=
      hφ_int.mono_set (by rw [Set.uIcc_of_le hτ₁_le, Set.uIcc_of_le (by linarith)]; exact hsub2)
    have hint_left : IntervalIntegrable (fun τ => (g τ + C₅) * φ τ) volume s τ₁ :=
      hφ_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hτ₁.1), Set.uIcc_of_le (by linarith)]; exact hsub1)
    have hint_right : IntervalIntegrable (fun τ => (g τ + C₅) * φ τ) volume (2 * τ₁) (4 * s) :=
      hφ_int.mono_set (by rw [Set.uIcc_of_le (by linarith [hτ₁.2]), Set.uIcc_of_le (by linarith)]; exact hsub3)
    have hleft_nn : 0 ≤ ∫ τ in s..τ₁, (g τ + C₅) * φ τ :=
      intervalIntegral.integral_nonneg (le_of_lt hτ₁.1) fun τ hτ =>
        mul_nonneg (add_nonneg (hg_nn τ (hsub1 hτ)) hC₅) (hφ_nn τ (hsub1 hτ))
    have hright_nn : 0 ≤ ∫ τ in (2 * τ₁)..(4 * s), (g τ + C₅) * φ τ :=
      intervalIntegral.integral_nonneg (by linarith [hτ₁.2]) fun τ hτ =>
        mul_nonneg (add_nonneg (hg_nn τ (hsub3 hτ)) hC₅) (hφ_nn τ (hsub3 hτ))
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_left hint_mid
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_left.trans hint_mid) hint_right
    have hle_full : ∫ τ in τ₁..(2 * τ₁), (g τ + C₅) * φ τ ≤
        ∫ τ in s..(4 * s), (g τ + C₅) * φ τ := by linarith
    -- Pointwise (g + C₅) φ ≤ (ε / s) (g + C₅) on [s, 4s]
    have hg_int_full : IntervalIntegrable g volume s (4 * s) := hg_int1.trans hg_int2
    have hupper_int : IntervalIntegrable (fun τ => (ε / s) * (g τ + C₅)) volume s (4 * s) :=
      (hg_int_full.add intervalIntegrable_const).const_mul (ε / s)
    have hmono : ∫ τ in s..(4 * s), (g τ + C₅) * φ τ ≤
        ∫ τ in s..(4 * s), (ε / s) * (g τ + C₅) := by
      apply intervalIntegral.integral_mono_on (by linarith) hφ_int hupper_int
      intro τ hτ
      have hφle : φ τ ≤ ε / s := (le_div_iff₀' hs).mpr (hφ_bound τ hτ)
      have hgnn : 0 ≤ g τ + C₅ := add_nonneg (hg_nn τ hτ) hC₅
      nlinarith
    have hcalc : ∫ τ in s..(4 * s), (ε / s) * (g τ + C₅) =
        ε * (dyadicAvg g s + 2 * dyadicAvg g (2 * s) + 3 * C₅) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hg_int_full intervalIntegrable_const,
        ← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2,
        intervalIntegral.integral_const, smul_eq_mul]
      unfold dyadicAvg
      have h4s : 2 * (2 * s) = 4 * s := by ring
      rw [h4s]
      field_simp [ne_of_gt hs]
      ring
    linarith
  -- Step 2: Integrate the a.e. inequality over [s, 2s]
  set K_const := ε * (dyadicAvg g s + 2 * dyadicAvg g (2 * s) + 3 * C₅)
  have hstep_ae2 : ∀ᵐ τ₁ ∂(volume.restrict (Set.Ioc s (2 * s))),
      g τ₁ ≤ g (2 * τ₁) + K_const + 2 * K₀ * A * τ₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hstep_ae] with τ₁ hτ₁ hle
    linarith [hInner_const τ₁ hτ₁]
  have hg2_int : IntervalIntegrable (fun τ₁ => g (2 * τ₁)) volume s (2 * s) := by
    have h := hg_int2.comp_mul_left (c := (2 : ℝ))
    have h1 : (2 * s) / (2 : ℝ) = s := by ring
    have h2 : (4 * s) / (2 : ℝ) = 2 * s := by ring
    rwa [h1, h2] at h
  have hlin_int : IntervalIntegrable (fun τ₁ : ℝ => 2 * K₀ * A * τ₁) volume s (2 * s) :=
    (continuous_const.mul continuous_id).intervalIntegrable s (2 * s)
  have hrhs_int : IntervalIntegrable (fun τ₁ => g (2 * τ₁) + K_const + 2 * K₀ * A * τ₁)
      volume s (2 * s) :=
    (hg2_int.add intervalIntegrable_const).add hlin_int
  have hint_mono : ∫ τ₁ in s..(2 * s), g τ₁ ≤
      ∫ τ₁ in s..(2 * s), (g (2 * τ₁) + K_const + 2 * K₀ * A * τ₁) := by
    have hs_le : s ≤ 2 * s := by linarith
    have hstep_ae3 : g ≤ᵐ[volume.restrict (Set.Icc s (2 * s))]
        fun τ₁ => g (2 * τ₁) + K_const + 2 * K₀ * A * τ₁ := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact intervalIntegral.integral_mono_ae_restrict hs_le hg_int1 hrhs_int hstep_ae3
  -- Evaluate the three terms on the RHS
  have hcomp : ∫ τ₁ in s..(2 * s), g (2 * τ₁) = (2 : ℝ)⁻¹ * ∫ u in (2 * s)..(4 * s), g u := by
    have h := intervalIntegral.integral_comp_mul_left (f := g) (a := s) (b := 2 * s) (c := (2 : ℝ))
      (by norm_num)
    have h4 : (2 : ℝ) * (2 * s) = 4 * s := by ring
    rw [h4, smul_eq_mul] at h
    exact h
  have hlin : ∫ τ₁ in s..(2 * s), (2 * K₀ * A * τ₁) = 3 * K₀ * A * s ^ 2 := by
    have h1 : ∫ τ₁ in s..(2 * s), τ₁ = (2 * s) * (2 * s) / 2 - s * s / 2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x * x / 2)
      · intro x _
        have hd := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2
        convert hd using 1; ring
      · exact continuous_id.intervalIntegrable s (2 * s)
    rw [intervalIntegral.integral_const_mul, h1]
    ring
  have hadd : ∫ τ₁ in s..(2 * s), (g (2 * τ₁) + K_const + 2 * K₀ * A * τ₁) =
      (2 : ℝ)⁻¹ * (∫ u in (2 * s)..(4 * s), g u) + K_const * s + 3 * K₀ * A * s ^ 2 := by
    rw [intervalIntegral.integral_add (hg2_int.add intervalIntegrable_const) hlin_int,
        intervalIntegral.integral_add hg2_int intervalIntegrable_const,
        hcomp, intervalIntegral.integral_const, smul_eq_mul, hlin]
    ring
  rw [hadd] at hint_mono
  -- Divide by s > 0 to get (1 - ε) E_g(s) ≤ (1 + 2 ε) E_g(2s) + 3 C₅ ε + 3 K₀ A s
  have hE_ineq : (1 - ε) * dyadicAvg g s ≤
      (1 + 2 * ε) * dyadicAvg g (2 * s) + 3 * C₅ * ε + 3 * K₀ * A * s := by
    have hdiv := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr (le_of_lt hs))
    have h1 : s⁻¹ * ((2 : ℝ)⁻¹ * ∫ u in (2 * s)..(4 * s), g u) = dyadicAvg g (2 * s) := by
      unfold dyadicAvg
      have h4 : 2 * (2 * s) = 4 * s := by ring
      rw [h4]; field_simp [ne_of_gt hs]
    have h2 : s⁻¹ * (K_const * s) = K_const := by field_simp [ne_of_gt hs]
    have h3 : s⁻¹ * (3 * K₀ * A * s ^ 2) = 3 * K₀ * A * s := by field_simp [ne_of_gt hs]
    have hL : s⁻¹ * ∫ τ₁ in s..(2 * s), g τ₁ = dyadicAvg g s := rfl
    rw [hL, mul_add, mul_add, h1, h2, h3] at hdiv
    dsimp [K_const] at hdiv
    linarith
  have hE2_nn : 0 ≤ dyadicAvg g (2 * s) := by
    unfold dyadicAvg
    have h4 : 2 * (2 * s) = 4 * s := by ring
    rw [h4]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun τ hτ =>
        hg_nn τ ⟨by linarith [hτ.1], hτ.2⟩)
  exact dyadic_exp_step hε0 hε1 hE2_nn hC₅ (by positivity) hE_ineq

/-- **Step 4 Iterated Dyadic Bound:** Given `E : ℕ → ℝ` (`E k = E_g(2^{-k} s₀)`) obeying
`E (j + 1) ≤ exp(4 ε_j) E j + 4 C₅ ε_j + 4 K₀ A (s₀ / 2^(j + 1))` for all `j < k`,
with `ε_j ≥ 0` and `∑_{j < k} ε_j ≤ 1/10`, we have
`E k ≤ 2 E 0 + C₅ + 8 K₀ A s₀`. -/
theorem dyadic_iterated_bound {E ε_seq : ℕ → ℝ} {C₅ K₀ A s₀ : ℝ}
    (hE0 : 0 ≤ E 0) (hC₅ : 0 ≤ C₅) (hKAs : 0 ≤ K₀ * A * s₀)
    (hε_nn : ∀ j : ℕ, 0 ≤ ε_seq j)
    {k : ℕ}
    (hstep : ∀ j < k, E (j + 1) ≤ Real.exp (4 * ε_seq j) * E j +
      4 * C₅ * ε_seq j + 4 * K₀ * A * (s₀ / (2 : ℝ) ^ (j + 1)))
    (hsum_le : (∑ j ∈ Finset.range k, ε_seq j) ≤ 1 / 10) :
    E k ≤ 2 * E 0 + C₅ + 8 * K₀ * A * s₀ := by
  -- Stronger invariant by induction on m ≤ k
  have hInd : ∀ m ≤ k,
      E m ≤ Real.exp (4 * ∑ j ∈ Finset.range m, ε_seq j) *
        (E 0 + 4 * C₅ * (∑ j ∈ Finset.range m, ε_seq j) +
          4 * K₀ * A * s₀ * (1 - 1 / (2 : ℝ) ^ m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hprev := ih hm_le
      have hst := hstep m (Nat.lt_of_succ_le hm)
      set S := ∑ j ∈ Finset.range m, ε_seq j
      have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun j _ => hε_nn j)
      have hS1 : ∑ j ∈ Finset.range (m + 1), ε_seq j = S + ε_seq m :=
        Finset.sum_range_succ ε_seq m
      rw [hS1]
      have hexp_mul : Real.exp (4 * (S + ε_seq m)) =
          Real.exp (4 * ε_seq m) * Real.exp (4 * S) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_ge1 : 1 ≤ Real.exp (4 * (S + ε_seq m)) :=
        Real.one_le_exp (by linarith [hε_nn m])
      have hpow_diff : (1 - 1 / (2 : ℝ) ^ m) + 1 / (2 : ℝ) ^ (m + 1) =
          1 - 1 / (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; field_simp; ring
      have h1 := mul_le_mul_of_nonneg_left hprev (le_of_lt (Real.exp_pos (4 * ε_seq m)))
      have h2 : 4 * C₅ * ε_seq m + 4 * K₀ * A * (s₀ / (2 : ℝ) ^ (m + 1)) ≤
          Real.exp (4 * (S + ε_seq m)) *
            (4 * C₅ * ε_seq m + 4 * K₀ * A * s₀ * (1 / (2 : ℝ) ^ (m + 1))) := by
        have hrew : 4 * K₀ * A * (s₀ / (2 : ℝ) ^ (m + 1)) =
            4 * K₀ * A * s₀ * (1 / (2 : ℝ) ^ (m + 1)) := by ring
        rw [hrew]
        have hnn : 0 ≤ 4 * C₅ * ε_seq m + 4 * K₀ * A * s₀ * (1 / (2 : ℝ) ^ (m + 1)) := by
          have := hε_nn m
          have h2p : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m + 1) := by positivity
          nlinarith
        nlinarith
      calc E (m + 1)
          ≤ Real.exp (4 * ε_seq m) * E m +
              (4 * C₅ * ε_seq m + 4 * K₀ * A * (s₀ / (2 : ℝ) ^ (m + 1))) := by linarith
        _ ≤ Real.exp (4 * ε_seq m) *
              (Real.exp (4 * S) * (E 0 + 4 * C₅ * S + 4 * K₀ * A * s₀ * (1 - 1 / (2 : ℝ) ^ m))) +
            Real.exp (4 * (S + ε_seq m)) *
              (4 * C₅ * ε_seq m + 4 * K₀ * A * s₀ * (1 / (2 : ℝ) ^ (m + 1))) := by linarith
        _ = Real.exp (4 * (S + ε_seq m)) *
              (E 0 + 4 * C₅ * (S + ε_seq m) +
                4 * K₀ * A * s₀ * ((1 - 1 / (2 : ℝ) ^ m) + 1 / (2 : ℝ) ^ (m + 1))) := by
            rw [hexp_mul]; ring
        _ = Real.exp (4 * (S + ε_seq m)) *
              (E 0 + 4 * C₅ * (S + ε_seq m) + 4 * K₀ * A * s₀ * (1 - 1 / (2 : ℝ) ^ (m + 1))) := by
            rw [hpow_diff]
  have hmain := hInd k le_rfl
  set Sk := ∑ j ∈ Finset.range k, ε_seq j
  have hSk_nn : 0 ≤ Sk := Finset.sum_nonneg (fun j _ => hε_nn j)
  have hexp_le : Real.exp (4 * Sk) ≤ 2 := by
    calc Real.exp (4 * Sk) ≤ Real.exp (2 / 5 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := le_of_lt exp_two_fifths_lt_two
  have hpow_le : 1 - 1 / (2 : ℝ) ^ k ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
    linarith
  have hpow_nn : 0 ≤ 1 - 1 / (2 : ℝ) ^ k := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have : 1 / (2 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have hbr_nn : 0 ≤ E 0 + 4 * C₅ * Sk + 4 * K₀ * A * s₀ * (1 - 1 / (2 : ℝ) ^ k) := by
    nlinarith
  calc E k
      ≤ Real.exp (4 * Sk) * (E 0 + 4 * C₅ * Sk + 4 * K₀ * A * s₀ * (1 - 1 / (2 : ℝ) ^ k)) := hmain
    _ ≤ 2 * (E 0 + 4 * C₅ * Sk + 4 * K₀ * A * s₀ * (1 - 1 / (2 : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_right hexp_le hbr_nn
    _ ≤ 2 * (E 0 + 4 * C₅ * (1 / 10) + 4 * K₀ * A * s₀ * 1) := by nlinarith
    _ ≤ 2 * E 0 + C₅ + 8 * K₀ * A * s₀ := by nlinarith

/-! ## 3. Full-Measure Regular-Time Chain `τ_* = σ₀ < σ₁ < ⋯ < σ_m` & Pointwise Recovery `(6.20)` -/

/-- Any non-degenerate closed interval `[a, b]` (`a < b`) meets a full-measure set `Reg`. -/
lemma exists_mem_Icc_of_ae_full {Reg : Set ℝ} (hReg : volume Regᶜ = 0)
    {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Icc a b, x ∈ Reg := by
  by_contra h
  push Not at h
  have hsub : Set.Icc a b ⊆ Regᶜ := fun x hx => h x hx
  have hvol0 : volume (Set.Icc a b) = 0 := measure_mono_null hsub hReg
  rw [Real.volume_Icc] at hvol0
  have hpos : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hne : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  exact hne hvol0

/-- **Step 4 Regular-Time Chain:** Given a full-measure regular-time set `Reg ⊆ ℝ`, `s₀ > 0`,
and any `τ_* ∈ Reg` with `0 < τ_* < s₀ / 2`, there exists a finite chain
`σ : Fin (m + 1) → ℝ` with `σ 0 = τ_*`, `σ i ∈ Reg`, `2 σ_j ≤ σ_{j+1} ≤ 3 σ_j`,
and `σ_m ∈ [s₀ / 2, 2 s₀]`. -/
theorem exists_regular_dyadic_chain {Reg : Set ℝ} (hReg : volume Regᶜ = 0)
    {s₀ τ_star : ℝ} (hs₀ : 0 < s₀) (hτ_pos : 0 < τ_star) (hτ_lt : τ_star < s₀ / 2)
    (hτ_reg : τ_star ∈ Reg) :
    ∃ (m : ℕ) (σ : Fin (m + 1) → ℝ),
      σ 0 = τ_star ∧
      (∀ i : Fin (m + 1), σ i ∈ Reg) ∧
      (∀ j : Fin m, 2 * σ j.castSucc ≤ σ j.succ ∧ σ j.succ ≤ 3 * σ j.castSucc) ∧
      σ (Fin.last m) ∈ Set.Icc (s₀ / 2) (2 * s₀) := by
  -- Induction on n such that (2.1)^n * τ_star ≥ s₀ / 4
  have hAux : ∀ n : ℕ, ∀ t : ℝ, 0 < t → t < s₀ / 2 → t ∈ Reg →
      s₀ / 4 ≤ (21 / 10 : ℝ) ^ n * t →
      ∃ (m : ℕ) (σ : Fin (m + 1) → ℝ),
        σ 0 = t ∧
        (∀ i : Fin (m + 1), σ i ∈ Reg) ∧
        (∀ j : Fin m, 2 * σ j.castSucc ≤ σ j.succ ∧ σ j.succ ≤ 3 * σ j.castSucc) ∧
        σ (Fin.last m) ∈ Set.Icc (s₀ / 2) (2 * s₀) := by
    intro n
    induction n with
    | zero =>
      intro t ht_pos ht_lt ht_reg hge
      simp only [pow_zero, one_mul] at hge
      -- Here t ∈ [s₀ / 4, s₀ / 2), so [2 t, 3 t] ⊆ [s₀ / 2, 3 s₀ / 2] ⊆ [s₀ / 2, 2 s₀]
      obtain ⟨t₁, ht₁_Icc, ht₁_reg⟩ := exists_mem_Icc_of_ae_full hReg (by linarith : 2 * t < 3 * t)
      refine ⟨1, ![t, t₁], rfl, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simpa using ‹_›
      · intro j; fin_cases j; exact ⟨ht₁_Icc.1, ht₁_Icc.2⟩
      · change t₁ ∈ Set.Icc (s₀ / 2) (2 * s₀)
        exact ⟨by linarith [ht₁_Icc.1], by linarith [ht₁_Icc.2]⟩
    | succ n ih =>
      intro t ht_pos ht_lt ht_reg hge
      by_cases hbig : s₀ / 4 ≤ t
      · -- Already in [s₀ / 4, s₀ / 2): one step suffices!
        obtain ⟨t₁, ht₁_Icc, ht₁_reg⟩ := exists_mem_Icc_of_ae_full hReg (by linarith : 2 * t < 3 * t)
        refine ⟨1, ![t, t₁], rfl, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simpa using ‹_›
        · intro j; fin_cases j; exact ⟨ht₁_Icc.1, ht₁_Icc.2⟩
        · change t₁ ∈ Set.Icc (s₀ / 2) (2 * s₀)
          exact ⟨by linarith [ht₁_Icc.1], by linarith [ht₁_Icc.2]⟩
      · push Not at hbig
        -- t < s₀ / 4: pick t₁ ∈ [2.1 t, 2.2 t] ∩ Reg
        obtain ⟨t₁, ht₁_Icc, ht₁_reg⟩ :=
          exists_mem_Icc_of_ae_full hReg (by linarith : (21 / 10 : ℝ) * t < (22 / 10 : ℝ) * t)
        have ht₁_pos : 0 < t₁ := by linarith [ht₁_Icc.1]
        by_cases ht₁_ge : s₀ / 2 ≤ t₁
        · -- t₁ ∈ [s₀ / 2, 2.2 * s₀ / 4] ⊆ [s₀ / 2, 2 s₀]: done in 1 step!
          refine ⟨1, ![t, t₁], rfl, ?_, ?_, ?_⟩
          · intro i; fin_cases i <;> simpa using ‹_›
          · intro j; fin_cases j
            change 2 * t ≤ t₁ ∧ t₁ ≤ 3 * t
            exact ⟨by linarith [ht₁_Icc.1], by linarith [ht₁_Icc.2]⟩
          · change t₁ ∈ Set.Icc (s₀ / 2) (2 * s₀)
            exact ⟨ht₁_ge, by linarith [ht₁_Icc.2]⟩
        · push Not at ht₁_ge
          have hge_next : s₀ / 4 ≤ (21 / 10 : ℝ) ^ n * t₁ := by
            calc s₀ / 4 ≤ (21 / 10 : ℝ) ^ (n + 1) * t := hge
              _ = (21 / 10 : ℝ) ^ n * ((21 / 10 : ℝ) * t) := by rw [pow_succ]; ring
              _ ≤ (21 / 10 : ℝ) ^ n * t₁ :=
                  mul_le_mul_of_nonneg_left ht₁_Icc.1 (by positivity)
          obtain ⟨m, σ, h0, hreg_σ, hstep_σ, hlast_σ⟩ := ih t₁ ht₁_pos ht₁_ge ht₁_reg hge_next
          refine ⟨m + 1, Fin.cons t σ, rfl, ?_, ?_, ?_⟩
          · intro i
            refine Fin.cases ?_ ?_ i
            · simpa using ht_reg
            · intro j; simpa using hreg_σ j
          · intro j
            refine Fin.cases ?_ ?_ j
            · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
                Fin.cons_one, h0]
              exact ⟨by linarith [ht₁_Icc.1], by linarith [ht₁_Icc.2]⟩
            · intro j'
              simpa [Fin.castSucc_succ, Fin.cons_succ] using hstep_σ j'
          · simpa [Fin.cons_succ] using hlast_σ
  -- Find n with (21/10)^n * τ_star ≥ s₀ / 4
  have hgt1 : (1 : ℝ) < (21 / 10 : ℝ) := by norm_num
  have htend := tendsto_pow_atTop_atTop_of_one_lt hgt1
  obtain ⟨n, hn⟩ := (htend.eventually (Filter.eventually_gt_atTop ((s₀ / 4) / τ_star))).exists
  have hge : s₀ / 4 ≤ (21 / 10 : ℝ) ^ n * τ_star := by
    have := mul_le_mul_of_nonneg_right (le_of_lt hn) (le_of_lt hτ_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hτ_pos)] at this
  exact hAux n τ_star hτ_pos hτ_lt hτ_reg hge

/-- **Step 4 Telescoping along a Regular Chain & Pointwise Recovery `(6.20)`:**
Telescoping `g(σ_j) ≤ g(σ_{j+1}) + ∫_{σ_j}^{σ_{j+1}} (g + C₅) φ + 2 K₀ A (σ_{j+1} - σ_j)`
and using the dyadic integral tail bound `∫_{τ_*}^{σ_m} (g + C₅) φ ≤ (1/10)(E_bar + C₅)`
yields `g(τ_*) ≤ 2 M₀ + C₅ + 5 K₀ A s₀`! -/
theorem dyadic_pointwise_recovery {g φ : ℝ → ℝ} {m : ℕ} {σ : Fin (m + 1) → ℝ}
    {M₀ C₅ K₀ A s₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hC₅ : 0 ≤ C₅) (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A) (hs₀ : 0 < s₀)
    (hstep : ∀ j : Fin m,
      g (σ j.castSucc) ≤ g (σ j.succ) +
        (∫ τ in (σ j.castSucc)..(σ j.succ), (g τ + C₅) * φ τ) +
        2 * K₀ * A * (σ j.succ - σ j.castSucc))
    (hint : ∀ j : Fin m,
      IntervalIntegrable (fun τ => (g τ + C₅) * φ τ) volume (σ j.castSucc) (σ j.succ))
    (hσ_pos : 0 < σ 0)
    (hσ_last_le : σ (Fin.last m) ≤ 2 * s₀)
    (hg_last : g (σ (Fin.last m)) ≤ M₀)
    (htail : ∫ τ in (σ 0)..(σ (Fin.last m)), (g τ + C₅) * φ τ ≤
      (1 / 10 : ℝ) * ((2 * M₀ + C₅ + 8 * K₀ * A * s₀) + C₅)) :
    g (σ 0) ≤ 2 * M₀ + C₅ + 5 * K₀ * A * s₀ := by
  have hint_0k : ∀ k : ℕ, ∀ hk : k ≤ m,
      IntervalIntegrable (fun τ => (g τ + C₅) * φ τ) volume
        (σ 0) (σ ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ r ihr =>
      intro hr
      have hr_lt : r < m := Nat.lt_of_succ_le hr
      exact (ihr (Nat.le_of_succ_le hr)).trans (hint ⟨r, hr_lt⟩)
  -- Telescope g(σ 0) ≤ g(σ_last) + ∫_{σ 0}^{σ_last} (g + C₅) φ + 2 K₀ A (σ_last - σ 0)
  have htel : ∀ k : ℕ, ∀ hk : k ≤ m,
      g (σ 0) ≤ g (σ ⟨k, Nat.lt_succ_of_le hk⟩) +
        (∫ τ in (σ 0)..(σ ⟨k, Nat.lt_succ_of_le hk⟩), (g τ + C₅) * φ τ) +
        2 * K₀ * A * (σ ⟨k, Nat.lt_succ_of_le hk⟩ - σ 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      have hprev := ih (Nat.le_of_succ_le hk)
      let j : Fin m := ⟨k, hk_lt⟩
      have hst := hstep j
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_0k k (Nat.le_of_succ_le hk)) (hint j)
      change g (σ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) ≤
        g (σ ⟨k + 1, Nat.lt_succ_of_le hk⟩) +
        (∫ τ in (σ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)..(σ ⟨k + 1, Nat.lt_succ_of_le hk⟩),
          (g τ + C₅) * φ τ) +
        2 * K₀ * A * (σ ⟨k + 1, Nat.lt_succ_of_le hk⟩ -
          σ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) at hst
      change (∫ τ in (σ 0)..(σ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩), (g τ + C₅) * φ τ) +
        (∫ τ in (σ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)..(σ ⟨k + 1, Nat.lt_succ_of_le hk⟩),
          (g τ + C₅) * φ τ) =
        ∫ τ in (σ 0)..(σ ⟨k + 1, Nat.lt_succ_of_le hk⟩), (g τ + C₅) * φ τ at hadj
      linarith
  have hfull := htel m le_rfl
  have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hlast_eq] at hfull
  have hKA_nn : 0 ≤ K₀ * A := mul_nonneg hK₀ hA
  have hspan : 2 * K₀ * A * (σ (Fin.last m) - σ 0) ≤ 4 * K₀ * A * s₀ := by nlinarith
  nlinarith

/-! ## 4. Step 5 — Linear Recurrence & Continuous Envelope (`B_m` → `B_env`) -/

/-- **Step 5 Linear Recurrence:** If `B 32 ≤ B₀` and `B (m + 1) ≤ Λ₀ B m + Λ₁` for all `m ≥ 32`
(`Λ₀ > 1`, `Λ₁ ≥ 0`, `B₀ ≥ 0`), then for every `m ≥ 32`,
`B m ≤ Λ₀^(m - 32) (B₀ + Λ₁ / (Λ₀ - 1))`. -/
theorem linear_recurrence_bound {B : ℕ → ℝ} {B₀ Λ₀ Λ₁ : ℝ}
    (_hB₀ : 0 ≤ B₀) (hΛ₀ : 1 < Λ₀) (hΛ₁ : 0 ≤ Λ₁)
    (hbase : B 32 ≤ B₀)
    (hrec : ∀ m : ℕ, 32 ≤ m → B (m + 1) ≤ Λ₀ * B m + Λ₁) :
    ∀ m : ℕ, 32 ≤ m → B m ≤ Λ₀ ^ (m - 32) * (B₀ + Λ₁ / (Λ₀ - 1)) := by
  intro m hm
  set c := Λ₁ / (Λ₀ - 1)
  have hc_pos : 0 ≤ c := div_nonneg hΛ₁ (by linarith)
  have hc_eq : Λ₀ * c - c = Λ₁ := by
    dsimp [c]; field_simp [ne_of_gt (sub_pos.mpr hΛ₀)]
  -- Prove the sharper shifted invariant B (32 + k) + c ≤ Λ₀^k (B₀ + c)
  have hShift : ∀ k : ℕ, B (32 + k) + c ≤ Λ₀ ^ k * (B₀ + c) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have hst := hrec (32 + k) (by omega)
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ Λ₀)
      have hrew : 32 + (k + 1) = (32 + k) + 1 := by omega
      rw [hrew, pow_succ']
      linarith
  have hm_eq : 32 + (m - 32) = m := Nat.add_sub_of_le hm
  have h := hShift (m - 32)
  rw [hm_eq] at h
  linarith

/-! ## 5. Universal `r₀`-Independent Shell Sums (Claim 6.10 & Claim 6.11 eq. `(6.22)`) -/

/-- **Claim 6.11 (eq. `(6.22)`):** Universal `r₀`-independent Gaussian shell sum:
for every `λ ≥ 1`,
`∑' m : ℕ, (m + 2)^3 * exp(-(max 0 (m - 1))^2 / (5 λ)) ≤ 96375 * λ^2`. -/
theorem shell_sum_gaussian_quad_bound {lam : ℝ} (hlam : 1 ≤ lam) :
    let f : ℕ → ℝ := fun m => ((m : ℝ) + 2) ^ 3 * Real.exp (-((max (0 : ℝ) ((m : ℝ) - 1)) ^ 2) / (5 * lam))
    Summable f ∧ ∑' m : ℕ, f m ≤ 96375 * lam ^ 2 := by
  intro f
  have hlam_pos : 0 < lam := by linarith
  have hrt_ge1 : 1 ≤ Real.sqrt lam := by
    have : (1 : ℝ) = Real.sqrt 1 := by simp
    rw [this]; exact Real.sqrt_le_sqrt hlam
  have hrt_sq : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam_pos)
  set K : ℕ := Nat.ceil (Real.sqrt lam)
  have hK_ge_rt : Real.sqrt lam ≤ (K : ℝ) := Nat.le_ceil _
  have hK_ge1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := le_trans hrt_ge1 hK_ge_rt
    exact_mod_cast this
  have hK_lt : (K : ℝ) < Real.sqrt lam + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg lam)
  have hK_sq_ge : lam ≤ (K : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg lam]
  -- Pointwise tail bound for all m ≥ K + 1: f m ≤ 48000 lam^3 / (m - 1)^3
  have htail_pt : ∀ j : ℕ, f (K + 1 + j) ≤ 48000 * lam ^ 3 * (1 / ((K + j : ℕ) : ℝ) ^ 3) := by
    intro j
    dsimp [f]
    set k : ℕ := K + j
    have hk_ge1 : 1 ≤ k := by dsimp [k]; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk_ge1
    have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    have hm_eq : ((K + 1 + j : ℕ) : ℝ) = (k : ℝ) + 1 := by dsimp [k]; push_cast; ring
    rw [hm_eq]
    have hmax : max (0 : ℝ) ((k : ℝ) + 1 - 1) = (k : ℝ) := by
      rw [add_sub_cancel_right]; exact max_eq_right (le_of_lt hk_pos)
    rw [hmax]
    -- Apply u^3 / 6 ≤ exp u with u = k^2 / (5 lam) > 0
    set u := (k : ℝ) ^ 2 / (5 * lam)
    have hu_pos : 0 < u := by positivity
    have hexp_ge : u ^ 3 / 6 ≤ Real.exp u := cube_div_six_le_exp (le_of_lt hu_pos)
    have hexp_le : Real.exp (-u) ≤ 6 / u ^ 3 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos 3)]
      have h1 := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr (le_of_lt (Real.exp_pos u)))
      rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos u))] at h1
      linarith
    have hrew : -((k : ℝ) ^ 2) / (5 * lam) = -u := by dsimp [u]; ring
    rw [hrew]
    have hk3_le : ((k : ℝ) + 1 + 2) ^ 3 ≤ 64 * (k : ℝ) ^ 3 := by
      have h1 : (k : ℝ) + 1 + 2 ≤ 4 * (k : ℝ) := by linarith
      have h2 : ((k : ℝ) + 1 + 2) ^ 3 ≤ (4 * (k : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) h1 3
      linarith
    have hexp_nn : 0 ≤ Real.exp (-u) := le_of_lt (Real.exp_pos _)
    calc ((k : ℝ) + 1 + 2) ^ 3 * Real.exp (-u)
        ≤ (64 * (k : ℝ) ^ 3) * (6 / u ^ 3) :=
          mul_le_mul hk3_le hexp_le hexp_nn (by positivity)
      _ = 48000 * lam ^ 3 * (1 / (k : ℝ) ^ 3) := by
          dsimp [u]
          field_simp [ne_of_gt hk_pos, ne_of_gt hlam_pos]
          ring
  -- Summability of tail and full series
  have hsum_inv : Summable (fun j : ℕ => (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 3) := by
    have hnat3 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hcomm : (fun j : ℕ => (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 3) =
        (fun j : ℕ => (1 : ℝ) / ((j + K : ℕ) : ℝ) ^ 3) := by
      ext j; congr 3; omega
    rw [hcomm]
    exact (summable_nat_add_iff K).mpr hnat3
  have hsum_tail : Summable (fun j : ℕ => f (K + 1 + j)) := by
    apply Summable.of_nonneg_of_le (fun j => by dsimp [f]; positivity) htail_pt
    exact hsum_inv.mul_left (48000 * lam ^ 3)
  have hsum_full : Summable f := (summable_nat_add_iff (K + 1)).mp (by
    simpa [Nat.add_comm] using hsum_tail)
  refine ⟨hsum_full, ?_⟩
  -- Split ∑' f = (∑_{m < K + 1} f m) + ∑' j, f (K + 1 + j)
  rw [← hsum_full.sum_add_tsum_nat_add (K + 1)]
  -- Bound low part: ∑_{m < K + 1} f m ≤ 375 lam^2
  have hlow : ∑ m ∈ Finset.range (K + 1), f m ≤ 375 * lam ^ 2 := by
    have hK_le : (K : ℝ) + 1 ≤ 3 * Real.sqrt lam := by linarith
    have heach : ∀ m ∈ Finset.range (K + 1), f m ≤ 125 * (Real.sqrt lam) ^ 3 := by
      intro m hm
      rw [Finset.mem_range] at hm
      dsimp [f]
      have hexp1 : Real.exp (-((max (0 : ℝ) ((m : ℝ) - 1)) ^ 2) / (5 * lam)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      have hm_le : (m : ℝ) + 2 ≤ 5 * Real.sqrt lam := by
        have hm' : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hm
        linarith
      have hcube : ((m : ℝ) + 2) ^ 3 ≤ (5 * Real.sqrt lam) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hm_le 3
      calc ((m : ℝ) + 2) ^ 3 * Real.exp (-((max (0 : ℝ) ((m : ℝ) - 1)) ^ 2) / (5 * lam))
          ≤ ((m : ℝ) + 2) ^ 3 * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ ≤ (5 * Real.sqrt lam) ^ 3 := by linarith
        _ = 125 * (Real.sqrt lam) ^ 3 := by ring
    calc ∑ m ∈ Finset.range (K + 1), f m
        ≤ ∑ _m ∈ Finset.range (K + 1), (125 * (Real.sqrt lam) ^ 3) := Finset.sum_le_sum heach
      _ = ((K + 1 : ℕ) : ℝ) * (125 * (Real.sqrt lam) ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 * Real.sqrt lam) * (125 * (Real.sqrt lam) ^ 3) := by
          have : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 375 * ((Real.sqrt lam) ^ 2) ^ 2 := by ring
      _ = 375 * lam ^ 2 := by rw [hrt_sq]
  -- Bound high part: ∑' j, f (j + (K + 1)) ≤ 96000 lam^2
  have hhigh : ∑' j : ℕ, f (j + (K + 1)) ≤ 96000 * lam ^ 2 := by
    have hcomm : (fun j : ℕ => f (j + (K + 1))) = (fun j : ℕ => f (K + 1 + j)) := by
      ext j; congr 1; omega
    rw [hcomm]
    calc ∑' j : ℕ, f (K + 1 + j)
        ≤ ∑' j : ℕ, (48000 * lam ^ 3 * (1 / ((K + j : ℕ) : ℝ) ^ 3)) :=
          hsum_tail.tsum_le_tsum htail_pt (hsum_inv.mul_left _)
      _ = 48000 * lam ^ 3 * ∑' j : ℕ, (1 / ((K + j : ℕ) : ℝ) ^ 3) := tsum_mul_left
      _ ≤ 48000 * lam ^ 3 * (2 / (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (tsum_inv_cube_tail_le hK_ge1) (by positivity)
      _ ≤ 48000 * lam ^ 3 * (2 / lam) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) hlam_pos hK_sq_ge
      _ = 96000 * lam ^ 2 := by field_simp [ne_of_gt hlam_pos]; ring
  linarith

/-- **Claim 6.10 & Proposition 6.7 Exponential Tail Sum:**
`m ↦ (m + 2)^3 * exp(-m)` is summable, and for every `C > 0` there exists `R ≥ 200`
such that `C * ∑' j : ℕ, ((R - 100 + j : ℕ) + 2)^3 * exp(-(R - 100 + j)) < 1 / 2`. -/
theorem shell_sum_exp_tail_exists {C : ℝ} (hC : 0 < C) :
    Summable (fun m : ℕ => ((m : ℝ) + 2) ^ 3 * Real.exp (-(m : ℝ))) ∧
    ∃ R : ℕ, 200 ≤ R ∧
      C * ∑' j : ℕ, (((R - 100 + j : ℕ) : ℝ) + 2) ^ 3 *
        Real.exp (-((R - 100 + j : ℕ) : ℝ)) < 1 / 2 := by
  let g : ℕ → ℝ := fun m => ((m : ℝ) + 2) ^ 3 * Real.exp (-(m : ℝ))
  -- For m ≥ 1, exp(m) ≥ m^5 / 120, so (m+2)^3 exp(-m) ≤ 27 m^3 * 120 / m^5 = 3240 / m^2
  have hbound : ∀ m : ℕ, 1 ≤ m → g m ≤ 3240 * (1 / (m : ℝ) ^ 2) := by
    intro m hm
    dsimp [g]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h5 := Real.sum_le_exp_of_nonneg (le_of_lt hm_pos) 6
    simp [Finset.sum_range_succ, Nat.factorial] at h5
    have hpow5 : (m : ℝ) ^ 5 / 120 ≤ Real.exp (m : ℝ) := by
      have hrest : 0 ≤ 1 + (m : ℝ) + (m : ℝ) ^ 2 / 2 + (m : ℝ) ^ 3 / 6 + (m : ℝ) ^ 4 / 24 := by
        positivity
      linarith
    have hexp_le : Real.exp (-(m : ℝ)) ≤ 120 / (m : ℝ) ^ 5 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hm_pos 5)]
      have h1 := mul_le_mul_of_nonneg_left hpow5 (inv_nonneg.mpr (le_of_lt (Real.exp_pos (m : ℝ))))
      rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos (m : ℝ)))] at h1
      linarith
    have hcube : ((m : ℝ) + 2) ^ 3 ≤ 27 * (m : ℝ) ^ 3 := by
      have h1 : (m : ℝ) + 2 ≤ 3 * (m : ℝ) := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      linarith
    calc ((m : ℝ) + 2) ^ 3 * Real.exp (-(m : ℝ))
        ≤ (27 * (m : ℝ) ^ 3) * (120 / (m : ℝ) ^ 5) :=
          mul_le_mul hcube hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = 3240 * (1 / (m : ℝ) ^ 2) := by field_simp [ne_of_gt hm_pos]; ring
  have hnat2 : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum : Summable g := by
    have hshift : Summable (fun j : ℕ => g (j + 1)) := by
      apply Summable.of_nonneg_of_le (fun j => by dsimp [g]; positivity)
        (fun j => hbound (j + 1) (by omega))
      exact ((summable_nat_add_iff 1).mpr hnat2).mul_left 3240
    exact (summable_nat_add_iff 1).mp hshift
  refine ⟨hsum, ?_⟩
  -- Tails of a summable series tend to 0!
  have htend : Tendsto (fun N : ℕ => ∑' j : ℕ, g (N + j)) atTop (nhds 0) := by
    have h1 := hsum.tendsto_sum_tsum_nat
    -- ∑_{m < N} g m + ∑' j, g (N + j) = ∑' m, g m, so tail = tsum - partial sum → 0
    have hsub : ∀ N : ℕ, ∑' j : ℕ, g (N + j) = (∑' m : ℕ, g m) - ∑ m ∈ Finset.range N, g m := by
      intro N
      have hsp := hsum.sum_add_tsum_nat_add N
      have hcomm : (fun j : ℕ => g (j + N)) = (fun j : ℕ => g (N + j)) := by
        ext j; congr 1; omega
      rw [hcomm] at hsp
      linarith
    simp_rw [hsub]
    have ht : Tendsto (fun N : ℕ => (∑' m : ℕ, g m) - ∑ m ∈ Finset.range N, g m) atTop
        (nhds ((∑' m : ℕ, g m) - ∑' m : ℕ, g m)) :=
      tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    simpa [sub_self] using ht
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (1 / (2 * C)) (by positivity)
  refine ⟨max 200 (N₀ + 100), le_max_left _ _, ?_⟩
  have hge : N₀ ≤ max 200 (N₀ + 100) - 100 := by omega
  have hlt := hN₀ (max 200 (N₀ + 100) - 100) hge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun j => by dsimp [g]; positivity))] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hC
  have hr : C * (1 / (2 * C)) = 1 / 2 := by field_simp [ne_of_gt hC]
  linarith

end CurvedMCFMult1

end
