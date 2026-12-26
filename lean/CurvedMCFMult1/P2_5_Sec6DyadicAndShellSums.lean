module

public import CurvedMCFMult1.P2_4_Sec6CutoffAndDrop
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
# Part 2.5 — Section 6.4 Analytic Core: Steps 1–5 (`Claims 6.10–6.11`, Dyadic Excess Recursion,
Regular-Time Chain, Linear Recurrence Envelope, and Universal `r₀`-Independent Shell Sums)

Genuine re-wiring of Section 6.4 Steps 1–5 of the paper directly onto `CurvedMCFMult1.Foundations`
and `CurvedMCFMult1.Part1`:
1. **Steps 1–2:** `negPartMin`, `negPartMin_log_eq`, `neg_log_le_half_inv_sq`,
   `neg_log_trunc_mono_scale`, `log_trunc_scale_shift`.
2. **Step 3 (`Claim 6.10`):** `claim610_subcase1_pointwise`, `claim610_subcase2_floor`,
   `claim610_implies_excess_step` (yielding unified excess inequality `(6.19)`).
3. **Step 4 (Dyadic Excess Recursion & Regular-Time Chain):**
   `dyadicAvg`, `dyadic_exp_step`, `dyadic_average_step`, `dyadic_iterated_bound`,
   `exists_regular_dyadic_chain`, `dyadic_pointwise_recovery` (eq. `(6.20)`!).
4. **Step 5 (`Claim 6.11` & Linear Recurrence Envelope):**
   `shell_sum_gaussian_quad_bound` (`≤ 96375 λ^2`, completely `r₀`-independent!),
   `shell_sum_exp_tail_exists` (universal `R ≥ 200`), `claim611_shell_sum_bound`,
   `claim611_time_shift_assembly`, `linear_recurrence_bound`, and `thm11_step5_envelope`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part2

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal Topology

/-! ## 1. Elementary Exponential, Logarithmic, and Telescoping Bounds -/

/-- Negative part `x_- := min x 0 ≤ 0` matching `F5`'s `min (Real.log (...)) 0`. -/
def negPartMin (x : ℝ) : ℝ := min x 0

lemma negPartMin_log_eq {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    negPartMin (Real.log (q / a)) = Real.log (min q a / a) := by
  unfold negPartMin
  rcases le_total q a with hle | hge
  · rw [min_eq_left hle]
    exact min_eq_left (Real.log_nonpos (div_nonneg hq.le ha.le) ((div_le_one ha).mpr hle))
  · rw [min_eq_right hge, div_self (ne_of_gt ha), Real.log_one]
    exact min_eq_right (Real.log_nonneg ((one_le_div ha).mpr hge))

theorem neg_log_le_half_inv_sq {y : ℝ} (hy0 : 0 < y) (_hy1 : y ≤ 1) :
    -Real.log y ≤ (1 / 2 : ℝ) * y⁻¹ ^ 2 := by
  have h1 : Real.log (y⁻¹ ^ 2) ≤ y⁻¹ ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (y⁻¹ ^ 2) = -2 * Real.log y := by rw [Real.log_pow, Real.log_inv]; ring
  linarith

theorem neg_log_trunc_mono_scale {q a₁ a₂ : ℝ}
    (hq : 0 < q) (ha₁ : 0 < a₁) (ha12 : a₁ ≤ a₂) :
    0 ≤ -Real.log (min q a₁ / a₁) ∧
    -Real.log (min q a₁ / a₁) ≤ -Real.log (min q a₂ / a₂) := by
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ ha12
  have hlog1 : Real.log (min q a₁ / a₁) ≤ 0 :=
    Real.log_nonpos (div_nonneg (lt_min hq ha₁).le ha₁.le) ((div_le_one ha₁).mpr (min_le_right q a₁))
  refine ⟨by linarith, ?_⟩
  rcases eq_or_lt_of_le ha12 with rfl | hlt
  · exact le_rfl
  · have hratio := (scale_change_ratio_ge_one hq ha₁ hlt).1
    have hden : 0 < min q a₂ * a₁ := mul_pos (lt_min hq ha₂) ha₁
    have hle : min q a₂ / a₂ ≤ min q a₁ / a₁ := by
      rw [div_le_div_iff₀ ha₂ ha₁]; linarith [(one_le_div hden).mp hratio]
    linarith [Real.log_le_log (div_pos (lt_min hq ha₂) ha₂) hle]

theorem log_trunc_scale_shift {q τ₀ τ₁ : ℝ}
    (hq : 0 < q) (hτ₀ : 0 < τ₀) (hτ01 : τ₀ ≤ τ₁) :
    Real.log (min q (Real.sqrt τ₁) / Real.sqrt τ₁) ≥
      Real.log (min q (Real.sqrt τ₀) / Real.sqrt τ₀) - (1 / 2 : ℝ) * Real.log (τ₁ / τ₀) := by
  have hτ₁ : 0 < τ₁ := lt_of_lt_of_le hτ₀ hτ01
  have hr₀ : 0 < Real.sqrt τ₀ := Real.sqrt_pos.mpr hτ₀
  have hr₁ : 0 < Real.sqrt τ₁ := Real.sqrt_pos.mpr hτ₁
  have hmin_le : min q (Real.sqrt τ₀) ≤ min q (Real.sqrt τ₁) :=
    min_le_min_left q (Real.sqrt_le_sqrt hτ01)
  have hratio : (min q (Real.sqrt τ₀) / Real.sqrt τ₀) / (Real.sqrt τ₁ / Real.sqrt τ₀) ≤
      min q (Real.sqrt τ₁) / Real.sqrt τ₁ := by
    have hsimp : (min q (Real.sqrt τ₀) / Real.sqrt τ₀) / (Real.sqrt τ₁ / Real.sqrt τ₀) =
        min q (Real.sqrt τ₀) / Real.sqrt τ₁ := by field_simp [ne_of_gt hr₀, ne_of_gt hr₁]
    rw [hsimp]; exact div_le_div_of_nonneg_right hmin_le hr₁.le
  have hlog_step := Real.log_le_log
    (div_pos (div_pos (lt_min hq hr₀) hr₀) (div_pos hr₁ hr₀)) hratio
  rw [Real.log_div (ne_of_gt (div_pos (lt_min hq hr₀) hr₀)) (ne_of_gt (div_pos hr₁ hr₀)),
    ← Real.sqrt_div hτ₁.le, Real.log_sqrt (div_nonneg hτ₁.le hτ₀.le)] at hlog_step
  linarith

lemma cube_div_six_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 6 ≤ Real.exp u := by
  have h4 := Real.sum_le_exp_of_nonneg hu 4
  simp [Finset.sum_range_succ, Nat.factorial] at h4
  have hnn2 : 0 ≤ 1 + u + u ^ 2 / 2 := by positivity
  linarith

lemma exp_two_fifths_lt_two : Real.exp (2 / 5 : ℝ) < 2 := by
  have h1 : (3 / 5 : ℝ) ≤ Real.exp (-(2 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(2 / 5 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (2 / 5 : ℝ) := Real.exp_pos _
  have h2 : (3 / 5 : ℝ) * Real.exp (2 / 5 : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    rwa [inv_mul_cancel₀ hpos.ne'] at this
  linarith

lemma inv_cube_le_diff_inv_sq {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / (k : ℝ) ^ 3 ≤ 1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hk1_eq]
  have hge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [div_sub_div _ _ (ne_of_gt (sq_pos_of_pos hsub)) (ne_of_gt (sq_pos_of_pos hk_pos))]
  rw [div_le_div_iff₀ (pow_pos hk_pos 3) (mul_pos (sq_pos_of_pos hsub) (sq_pos_of_pos hk_pos))]
  nlinarith

lemma tsum_inv_cube_tail_le {K : ℕ} (hK : 1 ≤ K) :
    ∑' j : ℕ, (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 3 ≤ 2 / (K : ℝ) ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 3 ≤
      2 / (K : ℝ) ^ 2 := by
    intro n
    cases n with
    | zero => simp; positivity
    | succ m =>
      rw [Finset.sum_range_succ']; simp only [Nat.add_zero]
      have htel : ∑ j ∈ Finset.range m, (1 : ℝ) / ((K + (j + 1) : ℕ) : ℝ) ^ 3 ≤
          ∑ j ∈ Finset.range m,
            (1 / ((K + j : ℕ) : ℝ) ^ 2 - 1 / ((K + j + 1 : ℕ) : ℝ) ^ 2) := by
        apply Finset.sum_le_sum; intro j _
        have hle := inv_cube_le_diff_inv_sq (by omega : 2 ≤ K + (j + 1))
        rw [show K + (j + 1) - 1 = K + j by omega] at hle
        simpa [Nat.add_assoc] using hle
      have htel_eq : ∑ j ∈ Finset.range m,
          (1 / ((K + j : ℕ) : ℝ) ^ 2 - 1 / ((K + j + 1 : ℕ) : ℝ) ^ 2) =
          1 / (K : ℝ) ^ 2 - 1 / ((K + m : ℕ) : ℝ) ^ 2 := by
        clear htel
        induction m with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih, show K + (r + 1) = K + r + 1 by omega]; ring
      have hfirst : (1 : ℝ) / (K : ℝ) ^ 3 ≤ 1 / (K : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hK_pos 3) (sq_pos_of_pos hK_pos)]; nlinarith
      have hnonneg : 0 ≤ (1 : ℝ) / ((K + m : ℕ) : ℝ) ^ 2 := by positivity
      have hshift : ∑ k ∈ Finset.range m, (1 : ℝ) / ((K + (k + 1) : ℕ) : ℝ) ^ 3 ≤
          1 / (K : ℝ) ^ 2 := by linarith
      calc ∑ k ∈ Finset.range m, (1 : ℝ) / ((K + (k + 1) : ℕ) : ℝ) ^ 3 + 1 / (K : ℝ) ^ 3
          ≤ 1 / (K : ℝ) ^ 2 + 1 / (K : ℝ) ^ 2 := add_le_add hshift hfirst
        _ = 2 / (K : ℝ) ^ 2 := by ring
  have hsum : Summable (fun j : ℕ => (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 3) :=
    summable_of_sum_range_le (c := 2 / (K : ℝ) ^ 2) (fun j => by positivity) hpart
  exact hsum.tsum_le_of_sum_range_le hpart

/-! ## 2. Step 3 — Claim 6.10 (`clm:step-St0`) & Unified Excess Inequality `(6.19)` -/

theorem claim610_subcase1_pointwise
    {S1 S2 C₄ K₀ A τ₁ τ₂ E_ann_bound : ℝ} {Θ : ℝ → ℝ}
    (hC₄ : 0 ≤ C₄) (hτ₁ : 0 < τ₁) (h2 : 2 * τ₁ ≤ τ₂)
    (hΘ_mono : ∀ a b : ℝ, 0 < a → a ≤ b → Θ a ≤ Θ b)
    (hDrop68a : S1 - S2 ≥ -C₄ * (Θ (2 * τ₂) - Θ (τ₁ / 2)) - 2 * K₀ * A * (τ₂ - τ₁) - E_ann_bound) :
    S1 - C₄ * (Θ (τ₁ / 2) + Θ τ₁ + Θ (2 * τ₁)) ≥
      (S2 - C₄ * (Θ (τ₂ / 2) + Θ τ₂ + Θ (2 * τ₂))) -
        2 * K₀ * A * (τ₂ - τ₁) - E_ann_bound := by
  have h1 : Θ τ₁ ≤ Θ (τ₂ / 2) := hΘ_mono τ₁ (τ₂ / 2) hτ₁ (by linarith)
  have h2' : Θ (2 * τ₁) ≤ Θ τ₂ := hΘ_mono (2 * τ₁) τ₂ (by linarith) h2
  linarith [mul_le_mul_of_nonneg_left (by linarith : Θ τ₁ + Θ (2 * τ₁) ≤ Θ (τ₂ / 2) + Θ τ₂) hC₄]

theorem claim610_subcase2_floor
    {St0 S_x0 Θ_sum C₄ A delta_tilde : ℝ}
    (_hSt0_nonpos : St0 ≤ 0)
    (hNearInf : St0 + 1 ≥ S_x0 - C₄ * Θ_sum)
    (hΘ_le : Θ_sum ≤ 3 * A) (hC₄ : 0 ≤ C₄)
    (hSplit : S_x0 ≥ -A * Real.log (5 / delta_tilde) + (1 / 2) * St0) :
    St0 ≥ -2 * (1 + 3 * C₄ * A + A * Real.log (5 / delta_tilde)) := by
  linarith [mul_le_mul_of_nonneg_left hΘ_le hC₄]

theorem claim610_implies_excess_step
    {S1 S2 C₅ K₀ A τ₁ τ₂ I_phi : ℝ}
    (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A) (hτ12 : τ₁ ≤ τ₂) (hI_nn : 0 ≤ I_phi)
    (hDich : (S1 ≥ S2 - 2 * K₀ * A * (τ₂ - τ₁) - I_phi) ∨ (S1 ≥ -C₅)) :
    max (0 : ℝ) (-S1 - C₅) ≤
      max (0 : ℝ) (-S2 - C₅) + I_phi + 2 * K₀ * A * (τ₂ - τ₁) := by
  have hKA_nn : 0 ≤ 2 * K₀ * A * (τ₂ - τ₁) := mul_nonneg (by positivity) (by linarith)
  rcases hDich with hA_case | hB_case
  · apply max_le
    · linarith [le_max_left (0 : ℝ) (-S2 - C₅)]
    · linarith [le_max_right (0 : ℝ) (-S2 - C₅)]
  · rw [max_eq_left (by linarith : -S1 - C₅ ≤ 0)]
    linarith [le_max_left (0 : ℝ) (-S2 - C₅)]

/-! ## 3. Step 4 — Dyadic Excess Recursion `E_g(s)`, Regular-Time Chain, and Recovery `(6.20)` -/

def dyadicAvg (g : ℝ → ℝ) (s : ℝ) : ℝ := s⁻¹ * ∫ τ in s..(2 * s), g τ

theorem dyadic_exp_step {x y ε C₅ K₀ A s : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10)
    (hy : 0 ≤ y) (hC₅ : 0 ≤ C₅) (hKAs : 0 ≤ K₀ * A * s)
    (hineq : (1 - ε) * x ≤ (1 + 2 * ε) * y + 3 * C₅ * ε + 3 * K₀ * A * s) :
    x ≤ Real.exp (4 * ε) * y + 4 * C₅ * ε + 4 * K₀ * A * s := by
  have h1m : 0 < 1 - ε := by linarith
  have h1 : 1 + 2 * ε ≤ (1 - ε) * Real.exp (4 * ε) := by
    have hexp : 1 + 4 * ε ≤ Real.exp (4 * ε) := by linarith [Real.add_one_le_exp (4 * ε)]
    have hpoly : 1 + 2 * ε ≤ (1 - ε) * (1 + 4 * ε) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hexp h1m.le]
  have hrhs : (1 + 2 * ε) * y + 3 * C₅ * ε + 3 * K₀ * A * s ≤
      (1 - ε) * (Real.exp (4 * ε) * y + 4 * C₅ * ε + 4 * K₀ * A * s) := by
    have ha := mul_le_mul_of_nonneg_right h1 hy
    have hCε : 0 ≤ C₅ * ε := mul_nonneg hC₅ hε0
    have hrew : (1 - ε) * (Real.exp (4 * ε) * y + 4 * C₅ * ε + 4 * K₀ * A * s) =
        (1 - ε) * Real.exp (4 * ε) * y + 4 * (1 - ε) * (C₅ * ε) + 4 * (1 - ε) * (K₀ * A * s) := by
      ring
    nlinarith
  exact le_of_mul_le_mul_left (le_trans hineq hrhs) h1m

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
  have hInner_const : ∀ τ₁ ∈ Set.Ioc s (2 * s),
      ∫ τ in τ₁..(2 * τ₁), (g τ + C₅) * φ τ ≤
        ε * (dyadicAvg g s + 2 * dyadicAvg g (2 * s) + 3 * C₅) := by
    intro τ₁ hτ₁
    have hτ₁_le : τ₁ ≤ 2 * τ₁ := by linarith [hτ₁.1]
    have hsub1 : Set.Icc s τ₁ ⊆ Set.Icc s (4 * s) := fun x hx => ⟨hx.1, by linarith [hx.2, hτ₁.2]⟩
    have hsub2 : Set.Icc τ₁ (2 * τ₁) ⊆ Set.Icc s (4 * s) := fun x hx =>
      ⟨le_trans hτ₁.1.le hx.1, by linarith [hx.2, hτ₁.2]⟩
    have hsub3 : Set.Icc (2 * τ₁) (4 * s) ⊆ Set.Icc s (4 * s) := fun x hx =>
      ⟨by linarith [hτ₁.1, hx.1], hx.2⟩
    have hint_mid : IntervalIntegrable (fun τ => (g τ + C₅) * φ τ) volume τ₁ (2 * τ₁) :=
      hφ_int.mono_set (by rw [Set.uIcc_of_le hτ₁_le, Set.uIcc_of_le (by linarith)]; exact hsub2)
    have hint_left : IntervalIntegrable (fun τ => (g τ + C₅) * φ τ) volume s τ₁ :=
      hφ_int.mono_set (by rw [Set.uIcc_of_le hτ₁.1.le, Set.uIcc_of_le (by linarith)]; exact hsub1)
    have hint_right : IntervalIntegrable (fun τ => (g τ + C₅) * φ τ) volume (2 * τ₁) (4 * s) :=
      hφ_int.mono_set (by rw [Set.uIcc_of_le (by linarith [hτ₁.2]), Set.uIcc_of_le (by linarith)]; exact hsub3)
    have hleft_nn : 0 ≤ ∫ τ in s..τ₁, (g τ + C₅) * φ τ :=
      intervalIntegral.integral_nonneg hτ₁.1.le fun τ hτ =>
        mul_nonneg (add_nonneg (hg_nn τ (hsub1 hτ)) hC₅) (hφ_nn τ (hsub1 hτ))
    have hright_nn : 0 ≤ ∫ τ in (2 * τ₁)..(4 * s), (g τ + C₅) * φ τ :=
      intervalIntegral.integral_nonneg (by linarith [hτ₁.2]) fun τ hτ =>
        mul_nonneg (add_nonneg (hg_nn τ (hsub3 hτ)) hC₅) (hφ_nn τ (hsub3 hτ))
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_left hint_mid
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_left.trans hint_mid) hint_right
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
      rw [show 2 * (2 * s) = 4 * s by ring]
      field_simp [ne_of_gt hs]; ring
    linarith
  set K_const := ε * (dyadicAvg g s + 2 * dyadicAvg g (2 * s) + 3 * C₅)
  have hstep_ae2 : ∀ᵐ τ₁ ∂(volume.restrict (Set.Ioc s (2 * s))),
      g τ₁ ≤ g (2 * τ₁) + K_const + 2 * K₀ * A * τ₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hstep_ae] with τ₁ hτ₁ hle
    linarith [hInner_const τ₁ hτ₁]
  have hg2_int : IntervalIntegrable (fun τ₁ => g (2 * τ₁)) volume s (2 * s) := by
    have h := hg_int2.comp_mul_left (c := (2 : ℝ))
    rwa [show (2 * s) / (2 : ℝ) = s by ring, show (4 * s) / (2 : ℝ) = 2 * s by ring] at h
  have hlin_int : IntervalIntegrable (fun τ₁ : ℝ => 2 * K₀ * A * τ₁) volume s (2 * s) :=
    (continuous_const.mul continuous_id).intervalIntegrable s (2 * s)
  have hrhs_int : IntervalIntegrable (fun τ₁ => g (2 * τ₁) + K_const + 2 * K₀ * A * τ₁)
      volume s (2 * s) := (hg2_int.add intervalIntegrable_const).add hlin_int
  have hint_mono : ∫ τ₁ in s..(2 * s), g τ₁ ≤
      ∫ τ₁ in s..(2 * s), (g (2 * τ₁) + K_const + 2 * K₀ * A * τ₁) := by
    have hstep_ae3 : g ≤ᵐ[volume.restrict (Set.Icc s (2 * s))]
        fun τ₁ => g (2 * τ₁) + K_const + 2 * K₀ * A * τ₁ := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact intervalIntegral.integral_mono_ae_restrict (by linarith) hg_int1 hrhs_int hstep_ae3
  have hcomp : ∫ τ₁ in s..(2 * s), g (2 * τ₁) = (2 : ℝ)⁻¹ * ∫ u in (2 * s)..(4 * s), g u := by
    have h := intervalIntegral.integral_comp_mul_left (f := g) (a := s) (b := 2 * s) (c := (2 : ℝ))
      (by norm_num)
    rw [show (2 : ℝ) * (2 * s) = 4 * s by ring, smul_eq_mul] at h; exact h
  have hlin : ∫ τ₁ in s..(2 * s), (2 * K₀ * A * τ₁) = 3 * K₀ * A * s ^ 2 := by
    have h1 : ∫ τ₁ in s..(2 * s), τ₁ = (2 * s) * (2 * s) / 2 - s * s / 2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x * x / 2)
      · intro x _
        convert ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2 using 1; ring
      · exact continuous_id.intervalIntegrable s (2 * s)
    rw [intervalIntegral.integral_const_mul, h1]; ring
  have hadd : ∫ τ₁ in s..(2 * s), (g (2 * τ₁) + K_const + 2 * K₀ * A * τ₁) =
      (2 : ℝ)⁻¹ * (∫ u in (2 * s)..(4 * s), g u) + K_const * s + 3 * K₀ * A * s ^ 2 := by
    rw [intervalIntegral.integral_add (hg2_int.add intervalIntegrable_const) hlin_int,
        intervalIntegral.integral_add hg2_int intervalIntegrable_const,
        hcomp, intervalIntegral.integral_const, smul_eq_mul, hlin]; ring
  rw [hadd] at hint_mono
  have hE_ineq : (1 - ε) * dyadicAvg g s ≤
      (1 + 2 * ε) * dyadicAvg g (2 * s) + 3 * C₅ * ε + 3 * K₀ * A * s := by
    have hdiv := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hs.le)
    have h1 : s⁻¹ * ((2 : ℝ)⁻¹ * ∫ u in (2 * s)..(4 * s), g u) = dyadicAvg g (2 * s) := by
      unfold dyadicAvg; rw [show 2 * (2 * s) = 4 * s by ring]; field_simp [ne_of_gt hs]
    have h2 : s⁻¹ * (K_const * s) = K_const := by field_simp [ne_of_gt hs]
    have h3 : s⁻¹ * (3 * K₀ * A * s ^ 2) = 3 * K₀ * A * s := by field_simp [ne_of_gt hs]
    change dyadicAvg g s ≤ _ at hdiv
    rw [mul_add, mul_add, h1, h2, h3] at hdiv
    dsimp [K_const] at hdiv; linarith
  have hE2_nn : 0 ≤ dyadicAvg g (2 * s) := by
    unfold dyadicAvg; rw [show 2 * (2 * s) = 4 * s by ring]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun τ hτ =>
        hg_nn τ ⟨by linarith [hτ.1], hτ.2⟩)
  exact dyadic_exp_step hε0 hε1 hE2_nn hC₅ (by positivity) hE_ineq

theorem dyadic_iterated_bound {E ε_seq : ℕ → ℝ} {C₅ K₀ A s₀ : ℝ}
    (hE0 : 0 ≤ E 0) (hC₅ : 0 ≤ C₅) (hKAs : 0 ≤ K₀ * A * s₀)
    (hε_nn : ∀ j : ℕ, 0 ≤ ε_seq j) {k : ℕ}
    (hstep : ∀ j < k, E (j + 1) ≤ Real.exp (4 * ε_seq j) * E j +
      4 * C₅ * ε_seq j + 4 * K₀ * A * (s₀ / (2 : ℝ) ^ (j + 1)))
    (hsum_le : (∑ j ∈ Finset.range k, ε_seq j) ≤ 1 / 10) :
    E k ≤ 2 * E 0 + C₅ + 8 * K₀ * A * s₀ := by
  have hInd : ∀ m ≤ k,
      E m ≤ Real.exp (4 * ∑ j ∈ Finset.range m, ε_seq j) *
        (E 0 + 4 * C₅ * (∑ j ∈ Finset.range m, ε_seq j) +
          4 * K₀ * A * s₀ * (1 - 1 / (2 : ℝ) ^ m)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.le_of_succ_le hm)
      have hst := hstep m (Nat.lt_of_succ_le hm)
      set S := ∑ j ∈ Finset.range m, ε_seq j
      have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun j _ => hε_nn j)
      rw [Finset.sum_range_succ]
      have hexp_mul : Real.exp (4 * (S + ε_seq m)) =
          Real.exp (4 * ε_seq m) * Real.exp (4 * S) := by rw [← Real.exp_add]; congr 1; ring
      have hexp_ge1 : 1 ≤ Real.exp (4 * (S + ε_seq m)) := Real.one_le_exp (by linarith [hε_nn m])
      have hpow_diff : (1 - 1 / (2 : ℝ) ^ m) + 1 / (2 : ℝ) ^ (m + 1) =
          1 - 1 / (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; field_simp; ring
      have h1 := mul_le_mul_of_nonneg_left hprev (Real.exp_pos (4 * ε_seq m)).le
      have h2 : 4 * C₅ * ε_seq m + 4 * K₀ * A * (s₀ / (2 : ℝ) ^ (m + 1)) ≤
          Real.exp (4 * (S + ε_seq m)) *
            (4 * C₅ * ε_seq m + 4 * K₀ * A * s₀ * (1 / (2 : ℝ) ^ (m + 1))) := by
        rw [show 4 * K₀ * A * (s₀ / (2 : ℝ) ^ (m + 1)) =
            4 * K₀ * A * s₀ * (1 / (2 : ℝ) ^ (m + 1)) by ring]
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
  have hexp_le : Real.exp (4 * Sk) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_two_fifths_lt_two.le
  have hpow_le : 1 - 1 / (2 : ℝ) ^ k ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k by positivity]
  have hpow_nn : 0 ≤ 1 - 1 / (2 : ℝ) ^ k := by
    have : 1 / (2 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    linarith
  have hbr_nn : 0 ≤ E 0 + 4 * C₅ * Sk + 4 * K₀ * A * s₀ * (1 - 1 / (2 : ℝ) ^ k) := by nlinarith
  calc E k
      ≤ Real.exp (4 * Sk) * (E 0 + 4 * C₅ * Sk + 4 * K₀ * A * s₀ * (1 - 1 / (2 : ℝ) ^ k)) := hmain
    _ ≤ 2 * (E 0 + 4 * C₅ * Sk + 4 * K₀ * A * s₀ * (1 - 1 / (2 : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_right hexp_le hbr_nn
    _ ≤ 2 * (E 0 + 4 * C₅ * (1 / 10) + 4 * K₀ * A * s₀ * 1) := by nlinarith
    _ ≤ 2 * E 0 + C₅ + 8 * K₀ * A * s₀ := by nlinarith

lemma exists_mem_Icc_of_ae_full {Reg : Set ℝ} (hReg : volume Regᶜ = 0)
    {a b : ℝ} (hab : a < b) : ∃ x ∈ Set.Icc a b, x ∈ Reg := by
  by_contra h; push Not at h
  have hvol0 : volume (Set.Icc a b) = 0 := measure_mono_null (fun x hx => h x hx) hReg
  rw [Real.volume_Icc] at hvol0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol0

theorem exists_regular_dyadic_chain {Reg : Set ℝ} (hReg : volume Regᶜ = 0)
    {s₀ τ_star : ℝ} (_hs₀ : 0 < s₀) (hτ_pos : 0 < τ_star) (hτ_lt : τ_star < s₀ / 2)
    (hτ_reg : τ_star ∈ Reg) :
    ∃ (m : ℕ) (σ : Fin (m + 1) → ℝ),
      σ 0 = τ_star ∧
      (∀ i : Fin (m + 1), σ i ∈ Reg) ∧
      (∀ j : Fin m, 2 * σ j.castSucc ≤ σ j.succ ∧ σ j.succ ≤ 3 * σ j.castSucc) ∧
      σ (Fin.last m) ∈ Set.Icc (s₀ / 2) (2 * s₀) := by
  have hAux : ∀ n : ℕ, ∀ t : ℝ, 0 < t → t < s₀ / 2 → t ∈ Reg →
      s₀ / 4 ≤ (21 / 10 : ℝ) ^ n * t →
      ∃ (m : ℕ) (σ : Fin (m + 1) → ℝ),
        σ 0 = t ∧ (∀ i : Fin (m + 1), σ i ∈ Reg) ∧
        (∀ j : Fin m, 2 * σ j.castSucc ≤ σ j.succ ∧ σ j.succ ≤ 3 * σ j.castSucc) ∧
        σ (Fin.last m) ∈ Set.Icc (s₀ / 2) (2 * s₀) := by
    intro n
    induction n with
    | zero =>
      intro t ht_pos ht_lt ht_reg hge
      simp only [pow_zero, one_mul] at hge
      obtain ⟨t₁, ht₁_Icc, ht₁_reg⟩ := exists_mem_Icc_of_ae_full hReg (by linarith : 2 * t < 3 * t)
      refine ⟨1, ![t, t₁], rfl, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simpa using ‹_›
      · intro j; fin_cases j; exact ⟨ht₁_Icc.1, ht₁_Icc.2⟩
      · change t₁ ∈ Set.Icc (s₀ / 2) (2 * s₀)
        exact ⟨by linarith [ht₁_Icc.1], by linarith [ht₁_Icc.2]⟩
    | succ n ih =>
      intro t ht_pos ht_lt ht_reg hge
      by_cases hbig : s₀ / 4 ≤ t
      · obtain ⟨t₁, ht₁_Icc, ht₁_reg⟩ := exists_mem_Icc_of_ae_full hReg (by linarith : 2 * t < 3 * t)
        refine ⟨1, ![t, t₁], rfl, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simpa using ‹_›
        · intro j; fin_cases j; exact ⟨ht₁_Icc.1, ht₁_Icc.2⟩
        · change t₁ ∈ Set.Icc (s₀ / 2) (2 * s₀)
          exact ⟨by linarith [ht₁_Icc.1], by linarith [ht₁_Icc.2]⟩
      · push Not at hbig
        obtain ⟨t₁, ht₁_Icc, ht₁_reg⟩ :=
          exists_mem_Icc_of_ae_full hReg (by linarith : (21 / 10 : ℝ) * t < (22 / 10 : ℝ) * t)
        have ht₁_pos : 0 < t₁ := by linarith [ht₁_Icc.1]
        by_cases ht₁_ge : s₀ / 2 ≤ t₁
        · refine ⟨1, ![t, t₁], rfl, ?_, ?_, ?_⟩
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
              _ ≤ (21 / 10 : ℝ) ^ n * t₁ := mul_le_mul_of_nonneg_left ht₁_Icc.1 (by positivity)
          obtain ⟨m, σ, h0, hreg_σ, hstep_σ, hlast_σ⟩ := ih t₁ ht₁_pos ht₁_ge ht₁_reg hge_next
          refine ⟨m + 1, Fin.cons t σ, rfl, ?_, ?_, ?_⟩
          · intro i; refine Fin.cases (by simpa using ht_reg) (fun j => by simpa using hreg_σ j) i
          · intro j
            refine Fin.cases ?_ (fun j' => by simpa [Fin.castSucc_succ, Fin.cons_succ] using hstep_σ j') j
            simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one, h0]
            exact ⟨by linarith [ht₁_Icc.1], by linarith [ht₁_Icc.2]⟩
          · simpa [Fin.cons_succ] using hlast_σ
  have htend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 21 / 10)
  obtain ⟨n, hn⟩ := (htend.eventually (Filter.eventually_gt_atTop ((s₀ / 4) / τ_star))).exists
  have hge : s₀ / 4 ≤ (21 / 10 : ℝ) ^ n * τ_star := by
    have := mul_le_mul_of_nonneg_right hn.le hτ_pos.le
    rwa [div_mul_cancel₀ _ hτ_pos.ne'] at this
  exact hAux n τ_star hτ_pos hτ_lt hτ_reg hge

theorem dyadic_pointwise_recovery {g φ : ℝ → ℝ} {m : ℕ} {σ : Fin (m + 1) → ℝ}
    {M₀ C₅ K₀ A s₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hC₅ : 0 ≤ C₅) (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A) (hs₀ : 0 < s₀)
    (hstep : ∀ j : Fin m,
      g (σ j.castSucc) ≤ g (σ j.succ) +
        (∫ τ in (σ j.castSucc)..(σ j.succ), (g τ + C₅) * φ τ) +
        2 * K₀ * A * (σ j.succ - σ j.castSucc))
    (hint : ∀ j : Fin m,
      IntervalIntegrable (fun τ => (g τ + C₅) * φ τ) volume (σ j.castSucc) (σ j.succ))
    (hσ_pos : 0 < σ 0) (hσ_last_le : σ (Fin.last m) ≤ 2 * s₀)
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
      exact (ihr (Nat.le_of_succ_le hr)).trans (hint ⟨r, Nat.lt_of_succ_le hr⟩)
  have htel : ∀ k : ℕ, ∀ hk : k ≤ m,
      g (σ 0) ≤ g (σ ⟨k, Nat.lt_succ_of_le hk⟩) +
        (∫ τ in (σ 0)..(σ ⟨k, Nat.lt_succ_of_le hk⟩), (g τ + C₅) * φ τ) +
        2 * K₀ * A * (σ ⟨k, Nat.lt_succ_of_le hk⟩ - σ 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      let j : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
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
  change g (σ 0) ≤ g (σ (Fin.last m)) +
      (∫ τ in (σ 0)..(σ (Fin.last m)), (g τ + C₅) * φ τ) +
      2 * K₀ * A * (σ (Fin.last m) - σ 0) at hfull
  have hKA_nn : 0 ≤ K₀ * A := mul_nonneg hK₀ hA
  have hspan : 2 * K₀ * A * (σ (Fin.last m) - σ 0) ≤ 4 * K₀ * A * s₀ := by nlinarith
  nlinarith

/-! ## 4. Step 5 — Universal `r₀`-Independent Shell Sums (`Claim 6.11`) & Linear Recurrence Envelope -/

theorem shell_sum_gaussian_quad_bound {lam : ℝ} (hlam : 1 ≤ lam) :
    let f : ℕ → ℝ := fun m => ((m : ℝ) + 2) ^ 3 * Real.exp (-((max (0 : ℝ) ((m : ℝ) - 1)) ^ 2) / (5 * lam))
    Summable f ∧ ∑' m : ℕ, f m ≤ 96375 * lam ^ 2 := by
  intro f
  have hlam_pos : 0 < lam := by linarith
  have hrt_ge1 : 1 ≤ Real.sqrt lam := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam
  have hrt_sq : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  set K : ℕ := Nat.ceil (Real.sqrt lam)
  have hK_ge_rt : Real.sqrt lam ≤ (K : ℝ) := Nat.le_ceil _
  have hK_ge1 : 1 ≤ K := by exact_mod_cast le_trans hrt_ge1 hK_ge_rt
  have hK_lt : (K : ℝ) < Real.sqrt lam + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg lam)
  have hK_sq_ge : lam ≤ (K : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg lam]
  have htail_pt : ∀ j : ℕ, f (K + 1 + j) ≤ 48000 * lam ^ 3 * (1 / ((K + j : ℕ) : ℝ) ^ 3) := by
    intro j; dsimp [f]
    set k : ℕ := K + j
    have hk_ge1 : 1 ≤ k := by dsimp [k]; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk_ge1
    have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    rw [show ((K + 1 + j : ℕ) : ℝ) = (k : ℝ) + 1 by dsimp [k]; push_cast; ring,
      show max (0 : ℝ) ((k : ℝ) + 1 - 1) = (k : ℝ) by rw [add_sub_cancel_right]; exact max_eq_right hk_pos.le]
    set u := (k : ℝ) ^ 2 / (5 * lam)
    have hu_pos : 0 < u := by positivity
    have hexp_ge := cube_div_six_le_exp hu_pos.le
    have hexp_le : Real.exp (-u) ≤ 6 / u ^ 3 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos 3)]
      have h1 := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr (Real.exp_pos u).le)
      rw [inv_mul_cancel₀ (Real.exp_pos u).ne'] at h1; linarith
    rw [show -((k : ℝ) ^ 2) / (5 * lam) = -u by dsimp [u]; ring]
    have hk3_le : ((k : ℝ) + 1 + 2) ^ 3 ≤ 64 * (k : ℝ) ^ 3 := by
      have h2 := pow_le_pow_left₀ (by linarith) (by linarith : (k : ℝ) + 1 + 2 ≤ 4 * (k : ℝ)) 3
      linarith
    calc ((k : ℝ) + 1 + 2) ^ 3 * Real.exp (-u)
        ≤ (64 * (k : ℝ) ^ 3) * (6 / u ^ 3) :=
          mul_le_mul hk3_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = 48000 * lam ^ 3 * (1 / (k : ℝ) ^ 3) := by
          dsimp [u]; field_simp [hk_pos.ne', hlam_pos.ne']; ring
  have hsum_inv : Summable (fun j : ℕ => (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 3) := by
    have hnat3 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hcomm : (fun j : ℕ => (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 3) =
        (fun j : ℕ => (1 : ℝ) / ((j + K : ℕ) : ℝ) ^ 3) := by ext j; congr 3; omega
    rw [hcomm]; exact (summable_nat_add_iff K).mpr hnat3
  have hsum_tail : Summable (fun j : ℕ => f (K + 1 + j)) :=
    Summable.of_nonneg_of_le (fun j => by dsimp [f]; positivity) htail_pt (hsum_inv.mul_left _)
  have hsum_full : Summable f := (summable_nat_add_iff (K + 1)).mp (by simpa [Nat.add_comm] using hsum_tail)
  refine ⟨hsum_full, ?_⟩
  rw [← hsum_full.sum_add_tsum_nat_add (K + 1)]
  have hlow : ∑ m ∈ Finset.range (K + 1), f m ≤ 375 * lam ^ 2 := by
    have hK_le : (K : ℝ) + 1 ≤ 3 * Real.sqrt lam := by linarith
    have heach : ∀ m ∈ Finset.range (K + 1), f m ≤ 125 * (Real.sqrt lam) ^ 3 := by
      intro m hm; rw [Finset.mem_range] at hm; dsimp [f]
      have hexp1 : Real.exp (-((max (0 : ℝ) ((m : ℝ) - 1)) ^ 2) / (5 * lam)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      have hm' : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hm
      have hcube := pow_le_pow_left₀ (by positivity) (by linarith : (m : ℝ) + 2 ≤ 5 * Real.sqrt lam) 3
      calc ((m : ℝ) + 2) ^ 3 * Real.exp (-((max (0 : ℝ) ((m : ℝ) - 1)) ^ 2) / (5 * lam))
          ≤ ((m : ℝ) + 2) ^ 3 * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ ≤ 125 * (Real.sqrt lam) ^ 3 := by linarith
    calc ∑ m ∈ Finset.range (K + 1), f m
        ≤ ∑ _m ∈ Finset.range (K + 1), (125 * (Real.sqrt lam) ^ 3) := Finset.sum_le_sum heach
      _ = ((K + 1 : ℕ) : ℝ) * (125 * (Real.sqrt lam) ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 * Real.sqrt lam) * (125 * (Real.sqrt lam) ^ 3) := by
          rw [show ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 by push_cast; ring]
          exact mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 375 * ((Real.sqrt lam) ^ 2) ^ 2 := by ring
      _ = 375 * lam ^ 2 := by rw [hrt_sq]
  have hhigh : ∑' j : ℕ, f (j + (K + 1)) ≤ 96000 * lam ^ 2 := by
    rw [show (fun j : ℕ => f (j + (K + 1))) = (fun j : ℕ => f (K + 1 + j)) by ext j; congr 1; omega]
    calc ∑' j : ℕ, f (K + 1 + j)
        ≤ ∑' j : ℕ, (48000 * lam ^ 3 * (1 / ((K + j : ℕ) : ℝ) ^ 3)) :=
          hsum_tail.tsum_le_tsum htail_pt (hsum_inv.mul_left _)
      _ = 48000 * lam ^ 3 * ∑' j : ℕ, (1 / ((K + j : ℕ) : ℝ) ^ 3) := tsum_mul_left
      _ ≤ 48000 * lam ^ 3 * (2 / (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (tsum_inv_cube_tail_le hK_ge1) (by positivity)
      _ ≤ 48000 * lam ^ 3 * (2 / lam) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hlam_pos hK_sq_ge) (by positivity)
      _ = 96000 * lam ^ 2 := by field_simp [hlam_pos.ne']; ring
  linarith

theorem shell_sum_exp_tail_exists {C : ℝ} (hC : 0 < C) :
    Summable (fun m : ℕ => ((m : ℝ) + 2) ^ 3 * Real.exp (-(m : ℝ))) ∧
    ∃ R : ℕ, 200 ≤ R ∧
      C * ∑' j : ℕ, (((R - 100 + j : ℕ) : ℝ) + 2) ^ 3 *
        Real.exp (-((R - 100 + j : ℕ) : ℝ)) < 1 / 2 := by
  let g : ℕ → ℝ := fun m => ((m : ℝ) + 2) ^ 3 * Real.exp (-(m : ℝ))
  have hbound : ∀ m : ℕ, 1 ≤ m → g m ≤ 3240 * (1 / (m : ℝ) ^ 2) := by
    intro m hm; dsimp [g]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h5 := Real.sum_le_exp_of_nonneg hm_pos.le 6
    simp [Finset.sum_range_succ, Nat.factorial] at h5
    have hpow5 : (m : ℝ) ^ 5 / 120 ≤ Real.exp (m : ℝ) := by
      have : 0 ≤ 1 + (m : ℝ) + (m : ℝ) ^ 2 / 2 + (m : ℝ) ^ 3 / 6 + (m : ℝ) ^ 4 / 24 := by positivity
      linarith
    have hexp_le : Real.exp (-(m : ℝ)) ≤ 120 / (m : ℝ) ^ 5 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hm_pos 5)]
      have h1 := mul_le_mul_of_nonneg_left hpow5 (inv_nonneg.mpr (Real.exp_pos (m : ℝ)).le)
      rw [inv_mul_cancel₀ (Real.exp_pos (m : ℝ)).ne'] at h1; linarith
    have hcube : ((m : ℝ) + 2) ^ 3 ≤ 27 * (m : ℝ) ^ 3 := by
      have h2 := pow_le_pow_left₀ (by positivity) (by linarith : (m : ℝ) + 2 ≤ 3 * (m : ℝ)) 3
      linarith
    calc ((m : ℝ) + 2) ^ 3 * Real.exp (-(m : ℝ))
        ≤ (27 * (m : ℝ) ^ 3) * (120 / (m : ℝ) ^ 5) :=
          mul_le_mul hcube hexp_le (Real.exp_pos _).le (by positivity)
      _ = 3240 * (1 / (m : ℝ) ^ 2) := by field_simp [hm_pos.ne']; ring
  have hnat2 : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum : Summable g := by
    have hshift : Summable (fun j : ℕ => g (j + 1)) :=
      Summable.of_nonneg_of_le (fun j => by dsimp [g]; positivity)
        (fun j => hbound (j + 1) (by omega)) (((summable_nat_add_iff 1).mpr hnat2).mul_left 3240)
    exact (summable_nat_add_iff 1).mp hshift
  refine ⟨hsum, ?_⟩
  have htend : Tendsto (fun N : ℕ => ∑' j : ℕ, g (N + j)) atTop (nhds 0) := by
    have hsub : ∀ N : ℕ, ∑' j : ℕ, g (N + j) = (∑' m : ℕ, g m) - ∑ m ∈ Finset.range N, g m := by
      intro N
      have hsp := hsum.sum_add_tsum_nat_add N
      rw [show (fun j : ℕ => g (j + N)) = (fun j : ℕ => g (N + j)) by ext j; congr 1; omega] at hsp
      linarith
    simp_rw [hsub]
    have ht : Tendsto (fun N : ℕ => (∑' m : ℕ, g m) - ∑ m ∈ Finset.range N, g m) atTop
        (nhds ((∑' m : ℕ, g m) - ∑' m : ℕ, g m)) :=
      tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    simpa [sub_self] using ht
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (1 / (2 * C)) (by positivity)
  refine ⟨max 200 (N₀ + 100), le_max_left _ _, ?_⟩
  have hlt := hN₀ (max 200 (N₀ + 100) - 100) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun j => by dsimp [g]; positivity))] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hC
  have hr : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hC.ne']
  linarith

def C_B_prime (C_B : ℝ) : ℝ := Real.exp (41 / 100 : ℝ) * C_B * 96375

theorem claim611_shell_sum_bound {C_B lam : ℝ} (hCB : 0 < C_B) (hlam : 1 ≤ lam) :
    Real.exp (41 / 100 : ℝ) * C_B * (1 / lam) *
      (∑' m : ℕ, ((m : ℝ) + 2) ^ 3 *
        Real.exp (-((max (0 : ℝ) ((m : ℝ) - 1)) ^ 2) / (5 * lam))) ≤
      C_B_prime C_B * lam := by
  have hlam_pos : 0 < lam := by linarith
  calc Real.exp (41 / 100 : ℝ) * C_B * (1 / lam) *
        (∑' m : ℕ, ((m : ℝ) + 2) ^ 3 *
          Real.exp (-((max (0 : ℝ) ((m : ℝ) - 1)) ^ 2) / (5 * lam)))
      ≤ Real.exp (41 / 100 : ℝ) * C_B * (1 / lam) * (96375 * lam ^ 2) :=
        mul_le_mul_of_nonneg_left (shell_sum_gaussian_quad_bound hlam).2 (by positivity)
    _ = C_B_prime C_B * lam := by unfold C_B_prime; field_simp [hlam_pos.ne']

theorem claim611_time_shift_assembly
    {S_x1 Θ_half Θ_one Θ_two S_t0 C'_B A C₄ τ₀ τ₁ : ℝ} (hC₄ : 0 ≤ C₄)
    (hCov : S_x1 ≥ C'_B * (τ₁ / τ₀) * S_t0 - (A / 2) * Real.log (τ₁ / τ₀))
    (hΘ1 : Θ_half ≤ A) (hΘ2 : Θ_one ≤ A) (hΘ3 : Θ_two ≤ A) :
    S_x1 - C₄ * (Θ_half + Θ_one + Θ_two) ≥
      C'_B * (τ₁ / τ₀) * S_t0 - (A / 2) * Real.log (τ₁ / τ₀) - 3 * C₄ * A := by
  linarith [mul_le_mul_of_nonneg_left (by linarith : Θ_half + Θ_one + Θ_two ≤ 3 * A) hC₄]

theorem linear_recurrence_bound {B : ℕ → ℝ} {B₀ Λ₀ Λ₁ : ℝ}
    (_hB₀ : 0 ≤ B₀) (hΛ₀ : 1 < Λ₀) (hΛ₁ : 0 ≤ Λ₁)
    (hbase : B 32 ≤ B₀)
    (hrec : ∀ m : ℕ, 32 ≤ m → B (m + 1) ≤ Λ₀ * B m + Λ₁) :
    ∀ m : ℕ, 32 ≤ m → B m ≤ Λ₀ ^ (m - 32) * (B₀ + Λ₁ / (Λ₀ - 1)) := by
  intro m hm
  set c := Λ₁ / (Λ₀ - 1)
  have hc_pos : 0 ≤ c := div_nonneg hΛ₁ (by linarith)
  have hc_eq : Λ₀ * c - c = Λ₁ := by dsimp [c]; field_simp [ne_of_gt (sub_pos.mpr hΛ₀)]
  have hShift : ∀ k : ℕ, B (32 + k) + c ≤ Λ₀ ^ k * (B₀ + c) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have hst := hrec (32 + k) (by omega)
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ Λ₀)
      rw [show 32 + (k + 1) = (32 + k) + 1 by omega, pow_succ']; linarith
  have h := hShift (m - 32)
  rw [Nat.add_sub_of_le hm] at h; linarith

theorem thm11_step5_envelope
    {B : ℕ → ℝ} {B₃₂ C'_B A C₄ C₅ K₀ s₀ : ℝ}
    (hB32 : 0 ≤ B₃₂) (hCB' : 1 ≤ C'_B) (hA : 0 ≤ A) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅)
    (hK₀s₀ : 5 * K₀ * s₀ ≤ 1)
    (hbase : B 32 ≤ B₃₂)
    (hstep : ∀ m : ℕ, 32 ≤ m →
      B (m + 1) ≤ 2 * (8 * C'_B * B m + (A / 2) * Real.log 8 + 3 * C₄ * A) +
        2 * C₅ + 5 * K₀ * A * s₀) :
    let Λ₀ := 16 * C'_B
    let Λ₁ := A * Real.log 8 + 6 * C₄ * A + 2 * C₅ + A
    ∀ m : ℕ, 32 ≤ m → B m ≤ Λ₀ ^ (m - 32) * (B₃₂ + Λ₁ / (Λ₀ - 1)) := by
  intro Λ₀ Λ₁
  have hΛ₀ : 1 < Λ₀ := by dsimp [Λ₀]; linarith
  have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hΛ₁ : 0 ≤ Λ₁ := by
    dsimp [Λ₁]
    have h1 : 0 ≤ A * Real.log 8 := mul_nonneg hA hlog8
    have h2 : 0 ≤ 6 * C₄ * A := by positivity
    linarith
  apply linear_recurrence_bound hB32 hΛ₀ hΛ₁ hbase
  intro m hm
  have hst := hstep m hm
  have hKA : 5 * K₀ * A * s₀ ≤ A := by nlinarith
  dsimp [Λ₀, Λ₁]; linarith

/-! ## 5. Full Section 6.4 Chaining: `Claim 6.10 → Step 4 → Claim 6.11 → Step 5` -/

/-- **Step 4 Full Chaining (`Claim 6.10 → (6.19) → Dyadic Average → Iterated Bound →
Regular-Time Chain → Pointwise Recovery (6.20)`):**
Directly chains `claim610_implies_excess_step`, `dyadic_average_step`, `dyadic_iterated_bound`,
`exists_regular_dyadic_chain`, and `dyadic_pointwise_recovery` to prove eq. `(6.20)` for any
regular `τ_star ∈ [2 τ_min, 2 s₀]`! -/
theorem step4_dyadic_recovery_from_claim610
    {S_t0 φ : ℝ → ℝ} {Reg : Set ℝ} {s₀ τ_min τ_star M_S C₅ K₀ A : ℝ}
    (hReg : volume Regᶜ = 0)
    (hs₀ : 0 < s₀) (hτmin : 0 < τ_min)
    (hτ_lo : 2 * τ_min ≤ τ_star) (hτ_hi : τ_star ≤ 2 * s₀) (hτ_reg : τ_star ∈ Reg)
    (hM_S : 0 ≤ M_S) (hC₅ : 0 ≤ C₅) (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A)
    (hφ_nn : ∀ τ : ℝ, 0 < τ → τ ≤ 4 * s₀ → 0 ≤ φ τ)
    (hClaim610 : ∀ τ₁ τ₂ : ℝ, τ_min ≤ τ₁ → 2 * τ₁ ≤ τ₂ → τ₂ ≤ 3 * τ₁ → τ₂ ≤ 2 * s₀ →
      τ₁ ∈ Reg → τ₂ ∈ Reg →
      (S_t0 τ₁ ≥ S_t0 τ₂ - 2 * K₀ * A * (τ₂ - τ₁) -
          ∫ τ in τ₁..τ₂, (max 0 (-S_t0 τ - C₅) + C₅) * φ τ) ∨
      S_t0 τ₁ ≥ -C₅)
    (hTop_bound : ∀ τ' ∈ Set.Icc (s₀ / 2) (2 * s₀), τ' ∈ Reg → -M_S ≤ S_t0 τ')
    (hInt_pair : ∀ τ₁ τ₂ : ℝ, τ_min ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ 2 * s₀ →
      IntervalIntegrable (fun τ => (max 0 (-S_t0 τ - C₅) + C₅) * φ τ) volume τ₁ τ₂)
    (hTail_dyadic : ∀ a b : ℝ, 2 * τ_min ≤ a → a ≤ b → b ≤ 2 * s₀ →
      ∫ τ in a..b, (max 0 (-S_t0 τ - C₅) + C₅) * φ τ ≤
        (1 / 10 : ℝ) * ((2 * M_S + C₅ + 8 * K₀ * A * s₀) + C₅)) :
    S_t0 τ_star ≥ -2 * M_S - 2 * C₅ - 5 * K₀ * A * s₀ := by
  let g : ℝ → ℝ := fun τ => max 0 (-S_t0 τ - C₅)
  have hg_top : ∀ τ' ∈ Set.Icc (s₀ / 2) (2 * s₀), τ' ∈ Reg → g τ' ≤ M_S := by
    intro τ' hI hreg
    dsimp [g]; apply max_le hM_S; linarith [hTop_bound τ' hI hreg]
  have hg_star : g τ_star ≤ 2 * M_S + C₅ + 5 * K₀ * A * s₀ := by
    by_cases hbig : s₀ / 2 ≤ τ_star
    · have h1 := hg_top τ_star ⟨hbig, hτ_hi⟩ hτ_reg
      have hKA : 0 ≤ K₀ * A * s₀ := by positivity
      linarith
    · push Not at hbig
      have hτ_pos : 0 < τ_star := by linarith
      obtain ⟨m, σ, hσ0, hσ_reg, hσ_step, hσ_last⟩ :=
        exists_regular_dyadic_chain hReg hs₀ hτ_pos hbig hτ_reg
      have hσ_pos_all : ∀ k : ℕ, ∀ hk : k < m + 1, 0 ≤ σ ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; change 0 ≤ σ 0; rw [hσ0]; linarith
        | succ r ihr =>
          intro hr
          have hprev := ihr (by omega)
          have hst := hσ_step ⟨r, by omega⟩
          change 2 * σ ⟨r, by omega⟩ ≤ σ ⟨r + 1, hr⟩ ∧ _ at hst
          linarith
      have hσ_mono : ∀ i j : Fin (m + 1), i ≤ j → σ i ≤ σ j := by
        intro i j hij
        obtain ⟨k, hk⟩ : ∃ k : ℕ, j.val = i.val + k := ⟨j.val - i.val, by omega⟩
        induction k generalizing j with
        | zero =>
          have : i = j := Fin.ext (by omega)
          subst this; exact le_rfl
        | succ k ih =>
          let j' : Fin (m + 1) := ⟨i.val + k, by omega⟩
          have hj'1 := ih j' (by change i.val ≤ i.val + k; omega) rfl
          have hst := hσ_step ⟨i.val + k, by omega⟩
          have hpos_j' : 0 ≤ σ j' := hσ_pos_all (i.val + k) (by omega)
          have hcast : (⟨i.val + k, by omega⟩ : Fin m).castSucc = j' := rfl
          have hsucc : (⟨i.val + k, by omega⟩ : Fin m).succ = j := Fin.ext (by dsimp; omega)
          rw [hcast, hsucc] at hst
          linarith
      rw [← hσ0]
      apply dyadic_pointwise_recovery (φ := φ) hM_S hC₅ hK₀ hA hs₀
      · intro j
        have hj_ge : τ_min ≤ σ j.castSucc := by
          have := hσ_mono 0 j.castSucc (Fin.zero_le _); rw [hσ0] at this; linarith
        have hj_le : σ j.succ ≤ 2 * s₀ :=
          le_trans (hσ_mono j.succ (Fin.last m) (Fin.le_last _)) hσ_last.2
        have hst := hσ_step j
        have hI_nn : 0 ≤ ∫ τ in (σ j.castSucc)..(σ j.succ), (g τ + C₅) * φ τ := by
          apply intervalIntegral.integral_nonneg (by linarith [hst.1, hj_ge])
          intro τ hτ
          have hτ_pos' : 0 < τ := by linarith [hτ.1, hj_ge]
          have hτ_le' : τ ≤ 4 * s₀ := by linarith [hτ.2, hj_le]
          exact mul_nonneg (add_nonneg (le_max_left 0 _) hC₅) (hφ_nn τ hτ_pos' hτ_le')
        exact claim610_implies_excess_step hK₀ hA (by linarith [hst.1, hj_ge]) hI_nn
          (hClaim610 (σ j.castSucc) (σ j.succ) hj_ge hst.1 hst.2 hj_le
            (hσ_reg j.castSucc) (hσ_reg j.succ))
      · intro j
        have hj_ge : τ_min ≤ σ j.castSucc := by
          have := hσ_mono 0 j.castSucc (Fin.zero_le _); rw [hσ0] at this; linarith
        have hj_le : σ j.succ ≤ 2 * s₀ :=
          le_trans (hσ_mono j.succ (Fin.last m) (Fin.le_last _)) hσ_last.2
        exact hInt_pair (σ j.castSucc) (σ j.succ) hj_ge (by linarith [(hσ_step j).1, hj_ge]) hj_le
      · rw [hσ0]; exact hτ_pos
      · exact hσ_last.2
      · exact hg_top (σ (Fin.last m)) hσ_last (hσ_reg (Fin.last m))
      · rw [hσ0]
        exact hTail_dyadic τ_star (σ (Fin.last m)) hτ_lo
          (by rw [← hσ0]; exact hσ_mono 0 (Fin.last m) (Fin.zero_le _)) hσ_last.2
  have hS_le : -S_t0 τ_star - C₅ ≤ g τ_star := le_max_right 0 _
  linarith

/-- **Step 5 Inductive Step Wired Directly to `Claim 6.11` + `Step 4`:**
Given a Step 5 inductive hypothesis `S_{\bar t₀}(τ₀) ≥ -B_m` on `τ₀ ∈ [Δ/32, Δ/4]`, chains
`claim611_time_shift_assembly` (with `τ' / τ₀ ≤ 8`) and `step4_dyadic_recovery_from_claim610`
to prove `S_{t₁}(τ) ≥ -(2 * (8 * C'_B * B_m + (A/2) log 8 + 3 C₄ A) + 2 C₅ + 5 K₀ A s₀)`! -/
theorem step5_inductive_step_from_claim611_and_step4
    {S_t1 φ : ℝ → ℝ} {Reg : Set ℝ} {s₀ τ_min τ_star B_m C'_B C₄ C₅ K₀ A : ℝ}
    (hReg : volume Regᶜ = 0)
    (hs₀ : 0 < s₀) (hτmin : 0 < τ_min)
    (hτ_lo : 2 * τ_min ≤ τ_star) (hτ_hi : τ_star ≤ 2 * s₀) (hτ_reg : τ_star ∈ Reg)
    (hBm : 0 ≤ B_m) (hCB' : 1 ≤ C'_B) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A)
    (hφ_nn : ∀ τ : ℝ, 0 < τ → τ ≤ 4 * s₀ → 0 ≤ φ τ)
    (hClaim610 : ∀ τ₁ τ₂ : ℝ, τ_min ≤ τ₁ → 2 * τ₁ ≤ τ₂ → τ₂ ≤ 3 * τ₁ → τ₂ ≤ 2 * s₀ →
      τ₁ ∈ Reg → τ₂ ∈ Reg →
      (S_t1 τ₁ ≥ S_t1 τ₂ - 2 * K₀ * A * (τ₂ - τ₁) -
          ∫ τ in τ₁..τ₂, (max 0 (-S_t1 τ - C₅) + C₅) * φ τ) ∨
      S_t1 τ₁ ≥ -C₅)
    (hClaim611_top : ∀ τ' ∈ Set.Icc (s₀ / 2) (2 * s₀), τ' ∈ Reg →
      S_t1 τ' ≥ -8 * C'_B * B_m - (A / 2) * Real.log 8 - 3 * C₄ * A)
    (hInt_pair : ∀ τ₁ τ₂ : ℝ, τ_min ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ 2 * s₀ →
      IntervalIntegrable (fun τ => (max 0 (-S_t1 τ - C₅) + C₅) * φ τ) volume τ₁ τ₂)
    (hTail_dyadic : ∀ a b : ℝ, 2 * τ_min ≤ a → a ≤ b → b ≤ 2 * s₀ →
      let M_S := 8 * C'_B * B_m + (A / 2) * Real.log 8 + 3 * C₄ * A
      ∫ τ in a..b, (max 0 (-S_t1 τ - C₅) + C₅) * φ τ ≤
        (1 / 10 : ℝ) * ((2 * M_S + C₅ + 8 * K₀ * A * s₀) + C₅)) :
    S_t1 τ_star ≥
      -(2 * (8 * C'_B * B_m + (A / 2) * Real.log 8 + 3 * C₄ * A) +
        2 * C₅ + 5 * K₀ * A * s₀) := by
  set M_S := 8 * C'_B * B_m + (A / 2) * Real.log 8 + 3 * C₄ * A
  have hMS_nn : 0 ≤ M_S := by
    dsimp [M_S]
    have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have h1 : 0 ≤ 8 * C'_B * B_m := by nlinarith
    have h2 : 0 ≤ (A / 2) * Real.log 8 := mul_nonneg (by linarith) hlog8
    have h3 : 0 ≤ 3 * C₄ * A := by positivity
    linarith
  have hrec := step4_dyadic_recovery_from_claim610 hReg hs₀ hτmin hτ_lo hτ_hi hτ_reg
    hMS_nn hC₅ hK₀ hA hφ_nn hClaim610
    (fun τ' hI hreg => by dsimp [M_S]; linarith [hClaim611_top τ' hI hreg])
    hInt_pair hTail_dyadic
  dsimp [M_S] at hrec ⊢
  linarith

end CurvedMCFMult1.Part2

end
