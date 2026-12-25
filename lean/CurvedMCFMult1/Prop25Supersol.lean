module

public import CurvedMCFMult1.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Proposition 2.5 — Exact Pointwise Conjugate-Heat Supersolution and Cutoff Young Absorption

This file proves:
1. Concrete `C^2` cutoff profile `canonicalCutoff : RadialCutoffData` (quintic Hermite spline on
   `[1/2, 3/4]`, satisfying `φ ≡ 1` on `(-∞, 1/2]`, `φ ≡ 0` on `[3/4, ∞)`, `0 ≤ φ ≤ 1`,
   `Antitone φ`, `|φ'| ≤ 10`, `|φ''| ≤ 200`).
2. Calculus verification (`hasDerivAt_fQuad`, `hasDerivAt_wKernel_time`, `hasDerivAt_wKernel_rad`,
   `hasDerivAt_psiRadial`, `hasDerivAt_psiRadial'`).
3. **Proposition 2.5(1)** (`prop25_pointwise_supersol`): exact identity `(2.12)` and pointwise
   `□_g^* w_{(x₀,t₀)} ≥ ‖H_g + V_{(x₀,t₀)}‖^2 w_{(x₀,t₀)} ≥ 0` on `B_g(x₀, r₀)`.
4. **Proposition 2.5(2)** (`prop25_cutoff_young_absorption`): scale-invariant cutoff Young
   absorption `(2.10)` with zero `H_g` or `A_M` leak and universal constant `C_cut = 8000`
   for all `τ ∈ (0, r₀^2]`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open Real
open scoped RealInnerProductSpace

/-! ## 1. Explicit Concrete `C^2` Cutoff Profile (`canonicalCutoff`) -/

/-- Quintic Hermite transition polynomial `1 - 10 u^3 + 15 u^4 - 6 u^5` on `[0, 1]`. -/
def hermitePoly (u : ℝ) : ℝ := 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5
/-- First derivative of `hermitePoly`. -/
def hermitePoly' (u : ℝ) : ℝ := -30 * u ^ 2 * (1 - u) ^ 2
/-- Second derivative of `hermitePoly`. -/
def hermitePoly'' (u : ℝ) : ℝ := -60 * u * (1 - u) * (1 - 2 * u)

/-- Explicit `C^2` cutoff profile `φ` equal to `1` on `(-∞, 1/2]` and `0` on `[3/4, ∞)`. -/
def canonPhi (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 1
  else if 3 / 4 ≤ s then 0
  else hermitePoly (4 * (s - 1 / 2))

/-- First derivative of `canonPhi`. -/
def canonPhi' (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 0
  else if 3 / 4 ≤ s then 0
  else 4 * hermitePoly' (4 * (s - 1 / 2))

/-- Second derivative of `canonPhi`. -/
def canonPhi'' (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 0
  else if 3 / 4 ≤ s then 0
  else 16 * hermitePoly'' (4 * (s - 1 / 2))

lemma hasDerivAt_hermitePoly (u : ℝ) :
    HasDerivAt hermitePoly (hermitePoly' u) u := by
  have hp3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
    simpa using hasDerivAt_pow 3 u
  have hp4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * u ^ 3) u := by
    simpa using hasDerivAt_pow 4 u
  have hp5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * u ^ 4) u := by
    simpa using hasDerivAt_pow 5 u
  have h : HasDerivAt (fun x : ℝ => (1 : ℝ) - 10 * x ^ 3 + 15 * x ^ 4 - 6 * x ^ 5)
      ((0 - 10 * (3 * u ^ 2)) + 15 * (4 * u ^ 3) - 6 * (5 * u ^ 4)) u :=
    (((hasDerivAt_const u (1 : ℝ)).sub (hp3.const_mul 10)).add
      (hp4.const_mul 15)).sub (hp5.const_mul 6)
  have hval : ((0 - 10 * (3 * u ^ 2)) + 15 * (4 * u ^ 3) - 6 * (5 * u ^ 4)) = hermitePoly' u := by
    unfold hermitePoly'; ring
  rw [hval] at h
  exact h

lemma hasDerivAt_hermitePoly' (u : ℝ) :
    HasDerivAt hermitePoly' (hermitePoly'' u) u := by
  have ha : HasDerivAt (fun x : ℝ => -30 * x ^ 2) (-30 * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul (-30 : ℝ)
  have hlin : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have hb : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - u) ^ (2 - 1) * (0 - 1)) u :=
    hlin.pow 2
  have h := ha.mul hb
  have hval : (-30 * (2 * u)) * (1 - u) ^ 2 + (-30 * u ^ 2) * (2 * (1 - u) ^ (2 - 1) * (0 - 1)) =
      hermitePoly'' u := by
    unfold hermitePoly''; ring
  rw [hval] at h
  exact h

lemma hermitePoly_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ hermitePoly u ∧ hermitePoly u ≤ 1 := by
  unfold hermitePoly
  have h0 : 0 ≤ (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by
    apply mul_nonneg (pow_nonneg (by linarith) 3)
    nlinarith [sq_nonneg u]
  have h1 : 0 ≤ u ^ 3 * (10 - 15 * u + 6 * u ^ 2) := by
    apply mul_nonneg (pow_nonneg hu0 3)
    nlinarith [sq_nonneg (u - 5 / 4)]
  constructor <;> linarith [show 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5 =
      (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) by ring,
    show 1 - (1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5) =
      u ^ 3 * (10 - 15 * u + 6 * u ^ 2) by ring]

lemma hermitePoly'_nonpos {u : ℝ} : hermitePoly' u ≤ 0 := by
  unfold hermitePoly'
  nlinarith [sq_nonneg (u * (1 - u))]

lemma hermitePoly'_abs_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |hermitePoly' u| ≤ 5 / 2 := by
  unfold hermitePoly'
  rw [abs_of_nonpos (by nlinarith [sq_nonneg (u * (1 - u))])]
  have hprod : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hprod0 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  have hsq : (u * (1 - u)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
  nlinarith

lemma hermitePoly''_abs_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |hermitePoly'' u| ≤ 12 := by
  unfold hermitePoly''
  set t := |1 - 2 * u|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 := by dsimp [t]; rw [abs_le]; constructor <;> linarith
  have hu_eq : 4 * (u * (1 - u)) = 1 - t ^ 2 := by
    dsimp [t]; rw [sq_abs]; ring
  have hcub : t * (1 - t ^ 2) ≤ 1 / 2 := by
    have h1 : 0 ≤ (t - 1 / 2) ^ 2 * (t + 1) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ (1 - t) / 4 := by linarith
    have hid : 1 / 2 - t * (1 - t ^ 2) = (t - 1 / 2) ^ 2 * (t + 1) + (1 - t) / 4 := by ring
    linarith
  have hprod0 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  have h1 : |-60 * u * (1 - u) * (1 - 2 * u)| = 15 * (t * (1 - t ^ 2)) := by
    have hrew : -60 * u * (1 - u) * (1 - 2 * u) = (-15) * (4 * (u * (1 - u))) * (1 - 2 * u) := by
      ring
    rw [hrew, hu_eq, abs_mul, abs_mul, abs_of_nonpos (by norm_num : (-15 : ℝ) ≤ 0),
      abs_of_nonneg (by nlinarith : 0 ≤ 1 - t ^ 2)]
    dsimp [t]; ring
  rw [h1]; linarith

private lemma hasDerivAt_lin4 (s : ℝ) :
    HasDerivAt (fun x : ℝ => 4 * (x - 1 / 2)) 4 s := by
  have h : HasDerivAt (fun x : ℝ => 4 * (x - 1 / 2)) (4 * (1 - 0)) s :=
    ((hasDerivAt_id s).sub (hasDerivAt_const s (1 / 2 : ℝ))).const_mul 4
  simpa using h

lemma hasDerivAt_canonPhi (s : ℝ) : HasDerivAt canonPhi (canonPhi' s) s := by
  by_cases h1 : s < 1 / 2
  · have hev : canonPhi =ᶠ[nhds s] fun _ => (1 : ℝ) := by
      filter_upwards [gt_mem_nhds h1] with x hx
      unfold canonPhi; rw [if_pos (le_of_lt hx)]
    have hval : canonPhi' s = 0 := by unfold canonPhi'; rw [if_pos (le_of_lt h1)]
    rw [hval]
    exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h2 : 3 / 4 < s
    · have hev : canonPhi =ᶠ[nhds s] fun _ => (0 : ℝ) := by
        filter_upwards [lt_mem_nhds h2] with x hx
        unfold canonPhi
        rw [if_neg (show ¬ x ≤ 1 / 2 by linarith), if_pos (le_of_lt hx)]
      have hval : canonPhi' s = 0 := by
        unfold canonPhi'
        rw [if_neg (show ¬ s ≤ 1 / 2 by linarith), if_pos (le_of_lt h2)]
      rw [hval]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases h3 : s = 1 / 2
      · subst h3
        have hval : canonPhi' (1 / 2) = 0 := by unfold canonPhi'; rw [if_pos le_rfl]
        rw [hval, hasDerivAt_iff_tendsto_slope_zero]
        have hcomp : HasDerivAt (fun x : ℝ => hermitePoly (4 * (x - 1 / 2))) 0 (1 / 2) := by
          have h0 := HasDerivAt.comp (1 / 2 : ℝ) (hasDerivAt_hermitePoly (4 * (1 / 2 - 1 / 2)))
            (hasDerivAt_lin4 (1 / 2))
          have hdz : hermitePoly' (4 * ((1 : ℝ) / 2 - 1 / 2)) * 4 = 0 := by
            unfold hermitePoly'; norm_num
          rw [hdz] at h0
          exact h0
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
        rw [Metric.tendsto_nhds] at hslope ⊢
        intro ε hε
        filter_upwards [hslope ε hε,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))]
          with t ht htb
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at htb
        by_cases ht0 : t ≤ 0
        · have hx : 1 / 2 + t ≤ 1 / 2 := by linarith
          have hc1 : canonPhi (1 / 2 + t) = 1 := by unfold canonPhi; rw [if_pos hx]
          have hc2 : canonPhi (1 / 2) = 1 := by unfold canonPhi; rw [if_pos le_rfl]
          rw [hc1, hc2, sub_self, smul_zero, dist_self]
          exact hε
        · push_neg at ht0
          have hx1 : ¬ (1 / 2 + t ≤ 1 / 2) := by linarith
          have hx2 : ¬ (3 / 4 ≤ 1 / 2 + t) := by
            have : t < 1 / 4 := (abs_lt.mp htb).2; linarith
          have hc1 : canonPhi (1 / 2 + t) = hermitePoly (4 * ((1 / 2 + t) - 1 / 2)) := by
            unfold canonPhi; rw [if_neg hx1, if_neg hx2]
          have hc2 : canonPhi (1 / 2) = hermitePoly (4 * ((1 / 2 : ℝ) - 1 / 2)) := by
            unfold canonPhi hermitePoly; rw [if_pos le_rfl]; norm_num
          rw [hc1, hc2]
          exact ht
      · by_cases h4 : s = 3 / 4
        · subst h4
          have hval : canonPhi' (3 / 4) = 0 := by
            unfold canonPhi'; rw [if_neg (by norm_num), if_pos le_rfl]
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          have hcomp : HasDerivAt (fun x : ℝ => hermitePoly (4 * (x - 1 / 2))) 0 (3 / 4) := by
            have h0 := HasDerivAt.comp (3 / 4 : ℝ) (hasDerivAt_hermitePoly (4 * (3 / 4 - 1 / 2)))
              (hasDerivAt_lin4 (3 / 4))
            have hdz : hermitePoly' (4 * ((3 : ℝ) / 4 - 1 / 2)) * 4 = 0 := by
              unfold hermitePoly'; norm_num
            rw [hdz] at h0
            exact h0
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
          rw [Metric.tendsto_nhds] at hslope ⊢
          intro ε hε
          filter_upwards [hslope ε hε,
            nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))]
            with t ht htb
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at htb
          by_cases ht0 : 0 ≤ t
          · have hc1 : canonPhi (3 / 4 + t) = 0 := by
              unfold canonPhi; rw [if_neg (by linarith), if_pos (by linarith)]
            have hc2 : canonPhi (3 / 4) = 0 := by
              unfold canonPhi; rw [if_neg (by norm_num), if_pos le_rfl]
            rw [hc1, hc2, sub_self, smul_zero, dist_self]
            exact hε
          · push_neg at ht0
            have hx1 : ¬ (3 / 4 + t ≤ 1 / 2) := by
              have : -(1 / 4 : ℝ) < t := (abs_lt.mp htb).1; linarith
            have hx2 : ¬ (3 / 4 ≤ 3 / 4 + t) := by linarith
            have hc1 : canonPhi (3 / 4 + t) = hermitePoly (4 * ((3 / 4 + t) - 1 / 2)) := by
              unfold canonPhi; rw [if_neg hx1, if_neg hx2]
            have hc2 : canonPhi (3 / 4) = hermitePoly (4 * ((3 / 4 : ℝ) - 1 / 2)) := by
              unfold canonPhi hermitePoly; rw [if_neg (by norm_num), if_pos le_rfl]; norm_num
            rw [hc1, hc2]
            exact ht
        · have hs1 : 1 / 2 < s := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h3)
          have hs2 : s < 3 / 4 := lt_of_le_of_ne (not_lt.mp h2) h4
          have hev : canonPhi =ᶠ[nhds s] fun x => hermitePoly (4 * (x - 1 / 2)) := by
            filter_upwards [Ioo_mem_nhds hs1 hs2] with x hx
            unfold canonPhi; rw [if_neg (not_le.mpr hx.1), if_neg (not_le.mpr hx.2)]
          have hcomp := HasDerivAt.comp s (hasDerivAt_hermitePoly (4 * (s - 1 / 2)))
            (hasDerivAt_lin4 s)
          have hval : canonPhi' s = hermitePoly' (4 * (s - 1 / 2)) * 4 := by
            unfold canonPhi'
            rw [if_neg (not_le.mpr hs1), if_neg (not_le.mpr hs2)]; ring
          rw [hval]
          exact hcomp.congr_of_eventuallyEq hev

lemma hasDerivAt_canonPhi' (s : ℝ) : HasDerivAt canonPhi' (canonPhi'' s) s := by
  by_cases h1 : s < 1 / 2
  · have hev : canonPhi' =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds h1] with x hx
      unfold canonPhi'; rw [if_pos (le_of_lt hx)]
    have hval : canonPhi'' s = 0 := by unfold canonPhi''; rw [if_pos (le_of_lt h1)]
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h2 : 3 / 4 < s
    · have hev : canonPhi' =ᶠ[nhds s] fun _ => (0 : ℝ) := by
        filter_upwards [lt_mem_nhds h2] with x hx
        unfold canonPhi'
        rw [if_neg (show ¬ x ≤ 1 / 2 by linarith), if_pos (le_of_lt hx)]
      have hval : canonPhi'' s = 0 := by
        unfold canonPhi''
        rw [if_neg (show ¬ s ≤ 1 / 2 by linarith), if_pos (le_of_lt h2)]
      rw [hval]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases h3 : s = 1 / 2
      · subst h3
        have hval : canonPhi'' (1 / 2) = 0 := by unfold canonPhi''; rw [if_pos le_rfl]
        rw [hval, hasDerivAt_iff_tendsto_slope_zero]
        have hcomp : HasDerivAt (fun x : ℝ => 4 * hermitePoly' (4 * (x - 1 / 2))) 0 (1 / 2) := by
          have h0 := (HasDerivAt.comp (1 / 2 : ℝ) (hasDerivAt_hermitePoly' (4 * (1 / 2 - 1 / 2)))
            (hasDerivAt_lin4 (1 / 2))).const_mul 4
          have hdz : 4 * (hermitePoly'' (4 * ((1 : ℝ) / 2 - 1 / 2)) * 4) = 0 := by
            unfold hermitePoly''; norm_num
          rw [hdz] at h0
          exact h0
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
        rw [Metric.tendsto_nhds] at hslope ⊢
        intro ε hε
        filter_upwards [hslope ε hε,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))]
          with t ht htb
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at htb
        by_cases ht0 : t ≤ 0
        · have hc1 : canonPhi' (1 / 2 + t) = 0 := by unfold canonPhi'; rw [if_pos (by linarith)]
          have hc2 : canonPhi' (1 / 2) = 0 := by unfold canonPhi'; rw [if_pos le_rfl]
          rw [hc1, hc2, sub_self, smul_zero, dist_self]
          exact hε
        · push_neg at ht0
          have hx1 : ¬ (1 / 2 + t ≤ 1 / 2) := by linarith
          have hx2 : ¬ (3 / 4 ≤ 1 / 2 + t) := by
            have : t < 1 / 4 := (abs_lt.mp htb).2; linarith
          have hc1 : canonPhi' (1 / 2 + t) = 4 * hermitePoly' (4 * ((1 / 2 + t) - 1 / 2)) := by
            unfold canonPhi'; rw [if_neg hx1, if_neg hx2]
          have hc2 : canonPhi' (1 / 2) = 4 * hermitePoly' (4 * ((1 / 2 : ℝ) - 1 / 2)) := by
            unfold canonPhi' hermitePoly'; rw [if_pos le_rfl]; norm_num
          rw [hc1, hc2]
          exact ht
      · by_cases h4 : s = 3 / 4
        · subst h4
          have hval : canonPhi'' (3 / 4) = 0 := by
            unfold canonPhi''; rw [if_neg (by norm_num), if_pos le_rfl]
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          have hcomp : HasDerivAt (fun x : ℝ => 4 * hermitePoly' (4 * (x - 1 / 2))) 0 (3 / 4) := by
            have h0 := (HasDerivAt.comp (3 / 4 : ℝ) (hasDerivAt_hermitePoly' (4 * (3 / 4 - 1 / 2)))
              (hasDerivAt_lin4 (3 / 4))).const_mul 4
            have hdz : 4 * (hermitePoly'' (4 * ((3 : ℝ) / 4 - 1 / 2)) * 4) = 0 := by
              unfold hermitePoly''; norm_num
            rw [hdz] at h0
            exact h0
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
          rw [Metric.tendsto_nhds] at hslope ⊢
          intro ε hε
          filter_upwards [hslope ε hε,
            nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))]
            with t ht htb
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at htb
          by_cases ht0 : 0 ≤ t
          · have hc1 : canonPhi' (3 / 4 + t) = 0 := by
              unfold canonPhi'; rw [if_neg (by linarith), if_pos (by linarith)]
            have hc2 : canonPhi' (3 / 4) = 0 := by
              unfold canonPhi'; rw [if_neg (by norm_num), if_pos le_rfl]
            rw [hc1, hc2, sub_self, smul_zero, dist_self]
            exact hε
          · push_neg at ht0
            have hx1 : ¬ (3 / 4 + t ≤ 1 / 2) := by
              have : -(1 / 4 : ℝ) < t := (abs_lt.mp htb).1; linarith
            have hx2 : ¬ (3 / 4 ≤ 3 / 4 + t) := by linarith
            have hc1 : canonPhi' (3 / 4 + t) = 4 * hermitePoly' (4 * ((3 / 4 + t) - 1 / 2)) := by
              unfold canonPhi'; rw [if_neg hx1, if_neg hx2]
            have hc2 : canonPhi' (3 / 4) = 4 * hermitePoly' (4 * ((3 / 4 : ℝ) - 1 / 2)) := by
              unfold canonPhi' hermitePoly'; rw [if_neg (by norm_num), if_pos le_rfl]; norm_num
            rw [hc1, hc2]
            exact ht
        · have hs1 : 1 / 2 < s := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h3)
          have hs2 : s < 3 / 4 := lt_of_le_of_ne (not_lt.mp h2) h4
          have hev : canonPhi' =ᶠ[nhds s] fun x => 4 * hermitePoly' (4 * (x - 1 / 2)) := by
            filter_upwards [Ioo_mem_nhds hs1 hs2] with x hx
            unfold canonPhi'; rw [if_neg (not_le.mpr hx.1), if_neg (not_le.mpr hx.2)]
          have hcomp := (HasDerivAt.comp s (hasDerivAt_hermitePoly' (4 * (s - 1 / 2)))
            (hasDerivAt_lin4 s)).const_mul 4
          have hval : canonPhi'' s = 4 * (hermitePoly'' (4 * (s - 1 / 2)) * 4) := by
            unfold canonPhi''
            rw [if_neg (not_le.mpr hs1), if_neg (not_le.mpr hs2)]; ring
          rw [hval]
          exact hcomp.congr_of_eventuallyEq hev

/-- Explicit verified `C^2` radial cutoff profile `φ` (quintic Hermite transition on `[1/2, 3/4]`). -/
def canonicalCutoff : RadialCutoffData where
  φ := canonPhi
  φ' := canonPhi'
  φ'' := canonPhi''
  hasDeriv₁ := hasDerivAt_canonPhi
  hasDeriv₂ := hasDerivAt_canonPhi'
  eq_one := fun s hs => by unfold canonPhi; rw [if_pos hs]
  eq_zero := fun s hs => by
    unfold canonPhi; rw [if_neg (by linarith), if_pos hs]
  nonneg := fun s => by
    unfold canonPhi
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact (hermitePoly_bounds (by linarith) (by linarith)).1
  le_one := fun s => by
    unfold canonPhi
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact (hermitePoly_bounds (by linarith) (by linarith)).2
  antitone := by
    intro a b hab
    have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt canonPhi (canonPhi' s) s :=
      fun s _ => hasDerivAt_canonPhi s
    have hcont : ContinuousOn canonPhi' (Set.uIcc a b) :=
      fun s _ => (hasDerivAt_canonPhi' s).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hnonpos : ∫ s in a..b, canonPhi' s ≤ 0 := by
      have h0 : ∫ s in a..b, (0 : ℝ) = 0 := by simp
      rw [← h0]
      apply intervalIntegral.integral_mono_on hab hcont.intervalIntegrable intervalIntegrable_const
      intro s _
      unfold canonPhi'
      split_ifs
      · norm_num
      · norm_num
      · linarith [hermitePoly'_nonpos (u := 4 * (s - 1 / 2))]
    linarith
  deriv₁_bound := fun s => by
    unfold canonPhi'
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have hb := hermitePoly'_abs_le (u := 4 * (s - 1 / 2)) (by linarith) (by linarith)
      linarith
  deriv₂_bound := fun s => by
    unfold canonPhi''
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
      have hb := hermitePoly''_abs_le (u := 4 * (s - 1 / 2)) (by linarith) (by linarith)
      linarith

/-! ## 2. Basic Calculus and Orthonormal Frame Lemmas -/

theorem wKernel_pos {K₀ r τ : ℝ} (hτ : 0 < τ) : 0 < wKernel K₀ r τ := by
  unfold wKernel
  positivity

theorem hasDerivAt_fQuad (K₀ r : ℝ) : HasDerivAt (fQuad K₀) (fQuadDeriv K₀ r) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun x : ℝ => K₀ * x ^ 4) (K₀ * (4 * r ^ 3)) r := by
    simpa using (hasDerivAt_pow 4 r).const_mul K₀
  have h := h1.sub h2
  have hval : 2 * r - K₀ * (4 * r ^ 3) = fQuadDeriv K₀ r := by unfold fQuadDeriv; ring
  rw [hval] at h
  exact h

theorem hasDerivAt_wKernel_time (K₀ r t₀ t : ℝ) (hτ : 0 < t₀ - t) :
    HasDerivAt (fun s => wKernel K₀ r (t₀ - s)) (dtAmbW K₀ r (t₀ - t)) t := by
  set τ := t₀ - t
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hpi_ne : 4 * Real.pi * τ ≠ 0 := by positivity
  have hτ_d : HasDerivAt (fun s : ℝ => t₀ - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub t₀
  have hden1 : HasDerivAt (fun s : ℝ => 4 * Real.pi * (t₀ - s)) (4 * Real.pi * (-1)) t :=
    hτ_d.const_mul (4 * Real.pi)
  have ha : HasDerivAt (fun s : ℝ => (4 * Real.pi * (t₀ - s))⁻¹)
      (-(4 * Real.pi * (-1)) / (4 * Real.pi * τ) ^ 2) t :=
    HasDerivAt.inv hden1 hpi_ne
  have hden2 : HasDerivAt (fun s : ℝ => 4 * (t₀ - s)) (4 * (-1)) t := hτ_d.const_mul 4
  have hinv2 : HasDerivAt (fun s : ℝ => (4 * (t₀ - s))⁻¹) (-(4 * (-1)) / (4 * τ) ^ 2) t :=
    HasDerivAt.inv hden2 (by positivity : 4 * τ ≠ 0)
  have hd1 : HasDerivAt (fun s : ℝ => -(fQuad K₀ r) / (4 * (t₀ - s)))
      (-(fQuad K₀ r) * (-(4 * (-1)) / (4 * τ) ^ 2)) t := by
    have hm := hinv2.const_mul (-(fQuad K₀ r))
    simpa [div_eq_mul_inv] using hm
  have hd2 : HasDerivAt (fun s : ℝ => 16 * K₀ * (t₀ - s)) (16 * K₀ * (-1)) t :=
    hτ_d.const_mul (16 * K₀)
  have hb := (hd1.add hd2).exp
  have hprod := ha.mul hb
  have hval : (-(4 * Real.pi * (-1)) / (4 * Real.pi * τ) ^ 2) *
        Real.exp (-(fQuad K₀ r) / (4 * τ) + 16 * K₀ * τ) +
      (4 * Real.pi * τ)⁻¹ *
        (Real.exp (-(fQuad K₀ r) / (4 * τ) + 16 * K₀ * τ) *
          (-(fQuad K₀ r) * (-(4 * (-1)) / (4 * τ) ^ 2) + 16 * K₀ * (-1))) =
      dtAmbW K₀ r τ := by
    unfold dtAmbW wKernel
    field_simp [hτ_ne, ne_of_gt Real.pi_pos]
    ring
  rw [← hval]
  exact hprod

theorem hasDerivAt_wKernel_rad (K₀ r τ : ℝ) (_hτ : 0 < τ) :
    HasDerivAt (fun ρ => wKernel K₀ ρ τ) (-(fQuadDeriv K₀ r / (4 * τ)) * wKernel K₀ r τ) r := by
  have harg : HasDerivAt (fun ρ => -(fQuad K₀ ρ) / (4 * τ) + 16 * K₀ * τ)
      (-(fQuadDeriv K₀ r) / (4 * τ)) r := by
    have h1 := ((hasDerivAt_fQuad K₀ r).neg.div_const (4 * τ)).add_const (16 * K₀ * τ)
    simpa using h1
  have h := harg.exp.const_mul (4 * Real.pi * τ)⁻¹
  have hval : (4 * Real.pi * τ)⁻¹ *
      (Real.exp (-(fQuad K₀ r) / (4 * τ) + 16 * K₀ * τ) * (-(fQuadDeriv K₀ r) / (4 * τ))) =
      -(fQuadDeriv K₀ r / (4 * τ)) * wKernel K₀ r τ := by
    unfold wKernel; ring
  rw [hval] at h
  exact h

theorem hasDerivAt_psiRadial (C : RadialCutoffData) {r₀ : ℝ} (hr₀ : 0 < r₀) (r : ℝ) :
    HasDerivAt (psiRadial C r₀) (psiRadial' C r₀ r) r := by
  have hlin : HasDerivAt (fun ρ : ℝ => ρ / r₀) (1 / r₀) r := by
    simpa using (hasDerivAt_id r).div_const r₀
  have hcomp : HasDerivAt (fun ρ : ℝ => C.φ (ρ / r₀)) (C.φ' (r / r₀) * (1 / r₀)) r :=
    HasDerivAt.comp r (C.hasDeriv₁ (r / r₀)) hlin
  have hpow := hcomp.pow 4
  have hval : (4 : ℝ) * C.φ (r / r₀) ^ (4 - 1) * (C.φ' (r / r₀) * (1 / r₀)) =
      psiRadial' C r₀ r := by
    unfold psiRadial'; field_simp [ne_of_gt hr₀]; ring
  convert hpow using 1
  · ext ρ; rfl
  · exact hval.symm

theorem hasDerivAt_psiRadial' (C : RadialCutoffData) {r₀ : ℝ} (hr₀ : 0 < r₀) (r : ℝ) :
    HasDerivAt (psiRadial' C r₀) (psiRadial'' C r₀ r) r := by
  have hlin : HasDerivAt (fun ρ : ℝ => ρ / r₀) (1 / r₀) r := by
    simpa using (hasDerivAt_id r).div_const r₀
  have hφ : HasDerivAt (fun ρ : ℝ => C.φ (ρ / r₀)) (C.φ' (r / r₀) * (1 / r₀)) r :=
    HasDerivAt.comp r (C.hasDeriv₁ (r / r₀)) hlin
  have hφ' : HasDerivAt (fun ρ : ℝ => C.φ' (ρ / r₀)) (C.φ'' (r / r₀) * (1 / r₀)) r :=
    HasDerivAt.comp r (C.hasDeriv₂ (r / r₀)) hlin
  have hmul := (((hφ.pow 3).const_mul 4).mul hφ').div_const r₀
  have hval : (4 * ((3 : ℝ) * C.φ (r / r₀) ^ (3 - 1) * (C.φ' (r / r₀) * (1 / r₀))) *
        C.φ' (r / r₀) +
      4 * C.φ (r / r₀) ^ 3 * (C.φ'' (r / r₀) * (1 / r₀))) / r₀ =
      psiRadial'' C r₀ r := by
    unfold psiRadial''; field_simp [ne_of_gt hr₀]; ring
  convert hmul using 1
  · ext ρ; rfl
  · exact hval.symm

lemma radialNormalProj_norm_sq {K₀ r₀ r : ℝ} (F : SurfaceFrameAt K₀ r₀ r) :
    (inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2 +
      ‖radialNormalProj F.e₁ F.e₂ F.radDir‖ ^ 2 = 1 := by
  unfold radialNormalProj
  have he1 : inner ℝ F.e₁ F.e₁ = 1 := by rw [real_inner_self_eq_norm_sq, F.he₁]; norm_num
  have he2 : inner ℝ F.e₂ F.e₂ = 1 := by rw [real_inner_self_eq_norm_sq, F.he₂]; norm_num
  have hrad : inner ℝ F.radDir F.radDir = 1 := by
    rw [real_inner_self_eq_norm_sq, F.hradDir]; norm_num
  have h21 : inner ℝ F.e₂ F.e₁ = 0 := by rw [real_inner_comm, F.he₁₂]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, he1, he2, hrad, F.he₁₂, h21, real_inner_comm F.e₁ F.radDir,
    real_inner_comm F.e₂ F.radDir]
  ring

lemma radialNormalProj_norm_le_one {K₀ r₀ r : ℝ} (F : SurfaceFrameAt K₀ r₀ r) :
    ‖radialNormalProj F.e₁ F.e₂ F.radDir‖ ≤ 1 := by
  have hsq := radialNormalProj_norm_sq F
  have hle : ‖radialNormalProj F.e₁ F.e₂ F.radDir‖ ^ 2 ≤ 1 ^ 2 := by
    nlinarith [sq_nonneg (inner ℝ F.radDir F.e₁), sq_nonneg (inner ℝ F.radDir F.e₂)]
  exact le_of_sq_le_sq hle (by norm_num)

lemma tangProj_norm_sq_le {K₀ r₀ r : ℝ} (F : SurfaceFrameAt K₀ r₀ r) (v : E3) :
    ‖tangProj F.e₁ F.e₂ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have he1 : inner ℝ F.e₁ F.e₁ = 1 := by rw [real_inner_self_eq_norm_sq, F.he₁]; norm_num
  have he2 : inner ℝ F.e₂ F.e₂ = 1 := by rw [real_inner_self_eq_norm_sq, F.he₂]; norm_num
  have h21 : inner ℝ F.e₂ F.e₁ = 0 := by rw [real_inner_comm, F.he₁₂]
  have hsub : 0 ≤ ‖v - tangProj F.e₁ F.e₂ v‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq] at hsub
  rw [← real_inner_self_eq_norm_sq (tangProj F.e₁ F.e₂ v), ← real_inner_self_eq_norm_sq v]
  unfold tangProj at hsub ⊢
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, he1, he2, F.he₁₂, h21,
    real_inner_comm F.e₁ v, real_inner_comm F.e₂ v] at hsub ⊢
  linarith

lemma tangProj_norm_le {K₀ r₀ r : ℝ} (F : SurfaceFrameAt K₀ r₀ r) (v : E3) :
    ‖tangProj F.e₁ F.e₂ v‖ ≤ ‖v‖ :=
  le_of_sq_le_sq (tangProj_norm_sq_le F v) (norm_nonneg v)

lemma inner_radDir_H_eq_normal {K₀ r₀ r : ℝ} (F : SurfaceFrameAt K₀ r₀ r) :
    inner ℝ F.radDir F.H = inner ℝ (radialNormalProj F.e₁ F.e₂ F.radDir) F.H := by
  unfold radialNormalProj
  rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left]
  rw [real_inner_comm F.H F.e₁, real_inner_comm F.H F.e₂, F.hH₁, F.hH₂]
  simp

/-! ## 3. Proposition 2.5(1) — Exact Identity `(2.12)` and Pointwise Supersolution `(2.9)` -/

/-- Exact pointwise conjugate-heat identity `(2.12)` for `w_{(x₀,t₀)}`. -/
theorem prop25_boxStarW_exact {K₀ r₀ r τ : ℝ} (F : SurfaceFrameAt K₀ r₀ r) (hτ : 0 < τ) :
    boxStarW F τ / wKernel K₀ r τ =
      ‖F.H + VDrift τ F‖ ^ 2
        + (4 * fQuad K₀ r - (fQuadDeriv K₀ r) ^ 2) / (16 * τ ^ 2)
        + 16 * K₀
        + (1 / (4 * τ)) * ((hessF K₀ r F.hess_r2 F.radDir F.e₁ +
            hessF K₀ r F.hess_r2 F.radDir F.e₂) - 4) := by
  have hw_pos : 0 < wKernel K₀ r τ := wKernel_pos hτ
  have hw_ne : wKernel K₀ r τ ≠ 0 := ne_of_gt hw_pos
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hnorm_sq : ‖F.H + VDrift τ F‖ ^ 2 =
      ‖F.H‖ ^ 2 + 2 * inner ℝ F.H (VDrift τ F) + ‖VDrift τ F‖ ^ 2 := by
    rw [norm_add_sq_real]
  have hV_norm : ‖VDrift τ F‖ ^ 2 =
      (fQuadDeriv K₀ r) ^ 2 / (16 * τ ^ 2) * ‖radialNormalProj F.e₁ F.e₂ F.radDir‖ ^ 2 := by
    unfold VDrift
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp [hτ_ne]
    ring
  have hHV : inner ℝ F.H (VDrift τ F) = (fQuadDeriv K₀ r / (4 * τ)) * inner ℝ F.radDir F.H := by
    unfold VDrift
    rw [inner_smul_right, real_inner_comm (radialNormalProj F.e₁ F.e₂ F.radDir) F.H,
      ← inner_radDir_H_eq_normal F]
  have hparseval := radialNormalProj_norm_sq F
  unfold boxStarW boxStarAmbient dtAmbW hessW gradW
  rw [inner_smul_left, RCLike.conj_to_real]
  rw [hnorm_sq, hV_norm, hHV]
  field_simp [hw_ne, hτ_ne]
  nlinarith [hparseval]

/-- **Proposition 2.5(1) (`prop:supersol`, eq. `(2.9)`):** Pointwise everywhere on
`M_{reg, <t₀} ∩ B_g(x₀, r₀)`, `□_g^* w_{(x₀,t₀)} ≥ ‖H_g + V_{(x₀,t₀)}‖^2 w_{(x₀,t₀)} ≥ 0`. -/
theorem prop25_pointwise_supersol {K₀ r₀ r τ : ℝ}
    (hK₀ : 0 ≤ K₀) (hr₀ : 0 < r₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hr0 : 0 ≤ r) (hr : r < r₀) (hτ : 0 < τ)
    (F : SurfaceFrameAt K₀ r₀ r) :
    boxStarW F τ ≥ ‖F.H + VDrift τ F‖ ^ 2 * wKernel K₀ r τ ∧
      ‖F.H + VDrift τ F‖ ^ 2 * wKernel K₀ r τ ≥ 0 := by
  have hw_pos : 0 < wKernel K₀ r τ := wKernel_pos hτ
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hKr : K₀ * r ^ 2 ≤ 1 / 100 := by
    have hr2 : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
    nlinarith
  -- Bullet 1: 4 f(r) - (f'(r))^2 ≥ 8 K₀ r^4
  have hb1 : (4 * fQuad K₀ r - (fQuadDeriv K₀ r) ^ 2) / (16 * τ ^ 2) ≥
      K₀ * r ^ 4 / (2 * τ ^ 2) := by
    have hnum : 4 * fQuad K₀ r - (fQuadDeriv K₀ r) ^ 2 ≥ 8 * K₀ * r ^ 4 := by
      unfold fQuad fQuadDeriv
      have hEq : 4 * (r ^ 2 - K₀ * r ^ 4) - (2 * r - 4 * K₀ * r ^ 3) ^ 2 =
          12 * K₀ * r ^ 4 - 16 * K₀ ^ 2 * r ^ 6 := by ring
      rw [hEq]
      have : 16 * K₀ ^ 2 * r ^ 6 = 16 * (K₀ * r ^ 2) * (K₀ * r ^ 4) := by ring
      nlinarith [mul_nonneg hK₀ (pow_nonneg hr0 4)]
    have hden : (0 : ℝ) < 16 * τ ^ 2 := by positivity
    rw [ge_iff_le]
    calc K₀ * r ^ 4 / (2 * τ ^ 2)
        = (8 * K₀ * r ^ 4) / (16 * τ ^ 2) := by field_simp [hτ_ne]; ring
      _ ≤ (4 * fQuad K₀ r - (fQuadDeriv K₀ r) ^ 2) / (16 * τ ^ 2) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hden)
  -- Bullet 2: (hessF e₁ + hessF e₂) - 4 ≥ -20 K₀ r^2
  have hb2 : (1 / (4 * τ)) * ((hessF K₀ r F.hess_r2 F.radDir F.e₁ +
      hessF K₀ r F.hess_r2 F.radDir F.e₂) - 4) ≥ -(5 * K₀ * r ^ 2 / τ) := by
    have hc1 := F.hess_comp F.e₁ F.he₁
    have hc2 := F.hess_comp F.e₂ F.he₂
    have hpars := radialNormalProj_norm_sq F
    have hproj_le : (inner ℝ F.radDir F.e₁) ^ 2 + (inner ℝ F.radDir F.e₂) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖radialNormalProj F.e₁ F.e₂ F.radDir‖]
    have hsum : hessF K₀ r F.hess_r2 F.radDir F.e₁ + hessF K₀ r F.hess_r2 F.radDir F.e₂ - 4 ≥
        -20 * K₀ * r ^ 2 := by
      unfold hessF
      have h1m : 0 ≤ 1 - 2 * K₀ * r ^ 2 := by linarith
      have hsum_r2 : 4 - 2 * K₀ * r ^ 2 ≤ F.hess_r2 F.e₁ + F.hess_r2 F.e₂ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hsum_r2 h1m,
        mul_le_mul_of_nonneg_left hproj_le (show 0 ≤ 8 * K₀ * r ^ 2 by nlinarith)]
    rw [ge_iff_le]
    calc -(5 * K₀ * r ^ 2 / τ)
        = (1 / (4 * τ)) * (-20 * K₀ * r ^ 2) := by field_simp [hτ_ne]; ring
      _ ≤ (1 / (4 * τ)) * ((hessF K₀ r F.hess_r2 F.radDir F.e₁ +
            hessF K₀ r F.hess_r2 F.radDir F.e₂) - 4) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  -- Bullet 3: AM-GM  K₀ r^4 / (2 τ^2) + 16 K₀ ≥ 5 K₀ r^2 / τ
  have hb3 : K₀ * r ^ 4 / (2 * τ ^ 2) + 16 * K₀ ≥ 5 * K₀ * r ^ 2 / τ := by
    have ham : r ^ 4 / (2 * τ ^ 2) + 16 ≥ 5 * r ^ 2 / τ := by
      have : r ^ 4 / (2 * τ ^ 2) + 16 - 5 * r ^ 2 / τ =
          (r ^ 2 / τ - 5) ^ 2 / 2 + 7 / 2 := by field_simp [hτ_ne]; ring
      nlinarith [sq_nonneg (r ^ 2 / τ - 5)]
    have := mul_le_mul_of_nonneg_left ham hK₀
    have hL : K₀ * (5 * r ^ 2 / τ) = 5 * K₀ * r ^ 2 / τ := by ring
    have hR : K₀ * (r ^ 4 / (2 * τ ^ 2) + 16) = K₀ * r ^ 4 / (2 * τ ^ 2) + 16 * K₀ := by ring
    linarith
  have hexact := prop25_boxStarW_exact F hτ
  have hquot : boxStarW F τ / wKernel K₀ r τ ≥ ‖F.H + VDrift τ F‖ ^ 2 := by linarith
  have hmain : boxStarW F τ ≥ ‖F.H + VDrift τ F‖ ^ 2 * wKernel K₀ r τ := by
    have := mul_le_mul_of_nonneg_right hquot (le_of_lt hw_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hw_pos)] at this
  exact ⟨hmain, mul_nonneg (sq_nonneg _) (le_of_lt hw_pos)⟩

/-! ## 4. Proposition 2.5(2) — Scale-Invariant Cutoff Young Absorption `(2.10)` -/

/-- Auxiliary annulus indicator: `1` if `r₀/2 < r < r₀`, `0` otherwise. -/
def annulusInd (r₀ r : ℝ) : ℝ :=
  if r₀ / 2 < r ∧ r < r₀ then 1 else 0

lemma annulusInd_nonneg (r₀ r : ℝ) : 0 ≤ annulusInd r₀ r := by
  unfold annulusInd; split_ifs <;> norm_num

/-- Helper: `φ'(s) = 0` for all `s ≤ 1/2` (since `φ` is constant `1` on `(-∞, 1/2]` and
antitone everywhere). -/
lemma radialCutoff_deriv_zero_of_le (C : RadialCutoffData) {s : ℝ} (hs : s ≤ 1 / 2) :
    C.φ' s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · have hev : C.φ =ᶠ[nhds s] fun _ => (1 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with x hx
      exact C.eq_one x (le_of_lt hx)
    exact (((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev).unique (C.hasDeriv₁ s)).symm
  · -- At s = 1/2: left slope is identically 0, right slope is ≤ 0 (by antitone)
    have hle : C.φ' (1 / 2) ≤ 0 := by
      have hderiv := (C.hasDeriv₁ (1 / 2)).deriv
      rw [← hderiv]
      exact C.antitone.deriv_nonpos
    have hge : 0 ≤ C.φ' (1 / 2) := by
      -- Take sequence x_n = 1/2 - 1/(n+1) → 1/2 where φ(x_n) = 1 = φ(1/2)
      have hlim := hasDerivAt_iff_tendsto_slope_zero.mp (C.hasDeriv₁ (1 / 2))
      have hseq : Filter.Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) Filter.atTop
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall (fun n => ?_)⟩
        · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
          simpa using ht
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact neg_ne_zero.mpr (by positivity)
      have hcomp := hlim.comp hseq
      have hzero : (fun n : ℕ => (-(1 / ((n : ℝ) + 1)))⁻¹ •
          (C.φ (1 / 2 + -(1 / ((n : ℝ) + 1))) - C.φ (1 / 2))) = fun _ => (0 : ℝ) := by
        ext n
        rw [C.eq_one _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]),
          C.eq_one _ le_rfl, sub_self, smul_zero]
      rw [Function.comp_def, hzero] at hcomp
      exact le_of_eq (tendsto_nhds_unique tendsto_const_nhds hcomp)
    linarith

/-- Helper: Hessian bound `|hessPsi e| ≤ 2161 / r₀^2` on the cutoff annulus `r₀/2 < r < r₀`. -/
private lemma hessPsi_annulus_bound (C : RadialCutoffData) {K₀ r₀ r : ℝ}
    (hK₀ : 0 ≤ K₀) (hr₀ : 0 < r₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hcore : r₀ / 2 < r) (hr : r < r₀)
    (F : SurfaceFrameAt K₀ r₀ r) {e : E3} (he : ‖e‖ = 1) :
    |hessPsi C r₀ r F.hess_r2 F.radDir e| ≤ 2161 / r₀ ^ 2 := by
  unfold hessPsi
  rw [if_neg (not_le.mpr hcore)]
  have hφ0 : 0 ≤ C.φ (r / r₀) := C.nonneg (r / r₀)
  have hφ1 : C.φ (r / r₀) ≤ 1 := C.le_one (r / r₀)
  have hφ'b : |C.φ' (r / r₀)| ≤ 10 := C.deriv₁_bound (r / r₀)
  have hφ''b : |C.φ'' (r / r₀)| ≤ 200 := C.deriv₂_bound (r / r₀)
  have hinner_le : |inner ℝ F.radDir e| ≤ 1 := by
    have := abs_real_inner_le_norm F.radDir e
    rw [F.hradDir, he, mul_one] at this; exact this
  have hinner_sq : (inner ℝ F.radDir e) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ F.radDir e)]
  have hψ''_le : |psiRadial'' C r₀ r| ≤ 2000 / r₀ ^ 2 := by
    unfold psiRadial''
    rw [abs_div, abs_of_pos (sq_pos_of_pos hr₀)]
    have htri := abs_add_le (12 * C.φ (r / r₀) ^ 2 * C.φ' (r / r₀) ^ 2)
      (4 * C.φ (r / r₀) ^ 3 * C.φ'' (r / r₀))
    have ha : |12 * C.φ (r / r₀) ^ 2 * C.φ' (r / r₀) ^ 2| ≤ 1200 := by
      rw [abs_of_nonneg (by positivity)]
      have hφ2 : C.φ (r / r₀) ^ 2 ≤ 1 := pow_le_one₀ hφ0 hφ1
      have hφ'2 : C.φ' (r / r₀) ^ 2 ≤ 100 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (C.φ' (r / r₀))]
      nlinarith
    have hb : |4 * C.φ (r / r₀) ^ 3 * C.φ'' (r / r₀)| ≤ 800 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hφ3 : C.φ (r / r₀) ^ 3 ≤ 1 := pow_le_one₀ hφ0 hφ1
      nlinarith [abs_nonneg (C.φ'' (r / r₀))]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg r₀)
  have hψ'_le : |psiRadial' C r₀ r| ≤ 40 / r₀ := by
    unfold psiRadial'
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg hφ0, abs_of_pos hr₀]
    have hφ3 : C.φ (r / r₀) ^ 3 ≤ 1 := pow_le_one₀ hφ0 hφ1
    have hnum : 4 * C.φ (r / r₀) ^ 3 * |C.φ' (r / r₀)| ≤ 40 := by
      have := mul_le_mul hφ3 hφ'b (abs_nonneg _) (by norm_num)
      linarith
    exact div_le_div_of_nonneg_right hnum (le_of_lt hr₀)
  have hdist_le : |hessDist r F.hess_r2 F.radDir e| ≤ 4.01 / r₀ := by
    unfold hessDist
    have h2r : r₀ < 2 * r := by linarith
    have h2r_pos : 0 < 2 * r := by linarith
    rw [abs_div, abs_of_pos h2r_pos]
    have hc := F.hess_comp e he
    have hKr : K₀ * r ^ 2 ≤ 1 / 100 := by
      have : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
      nlinarith
    have hnum : |F.hess_r2 e - 2 * (inner ℝ F.radDir e) ^ 2| ≤ 4.01 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (inner ℝ F.radDir e)]
    calc |F.hess_r2 e - 2 * (inner ℝ F.radDir e) ^ 2| / (2 * r)
        ≤ 4.01 / (2 * r) := div_le_div_of_nonneg_right hnum (le_of_lt h2r_pos)
      _ ≤ 4.01 / r₀ := div_le_div_of_nonneg_left (by norm_num) hr₀ (le_of_lt h2r)
  have htri := abs_add_le (psiRadial'' C r₀ r * (inner ℝ F.radDir e) ^ 2)
    (psiRadial' C r₀ r * hessDist r F.hess_r2 F.radDir e)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (inner ℝ F.radDir e))] at htri
  have ht1 : |psiRadial'' C r₀ r| * (inner ℝ F.radDir e) ^ 2 ≤ 2000 / r₀ ^ 2 := by
    calc |psiRadial'' C r₀ r| * (inner ℝ F.radDir e) ^ 2
        ≤ (2000 / r₀ ^ 2) * 1 := mul_le_mul hψ''_le hinner_sq (sq_nonneg _) (by positivity)
      _ = 2000 / r₀ ^ 2 := mul_one _
  have ht2 : |psiRadial' C r₀ r| * |hessDist r F.hess_r2 F.radDir e| ≤ 161 / r₀ ^ 2 := by
    calc |psiRadial' C r₀ r| * |hessDist r F.hess_r2 F.radDir e|
        ≤ (40 / r₀) * (4.01 / r₀) :=
          mul_le_mul hψ'_le hdist_le (abs_nonneg _) (by positivity)
      _ = 160.4 / r₀ ^ 2 := by ring
      _ ≤ 161 / r₀ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r₀)
  have hsum_div : 2000 / r₀ ^ 2 + 161 / r₀ ^ 2 = 2161 / r₀ ^ 2 := by
    rw [← add_div]; norm_num
  linarith

/-- Helper: annulus bound `wKernel K₀ r τ ≤ (1/τ) exp(-r₀^2 / (20 τ))` on `r₀/2 < r < r₀`. -/
private lemma wKernel_annulus_bound {K₀ r₀ r τ : ℝ}
    (hK₀ : 0 ≤ K₀) (hr₀ : 0 < r₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hcore : r₀ / 2 < r) (hr : r < r₀) (hτ0 : 0 < τ) (hτ_le : τ ≤ r₀ ^ 2) :
    wKernel K₀ r τ ≤ (1 / τ) * Real.exp (-(r₀ ^ 2) / (20 * τ)) := by
  unfold wKernel fQuad
  have hKr : K₀ * r ^ 2 ≤ 1 / 100 := by
    have : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
    nlinarith
  have hf_ge : r ^ 2 - K₀ * r ^ 4 ≥ (99 / 400) * r₀ ^ 2 := by
    have hr2 : r ^ 2 ≥ r₀ ^ 2 / 4 := by nlinarith
    have : r ^ 2 - K₀ * r ^ 4 = r ^ 2 * (1 - K₀ * r ^ 2) := by ring
    rw [this]; nlinarith
  have h16 : 16 * K₀ * τ ≤ 16 / 100 := by nlinarith
  have hexp_le : -(r ^ 2 - K₀ * r ^ 4) / (4 * τ) + 16 * K₀ * τ ≤
      -(r₀ ^ 2) / (20 * τ) + 16 / 100 := by
    have hdiv : (99 / 400 * r₀ ^ 2) / (4 * τ) ≤ (r ^ 2 - K₀ * r ^ 4) / (4 * τ) :=
      div_le_div_of_nonneg_right hf_ge (by positivity)
    have hnum : r₀ ^ 2 / (20 * τ) ≤ (99 / 400 * r₀ ^ 2) / (4 * τ) := by
      have : (99 / 400 * r₀ ^ 2) / (4 * τ) - r₀ ^ 2 / (20 * τ) =
          19 * r₀ ^ 2 / (1600 * τ) := by field_simp [ne_of_gt hτ0]; ring
      have : 0 ≤ 19 * r₀ ^ 2 / (1600 * τ) := by positivity
      linarith
    have hneg1 : -(r ^ 2 - K₀ * r ^ 4) / (4 * τ) = -((r ^ 2 - K₀ * r ^ 4) / (4 * τ)) := by ring
    have hneg2 : -(r₀ ^ 2) / (20 * τ) = -(r₀ ^ 2 / (20 * τ)) := by ring
    linarith
  have hexp_mono := Real.exp_le_exp.mpr hexp_le
  rw [Real.exp_add (-(r₀ ^ 2) / (20 * τ))] at hexp_mono
  have hexp016 : Real.exp (16 / 100 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(16 / 100 : ℝ))
    have hinv : (Real.exp (-(16 / 100 : ℝ)))⁻¹ ≤ (-(16 / 100 : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    rw [Real.exp_neg, inv_inv] at hinv
    linarith [show (-(16 / 100 : ℝ) + 1)⁻¹ ≤ 2 by norm_num]
  have hpi4 : (4 : ℝ) * Real.pi ≥ 2 := by linarith [Real.pi_gt_three]
  have hpref : (4 * Real.pi * τ)⁻¹ * Real.exp (16 / 100) ≤ 1 / τ := by
    have h1 : (4 * Real.pi * τ)⁻¹ * Real.exp (16 / 100) ≤ (4 * Real.pi * τ)⁻¹ * 2 :=
      mul_le_mul_of_nonneg_left hexp016 (by positivity)
    have h2 : (4 * Real.pi * τ)⁻¹ * 2 ≤ 1 / τ := by
      rw [div_eq_mul_inv, one_mul, mul_inv, mul_assoc]
      have : (4 * Real.pi)⁻¹ * 2 ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]; linarith
      nlinarith [inv_nonneg.mpr (le_of_lt hτ0)]
    linarith
  calc (4 * Real.pi * τ)⁻¹ * Real.exp (-(r ^ 2 - K₀ * r ^ 4) / (4 * τ) + 16 * K₀ * τ)
      ≤ (4 * Real.pi * τ)⁻¹ * (Real.exp (-(r₀ ^ 2) / (20 * τ)) * Real.exp (16 / 100)) :=
        mul_le_mul_of_nonneg_left hexp_mono (by positivity)
    _ = ((4 * Real.pi * τ)⁻¹ * Real.exp (16 / 100)) * Real.exp (-(r₀ ^ 2) / (20 * τ)) := by
        ring
    _ ≤ (1 / τ) * Real.exp (-(r₀ ^ 2) / (20 * τ)) :=
        mul_le_mul_of_nonneg_right hpref (le_of_lt (Real.exp_pos _))

/-- **Proposition 2.5(2) (`prop:supersol`, eq. `(2.10)`):** Scale-invariant cutoff Young
absorption with universal constant `C_cut = 8000` and zero `H_g` or `A_M` leak, for all
`τ ∈ (0, r₀^2]` and `r ∈ [0, r₀)`. -/
theorem prop25_cutoff_young_absorption (C : RadialCutoffData) {K₀ r₀ r τ : ℝ}
    (hK₀ : 0 ≤ K₀) (hr₀ : 0 < r₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (hr0 : 0 ≤ r) (hr : r < r₀) (hτ0 : 0 < τ) (hτ_le : τ ≤ r₀ ^ 2)
    (F : SurfaceFrameAt K₀ r₀ r) :
    boxStarPsiW C F τ ≥
      (1 / 2) * psiRadial C r₀ r * ‖F.H + VDrift τ F‖ ^ 2 * wKernel K₀ r τ -
        (C_cut / τ ^ 2) * Real.exp (-(r₀ ^ 2) / (20 * τ)) * annulusInd r₀ r := by
  have hw_pos : 0 < wKernel K₀ r τ := wKernel_pos hτ0
  have hsup := (prop25_pointwise_supersol hK₀ hr₀ hKr₀ hr0 hr hτ0 F).1
  have hψ_nonneg : 0 ≤ psiRadial C r₀ r := by unfold psiRadial; positivity
  by_cases hcore : r ≤ r₀ / 2
  · have hdiv : r / r₀ ≤ 1 / 2 := by rw [div_le_iff₀ hr₀]; linarith
    have hψ_eq : psiRadial C r₀ r = 1 := by unfold psiRadial; rw [C.eq_one _ hdiv]; norm_num
    have hψ'_eq : psiRadial' C r₀ r = 0 := by
      unfold psiRadial'; rw [radialCutoff_deriv_zero_of_le C hdiv]; simp
    have hgrad_eq : gradPsi C r₀ r F.radDir = 0 := by unfold gradPsi; rw [hψ'_eq, zero_smul]
    have htproj_zero : tangProj F.e₁ F.e₂ 0 = 0 := by unfold tangProj; simp
    have hind : annulusInd r₀ r = 0 := by
      unfold annulusInd; rw [if_neg (fun h => not_lt.mpr hcore h.1)]
    unfold boxStarPsiW
    rw [hψ_eq, hgrad_eq, htproj_zero, hind]
    simp only [hessPsi, hcore, ↓reduceIte, inner_zero_left, zero_mul, mul_zero,
      add_zero, sub_zero, one_mul]
    nlinarith [sq_nonneg ‖F.H + VDrift τ F‖, hw_pos]
  · push_neg at hcore
    have hind : annulusInd r₀ r = 1 := by unfold annulusInd; rw [if_pos ⟨hcore, hr⟩]
    rw [hind, mul_one]
    have hφ0 : 0 ≤ C.φ (r / r₀) := C.nonneg (r / r₀)
    have hφ1 : C.φ (r / r₀) ≤ 1 := C.le_one (r / r₀)
    have hφ'b : |C.φ' (r / r₀)| ≤ 10 := C.deriv₁_bound (r / r₀)
    have hHsplit : F.H = (F.H + VDrift τ F) - VDrift τ F := by abel
    have hinner_split :
        2 * inner ℝ (gradPsi C r₀ r F.radDir) F.H * wKernel K₀ r τ =
          2 * inner ℝ (gradPsi C r₀ r F.radDir) (F.H + VDrift τ F) * wKernel K₀ r τ -
            2 * inner ℝ (gradPsi C r₀ r F.radDir) (VDrift τ F) * wKernel K₀ r τ := by
      conv_lhs => rw [hHsplit, inner_sub_right]
      ring
    have hYoung :
        -2 * inner ℝ (gradPsi C r₀ r F.radDir) (F.H + VDrift τ F) ≥
          -(1 / 2) * psiRadial C r₀ r * ‖F.H + VDrift τ F‖ ^ 2 - 2 * (1600 / r₀ ^ 2) := by
      have hcs : |inner ℝ (gradPsi C r₀ r F.radDir) (F.H + VDrift τ F)| ≤
          ‖gradPsi C r₀ r F.radDir‖ * ‖F.H + VDrift τ F‖ := abs_real_inner_le_norm _ _
      have hgnorm : ‖gradPsi C r₀ r F.radDir‖ = |psiRadial' C r₀ r| := by
        unfold gradPsi; rw [norm_smul, F.hradDir, mul_one, Real.norm_eq_abs]
      have hfac : |psiRadial' C r₀ r| =
          (C.φ (r / r₀)) ^ 2 * (4 * C.φ (r / r₀) * |C.φ' (r / r₀)| / r₀) := by
        unfold psiRadial'
        rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
          abs_of_nonneg hφ0, abs_of_pos hr₀]
        ring
      set a := (C.φ (r / r₀)) ^ 2 * ‖F.H + VDrift τ F‖
      set b := 4 * C.φ (r / r₀) * |C.φ' (r / r₀)| / r₀
      have hab : 2 * (a * b) ≤ (1 / 2) * a ^ 2 + 2 * b ^ 2 := by
        nlinarith [sq_nonneg (a - 2 * b)]
      have ha2 : a ^ 2 = psiRadial C r₀ r * ‖F.H + VDrift τ F‖ ^ 2 := by
        dsimp [a, psiRadial]; ring
      have hb2 : b ^ 2 ≤ 1600 / r₀ ^ 2 := by
        dsimp [b]
        have h1 : 4 * C.φ (r / r₀) * |C.φ' (r / r₀)| ≤ 40 := by
          have := mul_le_mul hφ1 hφ'b (abs_nonneg _) (by norm_num)
          linarith
        have h0 : 0 ≤ 4 * C.φ (r / r₀) * |C.φ' (r / r₀)| := by positivity
        have hsq : (4 * C.φ (r / r₀) * |C.φ' (r / r₀)|) ^ 2 ≤ 40 ^ 2 := by nlinarith
        rw [div_pow]
        have := div_le_div_of_nonneg_right hsq (sq_nonneg r₀)
        linarith
      have hprod_eq : ‖gradPsi C r₀ r F.radDir‖ * ‖F.H + VDrift τ F‖ = a * b := by
        rw [hgnorm, hfac]; dsimp [a, b]; ring
      have hle : -2 * inner ℝ (gradPsi C r₀ r F.radDir) (F.H + VDrift τ F) ≥ -(2 * (a * b)) := by
        have h2 := (abs_le.mp hcs).2
        rw [hprod_eq] at h2; linarith
      linarith
    have hgradPsi_bound : ‖gradPsi C r₀ r F.radDir‖ ≤ 40 / r₀ := by
      unfold gradPsi psiRadial'
      rw [norm_smul, F.hradDir, mul_one, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hφ0, abs_of_pos hr₀]
      have hφ3 : C.φ (r / r₀) ^ 3 ≤ 1 := pow_le_one₀ hφ0 hφ1
      have hnum : 4 * C.φ (r / r₀) ^ 3 * |C.φ' (r / r₀)| ≤ 40 := by
        have := mul_le_mul hφ3 hφ'b (abs_nonneg _) (by norm_num); nlinarith
      exact div_le_div_of_nonneg_right hnum (le_of_lt hr₀)
    have hf'_bound : 0 ≤ fQuadDeriv K₀ r ∧ fQuadDeriv K₀ r ≤ 2 * r₀ := by
      unfold fQuadDeriv
      have hKr : K₀ * r ^ 2 ≤ 1 / 100 := by
        have : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
        nlinarith
      constructor
      · have : 2 * r - 4 * K₀ * r ^ 3 = r * (2 - 4 * (K₀ * r ^ 2)) := by ring
        rw [this]; exact mul_nonneg hr0 (by linarith)
      · have : 0 ≤ 4 * K₀ * r ^ 3 := by positivity
        linarith
    have hV_bound : ‖VDrift τ F‖ ≤ r₀ / (2 * τ) := by
      unfold VDrift
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hf'_bound.1 (by positivity))]
      have h1 := radialNormalProj_norm_le_one F
      have h2 : fQuadDeriv K₀ r / (4 * τ) ≤ r₀ / (2 * τ) := by
        calc fQuadDeriv K₀ r / (4 * τ)
            ≤ (2 * r₀) / (4 * τ) := div_le_div_of_nonneg_right hf'_bound.2 (by positivity)
          _ = r₀ / (2 * τ) := by field_simp [ne_of_gt hτ0]; ring
      calc fQuadDeriv K₀ r / (4 * τ) * ‖radialNormalProj F.e₁ F.e₂ F.radDir‖
          ≤ (r₀ / (2 * τ)) * 1 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
        _ = r₀ / (2 * τ) := mul_one _
    have hgradW_bound : ‖gradW K₀ r τ F.radDir‖ ≤ (r₀ / (2 * τ)) * wKernel K₀ r τ := by
      unfold gradW
      rw [norm_smul, F.hradDir, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg hf'_bound.1 (by positivity)), abs_of_pos hw_pos]
      have h2 : fQuadDeriv K₀ r / (4 * τ) ≤ r₀ / (2 * τ) := by
        calc fQuadDeriv K₀ r / (4 * τ)
            ≤ (2 * r₀) / (4 * τ) := div_le_div_of_nonneg_right hf'_bound.2 (by positivity)
          _ = r₀ / (2 * τ) := by field_simp [ne_of_gt hτ0]; ring
      exact mul_le_mul_of_nonneg_right h2 (le_of_lt hw_pos)
    have hterm_V : 2 * inner ℝ (gradPsi C r₀ r F.radDir) (VDrift τ F) ≥ -(40 / τ) := by
      have hcs := abs_real_inner_le_norm (gradPsi C r₀ r F.radDir) (VDrift τ F)
      have hmul := mul_le_mul hgradPsi_bound hV_bound (norm_nonneg _) (by positivity)
      have hsimp : (40 / r₀) * (r₀ / (2 * τ)) = 20 / τ := by
        field_simp [ne_of_gt hr₀, ne_of_gt hτ0]; ring
      rw [hsimp] at hmul
      have h1 := (abs_le.mp hcs).1
      have h2 : 2 * (20 / τ) = 40 / τ := by ring
      linarith
    have hterm_tang : -2 * inner ℝ (tangProj F.e₁ F.e₂ (gradPsi C r₀ r F.radDir))
        (tangProj F.e₁ F.e₂ (gradW K₀ r τ F.radDir)) ≥ -(40 / τ) * wKernel K₀ r τ := by
      have hcs := abs_real_inner_le_norm (tangProj F.e₁ F.e₂ (gradPsi C r₀ r F.radDir))
        (tangProj F.e₁ F.e₂ (gradW K₀ r τ F.radDir))
      have h1 : ‖tangProj F.e₁ F.e₂ (gradPsi C r₀ r F.radDir)‖ ≤ 40 / r₀ :=
        (tangProj_norm_le F _).trans hgradPsi_bound
      have h2 : ‖tangProj F.e₁ F.e₂ (gradW K₀ r τ F.radDir)‖ ≤ (r₀ / (2 * τ)) * wKernel K₀ r τ :=
        (tangProj_norm_le F _).trans hgradW_bound
      have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have hsimp : (40 / r₀) * ((r₀ / (2 * τ)) * wKernel K₀ r τ) = (20 / τ) * wKernel K₀ r τ := by
        field_simp [ne_of_gt hr₀, ne_of_gt hτ0]; ring
      rw [hsimp] at hmul
      have h3 := (abs_le.mp hcs).2
      have h4 : 2 * ((20 / τ) * wKernel K₀ r τ) = (40 / τ) * wKernel K₀ r τ := by ring
      linarith
    have hhess_sum :
        -(hessPsi C r₀ r F.hess_r2 F.radDir F.e₁ + hessPsi C r₀ r F.hess_r2 F.radDir F.e₂) ≥
          -(4322 / r₀ ^ 2) := by
      have h1 := (abs_le.mp (hessPsi_annulus_bound C hK₀ hr₀ hKr₀ hcore hr F F.he₁)).2
      have h2 := (abs_le.mp (hessPsi_annulus_bound C hK₀ hr₀ hKr₀ hcore hr F F.he₂)).2
      have h3 : 2161 / r₀ ^ 2 + 2161 / r₀ ^ 2 = 4322 / r₀ ^ 2 := by rw [← add_div]; norm_num
      linarith
    have hcoef_le : (3200 / r₀ ^ 2 + 4322 / r₀ ^ 2 + 40 / τ + 40 / τ) ≤ 8000 / τ := by
      have h1 : 3200 / r₀ ^ 2 ≤ 3200 / τ := div_le_div_of_nonneg_left (by norm_num) hτ0 hτ_le
      have h2 : 4322 / r₀ ^ 2 ≤ 4322 / τ := div_le_div_of_nonneg_left (by norm_num) hτ0 hτ_le
      have hsum : 3200 / τ + 4322 / τ + 40 / τ + 40 / τ = 7602 / τ := by
        rw [← add_div, ← add_div, ← add_div]; norm_num
      have hle8 : 7602 / τ ≤ 8000 / τ := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hτ0)
      linarith
    have hw_ann := wKernel_annulus_bound hK₀ hr₀ hKr₀ hcore hr hτ0 hτ_le
    have hstep1 : boxStarPsiW C F τ ≥
        (1 / 2) * psiRadial C r₀ r * ‖F.H + VDrift τ F‖ ^ 2 * wKernel K₀ r τ -
          (3200 / r₀ ^ 2 + 4322 / r₀ ^ 2 + 40 / τ + 40 / τ) * wKernel K₀ r τ := by
      unfold boxStarPsiW
      have hψ_sup := mul_le_mul_of_nonneg_left hsup hψ_nonneg
      have hY_w := mul_le_mul_of_nonneg_right hYoung (le_of_lt hw_pos)
      have hV_w := mul_le_mul_of_nonneg_right hterm_V (le_of_lt hw_pos)
      have hH_w := mul_le_mul_of_nonneg_right hhess_sum (le_of_lt hw_pos)
      have hdiv3200 : 2 * (1600 / r₀ ^ 2) = 3200 / r₀ ^ 2 := by ring
      rw [hdiv3200] at hY_w
      linarith
    have hstep2 : (3200 / r₀ ^ 2 + 4322 / r₀ ^ 2 + 40 / τ + 40 / τ) * wKernel K₀ r τ ≤
        (C_cut / τ ^ 2) * Real.exp (-(r₀ ^ 2) / (20 * τ)) := by
      unfold C_cut
      calc (3200 / r₀ ^ 2 + 4322 / r₀ ^ 2 + 40 / τ + 40 / τ) * wKernel K₀ r τ
          ≤ (8000 / τ) * wKernel K₀ r τ := mul_le_mul_of_nonneg_right hcoef_le (le_of_lt hw_pos)
        _ ≤ (8000 / τ) * ((1 / τ) * Real.exp (-(r₀ ^ 2) / (20 * τ))) :=
            mul_le_mul_of_nonneg_left hw_ann (by positivity)
        _ = (8000 / τ ^ 2) * Real.exp (-(r₀ ^ 2) / (20 * τ)) := by ring
    linarith

/-- Product-rule identity `(2.13)`: `boxStarPsiW` equals `boxStarAmbient` evaluated on
the product `ψ_{x₀} w_{(x₀,t₀)}`, verifying consistency between `(2.11)` and `(2.13)`. -/
theorem boxStarPsiW_eq_boxStarAmbient (C : RadialCutoffData) {K₀ r₀ r : ℝ}
    (F : SurfaceFrameAt K₀ r₀ r) (τ : ℝ) :
    boxStarPsiW C F τ =
      boxStarAmbient
        (psiRadial C r₀ r * dtAmbW K₀ r τ)
        (psiRadial C r₀ r * hessW K₀ r τ F.hess_r2 F.radDir F.e₁ +
          wKernel K₀ r τ * hessPsi C r₀ r F.hess_r2 F.radDir F.e₁ +
          2 * inner ℝ (gradPsi C r₀ r F.radDir) F.e₁ * inner ℝ (gradW K₀ r τ F.radDir) F.e₁)
        (psiRadial C r₀ r * hessW K₀ r τ F.hess_r2 F.radDir F.e₂ +
          wKernel K₀ r τ * hessPsi C r₀ r F.hess_r2 F.radDir F.e₂ +
          2 * inner ℝ (gradPsi C r₀ r F.radDir) F.e₂ * inner ℝ (gradW K₀ r τ F.radDir) F.e₂)
        (psiRadial C r₀ r • gradW K₀ r τ F.radDir +
          wKernel K₀ r τ • gradPsi C r₀ r F.radDir)
        F.H
        (psiRadial C r₀ r * wKernel K₀ r τ) := by
  have he21 : inner ℝ F.e₂ F.e₁ = 0 := by rw [real_inner_comm]; exact F.he₁₂
  have htang :
      inner ℝ (tangProj F.e₁ F.e₂ (gradPsi C r₀ r F.radDir))
        (tangProj F.e₁ F.e₂ (gradW K₀ r τ F.radDir)) =
      inner ℝ (gradPsi C r₀ r F.radDir) F.e₁ * inner ℝ (gradW K₀ r τ F.radDir) F.e₁ +
      inner ℝ (gradPsi C r₀ r F.radDir) F.e₂ * inner ℝ (gradW K₀ r τ F.radDir) F.e₂ := by
    unfold tangProj
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, F.he₁, F.he₂, F.he₁₂, he21]
    ring
  unfold boxStarPsiW boxStarW boxStarAmbient
  rw [htang, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  ring

/-- Equation `(7.4)` (geodesic-sphere mean curvature comparison): for a geodesic sphere
`S_g(p, r)` (`0 < r ≤ r₀`, `K₀ r₀^2 ≤ 1/100`) whose tangent frame `e₁, e₂` is orthogonal to
the radial unit vector `∂_r`, `Hess_g(r)` obeys
`1.99 / r ≤ Hess_g(r)(e₁, e₁) + Hess_g(r)(e₂, e₂) ≤ 2.01 / r`,
giving the classical shrinking speed `3.98 ≤ -d/dt (r^2) ≤ 4.02` used in Lemma 7.1. -/
theorem geodesic_sphere_mean_curvature_bounds {K₀ r₀ r : ℝ}
    (hK₀ : 0 ≤ K₀) (hr0 : 0 < r) (hr_le : r ≤ r₀) (hKr₀ : K₀ * r₀ ^ 2 ≤ 1 / 100)
    (F : SurfaceFrameAt K₀ r₀ r)
    (horth₁ : inner ℝ F.radDir F.e₁ = 0) (horth₂ : inner ℝ F.radDir F.e₂ = 0) :
    1.99 / r ≤ hessDist r F.hess_r2 F.radDir F.e₁ + hessDist r F.hess_r2 F.radDir F.e₂ ∧
    hessDist r F.hess_r2 F.radDir F.e₁ + hessDist r F.hess_r2 F.radDir F.e₂ ≤ 2.01 / r := by
  have hKr : K₀ * r ^ 2 ≤ 1 / 100 := by
    have hsq : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
    nlinarith
  have h1 := F.hess_comp F.e₁ F.he₁
  have h2 := F.hess_comp F.e₂ F.he₂
  unfold hessDist
  rw [horth₁, horth₂]
  have hsum : (F.hess_r2 F.e₁ - 2 * 0 ^ 2) / (2 * r) + (F.hess_r2 F.e₂ - 2 * 0 ^ 2) / (2 * r) =
      (F.hess_r2 F.e₁ + F.hess_r2 F.e₂) / (2 * r) := by ring
  rw [hsum]
  constructor
  · have hnum : 2 * 1.99 ≤ F.hess_r2 F.e₁ + F.hess_r2 F.e₂ := by linarith
    calc 1.99 / r = (2 * 1.99) / (2 * r) := by field_simp [ne_of_gt hr0]
      _ ≤ (F.hess_r2 F.e₁ + F.hess_r2 F.e₂) / (2 * r) :=
          div_le_div_of_nonneg_right hnum (by positivity)
  · have hnum : F.hess_r2 F.e₁ + F.hess_r2 F.e₂ ≤ 2 * 2.01 := by linarith
    calc (F.hess_r2 F.e₁ + F.hess_r2 F.e₂) / (2 * r)
        ≤ (2 * 2.01) / (2 * r) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2.01 / r := by field_simp [ne_of_gt hr0]

end CurvedMCFMult1

end
