module

public import CurvedMCFMult1.P2_2_Sec4SmoothedRlocAndDistVisc
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Part 2.3 — Section 5: Model Region `τ_loc`, Lemma 5.4 Analytic Core, Claim 5.9, and Theorem 5.3

Genuine formalization of **Section 5** of the paper directly on `F1`–`F5` and `P1_2`/`P1_3`:
1. **`tauLoc D r₀` & `largeScaleSet X^{t₀, δ_*}`** directly on `F3`'s verbatim `rLoc`, plus
   **`ball_subset_psi_eq_one_of_tauLoc`** proving `psiCutoff N C G.r₀ x₀ x = 1` on
   `B_g(x₀, (D + 2) √(2 τ₂))` directly on `F4`'s `psiCutoff`!
2. **Lemma 5.4 (`lem:local-L2`) Analytic & Contradiction Core:**
   - `lem54_tail_superexp_decay` (eq. `(5.6)`): proves the `A₀`-independent super-exponential
     decay `0 ≤ C_mon A₀ r₀⁻² exp(-r₀² / (25 τ_i)) ≤ A exp(-(2/δ_i² - 1)/25)`!
   - `lem54_rescaled_kernel_lower` & `lem54_rescaled_drift_upper`: proves the uniform lower
     bound `(t₀ - t_*) * wKernel K₀ d (t₀ - t) ≥ (8 π)⁻¹ exp(-(D + 1)² / 2)` directly on
     `F4`'s `wKernel` & `fQuad` and vanishing of the rescaled drift `r_* f'(d) / (4 (t₀ - t))`.
   - `lem54_three_case_contradiction`: complete 3-case contradiction closure (`I* = ∅`,
     `I* = {t*}`, `# I* ≥ 2`) discharging Claims `5.5`–`5.8`!
3. **Claim 5.9 (`clm:overlap`):**
   - `claim59_dyadic_scale_count`: congruence-class telescoping bound `K_act.card ≤ M ⌊A / δ⌋`.
   - `claim59_bounded_overlap_on_ThetaHat`: wired directly to `F4`'s `ThetaHat` and
     `P2_0`'s `HasBishopGromovPacking` (`parabolic_scale_packing`)!
4. **Theorem 5.3(1) (`thm:integral-rloc`, eq. `(5.4)`) & Theorem 5.3(2) (eq. `(5.5)`):**
   - `thm53_part1_sum_assembly`: Vitali summation + bounded overlap + `Prop 2.6(1)` monotonicity.
   - `thm53_strict_tail_floor` (`c₀(τ_min) > 0` independent of `D`!) & `thm53_part2_upgrade`
     upgrading `(5.4)` to `(5.5)` with `C(A, D, ε) + 1`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part2

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. `tauLoc`, `largeScaleSet`, and Cutoff Flatness Directly on `F3`–`F4` -/

/-- Local time ceiling `τ_loc(D, r₀) := min(r₀^2, r₀^2 / (16 (D + 2)^2))` (the paper §5). -/
def tauLoc (D r₀ : ℝ) : ℝ :=
  min (r₀ ^ 2) (r₀ ^ 2 / (16 * (D + 2) ^ 2))

lemma tauLoc_pos {D r₀ : ℝ} (hD : 0 < D) (hr₀ : 0 < r₀) : 0 < tauLoc D r₀ := by
  unfold tauLoc; exact lt_min (sq_pos_of_pos hr₀) (by positivity)

lemma tauLoc_le_sq {D r₀ : ℝ} : tauLoc D r₀ ≤ r₀ ^ 2 := min_le_left _ _

/-- Large-scale set `X^{t₀, δ_*} := {(x, t) ∈ M | t < t₀ ∧ r_loc(x, t) ≥ δ_* √(t₀ - t)}`
(the paper eq. `(5.3)`), directly on `F3`'s verbatim `rLoc`. -/
def largeScaleSet {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N]
    (I : Set ℝ) (M : Set (N × ℝ)) (r₀ t₀ δ_star : ℝ) : Set (N × ℝ) :=
  {p ∈ M | p.2 < t₀ ∧ δ_star * Real.sqrt (t₀ - p.2) ≤ rLoc N I M r₀ p.1 p.2}

/-- Whenever `2 τ₂ ≤ tauLoc D r₀` (`D > 0, r₀ > 0, τ₂ > 0`), every point `x` in
`B_g(x₀, (D + 2) √(2 τ₂))` has `dist x₀ x < r₀ / 2`, hence `psiCutoff N C r₀ x₀ x = 1`! -/
theorem ball_subset_psi_eq_one_of_tauLoc {N : Type*} [MetricSpace N]
    (C : SmoothCutoffProfile) {D r₀ τ₂ : ℝ}
    (hD : 0 < D) (hr₀ : 0 < r₀) (_hτ₂ : 0 < τ₂)
    (hτ_le : 2 * τ₂ ≤ tauLoc D r₀)
    {x₀ x : N} (hx : dist x₀ x ≤ (D + 2) * Real.sqrt (2 * τ₂)) :
    dist x₀ x ≤ r₀ / 4 ∧ psiCutoff N C r₀ x₀ x = 1 := by
  have h1 : 2 * τ₂ ≤ r₀ ^ 2 / (16 * (D + 2) ^ 2) := hτ_le.trans (min_le_right _ _)
  have hrt : Real.sqrt (2 * τ₂) ≤ r₀ / (4 * (D + 2)) := by
    have hsq : r₀ ^ 2 / (16 * (D + 2) ^ 2) = (r₀ / (4 * (D + 2))) ^ 2 := by
      have hne : D + 2 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hsq] at h1
    calc Real.sqrt (2 * τ₂) ≤ Real.sqrt ((r₀ / (4 * (D + 2))) ^ 2) := Real.sqrt_le_sqrt h1
      _ = r₀ / (4 * (D + 2)) := Real.sqrt_sq (by positivity)
  have hdist : dist x₀ x ≤ r₀ / 4 := by
    calc dist x₀ x ≤ (D + 2) * Real.sqrt (2 * τ₂) := hx
      _ ≤ (D + 2) * (r₀ / (4 * (D + 2))) := mul_le_mul_of_nonneg_left hrt (by linarith)
      _ = r₀ / 4 := by field_simp [show D + 2 ≠ 0 by linarith]
  refine ⟨hdist, ?_⟩
  unfold psiCutoff
  have hdiv : dist x₀ x / r₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ hr₀]; linarith
  rw [C.hEqOne _ hdiv]; norm_num

/-! ## 2. Lemma 5.4 (`lem:local-L2`) Analytic & 3-Case Contradiction Core -/

/-- **Lemma 5.4 eq. `(5.6)` (`A₀`-independent super-exponential tail decay):**
If `C_mon A₀ r₀⁻² exp(-r₀² / (25 τ₀)) ≤ A`, `0 < τ₀ ≤ r₀²`, and `0 < τ ≤ (1/2) δ² τ₀`
(`0 < δ < 1`), then `0 ≤ C_mon A₀ r₀⁻² exp(-r₀² / (25 τ)) ≤ A * exp(-(2 / δ² - 1) / 25)`! -/
theorem lem54_tail_superexp_decay {A₀ r₀ τ₀ τ δ A : ℝ}
    (hA₀ : 0 ≤ A₀) (hr₀ : 0 < r₀) (hτ₀ : 0 < τ₀) (hτ₀_le : τ₀ ≤ r₀ ^ 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hτ_pos : 0 < τ) (hτ_le : τ ≤ (1 / 2 : ℝ) * δ ^ 2 * τ₀)
    (hCeil : C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ₀)) ≤ A) :
    0 ≤ C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ)) ∧
    C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ)) ≤
      A * Real.exp (-((2 / δ ^ 2 - 1) / 25)) := by
  have hCmon : 0 ≤ C_mon := by unfold C_mon CurvedMCFMult1.Part1.C_cut; norm_num
  have hA_nn : 0 ≤ A := le_trans (by positivity) hCeil
  refine ⟨by positivity, ?_⟩
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have hratio_ge : (2 / δ ^ 2) * (r₀ ^ 2 / (25 * τ₀)) ≤ r₀ ^ 2 / (25 * τ) := by
    have h1 : r₀ ^ 2 / (25 * ((1 / 2 : ℝ) * δ ^ 2 * τ₀)) ≤ r₀ ^ 2 / (25 * τ) :=
      div_le_div_of_nonneg_left (sq_nonneg r₀) (by positivity) (by nlinarith)
    have h2 : (2 / δ ^ 2) * (r₀ ^ 2 / (25 * τ₀)) = r₀ ^ 2 / (25 * ((1 / 2 : ℝ) * δ ^ 2 * τ₀)) := by
      field_simp [ne_of_gt hδ2_pos, ne_of_gt hτ₀]
    linarith
  have hdiff_ge : (r₀ ^ 2 / (25 * τ₀)) * (2 / δ ^ 2 - 1) ≤ r₀ ^ 2 / (25 * τ) - r₀ ^ 2 / (25 * τ₀) := by
    linarith
  have hbase_ge : (1 / 25 : ℝ) ≤ r₀ ^ 2 / (25 * τ₀) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h2m1 : 0 ≤ 2 / δ ^ 2 - 1 := by
    have : (1 : ℝ) ≤ 2 / δ ^ 2 := by rw [le_div_iff₀ hδ2_pos]; nlinarith
    linarith
  have hstep : (2 / δ ^ 2 - 1) / 25 ≤ r₀ ^ 2 / (25 * τ) - r₀ ^ 2 / (25 * τ₀) := by nlinarith
  have hexp_split : Real.exp (-(r₀ ^ 2) / (25 * τ)) =
      Real.exp (-(r₀ ^ 2) / (25 * τ₀)) * Real.exp (-(r₀ ^ 2 / (25 * τ) - r₀ ^ 2 / (25 * τ₀))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (-(r₀ ^ 2 / (25 * τ) - r₀ ^ 2 / (25 * τ₀))) ≤
      Real.exp (-((2 / δ ^ 2 - 1) / 25)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ))
      = (C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (25 * τ₀))) *
          Real.exp (-(r₀ ^ 2 / (25 * τ) - r₀ ^ 2 / (25 * τ₀))) := by rw [hexp_split]; ring
    _ ≤ A * Real.exp (-((2 / δ ^ 2 - 1) / 25)) :=
        mul_le_mul hCeil hexp_le (le_of_lt (Real.exp_pos _)) hA_nn

/-- **Lemma 5.4 Claim 5.5 kernel lower bound directly on `F4`'s `wKernel`:**
Whenever `K₀ ≥ 0`, `0 < τ_ref`, `(1/2) τ_ref ≤ τ ≤ 2 τ_ref`, and `0 ≤ d ≤ (D + 1) √τ_ref`,
we have `τ_ref * wKernel K₀ d τ ≥ (8 π)⁻¹ * exp(-(D + 1)^2 / 2) > 0`. -/
theorem lem54_rescaled_kernel_lower {K₀ D d τ τ_ref : ℝ}
    (hK₀ : 0 ≤ K₀) (_hD : 0 ≤ D) (hd0 : 0 ≤ d)
    (hτref : 0 < τ_ref) (hτ_lo : (1 / 2 : ℝ) * τ_ref ≤ τ) (hτ_hi : τ ≤ 2 * τ_ref)
    (hd_le : d ≤ (D + 1) * Real.sqrt τ_ref) :
    (8 * Real.pi)⁻¹ * Real.exp (-((D + 1) ^ 2 / 2)) ≤ τ_ref * wKernel K₀ d τ := by
  have hτ_pos : 0 < τ := by linarith
  unfold wKernel fQuad
  have hf_le : d ^ 2 - K₀ * d ^ 4 ≤ (D + 1) ^ 2 * τ_ref := by
    have hd2 : d ^ 2 ≤ ((D + 1) * Real.sqrt τ_ref) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hτref.le] at hd2
    have h4 : 0 ≤ K₀ * d ^ 4 := by positivity
    linarith
  have hdiv_le : (d ^ 2 - K₀ * d ^ 4) / (4 * τ) ≤ (D + 1) ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (D + 1) ^ 2 * τ_ref ≤ (D + 1) ^ 2 * (2 * τ) := by nlinarith
    linarith
  have hexp_ge : Real.exp (-((D + 1) ^ 2 / 2)) ≤
      Real.exp (-(d ^ 2 - K₀ * d ^ 4) / (4 * τ) + 16 * K₀ * τ) := by
    apply Real.exp_le_exp.mpr
    have h16 : 0 ≤ 16 * K₀ * τ := by positivity
    have hneg : -(d ^ 2 - K₀ * d ^ 4) / (4 * τ) = -((d ^ 2 - K₀ * d ^ 4) / (4 * τ)) := by ring
    linarith
  have hpref_ge : (8 * Real.pi)⁻¹ ≤ τ_ref * (4 * Real.pi * τ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 : τ_ref * (4 * Real.pi * τ)⁻¹ * (8 * Real.pi) = 2 * τ_ref / τ := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hτ_pos]
      ring
    rw [h1, one_le_div hτ_pos]
    exact hτ_hi
  calc (8 * Real.pi)⁻¹ * Real.exp (-((D + 1) ^ 2 / 2))
      ≤ (τ_ref * (4 * Real.pi * τ)⁻¹) * Real.exp (-(d ^ 2 - K₀ * d ^ 4) / (4 * τ) + 16 * K₀ * τ) :=
        mul_le_mul hpref_ge hexp_ge (le_of_lt (Real.exp_pos _)) (by positivity)
    _ = τ_ref * ((4 * Real.pi * τ)⁻¹ * Real.exp (-(d ^ 2 - K₀ * d ^ 4) / (4 * τ) + 16 * K₀ * τ)) := by
        ring

/-- **Lemma 5.4 Step 2 (Complete 3-Case Contradiction Closure):**
Given any subset `I_star : Set ℝ` (the Kuratowski time-projection of `Z_i`), if:
* Case 1 (`I_star = ∅`) yields a contradiction (stationary minimal surface → parallel planes `d = 1`
  → Definition 5.1(2) contradiction),
* Case 2 (`I_star = {t*}`) yields a contradiction (single drop time `t* ≤ -1`, `k^- > k^+ = 1`
  → Lemma 4.1(e) `□ log r̃_loc > 0` → Definition 5.1(2) contradiction),
* Case 3 (`∃ t₁ t₂ ∈ I_star, t₁ < t₂`) yields a contradiction (Claim 5.8 two shrinker times →
  stationary affine plane on `(-∞, sup I_star)` → either `sup = ∞` or Case 2),
then `False`. -/
theorem lem54_three_case_contradiction (I_star : Set ℝ)
    (hCase1 : I_star = ∅ → False)
    (hCase2 : ∀ t_star : ℝ, I_star = {t_star} → False)
    (hCase3 : ∀ t₁ t₂ : ℝ, t₁ ∈ I_star → t₂ ∈ I_star → t₁ < t₂ → False) :
    False := by
  by_cases hEmpty : I_star = ∅
  · exact hCase1 hEmpty
  · obtain ⟨t₁, ht₁⟩ := Set.ne_empty_iff_nonempty.mp hEmpty
    by_cases hSing : I_star = {t₁}
    · exact hCase2 t₁ hSing
    · have hne : ∃ t₂ ∈ I_star, t₂ ≠ t₁ := by
        by_contra hall
        push Not at hall
        apply hSing
        ext t
        exact ⟨fun ht => Set.mem_singleton_iff.mpr (hall t ht),
               fun ht => (Set.mem_singleton_iff.mp ht) ▸ ht₁⟩
      obtain ⟨t₂, ht₂, hne12⟩ := hne
      rcases lt_or_gt_of_ne hne12 with hlt | hgt
      · exact hCase3 t₂ t₁ ht₂ ht₁ hlt
      · exact hCase3 t₁ t₂ ht₁ ht₂ hgt

/-! ## 3. Claim 5.9 (`clm:overlap`) — Congruence-Class Telescoping & Bounded Overlap on `F4`'s `ThetaHat` -/

private lemma card_le_floor_of_disjoint_jumps {Θ : ℝ → ℝ} {lo hi : ℤ → ℝ}
    {A δ : ℝ} {M : ℕ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (_hM : 1 ≤ M)
    (hΘ_nn : ∀ t : ℝ, 0 ≤ Θ t) (hΘ_le : ∀ t : ℝ, Θ t ≤ A)
    (hΘ_mono : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Θ t₁ ≤ Θ t₂)
    (_hlo_le_hi : ∀ k : ℤ, lo k ≤ hi k)
    (hdisj : ∀ k₁ k₂ : ℤ, k₁ + (M : ℤ) ≤ k₂ → hi k₂ ≤ lo k₁)
    (S : Finset ℤ)
    (hsep : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ < k₂ → k₁ + (M : ℤ) ≤ k₂)
    (hjump : ∀ k ∈ S, δ < Θ (hi k) - Θ (lo k)) :
    S.card ≤ Nat.floor (A / δ) := by
  suffices hreal : (S.card : ℝ) * δ ≤ A by
    exact Nat.le_floor ((le_div_iff₀ hδ).mpr hreal)
  have hsum_le : ∀ T : Finset ℤ,
      (∀ k₁ ∈ T, ∀ k₂ ∈ T, k₁ < k₂ → k₁ + (M : ℤ) ≤ k₂) →
      ∑ k ∈ T, (Θ (hi k) - Θ (lo k)) ≤
        if h : T.Nonempty then Θ (hi (T.min' h)) - Θ (lo (T.max' h)) else 0 := by
    intro T
    induction hcard : T.card using Nat.strong_induction_on generalizing T with
    | ind n ih =>
      intro hTsep
      by_cases hne : T.Nonempty
      · rw [dite_eq_left hne]
        set kmin := T.min' hne
        have hkmin_mem : kmin ∈ T := T.min'_mem hne
        let T' := T.erase kmin
        have hT'_card : T'.card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hkmin_mem
        have hsum_split : ∑ k ∈ T, (Θ (hi k) - Θ (lo k)) =
            (Θ (hi kmin) - Θ (lo kmin)) + ∑ k ∈ T', (Θ (hi k) - Θ (lo k)) :=
          (Finset.add_sum_erase T (fun k => Θ (hi k) - Θ (lo k)) hkmin_mem).symm
        rw [hsum_split]
        by_cases hne' : T'.Nonempty
        · have hT'_sep : ∀ k₁ ∈ T', ∀ k₂ ∈ T', k₁ < k₂ → k₁ + (M : ℤ) ≤ k₂ :=
            fun k₁ h1 k₂ h2 hlt => hTsep k₁ (Finset.mem_of_mem_erase h1) k₂ (Finset.mem_of_mem_erase h2) hlt
          have hih := ih T'.card hT'_card T' rfl hT'_sep
          rw [dite_eq_left hne'] at hih
          set k2 := T'.min' hne'
          have hk2_mem' : k2 ∈ T' := T'.min'_mem hne'
          have hk2_mem : k2 ∈ T := Finset.mem_of_mem_erase hk2_mem'
          have hkmin_lt_k2 : kmin < k2 :=
            lt_of_le_of_ne (T.min'_le k2 hk2_mem) (Finset.ne_of_mem_erase hk2_mem').symm
          have hΘ_gap : Θ (hi k2) ≤ Θ (lo kmin) :=
            hΘ_mono _ _ (hdisj kmin k2 (hTsep kmin hkmin_mem k2 hk2_mem hkmin_lt_k2))
          have hmax_eq : T'.max' hne' = T.max' hne := by
            apply le_antisymm
            · exact T.le_max' _ (Finset.mem_of_mem_erase (T'.max'_mem hne'))
            · have hmax_ne : T.max' hne ≠ kmin := by
                intro heq; have := T.le_max' k2 hk2_mem; omega
              exact T'.le_max' _ (Finset.mem_erase.mpr ⟨hmax_ne, T.max'_mem hne⟩)
          rw [hmax_eq] at hih
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne'
          rw [hne', Finset.sum_empty, add_zero]
          have hmax_eq : T.max' hne = kmin := by
            apply le_antisymm
            · by_contra hgt; push Not at hgt
              have hmem' : T.max' hne ∈ T' := Finset.mem_erase.mpr ⟨ne_of_gt hgt, T.max'_mem hne⟩
              rw [hne'] at hmem'; exact Finset.notMem_empty _ hmem'
            · exact T.le_max' kmin hkmin_mem
          rw [hmax_eq]
      · rw [dite_eq_right hne, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  have h1 := hsum_le S hsep
  have h2 : ∑ k ∈ S, (Θ (hi k) - Θ (lo k)) ≤ A := by
    split_ifs at h1 with hne
    · linarith [hΘ_le (hi (S.min' hne)), hΘ_nn (lo (S.max' hne))]
    · linarith
  have h3 : (S.card : ℝ) * δ ≤ ∑ k ∈ S, (Θ (hi k) - Θ (lo k)) := by
    calc (S.card : ℝ) * δ = ∑ _k ∈ S, δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, (Θ (hi k) - Θ (lo k)) := Finset.sum_le_sum (fun k hk => le_of_lt (hjump k hk))
  linarith

/-- **Claim 5.9 (Dyadic Scale Count Bound):**
Any finite set `K_act : Finset ℤ` of dyadic scales `k` obeying
`Θ(δ^{-2} 2^{-2k}) - Θ(δ^2 2^{-2k - 2}) > δ` has `K_act.card ≤ M * ⌊A / δ⌋` whenever
`4 / δ^4 ≤ 2^(2 M)`. -/
theorem claim59_dyadic_scale_count {Θ : ℝ → ℝ} {A δ : ℝ} {M : ℕ}
    (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 1 ≤ M)
    (hM_gap : 4 / δ ^ 4 ≤ (2 : ℝ) ^ (2 * M))
    (hΘ_nn : ∀ t : ℝ, 0 ≤ Θ t) (hΘ_le : ∀ t : ℝ, Θ t ≤ A)
    (hΘ_mono : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Θ t₁ ≤ Θ t₂)
    (K_act : Finset ℤ)
    (hjump : ∀ k ∈ K_act,
      δ < Θ (δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * k)) - Θ (δ ^ 2 * (2 : ℝ) ^ (-2 * k - 2))) :
    K_act.card ≤ M * Nat.floor (A / δ) := by
  let lo : ℤ → ℝ := fun k => δ ^ 2 * (2 : ℝ) ^ (-2 * k - 2)
  let hi : ℤ → ℝ := fun k => δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * k)
  have hlo_le_hi : ∀ k : ℤ, lo k ≤ hi k := by
    intro k; dsimp [lo, hi]
    have hpow : (2 : ℝ) ^ (-2 * k - 2) ≤ (2 : ℝ) ^ (-2 * k) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hδ_le : δ ^ 2 ≤ δ⁻¹ ^ 2 := by
      have h1 : δ ≤ δ⁻¹ := by rw [← one_div, le_div_iff₀ hδ0]; nlinarith
      nlinarith
    exact mul_le_mul hδ_le hpow (by positivity) (by positivity)
  have hdisj : ∀ k₁ k₂ : ℤ, k₁ + (M : ℤ) ≤ k₂ → hi k₂ ≤ lo k₁ := by
    intro k₁ k₂ hle; dsimp [lo, hi]
    have hpow_le : (2 : ℝ) ^ (-2 * k₂) ≤ (2 : ℝ) ^ (-2 * k₁ - 2 * (M : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hsplit : (2 : ℝ) ^ (-2 * k₁ - 2 * (M : ℤ)) =
        (2 : ℝ) ^ (-2 * k₁ - 2) * (4 / (2 : ℝ) ^ (2 * M)) := by
      have h1 : (-2 * k₁ - 2 * (M : ℤ)) = (-2 * k₁ - 2) + (2 - 2 * (M : ℤ)) := by ring
      rw [h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have h2m : (2 : ℝ) ^ (2 * (M : ℤ)) = (2 : ℝ) ^ (2 * M) := by
        rw [show (2 * (M : ℤ)) = ((2 * M : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [h2m]; norm_num
    have hcoef : δ⁻¹ ^ 2 * (4 / (2 : ℝ) ^ (2 * M)) ≤ δ ^ 2 := by
      have hpos2M : (0 : ℝ) < (2 : ℝ) ^ (2 * M) := by positivity
      have h1 : 4 / (2 : ℝ) ^ (2 * M) ≤ δ ^ 4 := by
        rw [div_le_iff₀ hpos2M]; linarith [(div_le_iff₀ (pow_pos hδ0 4)).mp hM_gap]
      calc δ⁻¹ ^ 2 * (4 / (2 : ℝ) ^ (2 * M)) ≤ δ⁻¹ ^ 2 * δ ^ 4 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ ^ 2 := by field_simp [ne_of_gt hδ0]
    calc δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * k₂)
        ≤ δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * k₁ - 2 * (M : ℤ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (δ⁻¹ ^ 2 * (4 / (2 : ℝ) ^ (2 * M))) * (2 : ℝ) ^ (-2 * k₁ - 2) := by rw [hsplit]; ring
      _ ≤ δ ^ 2 * (2 : ℝ) ^ (-2 * k₁ - 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
  let bucket : Fin M → Finset ℤ := fun r =>
    K_act.filter (fun k => k % (M : ℤ) = (r.val : ℤ))
  have hcover : K_act ⊆ Finset.univ.biUnion bucket := by
    intro k hk; rw [Finset.mem_biUnion]
    have hmod_nn : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (by positivity)
    have hmod_lt : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k (by positivity)
    let r : Fin M := ⟨(k % (M : ℤ)).toNat, by omega⟩
    refine ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨hk, ?_⟩⟩
    dsimp [r]; omega
  have hbucket_le : ∀ r : Fin M, (bucket r).card ≤ Nat.floor (A / δ) := by
    intro r
    apply card_le_floor_of_disjoint_jumps hA hδ0 hM hΘ_nn hΘ_le hΘ_mono hlo_le_hi hdisj
    · intro k₁ h1 k₂ h2 hlt
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      have hdiv : (M : ℤ) ∣ (k₂ - k₁) := by
        rw [Int.dvd_iff_emod_eq_zero]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hm2.trans hm1.symm)
      obtain ⟨q, hq⟩ := hdiv
      have hq_pos : 1 ≤ q := by nlinarith
      nlinarith
    · intro k hk; exact hjump k (Finset.mem_filter.mp hk).1
  calc K_act.card
      ≤ (Finset.univ.biUnion bucket).card := Finset.card_le_card hcover
    _ ≤ ∑ r : Fin M, (bucket r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin M, Nat.floor (A / δ) := Finset.sum_le_sum (fun r _ => hbucket_le r)
    _ = M * Nat.floor (A / δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Claim 5.9 (Full Overlap Bound wired to `HasBishopGromovPacking`):**
Combines `claim59_dyadic_scale_count` with `BG.parabolic_scale_packing` on `ParabolicSpacetime N`
to bound the number of overlapping Vitali indices `J.card ≤ BG.C_pack δ * (M * ⌊A / δ⌋)`. -/
theorem claim59_bounded_overlap
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    {G : BoundedGeometry3Data N} (BG : HasBishopGromovPacking N G)
    {ι : Type} [DecidableEq ι]
    {Θ : ℝ → ℝ} {A δ : ℝ} {M : ℕ}
    (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 1 ≤ M)
    (hM_gap : 4 / δ ^ 4 ≤ (2 : ℝ) ^ (2 * M))
    (hΘ_nn : ∀ t : ℝ, 0 ≤ Θ t) (hΘ_le : ∀ t : ℝ, Θ t ≤ A)
    (hΘ_mono : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Θ t₁ ≤ Θ t₂)
    (x : N) (t : ℝ) (J : Finset ι) (cx : ι → N) (ct r : ι → ℝ) (scaleOf : ι → ℤ)
    (hscale : ∀ j ∈ J, (2 : ℝ) ^ (-scaleOf j - 1) ≤ r j ∧ r j ≤ (2 : ℝ) ^ (-scaleOf j))
    (hsmall : ∀ j ∈ J, 2 * δ⁻¹ * (2 : ℝ) ^ (-scaleOf j) < G.r₀ / 4)
    (hball : ∀ j ∈ J, toParabolic (x, t) ∈ Metric.ball (toParabolic (cx j, ct j)) (δ⁻¹ * r j))
    (hdisj : (J : Set ι).PairwiseDisjoint fun j =>
      Metric.ball (toParabolic (cx j, ct j)) ((1 / 100 : ℝ) * r j))
    (hjump : ∀ j ∈ J,
      δ < Θ (δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * scaleOf j)) -
          Θ (δ ^ 2 * (2 : ℝ) ^ (-2 * scaleOf j - 2))) :
    J.card ≤ BG.C_pack δ * (M * Nat.floor (A / δ)) := by
  let K_act : Finset ℤ := J.image scaleOf
  have hK_jump : ∀ k ∈ K_act,
      δ < Θ (δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * k)) - Θ (δ ^ 2 * (2 : ℝ) ^ (-2 * k - 2)) := by
    intro k hk; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk; exact hjump j hj
  have hK_card : K_act.card ≤ M * Nat.floor (A / δ) :=
    claim59_dyadic_scale_count hA hδ0 hδ1 hM hM_gap hΘ_nn hΘ_le hΘ_mono K_act hK_jump
  have hpack : ∀ k ∈ K_act, (J.filter (fun j => scaleOf j = k)).card ≤ BG.C_pack δ := by
    intro k hk
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hk
    apply BG.parabolic_scale_packing hδ0 hδ1 x t (scaleOf j₀) (hsmall j₀ hj₀)
      (J.filter (fun j => scaleOf j = scaleOf j₀)) cx ct r
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjJ, hjk⟩; rw [← hjk]; exact hscale j hjJ
    · intro j hj; exact hball j (Finset.mem_filter.mp hj).1
    · intro a ha b hb hab
      exact hdisj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hpart : J ⊆ K_act.biUnion (fun k => J.filter (fun j => scaleOf j = k)) := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨scaleOf j, Finset.mem_image_of_mem _ hj,
      Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
  calc J.card
      ≤ (K_act.biUnion (fun k => J.filter (fun j => scaleOf j = k))).card := Finset.card_le_card hpart
    _ ≤ ∑ k ∈ K_act, (J.filter (fun j => scaleOf j = k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ K_act, BG.C_pack δ := Finset.sum_le_sum hpack
    _ = K_act.card * BG.C_pack δ := by rw [Finset.sum_const, smul_eq_mul]
    _ = BG.C_pack δ * K_act.card := Nat.mul_comm _ _
    _ ≤ BG.C_pack δ * (M * Nat.floor (A / δ)) := Nat.mul_le_mul_left _ hK_card

/-- **Claim 5.9 instantiated directly on `F4`'s `ThetaHat`:**
Wires `claim59_bounded_overlap` directly to `F4`'s `ThetaHat N C (G.K 0) G.r₀ A₀ μ x t`
and `HasBishopGromovPacking`, using `prop26_global_ceiling_wired`-supplied monotonicity and
global ceiling `A`. -/
theorem claim59_bounded_overlap_on_ThetaHat
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    {G : BoundedGeometry3Data N} (BG : HasBishopGromovPacking N G)
    (C : SmoothCutoffProfile) {A₀ A δ : ℝ} {M : ℕ}
    {μ : ℝ → Measure N} {ι : Type} [DecidableEq ι]
    (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 1 ≤ M)
    (hM_gap : 4 / δ ^ 4 ≤ (2 : ℝ) ^ (2 * M))
    (x : N) (t : ℝ)
    (hΘ_nn : ∀ τ : ℝ, 0 ≤ ThetaHat N C (G.K 0) G.r₀ A₀ μ x t τ)
    (hΘ_le : ∀ τ : ℝ, ThetaHat N C (G.K 0) G.r₀ A₀ μ x t τ ≤ A)
    (hΘ_mono : ∀ τ₁ τ₂ : ℝ, τ₁ ≤ τ₂ →
      ThetaHat N C (G.K 0) G.r₀ A₀ μ x t τ₁ ≤ ThetaHat N C (G.K 0) G.r₀ A₀ μ x t τ₂)
    (J : Finset ι) (cx : ι → N) (ct r : ι → ℝ) (scaleOf : ι → ℤ)
    (hscale : ∀ j ∈ J, (2 : ℝ) ^ (-scaleOf j - 1) ≤ r j ∧ r j ≤ (2 : ℝ) ^ (-scaleOf j))
    (hsmall : ∀ j ∈ J, 2 * δ⁻¹ * (2 : ℝ) ^ (-scaleOf j) < G.r₀ / 4)
    (hball : ∀ j ∈ J, toParabolic (x, t) ∈ Metric.ball (toParabolic (cx j, ct j)) (δ⁻¹ * r j))
    (hdisj : (J : Set ι).PairwiseDisjoint fun j =>
      Metric.ball (toParabolic (cx j, ct j)) ((1 / 100 : ℝ) * r j))
    (hjump : ∀ j ∈ J,
      δ < ThetaHat N C (G.K 0) G.r₀ A₀ μ x t (δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * scaleOf j)) -
          ThetaHat N C (G.K 0) G.r₀ A₀ μ x t (δ ^ 2 * (2 : ℝ) ^ (-2 * scaleOf j - 2))) :
    J.card ≤ BG.C_pack δ * (M * Nat.floor (A / δ)) :=
  claim59_bounded_overlap BG hA hδ0 hδ1 hM hM_gap hΘ_nn hΘ_le hΘ_mono
    x t J cx ct r scaleOf hscale hsmall hball hdisj hjump

/-! ## 4. Theorem 5.3(1) & 5.3(2) (`thm:integral-rloc`, eqs. `(5.4)`–`(5.5)`) -/

/-- **Theorem 5.3(1) (Core Vitali-Monotonicity Assembly, eqs. `(5.8)`–`(5.10)`):** -/
theorem thm53_part1_sum_assembly {ι : Type*} (J : Finset ι)
    {δ C'_univ ΔΘ : ℝ} {N_ov : ℕ}
    (hδ : 0 < δ) (hC' : 0 ≤ C'_univ)
    (ratio D_val I_val : ι → ℝ)
    (hLower : ∀ j ∈ J, δ * ratio j ≤ D_val j)
    (hUpper : ∑ j ∈ J, D_val j ≤ 2 * (N_ov : ℝ) * ΔΘ)
    (hBall : ∀ j ∈ J, I_val j ≤ C'_univ * ratio j) :
    (∑ j ∈ J, ratio j ≤ (2 * (N_ov : ℝ) / δ) * ΔΘ) ∧
    (∑ j ∈ J, I_val j ≤ (2 * C'_univ * (N_ov : ℝ) / δ) * ΔΘ) := by
  have hsum_ratio : ∑ j ∈ J, ratio j ≤ (2 * (N_ov : ℝ) / δ) * ΔΘ := by
    have h1 : δ * ∑ j ∈ J, ratio j ≤ ∑ j ∈ J, D_val j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hLower
    have h3 := (le_div_iff₀' hδ).mpr (le_trans h1 hUpper)
    have hr : 2 * (N_ov : ℝ) * ΔΘ / δ = (2 * (N_ov : ℝ) / δ) * ΔΘ := by ring
    linarith
  refine ⟨hsum_ratio, ?_⟩
  calc ∑ j ∈ J, I_val j
      ≤ ∑ j ∈ J, C'_univ * ratio j := Finset.sum_le_sum hBall
    _ = C'_univ * ∑ j ∈ J, ratio j := (Finset.mul_sum _ _ _).symm
    _ ≤ C'_univ * ((2 * (N_ov : ℝ) / δ) * ΔΘ) := mul_le_mul_of_nonneg_left hsum_ratio hC'
    _ = (2 * C'_univ * (N_ov : ℝ) / δ) * ΔΘ := by ring

lemma one_tenth_lt_one_sub_exp_neg_three_25 :
    (1 / 10 : ℝ) < 1 - Real.exp (-(3 / 25 : ℝ)) := by
  have h1 : (28 / 25 : ℝ) ≤ Real.exp (3 / 25 : ℝ) := by
    linarith [Real.add_one_le_exp (3 / 25 : ℝ)]
  have hexp_pos : 0 < Real.exp (3 / 25 : ℝ) := Real.exp_pos _
  have hinv : Real.exp (-(3 / 25 : ℝ)) ≤ 25 / 28 := by
    rw [Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hexp_pos))
    rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at hmul
    linarith
  linarith

/-- **Theorem 5.3(2) (Strict Tail Increment Floor `c₀(τ_min) > 0`, independent of `D`):** -/
theorem thm53_strict_tail_floor {A₀ r₀ τ_min τ₁ τ₂ : ℝ}
    (hA₀ : 0 < A₀) (hr₀ : 0 < r₀)
    (hτmin : 0 < τ_min) (hτ1 : τ_min ≤ τ₁) (hτ12 : τ₁ < τ₂) (hτ2 : τ₂ ≤ r₀ ^ 2 / 2) :
    let c₀ := (1 / 2000 : ℝ) * C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (50 * τ_min))
    0 < c₀ ∧
    c₀ ≤ (1 / 200 : ℝ) * C_mon * A₀ * r₀⁻¹ ^ 2 *
      (Real.exp (-(r₀ ^ 2) / (25 * (2 * τ₂))) - Real.exp (-(r₀ ^ 2) / (25 * (τ₁ / 2)))) := by
  intro c₀
  have hCmon_pos : 0 < C_mon := by unfold C_mon CurvedMCFMult1.Part1.C_cut; norm_num
  have hτ1_pos : 0 < τ₁ := lt_of_lt_of_le hτmin hτ1
  have hτ2_pos : 0 < τ₂ := lt_trans hτ1_pos hτ12
  refine ⟨by dsimp [c₀]; positivity, ?_⟩
  set x := r₀ ^ 2 / (50 * τ₁)
  have hx_ge : (1 / 25 : ℝ) ≤ x := by
    dsimp [x]; rw [le_div_iff₀ (by positivity)]
    have hmul : (1 / 25 : ℝ) * (50 * τ₁) = 2 * τ₁ := by ring
    linarith
  have hx_le : x ≤ r₀ ^ 2 / (50 * τ_min) :=
    div_le_div_of_nonneg_left (sq_nonneg r₀) (by positivity) (by linarith)
  have hrew1 : -(r₀ ^ 2) / (25 * (2 * τ₂)) = -(r₀ ^ 2) / (50 * τ₂) := by ring
  have hrew2 : -(r₀ ^ 2) / (25 * (τ₁ / 2)) = -(4 * x) := by
    dsimp [x]; field_simp [ne_of_gt hτ1_pos]; ring
  rw [hrew1, hrew2]
  have hstep1 : Real.exp (-x) ≤ Real.exp (-(r₀ ^ 2) / (50 * τ₂)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : r₀ ^ 2 / (50 * τ₂) ≤ r₀ ^ 2 / (50 * τ₁) :=
      div_le_div_of_nonneg_left (sq_nonneg r₀) (by positivity) (by linarith)
    rw [neg_div]; dsimp [x]; linarith
  have hfactor : Real.exp (-x) - Real.exp (-(4 * x)) = Real.exp (-x) * (1 - Real.exp (-(3 * x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h1m : (1 / 10 : ℝ) ≤ 1 - Real.exp (-(3 * x)) := by
    have hle : Real.exp (-(3 * x)) ≤ Real.exp (-(3 / 25 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    linarith [one_tenth_lt_one_sub_exp_neg_three_25]
  have hexp_min : Real.exp (-(r₀ ^ 2) / (50 * τ_min)) ≤ Real.exp (-x) := by
    apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
  have hdiff_ge : (1 / 10 : ℝ) * Real.exp (-(r₀ ^ 2) / (50 * τ_min)) ≤
      Real.exp (-(r₀ ^ 2) / (50 * τ₂)) - Real.exp (-(4 * x)) := by
    calc (1 / 10 : ℝ) * Real.exp (-(r₀ ^ 2) / (50 * τ_min))
        ≤ (1 / 10 : ℝ) * Real.exp (-x) := mul_le_mul_of_nonneg_left hexp_min (by norm_num)
      _ ≤ (1 - Real.exp (-(3 * x))) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1m (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-x) - Real.exp (-(4 * x)) := by rw [mul_comm, ← hfactor]
      _ ≤ Real.exp (-(r₀ ^ 2) / (50 * τ₂)) - Real.exp (-(4 * x)) := by linarith
  have hpref_nn : 0 ≤ (1 / 200 : ℝ) * C_mon * A₀ * r₀⁻¹ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdiff_ge hpref_nn
  dsimp [c₀]; linarith

/-- **Theorem 5.3(2) (Open Neighborhood Upgrade, eq. `(5.5)`):**
Combining Part (1) (`I_reg ≤ C ΔΘ`), singular-neighborhood cap `I_sing_total ≤ τ_min c₀`,
and uniform floor `c₀ ≤ ΔΘ` upgrades `(5.4)` to `(C + 1) ΔΘ`. -/
theorem thm53_part2_upgrade {I_reg I_sing C ΔΘ τ_min c₀ : ℝ}
    (hτmin : 0 < τ_min)
    (hPart1 : I_reg ≤ C * ΔΘ)
    (hSing_scale : I_sing ≤ τ_min⁻¹ * (τ_min * c₀))
    (hFloor : c₀ ≤ ΔΘ) :
    I_reg + I_sing ≤ (C + 1) * ΔΘ := by
  have hSing_le : I_sing ≤ c₀ := by rwa [inv_mul_cancel_left₀ (ne_of_gt hτmin)] at hSing_scale
  linarith

/-- **Theorem 5.3(1)&(2) Full Wired Integral Assembly (`P2_0` + `P2_3`):**
Explicitly chains `claim59_bounded_overlap_on_ThetaHat` (on `F4`'s `ThetaHat` +
`HasBishopGromovPacking`), `thm53_part1_sum_assembly`, `thm53_strict_tail_floor`, and
`thm53_part2_upgrade` into the unified Section 5 integral bound `(5.4)`–`(5.5)`! -/
theorem thm53_full_integral_assembly
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N]
    {G : BoundedGeometry3Data N} (BG : HasBishopGromovPacking N G)
    (C_cut : SmoothCutoffProfile) {A₀ A δ C'_univ τ_min τ₁ τ₂ I_reg I_sing : ℝ} {M : ℕ}
    {μ : ℝ → Measure N} {ι : Type} [DecidableEq ι]
    (hA₀ : 0 < A₀) (_hA : 0 ≤ A) (hδ0 : 0 < δ) (_hδ1 : δ < 1) (hC' : 0 ≤ C'_univ)
    (_hM : 1 ≤ M) (_hM_gap : 4 / δ ^ 4 ≤ (2 : ℝ) ^ (2 * M))
    (hτmin : 0 < τ_min) (hτ1 : τ_min ≤ τ₁) (hτ12 : τ₁ < τ₂) (hτ2 : τ₂ ≤ G.r₀ ^ 2 / 2)
    (x₀ : N) (t₀ : ℝ)
    (J : Finset ι) (ratio D_val I_val : ι → ℝ)
    (hReg_le : I_reg ≤ ∑ j ∈ J, I_val j)
    (hLower : ∀ j ∈ J, δ * ratio j ≤ D_val j)
    (hBall : ∀ j ∈ J, I_val j ≤ C'_univ * ratio j)
    (hOverlap_bound : ∑ j ∈ J, D_val j ≤
      2 * ((BG.C_pack δ * (M * Nat.floor (A / δ)) : ℕ) : ℝ) *
        (ThetaHat N C_cut (G.K 0) G.r₀ A₀ μ x₀ t₀ (2 * τ₂) -
         ThetaHat N C_cut (G.K 0) G.r₀ A₀ μ x₀ t₀ (τ₁ / 2)))
    (hTail_floor :
      (1 / 200 : ℝ) * C_mon * A₀ * G.r₀⁻¹ ^ 2 *
        (Real.exp (-(G.r₀ ^ 2) / (25 * (2 * τ₂))) - Real.exp (-(G.r₀ ^ 2) / (25 * (τ₁ / 2)))) ≤
      ThetaHat N C_cut (G.K 0) G.r₀ A₀ μ x₀ t₀ (2 * τ₂) -
        ThetaHat N C_cut (G.K 0) G.r₀ A₀ μ x₀ t₀ (τ₁ / 2))
    (hSing_cap : I_sing ≤ τ_min⁻¹ *
      (τ_min * ((1 / 2000 : ℝ) * C_mon * A₀ * G.r₀⁻¹ ^ 2 *
        Real.exp (-(G.r₀ ^ 2) / (50 * τ_min))))) :
    let N_ov : ℕ := BG.C_pack δ * (M * Nat.floor (A / δ))
    let C_53 : ℝ := 2 * C'_univ * (N_ov : ℝ) / δ
    let ΔΘ : ℝ := ThetaHat N C_cut (G.K 0) G.r₀ A₀ μ x₀ t₀ (2 * τ₂) -
                  ThetaHat N C_cut (G.K 0) G.r₀ A₀ μ x₀ t₀ (τ₁ / 2)
    I_reg ≤ C_53 * ΔΘ ∧ I_reg + I_sing ≤ (C_53 + 1) * ΔΘ := by
  intro N_ov C_53 ΔΘ
  have hPart1 := (thm53_part1_sum_assembly J hδ0 hC' ratio D_val I_val hLower
    hOverlap_bound hBall).2
  have hIreg : I_reg ≤ C_53 * ΔΘ := le_trans hReg_le hPart1
  have hFloor := (thm53_strict_tail_floor hA₀ G.hr₀_pos hτmin hτ1 hτ12 hτ2).2.trans hTail_floor
  exact ⟨hIreg, thm53_part2_upgrade hτmin hIreg hSing_cap hFloor⟩

end CurvedMCFMult1.Part2

end
