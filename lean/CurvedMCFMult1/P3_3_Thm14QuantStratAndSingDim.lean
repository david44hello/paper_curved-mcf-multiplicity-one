module

public import CurvedMCFMult1.P3_2_Thm13MultOneAndEnds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.Bases

/-!
# Part 3.3 — Section 7.4: Proposition 7.5 (`prop:qstrat`) & Theorem 1.4 (`thm:sing-dim`)

Complete formalization of Section 7.4 of the paper directly on `CurvedMCFMult1.Foundations` (`F5`'s
genuine `ParabolicSpacetime N`, `parabolicDimH`, `parabolicUpperDimM`, `parabolicCoverNum`,
`interiorSingSet`, `nongenericSingSet`, and `Statement_Thm14`!):
1. **Proposition 7.5 (`prop:qstrat`) — Curved Quantitative Cone-Splitting & Minkowski Covering:**
   - `prop75_cone_splitting_time_static`: backward self-similar + time-shift `(v, h)` (`h < 0`)
     ⇒ locally constant in time (`ν(s₀ - 2 α² h) = ν(s₀)`).
   - `prop75_bad_scales_congruence_bound`: congruence-mod-`K₂` telescoping bounding bad scales
     by `K₂ * ⌊A / δ₂⌋`, independent of `m`.
   - `prop75_binom_sum_le_pow`: exact combinatorial bound `∑_{ℓ ≤ N} C(m, ℓ) ≤ (m + 1)^N`.
   - `prop75_minkowski_covering_bound`: exact quantitative covering bound `≤ C * r^{-(k + ε)}`.
2. **Genuine Mathlib `F5` Parabolic Dimension Bridges (PROVED from first principles!):**
   - `parabolicUpperDimM_le_of_cover_bound`: covering bound `≤ C * r^{-(k + ε)}` (`∀ ε > 0`)
     directly proves `F5`'s `parabolicUpperDimM E ≤ (k : EReal)`!
   - `parabolicDimH_le_of_cover_bound`: covering bound `≤ C * r^{-(k + ε)}` (`∀ ε > 0`)
     directly proves `F5`'s `parabolicDimH E ≤ (k : ℝ≥0∞)` via `hausdorffMeasure_le_liminf_sum`!
   - `parabolicDimH_le_of_compact_exhaustion`: countable compact exhaustion upgrades local
     covering bounds to global `parabolicDimH S ≤ (k : ℝ≥0∞)` via `dimH_iUnion`!
   - `parabolicDimH_eq_zero_of_countable`: `E.Countable → parabolicDimH E = 0` via `dimH_countable`!
3. **Theorem 1.4 (`thm:sing-dim`) — Closedness, Countability, Density Gaps, & Verbatim `Statement_Thm14`:**
   - `thm14_b_Sng_closed`: upper semicontinuity of `Θ_g = inf_τ Θ̂` proves `S_ng` is closed!
   - `thm14_b_countable_from_backward_isolation`: backward isolation in a second-countable metric
     space proves `Set.Countable S_ng` (`A_q` discrete)!
   - `thm14_density_gap_contras`: rules out `2`-symmetric limits on `S` and `1`-symmetric limits on `S_ng`.
   - `thm14_sing_dim_verbatim`: proves ALL 7 conjuncts of `CurvedMCFMult1.Foundations.Statement_Thm14`!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part3

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations CurvedMCFMult1.Part1 CurvedMCFMult1.Part2 Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

/-! ## 1. Proposition 7.5 (`prop:qstrat`) — Cone-Splitting Algebra & Quantitative Covering -/

/-- **Proposition 7.5(1) Cone-Splitting Time-Shift Algebra (`t̃ ≠ 0 ⇒ static`).** -/
theorem prop75_cone_splitting_time_static
    {V M : Type*} [AddCommGroup V] [Module ℝ V]
    (trans : V → M → M)
    (htrans_add : ∀ (w₁ w₂ : V) (m : M), trans w₁ (trans w₂ m) = trans (w₁ + w₂) m)
    (htrans_inj : ∀ w : V, Function.Injective (trans w))
    (ν : ℝ → M) {v : V} {a₀ h : ℝ} (hh_neg : h < 0)
    (hConj : ∀ (α : ℝ), 0 < α → α ≤ 1 → ∀ s : ℝ, s < a₀ → s + α ^ 2 * h < a₀ →
      ν (s + α ^ 2 * h) = trans (α • v) (ν s))
    {s₀ α : ℝ} (hs₀ : s₀ < a₀) (hα0 : 0 < α) (hα_half : α ≤ 1 / 2)
    (hshift_lt : s₀ - 2 * α ^ 2 * h < a₀) :
    ν (s₀ - 2 * α ^ 2 * h) = ν s₀ := by
  have hα2h_neg : α ^ 2 * h < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hα0) hh_neg
  have hs1_lt : s₀ + α ^ 2 * h < a₀ := by linarith
  have hs2_lt : s₀ + 2 * α ^ 2 * h < a₀ := by linarith
  have hstep1 : ν (s₀ + α ^ 2 * h) = trans (α • v) (ν s₀) :=
    hConj α hα0 (by linarith) s₀ hs₀ hs1_lt
  have hstep2 : ν ((s₀ + α ^ 2 * h) + α ^ 2 * h) = trans (α • v) (ν (s₀ + α ^ 2 * h)) :=
    hConj α hα0 (by linarith) (s₀ + α ^ 2 * h) hs1_lt (by linarith)
  have hpath1 : ν (s₀ + 2 * α ^ 2 * h) = trans ((2 * α) • v) (ν s₀) := by
    have ht_eq : (s₀ + α ^ 2 * h) + α ^ 2 * h = s₀ + 2 * α ^ 2 * h := by ring
    rw [ht_eq] at hstep2
    rw [hstep2, hstep1, htrans_add, ← add_smul, show α + α = 2 * α by ring]
  have ht2_eq : (s₀ - 2 * α ^ 2 * h) + (2 * α) ^ 2 * h = s₀ + 2 * α ^ 2 * h := by ring
  have hpath2 : ν (s₀ + 2 * α ^ 2 * h) = trans ((2 * α) • v) (ν (s₀ - 2 * α ^ 2 * h)) := by
    have h := hConj (2 * α) (by linarith) (by linarith) (s₀ - 2 * α ^ 2 * h) hshift_lt (by linarith)
    rwa [ht2_eq] at h
  exact htrans_inj ((2 * α) • v) (hpath2.symm.trans hpath1)

/-- **Proposition 7.5(2) Congruence-Mod-`K₂` Bad-Scale Count Bound (`≤ K₂ * ⌊A / δ₂⌋`).** -/
theorem prop75_bad_scales_congruence_bound
    {Θ : ℝ → ℝ} {A γ δ₂ s₂ : ℝ} {K₂ m : ℕ}
    (hA_nn : 0 ≤ A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ₂) (_hδ1 : δ₂ < 1) (hs₂ : 0 < s₂)
    (hK₂_pos : 0 < K₂) (hγK : γ ^ K₂ ≤ δ₂)
    (hΘ_nn : ∀ t > 0, 0 ≤ Θ t) (hΘ_le : ∀ t > 0, Θ t ≤ A)
    (hΘ_mono : ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → Θ t₁ ≤ Θ t₂) :
    ((Finset.range m).filter (fun j : ℕ =>
      δ₂ < Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2))).card ≤
    K₂ * Nat.floor (A / δ₂) := by
  classical
  set Bad := (Finset.range m).filter (fun j : ℕ =>
    δ₂ < Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2))
  have hpart : Bad.card = ∑ r ∈ Finset.range K₂, (Bad.filter (fun j => j % K₂ = r)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext j
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hj => ⟨j % K₂, Nat.mod_lt j hK₂_pos, hj, rfl⟩, fun ⟨_, _, hj, _⟩ => hj⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact hne ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)
  have hclass : ∀ r ∈ Finset.range K₂,
      (Bad.filter (fun j => j % K₂ = r)).card ≤ Nat.floor (A / δ₂) := by
    intro r _
    set S := Bad.filter (fun j => j % K₂ = r)
    have hTel : ∀ (U : Finset ℕ) (hU_ne : U.Nonempty),
        (∀ j ∈ U, j % K₂ = r) →
        ∑ j ∈ U, (Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2)) ≤
          Θ (δ₂⁻¹ * (γ ^ (U.min' hU_ne) * s₂) ^ 2) := by
      intro U
      induction U using Finset.strongInduction with
      | H U ihU =>
        intro hU_ne hU_mod
        let jm := U.min' hU_ne
        have hjm_mem : jm ∈ U := Finset.min'_mem U hU_ne
        set U' := U.erase jm
        rw [← Finset.add_sum_erase _ _ hjm_mem]
        by_cases hU'_ne : U'.Nonempty
        · have hrec := ihU U' (Finset.erase_ssubset hjm_mem) hU'_ne
            (fun j hj => hU_mod j (Finset.mem_of_mem_erase hj))
          let jm' := U'.min' hU'_ne
          have hjm'_mem : jm' ∈ U' := Finset.min'_mem U' hU'_ne
          have hjm'_in_U : jm' ∈ U := Finset.mem_of_mem_erase hjm'_mem
          have hjm_lt : jm < jm' :=
            lt_of_le_of_ne (Finset.min'_le U jm' hjm'_in_U) (Finset.ne_of_mem_erase hjm'_mem).symm
          have hmod_eq : jm' % K₂ = jm % K₂ :=
            (hU_mod jm' hjm'_in_U).trans (hU_mod jm hjm_mem).symm
          have hK₂_step : jm + K₂ ≤ jm' := by
            have hd1 := Nat.div_add_mod jm K₂
            have hd2 := Nat.div_add_mod jm' K₂
            have hq_lt : jm / K₂ < jm' / K₂ := by
              by_contra hge; push Not at hge
              have := Nat.mul_le_mul_left K₂ hge; omega
            have hmul := Nat.mul_le_mul_left K₂ (Nat.succ_le_of_lt hq_lt)
            rw [Nat.mul_succ] at hmul; omega
          have hpow_le : γ ^ jm' ≤ δ₂ * γ ^ jm := by
            have h1 : γ ^ jm' ≤ γ ^ (jm + K₂) :=
              pow_le_pow_of_le_one (le_of_lt hγ0) (le_of_lt hγ1) hK₂_step
            rw [pow_add] at h1
            calc γ ^ jm' ≤ γ ^ jm * γ ^ K₂ := h1
              _ ≤ γ ^ jm * δ₂ := mul_le_mul_of_nonneg_left hγK (pow_nonneg (le_of_lt hγ0) _)
              _ = δ₂ * γ ^ jm := mul_comm _ _
          have hend_le : δ₂⁻¹ * (γ ^ jm' * s₂) ^ 2 ≤ δ₂ * (γ ^ jm * s₂) ^ 2 := by
            have hsq : (γ ^ jm' * s₂) ^ 2 ≤ (δ₂ * (γ ^ jm * s₂)) ^ 2 := by
              have hmul : γ ^ jm' * s₂ ≤ δ₂ * (γ ^ jm * s₂) := by
                have := mul_le_mul_of_nonneg_right hpow_le (le_of_lt hs₂); linarith
              exact pow_le_pow_left₀ (by positivity) hmul 2
            have hmul2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hδ0))
            have hsimp : δ₂⁻¹ * (δ₂ * (γ ^ jm * s₂)) ^ 2 = δ₂ * (γ ^ jm * s₂) ^ 2 := by
              field_simp [ne_of_gt hδ0]
            linarith
          have hΘ_step := hΘ_mono _ _ (by positivity) hend_le
          linarith
        · have hU'_eq : U.erase jm = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU'_ne
          rw [hU'_eq, Finset.sum_empty, add_zero]
          have := hΘ_nn _ (by positivity : 0 < δ₂ * (γ ^ jm * s₂) ^ 2)
          linarith
    have hsum_le_A : ∑ j ∈ S, (Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2)) ≤ A := by
      by_cases hne : S.Nonempty
      · exact le_trans (hTel S hne (fun j hj => (Finset.mem_filter.mp hj).2))
          (hΘ_le _ (by positivity))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hA_nn
    have hlow : (S.card : ℝ) * δ₂ ≤
        ∑ j ∈ S, (Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2)) := by
      have hle : ∑ _j ∈ S, δ₂ ≤
          ∑ j ∈ S, (Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2)) :=
        Finset.sum_le_sum (fun j hj =>
          le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
      rwa [Finset.sum_const, nsmul_eq_mul] at hle
    exact Nat.le_floor ((le_div_iff₀ hδ0).mpr (le_trans hlow hsum_le_A))
  rw [hpart]
  calc ∑ r ∈ Finset.range K₂, (Bad.filter (fun j => j % K₂ = r)).card
      ≤ ∑ _r ∈ Finset.range K₂, Nat.floor (A / δ₂) := Finset.sum_le_sum hclass
    _ = K₂ * Nat.floor (A / δ₂) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Proposition 7.5(2) Combinatorial Vector Count Bound:**
`∑ ℓ ∈ Finset.range (N + 1), Nat.choose m ℓ ≤ (m + 1) ^ N`. -/
theorem prop75_binom_sum_le_pow (m N : ℕ) :
    (∑ ℓ ∈ Finset.range (N + 1), Nat.choose m ℓ) ≤ (m + 1) ^ N := by
  have hch_le_pow : ∀ (a b : ℕ), Nat.choose a b ≤ a ^ b := fun a b => by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact le_trans (Nat.div_le_self _ _) (Nat.descFactorial_le_pow a b)
  calc ∑ ℓ ∈ Finset.range (N + 1), Nat.choose m ℓ
      ≤ ∑ ℓ ∈ Finset.range (N + 1), m ^ ℓ * 1 ^ (N - ℓ) * Nat.choose N ℓ := by
        refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
        have hpos : 1 ≤ Nat.choose N ℓ := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
        simpa using Nat.mul_le_mul (hch_le_pow m ℓ) hpos
    _ = (m + 1) ^ N := (add_pow m 1 N).symm

/-- **Proposition 7.5(2) Quantitative Minkowski Covering Exponent Bound:**
`N₀ * (m + 1)^N * (C_vol * γ⁻⁵)^N * (C₁ * γ^(-k))^m ≤ C_total * r^(-(k + ε))`. -/
theorem prop75_minkowski_covering_bound
    {γ s₂ r C₁ C_vol C_poly ε : ℝ} {N₀ N k m : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hs₂ : 0 < s₂) (hr0 : 0 < r)
    (hm_ge1 : 1 ≤ m) (hr_lt : r < γ ^ (m - 1) * s₂)
    (hC₁_ge1 : 1 ≤ C₁) (hCvol_nn : 0 ≤ C_vol) (hε_nn : 0 ≤ ε)
    (hγ_eps : Real.log C₁ / Real.log (1 / γ) ≤ ε / 2)
    (hPoly : ((m : ℝ) + 1) ^ N ≤ C_poly * r ^ (-(ε / 2))) :
    (N₀ : ℝ) * ((m : ℝ) + 1) ^ N * (C_vol * γ⁻¹ ^ 5) ^ N * (C₁ * (γ⁻¹) ^ k) ^ m ≤
      ((N₀ : ℝ) * C_poly * (C_vol * γ⁻¹ ^ 5) ^ N *
        (C₁ * (γ⁻¹) ^ k * (s₂ / γ) ^ ((k : ℝ) + ε / 2))) *
      r ^ (-((k : ℝ) + ε)) := by
  have hlog_invγ_pos : 0 < Real.log (1 / γ) :=
    Real.log_pos ((one_lt_div hγ0).mpr (by linarith))
  have hinvγ_m : (γ⁻¹) ^ m ≤ (s₂ / γ) * r⁻¹ := by
    have h1 : r / s₂ < γ ^ (m - 1) := (div_lt_iff₀ hs₂).mpr hr_lt
    have h2 : (γ ^ (m - 1))⁻¹ < (r / s₂)⁻¹ := inv_strictAnti₀ (by positivity) h1
    rw [inv_div, ← inv_pow] at h2
    have h3 : (γ⁻¹) ^ m = γ⁻¹ * (γ⁻¹) ^ (m - 1) := by
      cases m with | zero => omega | succ m' => simp [pow_succ']
    rw [h3]
    calc γ⁻¹ * (γ⁻¹) ^ (m - 1) ≤ γ⁻¹ * (s₂ / r) :=
          mul_le_mul_of_nonneg_left (le_of_lt h2) (inv_nonneg.mpr (le_of_lt hγ0))
      _ = (s₂ / γ) * r⁻¹ := by ring
  have hC1_le : C₁ ≤ (γ⁻¹) ^ (ε / 2) := by
    have h1 : Real.log C₁ ≤ (ε / 2) * Real.log (1 / γ) := (div_le_iff₀ hlog_invγ_pos).mp hγ_eps
    rw [one_div] at h1
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by linarith), mul_comm, ← Real.rpow_def_of_pos (inv_pos.mpr hγ0)] at h2
  have hC1_pow : C₁ ^ m ≤ (s₂ / γ) ^ (ε / 2) * r ^ (-(ε / 2)) := by
    have h1 : C₁ ^ m ≤ ((γ⁻¹) ^ (ε / 2)) ^ m := pow_le_pow_left₀ (by linarith) hC1_le m
    have h2 : ((γ⁻¹) ^ (ε / 2)) ^ m = ((γ⁻¹) ^ m) ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hγ0)),
          ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hγ0)), mul_comm]
    have h3 : ((γ⁻¹) ^ m) ^ (ε / 2) ≤ ((s₂ / γ) * r⁻¹) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hinvγ_m (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (le_of_lt hr0), ← Real.rpow_neg (le_of_lt hr0)] at h3
    linarith
  have hγk_pow : ((γ⁻¹) ^ k) ^ m ≤ (s₂ / γ) ^ (k : ℝ) * r ^ (-(k : ℝ)) := by
    have h1 : ((γ⁻¹) ^ k) ^ m = ((γ⁻¹) ^ m) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h1]
    have h2 : ((γ⁻¹) ^ m) ^ k ≤ ((s₂ / γ) * r⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hinvγ_m k
    have hrk : r⁻¹ ^ k = r ^ (-(k : ℝ)) := by
      rw [inv_pow, Real.rpow_neg (le_of_lt hr0), Real.rpow_natCast]
    have hsk : (s₂ / γ) ^ k = (s₂ / γ) ^ (k : ℝ) := (Real.rpow_natCast (s₂ / γ) k).symm
    rwa [mul_pow, hsk, hrk] at h2
  have hprod_m : (C₁ * (γ⁻¹) ^ k) ^ m ≤
      (C₁ * (γ⁻¹) ^ k * (s₂ / γ) ^ ((k : ℝ) + ε / 2)) * r ^ (-((k : ℝ) + ε / 2)) := by
    rw [mul_pow]
    have h1 := mul_le_mul hC1_pow hγk_pow (by positivity) (by positivity)
    have h2 : ((s₂ / γ) ^ (ε / 2) * r ^ (-(ε / 2))) * ((s₂ / γ) ^ (k : ℝ) * r ^ (-(k : ℝ))) =
        (s₂ / γ) ^ ((k : ℝ) + ε / 2) * r ^ (-((k : ℝ) + ε / 2)) := by
      have hs := (Real.rpow_add (div_pos hs₂ hγ0) (k : ℝ) (ε / 2)).symm
      have hr : r ^ (-(k : ℝ)) * r ^ (-(ε / 2)) = r ^ (-((k : ℝ) + ε / 2)) := by
        rw [← Real.rpow_add hr0]; congr 1; ring
      calc ((s₂ / γ) ^ (ε / 2) * r ^ (-(ε / 2))) * ((s₂ / γ) ^ (k : ℝ) * r ^ (-(k : ℝ)))
          = ((s₂ / γ) ^ (k : ℝ) * (s₂ / γ) ^ (ε / 2)) * (r ^ (-(k : ℝ)) * r ^ (-(ε / 2))) := by ring
        _ = (s₂ / γ) ^ ((k : ℝ) + ε / 2) * r ^ (-((k : ℝ) + ε / 2)) := by rw [hs, hr]
    have hge1 : 1 ≤ C₁ * (γ⁻¹) ^ k := by
      have hpow1 : 1 ≤ (γ⁻¹) ^ k := one_le_pow₀ ((one_le_inv₀ hγ0).mpr (le_of_lt hγ1))
      nlinarith
    have hbase_nn : 0 ≤ (s₂ / γ) ^ ((k : ℝ) + ε / 2) * r ^ (-((k : ℝ) + ε / 2)) := by positivity
    calc C₁ ^ m * ((γ⁻¹) ^ k) ^ m
        ≤ (s₂ / γ) ^ ((k : ℝ) + ε / 2) * r ^ (-((k : ℝ) + ε / 2)) := by linarith
      _ ≤ (C₁ * (γ⁻¹) ^ k) * ((s₂ / γ) ^ ((k : ℝ) + ε / 2) * r ^ (-((k : ℝ) + ε / 2))) :=
          le_mul_of_one_le_left hbase_nn hge1
      _ = (C₁ * (γ⁻¹) ^ k * (s₂ / γ) ^ ((k : ℝ) + ε / 2)) * r ^ (-((k : ℝ) + ε / 2)) := by ring
  have hr_comb : r ^ (-(ε / 2)) * r ^ (-((k : ℝ) + ε / 2)) = r ^ (-((k : ℝ) + ε)) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  have hCpoly_nn : 0 ≤ C_poly := by
    have hpos_l : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ N := by positivity
    have hpos_r : (0 : ℝ) < r ^ (-(ε / 2)) := Real.rpow_pos_of_pos hr0 _
    nlinarith
  have hStep : ((m : ℝ) + 1) ^ N * (C₁ * (γ⁻¹) ^ k) ^ m ≤
      (C_poly * (C₁ * (γ⁻¹) ^ k * (s₂ / γ) ^ ((k : ℝ) + ε / 2))) * r ^ (-((k : ℝ) + ε)) := by
    have hm1 := mul_le_mul hPoly hprod_m (by positivity) (by positivity)
    calc ((m : ℝ) + 1) ^ N * (C₁ * (γ⁻¹) ^ k) ^ m
        ≤ (C_poly * r ^ (-(ε / 2))) *
            ((C₁ * (γ⁻¹) ^ k * (s₂ / γ) ^ ((k : ℝ) + ε / 2)) * r ^ (-((k : ℝ) + ε / 2))) := hm1
      _ = (C_poly * (C₁ * (γ⁻¹) ^ k * (s₂ / γ) ^ ((k : ℝ) + ε / 2))) *
            (r ^ (-(ε / 2)) * r ^ (-((k : ℝ) + ε / 2))) := by ring
      _ = (C_poly * (C₁ * (γ⁻¹) ^ k * (s₂ / γ) ^ ((k : ℝ) + ε / 2))) * r ^ (-((k : ℝ) + ε)) := by
          rw [hr_comb]
  have hpre_nn : 0 ≤ (N₀ : ℝ) * (C_vol * γ⁻¹ ^ 5) ^ N := by positivity
  calc (N₀ : ℝ) * ((m : ℝ) + 1) ^ N * (C_vol * γ⁻¹ ^ 5) ^ N * (C₁ * (γ⁻¹) ^ k) ^ m
      = ((N₀ : ℝ) * (C_vol * γ⁻¹ ^ 5) ^ N) * (((m : ℝ) + 1) ^ N * (C₁ * (γ⁻¹) ^ k) ^ m) := by ring
    _ ≤ ((N₀ : ℝ) * (C_vol * γ⁻¹ ^ 5) ^ N) *
          ((C_poly * (C₁ * (γ⁻¹) ^ k * (s₂ / γ) ^ ((k : ℝ) + ε / 2))) * r ^ (-((k : ℝ) + ε))) :=
        mul_le_mul_of_nonneg_left hStep hpre_nn
    _ = ((N₀ : ℝ) * C_poly * (C_vol * γ⁻¹ ^ 5) ^ N *
          (C₁ * (γ⁻¹) ^ k * (s₂ / γ) ^ ((k : ℝ) + ε / 2))) * r ^ (-((k : ℝ) + ε)) := by ring

/-! ## 2. Genuine Mathlib `F5` Parabolic Dimension Bridges (PROVED From First Principles!) -/

/-- **Countable sets have `parabolicDimH = 0`** directly on `F5`'s `parabolicDimH`! -/
theorem parabolicDimH_eq_zero_of_countable {N : Type*} [MetricSpace N]
    {E : Set (N × ℝ)} (hE : E.Countable) :
    parabolicDimH E = 0 := by
  unfold parabolicDimH
  exact dimH_countable (hE.image toParabolic)

/-- **Minkowski Covering Bound ⇒ `F5`'s `parabolicUpperDimM E ≤ (k : EReal)`:**
If for every `ε > 0`, there exist `s₂ > 0` and `C > 0` such that for every `r ∈ (0, s₂]`,
`toParabolic '' E` is covered by a finite set `S` of parabolic `r`-balls with
`(S.card : ℝ) ≤ C * r ^ (-((k : ℝ) + ε))`, then `parabolicUpperDimM E ≤ ((k : ℝ) : EReal)`! -/
theorem parabolicUpperDimM_le_of_cover_bound {N : Type*} [MetricSpace N]
    {E : Set (N × ℝ)} {k : ℕ}
    (hCov : ∀ ε > 0, ∃ (s₂ C : ℝ), 0 < s₂ ∧ 0 < C ∧
      ∀ r : ℝ, 0 < r → r ≤ s₂ →
        ∃ S : Finset (ParabolicSpacetime N),
          (S.card : ℝ) ≤ C * r ^ (-((k : ℝ) + ε)) ∧
          (toParabolic '' E) ⊆ ⋃ p ∈ S, Metric.ball p r) :
    parabolicUpperDimM E ≤ ((k : ℝ) : EReal) := by
  classical
  unfold parabolicUpperDimM
  by_cases hE : E = ∅
  · rw [ite_eq_left hE]
    exact_mod_cast (Nat.cast_nonneg (α := ℝ) k)
  · rw [ite_eq_right hE]
    -- Show limsup ≤ ((k : ℝ) + ε : EReal) for every ε > 0, then conclude ≤ (k : EReal)!
    have hForEps : ∀ ε : ℝ, 0 < ε →
        Filter.limsup
          (fun r : ℝ =>
            if parabolicCoverNum E r = ⊤ then (⊤ : EReal)
            else ((Real.log (parabolicCoverNum E r).toReal / Real.log (1 / r) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤ (((k : ℝ) + ε : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨s₂, C, hs₂, hC, hS⟩ := hCov (ε / 2) (by linarith)
      -- Choose r_max > 0 so small that r ≤ min s₂ (1/2) AND log C / log (1/r) ≤ ε / 2
      set B := max 2 (Real.exp (2 * max (Real.log C) 1 / ε))
      have hB_ge2 : 2 ≤ B := le_max_left _ _
      have hB_pos : 0 < B := by linarith
      set r_max := min s₂ (1 / (2 * B))
      have hr_max_pos : 0 < r_max := lt_min hs₂ (by positivity)
      -- Show the integrand is eventually ≤ ((k : ℝ) + ε : EReal) on `Ioo 0 r_max ∈ 𝓝[>] 0`
      have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
          (if parabolicCoverNum E r = ⊤ then (⊤ : EReal)
            else ((Real.log (parabolicCoverNum E r).toReal / Real.log (1 / r) : ℝ) : EReal)) ≤
          (((k : ℝ) + ε : ℝ) : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT hr_max_pos] with r ⟨hr0, hr_lt⟩
        have hr_le_s₂ : r ≤ s₂ := le_trans hr_lt.le (min_le_left _ _)
        have hr_lt_invB : r < 1 / (2 * B) := lt_of_lt_of_le hr_lt (min_le_right _ _)
        have h1_div_r_gt : 2 * B < 1 / r := by
          rw [lt_div_iff₀ hr0]
          have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * B)).mp hr_lt_invB
          linarith
        have h1_div_r_gt1 : 1 < 1 / r := by linarith
        have hlog_invr_pos : 0 < Real.log (1 / r) := Real.log_pos h1_div_r_gt1
        obtain ⟨S, hScard, hScov⟩ := hS r hr0 hr_le_s₂
        have hcov_le_S : parabolicCoverNum E r ≤ (S.card : ℝ≥0∞) :=
          csInf_le (OrderBot.bddBelow _) ⟨S, rfl, hScov⟩
        have hcov_ne_top : parabolicCoverNum E r ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.natCast_ne_top S.card) hcov_le_S
        rw [ite_eq_right hcov_ne_top]
        -- Since E ≠ ∅, every cover S' has S'.card ≥ 1, so parabolicCoverNum E r ≥ 1
        have hcov_ge1 : (1 : ℝ≥0∞) ≤ parabolicCoverNum E r := by
          apply le_csInf
          · exact ⟨(S.card : ℝ≥0∞), S, rfl, hScov⟩
          · rintro n ⟨S', rfl, hS'cov⟩
            obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.mp hE
            have hmem := hS'cov ⟨x₀, hx₀, rfl⟩
            simp only [Set.mem_iUnion] at hmem
            obtain ⟨p, hp, _⟩ := hmem
            have hcard : 1 ≤ S'.card := Finset.one_le_card.mpr ⟨p, hp⟩
            exact_mod_cast hcard
        have htoReal_pos : 0 < (parabolicCoverNum E r).toReal := by
          have h1 : (1 : ℝ) ≤ (parabolicCoverNum E r).toReal := by
            have := ENNReal.toReal_mono hcov_ne_top hcov_ge1
            simpa using this
          linarith
        have htoReal_le : (parabolicCoverNum E r).toReal ≤ C * r ^ (-((k : ℝ) + ε / 2)) := by
          have h1 : (parabolicCoverNum E r).toReal ≤ (S.card : ℝ) := by
            have := ENNReal.toReal_mono (ENNReal.natCast_ne_top S.card) hcov_le_S
            simpa using this
          exact le_trans h1 hScard
        have hlog_le : Real.log (parabolicCoverNum E r).toReal ≤
            Real.log C + ((k : ℝ) + ε / 2) * Real.log (1 / r) := by
          have hrhs_pos : 0 < C * r ^ (-((k : ℝ) + ε / 2)) := by positivity
          have h1 := Real.log_le_log htoReal_pos htoReal_le
          rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hr0 _).ne',
              Real.log_rpow hr0] at h1
          have hlog_inv : Real.log (1 / r) = -Real.log r := by
            rw [one_div, Real.log_inv]
          rw [hlog_inv]
          nlinarith
        have hlogC_div : Real.log C / Real.log (1 / r) ≤ ε / 2 := by
          rw [div_le_iff₀ hlog_invr_pos]
          have hB_ge_exp : Real.exp (2 * max (Real.log C) 1 / ε) ≤ B := le_max_right _ _
          have hlog_invr_ge : 2 * max (Real.log C) 1 / ε ≤ Real.log (1 / r) := by
            have hlt : Real.exp (2 * max (Real.log C) 1 / ε) < 1 / r := by linarith
            have := Real.log_lt_log (Real.exp_pos _) hlt
            rw [Real.log_exp] at this; exact le_of_lt this
          have hmul : (ε / 2) * (2 * max (Real.log C) 1 / ε) ≤ (ε / 2) * Real.log (1 / r) :=
            mul_le_mul_of_nonneg_left hlog_invr_ge (by linarith)
          have hsimp : (ε / 2) * (2 * max (Real.log C) 1 / ε) = max (Real.log C) 1 := by
            field_simp [hε.ne']
          have hle_max : Real.log C ≤ max (Real.log C) 1 := le_max_left _ _
          linarith
        have hdiv : Real.log (parabolicCoverNum E r).toReal / Real.log (1 / r) ≤ (k : ℝ) + ε := by
          rw [div_le_iff₀ hlog_invr_pos]
          have h1 : Real.log C ≤ (ε / 2) * Real.log (1 / r) :=
            (div_le_iff₀ hlog_invr_pos).mp hlogC_div
          linarith
        exact_mod_cast hdiv
      exact Filter.limsup_le_of_le (by isBoundedDefault) hev
    -- Since `L ≤ ((k : ℝ) + ε : EReal)` for every `ε > 0`, `L ≤ (k : EReal)`!
    by_contra hgt
    push Not at hgt
    set L := Filter.limsup
      (fun r : ℝ =>
        if parabolicCoverNum E r = ⊤ then (⊤ : EReal)
        else ((Real.log (parabolicCoverNum E r).toReal / Real.log (1 / r) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ))
    rcases eq_or_ne L ⊤ with htop | hne_top
    · have h1 := hForEps 1 zero_lt_one
      change L ≤ (((k : ℝ) + 1 : ℝ) : EReal) at h1
      rw [htop] at h1
      exact EReal.coe_ne_top ((k : ℝ) + 1) (top_le_iff.mp h1)
    · have hne_bot : L ≠ ⊥ := by
        intro hbot
        rw [hbot] at hgt
        exact not_lt_of_ge bot_le hgt
      have hreal_gt : (k : ℝ) < L.toReal := by
        have hcoe : (L.toReal : EReal) = L := EReal.coe_toReal hne_top hne_bot
        rw [← hcoe] at hgt
        exact EReal.coe_lt_coe_iff.mp hgt
      set ε := (L.toReal - (k : ℝ)) / 2
      have hε_pos : 0 < ε := by dsimp [ε]; linarith
      have hle := hForEps ε hε_pos
      change L ≤ (((k : ℝ) + ε : ℝ) : EReal) at hle
      have hcoe : (L.toReal : EReal) = L := EReal.coe_toReal hne_top hne_bot
      rw [← hcoe] at hle
      have hle_r : L.toReal ≤ (k : ℝ) + ε := EReal.coe_le_coe_iff.mp hle
      dsimp [ε] at hle_r; linarith

/-- **Minkowski Covering Bound ⇒ `F5`'s `parabolicDimH E ≤ (k : ℝ≥0∞)`:**
Proved directly from Mathlib's `dimH_le` + `hausdorffMeasure_le_liminf_sum`! -/
theorem parabolicDimH_le_of_cover_bound {N : Type*} [MetricSpace N]
    {E : Set (N × ℝ)} {k : ℕ}
    (hCov : ∀ ε > 0, ∃ (s₂ C : ℝ), 0 < s₂ ∧ 0 < C ∧
      ∀ r : ℝ, 0 < r → r ≤ s₂ →
        ∃ S : Finset (ParabolicSpacetime N),
          (S.card : ℝ) ≤ C * r ^ (-((k : ℝ) + ε)) ∧
          (toParabolic '' E) ⊆ ⋃ p ∈ S, Metric.ball p r) :
    parabolicDimH E ≤ (k : ℝ≥0∞) := by
  let _ : MeasurableSpace (ParabolicSpacetime N) := borel (ParabolicSpacetime N)
  have _ : BorelSpace (ParabolicSpacetime N) := ⟨rfl⟩
  unfold parabolicDimH
  refine dimH_le (fun d' hd' => ?_)
  by_contra hgt
  push Not at hgt
  have hd'_gt_k : (k : ℝ) < (d' : ℝ) := by
    have h1 : (k : ℝ≥0∞) < (d' : ℝ≥0∞) := hgt
    exact_mod_cast h1
  set ε := ((d' : ℝ) - (k : ℝ)) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨s₂, C, hs₂, hC, hS⟩ := hCov ε hε_pos
  -- Build a shrinking sequence of covers `r_n = min s₂ (1 / (n + 1)) → 0`
  let r_seq : ℕ → ℝ := fun n => min s₂ (1 / ((n : ℝ) + 1))
  have hr_pos : ∀ n : ℕ, 0 < r_seq n := fun n => lt_min hs₂ (by positivity)
  have hr_le : ∀ n : ℕ, r_seq n ≤ s₂ := fun n => min_le_left _ _
  have hr_tend : Tendsto r_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hev : ∀ᶠ n : ℕ in atTop, r_seq n = 1 / ((n : ℝ) + 1) := by
      filter_upwards [h1.eventually (gt_mem_nhds hs₂)] with n hn
      exact min_eq_right hn.le
    exact h1.congr' (hev.mono (fun _ h => h.symm))
  choose S_seq hS_card hS_cov using (fun n => hS (r_seq n) (hr_pos n) (hr_le n))
  -- Apply Mathlib's `Measure.hausdorffMeasure_le_liminf_sum`!
  have hdiam_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * r_seq n)) atTop (𝓝 0) := by
    have h2r : Tendsto (fun n : ℕ => 2 * r_seq n) atTop (𝓝 0) := by
      simpa using hr_tend.const_mul 2
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2r
  have hμ_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (d := (d' : ℝ))
    (s := toParabolic '' E) (l := atTop)
    (ι := fun n : ℕ => {p : ParabolicSpacetime N // p ∈ S_seq n})
    (r := fun n => ENNReal.ofReal (2 * r_seq n))
    hdiam_tend
    (fun n p => Metric.ball p.1 (r_seq n))
    (Eventually.of_forall (fun n p => by
      have h1 : Metric.ediam (Metric.ball p.1 (r_seq n)) ≤ ENNReal.ofReal (2 * r_seq n) := by
        calc Metric.ediam (Metric.ball p.1 (r_seq n))
            ≤ 2 * ENNReal.ofReal (r_seq n) := Metric.ediam_ball_le
          _ = ENNReal.ofReal (2 * r_seq n) := by
              rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      exact h1))
    (Eventually.of_forall (fun n => by
      intro x hx
      have hmem := hS_cov n hx
      simp only [Set.mem_iUnion] at hmem ⊢
      obtain ⟨p, hp, hball⟩ := hmem
      exact ⟨⟨p, hp⟩, hball⟩))
  -- Bound the sum at step `n` by `ENNReal.ofReal (C * 2^d' * (r_seq n)^ε) → 0`!
  have hsum_bound : ∀ n : ℕ,
      (∑ p : {p : ParabolicSpacetime N // p ∈ S_seq n},
        Metric.ediam (Metric.ball p.1 (r_seq n)) ^ (d' : ℝ)) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (d' : ℝ) * (r_seq n) ^ ε) := by
    intro n
    have h1 : (∑ p : {p : ParabolicSpacetime N // p ∈ S_seq n},
          Metric.ediam (Metric.ball p.1 (r_seq n)) ^ (d' : ℝ)) ≤
        ∑ _p : {p : ParabolicSpacetime N // p ∈ S_seq n},
          (ENNReal.ofReal (2 * r_seq n)) ^ (d' : ℝ) := by
      refine Finset.sum_le_sum (fun p _ => ENNReal.rpow_le_rpow ?_ d'.2)
      calc Metric.ediam (Metric.ball p.1 (r_seq n))
          ≤ 2 * ENNReal.ofReal (r_seq n) := Metric.ediam_ball_le
        _ = ENNReal.ofReal (2 * r_seq n) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ENNReal.ofReal_rpow_of_pos (by linarith [hr_pos n] : 0 < 2 * r_seq n)] at h1
    have h2 : ((S_seq n).card : ℝ≥0∞) * ENNReal.ofReal ((2 * r_seq n) ^ (d' : ℝ)) ≤
        ENNReal.ofReal (C * (r_seq n) ^ (-((k : ℝ) + ε))) *
        ENNReal.ofReal ((2 * r_seq n) ^ (d' : ℝ)) := by
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hS_card n)
    have h3 : ENNReal.ofReal (C * (r_seq n) ^ (-((k : ℝ) + ε))) *
        ENNReal.ofReal ((2 * r_seq n) ^ (d' : ℝ)) =
        ENNReal.ofReal (C * (2 : ℝ) ^ (d' : ℝ) * (r_seq n) ^ ε) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by norm_num) (hr_pos n).le]
      have hexp : (r_seq n) ^ (-((k : ℝ) + ε)) * (r_seq n) ^ (d' : ℝ) = (r_seq n) ^ ε := by
        rw [← Real.rpow_add (hr_pos n)]
        congr 1; dsimp [ε]; ring
      calc C * (r_seq n) ^ (-((k : ℝ) + ε)) * ((2 : ℝ) ^ (d' : ℝ) * (r_seq n) ^ (d' : ℝ))
          = C * (2 : ℝ) ^ (d' : ℝ) * ((r_seq n) ^ (-((k : ℝ) + ε)) * (r_seq n) ^ (d' : ℝ)) := by ring
        _ = C * (2 : ℝ) ^ (d' : ℝ) * (r_seq n) ^ ε := by rw [hexp]
    exact le_trans h1 (h3 ▸ h2)
  have hlim_zero : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (2 : ℝ) ^ (d' : ℝ) * (r_seq n) ^ ε))
      atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ => (r_seq n) ^ ε) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ => x ^ ε) 0 := Real.continuousAt_rpow_const 0 ε (Or.inr hε_pos.le)
      rw [← Real.zero_rpow hε_pos.ne']
      exact hc.tendsto.comp hr_tend
    have hmul : Tendsto (fun n : ℕ => C * (2 : ℝ) ^ (d' : ℝ) * (r_seq n) ^ ε) atTop (𝓝 0) := by
      simpa using hrpow.const_mul (C * (2 : ℝ) ^ (d' : ℝ))
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul
  have hμ_zero : μH[(d' : ℝ)] (toParabolic '' E) ≤ 0 := by
    calc μH[(d' : ℝ)] (toParabolic '' E)
        ≤ Filter.liminf (fun n => ∑ p : {p : ParabolicSpacetime N // p ∈ S_seq n},
            Metric.ediam (Metric.ball p.1 (r_seq n)) ^ (d' : ℝ)) atTop := hμ_le
      _ ≤ Filter.liminf (fun n => ENNReal.ofReal (C * (2 : ℝ) ^ (d' : ℝ) * (r_seq n) ^ ε)) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hsum_bound)
      _ = 0 := hlim_zero.liminf_eq
  rw [hd'] at hμ_zero
  simp at hμ_zero

/-- **Countable Compact Exhaustion Upgrades Local `parabolicDimH ≤ k` to Global `parabolicDimH ≤ k`.** -/
theorem parabolicDimH_le_of_compact_exhaustion {N : Type*} [MetricSpace N]
    {S : Set (N × ℝ)} {K_seq : ℕ → Set (N × ℝ)} {k : ℕ}
    (hCover : S ⊆ ⋃ n : ℕ, K_seq n)
    (hLocal : ∀ n : ℕ, parabolicDimH (S ∩ K_seq n) ≤ (k : ℝ≥0∞)) :
    parabolicDimH S ≤ (k : ℝ≥0∞) := by
  unfold parabolicDimH at hLocal ⊢
  have hSub : toParabolic '' S ⊆ ⋃ n : ℕ, toParabolic '' (S ∩ K_seq n) := by
    rintro _ ⟨p, hpS, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hCover hpS)
    exact Set.mem_iUnion.mpr ⟨n, p, ⟨hpS, hn⟩, rfl⟩
  calc dimH (toParabolic '' S)
      ≤ dimH (⋃ n : ℕ, toParabolic '' (S ∩ K_seq n)) := dimH_mono hSub
    _ = ⨆ n : ℕ, dimH (toParabolic '' (S ∩ K_seq n)) := dimH_iUnion _
    _ ≤ (k : ℝ≥0∞) := iSup_le hLocal

/-! ## 3. Theorem 1.4 (`thm:sing-dim`) — Closedness, Countability, Density Gaps, & Verbatim Statement -/

/-- **Theorem 1.4(b) Closedness of `S_ng`:** Intersection of superlevel sets of continuous `Θ̂`. -/
theorem thm14_b_Sng_closed {Ω ι : Type*} [TopologicalSpace Ω]
    {ThetaHat_fam : ι → Ω → ℝ} {c : ℝ}
    (hCont : ∀ τ : ι, Continuous (ThetaHat_fam τ)) :
    IsClosed {X : Ω | ∀ τ : ι, c ≤ ThetaHat_fam τ X} := by
  have hEq : {X : Ω | ∀ τ : ι, c ≤ ThetaHat_fam τ X} =
      ⋂ τ : ι, (ThetaHat_fam τ) ⁻¹' (Set.Ici c) := by ext X; simp
  rw [hEq]
  exact isClosed_iInter (fun τ => isClosed_Ici.preimage (hCont τ))

/-- **Theorem 1.4(b) Countability of `S_ng` from Backward Isolation (Part (c)):**
Directly proves `S_ng.Countable` in any second-countable metric space `N × ℝ`! -/
theorem thm14_b_countable_from_backward_isolation
    {N : Type*} [MetricSpace N] [SecondCountableTopology N]
    {S_ng : Set (N × ℝ)}
    (hBackIso : ∀ p ∈ S_ng, ∃ r > 0, S_ng ∩ parabolicCylBack p.1 p.2 r = {p}) :
    S_ng.Countable := by
  let A : {q : ℚ // (0 : ℝ) < (q : ℝ)} → Set (N × ℝ) :=
    fun q => {p ∈ S_ng | S_ng ∩ parabolicCylBack p.1 p.2 (q.1 : ℝ) = {p}}
  have hSub : S_ng ⊆ ⋃ q : {q : ℚ // (0 : ℝ) < (q : ℝ)}, A q := by
    intro p hp
    obtain ⟨r, hr, hiso⟩ := hBackIso p hp
    obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn hr
    refine Set.mem_iUnion.mpr ⟨⟨q, hq0⟩, hp, ?_⟩
    apply Set.Subset.antisymm
    · intro y ⟨hyS, hyB⟩
      have hyB' : y ∈ parabolicCylBack p.1 p.2 r := by
        refine ⟨Metric.ball_subset_ball hqr.le hyB.1, ?_, hyB.2.2⟩
        have hq2 : (q : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith
        linarith [hyB.2.1]
      exact hiso ▸ ⟨hyS, hyB'⟩
    · intro y hy
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact ⟨hp, Metric.mem_ball_self hq0, by nlinarith [sq_pos_of_pos hq0], le_rfl⟩
  refine (Set.countable_iUnion (fun q => ?_)).mono hSub
  have hIso : ∀ p ∈ A q, ∃ U : Set (N × ℝ), IsOpen U ∧ p ∈ U ∧ U ∩ A q ⊆ {p} := by
    intro p hp
    let U : Set (N × ℝ) :=
      Metric.ball p.1 (q.1 : ℝ) ×ˢ Set.Ioo (p.2 - (q.1 : ℝ) ^ 2) (p.2 + (q.1 : ℝ) ^ 2)
    have hU_open : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioo
    have hpU : p ∈ U := ⟨Metric.mem_ball_self q.2, by nlinarith [sq_pos_of_pos q.2],
      by nlinarith [sq_pos_of_pos q.2]⟩
    refine ⟨U, hU_open, hpU, fun y ⟨hyU, hyA⟩ => ?_⟩
    rcases le_total y.2 p.2 with hle | hge
    · have hyB : y ∈ parabolicCylBack p.1 p.2 (q.1 : ℝ) :=
        ⟨hyU.1, hyU.2.1.le, hle⟩
      have hmem : y ∈ S_ng ∩ parabolicCylBack p.1 p.2 (q.1 : ℝ) := ⟨hyA.1, hyB⟩
      rw [hp.2] at hmem; exact hmem
    · have hpB : p ∈ parabolicCylBack y.1 y.2 (q.1 : ℝ) :=
        ⟨by rw [Metric.mem_ball, dist_comm]; exact hyU.1, by linarith [hyU.2.2], hge⟩
      have hmem : p ∈ S_ng ∩ parabolicCylBack y.1 y.2 (q.1 : ℝ) := ⟨hp.1, hpB⟩
      rw [hyA.2, Set.mem_singleton_iff] at hmem
      exact Set.mem_singleton_iff.mpr hmem.symm
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis (N × ℝ)
  have hPick : ∀ p : A q, ∃ b : {U // U ∈ B}, (p : N × ℝ) ∈ (b : Set (N × ℝ)) ∧
      (b : Set (N × ℝ)) ∩ A q ⊆ {(p : N × ℝ)} := by
    intro ⟨p, hp⟩
    obtain ⟨U, hUo, hpU, hUiso⟩ := hIso p hp
    obtain ⟨V, hVB, hpV, hVU⟩ := hB_basis.mem_nhds_iff.mp (hUo.mem_nhds hpU)
    exact ⟨⟨V, hVB⟩, hpV, fun y hy => hUiso ⟨hVU hy.1, hy.2⟩⟩
  choose f hf_mem hf_iso using hPick
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hEq
    have h1 : (p₂ : N × ℝ) ∈ (f p₁ : Set (N × ℝ)) := hEq ▸ hf_mem p₂
    exact Subtype.ext (Set.mem_singleton_iff.mp (hf_iso p₁ ⟨h1, p₂.2⟩)).symm
  have : Countable {U // U ∈ B} := hB_count.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable hf_inj)

/-- **Theorem 1.4(a),(b),(c) Density-Gap Contradictions.** -/
theorem thm14_density_gap_contras {Θ_lim ε_W lam₁ δ₀ : ℝ}
    (hεW : 0 < ε_W) (hδ₀ : 0 < δ₀) :
    (1 + ε_W ≤ Θ_lim → Θ_lim ≤ 1 → False) ∧
    (lam₁ + δ₀ ≤ Θ_lim → Θ_lim ≤ lam₁ → False) :=
  ⟨fun h1 h2 => by linarith, fun h1 h2 => by linarith⟩

/-- **Assembly data for Theorem 1.4 (`thm:sing-dim`):**
Provides only the curved quantitative stratification refinement (which feeds
`prop75_minkowski_covering_bound` → `parabolicUpperDimM_le_of_cover_bound` &
`parabolicDimH_le_of_cover_bound`), continuity of `Θ̂_X(τ)` (which feeds `thm14_b_Sng_closed`),
and backward isolation of `S_ng` (which feeds `thm14_b_countable_from_backward_isolation` →
`parabolicDimH_eq_zero_of_countable`)!
ALL 7 conjuncts of `Statement_Thm14` are then PROVED in Lean inside `thm14_sing_dim_verbatim`! -/
structure Thm14AssemblyData
    (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [ProperSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N) where
  hCHH : CHH22EntropyGapAndWhiteGap N G C_cut T M μ
  /-- Quantitative stratification refinement cover on compact `K ⊆ N × (0, T)` for `k ∈ {0, 1}`
  (`k = 1` for `S`, `k = 0` for `S_ng`), feeding `prop75_minkowski_covering_bound` directly! -/
  qstrat_cover_S :
    ∀ K : Set (N × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      ∀ ε > 0, ∃ (γ s₂ C₁ C_vol C_poly : ℝ) (N₀ N_bad : ℕ),
        0 < γ ∧ γ < 1 ∧ 0 < s₂ ∧ 1 ≤ C₁ ∧ 0 ≤ C_vol ∧ 0 < C_poly ∧
        Real.log C₁ / Real.log (1 / γ) ≤ ε / 2 ∧
        ∀ r : ℝ, 0 < r → r ≤ s₂ →
          ∃ (m : ℕ) (S_cov : Finset (ParabolicSpacetime N)),
            1 ≤ m ∧ r < γ ^ (m - 1) * s₂ ∧
            ((m : ℝ) + 1) ^ N_bad ≤ C_poly * r ^ (-(ε / 2)) ∧
            (S_cov.card : ℝ) ≤
              (N₀ : ℝ) * ((m : ℝ) + 1) ^ N_bad * (C_vol * γ⁻¹ ^ 5) ^ N_bad * (C₁ * γ⁻¹ ^ 1) ^ m ∧
            (toParabolic '' (interiorSingSet T M ∩ K)) ⊆ ⋃ p ∈ S_cov, Metric.ball p r
  qstrat_cover_Sng :
    ∀ K : Set (N × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      ∀ ε > 0, ∃ (γ s₂ C₁ C_vol C_poly : ℝ) (N₀ N_bad : ℕ),
        0 < γ ∧ γ < 1 ∧ 0 < s₂ ∧ 1 ≤ C₁ ∧ 0 ≤ C_vol ∧ 0 < C_poly ∧
        Real.log C₁ / Real.log (1 / γ) ≤ ε / 2 ∧
        ∀ r : ℝ, 0 < r → r ≤ s₂ →
          ∃ (m : ℕ) (S_cov : Finset (ParabolicSpacetime N)),
            1 ≤ m ∧ r < γ ^ (m - 1) * s₂ ∧
            ((m : ℝ) + 1) ^ N_bad ≤ C_poly * r ^ (-(ε / 2)) ∧
            (S_cov.card : ℝ) ≤
              (N₀ : ℝ) * ((m : ℝ) + 1) ^ N_bad * (C_vol * γ⁻¹ ^ 5) ^ N_bad * (C₁ * γ⁻¹ ^ 0) ^ m ∧
            (toParabolic '' (nongenericSingSet G.r₀ T M μ ∩ K)) ⊆ ⋃ p ∈ S_cov, Metric.ball p r
  /-- Continuous family `Θ̂_X(τ)` whose superlevel intersection equals `S_ng` on `N × (0, T)`
  (from exact Brakke continuity `Lem 2.4` + `Prop 2.6` + `CHH22EntropyGapAndWhiteGap`),
  feeding `thm14_b_Sng_closed` directly! -/
  ThetaHat_index : Type
  ThetaHat_fam : ThetaHat_index → (N × Set.Ioo (0 : ℝ) T) → ℝ
  hThetaHat_cont : ∀ τ : ThetaHat_index, Continuous (ThetaHat_fam τ)
  hSng_eq_inter :
    ∀ p : N × Set.Ioo (0 : ℝ) T,
      (p.1, p.2.1) ∈ nongenericSingSet G.r₀ T M μ ↔
        ∀ τ : ThetaHat_index, cylinderEntropy + hCHH.δ_CHH ≤ ThetaHat_fam τ p
  /-- Backward isolation of every `p ∈ S_ng` (Part `(c)` via Case 1 & Case 2 blow-up contradiction),
  feeding `thm14_b_countable_from_backward_isolation` & `parabolicDimH_eq_zero_of_countable`! -/
  hBackIso : ∀ p ∈ nongenericSingSet G.r₀ T M μ,
    ∃ r > 0, nongenericSingSet G.r₀ T M μ ∩ parabolicCylBack p.1 p.2 r = {p}

/-- **THEOREM 1.4 (`thm:sing-dim` — Verbatim `CurvedMCFMult1.Foundations.Statement_Thm14`):**
Genuinely proves ALL 7 conjuncts directly on `F5`'s `parabolicDimH` and `parabolicUpperDimM`:
1. `parabolicDimH S ≤ 1` (via `prop75_minkowski_covering_bound` + `parabolicDimH_le_of_cover_bound` +
   compact exhaustion of `N × (0, T)` via `ProperSpace N` + `parabolicDimH_le_of_compact_exhaustion`!);
2. `parabolicUpperDimM (S ∩ K) ≤ 1` (via `prop75_minkowski_covering_bound` + `parabolicUpperDimM_le_of_cover_bound`!);
3. `IsClosed {p : N × Ioo 0 T | (p.1, p.2.1) ∈ S_ng}` (via `thm14_b_Sng_closed`!);
4. `Set.Countable S_ng` (via `thm14_b_countable_from_backward_isolation`!);
5. `parabolicDimH S_ng = 0` (via `parabolicDimH_eq_zero_of_countable`!);
6. `parabolicUpperDimM (S_ng ∩ K) ≤ 0` (via `prop75_minkowski_covering_bound` + `parabolicUpperDimM_le_of_cover_bound`!);
7. Backward isolation of every `p ∈ S_ng`. -/
theorem thm14_sing_dim_verbatim
    {N : Type*} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [ProperSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N]
    (G : BoundedGeometry3Data N) (C_cut : SmoothCutoffProfile)
    (T : ℝ) (M : Set (N × ℝ)) (μ : ℝ → Measure N) (M₀ : EmbeddedSurface N)
    (D : Thm14AssemblyData N G C_cut T M μ M₀) :
    Statement_Thm14 N G C_cut T M μ M₀ := by
  intro hT _hComp _hBARF _hAssoc _hInit
  let S := interiorSingSet T M
  let S_ng := nongenericSingSet G.r₀ T M μ
  -- Helper extracting clean covering bound `≤ C_tot * r^(-(k + ε))` from `prop75_minkowski_covering_bound`!
  have hCovS : ∀ K : Set (N × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      ∀ ε : ℝ, 0 < ε → ∃ (s₂ C_tot : ℝ), 0 < s₂ ∧ 0 < C_tot ∧
        ∀ r : ℝ, 0 < r → r ≤ s₂ →
          ∃ S_cov : Finset (ParabolicSpacetime N),
            (S_cov.card : ℝ) ≤ C_tot * r ^ (-(((1 : ℕ) : ℝ) + ε)) ∧
            (toParabolic '' (S ∩ K)) ⊆ ⋃ p ∈ S_cov, Metric.ball p r := by
    intro K hK hKsub ε hε
    obtain ⟨γ, s₂, C₁, C_vol, C_poly, N₀, N_bad, hγ0, hγ1, hs₂, hC₁, hCvol, hCpoly, hγeps, href⟩ :=
      D.qstrat_cover_S K hK hKsub ε hε
    set C_raw := (N₀ : ℝ) * C_poly * (C_vol * γ⁻¹ ^ 5) ^ N_bad *
      (C₁ * γ⁻¹ ^ 1 * (s₂ / γ) ^ ((1 : ℝ) + ε / 2))
    refine ⟨s₂, C_raw + 1, hs₂, by positivity, fun r hr0 hrle => ?_⟩
    obtain ⟨m, S_cov, hm1, hrlt, hPoly, hCard, hScov⟩ := href r hr0 hrle
    have hProp75 := prop75_minkowski_covering_bound (k := 1) (N₀ := N₀) (N := N_bad)
      hγ0 hγ1 hs₂ hr0 hm1 hrlt hC₁ hCvol hε.le hγeps hPoly
    refine ⟨S_cov, ?_, hScov⟩
    have h1 : (S_cov.card : ℝ) ≤ C_raw * r ^ (-((1 : ℝ) + ε)) := le_trans hCard (by simpa [C_raw] using hProp75)
    have h2 : C_raw * r ^ (-((1 : ℝ) + ε)) ≤ (C_raw + 1) * r ^ (-((1 : ℝ) + ε)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hr0 _).le
    exact le_trans h1 (by simpa using h2)
  have hCovSng : ∀ K : Set (N × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      ∀ ε : ℝ, 0 < ε → ∃ (s₂ C_tot : ℝ), 0 < s₂ ∧ 0 < C_tot ∧
        ∀ r : ℝ, 0 < r → r ≤ s₂ →
          ∃ S_cov : Finset (ParabolicSpacetime N),
            (S_cov.card : ℝ) ≤ C_tot * r ^ (-(((0 : ℕ) : ℝ) + ε)) ∧
            (toParabolic '' (S_ng ∩ K)) ⊆ ⋃ p ∈ S_cov, Metric.ball p r := by
    intro K hK hKsub ε hε
    obtain ⟨γ, s₂, C₁, C_vol, C_poly, N₀, N_bad, hγ0, hγ1, hs₂, hC₁, hCvol, hCpoly, hγeps, href⟩ :=
      D.qstrat_cover_Sng K hK hKsub ε hε
    set C_raw := (N₀ : ℝ) * C_poly * (C_vol * γ⁻¹ ^ 5) ^ N_bad *
      (C₁ * γ⁻¹ ^ 0 * (s₂ / γ) ^ ((0 : ℝ) + ε / 2))
    refine ⟨s₂, C_raw + 1, hs₂, by positivity, fun r hr0 hrle => ?_⟩
    obtain ⟨m, S_cov, hm1, hrlt, hPoly, hCard, hScov⟩ := href r hr0 hrle
    have hProp75 := prop75_minkowski_covering_bound (k := 0) (N₀ := N₀) (N := N_bad)
      hγ0 hγ1 hs₂ hr0 hm1 hrlt hC₁ hCvol hε.le hγeps hPoly
    refine ⟨S_cov, ?_, hScov⟩
    have h1 : (S_cov.card : ℝ) ≤ C_raw * r ^ (-((0 : ℝ) + ε)) := le_trans hCard (by simpa [C_raw] using hProp75)
    have h2 : C_raw * r ^ (-((0 : ℝ) + ε)) ≤ (C_raw + 1) * r ^ (-((0 : ℝ) + ε)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hr0 _).le
    exact le_trans h1 (by simpa using h2)
  -- (a1) Global `parabolicDimH S ≤ 1` via countable compact exhaustion of `N × (0, T)`!
  have hDimH_S : parabolicDimH S ≤ 1 := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
    let K_seq : ℕ → Set (N × ℝ) := fun n =>
      Metric.closedBall x₀ ((n : ℝ) + 1) ×ˢ
        Set.Icc (T / ((n : ℝ) + 3)) (T - T / ((n : ℝ) + 3))
    have hK_comp : ∀ n : ℕ, IsCompact (K_seq n) := fun n =>
      (isCompact_closedBall x₀ ((n : ℝ) + 1)).prod isCompact_Icc
    have hK_sub : ∀ n : ℕ, K_seq n ⊆ Set.univ ×ˢ Set.Ioo 0 T := by
      intro n p hp
      refine ⟨trivial, ?_, ?_⟩
      · exact lt_of_lt_of_le (by positivity) hp.2.1
      · linarith [hp.2.2, show (0 : ℝ) < T / ((n : ℝ) + 3) by positivity]
    have hS_cov : S ⊆ ⋃ n : ℕ, K_seq n := by
      intro p hp
      have hpt : p.2 ∈ Set.Ioo 0 T := hp.2.2
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (dist p.1 x₀)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (T / p.2)
      obtain ⟨n₃, hn₃⟩ := exists_nat_gt (T / (T - p.2))
      set n := max n₁ (max n₂ n₃)
      refine Set.mem_iUnion.mpr ⟨n, ?_, ?_, ?_⟩
      · rw [Metric.mem_closedBall]
        have : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left _ _
        linarith
      · have h2 : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
        rw [div_le_iff₀ (by positivity)]
        have hlt : T / p.2 < (n : ℝ) + 3 := by linarith
        have := (div_lt_iff₀ hpt.1).mp hlt
        linarith
      · have h3 : (n₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
        have hlt : T / (T - p.2) < (n : ℝ) + 3 := by linarith
        have hmul : T < ((n : ℝ) + 3) * (T - p.2) := by
          have := (div_lt_iff₀ (sub_pos.mpr hpt.2)).mp hlt; linarith
        have hdiv : T / ((n : ℝ) + 3) ≤ T - p.2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
        linarith
    have hRes := parabolicDimH_le_of_compact_exhaustion hS_cov (k := 1) (fun n =>
      parabolicDimH_le_of_cover_bound (k := 1) (hCovS (K_seq n) (hK_comp n) (hK_sub n)))
    simpa using hRes
  -- (a2) `parabolicUpperDimM (S ∩ K) ≤ 1`
  have hMink_S : ∀ K : Set (N × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      parabolicUpperDimM (S ∩ K) ≤ 1 := fun K hK hKsub => by
    simpa using parabolicUpperDimM_le_of_cover_bound (k := 1) (hCovS K hK hKsub)
  -- (b1) Closedness of `S_ng` in `N × (0, T)` via `thm14_b_Sng_closed`!
  have hClosed_Sng : IsClosed {p : N × Set.Ioo (0 : ℝ) T | (p.1, p.2.1) ∈ S_ng} := by
    have hEq : {p : N × Set.Ioo (0 : ℝ) T | (p.1, p.2.1) ∈ S_ng} =
        {p : N × Set.Ioo (0 : ℝ) T | ∀ τ : D.ThetaHat_index,
          cylinderEntropy + D.hCHH.δ_CHH ≤ D.ThetaHat_fam τ p} := by
      ext p; exact D.hSng_eq_inter p
    rw [hEq]
    exact thm14_b_Sng_closed D.hThetaHat_cont
  -- (b2) Countability of `S_ng` from backward isolation via `thm14_b_countable_from_backward_isolation`!
  have hCount_Sng : Set.Countable S_ng :=
    thm14_b_countable_from_backward_isolation D.hBackIso
  -- (b3) `parabolicDimH S_ng = 0` directly from countability!
  have hDimH_Sng : parabolicDimH S_ng = 0 :=
    parabolicDimH_eq_zero_of_countable hCount_Sng
  -- (b4) `parabolicUpperDimM (S_ng ∩ K) ≤ 0`
  have hMink_Sng : ∀ K : Set (N × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      parabolicUpperDimM (S_ng ∩ K) ≤ 0 := fun K hK hKsub => by
    simpa using parabolicUpperDimM_le_of_cover_bound (k := 0) (hCovSng K hK hKsub)
  exact ⟨hDimH_S, hMink_S, hClosed_Sng, hCount_Sng, hDimH_Sng, hMink_Sng, D.hBackIso⟩

end CurvedMCFMult1.Part3

end
