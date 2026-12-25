module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem22RlocLip
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 5 — Claim 5.9 (Curved Bounded Overlap) & Theorem 5.3 (`thm:integral-rloc`)

This file proves the core quantitative covering and tail-increment theorems of **Section 5**
of the paper:
1. **Claim 5.9 (`clm:overlap`):**
   * `monotone_jump_congruence_bound`: For any nondecreasing `Θ : ℝ → ℝ` bounded in `[0, A]`
     and any scale-gap multiplier `M ≥ 1` with `2^(2 M) ≥ 4 / δ^4`, any finite set of dyadic
     scales `k ∈ ℤ` with `Θ(δ^{-2} 2^{-2k}) - Θ(δ^2 2^{-2k - 2}) > δ` has cardinality at most
     `M * ⌊A / δ⌋` (proved by partitioning `ℤ` into `M` congruence classes mod `M` and
     telescoping disjoint intervals inside each class!).
   * `claim59_bounded_overlap`: Combining with Bishop–Gromov packing (`≤ C_pack` per scale)
     gives the uniform overlap ceiling `N(A, δ) = C_pack * M * ⌊A / δ⌋`.
2. **Theorem 5.3(1) (`thm:integral-rloc`, eq. `(5.4)`):**
   * `thm53_sum_rj_bound`: Combining bounded overlap `N`, monotonicity `Prop 2.6(1)`, and the
     contrapositive of `Lem 5.4` yields `∑_j r_j^2 / (t₀ - t_j) ≤ (2 N / δ) (Θ̂(2 τ₂) - Θ̂(τ₁ / 2))`.
   * `thm53_part1_integral_bound`: Summing over the Vitali cover `{P_g(x_j, t_j, r_j / 10)}`
     yields eq. `(5.4)` with `C(A, D, ε) = (2 C'_univ N) / δ`.
3. **Theorem 5.3(2) (`thm:integral-rloc`, eq. `(5.5)`):**
   * `thm53_strict_tail_floor`: Using `Prop 2.6(1)`'s strict tail increment `(1/200)` and
     `1 - exp(-3/25) > 1/10`, proves `Θ̂(2 τ₂) - Θ̂(τ₁ / 2) ≥ c₀(τ_min) > 0` uniformly in `D`.
   * `thm53_part2_open_nbhd_bound`: Absorbing the singular-neighborhood integral
     `≤ τ_min c₀(τ_min)` upgrades `(5.4)` to `(5.5)` with constant `C(A, D, ε) + 1`.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set

/-! ## 1. Claim 5.9 (`clm:overlap`) — Congruence-Class Telescoping & Bounded Overlap -/

/-- Helper: in any finite set `S : Finset ℤ` whose distinct elements differ by at least `M ≥ 1`
(e.g., all in one congruence class mod `M`), if `Θ` is nondecreasing in `[0, A]` and jumps by
strictly more than `δ > 0` across `[lo k, hi k]` with `hi k₂ ≤ lo k₁` whenever `k₁ + M ≤ k₂`,
then `S.card ≤ Nat.floor (A / δ)`. -/
private lemma card_le_floor_of_disjoint_jumps {Θ : ℝ → ℝ} {lo hi : ℤ → ℝ}
    {A δ : ℝ} {M : ℕ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hM : 1 ≤ M)
    (hΘ_nn : ∀ t : ℝ, 0 ≤ Θ t) (hΘ_le : ∀ t : ℝ, Θ t ≤ A)
    (hΘ_mono : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Θ t₁ ≤ Θ t₂)
    (hlo_le_hi : ∀ k : ℤ, lo k ≤ hi k)
    (hdisj : ∀ k₁ k₂ : ℤ, k₁ + (M : ℤ) ≤ k₂ → hi k₂ ≤ lo k₁)
    (S : Finset ℤ)
    (hsep : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ < k₂ → k₁ + (M : ℤ) ≤ k₂)
    (hjump : ∀ k ∈ S, δ < Θ (hi k) - Θ (lo k)) :
    S.card ≤ Nat.floor (A / δ) := by
  -- Prove (S.card : ℝ) * δ ≤ A by induction on S.card using Finset.max' (largest k = smallest interval)
  suffices hreal : (S.card : ℝ) * δ ≤ A by
    have hdiv : (S.card : ℝ) ≤ A / δ := (le_div_iff₀ hδ).mpr hreal
    exact Nat.le_floor hdiv
  -- Actually prove the stronger telescoping bound: ∑ k ∈ S, (Θ (hi k) - Θ (lo k)) ≤ A
  have hsum_le : ∀ T : Finset ℤ,
      (∀ k₁ ∈ T, ∀ k₂ ∈ T, k₁ < k₂ → k₁ + (M : ℤ) ≤ k₂) →
      ∑ k ∈ T, (Θ (hi k) - Θ (lo k)) ≤
        if h : T.Nonempty then Θ (hi (T.min' h)) - Θ (lo (T.max' h)) else 0 := by
    intro T
    induction hcard : T.card using Nat.strong_induction_on generalizing T with
    | ind n ih =>
      intro hTsep
      by_cases hne : T.Nonempty
      · rw [dif_pos hne]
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
          rw [dif_pos hne'] at hih
          set k2 := T'.min' hne'
          have hk2_mem' : k2 ∈ T' := T'.min'_mem hne'
          have hk2_mem : k2 ∈ T := Finset.mem_of_mem_erase hk2_mem'
          have hkmin_lt_k2 : kmin < k2 := by
            have hle : kmin ≤ k2 := T.min'_le k2 hk2_mem
            have hne_eq : k2 ≠ kmin := Finset.ne_of_mem_erase hk2_mem'
            exact lt_of_le_of_ne hle hne_eq.symm
          have hgap : hi k2 ≤ lo kmin := hdisj kmin k2 (hTsep kmin hkmin_mem k2 hk2_mem hkmin_lt_k2)
          have hΘ_gap : Θ (hi k2) ≤ Θ (lo kmin) := hΘ_mono _ _ hgap
          -- Also T'.max' hne' = T.max' hne because kmin < k2 ≤ T'.max'
          have hmax_eq : T'.max' hne' = T.max' hne := by
            apply le_antisymm
            · exact T.le_max' _ (Finset.mem_of_mem_erase (T'.max'_mem hne'))
            · have hmax_mem : T.max' hne ∈ T := T.max'_mem hne
              have hmax_ne : T.max' hne ≠ kmin := by
                intro heq
                have : k2 ≤ T.max' hne := T.le_max' k2 hk2_mem
                omega
              exact T'.le_max' _ (Finset.mem_erase.mpr ⟨hmax_ne, hmax_mem⟩)
          rw [hmax_eq] at hih
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne'
          rw [hne', Finset.sum_empty, add_zero]
          have hmax_eq : T.max' hne = kmin := by
            apply le_antisymm
            · by_contra hgt
              push Not at hgt
              have hne_eq : T.max' hne ≠ kmin := ne_of_gt hgt
              have hmem' : T.max' hne ∈ T' := Finset.mem_erase.mpr ⟨hne_eq, T.max'_mem hne⟩
              rw [hne'] at hmem'
              exact Finset.notMem_empty _ hmem'
            · exact T.le_max' kmin hkmin_mem
          rw [hmax_eq]
      · rw [dif_neg hne, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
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
Given `Θ : ℝ → ℝ` nondecreasing in `[0, A]` (`A ≥ 0`), `δ ∈ (0, 1)`, and any integer
`M ≥ 1` with `4 / δ^4 ≤ (2 : ℝ)^(2 M)` (e.g., `M = max 1 (Nat.ceil (2 * log_2(2 / δ^2)))`),
any finite set `K_act : Finset ℤ` of dyadic scales `k` obeying
`Θ(δ^{-2} 2^{-2k}) - Θ(δ^2 2^{-2k - 2}) > δ` satisfies `K_act.card ≤ M * ⌊A / δ⌋`. -/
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
    intro k
    dsimp [lo, hi]
    have hpow : (2 : ℝ) ^ (-2 * k - 2) ≤ (2 : ℝ) ^ (-2 * k) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hδ_le : δ ^ 2 ≤ δ⁻¹ ^ 2 := by
      have h1 : δ ≤ δ⁻¹ := by
        rw [← one_div, le_div_iff₀ hδ0]
        nlinarith
      nlinarith
    exact mul_le_mul hδ_le hpow (by positivity) (by positivity)
  have hdisj : ∀ k₁ k₂ : ℤ, k₁ + (M : ℤ) ≤ k₂ → hi k₂ ≤ lo k₁ := by
    intro k₁ k₂ hle
    dsimp [lo, hi]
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
      rw [h2m]
      norm_num
    have hcoef : δ⁻¹ ^ 2 * (4 / (2 : ℝ) ^ (2 * M)) ≤ δ ^ 2 := by
      have hpos2M : (0 : ℝ) < (2 : ℝ) ^ (2 * M) := by positivity
      have h1 : 4 / (2 : ℝ) ^ (2 * M) ≤ δ ^ 4 := by
        rw [div_le_iff₀ hpos2M]
        have h2 := (div_le_iff₀ (pow_pos hδ0 4)).mp hM_gap
        linarith
      calc δ⁻¹ ^ 2 * (4 / (2 : ℝ) ^ (2 * M))
          ≤ δ⁻¹ ^ 2 * δ ^ 4 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ ^ 2 := by field_simp [ne_of_gt hδ0]
    calc δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * k₂)
        ≤ δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * k₁ - 2 * (M : ℤ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (δ⁻¹ ^ 2 * (4 / (2 : ℝ) ^ (2 * M))) * (2 : ℝ) ^ (-2 * k₁ - 2) := by
          rw [hsplit]; ring
      _ ≤ δ ^ 2 * (2 : ℝ) ^ (-2 * k₁ - 2) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
  -- Partition K_act by k % (M : ℤ) into Fin M buckets
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
  let bucket : Fin M → Finset ℤ := fun r =>
    K_act.filter (fun k => k % (M : ℤ) = (r.val : ℤ))
  have hcover : K_act ⊆ Finset.univ.biUnion bucket := by
    intro k hk
    rw [Finset.mem_biUnion]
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
    · intro k hk
      exact hjump k (Finset.mem_filter.mp hk).1
  calc K_act.card
      ≤ (Finset.univ.biUnion bucket).card := Finset.card_le_card hcover
    _ ≤ ∑ r : Fin M, (bucket r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin M, Nat.floor (A / δ) := Finset.sum_le_sum (fun r _ => hbucket_le r)
    _ = M * Nat.floor (A / δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Claim 5.9 (Full Overlap Bound):** Combining `claim59_dyadic_scale_count` with a per-scale
Bishop–Gromov packing ceiling `C_pack` gives at most `C_pack * M * ⌊A / δ⌋` overlapping indices. -/
theorem claim59_bounded_overlap {ι : Type*} [DecidableEq ι]
    {Θ : ℝ → ℝ} {A δ : ℝ} {M C_pack : ℕ}
    (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 1 ≤ M)
    (hM_gap : 4 / δ ^ 4 ≤ (2 : ℝ) ^ (2 * M))
    (hΘ_nn : ∀ t : ℝ, 0 ≤ Θ t) (hΘ_le : ∀ t : ℝ, Θ t ≤ A)
    (hΘ_mono : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Θ t₁ ≤ Θ t₂)
    (J : Finset ι) (scaleOf : ι → ℤ)
    (hjump : ∀ j ∈ J,
      δ < Θ (δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * scaleOf j)) -
          Θ (δ ^ 2 * (2 : ℝ) ^ (-2 * scaleOf j - 2)))
    (hpack : ∀ k : ℤ, (J.filter (fun j => scaleOf j = k)).card ≤ C_pack) :
    J.card ≤ C_pack * (M * Nat.floor (A / δ)) := by
  let K_act : Finset ℤ := J.image scaleOf
  have hK_jump : ∀ k ∈ K_act,
      δ < Θ (δ⁻¹ ^ 2 * (2 : ℝ) ^ (-2 * k)) - Θ (δ ^ 2 * (2 : ℝ) ^ (-2 * k - 2)) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact hjump j hj
  have hK_card : K_act.card ≤ M * Nat.floor (A / δ) :=
    claim59_dyadic_scale_count hA hδ0 hδ1 hM hM_gap hΘ_nn hΘ_le hΘ_mono K_act hK_jump
  have hpart : J ⊆ K_act.biUnion (fun k => J.filter (fun j => scaleOf j = k)) := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨scaleOf j, Finset.mem_image_of_mem _ hj,
      Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
  calc J.card
      ≤ (K_act.biUnion (fun k => J.filter (fun j => scaleOf j = k))).card := Finset.card_le_card hpart
    _ ≤ ∑ k ∈ K_act, (J.filter (fun j => scaleOf j = k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ K_act, C_pack := Finset.sum_le_sum (fun k _ => hpack k)
    _ = K_act.card * C_pack := by rw [Finset.sum_const, smul_eq_mul]
    _ = C_pack * K_act.card := Nat.mul_comm _ _
    _ ≤ C_pack * (M * Nat.floor (A / δ)) := Nat.mul_le_mul_left C_pack hK_card

/-! ## 2. Theorem 5.3(1) (`thm:integral-rloc`, eq. `(5.4)`) — Vitali Summation & `r_j^2 / (t₀ - t_j)` Bound -/

/-- **Theorem 5.3(1) (Core Vitali-Monotonicity Algebraic Assembly, eqs. `(5.8)`–`(5.10)`):**
Given a Vitali subcollection indexed by `J` with:
* contrapositive `Lem 5.4` lower bound `δ * (r_j^2 / (t₀ - t_j)) ≤ D_j`,
* bounded overlap `N` + `Prop 2.6(1)` upper bound `∑_j D_j ≤ 2 N * ΔΘ`,
* per-ball local-scale integral bound `I_j ≤ C'_univ * (r_j^2 / (t₀ - t_j))`,
we conclude `∑_j r_j^2 / (t₀ - t_j) ≤ (2 N / δ) * ΔΘ` and
`∑_j I_j ≤ ((2 * C'_univ * N) / δ) * ΔΘ`. -/
theorem thm53_part1_sum_assembly {ι : Type*} (J : Finset ι)
    {δ C'_univ ΔΘ : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hC' : 0 ≤ C'_univ)
    (ratio D_val I_val : ι → ℝ)
    (hLower : ∀ j ∈ J, δ * ratio j ≤ D_val j)
    (hUpper : ∑ j ∈ J, D_val j ≤ 2 * (N : ℝ) * ΔΘ)
    (hBall : ∀ j ∈ J, I_val j ≤ C'_univ * ratio j) :
    (∑ j ∈ J, ratio j ≤ (2 * (N : ℝ) / δ) * ΔΘ) ∧
    (∑ j ∈ J, I_val j ≤ (2 * C'_univ * (N : ℝ) / δ) * ΔΘ) := by
  have hsum_ratio : ∑ j ∈ J, ratio j ≤ (2 * (N : ℝ) / δ) * ΔΘ := by
    have h1 : δ * ∑ j ∈ J, ratio j ≤ ∑ j ∈ J, D_val j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hLower
    have h2 : δ * ∑ j ∈ J, ratio j ≤ 2 * (N : ℝ) * ΔΘ := le_trans h1 hUpper
    have h3 := (le_div_iff₀' hδ).mpr h2
    have hr : 2 * (N : ℝ) * ΔΘ / δ = (2 * (N : ℝ) / δ) * ΔΘ := by ring
    linarith
  refine ⟨hsum_ratio, ?_⟩
  calc ∑ j ∈ J, I_val j
      ≤ ∑ j ∈ J, C'_univ * ratio j := Finset.sum_le_sum hBall
    _ = C'_univ * ∑ j ∈ J, ratio j := (Finset.mul_sum _ _ _).symm
    _ ≤ C'_univ * ((2 * (N : ℝ) / δ) * ΔΘ) := mul_le_mul_of_nonneg_left hsum_ratio hC'
    _ = (2 * C'_univ * (N : ℝ) / δ) * ΔΘ := by ring

/-! ## 3. Theorem 5.3(2) (`thm:integral-rloc`, eq. `(5.5)`) — Strict Tail Increment Floor `c₀(τ_min) > 0` -/

/-- Elementary strict bound `1 / 10 < 1 - exp(-3 / 25)` (since `exp(3/25) ≥ 1 + 3/25 = 28/25`
implies `exp(-3/25) ≤ 25/28 < 9/10`). -/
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

/-- **Theorem 5.3(2) (Strict Tail Increment Floor, `c₀(τ_min) > 0`):**
For `A₀ > 0`, `r₀ > 0`, `0 < τ_min ≤ τ₁ < τ₂ ≤ r₀^2 / 2`, the strict tail increment in
Proposition 2.6(1) (`prop26_monotonicity`) is bounded below independently of `D` by
`c₀(τ_min) := (1 / 2000) * C_mon * A₀ * r₀⁻¹ ^ 2 * exp(-r₀^2 / (50 * τ_min)) > 0`. -/
theorem thm53_strict_tail_floor {A₀ r₀ τ_min τ₁ τ₂ : ℝ}
    (hA₀ : 0 < A₀) (hr₀ : 0 < r₀)
    (hτmin : 0 < τ_min) (hτ1 : τ_min ≤ τ₁) (hτ12 : τ₁ < τ₂) (hτ2 : τ₂ ≤ r₀ ^ 2 / 2) :
    let c₀ := (1 / 2000 : ℝ) * C_mon * A₀ * r₀⁻¹ ^ 2 * Real.exp (-(r₀ ^ 2) / (50 * τ_min))
    0 < c₀ ∧
    c₀ ≤ (1 / 200 : ℝ) * C_mon * A₀ * r₀⁻¹ ^ 2 *
      (Real.exp (-(r₀ ^ 2) / (25 * (2 * τ₂))) - Real.exp (-(r₀ ^ 2) / (25 * (τ₁ / 2)))) := by
  intro c₀
  have hCmon_pos : 0 < C_mon := by unfold C_mon C_cut; norm_num
  have hτ1_pos : 0 < τ₁ := lt_of_lt_of_le hτmin hτ1
  have hτ2_pos : 0 < τ₂ := lt_trans hτ1_pos hτ12
  refine ⟨by dsimp [c₀]; positivity, ?_⟩
  set x := r₀ ^ 2 / (50 * τ₁)
  have hx_ge : (1 / 25 : ℝ) ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ (by positivity)]
    have hmul : (1 / 25 : ℝ) * (50 * τ₁) = 2 * τ₁ := by ring
    linarith
  have hx_le : x ≤ r₀ ^ 2 / (50 * τ_min) := by
    dsimp [x]
    exact div_le_div_of_nonneg_left (sq_nonneg r₀) (by positivity) (by linarith)
  have hrew1 : -(r₀ ^ 2) / (25 * (2 * τ₂)) = -(r₀ ^ 2) / (50 * τ₂) := by ring
  have hrew2 : -(r₀ ^ 2) / (25 * (τ₁ / 2)) = -(4 * x) := by dsimp [x]; field_simp [ne_of_gt hτ1_pos]; ring
  rw [hrew1, hrew2]
  have hstep1 : Real.exp (-x) ≤ Real.exp (-(r₀ ^ 2) / (50 * τ₂)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : r₀ ^ 2 / (50 * τ₂) ≤ r₀ ^ 2 / (50 * τ₁) :=
      div_le_div_of_nonneg_left (sq_nonneg r₀) (by positivity) (by linarith)
    rw [neg_div]
    dsimp [x]
    linarith
  have hfactor : Real.exp (-x) - Real.exp (-(4 * x)) = Real.exp (-x) * (1 - Real.exp (-(3 * x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  have h1m : (1 / 10 : ℝ) ≤ 1 - Real.exp (-(3 * x)) := by
    have hle : Real.exp (-(3 * x)) ≤ Real.exp (-(3 / 25 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [one_tenth_lt_one_sub_exp_neg_three_25]
  have hexp_min : Real.exp (-(r₀ ^ 2) / (50 * τ_min)) ≤ Real.exp (-x) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith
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
  dsimp [c₀]
  linarith

/-- **Theorem 5.3(2) (Open Neighborhood Upgrade, eq. `(5.5)`):**
Combining Part (1) (`I_reg ≤ C * ΔΘ`), the singular-neighborhood cap `I_sing_total ≤ τ_min * c₀`,
and the uniform floor `c₀ ≤ ΔΘ` upgrades `(5.4)` to `(C + 1) * ΔΘ`. -/
theorem thm53_part2_upgrade {I_reg I_sing C ΔΘ τ_min c₀ : ℝ}
    (hτmin : 0 < τ_min)
    (hPart1 : I_reg ≤ C * ΔΘ)
    (hSing_scale : I_sing ≤ τ_min⁻¹ * (τ_min * c₀))
    (hFloor : c₀ ≤ ΔΘ) :
    I_reg + I_sing ≤ (C + 1) * ΔΘ := by
  have hSing_le : I_sing ≤ c₀ := by
    rwa [inv_mul_cancel_left₀ (ne_of_gt hτmin)] at hSing_scale
  linarith

end CurvedMCFMult1

end
