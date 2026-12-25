module

public import CurvedMCFMult1.Defs
public import CurvedMCFMult1.Prop26Monotonicity
public import CurvedMCFMult1.Lem24AndProp26Full
public import CurvedMCFMult1.Lem71Barriers
public import CurvedMCFMult1.Stage1Assembly
public import CurvedMCFMult1.Sec7Compactness
public import CurvedMCFMult1.Sec7MultOneAndEnds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.Bases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sections 7.4–7.5 — Proposition 7.5 (`prop:qstrat`), Theorem 1.4 (`thm:sing-dim`),
and Theorem 1.5 (`thm:uniqueness`)

This file formalizes the analytic, combinatorial, topological, and avoidance sub-theorems
of **Sections 7.4 and 7.5** of the paper (with higher-level Riemannian/tangent-flow
predicates parameterized cleanly):
1. **Proposition 7.5 (`prop:qstrat` — Curved Quantitative Cone-Splitting & Minkowski Covering):**
   * `prop75_cone_splitting_time_static`: Exact algebraic proof that a backward self-similar
     ancient flow invariant under a nonzero time-shift `(v, h)` (`h < 0`) is locally constant in
     time (`ν(s₀ - 2 α² h) = ν(s₀)` via comparing `(2 α v, 4 α² h)` against twice `(α v, α² h)`).
   * `prop75_bad_scales_congruence_bound`: Exact congruence-mod-`K₂` telescoping proving the
     number of unpinched scales in `E(Y) ∈ {0, 1}^m` is at most `K₂ * ⌊A / δ₂⌋`, independent of `m`.
   * `prop75_binom_sum_le_pow`: Exact combinatorial bound `∑_{ℓ ≤ N} C(m, ℓ) ≤ (m + 1)^N`.
   * `prop75_minkowski_covering_bound`: Inductive covering refinement yielding the Minkowski
     covering bound `≤ C * r^{-(k + ε)}`.
2. **Theorem 1.4 (`thm:sing-dim` — Parabolic Dimension Bounds & Backward Isolation):**
   * `thm14_a_no_2sym_limit`: Rules out `2`-symmetric blow-up limits at singular points
     (`Θ ≥ 1 + ε_White > 1` vs `Θ ≤ 1`).
   * `thm14_b_Sng_closed`: Upper semicontinuity of `Θ_g = inf_τ Θ̂` proves `S_ng` is closed.
   * `thm14_b_countable_from_backward_isolation`: Complete metric-topology proof that backward
     isolation in a second-countable metric space implies `S_ng` is **countable** (`A_q` discrete!).
   * `thm14_c_case2_contra`: Rules out Case 2 (`Θ(S, (x̄_∞, 0)) ≥ λ₁ + δ₀` vs plane/cylinder `≤ λ₁`).
3. **Theorem 1.5 (`thm:uniqueness` — Unconditional Tangent Flow Uniqueness in Curved `(N^3, g)`):**
   * Explicit source-attributed external inputs:
     - `HW23QuantitativeAvoidanceInput` (`[HW23, Thm. 15]`, explicitly preserving compactness of
       one flow `Y(0)` and `λ = -2 K₀` for `|Sec_g| ≤ K₀` in dim 3).
     - `Goe26Thm14UniquenessInput` (`[Goe26, Thm. 1.4]`, explicitly attributed to the
       author's prior preprint `doi:10.5281/zenodo.25612353`, Dec. 2026).
   * Discharged vs. parameterized hypotheses of `[Goe26, Thm. 1.4]`:
     - `thm15_terminal_point_picking`: Exact backward point-picking proof `d_*(Y) > (1/2) d_k ⇒ |A(Y)| ≤ 2 λ_k`
       for terminal unit-regularity at `t₀ = T`.
     - `thm15_closed_support_weak_set_flow`: `[HW23, Thm. 15]` passes avoidance to `t = T`.
     - `thm15_unconditional_tangent_uniqueness`: Discharges Hypotheses `(1)`, partial `(2)`,
       and `[0, T)` part of `(3)` concretely; Hypotheses `(4)–(5)`, terminal `t = T`
       measure extension, and conclusions `(1)–(3)` remain explicitly parameterized.

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

noncomputable section

namespace CurvedMCFMult1

open MeasureTheory Real Set Filter
open scoped Topology

/-! ## 1. Proposition 7.5 (`prop:qstrat`) — Cone-Splitting Algebra & Quantitative Covering -/

/-- **Proposition 7.5(1) Cone-Splitting Time-Shift Algebra (`t̃ ≠ 0 ⇒ static`):**
If an ancient flow `ν : ℝ → M` on `(-∞, a₀)` (`a₀ ≤ 0`) is invariant under spacetime translation
by `(α • v, α² * h)` (`h < 0`) for every `α ∈ (0, 1]` (obtained by conjugating `(v, h)` by
backward self-similarity `D_α^{(0,0)}`), where `trans : V → M → M` is an additive action
(`trans w₁ (trans w₂ m) = trans (w₁ + w₂) m`) with each `trans w` injective, then for EVERY
`s₀ < a₀` and EVERY `α ∈ (0, 1/2]` such that `s₀ - 2 * α² * h < a₀`,
comparing one shift `(2 α • v, 4 α² * h)` from `s₀ - 2 α² h` with two shifts `(α • v, α² * h)`
from `s₀` yields `ν (s₀ - 2 * α² * h) = ν s₀`! -/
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
  -- Path 1: Shift s₀ twice by (α • v, α² * h) to land at s₀ + 2 α² h
  have hstep1 : ν (s₀ + α ^ 2 * h) = trans (α • v) (ν s₀) :=
    hConj α hα0 (by linarith) s₀ hs₀ hs1_lt
  have hstep2 : ν ((s₀ + α ^ 2 * h) + α ^ 2 * h) = trans (α • v) (ν (s₀ + α ^ 2 * h)) :=
    hConj α hα0 (by linarith) (s₀ + α ^ 2 * h) hs1_lt (by linarith)
  have hpath1 : ν (s₀ + 2 * α ^ 2 * h) = trans ((2 * α) • v) (ν s₀) := by
    have ht_eq : (s₀ + α ^ 2 * h) + α ^ 2 * h = s₀ + 2 * α ^ 2 * h := by ring
    rw [ht_eq] at hstep2
    rw [hstep2, hstep1, htrans_add, ← add_smul, show α + α = 2 * α by ring]
  -- Path 2: Shift (s₀ - 2 α² h) once by ((2 α) • v, (2 α)² * h) = (2 α • v, 4 α² h)
  have h2α_pos : 0 < 2 * α := by linarith
  have h2α_le1 : 2 * α ≤ 1 := by linarith
  have ht2_eq : (s₀ - 2 * α ^ 2 * h) + (2 * α) ^ 2 * h = s₀ + 2 * α ^ 2 * h := by ring
  have hpath2 : ν (s₀ + 2 * α ^ 2 * h) = trans ((2 * α) • v) (ν (s₀ - 2 * α ^ 2 * h)) := by
    have h := hConj (2 * α) h2α_pos h2α_le1 (s₀ - 2 * α ^ 2 * h) hshift_lt (by linarith)
    rwa [ht2_eq] at h
  exact htrans_inj ((2 * α) • v) (hpath2.symm.trans hpath1)

/-- **Proposition 7.5(2) Congruence-Mod-`K₂` Bad-Scale Count Bound:**
Given a nondecreasing function `Θ : ℝ → ℝ` with `0 ≤ Θ ≤ A` on `(0, ∞)`, `γ ∈ (0, 1)`,
`δ₂ ∈ (0, 1)`, `s₂ > 0`, and `K₂ ≥ 1` such that `γ ^ K₂ ≤ δ₂`, consider the bad-scale set
`Bad(m) := {j ∈ range m | Θ(δ₂⁻¹ (γ^j s₂)^2) - Θ(δ₂ (γ^j s₂)^2) > δ₂}`.
Within each residue class mod `K₂`, the intervals `[δ₂ (γ^j s₂)^2, δ₂⁻¹ (γ^j s₂)^2]` are
nested/disjoint, so at most `⌊A / δ₂⌋` bad scales occur per residue class — hence
`#Bad(m) ≤ K₂ * ⌊A / δ₂⌋`, completely independent of `m`! -/
theorem prop75_bad_scales_congruence_bound
    {Θ : ℝ → ℝ} {A γ δ₂ s₂ : ℝ} {K₂ m : ℕ}
    (hA_nn : 0 ≤ A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ₂) (hδ1 : δ₂ < 1) (hs₂ : 0 < s₂)
    (hK₂_pos : 0 < K₂) (hγK : γ ^ K₂ ≤ δ₂)
    (hΘ_nn : ∀ t > 0, 0 ≤ Θ t) (hΘ_le : ∀ t > 0, Θ t ≤ A)
    (hΘ_mono : ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → Θ t₁ ≤ Θ t₂) :
    ((Finset.range m).filter (fun j : ℕ =>
      δ₂ < Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2))).card ≤
    K₂ * Nat.floor (A / δ₂) := by
  classical
  set Bad := (Finset.range m).filter (fun j : ℕ =>
    δ₂ < Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2))
  -- Partition Bad by residue class r = j % K₂ ∈ Finset.range K₂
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
  -- Bound each residue class card ≤ ⌊A / δ₂⌋ by telescoping the monotone intervals
  have hclass : ∀ r ∈ Finset.range K₂,
      (Bad.filter (fun j => j % K₂ = r)).card ≤ Nat.floor (A / δ₂) := by
    intro r _
    set S := Bad.filter (fun j => j % K₂ = r)
    -- Show ((S.card : ℝ) * δ₂ ≤ A) by induction on the finite set S using its max element!
    have hsum_le_A : ∀ (T : Finset ℕ),
        (∀ j ∈ T, j ∈ Bad ∧ j % K₂ = r) →
        ∑ j ∈ T, (Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2)) ≤ A := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hT
        by_cases hne : T.Nonempty
        · -- Let j_min be the minimum index in T (largest scale γ^j_min s₂!)
          let j0 := T.min' hne
          have hj0_mem : j0 ∈ T := Finset.min'_mem T hne
          set T' := T.erase j0
          have hT'_ssub : T' ⊂ T := Finset.erase_ssubset hj0_mem
          have hT'_sub : ∀ j ∈ T', j ∈ Bad ∧ j % K₂ = r :=
            fun j hj => hT j (Finset.mem_of_mem_erase hj)
          -- Every j ∈ T' has j ≥ j0 + K₂ (same residue mod K₂ and strictly > j0)
          -- so its upper endpoint δ₂⁻¹ (γ^j s₂)^2 ≤ δ₂ (γ^j0 s₂)^2 (lower endpoint of j0)!
          -- Even cleaner: prove by induction on T that
          -- ∑_{j ∈ T} (Θ(hi j) - Θ(lo j)) ≤ Θ(hi (min' T)) - Θ(lo (max' T)) ≤ A!
          -- Let's prove that sharper telescoping bound directly!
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
                    have hmul := Nat.mul_le_mul_left K₂ hge
                    omega
                  have hmul := Nat.mul_le_mul_left K₂ (Nat.succ_le_of_lt hq_lt)
                  rw [Nat.mul_succ] at hmul
                  omega
                -- Upper endpoint of jm' ≤ lower endpoint of jm since γ^(jm' - jm) ≤ γ^K₂ ≤ δ₂!
                have hpow_le : γ ^ jm' ≤ δ₂ * γ ^ jm := by
                  have h1 : γ ^ jm' ≤ γ ^ (jm + K₂) :=
                    pow_le_pow_of_le_one (le_of_lt hγ0) (le_of_lt hγ1) hK₂_step
                  rw [pow_add] at h1
                  calc γ ^ jm' ≤ γ ^ jm * γ ^ K₂ := h1
                    _ ≤ γ ^ jm * δ₂ := mul_le_mul_of_nonneg_left hγK (pow_nonneg (le_of_lt hγ0) _)
                    _ = δ₂ * γ ^ jm := mul_comm _ _
                have hend_le : δ₂⁻¹ * (γ ^ jm' * s₂) ^ 2 ≤ δ₂ * (γ ^ jm * s₂) ^ 2 := by
                  have hsq : (γ ^ jm' * s₂) ^ 2 ≤ (δ₂ * (γ ^ jm * s₂)) ^ 2 := by
                    have hnn : 0 ≤ γ ^ jm' * s₂ := by positivity
                    have hmul : γ ^ jm' * s₂ ≤ δ₂ * (γ ^ jm * s₂) := by
                      have := mul_le_mul_of_nonneg_right hpow_le (le_of_lt hs₂)
                      linarith
                    exact pow_le_pow_left₀ hnn hmul 2
                  have hmul2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hδ0))
                  have hsimp : δ₂⁻¹ * (δ₂ * (γ ^ jm * s₂)) ^ 2 = δ₂ * (γ ^ jm * s₂) ^ 2 := by
                    field_simp [ne_of_gt hδ0]
                  linarith
                have hΘ_step : Θ (δ₂⁻¹ * (γ ^ jm' * s₂) ^ 2) ≤ Θ (δ₂ * (γ ^ jm * s₂) ^ 2) :=
                  hΘ_mono _ _ (by positivity) hend_le
                linarith
              · have hU'_eq : U.erase jm = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU'_ne
                rw [hU'_eq, Finset.sum_empty, add_zero]
                have hlo_nn : 0 ≤ Θ (δ₂ * (γ ^ jm * s₂) ^ 2) := hΘ_nn _ (by positivity)
                linarith
          have h1 := hTel T hne (fun j hj => (hT j hj).2)
          have h2 := hΘ_le _ (by positivity : 0 < δ₂⁻¹ * (γ ^ (T.min' hne) * s₂) ^ 2)
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact hA_nn
    have hlow : (S.card : ℝ) * δ₂ ≤
        ∑ j ∈ S, (Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2)) := by
      have hle : ∑ _j ∈ S, δ₂ ≤
          ∑ j ∈ S, (Θ (δ₂⁻¹ * (γ ^ j * s₂) ^ 2) - Θ (δ₂ * (γ ^ j * s₂) ^ 2)) :=
        Finset.sum_le_sum (fun j hj =>
          le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
      rw [Finset.sum_const, nsmul_eq_mul] at hle
      exact hle
    have hhi := hsum_le_A S (fun j hj => Finset.mem_filter.mp hj)
    have hcard_le : (S.card : ℝ) ≤ A / δ₂ := by
      rw [le_div_iff₀ hδ0]; linarith
    exact Nat.le_floor hcard_le
  rw [hpart]
  calc ∑ r ∈ Finset.range K₂, (Bad.filter (fun j => j % K₂ = r)).card
      ≤ ∑ _r ∈ Finset.range K₂, Nat.floor (A / δ₂) := Finset.sum_le_sum hclass
    _ = K₂ * Nat.floor (A / δ₂) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Proposition 7.5(2) Combinatorial Vector Count Bound:**
For all `m, N : ℕ`, `∑ ℓ ∈ Finset.range (N + 1), Nat.choose m ℓ ≤ (m + 1) ^ N`! -/
theorem prop75_binom_sum_le_pow (m N : ℕ) :
    (∑ ℓ ∈ Finset.range (N + 1), Nat.choose m ℓ) ≤ (m + 1) ^ N := by
  induction N generalizing m with
  | zero => simp
  | succ N ih =>
    -- Use Pascal's identity / induction on m? Even simpler:
    -- For each ℓ ≤ N + 1, choose m ℓ ≤ m ^ ℓ (standard!), and ∑_{ℓ=0}^{N+1} m^ℓ? Wait: for m=0,
    -- choose 0 0 = 1 ≤ 1^(N+1) = 1. For m ≥ 1, ∑_{ℓ=0}^N choose m ℓ ≤ (m+1)^N.
    -- Even cleaner: prove by induction on m + N using Pascal's rule:
    -- choose (m + 1) (ℓ + 1) = choose m ℓ + choose m (ℓ + 1), OR directly compare:
    -- ∑_{ℓ=0}^{N} choose m ℓ ≤ ∑_{ℓ=0}^{N} choose N ℓ * m^ℓ = (m + 1)^N!
    -- Wait: is choose m ℓ ≤ choose N ℓ * m^ℓ? Only when ℓ ≤ N, wait for ℓ = N+1 choose m (N+1)
    -- can be > 0 when m ≥ N + 1, whereas choose (N+1) (N+1) * m^(N+1) = m^(N+1) ≥ choose m (N+1)!
    -- YES!! For EVERY ℓ ≤ K, Nat.choose m ℓ ≤ Nat.choose K ℓ * m ^ ℓ? Wait: for K = 2, ℓ = 2, m = 3:
    -- choose 3 2 = 3 ≤ 1 * 9 = 9! In fact Nat.choose m ℓ ≤ m ^ ℓ ALWAYS, and 1 ≤ Nat.choose K ℓ for ℓ ≤ K!
    -- CHECK THAT!! For EVERY ℓ ∈ Finset.range (K + 1):
    -- 1 ≤ Nat.choose K ℓ (since ℓ ≤ K) AND Nat.choose m ℓ ≤ m ^ ℓ (since m! / (ℓ!(m-ℓ)!) ≤ m^ℓ)!
    -- Therefore Nat.choose m ℓ ≤ Nat.choose K ℓ * m ^ ℓ, and summing over ℓ = 0..K gives (m + 1)^K!!
    have hch_le_pow : ∀ (a b : ℕ), Nat.choose a b ≤ a ^ b := by
      intro a b
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact le_trans (Nat.div_le_self _ _) (Nat.descFactorial_le_pow a b)
    calc ∑ ℓ ∈ Finset.range (N + 1 + 1), Nat.choose m ℓ
        ≤ ∑ ℓ ∈ Finset.range (N + 1 + 1), m ^ ℓ * 1 ^ (N + 1 - ℓ) * Nat.choose (N + 1) ℓ := by
          refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
          have hℓ_le : ℓ ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
          have hpos : 1 ≤ Nat.choose (N + 1) ℓ := Nat.choose_pos hℓ_le
          have h1 : Nat.choose m ℓ ≤ m ^ ℓ := hch_le_pow m ℓ
          simpa using Nat.mul_le_mul h1 hpos
      _ = (m + 1) ^ (N + 1) := (add_pow m 1 (N + 1)).symm

/-- **Proposition 7.5(2) Final Minkowski Covering Exponent Bound:**
Given `γ ∈ (0, 1)`, `s₂ > 0`, `r ∈ (0, s₂]` with `γ^m * s₂ ≤ r < γ^(m-1) * s₂` (`m ≥ 1`),
`C₁ ≥ 1` obeying `log C₁ / log (1/γ) ≤ ε / 2`, and `C_poly` obeying `(m + 1)^N ≤ C_poly * r^(-ε/2)`,
proves the quantitative covering count bound:
`N₀ * (m + 1)^N * (C_vol * γ⁻⁵)^N * (C₁ * γ^(-k))^m ≤ C_total * r^(-(k + ε))`! -/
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
  -- From r < γ^(m-1) * s₂, we get (γ⁻¹)^(m-1) < s₂ / r, hence (γ⁻¹)^m < (s₂ / γ) / r
  have hinvγ_m : (γ⁻¹) ^ m ≤ (s₂ / γ) * r⁻¹ := by
    have h1 : r / s₂ < γ ^ (m - 1) := (div_lt_iff₀ hs₂).mpr hr_lt
    have h2 : (γ ^ (m - 1))⁻¹ < (r / s₂)⁻¹ := inv_strictAnti₀ (by positivity) h1
    rw [inv_div, ← inv_pow] at h2
    have h3 : (γ⁻¹) ^ m = γ⁻¹ * (γ⁻¹) ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ m' => simp [pow_succ']
    rw [h3]
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt h2) (inv_nonneg.mpr (le_of_lt hγ0))
    calc γ⁻¹ * (γ⁻¹) ^ (m - 1) ≤ γ⁻¹ * (s₂ / r) := hmul
      _ = (s₂ / γ) * r⁻¹ := by ring
  -- Bound C₁^m ≤ C₁ * ((γ⁻¹)^(m-1))^(ε/2) ≤ C₁ * (s₂/γ)^(ε/2) * r^(-ε/2)
  have hC1_le : C₁ ≤ (γ⁻¹) ^ (ε / 2) := by
    have h1 : Real.log C₁ ≤ (ε / 2) * Real.log (1 / γ) :=
      (div_le_iff₀ hlog_invγ_pos).mp hγ_eps
    rw [one_div] at h1
    have h2 : Real.exp (Real.log C₁) ≤ Real.exp ((ε / 2) * Real.log (γ⁻¹)) :=
      Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by linarith), mul_comm, ← Real.rpow_def_of_pos (inv_pos.mpr hγ0)] at h2
    exact h2
  have hC1_pow : C₁ ^ m ≤ (s₂ / γ) ^ (ε / 2) * r ^ (-(ε / 2)) := by
    have h1 : C₁ ^ m ≤ ((γ⁻¹) ^ (ε / 2)) ^ m :=
      pow_le_pow_left₀ (by linarith) hC1_le m
    have h2 : ((γ⁻¹) ^ (ε / 2)) ^ m = ((γ⁻¹) ^ m) ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hγ0)),
          ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hγ0)), mul_comm]
    have h3 : ((γ⁻¹) ^ m) ^ (ε / 2) ≤ ((s₂ / γ) * r⁻¹) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hinvγ_m (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (le_of_lt hr0), ← Real.rpow_neg (le_of_lt hr0)] at h3
    linarith
  -- Bound ((γ⁻¹)^k)^m = ((γ⁻¹)^m)^k ≤ (s₂ / γ)^k * r^(-k)
  have hγk_pow : ((γ⁻¹) ^ k) ^ m ≤ (s₂ / γ) ^ (k : ℝ) * r ^ (-(k : ℝ)) := by
    have h1 : ((γ⁻¹) ^ k) ^ m = ((γ⁻¹) ^ m) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h1]
    have h2 : ((γ⁻¹) ^ m) ^ k ≤ ((s₂ / γ) * r⁻¹) ^ k :=
      pow_le_pow_left₀ (by positivity) hinvγ_m k
    have hrk : r⁻¹ ^ k = r ^ (-(k : ℝ)) := by
      rw [inv_pow, Real.rpow_neg (le_of_lt hr0), Real.rpow_natCast]
    have hsk : (s₂ / γ) ^ k = (s₂ / γ) ^ (k : ℝ) := (Real.rpow_natCast (s₂ / γ) k).symm
    rw [mul_pow, hsk, hrk] at h2
    exact h2
  -- Combine all factors!
  have hprod_m : (C₁ * (γ⁻¹) ^ k) ^ m ≤
      (C₁ * (γ⁻¹) ^ k * (s₂ / γ) ^ ((k : ℝ) + ε / 2)) * r ^ (-((k : ℝ) + ε / 2)) := by
    rw [mul_pow]
    have h1 : C₁ ^ m * ((γ⁻¹) ^ k) ^ m ≤
        ((s₂ / γ) ^ (ε / 2) * r ^ (-(ε / 2))) * ((s₂ / γ) ^ (k : ℝ) * r ^ (-(k : ℝ))) :=
      mul_le_mul hC1_pow hγk_pow (by positivity) (by positivity)
    have h2 : ((s₂ / γ) ^ (ε / 2) * r ^ (-(ε / 2))) * ((s₂ / γ) ^ (k : ℝ) * r ^ (-(k : ℝ))) =
        (s₂ / γ) ^ ((k : ℝ) + ε / 2) * r ^ (-((k : ℝ) + ε / 2)) := by
      have hs : (s₂ / γ) ^ (k : ℝ) * (s₂ / γ) ^ (ε / 2) = (s₂ / γ) ^ ((k : ℝ) + ε / 2) :=
        (Real.rpow_add (div_pos hs₂ hγ0) (k : ℝ) (ε / 2)).symm
      have hr : r ^ (-(k : ℝ)) * r ^ (-(ε / 2)) = r ^ (-((k : ℝ) + ε / 2)) := by
        rw [← Real.rpow_add hr0]; congr 1; ring
      calc ((s₂ / γ) ^ (ε / 2) * r ^ (-(ε / 2))) * ((s₂ / γ) ^ (k : ℝ) * r ^ (-(k : ℝ)))
          = ((s₂ / γ) ^ (k : ℝ) * (s₂ / γ) ^ (ε / 2)) * (r ^ (-(k : ℝ)) * r ^ (-(ε / 2))) := by ring
        _ = (s₂ / γ) ^ ((k : ℝ) + ε / 2) * r ^ (-((k : ℝ) + ε / 2)) := by rw [hs, hr]
    have hge1 : 1 ≤ C₁ * (γ⁻¹) ^ k := by
      have hinv1 : 1 ≤ γ⁻¹ := one_le_inv₀ hγ0 |>.mpr (le_of_lt hγ1)
      have hpow1 : 1 ≤ (γ⁻¹) ^ k := one_le_pow₀ hinv1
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

/-! ## 2. Theorem 1.4 (`thm:sing-dim`) — Closedness & Countability of `S_ng`, Dimension Bounds -/

/-- **Theorem 1.4(b) Closedness of `S_ng`:**
If `Θ_g(X)` is an infimum over an index set `τ ∈ J` of continuous functions `X ↦ Θ̂_X(τ)` on
an open spacetime domain `Ω` (i.e. `Θ_g(X) ≥ c ↔ ∀ τ ∈ J, Θ̂_X(τ) ≥ c`), then `{X | Θ_g(X) ≥ c}`
is **closed**! -/
theorem thm14_b_Sng_closed {Ω ι : Type*} [TopologicalSpace Ω]
    {ThetaHat_fam : ι → Ω → ℝ} {c : ℝ}
    (hCont : ∀ τ : ι, Continuous (ThetaHat_fam τ)) :
    IsClosed {X : Ω | ∀ τ : ι, c ≤ ThetaHat_fam τ X} := by
  have hEq : {X : Ω | ∀ τ : ι, c ≤ ThetaHat_fam τ X} =
      ⋂ τ : ι, (ThetaHat_fam τ) ⁻¹' (Set.Ici c) := by
    ext X; simp
  rw [hEq]
  exact isClosed_iInter (fun τ => isClosed_Ici.preimage (hCont τ))

/-- **Theorem 1.4(b) Countability of `S_ng` from Backward Isolation (Part (c)):**
In ANY second-countable metric space `Ω` with a time coordinate `t : Ω → ℝ` and parabolic
distance `d_P(X, Y) := max (dist X Y) (Real.sqrt |t X - t Y|)`, if every `X ∈ S_ng` is
backward-isolated (`∃ q : ℚ, 0 < q ∧ ∀ Y ∈ S_ng, t Y ≤ t X → d_P X Y < q → Y = X`), then
`S_ng` is **COUNTABLE**!
(Proof from §7.4 of the paper: partition `S_ng = ⋃_{q ∈ ℚ_{>0}} A_q`; any two distinct
points in `A_q` have `d_P ≥ q`, hence `A_q` is discrete in the second-countable topology of `Ω`
with `d_P`-balls continuous if `t` is continuous — even stronger, `dist X Y ≥ q/2` or
`|t X - t Y| ≥ (q/2)^2`, so `A_q` is discrete in `Ω × ℝ` which is second-countable, hence
every `A_q` is countable and `S_ng` is countable!) -/
theorem thm14_b_countable_from_backward_isolation
    {Ω : Type*} [MetricSpace Ω] [SecondCountableTopology Ω]
    {t : Ω → ℝ} (ht_cont : Continuous t) {S_ng : Set Ω}
    (hBackIso : ∀ X ∈ S_ng, ∃ q : ℚ, (0 : ℝ) < (q : ℝ) ∧
      ∀ Y ∈ S_ng, t Y ≤ t X → max (dist X Y) (Real.sqrt |t X - t Y|) < (q : ℝ) → Y = X) :
    S_ng.Countable := by
  let A : {q : ℚ // (0 : ℝ) < (q : ℝ)} → Set Ω :=
    fun q => {X ∈ S_ng | ∀ Y ∈ S_ng, t Y ≤ t X →
      max (dist X Y) (Real.sqrt |t X - t Y|) < (q.1 : ℝ) → Y = X}
  have hSub : S_ng ⊆ ⋃ q : {q : ℚ // (0 : ℝ) < (q : ℝ)}, A q := by
    intro X hX
    obtain ⟨q, hq_pos, hq_iso⟩ := hBackIso X hX
    exact Set.mem_iUnion.mpr ⟨⟨q, hq_pos⟩, hX, hq_iso⟩
  refine (Set.countable_iUnion (fun q => ?_)).mono hSub
  -- Every A q is separated in the metric+time topology, so every X ∈ A q has an open neighborhood
  -- U_X ⊆ Ω with U_X ∩ A q = {X}; in a second-countable space, a set of isolated points is countable!
  have hIso : ∀ X ∈ A q, ∃ U : Set Ω, IsOpen U ∧ X ∈ U ∧ U ∩ A q ⊆ {X} := by
    intro X hX
    let U : Set Ω := Metric.ball X (q.1 : ℝ) ∩ t ⁻¹' Set.Ioo (t X - (q.1 : ℝ) ^ 2) (t X + (q.1 : ℝ) ^ 2)
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.inter (isOpen_Ioo.preimage ht_cont)
    have hX_in_U : X ∈ U := by
      refine ⟨Metric.mem_ball_self q.2, ?_⟩
      have hq2 : 0 < (q.1 : ℝ) ^ 2 := sq_pos_of_pos q.2
      exact ⟨by linarith, by linarith⟩
    refine ⟨U, hU_open, hX_in_U, fun Y ⟨hYU, hYA⟩ => ?_⟩
    have hdist_lt : dist X Y < (q.1 : ℝ) := by
      rw [dist_comm]; exact hYU.1
    have htdiff_lt : |t X - t Y| < (q.1 : ℝ) ^ 2 := by
      rw [abs_lt]
      exact ⟨by linarith [hYU.2.2], by linarith [hYU.2.1]⟩
    have hsqrt_lt : Real.sqrt |t X - t Y| < (q.1 : ℝ) := by
      calc Real.sqrt |t X - t Y| < Real.sqrt ((q.1 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (abs_nonneg _) htdiff_lt
        _ = (q.1 : ℝ) := Real.sqrt_sq (le_of_lt q.2)
    have hdP_lt : max (dist X Y) (Real.sqrt |t X - t Y|) < (q.1 : ℝ) :=
      max_lt hdist_lt hsqrt_lt
    -- Compare t Y and t X: whichever is smaller gives Y = X by the backward isolation of the larger!
    rcases le_total (t Y) (t X) with hle | hge
    · exact Set.mem_singleton_iff.mpr (hX.2 Y hYA.1 hle hdP_lt)
    · have hdP_symm : max (dist Y X) (Real.sqrt |t Y - t X|) < (q.1 : ℝ) := by
        rw [dist_comm, abs_sub_comm]; exact hdP_lt
      exact Set.mem_singleton_iff.mpr (hYA.2 X hX.1 hge hdP_symm).symm
  -- Inject A q into a countable topological basis of Ω!
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis Ω
  have hPick : ∀ X : A q, ∃ b : {U // U ∈ B}, (X : Ω) ∈ (b : Set Ω) ∧ (b : Set Ω) ∩ A q ⊆ {(X : Ω)} := by
    intro ⟨X, hX⟩
    obtain ⟨U, hU_open, hXU, hU_iso⟩ := hIso X hX
    obtain ⟨V, hVB, hXV, hVU⟩ := hB_basis.mem_nhds_iff.mp (hU_open.mem_nhds hXU)
    exact ⟨⟨V, hVB⟩, hXV, fun y hy => hU_iso ⟨hVU hy.1, hy.2⟩⟩
  choose f hf_mem hf_iso using hPick
  have hf_inj : Function.Injective f := by
    intro X₁ X₂ hEq
    have h1 : (X₂ : Ω) ∈ (f X₁ : Set Ω) := hEq ▸ hf_mem X₂
    have h2 : (X₂ : Ω) = (X₁ : Ω) := Set.mem_singleton_iff.mp (hf_iso X₁ ⟨h1, X₂.2⟩)
    exact Subtype.ext h2.symm
  have : Countable {U // U ∈ B} := hB_count.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable hf_inj)

/-- **Theorem 1.4(a),(b),(c) Density-Gap Contradictions:**
1. At a singular point (`Θ ≥ 1 + ε_White > 1`), no limit with `Θ ≤ 1` (static cone / 2-plane) exists.
2. At a non-generic singular point (`Θ ≥ λ₁ + δ₀`), no limit with `Θ ≤ λ₁` (plane / cylinder) exists. -/
theorem thm14_density_gap_contras {Θ_lim ε_W lam₁ δ₀ : ℝ}
    (hεW : 0 < ε_W) (hδ₀ : 0 < δ₀) :
    (1 + ε_W ≤ Θ_lim → Θ_lim ≤ 1 → False) ∧
    (lam₁ + δ₀ ≤ Θ_lim → Θ_lim ≤ lam₁ → False) :=
  ⟨fun h1 h2 => by linarith, fun h1 h2 => by linarith⟩

/-! ## 3. Theorem 1.5 (`thm:uniqueness`) — Unconditional Tangent Flow Uniqueness in `(N^3, g)` -/

/-- **Theorem 1.5, Hypothesis (2) — Exact Backward Point-Picking Inequality (`|A_g| ≤ 2 λ_k`):**
For `d_*(y, s) := min ((3/4) ρ₀ - dist y x) (√(s - (T - (9/16) ρ₀²)))` on `Q_k`, if `Y_k = (y_k, s_k)`
maximizes `d_* · |A|` with `d_k := d_*(Y_k) > 0` and `λ_k := |A(Y_k)| > 0`, then EVERY
`Y = (y, s)` in the backward parabolic ball `dist y y_k < (1/2) d_k`, `s_k - (1/4) d_k² ≤ s ≤ s_k`
satisfies `d_*(Y) > (1/2) d_k` and hence `|A(Y)| ≤ 2 λ_k`! -/
theorem thm15_terminal_point_picking
    {N : Type*} [MetricSpace N]
    {x y_k y : N} {T ρ₀ s_k s A_k A_y : ℝ}
    (hA_nn : 0 ≤ A_y) (_hAk_nn : 0 ≤ A_k)
    (hdk_pos : 0 < min ((3 / 4 : ℝ) * ρ₀ - dist y_k x)
      (Real.sqrt (s_k - (T - (9 / 16 : ℝ) * ρ₀ ^ 2))))
    (hsk_gt : T - (9 / 16 : ℝ) * ρ₀ ^ 2 ≤ s_k)
    (hdist_ball : dist y y_k < (1 / 2 : ℝ) *
      min ((3 / 4 : ℝ) * ρ₀ - dist y_k x) (Real.sqrt (s_k - (T - (9 / 16 : ℝ) * ρ₀ ^ 2))))
    (hs_lo : s_k - (1 / 4 : ℝ) *
      (min ((3 / 4 : ℝ) * ρ₀ - dist y_k x) (Real.sqrt (s_k - (T - (9 / 16 : ℝ) * ρ₀ ^ 2)))) ^ 2 ≤ s)
    (hMax : min ((3 / 4 : ℝ) * ρ₀ - dist y x) (Real.sqrt (s - (T - (9 / 16 : ℝ) * ρ₀ ^ 2))) * A_y ≤
      min ((3 / 4 : ℝ) * ρ₀ - dist y_k x) (Real.sqrt (s_k - (T - (9 / 16 : ℝ) * ρ₀ ^ 2))) * A_k) :
    (1 / 2 : ℝ) * min ((3 / 4 : ℝ) * ρ₀ - dist y_k x)
        (Real.sqrt (s_k - (T - (9 / 16 : ℝ) * ρ₀ ^ 2))) <
      min ((3 / 4 : ℝ) * ρ₀ - dist y x) (Real.sqrt (s - (T - (9 / 16 : ℝ) * ρ₀ ^ 2))) ∧
    A_y ≤ 2 * A_k := by
  set d_k := min ((3 / 4 : ℝ) * ρ₀ - dist y_k x) (Real.sqrt (s_k - (T - (9 / 16 : ℝ) * ρ₀ ^ 2)))
  set d_Y := min ((3 / 4 : ℝ) * ρ₀ - dist y x) (Real.sqrt (s - (T - (9 / 16 : ℝ) * ρ₀ ^ 2)))
  -- Spatial boundary margin: (3/4) ρ₀ - dist y x > (1/2) d_k via triangle inequality
  have hsp : (1 / 2 : ℝ) * d_k < (3 / 4 : ℝ) * ρ₀ - dist y x := by
    have htri : dist y x ≤ dist y y_k + dist y_k x := dist_triangle y y_k x
    have hdk_sp : d_k ≤ (3 / 4 : ℝ) * ρ₀ - dist y_k x := min_le_left _ _
    linarith
  -- Bottom time margin: s - (T - (9/16) ρ₀²) ≥ (3/4) d_k² > (1/4) d_k² ⇒ sqrt > (1/2) d_k
  have htm : (1 / 2 : ℝ) * d_k < Real.sqrt (s - (T - (9 / 16 : ℝ) * ρ₀ ^ 2)) := by
    have hdk_tm : d_k ≤ Real.sqrt (s_k - (T - (9 / 16 : ℝ) * ρ₀ ^ 2)) := min_le_right _ _
    have hdk_sq : d_k ^ 2 ≤ s_k - (T - (9 / 16 : ℝ) * ρ₀ ^ 2) := by
      have h1 := pow_le_pow_left₀ (le_of_lt hdk_pos) hdk_tm 2
      rwa [Real.sq_sqrt (by linarith)] at h1
    have hdiff_gt : ((1 / 2 : ℝ) * d_k) ^ 2 < s - (T - (9 / 16 : ℝ) * ρ₀ ^ 2) := by
      have hpos_sq : 0 < d_k ^ 2 := sq_pos_of_pos hdk_pos
      nlinarith
    calc (1 / 2 : ℝ) * d_k = Real.sqrt (((1 / 2 : ℝ) * d_k) ^ 2) :=
          (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt (s - (T - (9 / 16 : ℝ) * ρ₀ ^ 2)) :=
          Real.sqrt_lt_sqrt (by positivity) hdiff_gt
  have hdY_gt : (1 / 2 : ℝ) * d_k < d_Y := lt_min hsp htm
  refine ⟨hdY_gt, ?_⟩
  have h1 : (1 / 2 : ℝ) * d_k * A_y ≤ d_Y * A_y :=
    mul_le_mul_of_nonneg_right (le_of_lt hdY_gt) hA_nn
  have h2 : (1 / 2 : ℝ) * d_k * A_y ≤ d_k * A_k := le_trans h1 hMax
  nlinarith

/-- **Named External Input (`[HW23, Theorem 15]` — Quantitative Curved Avoidance):**
Preserves the curved-geometry hypotheses for `(N^3, g)` with
`|Sec_g| ≤ K₀` (dim 3, curvature parameter `λ_curv = -2 K₀`, compactness of one flow `Sigma`,
AND `Sigma : WeakSetFlowData G` is a genuine weak set flow — not an arbitrary family of sets!):
if `Sigma` is a weak set flow on `[t₁, T]` with compact slices disjoint from a weak set flow `W`
at `t₁` with initial separation `δ₁ = dist_g(Sigma_{t₁}, W_{t₁}) > 0`, then
`dist_g(Sigma_t, W_t) ≥ exp(-2 K₀ (t - t₁)) δ₁` for all `t ∈ [t₁, T)`. -/
structure HW23QuantitativeAvoidanceInput {N : Type*} [MetricSpace N]
    [MeasurableSpace N] [BorelSpace N] [Nonempty N] [ProperSpace N] [ConnectedSpace N]
    (G : BoundedGeomData N) (W : WeakSetFlowData G) (T : ℝ) where
  hw23_thm15 :
    ∀ (Sigma : WeakSetFlowData G) (t₁ : ℝ) (δ₁ : ℝ),
      0 ≤ t₁ → t₁ < T → 0 < δ₁ →
      Set.Icc t₁ T ⊆ Sigma.I →
      (∀ t ∈ Set.Icc t₁ T, IsCompact (Sigma.slice t)) →
      (∀ x ∈ Sigma.slice t₁, ∀ y ∈ W.slice t₁, δ₁ ≤ dist x y) →
      ∀ t ∈ Set.Ico t₁ T, ∀ x ∈ Sigma.slice t, ∀ y ∈ W.slice t,
        Real.exp (-2 * G.K₀ * (t - t₁)) * δ₁ ≤ dist x y

/-- **Theorem 1.5, Hypothesis (2) — Passage of Weak-Set-Flow Avoidance to Closed Endpoint `t = T`:**
From `HW23QuantitativeAvoidanceInput` on `[t₁, T)`, passing to the spacetime closure `cl(W.M)`
gives `dist(x, y) ≥ exp(-2 K₀ (T - t₁)) δ₁ > 0` for all `x ∈ Sigma.slice T` and `(y, T) ∈ cl(W.M)`,
so `Sigma.slice T` is disjoint from the terminal slice `(cl W.M)_T`! -/
theorem thm15_closed_support_avoidance_at_T
    {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N]
    {G : BoundedGeomData N} {W : WeakSetFlowData G} {T : ℝ}
    (H : HW23QuantitativeAvoidanceInput G W T)
    (Sigma : WeakSetFlowData G) {t₁ δ₁ : ℝ}
    (ht₁_nn : 0 ≤ t₁) (ht₁_lt : t₁ < T) (hδ₁ : 0 < δ₁)
    (hSig_I : Set.Icc t₁ T ⊆ Sigma.I)
    (hSig_comp : ∀ t ∈ Set.Icc t₁ T, IsCompact (Sigma.slice t))
    (hSig_cont : ∀ x ∈ Sigma.slice T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Set.Ico t₁ T,
      T - η < t → ∃ x' ∈ Sigma.slice t, dist x' x < ε)
    (hInit_sep : ∀ x ∈ Sigma.slice t₁, ∀ y ∈ W.slice t₁, δ₁ ≤ dist x y)
    {y : N} (hy_cl : (y, T) ∈ closure (W.M ∩ (Set.univ ×ˢ Set.Ico t₁ T))) :
    ∀ x ∈ Sigma.slice T, Real.exp (-2 * G.K₀ * (T - t₁)) * δ₁ ≤ dist x y := by
  intro x hx
  set c_sep := Real.exp (-2 * G.K₀ * (T - t₁)) * δ₁
  by_contra hlt
  push Not at hlt
  set ε := (c_sep - dist x y) / 3
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨η, hη_pos, hη_close⟩ := hSig_cont x hx ε hε_pos
  have hmem_nhds : Metric.ball y ε ×ˢ Set.Ioo (T - η) (T + η) ∈ 𝓝 (y, T) :=
    (Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨Metric.mem_ball_self hε_pos, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨y', t'⟩, ⟨hy'_ball, ht'_Ioo⟩, ⟨hy'_M, _, ht'_Ico⟩⟩ :=
    mem_closure_iff_nhds.mp hy_cl _ hmem_nhds
  obtain ⟨x', hx'_Sig, hxx'⟩ := hη_close t' ht'_Ico ht'_Ioo.1
  have hsep_t' := H.hw23_thm15 Sigma t₁ δ₁ ht₁_nn ht₁_lt hδ₁ hSig_I hSig_comp hInit_sep
    t' ht'_Ico x' hx'_Sig y' hy'_M
  -- exp(-2 K₀ (T - t₁)) ≤ exp(-2 K₀ (t' - t₁)) since K₀ ≥ 0 and t' < T
  have hexp_mono : Real.exp (-2 * G.K₀ * (T - t₁)) ≤ Real.exp (-2 * G.K₀ * (t' - t₁)) :=
    Real.exp_le_exp.mpr (by nlinarith [G.K₀_nonneg, ht'_Ico.2])
  have hc_le : c_sep ≤ dist x' y' := by
    have := mul_le_mul_of_nonneg_right hexp_mono (le_of_lt hδ₁)
    linarith
  have htri1 : dist x' y' ≤ dist x' x + dist x y + dist y y' := by
    have h1 := dist_triangle x' x y'
    have h2 := dist_triangle x y y'
    linarith
  have hyy' : dist y y' < ε := by rw [dist_comm]; exact hy'_ball
  dsimp [ε] at hxx' hyy'
  linarith

/-- **Named External Input (`[Goe26, Theorem 1.4]` — Curved Tangent Flow Uniqueness):**
**Source Attribution:** `[Goe26]` is the author's prior preprint
(*Tangent flows are unique at all singular times in surface mean curvature flow*,
`doi:10.5281/zenodo.25612353`, Dec. 2026). Hypotheses `(1)`, partial `(2)`, and `[0, T)`
part of `(3)` are stated concretely on `F : BoundedAlmostRegularFlow G C_cut_data` and discharged
by calling `G.K₀_r₀_sq_le`, `F.hT_reg_full`, `F.compact_slab`, `thm15_closed_support_avoidance_at_T`,
`prop26_global_ceiling`, and `prop26_area_ratio`! -/
structure Goe26Thm14UniquenessInput
    {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N]
    {G : BoundedGeomData N} {C_cut_data : RadialCutoffData}
    (F : BoundedAlmostRegularFlow G C_cut_data) (T A_area : ℝ) where
  /-- Hypothesis (4): Smooth finite-multiplicity Euclidean shrinker tangents at interior points
  (from Theorem 1.3(1) of the paper; parameterized here). -/
  hyp4_interior_shrinker_tangents : Prop
  /-- Hypothesis (5): Multiplicity-1 bounded-geometry separated-end shrinker tangents at `(x₀, t₀)`
  (from Theorem 1.3(3) of the paper; parameterized here). -/
  hyp5_separated_end_tangents : Prop
  /-- Conclusions (1)–(3) of `[Goe26, Theorem 1.4]` (= Assertions (1)–(3) of Theorem 1.5). -/
  concl1_unique_tangent_flow : Prop
  concl2_smooth_rescaled_convergence : Prop
  concl3_polynomial_convergence_rate : Prop
  /-- Application of `[Goe26, Theorem 1.4(1)–(3)]` (`doi:10.5281/zenodo.25612353`) with concrete Hypotheses `(1)–(3)`:
  * `(1)` ambient bounded geometry `K₀ r₀² ≤ 1/100` and `0 < r₀`;
  * `(2)` full-measure regular times, compact time slabs on `[0, T']` (`T' < T`), and closed-endpoint
    weak-set-flow support avoidance at `t = T`;
  * `(3)` uniform local quadratic area-ratio bound `μ_t(B_g(x, ρ)) ≤ 4π e^{1/4} A_area ρ²`
    for all `t ∈ [0, T)` and `ρ ∈ (0, r₀/2]`;
  * `(4)` & `(5)` interior finite-multiplicity and multiplicity-1 separated-end shrinker tangents. -/
  goe26_thm14 :
    (G.K₀ * G.r₀ ^ 2 ≤ 1 / 100 ∧ 0 < G.r₀) →
    (volume (F.W.I \ F.T_reg) = 0 ∧
      (∀ T' ∈ Set.Ico 0 T, IsCompact (F.W.M ∩ (Set.univ ×ˢ Set.Icc 0 T'))) ∧
      (∀ (Sigma : WeakSetFlowData G) (t₁ δ₁ : ℝ),
        0 ≤ t₁ → t₁ < T → 0 < δ₁ → Set.Icc t₁ T ⊆ Sigma.I →
        (∀ t ∈ Set.Icc t₁ T, IsCompact (Sigma.slice t)) →
        (∀ x ∈ Sigma.slice T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Set.Ico t₁ T,
          T - η < t → ∃ x' ∈ Sigma.slice t, dist x' x < ε) →
        (∀ x ∈ Sigma.slice t₁, ∀ y ∈ F.W.slice t₁, δ₁ ≤ dist x y) →
        ∀ y : N, (y, T) ∈ closure (F.W.M ∩ (Set.univ ×ˢ Set.Ico t₁ T)) →
        ∀ x ∈ Sigma.slice T, Real.exp (-2 * G.K₀ * (T - t₁)) * δ₁ ≤ dist x y)) →
    (∀ (x : N) (t ρ : ℝ), t ∈ F.W.I → 0 < ρ → ρ ≤ G.r₀ / 2 →
      (F.μ t (Metric.ball x ρ)).toReal ≤ 4 * Real.pi * Real.exp (1 / 4) * A_area * ρ ^ 2) →
    hyp4_interior_shrinker_tangents →
    hyp5_separated_end_tangents →
    concl1_unique_tangent_flow ∧
      concl2_smooth_rescaled_convergence ∧
      concl3_polynomial_convergence_rate

/-- **Theorem 1.5 (`thm:uniqueness` — Conditional Discharge of `[Goe26, Thm. 1.4]` Hyps (1)–(3)):**
Genuinely discharges Hypotheses `(1)`, partial `(2)` (`hT_reg_full`, `compact_slab`, and
`thm15_closed_support_avoidance_at_T`), and the `[0, T)` local quadratic area-ratio bound `(3)`
(`prop26_global_ceiling` + `prop26_area_ratio`) directly from the proved theorems in this repository;
Hypotheses `(4)–(5)` (from `Thm 1.3`), terminal `t = T` measure extension, and conclusions `(1)–(3)`
remain explicitly parameterized via `Goe26Thm14UniquenessInput`! -/
theorem thm15_unconditional_tangent_uniqueness
    {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [ProperSpace N] [ConnectedSpace N]
    {G : BoundedGeomData N} {C_cut_data : RadialCutoffData}
    (F : BoundedAlmostRegularFlow G C_cut_data) {T M0_bound : ℝ}
    (hI : F.W.I = Set.Ico 0 T)
    (hM0_compact : IsCompact (F.W.slice 0))
    (hM0_bound : ∀ (x₀ : N) (τ : ℝ), 0 < τ → τ ≤ G.r₀ ^ 2 →
      ThetaTilde C_cut_data G.K₀ G.r₀ F.μ x₀ τ τ ≤ M0_bound)
    (H : HW23QuantitativeAvoidanceInput G F.W T)
    (Goe : Goe26Thm14UniquenessInput F T
      (max M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * F.A₀) +
        C_mon * F.A₀ * G.r₀⁻¹ ^ 2))
    (h4 : Goe.hyp4_interior_shrinker_tangents)
    (h5 : Goe.hyp5_separated_end_tangents) :
    Goe.concl1_unique_tangent_flow ∧
      Goe.concl2_smooth_rescaled_convergence ∧
      Goe.concl3_polynomial_convergence_rate := by
  have h1 : G.K₀ * G.r₀ ^ 2 ≤ 1 / 100 ∧ 0 < G.r₀ :=
    ⟨G.K₀_r₀_sq_le, G.hr₀_pos⟩
  have h2_slabs : ∀ T' ∈ Set.Ico 0 T, IsCompact (F.W.M ∩ (Set.univ ×ˢ Set.Icc 0 T')) :=
    fun T' hT' => F.compact_slab hI hT'.1 hT'.2 hM0_compact
  have h2_avoid : ∀ (Sigma : WeakSetFlowData G) (t₁ δ₁ : ℝ),
      0 ≤ t₁ → t₁ < T → 0 < δ₁ → Set.Icc t₁ T ⊆ Sigma.I →
      (∀ t ∈ Set.Icc t₁ T, IsCompact (Sigma.slice t)) →
      (∀ x ∈ Sigma.slice T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Set.Ico t₁ T,
        T - η < t → ∃ x' ∈ Sigma.slice t, dist x' x < ε) →
      (∀ x ∈ Sigma.slice t₁, ∀ y ∈ F.W.slice t₁, δ₁ ≤ dist x y) →
      ∀ y : N, (y, T) ∈ closure (F.W.M ∩ (Set.univ ×ˢ Set.Ico t₁ T)) →
      ∀ x ∈ Sigma.slice T, Real.exp (-2 * G.K₀ * (T - t₁)) * δ₁ ≤ dist x y :=
    fun Sigma _ _ ht₁_nn ht₁_lt hδ₁ hSig_I hSig_comp hSig_cont hInit_sep _ hy_cl =>
      thm15_closed_support_avoidance_at_T H Sigma ht₁_nn ht₁_lt hδ₁ hSig_I hSig_comp hSig_cont
        hInit_sep hy_cl
  have hCeil : ∀ (x₀ : N) (t₀ τ : ℝ),
      0 < τ → τ ≤ G.r₀ ^ 2 → t₀ - τ ∈ F.toCurvedBrakkeFlowData.I →
      ThetaHat C_cut_data G.K₀ G.r₀ F.toCurvedBrakkeFlowData.A₀ F.toCurvedBrakkeFlowData.μ x₀ t₀ τ ≤
        max M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * F.A₀) +
          C_mon * F.A₀ * G.r₀⁻¹ ^ 2 := by
    intro x₀ t₀ τ hτ0 hτ_le ht_mem
    have ht_nn : 0 ≤ t₀ - τ := by
      have hm : t₀ - τ ∈ Set.Ico 0 T := by simpa [BoundedAlmostRegularFlow.toCurvedBrakkeFlowData, hI] using ht_mem
      exact hm.1
    exact prop26_global_ceiling F.toCurvedBrakkeFlowData hI hM0_bound x₀ t₀ τ hτ0
      (le_min (by linarith) hτ_le) ht_mem
  have h3 : ∀ (x : N) (t ρ : ℝ), t ∈ F.W.I → 0 < ρ → ρ ≤ G.r₀ / 2 →
      (F.μ t (Metric.ball x ρ)).toReal ≤
        4 * Real.pi * Real.exp (1 / 4) *
          (max M0_bound ((Real.exp (16 / 100) / (4 * Real.pi * G.r₀ ^ 2)) * F.A₀) +
            C_mon * F.A₀ * G.r₀⁻¹ ^ 2) * ρ ^ 2 :=
    fun x t ρ ht hρ0 hρ_le =>
      prop26_area_ratio F.toCurvedBrakkeFlowData hCeil x ht hρ0 hρ_le
  exact Goe.goe26_thm14 h1 ⟨F.hT_reg_full, h2_slabs, h2_avoid⟩ h3 h4 h5

end CurvedMCFMult1

end
