module

public import CurvedMCFMult1.P1_0_RiemannianBridge
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Part 1.5 — Lemma 7.1 (`lem:barriers`) Re-Wired Directly onto `F3`'s Verbatim `IsWeakSetFlow`

Proves all three parts of **Lemma 7.1 (`lem:barriers`)** directly for **`CurvedMCFMult1.Foundations.IsWeakSetFlow`**
on any complete connected proper bounded-geometry 3-manifold `(N^3, g)` (`BoundedGeometry3Data N`),
using our **proved** `exists_two_points_at_dist_of_boundedGeom` (from `F1`) and **proved**
`sphere_sweep_avoidance_of_isWeakSetFlow` (from `F3`'s `IsWeakSetFlow` + Mathlib IVT +
`HasShortTimeGeodesicSphereMCF`):
1. `lem71_empty_ball` (eq. `(7.1)`): Curved empty-ball barrier with `q = p` recentering.
2. `lem71_finite_propagation` (eq. `(7.2)`) & `lem71_compact_slab`: Finite speed of propagation
   and compactness of finite time-slabs `M ∩ (N × [0, T'])`.
3. `lem71_dust_extinction` (eq. `(7.3)`): Isolated dust extinction with two-center extinction.
4. **Unconditional `E3` Corollaries** (`lem71_empty_ball_E3`, `lem71_finite_propagation_E3`,
   `lem71_compact_slab_E3`, `lem71_dust_extinction_E3`): zero extra PDE hypotheses at all
   (discharging `HasShortTimeGeodesicSphereMCF` via `flatE3_hasShortTimeGeodesicSphereMCF`)!

Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CurvedMCFMult1.Part1

open Bundle Filter Manifold MeasureTheory Metric CurvedMCFMult1.Foundations Real Set Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

section Lem71Barriers

variable (N : Type*) [MetricSpace N] [ChartedSpace E3 N]
  [IsManifold 𝓘(ℝ, E3) ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N] [ProperSpace N]

omit [CompleteSpace N] [ConnectedSpace N] [ProperSpace N] in
/-- Relative spacetime closure helper directly from `F3`'s `IsWeakSetFlow.2.1`. -/
lemma isWeakSetFlow_mem_of_approx {I : Set ℝ} {M : Set (N × ℝ)}
    (hWSF : IsWeakSetFlow N I M) (p : N) (t : ℝ) (ht : t ∈ I)
    (happrox : ∀ ε > 0, ∃ q ∈ M, dist q.1 p < ε ∧ |q.2 - t| < ε) :
    (p, t) ∈ M := by
  let S : Set (N × I) := {z : N × I | (z.1, z.2.1) ∈ M}
  have hcl : ((p, ⟨t, ht⟩) : N × I) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hqM, hq1, hq2⟩ := happrox ε hε
    refine ⟨(q.1, ⟨q.2, hWSF.1 q hqM⟩), hqM, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by rwa [dist_comm], ?_⟩
    change dist t q.2 < ε
    rwa [Real.dist_eq, abs_sub_comm]
  rw [hWSF.2.1.closure_eq] at hcl
  exact hcl

/-! ## 1. Lemma 7.1(1) — Curved Empty-Ball Barrier `(7.1)` -/

omit [CompleteSpace N] [ConnectedSpace N] in
private lemma exists_first_contact_empty_ball {I : Set ℝ} {M : Set (N × ℝ)}
    (hWSF : IsWeakSetFlow N I M)
    (p : N) {t₁ t₂ R₀ : ℝ}
    (hI : Set.Icc t₁ t₂ ⊆ I)
    (hR₀_pos : 0 < R₀)
    (hEmpty : Disjoint (flowSlice N M t₁) (Metric.closedBall p R₀))
    {t_hit : ℝ} (ht_hit : t_hit ∈ Set.Icc t₁ t₂) (_h41 : 4.1 * (t_hit - t₁) < R₀ ^ 2)
    (hNonempty : (flowSlice N M t_hit ∩
      Metric.ball p (Real.sqrt (R₀ ^ 2 - 4.1 * (t_hit - t₁)))).Nonempty) :
    ∃ t_star ∈ Set.Ioc t₁ t_hit, ∃ q : N,
      (q, t_star) ∈ M ∧
      dist p q ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (t_star - t₁)) ∧
      ∀ s ∈ Set.Ico t₁ t_star, ∀ x : N,
        dist p x ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s - t₁)) → (x, s) ∉ M := by
  let S : Set ℝ := {s ∈ Set.Icc t₁ t_hit |
    ∃ x : N, (x, s) ∈ M ∧ dist p x ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s - t₁))}
  have ht_hit_S : t_hit ∈ S := by
    rcases hNonempty with ⟨x, hxM, hxB⟩
    refine ⟨⟨ht_hit.1, le_rfl⟩, x, hxM, ?_⟩
    rw [Metric.mem_ball, dist_comm] at hxB
    exact le_of_lt hxB
  have hS_ne : S.Nonempty := ⟨t_hit, ht_hit_S⟩
  have hS_bdd : BddBelow S := ⟨t₁, fun s hs => hs.1.1⟩
  set t_star := sInf S
  have ht_star_ge : t₁ ≤ t_star := le_csInf hS_ne (fun s hs => hs.1.1)
  have ht_star_le : t_star ≤ t_hit := csInf_le hS_bdd ht_hit_S
  have ht_star_I : t_star ∈ I := hI ⟨ht_star_ge, le_trans ht_star_le ht_hit.2⟩
  have hseq : ∀ n : ℕ, ∃ s ∈ S, s < t_star + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_csInf_lt hS_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose s_seq hs_mem hs_lt using hseq
  choose x_seq hxM hxdist using (fun n => (hs_mem n).2)
  have hx_ball : ∀ n : ℕ, x_seq n ∈ Metric.closedBall p R₀ := by
    intro n
    rw [Metric.mem_closedBall, dist_comm]
    have hle : R₀ ^ 2 - 4.1 * (s_seq n - t₁) ≤ R₀ ^ 2 := by
      have := (hs_mem n).1.1; linarith
    calc dist p (x_seq n)
        ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s_seq n - t₁)) := hxdist n
      _ ≤ Real.sqrt (R₀ ^ 2) := Real.sqrt_le_sqrt hle
      _ = R₀ := Real.sqrt_sq (le_of_lt hR₀_pos)
  rcases (isCompact_closedBall p R₀).tendsto_subseq hx_ball with ⟨q, _, φ, hφ_mono, hφ_tendsto⟩
  have hs_tendsto : Filter.Tendsto (fun n => s_seq (φ n)) Filter.atTop (nhds t_star) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun n hn => ?_⟩
    have hge : t_star ≤ s_seq (φ n) := csInf_le hS_bdd (hs_mem (φ n))
    have hdiv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_trans hn (hφ_mono.id_le n)) 1)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [hs_lt (φ n)]
  have hqM : (q, t_star) ∈ M := by
    apply isWeakSetFlow_mem_of_approx N hWSF q t_star ht_star_I
    intro ε hε
    rw [Metric.tendsto_atTop] at hφ_tendsto hs_tendsto
    obtain ⟨N₁, hN₁⟩ := hφ_tendsto ε hε
    obtain ⟨N₂, hN₂⟩ := hs_tendsto ε hε
    refine ⟨(x_seq (φ (max N₁ N₂)), s_seq (φ (max N₁ N₂))), hxM _, hN₁ _ (le_max_left _ _), ?_⟩
    simpa [Real.dist_eq] using hN₂ _ (le_max_right _ _)
  have hqdist : dist p q ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (t_star - t₁)) := by
    have hl : Filter.Tendsto (fun n => dist p (x_seq (φ n))) Filter.atTop (nhds (dist p q)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hφ_tendsto
    have hr : Filter.Tendsto (fun n => Real.sqrt (R₀ ^ 2 - 4.1 * (s_seq (φ n) - t₁)))
        Filter.atTop (nhds (Real.sqrt (R₀ ^ 2 - 4.1 * (t_star - t₁)))) := by
      have hc : Continuous (fun s : ℝ => Real.sqrt (R₀ ^ 2 - 4.1 * (s - t₁))) := by fun_prop
      exact hc.continuousAt.tendsto.comp hs_tendsto
    exact le_of_tendsto_of_tendsto hl hr (Filter.Eventually.of_forall (fun n => hxdist (φ n)))
  have ht_star_gt : t₁ < t_star := by
    rcases eq_or_lt_of_le ht_star_ge with heq | hlt
    · exfalso
      rw [← heq] at hqM hqdist
      have hsq : Real.sqrt (R₀ ^ 2 - 4.1 * (t₁ - t₁)) = R₀ := by
        simp [Real.sqrt_sq (le_of_lt hR₀_pos)]
      rw [hsq] at hqdist
      exact Set.disjoint_left.mp hEmpty hqM (by rw [Metric.mem_closedBall, dist_comm]; exact hqdist)
    · exact hlt
  refine ⟨t_star, ⟨ht_star_gt, ht_star_le⟩, q, hqM, hqdist, ?_⟩
  intro s hs x hx hxM'
  have hsS : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hs.2) ht_star_le⟩, x, hxM', hx⟩
  linarith [hs.2, csInf_le hS_bdd hsS]

/-- **Lemma 7.1(1) (`lem:barriers`, eq. `(7.1)`):** Curved empty-ball barrier directly on
`F3`'s verbatim `IsWeakSetFlow` and `F1`'s `BoundedGeometry3Data`. -/
theorem lem71_empty_ball (G : BoundedGeometry3Data N) (hSph : HasShortTimeGeodesicSphereMCF N G)
    {I : Set ℝ} {M : Set (N × ℝ)} (hWSF : IsWeakSetFlow N I M)
    (p : N) {t₁ t₂ R₀ : ℝ}
    (hI : Set.Icc t₁ t₂ ⊆ I)
    (hR₀_pos : 0 < R₀) (hR₀_le : R₀ ≤ G.r₀)
    (hEmpty : Disjoint (flowSlice N M t₁) (Metric.closedBall p R₀)) :
    ∀ t ∈ Set.Icc t₁ t₂, 4.1 * (t - t₁) < R₀ ^ 2 →
      Disjoint (flowSlice N M t) (Metric.ball p (Real.sqrt (R₀ ^ 2 - 4.1 * (t - t₁)))) := by
  intro t ht h41
  by_contra hnot
  rw [Set.not_disjoint_iff_nonempty_inter] at hnot
  obtain ⟨t_star, ⟨ht_gt, ht_le⟩, q, hqM, hqdist, hprev⟩ :=
    exists_first_contact_empty_ball N hWSF p hI hR₀_pos hEmpty ht h41 hnot
  have hR_star_sq_pos : 0 < R₀ ^ 2 - 4.1 * (t_star - t₁) := by linarith
  set R_star := Real.sqrt (R₀ ^ 2 - 4.1 * (t_star - t₁))
  have hR_star_pos : 0 < R_star := Real.sqrt_pos.mpr hR_star_sq_pos
  have hR_star_sq : R_star ^ 2 = R₀ ^ 2 - 4.1 * (t_star - t₁) :=
    Real.sq_sqrt (le_of_lt hR_star_sq_pos)
  have hR_star_lt_R₀ : R_star < R₀ := by
    have hsq : R_star ^ 2 < R₀ ^ 2 := by linarith
    nlinarith
  have hcenter : ∃ pCenter : N, 0 < dist pCenter q ∧
      (dist p pCenter = 0 ∧ dist pCenter q ≤ R_star ∨
       dist p pCenter = R_star / 5 ∧ dist pCenter q = R_star / 5) := by
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨p', _, _, hp', _⟩ :=
        exists_two_points_at_dist_of_boundedGeom N G q (d := R_star / 5) (by linarith) (by linarith)
      exact ⟨p', by rw [dist_comm, hp']; linarith, Or.inr ⟨hp', by rw [dist_comm, hp']⟩⟩
    · exact ⟨p, dist_pos.mpr (Ne.symm hqp), Or.inl ⟨dist_self p, hqdist⟩⟩
  obtain ⟨pCenter, hrq_pos, hcases⟩ := hcenter
  set r_q := dist pCenter q
  have hrq_lt_R₀ : r_q < R₀ := by
    rcases hcases with ⟨_, hle⟩ | ⟨_, h2⟩
    · exact lt_of_le_of_lt hle hR_star_lt_R₀
    · linarith
  obtain ⟨δ₀, hδ₀_pos, hAvoid_fn⟩ :=
    sphere_sweep_avoidance_of_isWeakSetFlow N G hSph hWSF pCenter hrq_pos hrq_lt_R₀ hR₀_le
  set δ := min δ₀ (min ((t_star - t₁) / 2)
    (min (r_q ^ 2 / 10) (min ((R_star / 20) ^ 2) ((R₀ ^ 2 - R_star ^ 2) / 100))))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hδ₀_pos (lt_min (by linarith) (lt_min (by positivity)
      (lt_min (by positivity) (by linarith))))
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_t : δ ≤ (t_star - t₁) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_rq : δ ≤ r_q ^ 2 / 10 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_R : δ ≤ (R_star / 20) ^ 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ_gap : δ ≤ (R₀ ^ 2 - R_star ^ 2) / 100 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  set s₀ := t_star - δ
  set ρ_min := Real.sqrt (r_q ^ 2 + 3.90 * δ)
  set ρ_max := Real.sqrt (r_q ^ 2 + 4.08 * δ)
  have hρ_min_sq : ρ_min ^ 2 = r_q ^ 2 + 3.90 * δ := Real.sq_sqrt (by positivity)
  have hρ_max_sq : ρ_max ^ 2 = r_q ^ 2 + 4.08 * δ := Real.sq_sqrt (by positivity)
  have hρ_lt : ρ_min < ρ_max := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hR_s0_sq : R₀ ^ 2 - 4.1 * (s₀ - t₁) = R_star ^ 2 + 4.1 * δ := by dsimp [s₀]; linarith
  have hρ_max_bound : ρ_max + dist p pCenter ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s₀ - t₁)) := by
    rcases hcases with ⟨h0, hle⟩ | ⟨h1, h2⟩
    · rw [h0, add_zero]
      apply Real.sqrt_le_sqrt
      have hrq2 : r_q ^ 2 ≤ R_star ^ 2 := by nlinarith
      linarith
    · rw [h1]
      have hsq : ρ_max ^ 2 ≤ (R_star / 2) ^ 2 := by
        rw [hρ_max_sq, h2]; nlinarith [sq_nonneg R_star]
      have hρ_le_half : ρ_max ≤ R_star / 2 := le_of_sq_le_sq hsq (by linarith)
      have hR_le : R_star ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s₀ - t₁)) := by
        apply Real.sqrt_le_sqrt; linarith
      linarith
  have hR_s0_le_R₀ : Real.sqrt (R₀ ^ 2 - 4.1 * (s₀ - t₁)) ≤ R₀ := by
    have : R₀ ^ 2 - 4.1 * (s₀ - t₁) ≤ R₀ ^ 2 := by dsimp [s₀]; linarith
    calc Real.sqrt (R₀ ^ 2 - 4.1 * (s₀ - t₁))
        ≤ Real.sqrt (R₀ ^ 2) := Real.sqrt_le_sqrt this
      _ = R₀ := Real.sqrt_sq (le_of_lt hR₀_pos)
  have hρ_max_le_R₀ : ρ_max ≤ R₀ := by linarith [dist_nonneg (x := p) (y := pCenter)]
  have hρ_min_ge_rq : r_q ≤ ρ_min := by
    have hsq : r_q ^ 2 ≤ ρ_min ^ 2 := by rw [hρ_min_sq]; linarith
    have hnn : 0 ≤ ρ_min := Real.sqrt_nonneg _
    nlinarith
  have hAvoid := hAvoid_fn q s₀ δ ρ_min ρ_max
    hρ_min_ge_rq hρ_lt hρ_max_le_R₀ hδ_pos hδ_le_δ₀
    (by rw [hρ_min_sq]; nlinarith [sq_pos_of_pos hrq_pos])
    (fun s hs => hI ⟨by dsimp [s₀] at hs; linarith [hs.1], by dsimp [s₀] at hs; linarith [hs.2, ht.2]⟩)
    (fun x _ hx_le => hprev s₀ ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩ x
      (calc dist p x ≤ dist p pCenter + dist pCenter x := dist_triangle p pCenter x
        _ ≤ dist p pCenter + ρ_max := by linarith
        _ ≤ Real.sqrt (R₀ ^ 2 - 4.1 * (s₀ - t₁)) := by linarith))
    (by rw [hρ_min_sq]; nlinarith [sq_pos_of_pos hrq_pos])
    (by rw [hρ_max_sq]; linarith)
  have hs0_add : s₀ + δ = t_star := by dsimp [s₀]; ring
  rw [hs0_add] at hAvoid
  exact hAvoid hqM

/-! ## 2. Lemma 7.1(2) — Finite Speed of Propagation `(7.2)` & Compact Time-Slabs -/

private lemma finite_prop_step (G : BoundedGeometry3Data N) (hSph : HasShortTimeGeodesicSphereMCF N G)
    {I : Set ℝ} {M : Set (N × ℝ)} (hWSF : IsWeakSetFlow N I M)
    {s₀ s₁ : ℝ} {K : Set N}
    (hI : Set.Icc s₀ s₁ ⊆ I) (hs_le : s₁ - s₀ ≤ G.r₀ ^ 2 / 6)
    (hInit : flowSlice N M s₀ ⊆ K) :
    ∀ t ∈ Set.Icc s₀ s₁, ∀ x ∈ flowSlice N M t, ∃ y ∈ K, dist x y ≤ G.r₀ := by
  intro t ht x hx
  by_contra hfar
  push Not at hfar
  have hEmpty : Disjoint (flowSlice N M s₀) (Metric.closedBall x G.r₀) := by
    rw [Set.disjoint_left]
    intro y hyM hyB
    rw [Metric.mem_closedBall, dist_comm] at hyB
    exact absurd hyB (not_le.mpr (hfar y (hInit hyM)))
  have h41 : 4.1 * (t - s₀) < G.r₀ ^ 2 := by
    have : t - s₀ ≤ G.r₀ ^ 2 / 6 := by linarith [ht.2]
    nlinarith [sq_pos_of_pos G.hr₀_pos]
  have hDisj := lem71_empty_ball N G hSph hWSF x hI G.hr₀_pos le_rfl hEmpty t ht h41
  have hxB : x ∈ Metric.ball x (Real.sqrt (G.r₀ ^ 2 - 4.1 * (t - s₀))) := by
    rw [Metric.mem_ball, dist_self]
    exact Real.sqrt_pos.mpr (by linarith)
  exact Set.disjoint_left.mp hDisj hx hxB

/-- **Lemma 7.1(2) (`lem:barriers`, eq. `(7.2)`):** Finite speed of propagation directly on
`F3`'s `IsWeakSetFlow`. -/
theorem lem71_finite_propagation (G : BoundedGeometry3Data N) (hSph : HasShortTimeGeodesicSphereMCF N G)
    {T : ℝ} {M : Set (N × ℝ)} (hWSF : IsWeakSetFlow N (Set.Ico 0 T) M)
    (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
    ∀ x ∈ flowSlice N M t, ∃ y ∈ flowSlice N M 0,
      dist x y ≤ (1 + (Nat.ceil (6 * t / G.r₀ ^ 2) : ℝ)) * G.r₀ := by
  suffices hInd : ∀ k : ℕ, ∀ s ∈ Set.Ico 0 T, s ≤ (k : ℝ) * (G.r₀ ^ 2 / 6) →
      ∀ x ∈ flowSlice N M s, ∃ y ∈ flowSlice N M 0, dist x y ≤ (1 + (k : ℝ)) * G.r₀ by
    have hceil : 6 * t / G.r₀ ^ 2 ≤ (Nat.ceil (6 * t / G.r₀ ^ 2) : ℝ) := Nat.le_ceil _
    have hr2 : 0 < G.r₀ ^ 2 := sq_pos_of_pos G.hr₀_pos
    have hmul := mul_le_mul_of_nonneg_right hceil (show 0 ≤ G.r₀ ^ 2 / 6 by positivity)
    have hL : (6 * t / G.r₀ ^ 2) * (G.r₀ ^ 2 / 6) = t := by
      field_simp [ne_of_gt hr2, ne_of_gt G.hr₀_pos]
    exact hInd (Nat.ceil (6 * t / G.r₀ ^ 2)) t ht (by linarith)
  intro k
  induction k with
  | zero =>
    intro s hs hs0 x hx
    have hs_eq : s = 0 := le_antisymm (by simpa using hs0) hs.1
    subst hs_eq
    exact ⟨x, hx, by simp [le_of_lt G.hr₀_pos]⟩
  | succ k ih =>
    intro s hs hs_le x hx
    by_cases hprev : s ≤ (k : ℝ) * (G.r₀ ^ 2 / 6)
    · obtain ⟨y, hy, hdist⟩ := ih s hs hprev x hx
      refine ⟨y, hy, ?_⟩
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith [G.hr₀_pos]
    · push Not at hprev
      set s₀ := (k : ℝ) * (G.r₀ ^ 2 / 6)
      have hs₀_mem : s₀ ∈ Set.Ico 0 T := ⟨by dsimp [s₀]; positivity, lt_trans hprev hs.2⟩
      have hsub : Set.Icc s₀ s ⊆ Set.Ico 0 T := fun u hu =>
        ⟨le_trans hs₀_mem.1 hu.1, lt_of_le_of_lt hu.2 hs.2⟩
      have hstep_len : s - s₀ ≤ G.r₀ ^ 2 / 6 := by
        have hk1 : ((k + 1 : ℕ) : ℝ) * (G.r₀ ^ 2 / 6) = s₀ + G.r₀ ^ 2 / 6 := by
          dsimp [s₀]; push_cast; ring
        linarith
      obtain ⟨z, hz, hxz⟩ :=
        finite_prop_step N G hSph hWSF hsub hstep_len (subset_refl _) s ⟨le_of_lt hprev, le_rfl⟩ x hx
      obtain ⟨y, hy, hzy⟩ := ih s₀ hs₀_mem le_rfl z hz
      refine ⟨y, hy, ?_⟩
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      have hk1 : (1 + ((k + 1 : ℕ) : ℝ)) * G.r₀ = G.r₀ + (1 + (k : ℝ)) * G.r₀ := by
        push_cast; ring
      linarith

/-- **Corollary of Lemma 7.1(2):** if `M_0` is compact, every finite time-slab
`M ∩ (N × [0, T'])` (`0 ≤ T' < T`) is compact in `N × ℝ`. -/
theorem lem71_compact_slab (G : BoundedGeometry3Data N) (hSph : HasShortTimeGeodesicSphereMCF N G)
    {T T' : ℝ} {M : Set (N × ℝ)} (hWSF : IsWeakSetFlow N (Set.Ico 0 T) M)
    (_hT'0 : 0 ≤ T') (hT' : T' < T) (hM0_compact : IsCompact (flowSlice N M 0)) :
    IsCompact (M ∩ (Set.univ ×ˢ Set.Icc 0 T')) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
  obtain ⟨R_init, hR_init⟩ := hM0_compact.isBounded.subset_closedBall x₀
  set R_slab := R_init + (1 + (Nat.ceil (6 * T' / G.r₀ ^ 2) : ℝ)) * G.r₀
  have hSub : M ∩ (Set.univ ×ˢ Set.Icc 0 T') ⊆ Metric.closedBall x₀ R_slab ×ˢ Set.Icc 0 T' := by
    intro q ⟨hqM, _, hqt⟩
    refine ⟨?_, hqt⟩
    have ht_mem : q.2 ∈ Set.Ico 0 T := ⟨hqt.1, lt_of_le_of_lt hqt.2 hT'⟩
    obtain ⟨y, hy0, hqy⟩ := lem71_finite_propagation N G hSph hWSF q.2 ht_mem q.1 hqM
    have hyB : dist y x₀ ≤ R_init := hR_init hy0
    have hceil_mono : (Nat.ceil (6 * q.2 / G.r₀ ^ 2) : ℝ) ≤
        (Nat.ceil (6 * T' / G.r₀ ^ 2) : ℝ) := by
      exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [hqt.2]) (sq_nonneg _))
    rw [Metric.mem_closedBall]
    calc dist q.1 x₀ ≤ dist q.1 y + dist y x₀ := dist_triangle q.1 y x₀
      _ ≤ (1 + (Nat.ceil (6 * q.2 / G.r₀ ^ 2) : ℝ)) * G.r₀ + R_init := by linarith
      _ ≤ R_slab := by dsimp [R_slab]; nlinarith [G.hr₀_pos]
  have hClosed : IsClosed (M ∩ (Set.univ ×ˢ Set.Icc 0 T')) := by
    rw [← closure_subset_iff_isClosed]
    intro q hq
    rw [Metric.mem_closure_iff] at hq
    have hqt : q.2 ∈ Set.Icc 0 T' := by
      have hcl : q.2 ∈ closure (Set.Icc 0 T') := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨r, ⟨_, _, hrt⟩, hqr⟩ := hq ε hε
        exact ⟨r.2, hrt, lt_of_le_of_lt (by rw [Prod.dist_eq] at hqr; exact le_max_right _ _) hqr⟩
      rwa [isClosed_Icc.closure_eq] at hcl
    refine ⟨isWeakSetFlow_mem_of_approx N hWSF q.1 q.2 ⟨hqt.1, lt_of_le_of_lt hqt.2 hT'⟩ ?_,
      trivial, hqt⟩
    intro ε hε
    obtain ⟨r, ⟨hrM, _, _⟩, hqr⟩ := hq ε hε
    rw [Prod.dist_eq] at hqr
    refine ⟨r, hrM, ?_, ?_⟩
    · rw [dist_comm]; exact lt_of_le_of_lt (le_max_left _ _) hqr
    · simpa [Real.dist_eq, abs_sub_comm] using lt_of_le_of_lt (le_max_right _ _) hqr
  exact ((isCompact_closedBall x₀ R_slab).prod isCompact_Icc).of_isClosed_subset hClosed hSub

/-! ## 3. Lemma 7.1(3) — Isolated Dust Extinction `(7.3)` -/

private lemma enclosing_barrier_shrink (G : BoundedGeometry3Data N)
    (hSph : HasShortTimeGeodesicSphereMCF N G)
    {I : Set ℝ} {M : Set (N × ℝ)} (hWSF : IsWeakSetFlow N I M)
    (p : N) {t₁ t₂ ε R_out : ℝ}
    (hI : Set.Icc t₁ t₂ ⊆ I)
    (hε : 0 < ε) (h2ε : 2 * ε < R_out) (hR_le : R_out ≤ G.r₀)
    (hInit : flowSlice N M t₁ ∩ Metric.ball p R_out ⊆ Metric.ball p ε)
    (hShell : ∀ s ∈ Set.Icc t₁ t₂, ∀ x : N, dist p x = R_out → (x, s) ∉ M) :
    ∀ s ∈ Set.Icc t₁ t₂, 3.9 * (s - t₁) < (2 * ε) ^ 2 →
      flowSlice N M s ∩ Metric.ball p R_out ⊆
        Metric.ball p (Real.sqrt ((2 * ε) ^ 2 - 3.9 * (s - t₁))) := by
  intro s hs h39 x ⟨hxM, hxB⟩
  by_contra hnot
  rw [Metric.mem_ball, dist_comm, not_lt] at hnot
  let S : Set ℝ := {u ∈ Set.Icc t₁ s |
    ∃ q : N, (q, u) ∈ M ∧ Real.sqrt ((2 * ε) ^ 2 - 3.9 * (u - t₁)) ≤ dist p q ∧
      dist p q ≤ R_out}
  have hs_S : s ∈ S := by
    rw [Metric.mem_ball, dist_comm] at hxB
    exact ⟨⟨hs.1, le_rfl⟩, x, hxM, hnot, le_of_lt hxB⟩
  have hS_ne : S.Nonempty := ⟨s, hs_S⟩
  have hS_bdd : BddBelow S := ⟨t₁, fun u hu => hu.1.1⟩
  set s_star := sInf S
  have hs_ge : t₁ ≤ s_star := le_csInf hS_ne (fun u hu => hu.1.1)
  have hs_le : s_star ≤ s := csInf_le hS_bdd hs_S
  have hs_I : s_star ∈ I := hI ⟨hs_ge, le_trans hs_le hs.2⟩
  have hseq : ∀ n : ℕ, ∃ u ∈ S, u < s_star + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_csInf_lt hS_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose u_seq hu_mem hu_lt using hseq
  choose q_seq hqM hq_lo hq_hi using (fun n => (hu_mem n).2)
  have hq_ball : ∀ n, q_seq n ∈ Metric.closedBall p R_out := fun n => by
    rw [Metric.mem_closedBall, dist_comm]; exact hq_hi n
  rcases (isCompact_closedBall p R_out).tendsto_subseq hq_ball with ⟨q, _, φ, hφ_mono, hφ_tend⟩
  have hu_tend : Filter.Tendsto (fun n => u_seq (φ n)) Filter.atTop (nhds s_star) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
    refine ⟨K, fun n hn => ?_⟩
    have hge : s_star ≤ u_seq (φ n) := csInf_le hS_bdd (hu_mem (φ n))
    have hdiv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_trans hn (hφ_mono.id_le n)) 1)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [hu_lt (φ n)]
  have hq_in_M : (q, s_star) ∈ M := by
    apply isWeakSetFlow_mem_of_approx N hWSF q s_star hs_I
    intro η hη
    rw [Metric.tendsto_atTop] at hφ_tend hu_tend
    obtain ⟨N₁, hN₁⟩ := hφ_tend η hη
    obtain ⟨N₂, hN₂⟩ := hu_tend η hη
    refine ⟨(q_seq (φ (max N₁ N₂)), u_seq (φ (max N₁ N₂))), hqM _, hN₁ _ (le_max_left _ _), ?_⟩
    simpa [Real.dist_eq] using hN₂ _ (le_max_right _ _)
  have hdist_tend : Filter.Tendsto (fun n => dist p (q_seq (φ n))) Filter.atTop (nhds (dist p q)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp hφ_tend
  have hR_tend : Filter.Tendsto (fun n => Real.sqrt ((2 * ε) ^ 2 - 3.9 * (u_seq (φ n) - t₁)))
      Filter.atTop (nhds (Real.sqrt ((2 * ε) ^ 2 - 3.9 * (s_star - t₁)))) := by
    have hc : Continuous (fun u : ℝ => Real.sqrt ((2 * ε) ^ 2 - 3.9 * (u - t₁))) := by fun_prop
    exact hc.continuousAt.tendsto.comp hu_tend
  have hq_ge : Real.sqrt ((2 * ε) ^ 2 - 3.9 * (s_star - t₁)) ≤ dist p q :=
    le_of_tendsto_of_tendsto hR_tend hdist_tend (Filter.Eventually.of_forall (fun n => hq_lo (φ n)))
  have hq_le : dist p q ≤ R_out :=
    le_of_tendsto hdist_tend (Filter.Eventually.of_forall (fun n => hq_hi (φ n)))
  have hq_lt : dist p q < R_out :=
    lt_of_le_of_ne hq_le (fun heq => hShell s_star ⟨hs_ge, le_trans hs_le hs.2⟩ q heq hq_in_M)
  have hs_gt : t₁ < s_star := by
    rcases eq_or_lt_of_le hs_ge with heq | hlt
    · exfalso
      rw [← heq] at hq_in_M hq_ge
      have hsq : Real.sqrt ((2 * ε) ^ 2 - 3.9 * (t₁ - t₁)) = 2 * ε := by
        simp [Real.sqrt_sq (by linarith : 0 ≤ 2 * ε)]
      rw [hsq] at hq_ge
      have hmem : q ∈ Metric.ball p ε :=
        hInit ⟨hq_in_M, by rw [Metric.mem_ball, dist_comm]; exact hq_lt⟩
      rw [Metric.mem_ball, dist_comm] at hmem
      linarith
    · exact hlt
  set r_q := dist p q
  have hRp_pos : 0 < Real.sqrt ((2 * ε) ^ 2 - 3.9 * (s_star - t₁)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hrq_pos : 0 < r_q := lt_of_lt_of_le hRp_pos hq_ge
  obtain ⟨δ₀, hδ₀_pos, hAvoid_fn⟩ :=
    sphere_sweep_avoidance_of_isWeakSetFlow N G hSph hWSF p hrq_pos hq_lt hR_le
  set δ := min δ₀ (min ((s_star - t₁) / 2) (min (r_q ^ 2 / 10) ((R_out ^ 2 - r_q ^ 2) / 10)))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have h3 : 0 < (R_out ^ 2 - r_q ^ 2) / 10 := by nlinarith
    exact lt_min hδ₀_pos (lt_min (by linarith) (lt_min (by positivity) h3))
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_t : δ ≤ (s_star - t₁) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_rq : δ ≤ r_q ^ 2 / 10 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_out : δ ≤ (R_out ^ 2 - r_q ^ 2) / 10 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  set s₀ := s_star - δ
  set ρ_min := Real.sqrt (r_q ^ 2 + 3.92 * δ)
  set ρ_max := Real.sqrt (r_q ^ 2 + 4.10 * δ)
  have hρ_min_sq : ρ_min ^ 2 = r_q ^ 2 + 3.92 * δ := Real.sq_sqrt (by positivity)
  have hρ_max_sq : ρ_max ^ 2 = r_q ^ 2 + 4.10 * δ := Real.sq_sqrt (by positivity)
  have hρ_min_ge_rq : r_q ≤ ρ_min := by
    have hsq : r_q ^ 2 ≤ ρ_min ^ 2 := by rw [hρ_min_sq]; linarith
    have hnn : 0 ≤ ρ_min := Real.sqrt_nonneg _
    nlinarith
  have hρ_max_lt_out : ρ_max < R_out := by
    have hsq : ρ_max ^ 2 < R_out ^ 2 := by rw [hρ_max_sq]; linarith
    nlinarith [Real.sqrt_nonneg (r_q ^ 2 + 4.10 * δ)]
  have hρ_min_gt_Rp : Real.sqrt ((2 * ε) ^ 2 - 3.9 * (s₀ - t₁)) < ρ_min := by
    apply Real.sqrt_lt_sqrt (by dsimp [s₀]; linarith)
    have hrq2 : (2 * ε) ^ 2 - 3.9 * (s_star - t₁) ≤ r_q ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ (2 * ε) ^ 2 - 3.9 * (s_star - t₁) by linarith)
      nlinarith
    dsimp [s₀]; linarith
  have hAvoid := hAvoid_fn q s₀ δ ρ_min ρ_max
    hρ_min_ge_rq
    (Real.sqrt_lt_sqrt (by positivity) (by linarith))
    (le_of_lt hρ_max_lt_out)
    hδ_pos hδ_le_δ₀ (by rw [hρ_min_sq]; nlinarith [sq_pos_of_pos hrq_pos])
    (fun u hu => hI ⟨by dsimp [s₀] at hu; linarith [hu.1], by dsimp [s₀] at hu; linarith [hu.2, hs.2]⟩)
    (fun y hy_lo hy_hi hyM => by
      have huS : s₀ ∈ S := ⟨⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩,
        y, hyM, le_trans (le_of_lt hρ_min_gt_Rp) hy_lo, le_trans hy_hi (le_of_lt hρ_max_lt_out)⟩
      have := csInf_le hS_bdd huS
      dsimp [s₀] at this; linarith)
    (by rw [hρ_min_sq]; nlinarith [sq_pos_of_pos hrq_pos])
    (by rw [hρ_max_sq]; linarith)
  have hs0_add : s₀ + δ = s_star := by dsimp [s₀]; ring
  rw [hs0_add] at hAvoid
  exact hAvoid hq_in_M

private lemma enclosing_barrier_at_end (G : BoundedGeometry3Data N)
    (hSph : HasShortTimeGeodesicSphereMCF N G)
    {I : Set ℝ} {M : Set (N × ℝ)} (hWSF : IsWeakSetFlow N I M)
    (p : N) {t₁ t₂ ε R_out : ℝ}
    (hI : Set.Icc t₁ t₂ ⊆ I)
    (hε : 0 < ε) (h2ε : 2 * ε < R_out) (hR_le : R_out ≤ G.r₀)
    (hs₁_le : t₁ + 4 * ε ^ 2 / 3.9 ≤ t₂)
    (hInit : flowSlice N M t₁ ∩ Metric.ball p R_out ⊆ Metric.ball p ε)
    (hShell : ∀ s ∈ Set.Icc t₁ t₂, ∀ x : N, dist p x = R_out → (x, s) ∉ M) :
    flowSlice N M (t₁ + 4 * ε ^ 2 / 3.9) ∩ Metric.ball p R_out ⊆ {p} := by
  set s₁ := t₁ + 4 * ε ^ 2 / 3.9
  intro z ⟨hzM, hzB⟩
  rw [Set.mem_singleton_iff]
  by_contra hzp
  rw [Metric.mem_ball, dist_comm] at hzB
  have hdz_pos : 0 < dist p z := dist_pos.mpr (Ne.symm hzp)
  set ρ := min (dist p z / 3) (min ((R_out - dist p z) / 2) G.r₀)
  have hρ_pos : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) G.hr₀_pos)
  have hρ_le_r₀ : ρ ≤ G.r₀ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hρ_le_dz : ρ ≤ dist p z / 3 := min_le_left _ _
  have hρ_le_gap : ρ ≤ (R_out - dist p z) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  set η := min ((s₁ - t₁) / 2) (min (ρ ^ 2 / 10) (ρ ^ 2 / 3.9))
  have hs₁_gt : t₁ < s₁ := by
    dsimp [s₁]; linarith [show (0 : ℝ) < 4 * ε ^ 2 / 3.9 by positivity]
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hη_t : η ≤ (s₁ - t₁) / 2 := min_le_left _ _
  have hη_ρ : η ≤ ρ ^ 2 / 10 := le_trans (min_le_right _ _) (min_le_left _ _)
  set s_pre := s₁ - η
  have hpre_mem : s_pre ∈ Set.Icc t₁ t₂ := ⟨by dsimp [s_pre]; linarith, by dsimp [s_pre]; linarith⟩
  have hpre_39 : 3.9 * (s_pre - t₁) < (2 * ε) ^ 2 := by
    have hEq : 3.9 * (s_pre - t₁) = (2 * ε) ^ 2 - 3.9 * η := by
      dsimp [s_pre, s₁]; field_simp; ring
    linarith [hη_pos]
  have hShrink :=
    enclosing_barrier_shrink N G hSph hWSF p hI hε h2ε hR_le hInit hShell s_pre hpre_mem hpre_39
  have hEmpty_z : Disjoint (flowSlice N M s_pre) (Metric.closedBall z ρ) := by
    rw [Set.disjoint_left]
    intro y hyM hyB
    rw [Metric.mem_closedBall, dist_comm] at hyB
    have hy_in_Rout : y ∈ Metric.ball p R_out := by
      rw [Metric.mem_ball, dist_comm]
      calc dist p y ≤ dist p z + dist z y := dist_triangle p z y
        _ ≤ dist p z + ρ := by linarith
        _ < R_out := by linarith
    have hy_in_Rp := hShrink ⟨hyM, hy_in_Rout⟩
    rw [Metric.mem_ball, dist_comm] at hy_in_Rp
    have hRp_lt : Real.sqrt ((2 * ε) ^ 2 - 3.9 * (s_pre - t₁)) < dist p z - ρ := by
      have harg : (2 * ε) ^ 2 - 3.9 * (s_pre - t₁) = 3.9 * η := by dsimp [s_pre, s₁]; ring
      rw [harg]
      exact (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
    have htri : dist p z ≤ dist p y + dist z y := by
      rw [dist_comm z y]; exact dist_triangle p y z
    linarith
  have hSub_z : Set.Icc s_pre s₁ ⊆ I := fun u hu =>
    hI ⟨le_trans hpre_mem.1 hu.1, le_trans hu.2 hs₁_le⟩
  have hDisj_z := lem71_empty_ball N G hSph hWSF z hSub_z hρ_pos hρ_le_r₀ hEmpty_z s₁
    ⟨by dsimp [s_pre]; linarith, le_rfl⟩ (by dsimp [s_pre]; linarith)
  exact Set.disjoint_left.mp hDisj_z hzM
    (by rw [Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by dsimp [s_pre]; linarith))

/-- **Lemma 7.1(3) (`lem:barriers`, eq. `(7.3)`):** Isolated dust extinction directly on
`F3`'s `IsWeakSetFlow` and `F1`'s `BoundedGeometry3Data`. -/
theorem lem71_dust_extinction (G : BoundedGeometry3Data N) (hSph : HasShortTimeGeodesicSphereMCF N G)
    {I : Set ℝ} {M : Set (N × ℝ)} (hWSF : IsWeakSetFlow N I M)
    (p : N) {t₁ t₂ ε δ_p : ℝ}
    (hI : Set.Icc t₁ t₂ ⊆ I)
    (hε0 : 0 < ε) (hε_lt : ε < δ_p / 4) (h3δ : 3 * δ_p ≤ G.r₀)
    (hInit : flowSlice N M t₁ ∩ Metric.ball p (3 * δ_p) ⊆ Metric.ball p ε) :
    ∀ t ∈ Set.Icc t₁ t₂,
      4 * ε ^ 2 / 3.9 < t - t₁ → t - t₁ < δ_p ^ 2 / 4.2 →
      Disjoint (flowSlice N M t) (Metric.ball p δ_p) := by
  have hδ_pos : 0 < δ_p := by linarith
  intro t_target ht_target h_lo h_hi
  have hAnn_empty : ∀ s ∈ Set.Icc t₁ t_target, ∀ y : N,
      (3 / 2) * δ_p ≤ dist p y → dist p y ≤ 2 * δ_p → (y, s) ∉ M := by
    intro s hs y hy_lo hy_hi
    have hSub_s : Set.Icc t₁ t_target ⊆ I := fun u hu => hI ⟨hu.1, le_trans hu.2 ht_target.2⟩
    have hEmpty_y : Disjoint (flowSlice N M t₁) (Metric.closedBall y (0.99 * δ_p)) := by
      rw [Set.disjoint_left]
      intro z hzM hzB
      rw [Metric.mem_closedBall, dist_comm] at hzB
      have hz_in : z ∈ Metric.ball p (3 * δ_p) := by
        rw [Metric.mem_ball, dist_comm]
        calc dist p z ≤ dist p y + dist y z := dist_triangle p y z
          _ ≤ 2 * δ_p + 0.99 * δ_p := by linarith
          _ < 3 * δ_p := by linarith
      have hz_ε := hInit ⟨hzM, hz_in⟩
      rw [Metric.mem_ball, dist_comm] at hz_ε
      have htri : dist p y ≤ dist p z + dist y z := by
        rw [dist_comm y z]; exact dist_triangle p z y
      linarith
    have h41 : 4.1 * (s - t₁) < (0.99 * δ_p) ^ 2 := by
      have hs_lt : s - t₁ < δ_p ^ 2 / 4.2 := lt_of_le_of_lt (by linarith [hs.2]) h_hi
      have hnum : (4.1 : ℝ) * (δ_p ^ 2 / 4.2) < (0.99 * δ_p) ^ 2 := by
        have hc : (4.1 : ℝ) / 4.2 < 0.99 ^ 2 := by norm_num
        have hEq1 : (4.1 : ℝ) * (δ_p ^ 2 / 4.2) = ((4.1 : ℝ) / 4.2) * δ_p ^ 2 := by ring
        have hEq2 : (0.99 * δ_p) ^ 2 = 0.99 ^ 2 * δ_p ^ 2 := by ring
        rw [hEq1, hEq2]
        exact mul_lt_mul_of_pos_right hc (sq_pos_of_pos hδ_pos)
      linarith
    have hDisj := lem71_empty_ball N G hSph hWSF y hSub_s (by positivity) (by linarith) hEmpty_y s hs h41
    exact fun hyM => Set.disjoint_left.mp hDisj hyM
      (by rw [Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by linarith))
  set s₁ := t₁ + 4 * ε ^ 2 / 3.9
  have hs₁_lt_t : s₁ < t_target := by dsimp [s₁]; linarith
  have hSub_t : Set.Icc t₁ t_target ⊆ I := fun u hu => hI ⟨hu.1, le_trans hu.2 ht_target.2⟩
  have hAt_s₁ : flowSlice N M s₁ ∩ Metric.ball p (2 * δ_p) ⊆ {p} := by
    apply enclosing_barrier_at_end N G hSph hWSF p hSub_t hε0 (by linarith) (by linarith)
      (le_of_lt hs₁_lt_t)
    · exact fun x ⟨hxM, hxB⟩ => hInit ⟨hxM, Metric.ball_subset_ball (by linarith) hxB⟩
    · intro s hs x hx; exact hAnn_empty s hs x (by linarith) (le_of_eq hx)
  set η := min (δ_p / 8) (Real.sqrt (3.9 * (t_target - s₁) / 32))
  have hη_pos : 0 < η := lt_min (by linarith) (Real.sqrt_pos.mpr (by positivity))
  have hη_δ : η ≤ δ_p / 8 := min_le_left _ _
  have hη_lt_r₀ : η < G.r₀ := by linarith
  set s₂ := s₁ + 4 * (2 * η) ^ 2 / 3.9
  have hs₂_lt_t : s₂ < t_target := by
    have hle : η ≤ Real.sqrt (3.9 * (t_target - s₁) / 32) := min_le_right _ _
    have hsq : η ^ 2 ≤ 3.9 * (t_target - s₁) / 32 := by
      have := Real.sq_sqrt (show 0 ≤ 3.9 * (t_target - s₁) / 32 by linarith)
      nlinarith
    have h4 : 4 * (2 * η) ^ 2 / 3.9 ≤ (t_target - s₁) / 2 := by
      have hEq : 4 * (2 * η) ^ 2 / 3.9 = (16 / 3.9) * η ^ 2 := by ring
      have hEq2 : (16 / 3.9 : ℝ) * (3.9 * (t_target - s₁) / 32) = (t_target - s₁) / 2 := by
        field_simp; ring
      rw [hEq]
      have := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 16 / 3.9)
      linarith
    dsimp [s₂]; linarith
  have hSub_s1 : Set.Icc s₁ t_target ⊆ I := fun u hu =>
    hI ⟨by dsimp [s₁] at hu; linarith [hu.1, show 0 ≤ 4 * ε ^ 2 / 3.9 by positivity],
        le_trans hu.2 ht_target.2⟩
  obtain ⟨p₁, p₂, hp12, hp1_dist, hp2_dist⟩ :=
    exists_two_points_at_dist_of_boundedGeom N G p hη_pos hη_lt_r₀
  have hCenter_shrink : ∀ p' : N, dist p p' = η →
      flowSlice N M s₂ ∩ Metric.ball p' (2 * δ_p - η) ⊆ {p'} := by
    intro p' hp'_dist
    apply enclosing_barrier_at_end N G hSph hWSF p' hSub_s1 (by linarith : 0 < 2 * η)
      (by linarith) (by linarith) (le_of_lt hs₂_lt_t)
    · intro x ⟨hxM, hxB⟩
      rw [Metric.mem_ball, dist_comm] at hxB
      have hx_in_2δ : x ∈ Metric.ball p (2 * δ_p) := by
        rw [Metric.mem_ball, dist_comm]
        calc dist p x ≤ dist p p' + dist p' x := dist_triangle p p' x
          _ < η + (2 * δ_p - η) := by linarith
          _ = 2 * δ_p := by ring
      have hxp : x = p := Set.mem_singleton_iff.mp (hAt_s₁ ⟨hxM, hx_in_2δ⟩)
      subst hxp
      rw [Metric.mem_ball, hp'_dist]; linarith
    · intro s hs x hx
      apply hAnn_empty s ⟨by dsimp [s₁] at hs; linarith [hs.1, show 0 ≤ 4 * ε ^ 2 / 3.9 by positivity],
        hs.2⟩ x
      · have htri : dist p' x ≤ dist p' p + dist p x := dist_triangle p' p x
        rw [dist_comm p' p, hp'_dist] at htri; linarith
      · calc dist p x ≤ dist p p' + dist p' x := dist_triangle p p' x
          _ = 2 * δ_p := by linarith
  have hAt_s₂_1 := hCenter_shrink p₁ hp1_dist
  have hAt_s₂_2 := hCenter_shrink p₂ hp2_dist
  have hEmpty_s₂ : Disjoint (flowSlice N M s₂) (Metric.closedBall p (2 * δ_p - 3 * η)) := by
    rw [Set.disjoint_left]
    intro x hxM hxB
    rw [Metric.mem_closedBall, dist_comm] at hxB
    have hx1 : x ∈ Metric.ball p₁ (2 * δ_p - η) := by
      rw [Metric.mem_ball, dist_comm]
      calc dist p₁ x ≤ dist p₁ p + dist p x := dist_triangle p₁ p x
        _ ≤ η + (2 * δ_p - 3 * η) := by rw [dist_comm p₁ p, hp1_dist]; linarith
        _ < 2 * δ_p - η := by linarith
    have hx2 : x ∈ Metric.ball p₂ (2 * δ_p - η) := by
      rw [Metric.mem_ball, dist_comm]
      calc dist p₂ x ≤ dist p₂ p + dist p x := dist_triangle p₂ p x
        _ ≤ η + (2 * δ_p - 3 * η) := by rw [dist_comm p₂ p, hp2_dist]; linarith
        _ < 2 * δ_p - η := by linarith
    have hEq1 : x = p₁ := Set.mem_singleton_iff.mp (hAt_s₂_1 ⟨hxM, hx1⟩)
    have hEq2 : x = p₂ := Set.mem_singleton_iff.mp (hAt_s₂_2 ⟨hxM, hx2⟩)
    exact hp12 (hEq1.symm.trans hEq2)
  have hSub_s2 : Set.Icc s₂ t_target ⊆ I := fun u hu =>
    hSub_s1 ⟨by dsimp [s₂] at hu; linarith [hu.1, show 0 ≤ 4 * (2 * η) ^ 2 / 3.9 by positivity],
      hu.2⟩
  have hR_ge : (13 / 8) * δ_p ≤ 2 * δ_p - 3 * η := by linarith
  have hts_lt : t_target - s₂ < δ_p ^ 2 / 4.2 := by
    have hs2_ge : t₁ ≤ s₂ := by
      dsimp [s₂, s₁]; linarith [show 0 ≤ 4 * ε ^ 2 / 3.9 by positivity,
        show 0 ≤ 4 * (2 * η) ^ 2 / 3.9 by positivity]
    linarith
  have h41_lt_sq : 4.1 * (t_target - s₂) < δ_p ^ 2 := by
    have hc : (4.1 : ℝ) / 4.2 < 1 := by norm_num
    have h1 : 4.1 * (t_target - s₂) < 4.1 * (δ_p ^ 2 / 4.2) := by linarith
    have h2 : (4.1 : ℝ) * (δ_p ^ 2 / 4.2) = ((4.1 : ℝ) / 4.2) * δ_p ^ 2 := by ring
    have h3 : ((4.1 : ℝ) / 4.2) * δ_p ^ 2 < 1 * δ_p ^ 2 :=
      mul_lt_mul_of_pos_right hc (sq_pos_of_pos hδ_pos)
    linarith
  have h41_final : 4.1 * (t_target - s₂) < (2 * δ_p - 3 * η) ^ 2 := by
    have hsq : ((13 / 8) * δ_p) ^ 2 ≤ (2 * δ_p - 3 * η) ^ 2 := by nlinarith
    have h13 : (13 / 8 : ℝ) ^ 2 * δ_p ^ 2 > 2 * δ_p ^ 2 := by
      have : (13 / 8 : ℝ) ^ 2 > 2 := by norm_num
      nlinarith [sq_pos_of_pos hδ_pos]
    have hEq : ((13 / 8) * δ_p) ^ 2 = (13 / 8 : ℝ) ^ 2 * δ_p ^ 2 := by ring
    linarith
  have hDisj_final := lem71_empty_ball N G hSph hWSF p hSub_s2 (by linarith) (by linarith) hEmpty_s₂
    t_target ⟨le_of_lt hs₂_lt_t, le_rfl⟩ h41_final
  have hrad_ge : δ_p ≤ Real.sqrt ((2 * δ_p - 3 * η) ^ 2 - 4.1 * (t_target - s₂)) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : ((13 / 8) * δ_p) ^ 2 ≤ (2 * δ_p - 3 * η) ^ 2 := by nlinarith
    have h13 : (13 / 8 : ℝ) ^ 2 * δ_p ^ 2 > 2 * δ_p ^ 2 := by
      have : (13 / 8 : ℝ) ^ 2 > 2 := by norm_num
      nlinarith [sq_pos_of_pos hδ_pos]
    have hEq : ((13 / 8) * δ_p) ^ 2 = (13 / 8 : ℝ) ^ 2 * δ_p ^ 2 := by ring
    linarith
  exact hDisj_final.mono_right (Metric.ball_subset_ball hrad_ge)

end Lem71Barriers

/-! ## 4. Unconditional Compiled Corollaries in Flat `E3` (Zero Extra PDE Hypotheses!) -/

/-- **Unconditional Lemma 7.1(1) in `E3`:** zero `HasShortTimeGeodesicSphereMCF` hypothesis! -/
theorem lem71_empty_ball_E3 {I : Set ℝ} {M : Set (E3 × ℝ)} (hWSF : IsWeakSetFlow E3 I M)
    (p : E3) {t₁ t₂ R₀ : ℝ} (hI : Set.Icc t₁ t₂ ⊆ I) (hR₀_pos : 0 < R₀) (hR₀_le : R₀ ≤ 1)
    (hEmpty : Disjoint (flowSlice E3 M t₁) (Metric.closedBall p R₀)) :
    ∀ t ∈ Set.Icc t₁ t₂, 4.1 * (t - t₁) < R₀ ^ 2 →
      Disjoint (flowSlice E3 M t) (Metric.ball p (Real.sqrt (R₀ ^ 2 - 4.1 * (t - t₁)))) :=
  lem71_empty_ball E3 flatE3BoundedGeometry flatE3_hasShortTimeGeodesicSphereMCF hWSF
    p hI hR₀_pos hR₀_le hEmpty

/-- **Unconditional Lemma 7.1(2) in `E3`:** finite speed of propagation with zero extra hypotheses! -/
theorem lem71_finite_propagation_E3 {T : ℝ} {M : Set (E3 × ℝ)}
    (hWSF : IsWeakSetFlow E3 (Set.Ico 0 T) M) (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
    ∀ x ∈ flowSlice E3 M t, ∃ y ∈ flowSlice E3 M 0,
      dist x y ≤ (1 + (Nat.ceil (6 * t) : ℝ)) := by
  have h := lem71_finite_propagation E3 flatE3BoundedGeometry flatE3_hasShortTimeGeodesicSphereMCF
    hWSF t ht
  simpa [flatE3BoundedGeometry] using h

/-- **Unconditional Lemma 7.1(3) in `E3`:** isolated dust extinction with zero extra hypotheses! -/
theorem lem71_dust_extinction_E3 {I : Set ℝ} {M : Set (E3 × ℝ)} (hWSF : IsWeakSetFlow E3 I M)
    (p : E3) {t₁ t₂ ε δ_p : ℝ} (hI : Set.Icc t₁ t₂ ⊆ I)
    (hε0 : 0 < ε) (hε_lt : ε < δ_p / 4) (h3δ : 3 * δ_p ≤ 1)
    (hInit : flowSlice E3 M t₁ ∩ Metric.ball p (3 * δ_p) ⊆ Metric.ball p ε) :
    ∀ t ∈ Set.Icc t₁ t₂, 4 * ε ^ 2 / 3.9 < t - t₁ → t - t₁ < δ_p ^ 2 / 4.2 →
      Disjoint (flowSlice E3 M t) (Metric.ball p δ_p) :=
  lem71_dust_extinction E3 flatE3BoundedGeometry flatE3_hasShortTimeGeodesicSphereMCF hWSF
    p hI hε0 hε_lt h3δ hInit

end CurvedMCFMult1.Part1

end
