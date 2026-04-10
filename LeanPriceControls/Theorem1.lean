/-
Copyright (c) 2026 Brian C. Albrecht. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian C. Albrecht
-/
import LeanPriceControls.Prop1
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Theorem 1 — Worst-Case Allocation

This file formalizes Theorem 1 from the paper:

> Under a binding price ceiling the worst-case misallocation occurs at an
> extreme point (vertex) of the feasible set, satisfying a cutoff
> characterization.

## Main results

* `misallocationLoss_convexOn` — V(q) = W(q*) − W(q) is convex on F.
* `theorem1_vertex` — Theorem 1(i): worst case at a vertex of F.
* `theorem1_cutoff` — Theorem 1(ii): cutoff λ_worst characterization.
* `theorem1_single` — Theorem 1(iii): single-market case.

## References

* Albrecht, "Price Controls and Misallocation", Theorem 1 (Section 4)
* Appendix A.1 for the proof
-/

noncomputable section

open scoped BigOperators MeasureTheory
open MeasureTheory Set Finset LeanPriceControls

namespace LeanPriceControls

variable {n : ℕ}
variable (P : Fin n → ℝ → ℝ)
variable (p_bar : ℝ)
variable (q_bar : Fin n → ℝ)
variable (Q_bar : ℝ)

/-! ## Convexity of misallocation loss -/

/-- **Misallocation loss is convex on the feasible set.**

V(q) = W(q*) − W(q) is convex because W is concave (by `grossSurplus_concaveOn`)
and V = const − W, so negating a concave function gives a convex function.
This is the key structural property: maximizing a convex function over a
compact convex set (a polytope) is attained at a vertex. -/
theorem misallocationLoss_convexOn
    (hP_anti : ∀ i, AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 (q_bar i)))
    (hq_pos : ∀ i, 0 ≤ q_bar i)
    (q_star : Fin n → ℝ) :
    ConvexOn ℝ (FeasibleSet q_bar Q_bar) (misallocationLoss P p_bar q_star) := by
  -- V(q) = W(q*) - W(q). We define W' = consumerSurplus for shifted demand (P_i - p_bar).
  -- Each per-market primitive is concave (antitone integrand), so their sum is concave.
  -- Then V = const - W' is convex.
  -- Step 1: Build per-market concavity for the shifted demand
  have hcs_concave : ConcaveOn ℝ (FeasibleSet q_bar Q_bar)
      (fun q => ∑ i, ∫ t in (0 : ℝ)..q i, (P i t - p_bar)) := by
    constructor
    · exact feasibleSet_convex q_bar Q_bar
    · intro x hx y hy a b ha hb hab
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hci : ConcaveOn ℝ (Icc 0 (q_bar i)) (fun q => ∫ t in (0 : ℝ)..q, (P i t - p_bar)) :=
        grossSurplus_i_concaveOn (fun j => fun t => P j t - p_bar) q_bar i
          (fun u hu v hv huv => sub_le_sub_right (hP_anti i hu hv huv) p_bar)
          ((hP_cont i).sub continuousOn_const)
          (hq_pos i)
      exact hci.2 ⟨(hx.1 i).1, (hx.1 i).2⟩ ⟨(hy.1 i).1, (hy.1 i).2⟩ ha hb hab
  -- Step 2: misallocationLoss = const - (concave function), which is convex.
  -- misallocationLoss P p_bar q_star q = consumerSurplus P p_bar q_star - consumerSurplus P p_bar q
  -- = (∑ i, ∫ ..q_star_i..) - (∑ i, ∫ ..q_i..)
  -- This is fun q => C - f(q) where f is concave.
  have : misallocationLoss P p_bar q_star = fun q =>
      (∑ i, ∫ t in (0 : ℝ)..q_star i, (P i t - p_bar)) -
      (∑ i, ∫ t in (0 : ℝ)..q i, (P i t - p_bar)) := by
    ext q
    simp [misallocationLoss, consumerSurplus, consumerSurplus_i]
  rw [this]
  exact (convexOn_const _ (feasibleSet_convex q_bar Q_bar)).sub hcs_concave

/-! ## Theorem 1(i): Worst case at vertex -/

/-- **Theorem 1(i).** There exists a worst-case allocation `q_w` that
maximizes the misallocation loss V over the feasible set F, and `q_w` is
an extreme point (vertex) of F.

At such a vertex, q_i ∈ {0, q̄_i} for all but at most one market i.
This follows from convexity of V: a convex function on a compact convex
polytope attains its maximum at a vertex. -/
theorem theorem1_vertex
    (hP_anti : ∀ i, AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 (q_bar i)))
    (hq_pos : ∀ i, 0 ≤ q_bar i)
    (hn : 0 < n)
    (hQ_pos : 0 < Q_bar)
    (hq_pos' : ∀ i, 0 < q_bar i)
    (hQ_le : Q_bar ≤ ∑ i, q_bar i)
    (q_star : Fin n → ℝ) :
    ∃ q_w, q_w ∈ FeasibleSet q_bar Q_bar ∧
      q_w ∈ (FeasibleSet q_bar Q_bar).extremePoints ℝ ∧
      IsMaxOn (misallocationLoss P p_bar q_star) (FeasibleSet q_bar Q_bar) q_w := by
  set F := FeasibleSet q_bar Q_bar
  set V := misallocationLoss P p_bar q_star
  have hV_convex := misallocationLoss_convexOn P p_bar q_bar Q_bar hP_anti hP_cont hq_pos q_star
  -- F is nonempty and compact
  have hF_ne : F.Nonempty := feasibleSet_nonempty q_bar Q_bar hn hQ_pos hq_pos' hQ_le
  have hF_compact : IsCompact F := feasibleSet_isCompact q_bar Q_bar hq_pos
  have hF_convex : Convex ℝ F := feasibleSet_convex q_bar Q_bar
  -- V is continuous on F (each integral primitive is continuous)
  -- Auxiliary: per-market primitive is continuous
  have hprim_cont : ∀ i, ContinuousOn (fun u => ∫ t in (0 : ℝ)..u, (P i t - p_bar))
      (Icc 0 (q_bar i)) := by
    intro i
    have hPi_int : IntegrableOn (fun t => P i t - p_bar) (Set.uIcc 0 (q_bar i)) volume := by
      rw [Set.uIcc_of_le (hq_pos i)]
      exact ((hP_cont i).sub continuousOn_const).integrableOn_compact isCompact_Icc
    have := intervalIntegral.continuousOn_primitive_interval hPi_int
    rwa [Set.uIcc_of_le (hq_pos i)] at this
  have hV_cont : ContinuousOn V F := by
    -- V(q) = const - ∑ᵢ ∫_0^{q_i} (P_i - p_bar)
    -- The sum of compositions (primitive_i ∘ proj_i) is continuous.
    apply ContinuousOn.sub continuousOn_const
    apply continuousOn_finset_sum
    intro i _
    exact (hprim_cont i).comp (continuous_apply i).continuousOn
      (fun q hq => ⟨(hq.1 i).1, (hq.1 i).2⟩)
  -- V attains its maximum on F
  obtain ⟨q_max, hq_max_mem, hq_max_isMax⟩ := hF_compact.exists_isMaxOn hF_ne hV_cont
  -- The set of maximizers is a face of F, so by Krein-Milman it has an extreme point of F.
  -- Argmax face: S = {q ∈ F | V q ≥ V q_max} = {q ∈ F | V q = V q_max}
  set S := {q ∈ F | ∀ q' ∈ F, V q' ≤ V q}
  have hS_sub : S ⊆ F := fun q hq => hq.1
  have hS_ne : S.Nonempty := ⟨q_max, hq_max_mem, fun q' hq' => hq_max_isMax hq'⟩
  -- S is extreme in F: if q = t*x + (1-t)*y with x,y ∈ F and q ∈ S,
  -- then V(q) ≤ t*V(x) + (1-t)*V(y) ≤ max(V(x), V(y)) = V(q) forces V(x) = V(y) = V(q).
  have hS_extreme : IsExtreme ℝ F S := by
    refine ⟨hS_sub, fun x hxF y hyF q hqS hq_open => ?_⟩
    -- Goal: x ∈ S, i.e., x ∈ F ∧ ∀ q' ∈ F, V q' ≤ V x
    -- q ∈ openSegment ℝ x y, so q = a • x + b • y for some 0 < a, 0 < b, a + b = 1
    obtain ⟨a, b, ha, hb, hab, hq_eq⟩ := hq_open
    have hq_max' := hqS.2
    -- By convexity: V(a • x + b • y) ≤ a • V(x) + b • V(y)
    have hconv : V q ≤ a * V x + b * V y := by
      calc V q = V (a • x + b • y) := by rw [hq_eq]
        _ ≤ a • V x + b • V y := hV_convex.2 hxF hyF (le_of_lt ha) (le_of_lt hb) (by linarith)
        _ = a * V x + b * V y := by simp [smul_eq_mul]
    -- But V(x) ≤ V(q) and V(y) ≤ V(q) since q is a maximizer
    have hVx : V x ≤ V q := hq_max' x hxF
    have hVy : V y ≤ V q := hq_max' y hyF
    -- V(q) ≤ a*V(x) + b*V(y) ≤ a*V(q) + b*V(q) = V(q), so V(x) = V(q)
    have hVx_eq : V x = V q := by
      -- a*(Vq - Vx) + b*(Vq - Vy) = Vq - (a*Vx + b*Vy) ≤ 0 (by hconv)
      -- But each term is ≥ 0, so both are 0.
      have h1 : a * (V q - V x) ≥ 0 := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hVx)
      have h2 : b * (V q - V y) ≥ 0 := mul_nonneg (le_of_lt hb) (sub_nonneg.mpr hVy)
      have h3 : a * (V q - V x) + b * (V q - V y) ≤ 0 := by
        have heq : a * (V q - V x) + b * (V q - V y) =
            (a + b) * V q - (a * V x + b * V y) := by ring
        have hab1 : (a + b) * V q = V q := by rw [hab, one_mul]
        linarith
      have h4 : a * (V q - V x) = 0 := le_antisymm (by linarith) h1
      have h5 : V q - V x = 0 := by
        rcases (mul_eq_zero.mp h4) with ha0 | h
        · linarith
        · linarith
      linarith
    -- x ∈ S
    exact ⟨hxF, fun q' hq'F => by rw [hVx_eq]; exact hq_max' q' hq'F⟩
  -- S is compact (closed subset of compact F)
  -- S = {q ∈ F | V q = V q_max} because S exactly captures the maximizers.
  have hS_eq : S = F ∩ {q | V q = V q_max} := by
    ext q
    constructor
    · intro ⟨hqF, hq_max'⟩
      exact ⟨hqF, le_antisymm (hq_max_isMax hqF) (hq_max' q_max hq_max_mem)⟩
    · intro ⟨hqF, hq_eq⟩
      exact ⟨hqF, fun q' hq'F => by rw [hq_eq]; exact hq_max_isMax hq'F⟩
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    -- F ∩ {q | V q = V q_max} = F ∩ V⁻¹'({V q_max}), which is closed
    -- by ContinuousOn.preimage_isClosed_of_isClosed
    have hS_closed : IsClosed (F ∩ V ⁻¹' {V q_max}) :=
      hV_cont.preimage_isClosed_of_isClosed (feasibleSet_isClosed q_bar Q_bar) isClosed_singleton
    -- F ∩ {q | V q = V q_max} = F ∩ V⁻¹'({V q_max})
    have hS_form : F ∩ {q | V q = V q_max} = F ∩ V ⁻¹' {V q_max} := by
      ext q; simp [Set.mem_preimage, Set.mem_singleton_iff]
    rw [hS_form]
    exact hF_compact.of_isClosed_subset hS_closed Set.inter_subset_left
  -- Krein-Milman: S has an extreme point
  obtain ⟨q_w, hq_w_ext_S⟩ := IsCompact.extremePoints_nonempty hS_compact hS_ne
  -- An extreme point of a face S of F is an extreme point of F
  have hq_w_ext_F := hS_extreme.extremePoints_subset_extremePoints hq_w_ext_S
  have hq_w_mem : q_w ∈ F := extremePoints_subset hq_w_ext_F
  have hq_w_max : IsMaxOn V F q_w := by
    intro q' hq'
    exact (extremePoints_subset hq_w_ext_S).2 q' hq'
  exact ⟨q_w, hq_w_mem, hq_w_ext_F, hq_w_max⟩

/-! ## Theorem 1(ii): Cutoff characterization -/

/-- **Theorem 1(ii).** For any worst-case allocation `q_w`, there exists a
cutoff `λ_worst ≥ 0` such that:
- Interior markets: P i (q_w i) = λ_worst
- Empty markets (q_w i = 0): P i 0 ≥ λ_worst
- Saturated markets (q_w i = q̄_i): P i (q̄_i) ≤ λ_worst

This is the KKT condition for minimizing gross surplus over the polytope F.
Markets with high choke prices receive nothing; markets with low shadow
prices are flooded. -/
theorem theorem1_cutoff
    (hP_anti : ∀ i, AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 (q_bar i)))
    (hq_pos : ∀ i, 0 ≤ q_bar i)
    (q_star : Fin n → ℝ)
    (q_w : Fin n → ℝ)
    (hq_w_feas : q_w ∈ FeasibleSet q_bar Q_bar)
    (hq_w_max : IsMaxOn (misallocationLoss P p_bar q_star)
                  (FeasibleSet q_bar Q_bar) q_w) :
    ∃ lam_worst : ℝ, 0 ≤ lam_worst ∧
      (∀ i, 0 < q_w i → q_w i < q_bar i → P i (q_w i) = lam_worst) ∧
      (∀ i, q_w i = 0 → P i 0 ≥ lam_worst) ∧
      (∀ i, q_w i = q_bar i → P i (q_bar i) ≤ lam_worst) := by
  sorry

/-! ## Theorem 1(iii): Single-market case -/

/-- **Theorem 1(iii).** When Q̄ fits in a single market (Q̄ ≤ q̄_j for some j),
the worst-case allocation puts all supply in the market with the smallest
gross surplus integral ∫₀^{Q̄} Pⱼ(x) dx.

This is the market where the supply generates the least total value,
not necessarily the one with the lowest marginal price P_j(Q̄). -/
theorem theorem1_single
    (hP_anti : ∀ i, AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 (q_bar i)))
    (hq_pos : ∀ i, 0 ≤ q_bar i)
    (q_star : Fin n → ℝ)
    (j : Fin n)
    (hQ_fits : Q_bar ≤ q_bar j)
    (hQ_pos : 0 ≤ Q_bar)
    -- j minimizes the gross surplus integral over all markets that can absorb Q̄
    (hj_min : ∀ k, Q_bar ≤ q_bar k →
      grossSurplus_i P j Q_bar ≤ grossSurplus_i P k Q_bar) :
    -- The allocation that puts all Q̄ in market j is worst-case
    let q_j := fun i => if i = j then Q_bar else 0
    q_j ∈ FeasibleSet q_bar Q_bar ∧
      IsMaxOn (misallocationLoss P p_bar q_star) (FeasibleSet q_bar Q_bar) q_j := by
  sorry

end LeanPriceControls
