/-
Copyright (c) 2026 Brian C. Albrecht. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian C. Albrecht
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-!
# Price Controls — Core Definitions

This file defines the core mathematical objects for the price controls
misallocation model:

* `FeasibleSet` — the set of allocations satisfying box constraints and
  an adding-up constraint (Section 4 of the paper).
* `grossSurplus_i`, `grossSurplus` — per-market and total gross surplus W̃.
* `consumerSurplus_i`, `consumerSurplus` — per-market and total consumer
  surplus W (net of price-ceiling revenue).
* `EqualizesShadow` — the equal-shadow-price condition (Definition 2).
* `misallocationLoss` — the welfare loss from misallocation (Definition 3).

We also prove basic properties of the feasible set: convexity, closedness,
compactness, and nonemptiness.

## References

* Albrecht, "Price Controls and Misallocation", Section 4
-/

noncomputable section

open scoped BigOperators MeasureTheory
open MeasureTheory Set Finset

namespace LeanPriceControls

/-! ## Parameters and assumptions -/

variable {n : ℕ}
variable (p_bar : ℝ)
variable (q_bar : Fin n → ℝ)
variable (Q_bar : ℝ)
variable (P : Fin n → ℝ → ℝ)

/-! ## Feasible set -/

/-- The feasible set F = {q | ∀ i, 0 ≤ qᵢ ≤ q̄ᵢ, and Σ qᵢ = Q̄}.
This is a polytope: the intersection of box constraints with a hyperplane.
See paper, Section 4. -/
def FeasibleSet (q_bar : Fin n → ℝ) (Q_bar : ℝ) : Set (Fin n → ℝ) :=
  {q | (∀ i, 0 ≤ q i ∧ q i ≤ q_bar i) ∧ ∑ i, q i = Q_bar}

/-! ## Surplus definitions -/

/-- Per-market gross surplus: W̃ᵢ(q) = ∫₀^q Pᵢ(x) dx.
This is the area under the inverse demand curve from 0 to q.
See paper, Section 4. -/
def grossSurplus_i (P : Fin n → ℝ → ℝ) (i : Fin n) (q : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..q, P i x

/-- Total gross surplus: W̃(q) = Σᵢ W̃ᵢ(qᵢ).
See paper, Section 4. -/
def grossSurplus (P : Fin n → ℝ → ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ i, grossSurplus_i P i (q i)

/-- Per-market consumer surplus: Wᵢ(q) = ∫₀^q (Pᵢ(x) - p̄) dx.
This nets out the price-ceiling revenue p̄ · q from gross surplus.
See paper, Section 4. -/
def consumerSurplus_i (P : Fin n → ℝ → ℝ) (p_bar : ℝ) (i : Fin n) (q : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..q, (P i x - p_bar)

/-- Total consumer surplus: W(q) = Σᵢ Wᵢ(qᵢ).
See paper, Section 4. -/
def consumerSurplus (P : Fin n → ℝ → ℝ) (p_bar : ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ i, consumerSurplus_i P p_bar i (q i)

/-! ## Equal shadow prices (Definition 2) -/

/-- A feasible allocation `q` equalizes shadow prices at level `p_star` if:
- Interior markets have P i (q i) = p_star
- Saturated markets (qᵢ = q̄ᵢ) have P i (q i) ≥ p_star
- Empty markets (qᵢ = 0) have P i 0 ≤ p_star

This is the first-order condition for welfare maximization over the
feasible set. See paper, Definition 2. -/
structure EqualizesShadow (P : Fin n → ℝ → ℝ) (q_bar : Fin n → ℝ)
    (q : Fin n → ℝ) (p_star : ℝ) : Prop where
  interior : ∀ i, 0 < q i → q i < q_bar i → P i (q i) = p_star
  saturated : ∀ i, q i = q_bar i → P i (q i) ≥ p_star
  empty : ∀ i, q i = 0 → P i 0 ≤ p_star

/-! ## Misallocation loss (Definition 3) -/

/-- Misallocation deadweight loss: W(q*) - W(q).
The welfare loss from allocation `q` relative to the efficient
allocation `q_star`. See paper, Definition 3. -/
def misallocationLoss (P : Fin n → ℝ → ℝ) (p_bar : ℝ)
    (q_star q : Fin n → ℝ) : ℝ :=
  consumerSurplus P p_bar q_star - consumerSurplus P p_bar q

/-! ## Basic properties of the feasible set -/

/-- The feasible set is convex: any convex combination of feasible
allocations is again feasible. This follows because box constraints
define a convex set and the adding-up constraint is linear. -/
theorem feasibleSet_convex :
    Convex ℝ (FeasibleSet q_bar Q_bar) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    obtain ⟨hx_box, _hx_sum⟩ := hx
    obtain ⟨hy_box, _hy_sum⟩ := hy
    constructor
    · -- 0 ≤ a * xᵢ + b * yᵢ
      apply add_nonneg
      · exact mul_nonneg ha (hx_box i).1
      · exact mul_nonneg hb (hy_box i).1
    · -- a * xᵢ + b * yᵢ ≤ q̄ᵢ
      calc a * x i + b * y i
          ≤ a * q_bar i + b * q_bar i := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (hx_box i).2 ha
            · exact mul_le_mul_of_nonneg_left (hy_box i).2 hb
        _ = (a + b) * q_bar i := by ring
        _ = q_bar i := by rw [hab, one_mul]
  · -- Σ (a * xᵢ + b * yᵢ) = Q̄
    show ∑ i : Fin n, (a • x + b • y) i = Q_bar
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hx.2, hy.2]
    have h : a * Q_bar + b * Q_bar = (a + b) * Q_bar := by ring
    rw [h, hab, one_mul]

/-- The feasible set is closed. It is the intersection of closed box
constraints and a closed hyperplane. -/
theorem feasibleSet_isClosed :
    IsClosed (FeasibleSet q_bar Q_bar) := by
  have h1 : FeasibleSet q_bar Q_bar =
      (Set.pi Set.univ (fun i => Set.Icc 0 (q_bar i))) ∩
      {q | ∑ i, q i = Q_bar} := by
    ext q
    simp only [FeasibleSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_pi,
               Set.mem_univ, true_implies, Set.mem_Icc]
  rw [h1]
  exact IsClosed.inter (isClosed_set_pi (fun i _ => isClosed_Icc))
    (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)

/-- The feasible set is compact. It is closed and bounded in finite
dimensions. -/
theorem feasibleSet_isCompact (hq : ∀ i, 0 ≤ q_bar i) :
    IsCompact (FeasibleSet q_bar Q_bar) := by
  apply IsCompact.of_isClosed_subset
      (isCompact_univ_pi (fun i => isCompact_Icc))
      (feasibleSet_isClosed q_bar Q_bar)
  intro q hq_mem
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  exact hq_mem.1

/-- The feasible set is nonempty when Q̄ > 0 and Q̄ ≤ Σ q̄ᵢ,
with all q̄ᵢ > 0. The proportional allocation qᵢ = (Q̄ / Σ q̄ⱼ) · q̄ᵢ
is a witness. -/
theorem feasibleSet_nonempty
    (hn : 0 < n)
    (hQ_pos : 0 < Q_bar)
    (hq_pos : ∀ i, 0 < q_bar i)
    (hQ_le : Q_bar ≤ ∑ i, q_bar i) :
    (FeasibleSet q_bar Q_bar).Nonempty := by
  -- Witness: proportional allocation qᵢ = (Q̄ / Σ q̄ⱼ) · q̄ᵢ
  set S := ∑ i, q_bar i with hS_def
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ => hq_pos i) Finset.univ_nonempty
  refine ⟨fun i => (Q_bar / S) * q_bar i, ?_, ?_⟩
  · intro i
    constructor
    · exact mul_nonneg (div_nonneg (le_of_lt hQ_pos) (le_of_lt hS_pos)) (le_of_lt (hq_pos i))
    · calc (Q_bar / S) * q_bar i
          ≤ 1 * q_bar i := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt (hq_pos i))
            exact (div_le_one hS_pos).mpr hQ_le
        _ = q_bar i := one_mul _
  · -- Σ (Q̄/S) * q̄ᵢ = Q̄
    simp only [← Finset.mul_sum]
    rw [div_mul_cancel₀]
    exact ne_of_gt hS_pos

/-- Consumer surplus equals gross surplus minus p̄ · Q̄ on the feasible set.
That is, W(q) = W̃(q) - p̄ · Q̄ for q ∈ F.
Requires integrability of each Pᵢ on [0, qᵢ]. -/
theorem consumerSurplus_eq_grossSurplus_sub
    (q : Fin n → ℝ) (hq : q ∈ FeasibleSet q_bar Q_bar)
    (hP_int : ∀ i, IntervalIntegrable (P i) volume 0 (q i)) :
    consumerSurplus P p_bar q =
      grossSurplus P q - p_bar * Q_bar := by
  sorry

end LeanPriceControls
