/-
Copyright (c) 2026 Brian C. Albrecht. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian C. Albrecht
-/
import LeanPriceControls.Defs
import Mathlib.Analysis.Convex.Extreme

/-!
# Proposition 2: Greedy Allocation
Paper reference: Proposition 2, lines 242-244.
-/

open scoped BigOperators
open Set

namespace LeanPriceControls

variable {n : ℕ}

/-- Linear function on compact convex set attains minimum at extreme point.
This is the fundamental theorem of LP for our setting. -/
theorem linear_min_at_extremePoint
    {S : Set (Fin n → ℝ)}
    (hS_compact : IsCompact S) (hS_convex : Convex ℝ S) (hS_ne : S.Nonempty)
    (c : Fin n → ℝ) :
    ∃ x ∈ S, x ∈ S.extremePoints ℝ ∧
      IsMinOn (fun q => ∑ i, c i * q i) S x := by
  sorry

/-- Proposition 2: Under distinct costs and nondegeneracy, the cost-minimizing
allocation over the feasible set is unique and greedy.
Paper: Proposition 2, lines 242-244. -/
theorem prop2_greedy
    (q_bar : Fin n → ℝ) (Q_bar : ℝ)
    (c : Fin n → ℝ) (hc : Function.Injective c)
    (hq_bar_pos : ∀ i, 0 < q_bar i)
    (hQ_pos : 0 < Q_bar)
    (hQ_lt : Q_bar < ∑ i, q_bar i)
    (hQ_nondegen : ∀ S : Finset (Fin n), Q_bar ≠ ∑ i ∈ S, q_bar i) :
    ∃! q, q ∈ FeasibleSet q_bar Q_bar ∧
      IsMinOn (fun q => ∑ i, c i * q i) (FeasibleSet q_bar Q_bar) q := by
  sorry

end LeanPriceControls
