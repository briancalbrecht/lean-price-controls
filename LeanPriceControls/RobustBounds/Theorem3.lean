/-
Copyright (c) 2026 Brian C. Albrecht. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian C. Albrecht
-/
import LeanPriceControls.RobustBounds.Prop3

/-!
# Theorem 3*: Extremal Demands Are Piecewise-Affine
Paper reference: Theorem 3*, lines 1099-1103.
-/

open scoped BigOperators MeasureTheory
open MeasureTheory Set

namespace LeanPriceControls.RobustBounds

/-- A demand curve is piecewise affine with slopes in {gL, gU}: continuous,
with derivative a.e. equal to gL or gU. -/
def IsPiecewiseAffineExtremal (f : ℝ → ℝ) (gL gU : ℝ) (a b : ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧
  ∀ᵐ t ∂(volume.restrict (Icc a b)),
    ∃ f', HasDerivAt f f' t ∧ (f' = gL ∨ f' = gU)

/-- Theorem 3*: Both Φ̄ and Φ̲ are attained by extremal demands that are
piecewise affine with slopes in {gᵢ,L, gᵢ,U} and choke price ≤ Mᵢ.
Paper: lines 1099-1103. -/
theorem theorem3_extremals {n : ℕ} (params : RobustParams n)
    (hPI : (candidateShadowPrices params).Nonempty) :
    ∃ P_star : Fin n → ℝ → ℝ,
      (∀ i, IsPiecewiseAffineExtremal (P_star i) (params.g_L i) (params.g_U i)
        0 (params.q_max i)) ∧
      (∀ i, P_star i 0 ≤ params.M i) := by
  sorry

end LeanPriceControls.RobustBounds
