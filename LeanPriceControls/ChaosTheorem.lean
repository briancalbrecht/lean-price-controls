/-
Copyright (c) 2026 Brian C. Albrecht. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian C. Albrecht
-/
import LeanPriceControls.Defs
import LeanPriceControls.Prop2
import Mathlib.Topology.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Theorem 2: Chaos Theorem
Paper reference: Theorem 2, lines 262-269.
-/

noncomputable section

open scoped BigOperators MeasureTheory
open MeasureTheory Set

namespace LeanPriceControls

variable {n : ℕ} (q_bar : Fin n → ℝ) (Q_bar : ℝ)

/-- Adjacent vertices: v, w differ in exactly two coordinates.
w - v = Δ(eₛ - eᵣ) for r ≠ s, Δ > 0. Paper: Equation (A5). -/
def AdjacentVertices (v w : Fin n → ℝ) : Prop :=
  v ∈ FeasibleSet q_bar Q_bar ∧
  w ∈ FeasibleSet q_bar Q_bar ∧
  v ∈ (FeasibleSet q_bar Q_bar).extremePoints ℝ ∧
  w ∈ (FeasibleSet q_bar Q_bar).extremePoints ℝ ∧
  ∃ r s : Fin n, r ≠ s ∧ ∃ Δ : ℝ, 0 < Δ ∧
    ∀ i, w i - v i = if i = s then Δ else if i = r then -Δ else 0

/-- Normal cone: cost vectors making v optimal.
N_v = {c | c · v ≤ c · w for all feasible w}. Paper: Remark 1. -/
def normalCone (v : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { c | ∀ w ∈ FeasibleSet q_bar Q_bar, ∑ i, c i * v i ≤ ∑ i, c i * w i }

/-- Welfare jump when switching from v to w. Paper: lines 249-252. -/
noncomputable def welfareJump (P : Fin n → ℝ → ℝ) (v w : Fin n → ℝ)
    (r s : Fin n) : ℝ :=
  (∫ x in (0 : ℝ)..(w s), P s x) - (∫ x in (0 : ℝ)..(v s), P s x) -
  ((∫ x in (0 : ℝ)..(v r), P r x) - (∫ x in (0 : ℝ)..(w r), P r x))

/-- Transition Lemma (sorry'd -- needs transversality).
Paper: lines 784-789. -/
theorem lemma_trans
    (v w : Fin n → ℝ) (hadj : AdjacentVertices q_bar Q_bar v w)
    (c_star : Fin n → ℝ)
    (hc_tie : c_star ∈ normalCone q_bar Q_bar v ∧ c_star ∈ normalCone q_bar Q_bar w) :
    ∃ (ε : ℝ) (_ : 0 < ε) (γ : ℝ → Fin n → ℝ),
      γ 0 = c_star ∧
      (∀ t ∈ Ioo (-ε) 0,
        ∀ u ∈ FeasibleSet q_bar Q_bar, ∑ i, γ t i * v i ≤ ∑ i, γ t i * u i) ∧
      (∀ t ∈ Ioo 0 ε,
        ∀ u ∈ FeasibleSet q_bar Q_bar, ∑ i, γ t i * w i ≤ ∑ i, γ t i * u i) := by
  sorry  -- Requires transversality theory not in Mathlib

/-- Jump Lemma (sorry'd -- blocked by Trans).
Paper: lines 801-806. -/
theorem lemma_jump
    (P : Fin n → ℝ → ℝ) (v w : Fin n → ℝ)
    (hadj : AdjacentVertices q_bar Q_bar v w)
    (r s : Fin n) (_ : r ≠ s)
    (_ : welfareJump P v w r s ≠ 0) :
    True := by  -- Simplified; full statement involves γ from lemma_trans
  sorry  -- Blocked by lemma_trans

/-- Theorem 2 (Chaos): Near any tie-point, arbitrarily small perturbations
cause allocation to jump between vertices. Paper: lines 262-269. -/
theorem chaos_theorem
    (P : Fin n → ℝ → ℝ)
    (v w : Fin n → ℝ) (hadj : AdjacentVertices q_bar Q_bar v w)
    (r s : Fin n) (_ : r ≠ s)
    (_ : welfareJump P v w r s ≠ 0)
    (c_star : Fin n → ℝ)
    (hc_tie : c_star ∈ normalCone q_bar Q_bar v ∧ c_star ∈ normalCone q_bar Q_bar w) :
    ∀ U : Set (Fin n → ℝ), IsOpen U → c_star ∈ U →
      ∃ c₁ c₂ : Fin n → ℝ, c₁ ∈ U ∧ c₂ ∈ U ∧
        (∀ u ∈ FeasibleSet q_bar Q_bar, ∑ i, c₁ i * v i ≤ ∑ i, c₁ i * u i) ∧
        (∀ u ∈ FeasibleSet q_bar Q_bar, ∑ i, c₂ i * w i ≤ ∑ i, c₂ i * u i) := by
  sorry

/-- Corollary 1: In every neighborhood of the tie-point, there exist parameters
making v optimal and parameters making w optimal. Paper: lines 271-274. -/
theorem chaos_corollary1
    (P : Fin n → ℝ → ℝ)
    (v w : Fin n → ℝ) (hadj : AdjacentVertices q_bar Q_bar v w)
    (r s : Fin n) (hrs : r ≠ s)
    (hΔW : welfareJump P v w r s ≠ 0)
    (c_star : Fin n → ℝ)
    (hc_tie : c_star ∈ normalCone q_bar Q_bar v ∧ c_star ∈ normalCone q_bar Q_bar w) :
    ∀ U : Set (Fin n → ℝ), IsOpen U → c_star ∈ U →
      ∃ c₁ c₂ : Fin n → ℝ, c₁ ∈ U ∧ c₂ ∈ U ∧
        (∀ u ∈ FeasibleSet q_bar Q_bar, ∑ i, c₁ i * v i ≤ ∑ i, c₁ i * u i) ∧
        (∀ u ∈ FeasibleSet q_bar Q_bar, ∑ i, c₂ i * w i ≤ ∑ i, c₂ i * u i) :=
  chaos_theorem q_bar Q_bar P v w hadj r s hrs hΔW c_star hc_tie

end LeanPriceControls
