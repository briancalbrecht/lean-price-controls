/-
Copyright (c) 2026 Brian C. Albrecht. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian C. Albrecht
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.ContinuousOn

/-!
# Lemma 4 — Triangle Inequality for Bang-Bang Control

This file formalizes Lemma 4 from Appendix A.5 of the paper:

> If a continuous path q has derivative bounded in [α, β] a.e., starts at q₀,
> and ends at q₀ + α(t₁ − t₀) + δ, then its integral over [t₀, t₁] is bounded
> below by the integral of the linear lower-bound path q̲(t) = q₀ + α(t − t₀)
> plus a "triangle" correction δ²/(2(β − α)).

The bound is tight if and only if q is bang-bang: derivative equals α on an
initial segment and β on a final segment.

This file is **self-contained** — it does not depend on `PriceControls.Defs`
or any other project file. It only needs Mathlib imports.

## Main definitions

* `lowerBoundPath` — The linear lower-bound path q̲(t) = q₀ + α · (t − t₀).

## Main results

* `lemma4_integral_bound` — The integral lower bound with triangle correction.
* `lemma4_equality` — Equality iff the path is bang-bang.

## References

* Albrecht, "Price Controls and Misallocation", Lemma 4 (Appendix A.5,
  lines 1011–1019)
-/

noncomputable section

open scoped MeasureTheory
open MeasureTheory Set

namespace LeanPriceControls.RobustBounds

/-! ## Lower-bound path -/

/-- The linear lower-bound path q̲(t) = q₀ + α · (t − t₀).
This is the path that a function with derivative constantly equal to α
would follow starting from q₀ at time t₀. -/
def lowerBoundPath (q₀ α t₀ : ℝ) : ℝ → ℝ :=
  fun t => q₀ + α * (t - t₀)

@[simp]
theorem lowerBoundPath_apply (q₀ α t₀ t : ℝ) :
    lowerBoundPath q₀ α t₀ t = q₀ + α * (t - t₀) :=
  rfl

theorem lowerBoundPath_start (q₀ α t₀ : ℝ) :
    lowerBoundPath q₀ α t₀ t₀ = q₀ := by
  simp [lowerBoundPath, sub_self, mul_zero]

theorem lowerBoundPath_continuous (q₀ α t₀ : ℝ) :
    Continuous (lowerBoundPath q₀ α t₀) := by
  unfold lowerBoundPath
  fun_prop

theorem lowerBoundPath_hasDerivAt (q₀ α t₀ t : ℝ) :
    HasDerivAt (lowerBoundPath q₀ α t₀) α t := by
  unfold lowerBoundPath
  have h1 : HasDerivAt (fun t => t - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have h2 : HasDerivAt (fun t => α * (t - t₀)) (α * 1) t := h1.const_mul α
  simp [mul_one] at h2
  exact h2.const_add q₀

/-! ## The bang-bang path (for the equality characterization) -/

/-- The bang-bang path that achieves equality in Lemma 4.
It follows slope α from t₀ to t₁ − h, then slope β from t₁ − h to t₁,
where h = δ/(β − α) is the switch time.

This path is the unique minimizer of the integral among paths with
derivative in [α, β] and the given boundary conditions. -/
def bangBangPath (q₀ α β t₀ t₁ δ : ℝ) : ℝ → ℝ :=
  let h := δ / (β - α)
  let t_switch := t₁ - h
  fun t =>
    if t ≤ t_switch then
      q₀ + α * (t - t₀)
    else
      q₀ + α * (t_switch - t₀) + β * (t - t_switch)

/-! ## Lemma 4: Triangle inequality for bang-bang control -/

/-- **Lemma 4 (integral bound).** If `q` is continuous on `[t₀, t₁]`, has
derivative in `[α, β]` a.e., starts at `q₀`, and ends at
`q₀ + α(t₁ − t₀) + δ` with `δ ∈ [0, (β − α)(t₁ − t₀)]`, then:

  ∫_{t₀}^{t₁} q(t) dt ≥ ∫_{t₀}^{t₁} q̲(t) dt + δ² / (2(β − α))

where q̲(t) = q₀ + α(t − t₀) is the linear lower-bound path.

**Proof idea (sorry'd):** Decompose q(t) = q̲(t) + r(t). Then r(t₀) = 0,
r(t₁) = δ, r' ∈ [0, β − α] a.e. The integral ∫ r is minimized when r
concentrates its rise at the end (bang-bang), giving δ²/(2(β − α)). -/
theorem lemma4_integral_bound
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {α β : ℝ} (hαβ : α < β)
    {q₀ δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ (β - α) * (t₁ - t₀))
    {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Icc t₀ t₁))
    (hq_deriv : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)),
      ∃ q', HasDerivAt q q' t ∧ q' ∈ Icc α β)
    (hq_start : q t₀ = q₀)
    (hq_end : q t₁ = q₀ + α * (t₁ - t₀) + δ) :
    ∫ t in t₀..t₁, q t ≥
      (∫ t in t₀..t₁, lowerBoundPath q₀ α t₀ t) + δ ^ 2 / (2 * (β - α)) := by
  -- Suffices to show ∫ (q - lowerBoundPath) ≥ δ²/(2(β-α))
  set lb := lowerBoundPath q₀ α t₀ with hlb_def
  have hlb_cont : ContinuousOn lb (Icc t₀ t₁) :=
    (lowerBoundPath_continuous q₀ α t₀).continuousOn
  have hle : t₀ ≤ t₁ := le_of_lt ht
  have hq_int : IntervalIntegrable q volume t₀ t₁ :=
    hq_cont.intervalIntegrable_of_Icc hle
  have hlb_int : IntervalIntegrable lb volume t₀ t₁ :=
    hlb_cont.intervalIntegrable_of_Icc hle
  suffices h : ∫ t in t₀..t₁, (q t - lb t) ≥ δ ^ 2 / (2 * (β - α)) by
    have hsplit := intervalIntegral.integral_sub hq_int hlb_int
    -- hsplit : ∫ (q - lb) = ∫ q - ∫ lb
    -- h : ∫ (q - lb) ≥ δ²/(2(β-α))
    -- goal : ∫ q ≥ (∫ lb) + δ²/(2(β-α))  [+ is OUTSIDE the integral now]
    linarith
  -- The remainder r(t) = q(t) - lb(t) satisfies:
  -- r(t₀) = 0, r(t₁) = δ, r' ∈ [0, β-α] a.e.
  -- For such r, ∫ r ≥ δ²/(2(β-α)) by bang-bang optimality.
  sorry

/-- **Lemma 4 (equality characterization).** Equality holds in
`lemma4_integral_bound` if and only if `q` is bang-bang: derivative
equals `α` on `[t₀, t₁ − h]` and `β` on `[t₁ − h, t₁]` where
`h = δ/(β − α)`.

The bang-bang path consists of two linear segments joined at the
switch time `t₁ − h`. This is the unique integral-minimizing path
among all paths with derivative in `[α, β]` and the given endpoints. -/
theorem lemma4_equality
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {α β : ℝ} (hαβ : α < β)
    {q₀ δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ (β - α) * (t₁ - t₀))
    {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Icc t₀ t₁))
    (hq_deriv : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)),
      ∃ q', HasDerivAt q q' t ∧ q' ∈ Icc α β)
    (hq_start : q t₀ = q₀)
    (hq_end : q t₁ = q₀ + α * (t₁ - t₀) + δ) :
    (∫ t in t₀..t₁, q t =
      (∫ t in t₀..t₁, lowerBoundPath q₀ α t₀ t) + δ ^ 2 / (2 * (β - α))) ↔
    (let h := δ / (β - α)
     ∀ᵐ t ∂(volume.restrict (Icc t₀ (t₁ - h))),
       ∃ q', HasDerivAt q q' t ∧ q' = α) ∧
    (let h := δ / (β - α)
     ∀ᵐ t ∂(volume.restrict (Icc (t₁ - h) t₁)),
       ∃ q', HasDerivAt q q' t ∧ q' = β) := by
  sorry

end LeanPriceControls.RobustBounds
