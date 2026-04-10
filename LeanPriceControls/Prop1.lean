/-
Copyright (c) 2026 Brian C. Albrecht. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian C. Albrecht
-/
import LeanPriceControls.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.Filter.Extr
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proposition 1 — Equal Shadow Prices Maximize Welfare

This file formalizes Proposition 1 from the paper:

> An allocation q* maximizes total consumer surplus W over the feasible
> set F if and only if it equalizes shadow prices across markets.

## Main results

* `grossSurplus_i_concaveOn` — Per-market gross surplus is concave.
* `grossSurplus_concaveOn` — Total gross surplus is concave on F.
* `prop1_sufficient` — Equal shadow prices implies welfare maximization.
* `prop1_necessary` — Welfare maximization implies equal shadow prices.
* `prop1` — The biconditional.

## References

* Albrecht, "Price Controls and Misallocation", Proposition 1 (Section 4)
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

/-! ## Concavity of gross surplus -/

/-- Helper: the derivative of the gross surplus function equals the inverse
demand. This is the Fundamental Theorem of Calculus applied to
W̃ᵢ(q) = ∫₀^q Pᵢ(x) dx. -/
theorem grossSurplus_i_hasDerivAt (i : Fin n)
    (hP_cont : ContinuousOn (P i) (Icc 0 (q_bar i)))
    (_hq_pos : 0 ≤ q_bar i)
    {q : ℝ} (hq : q ∈ Ioo 0 (q_bar i)) :
    HasDerivAt (grossSurplus_i P i) (P i q) q := by
  have hq_mem : q ∈ Icc 0 (q_bar i) := Ioo_subset_Icc_self hq
  have hq_cont : ContinuousAt (P i) q :=
    hP_cont.continuousAt (Icc_mem_nhds hq.1 hq.2)
  -- IntervalIntegrable on [0, q]
  have h_int : IntervalIntegrable (P i) volume 0 q :=
    (hP_cont.mono (Icc_subset_Icc_right hq_mem.2)).intervalIntegrable_of_Icc (le_of_lt hq.1)
  -- StronglyMeasurableAtFilter from ContinuousOn on the open set Ioo
  have h_meas : StronglyMeasurableAtFilter (P i) (nhds q) volume := by
    have hP_cont_Ioo : ContinuousOn (P i) (Ioo 0 (q_bar i)) :=
      hP_cont.mono Ioo_subset_Icc_self
    exact hP_cont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo q hq
  -- FTC: d/dq ∫₀^q P i x dx = P i q
  have h_ftc := intervalIntegral.integral_hasDerivAt_right h_int h_meas hq_cont
  -- Need to show grossSurplus_i P i = fun u => ∫ x in 0..u, P i x
  show HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, P i x) (P i q) q
  exact h_ftc

/-- Per-market gross surplus W̃ᵢ(q) = ∫₀^q Pᵢ(x)dx is concave on [0, q̄ᵢ]
when the inverse demand Pᵢ is nonincreasing (antitone) and continuous.
Key idea: derivative of W̃ᵢ is Pᵢ (by FTC), and Pᵢ antitone implies concavity. -/
theorem grossSurplus_i_concaveOn (i : Fin n)
    (hP_anti : AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ContinuousOn (P i) (Icc 0 (q_bar i)))
    (hq_pos : 0 ≤ q_bar i) :
    ConcaveOn ℝ (Icc 0 (q_bar i)) (grossSurplus_i P i) := by
  -- Strategy: derivative of W̃ᵢ is Pᵢ (by FTC), Pᵢ antitone → W̃ᵢ concave
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 (q_bar i))
  · -- ContinuousOn: the integral is continuous when the integrand is continuous
    -- P i is continuous on Icc, hence integrable on Icc, hence the primitive is continuous
    have h_int : IntegrableOn (P i) (uIcc 0 (q_bar i)) volume := by
      rw [uIcc_of_le hq_pos]
      exact hP_cont.integrableOn_compact isCompact_Icc
    have h_co := intervalIntegral.continuousOn_primitive_interval h_int
    rw [uIcc_of_le hq_pos] at h_co
    exact h_co
  · -- DifferentiableOn: the integral is differentiable in its upper limit (FTC)
    intro q hq
    rw [interior_Icc] at hq
    exact (grossSurplus_i_hasDerivAt P q_bar i hP_cont hq_pos hq).differentiableAt.differentiableWithinAt
  · -- AntitoneOn deriv: deriv = P i (by FTC), and P i is antitone
    intro a ha b hb hab
    rw [interior_Icc] at ha hb
    rw [(grossSurplus_i_hasDerivAt P q_bar i hP_cont hq_pos ha).deriv,
        (grossSurplus_i_hasDerivAt P q_bar i hP_cont hq_pos hb).deriv]
    exact hP_anti (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab

/-- Total gross surplus W̃(q) = Σᵢ W̃ᵢ(qᵢ) is concave on the feasible set F.

This follows because:
1. Each W̃ᵢ is concave on [0, q̄ᵢ] (by `grossSurplus_i_concaveOn`).
2. Composing with coordinate projections preserves concavity.
3. The sum of concave functions is concave. -/
theorem grossSurplus_concaveOn
    (hP_anti : ∀ i, AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 (q_bar i)))
    (hq_pos : ∀ i, 0 ≤ q_bar i) :
    ConcaveOn ℝ (FeasibleSet q_bar Q_bar) (grossSurplus P) := by
  -- Each summand grossSurplus_i P i ∘ (· i) is concave on FeasibleSet,
  -- and the sum of concave functions is concave.
  constructor
  · exact feasibleSet_convex q_bar Q_bar
  · intro x hx y hy a b ha hb hab
    -- Need: a • grossSurplus P x + b • grossSurplus P y ≤ grossSurplus P (a • x + b • y)
    -- Goal: a • grossSurplus P x + b • grossSurplus P y ≤ grossSurplus P (a • x + b • y)
    -- Expand grossSurplus and reduce to per-market concavity
    show a • (∑ i, grossSurplus_i P i (x i)) + b • (∑ i, grossSurplus_i P i (y i)) ≤
         ∑ i, grossSurplus_i P i ((a • x + b • y) i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    -- Per-market concavity: a * W̃ᵢ(xᵢ) + b * W̃ᵢ(yᵢ) ≤ W̃ᵢ(a * xᵢ + b * yᵢ)
    have hci := grossSurplus_i_concaveOn P q_bar i (hP_anti i) (hP_cont i) (hq_pos i)
    have hxi : x i ∈ Icc 0 (q_bar i) := ⟨(hx.1 i).1, (hx.1 i).2⟩
    have hyi : y i ∈ Icc 0 (q_bar i) := ⟨(hy.1 i).1, (hy.1 i).2⟩
    exact hci.2 hxi hyi ha hb hab

/-! ## Helper: signed integral lower bound

For antitone Pᵢ, the signed integral ∫_{a}^{b} Pᵢ(x) dx ≥ Pᵢ(b) · (b - a)
when both a, b ∈ [0, q̄ᵢ]. This holds whether a ≤ b or b ≤ a:
- If a ≤ b: on [a,b], Pᵢ(x) ≥ Pᵢ(b), so the integral ≥ Pᵢ(b)·(b-a).
- If b ≤ a: flip the integral and use Pᵢ(x) ≤ Pᵢ(b) on [b,a]. -/
theorem integral_ge_endpoint_mul (i : Fin n)
    (hP_anti : AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ContinuousOn (P i) (Icc 0 (q_bar i)))
    {a b : ℝ} (ha : a ∈ Icc 0 (q_bar i)) (hb : b ∈ Icc 0 (q_bar i)) :
    P i b * (b - a) ≤ ∫ x in a..b, P i x := by
  rcases le_or_gt a b with hab | hab
  · -- Case a ≤ b: on [a,b], P(x) ≥ P(b), so ∫_a^b P ≥ P(b)·(b-a)
    have hP_ge : ∀ x ∈ Icc a b, P i b ≤ P i x := by
      intro x hx
      exact hP_anti (Icc_subset_Icc ha.1 hb.2 hx) hb (hx.2)
    calc P i b * (b - a) = ∫ _ in a..b, P i b :=
            by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in a..b, P i x := by
            apply intervalIntegral.integral_mono_on hab
              (intervalIntegrable_const)
              ((hP_cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)
              hP_ge
  · -- Case b < a (i.e., a > b): ∫_a^b P = -∫_b^a P, use P(x) ≤ P(b) on [b,a]
    have hba : b ≤ a := le_of_lt hab
    have hP_le : ∀ x ∈ Icc b a, P i x ≤ P i b := by
      intro x hx
      exact hP_anti hb (Icc_subset_Icc hb.1 ha.2 hx) (hx.1)
    -- ∫_a^b P = -∫_b^a P
    have hsymm : ∫ x in a..b, P i x = -(∫ x in b..a, P i x) := by
      rw [intervalIntegral.integral_symm]
    -- ∫_b^a P ≤ P(b) * (a - b)
    have h1 : ∫ x in b..a, P i x ≤ P i b * (a - b) := by
      calc ∫ x in b..a, P i x
          ≤ ∫ _ in b..a, P i b := by
            apply intervalIntegral.integral_mono_on hba
              ((hP_cont.mono (Icc_subset_Icc hb.1 ha.2)).intervalIntegrable_of_Icc hba)
              (intervalIntegrable_const)
              hP_le
        _ = P i b * (a - b) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith

/-! ## Helper: shadow price implies per-market integral bound

Combining `integral_ge_endpoint_mul` with the equal-shadow-price conditions,
we get ∫_{qᵢ}^{q*ᵢ} Pᵢ(x) dx ≥ p* · (q*ᵢ - qᵢ) for each market. -/
theorem integral_ge_shadow_mul (i : Fin n)
    (hP_anti : AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ContinuousOn (P i) (Icc 0 (q_bar i)))
    {q_i q_star_i : ℝ} (hq : q_i ∈ Icc 0 (q_bar i))
    (hqs : q_star_i ∈ Icc 0 (q_bar i))
    (p_star : ℝ) (hshadow_int : 0 < q_star_i → q_star_i < q_bar i → P i q_star_i = p_star)
    (hshadow_sat : q_star_i = q_bar i → P i q_star_i ≥ p_star)
    (hshadow_emp : q_star_i = 0 → P i 0 ≤ p_star) :
    p_star * (q_star_i - q_i) ≤ ∫ x in q_i..q_star_i, P i x := by
  -- From integral_ge_endpoint_mul:
  have hint := integral_ge_endpoint_mul P q_bar i hP_anti hP_cont hq hqs
  -- hint : P i q_star_i * (q_star_i - q_i) ≤ ∫ x in q_i..q_star_i, P i x
  -- So it suffices to show p_star * (q_star_i - q_i) ≤ P i q_star_i * (q_star_i - q_i)
  suffices h : p_star * (q_star_i - q_i) ≤ P i q_star_i * (q_star_i - q_i) from le_trans h hint
  -- Case analysis on q_star_i's position
  rcases eq_or_lt_of_le hqs.1 with hqs0 | hqs_pos
  · -- Case q_star_i = 0 (empty market)
    have hPle := hshadow_emp hqs0.symm
    -- q_star_i - q_i = 0 - q_i ≤ 0
    have hdiff_nonpos : q_star_i - q_i ≤ 0 := by nlinarith [hqs0, hq.1]
    -- P i q_star_i = P i 0 (since q_star_i = 0)
    -- Goal: p_star * (q_star_i - q_i) ≤ P i q_star_i * (q_star_i - q_i)
    rw [hqs0.symm]
    -- Goal: p_star * (0 - q_i) ≤ P i 0 * (0 - q_i)
    exact mul_le_mul_of_nonpos_right hPle (by linarith [hq.1])
  · rcases eq_or_lt_of_le hqs.2 with hqs_top | hqs_int
    · -- Case q_star_i = q_bar i (saturated market)
      have hPge := hshadow_sat hqs_top
      have hdiff_nonneg : 0 ≤ q_star_i - q_i := by linarith [hq.2, hqs_top]
      exact mul_le_mul_of_nonneg_right hPge hdiff_nonneg
    · -- Case 0 < q_star_i < q_bar i (interior market)
      have hPeq := hshadow_int hqs_pos hqs_int
      rw [hPeq]

/-! ## Proposition 1 -/

/-- **Proposition 1 (sufficiency).** If q* equalizes shadow prices at some
common level p*, then q* maximizes consumer surplus over the feasible set.

Proof idea: For any feasible q,
  W(q*) - W(q) = Σᵢ ∫_{qᵢ}^{qᵢ*} (Pᵢ(x) - p̄) dx
                = Σᵢ ∫_{qᵢ}^{qᵢ*} (Pᵢ(x) - p*) dx    (since Σqᵢ = Σqᵢ*)
Each integrand is nonneg by the equal-shadow-price conditions:
  - When integrating "upward" (qᵢ < qᵢ*), Pᵢ(x) ≥ p* on [qᵢ, qᵢ*].
  - When integrating "downward" (qᵢ > qᵢ*), the integral flips sign and
    Pᵢ(x) ≤ p* on [qᵢ*, qᵢ], so the contribution is again nonneg. -/
theorem prop1_sufficient
    (hP_anti : ∀ i, AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 (q_bar i)))
    (q_star : Fin n → ℝ) (p_star : ℝ)
    (hq_star_feas : q_star ∈ FeasibleSet q_bar Q_bar)
    (hq_star_eq : EqualizesShadow P q_bar q_star p_star) :
    IsMaxOn (consumerSurplus P p_bar) (FeasibleSet q_bar Q_bar) q_star := by
  -- For any feasible q, show W(q) ≤ W(q*).
  intro q hq
  show consumerSurplus P p_bar q ≤ consumerSurplus P p_bar q_star
  -- The proof proceeds in two steps:
  -- 1. grossSurplus(q) ≤ grossSurplus(q*) [via shadow prices + antitone P]
  -- 2. consumerSurplus = grossSurplus - p̄·Q̄ on F, so the same inequality holds.
  -- Step 1: Show grossSurplus(q) ≤ grossSurplus(q*)
  have hgs : grossSurplus P q ≤ grossSurplus P q_star := by
    -- grossSurplus(q*) - grossSurplus(q) = Σᵢ ∫_{qᵢ}^{q*ᵢ} Pᵢ(x) dx ≥ 0
    -- because each integral ≥ p* · (q*ᵢ - qᵢ) and Σ(q*ᵢ - qᵢ) = 0.
    simp only [grossSurplus, grossSurplus_i]
    -- Use Σ ∫_{qᵢ}^{q*ᵢ} Pᵢ ≥ Σ p* · (q*ᵢ - qᵢ) = p* · 0 = 0
    have hkey : ∀ i, p_star * (q_star i - q i) ≤
        ∫ x in q i..q_star i, P i x :=
      fun i => integral_ge_shadow_mul P q_bar i (hP_anti i) (hP_cont i)
        ⟨(hq.1 i).1, (hq.1 i).2⟩ ⟨(hq_star_feas.1 i).1, (hq_star_feas.1 i).2⟩
        p_star (hq_star_eq.interior i) (hq_star_eq.saturated i) (hq_star_eq.empty i)
    -- Σ ∫_{qᵢ}^{q*ᵢ} Pᵢ ≥ Σ p* · (q*ᵢ - qᵢ) = p* · 0 = 0
    have hsum_diff : ∑ i, (q_star i - q i) = 0 := by
      rw [Finset.sum_sub_distrib, hq_star_feas.2, hq.2, sub_self]
    have hsum_bound : 0 ≤ ∑ i, ∫ x in q i..q_star i, P i x := by
      calc (0 : ℝ) = p_star * 0 := by ring
        _ = p_star * ∑ i, (q_star i - q i) := by rw [hsum_diff]
        _ = ∑ i, p_star * (q_star i - q i) := by rw [Finset.mul_sum]
        _ ≤ ∑ i, ∫ x in q i..q_star i, P i x :=
            Finset.sum_le_sum (fun i _ => hkey i)
    -- Now ∫_0^{q*_i} P = ∫_0^{q_i} P + ∫_{q_i}^{q*_i} P by additivity
    -- So Σ ∫_0^{q*_i} P = Σ ∫_0^{q_i} P + Σ ∫_{q_i}^{q*_i} P
    -- Hence Σ ∫_0^{q_i} P ≤ Σ ∫_0^{q*_i} P iff 0 ≤ Σ ∫_{q_i}^{q*_i} P. ✓
    -- Use integral additivity: ∫_0^{q*_i} = ∫_0^{q_i} + ∫_{q_i}^{q*_i}
    have hadj : ∀ i, ∫ x in (0 : ℝ)..q_star i, P i x =
        (∫ x in (0 : ℝ)..q i, P i x) + ∫ x in q i..q_star i, P i x := by
      intro i
      symm
      apply intervalIntegral.integral_add_adjacent_intervals
      · exact (hP_cont i |>.mono (Icc_subset_Icc_right (hq.1 i).2)).intervalIntegrable_of_Icc (hq.1 i).1
      · -- IntervalIntegrable on [q_i, q*_i] (or [q*_i, q_i])
        apply ContinuousOn.intervalIntegrable
        exact (hP_cont i).mono
          (Set.uIcc_subset_Icc ⟨(hq.1 i).1, (hq.1 i).2⟩
            ⟨(hq_star_feas.1 i).1, (hq_star_feas.1 i).2⟩)
    -- Σ ∫_0^{q*_i} P = (Σ ∫_0^{q_i} P) + (Σ ∫_{q_i}^{q*_i} P)
    have hadj_sum : ∑ i, ∫ x in (0 : ℝ)..q_star i, P i x =
        (∑ i, ∫ x in (0 : ℝ)..q i, P i x) + ∑ i, ∫ x in q i..q_star i, P i x := by
      simp_rw [hadj, Finset.sum_add_distrib]
    linarith
  -- Step 2: Reduce consumer surplus to gross surplus on F.
  -- consumerSurplus P p_bar q = grossSurplus P q - p_bar * Q_bar on F.
  -- Since the constant p_bar * Q_bar cancels, the grossSurplus inequality suffices.
  -- We show: consumerSurplus = grossSurplus - p_bar * Q_bar by expanding.
  simp only [consumerSurplus, consumerSurplus_i, grossSurplus, grossSurplus_i] at hgs ⊢
  -- Goal: Σ ∫_0^{q_i} (P - p_bar) ≤ Σ ∫_0^{q*_i} (P - p_bar)
  -- ∫_0^t (P - p_bar) = ∫_0^t P - p_bar * t, by integral_sub + integral_const.
  -- So LHS = (Σ ∫_0^{q_i} P) - p_bar * (Σ q_i) = (Σ ∫_0^{q_i} P) - p_bar * Q_bar
  -- and RHS = (Σ ∫_0^{q*_i} P) - p_bar * Q_bar. The p_bar · Q_bar terms cancel.
  -- We need integrability of each P_i on [0, q_i] and [0, q*_i].
  have hint_q : ∀ i, IntervalIntegrable (P i) volume 0 (q i) := fun i =>
    ((hP_cont i).mono (Icc_subset_Icc_right (hq.1 i).2)).intervalIntegrable_of_Icc (hq.1 i).1
  have hint_qs : ∀ i, IntervalIntegrable (P i) volume 0 (q_star i) := fun i =>
    ((hP_cont i).mono (Icc_subset_Icc_right (hq_star_feas.1 i).2)).intervalIntegrable_of_Icc
      (hq_star_feas.1 i).1
  -- Split each integral: ∫_0^t (P - p_bar) = ∫_0^t P - ∫_0^t p_bar = ∫_0^t P - p_bar * t
  have split_q : ∀ i, ∫ x in (0 : ℝ)..q i, (P i x - p_bar) =
      (∫ x in (0 : ℝ)..q i, P i x) - p_bar * q i := by
    intro i
    rw [intervalIntegral.integral_sub (hint_q i) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    ring
  have split_qs : ∀ i, ∫ x in (0 : ℝ)..q_star i, (P i x - p_bar) =
      (∫ x in (0 : ℝ)..q_star i, P i x) - p_bar * q_star i := by
    intro i
    rw [intervalIntegral.integral_sub (hint_qs i) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [split_q, split_qs, Finset.sum_sub_distrib, ← Finset.mul_sum,
           hq.2, hq_star_feas.2]
  linarith

/-- **Proposition 1 (necessity).** If q* maximizes consumer surplus over the
feasible set, then q* equalizes shadow prices.

Proof idea: If two interior markets i, j have Pᵢ(qᵢ*) > Pⱼ(qⱼ*), transfer
a small ε from j to i. By continuity, the welfare change is approximately
ε · (Pᵢ(qᵢ*) - Pⱼ(qⱼ*)) > 0, contradicting maximality. -/
theorem prop1_necessary
    (hP_anti : ∀ i, AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 (q_bar i)))
    (hq_pos : ∀ i, 0 < q_bar i)
    (hn : 0 < n)
    (q_star : Fin n → ℝ) (p_bar : ℝ)
    (hq_star_feas : q_star ∈ FeasibleSet q_bar Q_bar)
    (hq_star_max : IsMaxOn (consumerSurplus P p_bar) (FeasibleSet q_bar Q_bar) q_star) :
    ∃ p_star, EqualizesShadow P q_bar q_star p_star := by
  sorry

/-- **Proposition 1 (biconditional).** An allocation q* maximizes consumer
surplus W over the feasible set F if and only if it equalizes shadow prices.

This combines `prop1_sufficient` and `prop1_necessary`. -/
theorem prop1
    (hP_anti : ∀ i, AntitoneOn (P i) (Icc 0 (q_bar i)))
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 (q_bar i)))
    (hq_pos : ∀ i, 0 < q_bar i)
    (hn : 0 < n)
    (q_star : Fin n → ℝ) (p_bar : ℝ)
    (hq_star_feas : q_star ∈ FeasibleSet q_bar Q_bar) :
    IsMaxOn (consumerSurplus P p_bar) (FeasibleSet q_bar Q_bar) q_star ↔
      ∃ p_star, EqualizesShadow P q_bar q_star p_star := by
  constructor
  · exact prop1_necessary P q_bar Q_bar hP_anti hP_cont hq_pos hn q_star p_bar hq_star_feas
  · rintro ⟨p_star, hq_star_eq⟩
    exact prop1_sufficient P p_bar q_bar Q_bar hP_anti hP_cont q_star p_star hq_star_feas hq_star_eq

end LeanPriceControls
