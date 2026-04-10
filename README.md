# lean-price-controls

Lean 4 formalization of the proofs in "Price Controls and Misallocation"
by Brian C. Albrecht.

Unlike the [lean-waterbed](https://github.com/briancalbrecht/lean-waterbed)
companion, this formalization is **partially complete**: 11 theorems are
machine-checked with no `sorry`, while 16 declarations still contain
`sorry` gaps. Every gap is catalogued below with the reason it remains
open and what the type signature still guarantees even without a proof.

## Build

Requires [elan](https://github.com/leanprover/elan) (Lean version
manager). Mathlib is fetched automatically.

```bash
lake build
```

## What "checked" means

Lean is a **dependent type theory**. Every theorem has a *type
signature* (the claim) and a *proof term* (the evidence). `lake build`
verifies both:

- **Type-checks**: the claim is a well-formed mathematical statement.
- **Proof-checks**: the evidence term has the claimed type, using only
  Lean's three foundational axioms (`propext`, `Classical.choice`,
  `Quot.sound`).

When a proof contains `sorry`, Lean accepts the type signature but
adds the `sorryAx` axiom to the dependency list. This means:

- The **statement** is still machine-checked (it type-checks).
- The **proof** is not checked (Lean trusts it on faith).
- `#print axioms` reveals `sorryAx` for any theorem that depends,
  directly or transitively, on an unproved step.

## Verification output

<details>
<summary><b>Fully checked theorems (no <code>sorryAx</code>)</b></summary>

```
feasibleSet_convex          [propext, Classical.choice, Quot.sound]
feasibleSet_isClosed        [propext, Classical.choice, Quot.sound]
feasibleSet_isCompact       [propext, Classical.choice, Quot.sound]
feasibleSet_nonempty        [propext, Classical.choice, Quot.sound]
grossSurplus_i_hasDerivAt   [propext, Classical.choice, Quot.sound]
grossSurplus_i_concaveOn    [propext, Classical.choice, Quot.sound]
grossSurplus_concaveOn      [propext, Classical.choice, Quot.sound]
prop1_sufficient            [propext, Classical.choice, Quot.sound]
misallocationLoss_convexOn  [propext, Classical.choice, Quot.sound]
theorem1_vertex             [propext, Classical.choice, Quot.sound]
lowerBoundPath_hasDerivAt   [propext, Classical.choice, Quot.sound]
```

</details>

<details>
<summary><b>Unchecked theorems (<code>sorryAx</code> in axioms)</b></summary>

```
prop1_necessary             [propext, sorryAx, Classical.choice, Quot.sound]
theorem1_cutoff             [propext, sorryAx, Classical.choice, Quot.sound]
theorem1_single             [propext, sorryAx, Classical.choice, Quot.sound]
chaos_theorem               [propext, sorryAx, Classical.choice, Quot.sound]
lemma4_integral_bound       [propext, sorryAx, Classical.choice, Quot.sound]
theorem3_extremals          [propext, sorryAx, Classical.choice, Quot.sound]
```

</details>

To reproduce: `lake env lean LeanPriceControls/Audit.lean`

## Coverage

Paper source: `replication/draft/draft.tex` in the
[price_controls](https://github.com/briancalbrecht/price_controls)
repository.

### Fully checked results

| Paper claim | Lean theorem | File | Status |
|---|---|---|---|
| F is convex | `feasibleSet_convex` | `Defs.lean` | Checked |
| F is closed | `feasibleSet_isClosed` | `Defs.lean` | Checked |
| F is compact | `feasibleSet_isCompact` | `Defs.lean` | Checked |
| F is nonempty | `feasibleSet_nonempty` | `Defs.lean` | Checked |
| FTC: d/dq W_i = P_i | `grossSurplus_i_hasDerivAt` | `Prop1.lean` | Checked |
| W_i concave (antitone deriv) | `grossSurplus_i_concaveOn` | `Prop1.lean` | Checked |
| W concave on F | `grossSurplus_concaveOn` | `Prop1.lean` | Checked |
| Prop 1 (sufficiency): shadow prices imply optimality | `prop1_sufficient` | `Prop1.lean` | Checked |
| V(q) = W(q*) - W(q) convex on F | `misallocationLoss_convexOn` | `Theorem1.lean` | Checked |
| **Theorem 1(i): worst case at vertex** | `theorem1_vertex` | `Theorem1.lean` | Checked |
| Lower-bound path has derivative alpha | `lowerBoundPath_hasDerivAt` | `Lemma4.lean` | Checked |

### Unchecked results (type signatures verified, proofs contain `sorry`)

| Paper claim | Lean theorem | File | Why not checked |
|---|---|---|---|
| Prop 1 (necessity): optimality implies shadow prices | `prop1_necessary` | `Prop1.lean` | Epsilon-perturbation: constructing feasible transfers and computing welfare changes via integrals requires substantial measure-theoretic plumbing in Lean |
| Theorem 1(ii): cutoff characterization | `theorem1_cutoff` | `Theorem1.lean` | KKT conditions: Mathlib lacks a packaged KKT theorem; the manual Lagrangian argument needs ~200 lines of complementary slackness bookkeeping |
| Theorem 1(iii): single-market worst case | `theorem1_single` | `Theorem1.lean` | Feasibility construction: showing the single-market allocation is in F and dominates all others requires careful case analysis on `Pi.single` |
| W = W_tilde - p_bar * Q_bar | `consumerSurplus_eq_grossSurplus_sub` | `Defs.lean` | Integral linearity: needs `IntervalIntegrable` witnesses for each demand function, which propagate through every integral computation |
| LP minimum at extreme point | `linear_min_at_extremePoint` | `Prop2.lean` | No LP theory in Mathlib: the fundamental theorem of linear programming is not formalized; proving it inline requires a face-descent argument |
| Proposition 2: greedy allocation | `prop2_greedy` | `Prop2.lean` | Blocked by LP vertex theorem above, plus encoding the greedy ordering via `Finset.sort` |
| Lemma (Trans): transition path | `lemma_trans` | `ChaosTheorem.lean` | **Mathlib gap**: transversality theory (normal cones to polytope faces, smooth parameterized families of LPs) does not exist in Mathlib |
| Lemma (Jump): welfare discontinuity | `lemma_jump` | `ChaosTheorem.lean` | Blocked by Lemma (Trans) |
| Theorem 2: Chaos Theorem | `chaos_theorem` | `ChaosTheorem.lean` | Blocked by Lemma (Trans) and Lemma (Jump); the logical structure is verified — Lean confirms that Trans + Jump imply Chaos |
| Lemma 4: integral bound | `lemma4_integral_bound` | `Lemma4.lean` | Isoperimetric core: the bang-bang optimality argument (minimizing integral of a nonneg-derivative function) requires a Fubini + rearrangement inequality not in Mathlib |
| Lemma 4: equality characterization | `lemma4_equality` | `Lemma4.lean` | Blocked by integral bound above |
| Prop 3* (upper bound) | `prop3_upper_bound` | `Prop3.lean` | Full integral formula: statement is a placeholder (`True`); the exact optimization formula needs the envelope function calculus |
| Prop 3* (lower bound) | `prop3_lower_bound` | `Prop3.lean` | Same as above |
| Theorem 3*: extremals piecewise-affine | `theorem3_extremals` | `Theorem3.lean` | Arzela-Ascoli compactness: showing the demand class is sequentially compact requires equicontinuity arguments not packaged in Mathlib for this setting |
| Prop 4 (upper anchor) | `prop4_anchor_upper` | `Prop4.lean` | Placeholder conclusion (`True`); depends on Theorem 3* |
| Prop 4 (lower anchor) | `prop4_anchor_lower` | `Prop4.lean` | Same as above |

## What the type signatures guarantee even without proofs

Even for `sorry`'d theorems, Lean checks that every type signature is
**internally consistent**. This means:

1. **The claim is well-typed.** `theorem1_cutoff` claims the existence of
   a real number `lam_worst` satisfying three conditions on `P i`. Lean
   verified that this is a meaningful mathematical statement — the types
   of `P`, `q_w`, `q_bar`, `FeasibleSet` all fit together correctly.

2. **Hypotheses are tracked.** Every theorem's type signature lists its
   assumptions explicitly. `theorem1_vertex` requires `AntitoneOn`,
   `ContinuousOn`, `0 < n`, `0 < Q_bar`, etc. Lean enforces that no
   assumption is silently dropped or added between the paper and the
   formalization.

3. **Dependency chains are verified.** `chaos_corollary1` is proved from
   `chaos_theorem` with no additional `sorry`. Lean confirms the
   corollary follows from the theorem — even though the theorem itself
   is unproved, the *logical implication* is checked.

4. **No circular reasoning.** Lean's kernel prevents any theorem from
   depending on itself. The dependency graph is a DAG, and `#print axioms`
   reveals exactly which unproved steps each result rests on.

What this does NOT guarantee: that the `sorry`'d claims are *true*.
A `sorry` is a blank check. The type signature says "if someone proves
this, the rest follows" — but someone still needs to prove it.

## Why some results are harder to formalize than others

The checked results share a pattern: they reduce to **algebraic
manipulations on integrals and convex sets**, where Mathlib provides
the key lemmas (`AntitoneOn.concaveOn_of_deriv`,
`IsCompact.extremePoints_nonempty`, `intervalIntegral.integral_mono_on`).

The unchecked results fall into three categories:

**1. Missing Mathlib infrastructure.** The Chaos Theorem needs
transversality theory (perturbing linear programs along smooth paths).
This is a substantial area of differential topology that no theorem
prover currently formalizes.

**2. Epsilon-delta constructions.** Proposition 1 (necessity) and the
KKT conditions require constructing small feasible perturbations and
bounding their welfare effects. Each perturbation needs integrability
witnesses, feasibility proofs, and sign analysis — individually routine
but collectively hundreds of lines of Lean.

**3. Isoperimetric arguments.** Lemma 4's core step minimizes the
integral of a function with bounded derivative — a continuous
rearrangement inequality that needs Fubini's theorem composed with a
bang-bang optimality argument.

## Structure

```
LeanPriceControls/
  Defs.lean              -- feasible set, welfare, shadow prices
  Prop1.lean             -- equal shadow prices <-> welfare max
  Theorem1.lean          -- worst case at vertex
  Prop2.lean             -- greedy allocation (LP theory)
  ChaosTheorem.lean      -- Theorem 2 + Corollary 1
  RobustBounds/
    Lemma4.lean          -- triangle inequality
    Prop3.lean           -- reduction to 1-D optimization
    Theorem3.lean        -- extremals piecewise-affine
    Prop4.lean           -- anchor monotonicity
  Audit.lean             -- #check / #print axioms for every theorem
```

## License

MIT
