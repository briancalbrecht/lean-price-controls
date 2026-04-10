import LeanPriceControls

/-!
# Verification Audit

This file prints the type signature and axiom dependencies of every
major theorem. Running `lake env lean LeanPriceControls/Audit.lean`
produces the audit output shown in the README.

## Reading the output

- `#check @theorem_name` prints the type signature — the formal claim.
- `#print axioms theorem_name` prints which axioms the proof uses.
  - If only `[propext, Classical.choice, Quot.sound]`: fully checked.
  - If `sorryAx` appears: the proof contains `sorry` (unverified gap).
-/

-- ============================================================
-- CHECKED THEOREMS (no sorry)
-- ============================================================

#check @LeanPriceControls.feasibleSet_convex
#print axioms LeanPriceControls.feasibleSet_convex

#check @LeanPriceControls.feasibleSet_isClosed
#print axioms LeanPriceControls.feasibleSet_isClosed

#check @LeanPriceControls.feasibleSet_isCompact
#print axioms LeanPriceControls.feasibleSet_isCompact

#check @LeanPriceControls.feasibleSet_nonempty
#print axioms LeanPriceControls.feasibleSet_nonempty

#check @LeanPriceControls.grossSurplus_i_hasDerivAt
#print axioms LeanPriceControls.grossSurplus_i_hasDerivAt

#check @LeanPriceControls.grossSurplus_i_concaveOn
#print axioms LeanPriceControls.grossSurplus_i_concaveOn

#check @LeanPriceControls.grossSurplus_concaveOn
#print axioms LeanPriceControls.grossSurplus_concaveOn

#check @LeanPriceControls.prop1_sufficient
#print axioms LeanPriceControls.prop1_sufficient

#check @LeanPriceControls.misallocationLoss_convexOn
#print axioms LeanPriceControls.misallocationLoss_convexOn

#check @LeanPriceControls.theorem1_vertex
#print axioms LeanPriceControls.theorem1_vertex

#check @LeanPriceControls.RobustBounds.lowerBoundPath_hasDerivAt
#print axioms LeanPriceControls.RobustBounds.lowerBoundPath_hasDerivAt

-- end checked

-- ============================================================
-- UNCHECKED THEOREMS (contain sorry — sorryAx in axioms)
-- ============================================================

-- unchecked

-- Prop 1 necessity (epsilon-perturbation argument)
#check @LeanPriceControls.prop1_necessary
#print axioms LeanPriceControls.prop1_necessary

-- Theorem 1 cutoff (KKT conditions)
#check @LeanPriceControls.theorem1_cutoff
#print axioms LeanPriceControls.theorem1_cutoff

-- Theorem 1 single-market
#check @LeanPriceControls.theorem1_single
#print axioms LeanPriceControls.theorem1_single

-- Chaos Theorem
#check @LeanPriceControls.chaos_theorem
#print axioms LeanPriceControls.chaos_theorem

-- Lemma 4 integral bound
#check @LeanPriceControls.RobustBounds.lemma4_integral_bound
#print axioms LeanPriceControls.RobustBounds.lemma4_integral_bound

-- Theorem 3* extremals
#check @LeanPriceControls.RobustBounds.theorem3_extremals
#print axioms LeanPriceControls.RobustBounds.theorem3_extremals

-- end unchecked
