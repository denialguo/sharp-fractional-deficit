# Verification record

Clean rebuild on 2026-12-08: `LEAN_NUM_THREADS=1 lake build`, Lean 4.19.0, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All 29 modules compiled with no errors or warnings. The source contains no `sorry`, `admit`, `axiom`, `native_decide`, or `implemented_by`.

Output of the `#print axioms` commands in `FractionalDeficit.lean`:

```
'FractionalDeficit.deficit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.simpleGraph_deficit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.assignment_weight_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.constant_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.equality_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.simpleGraph_equality_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.oppositeParity_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.oppositeParity_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.oppositeParity_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.oppositeParity_nonisomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.oppositeParity_of_threePairAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.extremizer_mixed_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.mixedRestriction_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.mixedRestriction_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.supported_mixed_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.support_class_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.support_class_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.supported_assignment_at_saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.partial_isometry_of_rank_le_squareSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.rank_le_of_distinct_spectra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.extremizer_uniform_of_distinct_cube_traces' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.supportSizes_of_uniform_deficit_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.oppositeParity_of_uniform_pair_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.mixedRestriction_cube_trace_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.FiniteCore.small_core_triangle_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.permutation_conjugation_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.Local.checks5' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.Local.checks6' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.Local.coverage5' depends on axioms: [propext, Classical.choice, Quot.sound]
'FractionalDeficit.Local.coverage6' depends on axioms: [propext, Classical.choice, Quot.sound]
```
