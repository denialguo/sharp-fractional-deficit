# Fractional graph isomorphism deficit in Lean 4

The Lean library uses real matrices indexed by an arbitrary finite type. Mathlib's
`Matrix.IsAdjMatrix` requires symmetric binary entries and zero diagonal.
`Feasible A B X` means that `X` is doubly stochastic and `A * X = X * B`.
`deficit X` is the order minus the sum of squares of all entries. The
`permutation_conjugation_iff` and `graphIso_iff` theorems relate the matrix
formulation to permutation conjugation and Mathlib's simple graph isomorphism.

The main declarations are `deficit_bound`, `assignment_weight_bound`,
`constant_attained`, and `equality_classification`. For adjacency matrices,
`oppositeParity_iff` characterizes the triples that are nonisomorphic, feasible,
and have deficit three in a single statement. The simple graph interface is
available through `simpleGraph_deficit_bound` and `simpleGraph_equality_classification`.

## Build

Use [Elan](https://github.com/leanprover/elan) on your PATH. The Lean release is
pinned in `lean-toolchain`, Mathlib is pinned by commit in `lakefile.toml`, and
every transitive Git revision is recorded in `lake-manifest.json`.

```sh
lake exe cache get Mathlib.Analysis.Convex.Birkhoff Mathlib.Combinatorics.SimpleGraph.AdjMatrix Mathlib.Tactic Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic Mathlib.Data.Fintype.List Mathlib.GroupTheory.Perm.List Mathlib.LinearAlgebra.Matrix.Spectrum
LEAN_NUM_THREADS=1 lake build
lake env lean -j1 FractionalDeficit.lean
```

The cache download is optional. On a platform where the compiled Mathlib cache
executable fails to launch, the same downloader can run through Lean.

```sh
lake build cache
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Analysis.Convex.Birkhoff Mathlib.Combinatorics.SimpleGraph.AdjMatrix Mathlib.Tactic Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic Mathlib.Data.Fintype.List Mathlib.GroupTheory.Perm.List Mathlib.LinearAlgebra.Matrix.Spectrum
```

The project compiles its Lean modules with one Lean worker each. The root
module prints the axiom dependencies of the main results.
To check the lower bounds and sharpness independently of the equality catalog,
run `lake build FractionalDeficit.Sharp FractionalDeficit.Attainment`.

## Proof organization

- `Sharp.lean` proves the universal assignment and Frobenius bounds using the
  structure of a maximum-weight degree-preserving alignment.
- `Local.lean` and `Restriction.lean` prove that the integer dual checks imply
  inequalities for real matrices. They account for all mass involving vertices
  outside a local pattern.
- `CertificateData.lean` and `Coverage.lean` check all 470 certificates and
  prove that the finite tables cover every relevant local pattern. Each
  calculation uses ordinary Lean decision procedures. The five-vertex check
  groups graphs by their degree vectors. Lean verifies membership in the
  generated groups and coverage within every group.
- `Attainment.lean` verifies the six-cycle and two-triangle example.
- `Equality.lean` verifies that the opposite-parity configuration has deficit
  three and is feasible. When a feasible map between nonisomorphic graphs has
  the three two-vertex averaging blocks, the module proves that the graphs
  have the opposite-parity configuration.
- `AssignmentDual.lean`, `Rigidity.lean`, and `SupportClasses.lean` reduce
  every equality case to at most six mixed vertices under a supported
  alignment. Both graphs have the same neighbor counts into each support
  class, and a class-preserving core isomorphism extends to the whole graph.
- `RankRigidity.lean`, `SpectralRank.lean`, and `UniformClasses.lean` prove
  uniformity on support classes when the two cube traces differ. At deficit
  three the possible sizes of the nonsingleton classes are `4`, `3 + 2`,
  and `2 + 2 + 2`. The third case gives the opposite-parity configuration.
- `SmallUniformClasses.lean` excludes the first two size patterns for a
  nonisomorphic pair. `CoreTrace.lean` shows that deleting pure vertices
  preserves the difference of the cube traces.
- `FiniteCoreModel.lean`, `FiniteCoreData.lean`, and `FiniteCore.lean` prove
  that equal cube traces on an equitable core of order at most six give a
  class-preserving isomorphism. `FiniteCoreCoverage.lean` checks a binary cover
  of the possible edge masks. Partial assignments with impossible class
  counts or equivalence relations are pruned together. The kernel verifies
  the recorded permutations for the surviving masks. `ParityNonisomorphic.lean`
  proves that every classified configuration of adjacency matrices actually
  has unequal cube traces and is nonisomorphic.

The original [certificate proof](sharp-deficit.md) and
[analytical argument](analytical-deficit.md) are available alongside the Lean
development. The Lean lower bounds use the original integer certificates. The
Lean equality proof uses the analytical reduction and checks the finite
equitable cores with a separate catalog.

The checked-in Lean data can be regenerated with Python 3. The build uses the
Lean data directly.

```sh
python3 -B generate_lean_certificates.py
python3 -B generate_core_catalog.py
python3 -B verify_deficit.py
```
