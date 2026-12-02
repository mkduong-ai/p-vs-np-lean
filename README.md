# P/NP Formalization Audit

This is a Lean 4 research project for stating the Boolean `P` versus `NP`
question precisely, building an auditable library of reusable results, and
making the dependency chain of every proposed proof route explicit.  It
deliberately does **not** claim a proof of either `P = NP` or `P != NP`.

## Status

| Item | Status |
| --- | --- |
| Lean kernel-checkable scaffold | Included |
| Formal proof of `P = NP` or `P != NP` | Not present |
| Canonical 3-tape `TM` (`CanonicalP`, `CanonicalNP`, `P ⊆ P/poly`) | Included (`PNP/PvsNP/Canonical/`) |
| Cook--Levin `CircuitSAT` reduction (`CanonicalNP`) | Included (`CookLevin.lean`) |
| `DTIME` diagonalization & `DTIME 0 ⊊ DTIME 1` | Included (`TimeHierarchy.lean`) |
| Explicit `HC_m ∈ IsConcreteVNP` over `Int` | Included (`HamiltonianCycle.lean`) |
| VP--VNP result used as an axiom | No |
| VP--VNP-to-`P != NP` transfer theorem | Not known; made explicit as an assumption |

The current executable Lean code proves concrete foundations alongside conditional
routes: canonical 3-tape Turing-machine `CanonicalP ⊆ CanonicalNP` and
`P ⊆ P/poly` circuit compilation, Cook--Levin `CircuitSAT` reduction from
`CanonicalNP`, `DTIME` diagonalization and `DTIME 0 ⊊ DTIME 1`, explicit
`hcFamily ∈ IsConcreteVNP` over `Int`, `ConcreteVP ⊆ ConcreteVNP`, a `(2 + 5s)`-gate
integer arithmetization of `s`-gate Boolean circuits, and conditional `VP != VNP` /
superpolynomial circuit lower-bound routes to `P != NP` via explicit
`WitnessSimulationBridge` or `CircuitLiftBridge` assumptions.  These are
foundations for a real proof, not a solution.

## Architecture

The structure follows the useful part of the referenced Riemann formalization:
keep independently useful, literature-backed infrastructure in `Lib`, keep the
target-specific argument in `PvsNP`, publish a compact statement contract, and
prove that contract in one visible entry point.  `Lib` never imports `PvsNP`.

```text
src/
  PNP/Lib/                    # reusable, audited infrastructure
    Language.lean              # languages, classes, inclusion
    Classes.lean               # P/NP interface and elementary results
    Reductions.lean            # reductions and completeness
    Algebraic/
      Valiant.lean             # VP--VNP boundary & WitnessSimulationBridge
      ArithmeticCircuits.lean  # concrete circuits, ConcreteVP/ConcreteVNP
      BoolArithmetization.lean # Boolean DAG to (2 + 5s)-gate Int circuit
      HamiltonianCycle.lean    # explicit HC_m in IsConcreteVNP over Int
    Audit/ExternalArtifacts.lean
  PNP/PvsNP/                   # target-specific P-vs-NP development
    Canonical/
      BooleanProblem.lean      # target PositiveResolution / NegativeResolution
      Machines.lean            # BitString, 3-tape TM, CanonicalP
      Verifiers.lean           # CanonicalNP, canonical_p_subset_np, canonicalModel
      Circuits.lean            # TM-to-BoolExpr compiler, P ⊆ P/poly
      CookLevin.lean           # CircuitSAT reduction from CanonicalNP
      Encodings.lean           # Binary encodings for FlatCircuit / FlatCircuitSAT
      TimeHierarchy.lean       # DTIME diagonalization & DTIME 0 ⊊ DTIME 1
    Routes/
      Completeness.lean        # eventual Cook--Levin/SAT route
      LowerBound.lean          # eventual NP-not-in-P witness route
      AlgebraicBoundary.lean   # VP ≠ VNP & circuit-lift routes
      UpperBound/SatSolverRoute.lean         # P = NP iff NP-complete S ∈ P
      DirectLowerBound/CandidateRoute.lean   # P ≠ NP iff ∃ L ∈ NP \ P
      Unified.lean                           # cross-route equivalences & refutations
  PNP/Statements.lean          # compact public propositions
  PNP/Main.lean                # proofs of all public propositions
  PNP.lean                     # default aggregate target
Challenge.lean                 # statement-only, excluded from normal build
scripts/PrintAxioms.lean       # trusted-axiom report
```

This is not a claim that every known theorem should be copied locally.  The
goal is to use each known theorem through a precise, source-audited Lean
statement—prefer Mathlib when available, otherwise a reviewed `Lib` result.
The theorem that bridges a result into a new proof belongs in the dependency
graph and must itself be proved.

## Repository layout

## Build and verify

The project pins Lean.  After installing `elan` (the Lean version manager),
run:

```bash
lake build
./scripts/verify.sh
```

`lake build` is the theorem-prover run.  `verify.sh` additionally rejects
`sorry`, `admit`, and locally declared axioms under `src/`, then prints the
axioms used by each public theorem.  `Challenge.lean` is intentionally outside
this trusted source tree.  CI runs the same verification on every push and
pull request.

## Reading order

1. Read [GUIDE.md](GUIDE.md) for the entry points, conventions, and trust
   boundary.
2. Read [the problem specification](docs/PROBLEM_SPECIFICATION.md) for the
   standard Boolean definition and the exact current gaps.
3. Read [CONTENTS.md](CONTENTS.md), [INDEX.md](INDEX.md), and
   [REFERENCES.md](REFERENCES.md) before navigating the proof.
4. Read [the dependency graph](docs/DEPENDENCY_GRAPH.md) and [external-result
   audit](docs/EXTERNAL_RESULTS.md), then inspect `src/PNP/Statements.lean`
   and `src/PNP/Main.lean` before the internal files.

## Research discipline

No result enters the trusted development merely because it is novel,
AI-generated, machine-checked elsewhere, or plausibly related.  To import an
external result we need (a) its exact formal statement, (b) a version-pinned
source, (c) a translation audit against the standard definition, and (d) a
Lean proof or an explicitly named assumption.  In particular, `VP != VNP`
does not by itself imply `P != NP`.

## License

MIT. Copyright (c) 2026 Dr. Manh Khoi Duong.
