# Contents

| File | Purpose | Imports `PvsNP`? |
| --- | --- | --- |
| `src/PNP/Lib/Language.lean` | Basic language-class vocabulary | No |
| `src/PNP/Lib/Classes.lean` | Abstract P/NP interface and elementary lemmas | No |
| `src/PNP/Lib/Reductions.lean` | Completeness infrastructure | No |
| `src/PNP/Lib/Algebraic/Valiant.lean` | Abstract VP/VNP boundary and `WitnessSimulationBridge` | No |
| `src/PNP/Lib/Algebraic/ArithmeticCircuits.lean` | Concrete straight-line circuits, `ConcreteVP`/`ConcreteVNP`, lower-bound separation | No |
| `src/PNP/Lib/Algebraic/BoolArithmetization.lean` | Boolean straight-line circuits and `(2 + 5s)`-gate integer arithmetization | No |
| `src/PNP/Lib/Algebraic/HamiltonianCycle.lean` | Explicit `hcFamily` and `hc_in_concrete_vnp` (`HC_m ∈ IsConcreteVNP` over `Int`) | No |
| `src/PNP/Lib/Audit/ExternalArtifacts.lean` | Version-pinned external-result metadata (Anthropic & OpenAI Nov 2026) | No |
| `src/PNP/PvsNP/Canonical/BooleanProblem.lean` | Boolean target propositions | Yes |
| `src/PNP/PvsNP/Canonical/Machines.lean` | `BitString`, 3-tape `TM`, tape/head bounds, and `CanonicalP` | Yes |
| `src/PNP/PvsNP/Canonical/Verifiers.lean` | `CanonicalNP`, `canonical_p_subset_np`, and `canonicalModel` | Yes |
| `src/PNP/PvsNP/Canonical/Circuits.lean` | `TM`-to-`BoolExpr` DAG compiler and `canonical_p_subset_p_poly` (`P ⊆ P/poly`) | Yes |
| `src/PNP/PvsNP/Canonical/CookLevin.lean` | `CircuitSAT` and `cook_levin_circuit_sat` reduction from `CanonicalNP` | Yes |
| `src/PNP/PvsNP/Canonical/Encodings.lean` | Prefix-free binary encodings for `FlatCircuit` and `FlatCircuitSAT` | Yes |
| `src/PNP/PvsNP/Canonical/TimeHierarchy.lean` | `DTIME`, `time_hierarchy_diagonalization`, and `dtime_zero_strict_subset_dtime_one` | Yes |
| `src/PNP/PvsNP/Routes/Completeness.lean` | NP-complete-language route | Yes |
| `src/PNP/PvsNP/Routes/LowerBound.lean` | NP witness route | Yes |
| `src/PNP/PvsNP/Routes/AlgebraicBoundary.lean` | Conditional algebraic and circuit-lift routes from `VP ≠ VNP` to `P ≠ NP` | Yes |
| `src/PNP/PvsNP/Routes/UpperBound/SatSolverRoute.lean` | `SatSolverWitness` and `P = NP ↔ CanonicalP S` equivalence | Yes |
| `src/PNP/PvsNP/Routes/DirectLowerBound/CandidateRoute.lean` | `DirectLowerBoundWitness` and `P ≠ NP ↔ ∃ L ∈ NP \ P` equivalence | Yes |
| `src/PNP/PvsNP/Routes/Unified.lean` | Cross-route equivalences and mutual refutations across `P = NP` and `P ≠ NP` | Yes |
| `src/PNP/Statements.lean` | All current public proposition definitions | Yes |
| `src/PNP/Main.lean` | Proofs of all public propositions | Yes |
| `src/PNP.lean` | Aggregate build target | Yes |
| `Challenge.lean` | Untrusted statement-only mirror | N/A |
| `scripts/PrintAxioms.lean` | Public-theorem axiom report | N/A |
