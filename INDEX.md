# Index of declarations and proof obligations

## Checked declarations

| Declaration | Location | Status | Meaning |
| --- | --- | --- | --- |
| `ClassSubset` | `Lib/Language` | proved definition | Class inclusion |
| `p_subset_np` | `Lib/Classes` | proved | Abstract standard inclusion |
| `p_eq_np_of_np_subset_p` | `Lib/Classes` | proved | Reverse inclusion gives equality |
| `p_eq_np_iff_np_subset_p` | `Lib/Classes` | proved | Equality/reverse-inclusion equivalence |
| `p_ne_np_of_np_witness` | `Lib/Classes` | proved | Witness outside P separates classes |
| `p_eq_np_of_np_complete_in_p` | `Lib/Reductions` | proved | Generic completeness route |
| `vp_ne_vnp_of_valiant` | `Lib/Algebraic/Valiant` | proved | Proper inclusion implies inequivalence |
| `valiant_iff_vp_ne_vnp` | `Lib/Algebraic/Valiant` | proved | `VP ⊂ VNP ↔ VP ≠ VNP` |
| `p_ne_np_of_vp_ne_vnp_and_witness_bridge` | `Lib/Algebraic/Valiant` | proved, conditional | `VP ≠ VNP` + witness simulation implies `P ≠ NP` |
| `ArithComputes.mono` / `mapRing` / `renameVars` / `join` | `Lib/Algebraic/ArithmeticCircuits` | proved | Straight-line circuit closure lemmas |
| `concrete_vp_subset_vnp` | `Lib/Algebraic/ArithmeticCircuits` | proved | `ConcreteVP ⊆ ConcreteVNP` via zero witness bits |
| `concrete_vp_ne_vnp_of_superpoly_vnp_witness` | `Lib/Algebraic/ArithmeticCircuits` | proved, conditional | Superpolynomial VNP lower bound separates `ConcreteVP` and `ConcreteVNP` |
| `arithmetize_bool_circuit` | `Lib/Algebraic/BoolArithmetization` | proved | `s`-gate Boolean DAG compiles to `(2 + 5s)`-gate `Int` circuit |
| `isConcreteVP_of_p_via_arithmetization` | `Lib/Algebraic/BoolArithmetization` | proved, conditional | `P ⟹ IsConcreteVP` given `CircuitLiftBridge` |
| `hc_in_concrete_vnp` | `Lib/Algebraic/HamiltonianCycle` | proved | Concrete witness circuit proving `hcFamily ∈ IsConcreteVNP` over `Int` |
| `canonical_p_subset_np` | `PvsNP/Canonical/Verifiers` | proved | `CanonicalP ⊆ CanonicalNP` on 3-tape `TM` + `canonicalModel` |
| `canonical_p_subset_p_poly` | `PvsNP/Canonical/Circuits` | proved | `P ⊆ P/poly`: `CanonicalP` compiled to polynomial-size `BoolExpr (Fin n)` circuits |
| `cook_levin_circuit_sat` | `PvsNP/Canonical/CookLevin` | proved | Cook–Levin polynomial-size `CircuitSAT` reduction from `CanonicalNP` |
| `time_hierarchy_diagonalization` | `PvsNP/Canonical/TimeHierarchy` | proved, conditional | `DTIME` diagonalization given `ClockedUniversalSimulator` |
| `dtime_zero_strict_subset_dtime_one` | `PvsNP/Canonical/TimeHierarchy` | proved | Concrete `DTIME (fun _ => 0) ⊊ DTIME (fun _ => 1)` separation on `TM` |
| `positive_resolution_of_complete_language_in_p` | `PvsNP/Routes/Completeness` | proved | Applies completeness to Boolean target |
| `negative_resolution_of_np_witness` | `PvsNP/Routes/LowerBound` | proved | Applies witness to Boolean target |
| `negative_resolution_of_valiant_and_transfer` | `PvsNP/Routes/AlgebraicBoundary` | proved, conditional | Requires a transfer theorem |
| `negative_resolution_of_vp_ne_vnp_and_witness_bridge` | `PvsNP/Routes/AlgebraicBoundary` | proved, conditional | Direct `VP ≠ VNP` + `WitnessSimulationBridge` |
| `negative_resolution_of_superpoly_circuit_lower_bound` | `PvsNP/Routes/AlgebraicBoundary` | proved, conditional | Superpolynomial gate lower bound + `CircuitLiftBridge` |
| `pSubsetNP` | `Main` | public theorem | Public standard-inclusion contract |
| `completeLanguageRoute` | `Main` | public theorem | Public completeness-route contract |
| `witnessRoute` | `Main` | public theorem | Public witness-route contract |
| `algebraicTransferRoute` | `Main` | public theorem | Public conditional-transfer contract |
| `concreteVPSubsetVNP` | `Main` | public theorem | Public concrete `VP ⊆ VNP` contract |
| `concreteSuperpolySeparation` | `Main` | public theorem | Public superpolynomial lower-bound separation contract |
| `boolCircuitArithmetization` | `Main` | public theorem | Public Boolean-to-arithmetic DAG compilation contract |
| `vpNeVNPWitnessBridgeRoute` | `Main` | public theorem | Public `VP ≠ VNP ⟹ P ≠ NP` witness-bridge contract |
| `superpolyCircuitLiftRoute` | `Main` | public theorem | Public superpolynomial circuit-lift `P ≠ NP` contract |
| `canonicalPSubsetNP` | `Main` | public theorem | Public `CanonicalP ⊆ CanonicalNP` contract |
| `canonicalPSubsetPPoly` | `Main` | public theorem | Public `P ⊆ P/poly` contract |
| `hcInConcreteVNP` | `Main` | public theorem | Public `hcFamily ∈ IsConcreteVNP` contract |
| `cookLevinCircuitSAT` | `Main` | public theorem | Public Cook–Levin `CircuitSAT` reduction contract |
| `timeHierarchyDiagonalization` | `Main` | public theorem | Public `DTIME` diagonalization contract |
| `dtimeZeroStrictSubsetOne` | `Main` | public theorem | Public `DTIME 0 ⊊ DTIME 1` separation contract |
| `positiveResolutionIffSatInP` | `Main` | public theorem | Public `P = NP ↔ CanonicalP S` contract |
| `negativeResolutionIffDirectLowerBound` | `Main` | public theorem | Public `P ≠ NP ↔ ∃ L ∈ NP \ P` contract |
| `positiveIffNotNegative` | `Main` | public theorem | Public `PositiveResolution ↔ ¬ NegativeResolution` contract |
| `satSolverRefutesDirectLowerBound` | `Main` | public theorem | Public `SatSolverWitness` refutes direct lower bound contract |
| `satSolverRefutesAlgebraicLowerBound` | `Main` | public theorem | Public `SatSolverWitness` refutes algebraic lower bound contract |
| `decode_encodeFlatCircuit` | `PvsNP/Canonical/Encodings` | proved | Prefix-free binary roundtrip for `FlatCircuit` / `FlatCircuitSAT` |

## Remaining open obligations

| Obligation | Intended location | Blocks |
| --- | --- | --- |
| Poly-time `TM` reduction closure (`ReductionModel BitString canonicalModel`) | `PvsNP/Canonical/CookLevin` | Wiring `CircuitSAT` into `ReductionModel` |
| Explicit universal `TM` simulator (`ClockedUniversalSimulator` for `n^k` vs `n^k'`) | `PvsNP/Canonical/TimeHierarchy` | Unconditional super-constant `DTIME` hierarchy |
| Degree-bounded lift from `{0,1}` circuits to `HC_m` / `VNP` family | `PvsNP/Routes/AlgebraicBoundary` | `CircuitLiftBridge.liftArithmetizedToVP` |
