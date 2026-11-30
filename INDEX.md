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

## Required, not yet formalized

| Obligation | Intended location | Blocks |
| --- | --- | --- |
| Binary strings, encodings, deterministic machines, bounded runs | `PvsNP/Canonical/Machines/` | Canonical definition of P |
| Nondeterministic machines/verifiers and equivalence | `PvsNP/Canonical/Verifiers/` | Canonical definition of NP |
| `P ⊆ P/poly` (Turing machine to `BoolComputes` compilation) | `PvsNP/Canonical/Circuits/` | `CircuitLiftBridge.boolFamilyOfP` |
| Degree-bounded lift from `{0,1}` circuits to `HC_m` / `VNP` family | `PvsNP/Routes/AlgebraicBoundary` | `CircuitLiftBridge.liftArithmetizedToVP` |
| Explicit `HC_m ∈ IsConcreteVNP` over `Int` | `Lib/Algebraic/HamiltonianCycle.lean` | Concrete witness instantiation |
