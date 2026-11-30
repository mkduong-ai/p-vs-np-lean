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
| `positive_resolution_of_complete_language_in_p` | `PvsNP/Routes/Completeness` | proved | Applies completeness to Boolean target |
| `negative_resolution_of_np_witness` | `PvsNP/Routes/LowerBound` | proved | Applies witness to Boolean target |
| `negative_resolution_of_valiant_and_transfer` | `PvsNP/Routes/AlgebraicBoundary` | proved, conditional | Requires a transfer theorem |
| `pSubsetNP` | `Main` | public theorem | Public standard-inclusion contract |
| `completeLanguageRoute` | `Main` | public theorem | Public completeness-route contract |
| `witnessRoute` | `Main` | public theorem | Public witness-route contract |
| `algebraicTransferRoute` | `Main` | public theorem | Public conditional-transfer contract |

## Required, not yet formalized

| Obligation | Intended location | Blocks |
| --- | --- | --- |
| Binary strings, encodings, deterministic machines, bounded runs | `PvsNP/Canonical/Machines/` | Canonical definition of P |
| Nondeterministic machines/verifiers and equivalence | `PvsNP/Canonical/Verifiers/` | Canonical definition of NP |
| Polynomial definitions and machine composition | `Lib/Complexity/` | Reduction closure |
| Polynomial many-one reductions | `PvsNP/Reductions/` | Cook--Levin route |
| Boolean formula syntax/evaluation | `PvsNP/SAT/` | SAT statement |
| Cook--Levin correctness and size/time bounds | `PvsNP/SAT/CookLevin/` | SAT NP-completeness |
| Polynomial-time SAT algorithm | `PvsNP/SAT/Algorithm/` | `P = NP` route |
| NP language plus P lower bound | `PvsNP/LowerBounds/` | `P != NP` route |
| Exact arithmetic circuits, VP, VNP | `Lib/Algebraic/ArithmeticCircuits/` | VP/VNP import audit |
| VP/VNP-to-Boolean transfer theorem | `PvsNP/Routes/AlgebraicBoundary` | Any VP/VNP implication |
