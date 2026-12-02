# Proof obligations and dependency graph

This is the complete dependency ledger for the project’s proposed proof
routes.  “Open” means it is not supplied here.  A new theorem may be added only
after its dependencies and exact formal statement are recorded.

```text
Canonical 3-tape TM semantics (formal: Machines.lean, Verifiers.lean)
  ├── CanonicalP ⊆ CanonicalNP (formal: canonical_p_subset_np)
  ├── P ⊆ P/poly Boolean circuit compilation (formal: Circuits.lean, canonical_p_subset_p_poly)
  ├── Cook--Levin CircuitSAT reduction (formal: CookLevin.lean, cook_levin_circuit_sat)
  │     └── TM-computed poly-time ReductionModel closure (Open)
  │           └── SAT ∈ P ⟹ P = NP (formal: p_eq_np_of_np_complete_in_p)
  └── Time hierarchy diagonalization (formal: TimeHierarchy.lean)
        ├── Concrete DTIME 0 ⊊ DTIME 1 (formal: dtime_zero_strict_subset_dtime_one)
        └── Explicit Universal TM simulator (Open: ClockedUniversalSimulator)
              └── DTIME f ⊊ DTIME g (formal: time_hierarchy_diagonalization)

NP witness L (Open)
  ├── L ∈ NP (Open)
  └── L ∉ P (Open lower bound)
        └── P != NP (formal: p_ne_np_of_np_witness)

Concrete straight-line arithmetic circuits (formal: ArithmeticCircuits.lean)
  ├── ConcreteVP ⊆ ConcreteVNP (formal: concrete_vp_subset_vnp)
  ├── Explicit HC_m ∈ ConcreteVNP over Int (formal: HamiltonianCycle.lean, hc_in_concrete_vnp)
  ├── Superpolynomial VNP lower bound (external assumption: HC_m / Perm_m)
  │     └── ConcreteVP ≠ ConcreteVNP (formal: concrete_vp_ne_vnp_of_superpoly_vnp_witness)
  ├── Route 3A: WitnessSimulationBridge (VNP → NP, P → VP) + VP ≠ VNP
  │     └── P != NP (formal: negative_resolution_of_vp_ne_vnp_and_witness_bridge)
  └── Route 3B: Bool-to-Int DAG arithmetization (formal: arithmetize_bool_circuit, 2 + 5s gates)
        ├── P ⊆ P/poly Boolean circuit compilation (formal: canonical_p_subset_p_poly)
        └── Degree-bounded lift from {0,1} circuits to target VNP family (Open: liftArithmetizedToVP)
              └── P != NP (formal: negative_resolution_of_superpoly_circuit_lower_bound)
```

## Formal declarations currently available

| Lean declaration | Classification | Role |
| --- | --- | --- |
| `p_subset_np` | theorem | Standard inclusion provided by the model instance |
| `p_eq_np_of_np_subset_p` | theorem | Class-extensionality consequence |
| `p_eq_np_iff_np_subset_p` | theorem | Equivalence after the standard inclusion |
| `p_ne_np_of_np_witness` | theorem | Witness-based lower-bound route |
| `ReductionModel.pullbackP` | required lemma/field | Reduction composition and closure fact |
| `p_eq_np_of_np_complete_in_p` | theorem | The SAT/NP-complete route |
| `valiant_iff_vp_ne_vnp` | theorem | Equivalence `VP ⊂ VNP ↔ VP ≠ VNP` |
| `concrete_vp_subset_vnp` | theorem | Proved `ConcreteVP ⊆ ConcreteVNP` for straight-line circuits |
| `concrete_vp_ne_vnp_of_superpoly_vnp_witness` | theorem | Superpolynomial VNP lower bound implies `ConcreteVP ≠ ConcreteVNP` |
| `arithmetize_bool_circuit` | theorem | `s`-gate Boolean circuit compiles to `(2 + 5s)`-gate `Int` circuit |
| `WitnessSimulationBridge` | hypothesis structure | Factored `VNP → NP` and `P → VP` bridge |
| `CircuitLiftBridge` | hypothesis structure | Factored `P ⊆ P/poly` + degree-bounded algebraic lift |
| `negative_resolution_of_vp_ne_vnp_and_witness_bridge` | theorem | Constructive `VP ≠ VNP ⟹ P ≠ NP` via witness simulation |
| `negative_resolution_of_superpoly_circuit_lower_bound` | theorem | Superpolynomial circuit lower bound + circuit lift implies `P ≠ NP` |
| `hc_in_concrete_vnp` | theorem | Explicit `hcFamily ∈ IsConcreteVNP` over `Int` |
| `canonical_p_subset_np` | theorem | `CanonicalP ⊆ CanonicalNP` on the 3-tape `TM` model |
| `canonical_p_subset_p_poly` | theorem | `P ⊆ P/poly`: polynomial-size `BoolExpr` compilation of `CanonicalP` |
| `cook_levin_circuit_sat` | theorem | Cook–Levin polynomial-size `CircuitSAT` reduction from `CanonicalNP` |
| `time_hierarchy_diagonalization` | theorem | `DTIME` diagonalization from `ClockedUniversalSimulator` |
| `dtime_zero_strict_subset_dtime_one` | theorem | Unconditional `DTIME 0 ⊊ DTIME 1` separation on `TM` |
| `decode_encodeFlatCircuit` | theorem | Prefix-free binary encoding roundtrip for `FlatCircuit` |
| `positive_resolution_iff_sat_in_p` | theorem | `P = NP ↔ CanonicalP S` for `NPComplete` `S` |
| `negative_resolution_iff_direct_lower_bound` | theorem | `P ≠ NP ↔ ∃ L, CanonicalNP L ∧ ¬ CanonicalP L` |
| `positive_iff_not_negative` | theorem | `PositiveResolution M ↔ ¬ NegativeResolution M` |
| `sat_solver_refutes_direct_lower_bound` | theorem | `SatSolverWitness` refutes every direct lower-bound witness |
| `sat_solver_refutes_algebraic_lower_bound` | theorem | `SatSolverWitness` + `CircuitLiftBridge` refutes superpolynomial algebraic lower bounds |

## Barriers that any claimed lower-bound route must address

1. **Relativization:** a technique whose proof relativizes cannot resolve the
   question alone, because there are oracles with opposite P/NP relationships.
2. **Natural-proofs barrier:** a sufficiently “natural” circuit lower-bound
   method conflicts with standard pseudorandomness assumptions.
3. **Algebrization:** some non-relativizing methods still algebrize and face a
   stronger barrier.
4. **Degree blowup in naive arithmetization:** `arithmetize_bool_circuit` keeps
   gate count linear (`2 + 5s`), but syntactic degree can grow exponentially in
   circuit depth unless degree reduction or low-depth simulation is proved.
