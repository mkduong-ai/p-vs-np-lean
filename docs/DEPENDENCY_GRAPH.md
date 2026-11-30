# Proof obligations and dependency graph

This is the complete dependency ledger for the project’s proposed proof
routes.  “Open” means it is not supplied here.  A new theorem may be added only
after its dependencies and exact formal statement are recorded.

```text
Canonical machine semantics (Open)
  ├── Polynomial bounds and encoding invariance (Open)
  ├── Verifier characterization of NP (Open)
  ├── P ⊆ NP (formal scaffold: p_subset_np)
  ├── Polynomial-time reductions (Open)
  │     └── P pullback under reductions (abstracted: ReductionModel.pullbackP)
  └── Cook--Levin theorem (Open)
        └── SAT is NP-complete (Open)
              └── SAT ∈ P (Open algorithm + running-time proof)
                    └── P = NP (formal: p_eq_np_of_np_complete_in_p)

NP witness L (Open)
  ├── L ∈ NP (Open)
  └── L ∉ P (Open lower bound)
        └── P != NP (formal: p_ne_np_of_np_witness)

Concrete straight-line arithmetic circuits (formal: ArithmeticCircuits.lean)
  ├── ConcreteVP ⊆ ConcreteVNP (formal: concrete_vp_subset_vnp)
  ├── Superpolynomial VNP lower bound (external assumption: HC_m / Perm_m)
  │     └── ConcreteVP ≠ ConcreteVNP (formal: concrete_vp_ne_vnp_of_superpoly_vnp_witness)
  ├── Route 3A: WitnessSimulationBridge (VNP → NP, P → VP) + VP ≠ VNP
  │     └── P != NP (formal: negative_resolution_of_vp_ne_vnp_and_witness_bridge)
  └── Route 3B: Bool-to-Int DAG arithmetization (formal: arithmetize_bool_circuit, 2 + 5s gates)
        ├── P ⊆ P/poly Boolean circuit compilation (Open: CircuitLiftBridge.boolFamilyOfP)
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
