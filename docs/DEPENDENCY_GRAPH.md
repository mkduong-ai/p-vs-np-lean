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

Arithmetic circuit definitions over a field (Open)
  ├── VP ⊆ VNP (Open for exact chosen definitions)
  ├── VP ⊊ VNP (external candidate; not imported)
  │     └── VP != VNP (formal: vp_ne_vnp_of_valiant)
  └── valid VP--VNP → Boolean P--NP transfer (Open; no general theorem known)
        └── P != NP (conditional only: p_ne_np_of_valiant_and_transfer)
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
| `vp_ne_vnp_of_valiant` | theorem | Proper inclusion implies inequivalence |
| `ValiantToCookTransfer.separates_boolean` | required theorem/field | Missing bridge from algebraic to Boolean result |
| `p_ne_np_of_valiant_and_transfer` | theorem | Conditional composition only |

## Barriers that any claimed lower-bound route must address

These are not currently Lean theorems in this repository; they are research
constraints to document against a proposed proof.

1. **Relativization:** a technique whose proof relativizes cannot resolve the
   question alone, because there are oracles with opposite P/NP relationships.
2. **Natural-proofs barrier:** a sufficiently “natural” circuit lower-bound
   method conflicts with standard pseudorandomness assumptions.
3. **Algebrization:** some non-relativizing methods still algebrize and face a
   stronger barrier.

The project must formalize exact versions before relying on any of them as a
lemma or exclusion argument.
