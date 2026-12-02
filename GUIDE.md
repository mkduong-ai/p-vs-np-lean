# Reading and contribution guide

## Trust the public contract first

Start with `src/PNP/Statements.lean`, then `src/PNP/Main.lean`, then run
`./scripts/verify.sh`.  The first file defines every proposition currently
advertised by this project; the second proves each one.  The verifier builds
only `src/`, rejects `sorry`/`admit`/new local axioms there, and prints the
axioms of the public theorems.

`Challenge.lean` is intentionally not trusted source.  It is a statement-only
mirror prepared for a later independent Comparator-style check and therefore
contains `sorry` placeholders by design.

## Layering rules

```text
Mathlib / Lean core / reviewed external projects
                 │
                 ▼
              PNP.Lib        reusable results; never imports PNP.PvsNP
                 │
                 ▼
              PNP.PvsNP      target-specific definitions and proof routes
                 │
                 ▼
        PNP/Statements.lean  exact public contract
                 │
                 ▼
            PNP/Main.lean    proofs of that contract
```

* Put a theorem in `PNP.Lib` only if it is reusable across routes and has a
  source or self-contained proof.  Include a module docstring with its scope.
* Put P-versus-NP-specific constructions in `PNP.PvsNP`, in an argument order
  that a complexity theorist can read.
* `PNP.PvsNP` may import `PNP.Lib`; never reverse that edge.
* Keep external claims as metadata in `PNP.Lib.Audit` until their exact
  statement, source revision, and translation have been audited.
* Add a public result to `PNP/Statements.lean` and prove the matching theorem
  in `PNP/Main.lean` in the same change.

## Current route order

1. ~~Implement binary encodings and time-bounded machines.~~ (`Canonical/Machines.lean`)
2. ~~Prove the verifier characterization and `P ⊆ NP` from those machines.~~ (`Canonical/Verifiers.lean`)
3. ~~Compile polynomial-time `TM`s to polynomial-size Boolean circuits (`P ⊆ P/poly`).~~ (`Canonical/Circuits.lean`)
4. ~~Formalize Cook--Levin `CircuitSAT` reduction from `CanonicalNP`.~~ (`Canonical/CookLevin.lean`)
5. Implement `TM`-computed polynomial many-one reductions, their composition, and `CircuitSAT ∈ CanonicalNP` to instantiate `ReductionModel BitString canonicalModel`.
6. Only then can an alleged polynomial SAT algorithm instantiate the completeness route.
7. In parallel, any lower-bound route must specify its language and exact deterministic model before it can use the witness route (with `Canonical/TimeHierarchy.lean` providing `DTIME` diagonalization and `DTIME 0 ⊊ DTIME 1`).

The VP--VNP route is intentionally isolated: it needs an independently proved
Boolean transfer theorem, not an analogy between the two subjects.
