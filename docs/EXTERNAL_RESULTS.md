# External-results audit: 2026 VP--VNP claims

## Bottom line

The November 2026 VP--VNP artifacts are highly relevant to algebraic
complexity, but they do **not** establish `P != NP`.  This repository does not
import them as axioms or claim their conclusions.  It records the logical
shape of the gap with `ValiantToCookTransfer`.

## Candidate artifact: Anthropic formal-math

The repository [`anthropics/formal-math`, `vp-vnp/`](https://github.com/anthropics/formal-math/tree/main/vp-vnp)
states a lower bound for arithmetic circuits for the Hamiltonian-cycle
polynomial over every field, and for the permanent away from characteristic
two.  Its README says the proposed consequence is `VP` proper in `VNP` and
describes a Lean 4 development.  Crucially, that README also says the artifact
was AI-written and that no human has checked the proof; it explicitly warns
that Lean checks the encoded statement but does not check that the statement
expresses the claimed mathematics.

At the time this project was created, the claim should therefore be treated as
**kernel-checked external evidence pending mathematical and statement audit**,
not as settled input.  The exact statement is in its
[`Statement.lean`](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Statement.lean).

## Related OpenAI artifact

OpenAI’s November 23, 2026 edition,
[`VP and VNP are different`](https://github.com/openai/math/tree/main/preprints/VP-and-VNP-are-different-November-23-2026),
is likewise an algebraic-complexity result.  Its README says later work
subsumes that version and describes a Lean proof of an exact VP--VNP
separation.  It is not imported here either.

## Why this is not a Boolean P/NP lemma

VP/VNP concern arithmetic circuits computing polynomial families over fields.
P/NP concern uniform Boolean machines deciding languages.  The formal source
files in this project make the missing implication a separate proposition:

```lean
ValiantToCookTransfer Input booleanModel Family algebraicModel
```

To use a VP--VNP candidate toward `P != NP`, one must prove a theorem of that
form for exact definitions.  No general implication “VP != VNP implies
P != NP” is known, and the referenced artifact itself says it does not settle
P versus NP.

## Admission checklist for an external result

Before importing a result, create a pinned audit record that includes:

1. repository URL, commit hash, license, Lean/Mathlib toolchain, and build log;
2. exact formal statement and its human translation;
3. comparison against the standard textbook definitions, including uniformity,
   field characteristic, circuit-size convention, degree, and border/exact
   distinctions;
4. the theorem-to-theorem map from the source to the local target;
5. source axioms, `sorry` scan, and independent kernel replay; and
6. a proof of any Boolean transfer, not a prose analogy.
