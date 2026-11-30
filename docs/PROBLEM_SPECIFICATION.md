# Canonical problem specification

## The Boolean question

Fix a finite alphabet, conventionally `{0,1}`.  A *language* is a set
`L ⊆ {0,1}*`.  Let `|x|` denote the bit length of `x`.

`P` is the class of languages decided by a deterministic Turing machine in
time at most `p(|x|)` for some polynomial `p`.

`NP` is the class of languages for which there are a deterministic verifier
`V(x,w)` and polynomials `p,q` satisfying

```text
x ∈ L  iff  there exists a witness w with |w| ≤ p(|x|) and V(x,w) accepts,
and V halts within q(|x| + |w|) steps.
```

The problem is exactly:

```text
P = NP ?
```

Equivalently, because `P ⊆ NP`, it asks whether every polynomially verifiable
language is polynomial-time decidable.  A proof of `P != NP` needs one
language in `NP \ P`; a proof of `P = NP` needs a uniform construction that
decides every NP language in polynomial time (or, enough in practice, a
polynomial-time SAT algorithm together with Cook--Levin).

## What the Lean scaffold models correctly

`PNP.Lib.Classes` treats languages as predicates and exposes two
membership predicates, `deterministic` and `verifiable`, with the standard
inclusion `P ⊆ NP`.  Under this interface it mechanically proves:

* `p_subset_np`;
* `p_eq_np_of_np_subset_p`;
* `p_eq_np_iff_np_subset_p`; and
* `p_ne_np_of_np_witness`.

`PNP.PvsNP.Routes` captures the logically valid completeness and witness routes
and refuses to turn a VP--VNP separation into a Boolean separation without an
explicit bridge theorem.

## What is deliberately abstract and therefore not yet a full formalization

The current interface does **not** yet prove that its intended Turing-machine
interpretation has the definitions above.  In particular, the following work
is required before calling it a full model of the problem:

1. Define finite binary strings, deterministic multi-tape (or an explicitly
   equivalent) Turing machines, configurations, and bounded runs.
2. Define time complexity with an explicit polynomial witness, including the
   encoding-size convention.
3. Define nondeterministic machines or verifiers, witness-length bounds, and
   prove the verifier/nondeterministic-machine equivalence.
4. Prove `P ⊆ NP` from the actual machine definitions by using an empty
   witness.
5. Define polynomial-time many-one reductions and prove their composition and
   pullback closure for `P`.
6. Formalize Cook--Levin, including the SAT encoding, its correctness, size
   bound, and construction-time bound.
7. Prove SAT is in NP and NP-complete in that exact model.
8. Audit all universe, nonuniformity, promise-problem, randomized, and oracle
   choices so that none silently changes the question.

Until these are done, `ComplexityModel` is a verified logical scaffold—not a
claim that the canonical definitions have been fully implemented.

## Scope boundaries

* This is about **uniform Boolean** complexity.  Circuit families, advice,
  oracle machines, promise problems, randomized algorithms, and quantum
  models need separate definitions.
* VP and VNP are arithmetic-circuit classes of polynomial families over a
  field.  They are related in spirit but are not the definitions of Boolean
  P and NP.
* A Lean proof checks the proposition actually encoded.  A separate
  statement-audit is required to establish that an encoded proposition is the
  standard one described here.
