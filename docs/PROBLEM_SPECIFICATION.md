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

## What is now formalized vs. still open

`PNP.PvsNP.Canonical` now formalizes concrete 3-tape Turing machines (`TM` in
`Machines.lean`), `CanonicalP`, `CanonicalNP`, `canonical_p_subset_np`
(`Verifiers.lean`), `canonical_p_subset_p_poly` (`Circuits.lean`), the
Cook--Levin `CircuitSAT` reduction from `CanonicalNP` (`CookLevin.lean`), and
`DTIME` diagonalization + `DTIME 0 ⊊ DTIME 1` (`TimeHierarchy.lean`).

The following work remains open before calling it a complete end-to-end
complexity-theoretic library:

1. Wire `TM`-computed polynomial-time many-one reductions, composition, and
   `CircuitSAT ∈ CanonicalNP` into `ReductionModel BitString canonicalModel`.
2. Construct an explicit universal `TM` simulator instantiating
   `ClockedUniversalSimulator` for super-constant `DTIME` hierarchies.
3. Prove degree-bounded lifting in `CircuitLiftBridge.liftArithmetizedToVP`
   (or a direct `NP \ P` lower bound).
4. Audit all universe, nonuniformity, promise-problem, randomized, and oracle
   choices so that none silently changes the question.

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
