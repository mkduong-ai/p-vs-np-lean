# References and source-audit policy

## Core background

1. Stephen Cook, *The Complexity of Theorem-Proving Procedures* (1971).
   Source for the NP-completeness route through SAT.
2. Leonid Levin, *Universal Search Problems* (1973).  Independent origin of
   NP-completeness.
3. Richard Karp, *Reducibility Among Combinatorial Problems* (1972).  Standard
   polynomial-time many-one reductions.
4. Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*
   (2009).  Background reference for standard Boolean complexity definitions.
5. Leslie Valiant, *Completeness Classes in Algebra* (1979).  Source of VP and
   VNP.

## External formal artifacts

* Anthropic, [`formal-math/vp-vnp`](https://github.com/anthropics/formal-math/tree/main/vp-vnp),
  accessed 2026-11-27.  Metadata only; see `docs/EXTERNAL_RESULTS.md`.
* OpenAI, [`VP and VNP are different`](https://github.com/openai/math/tree/main/preprints/VP-and-VNP-are-different-November-23-2026),
  accessed 2026-11-27.  Metadata only; see `docs/EXTERNAL_RESULTS.md`.
* Lean community, [`riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis),
  accessed 2026-11-27.  Architectural inspiration only; none of its theorems
  are imported.

## Admission policy

A cited result becomes a trusted local theorem only when its exact statement,
source revision, licensing, translation to local definitions, and proof
dependencies are recorded.  A machine-checked result elsewhere is not an axiom
in this repository.  Prefer a direct import from a pinned upstream Lean project
when its definitions align; otherwise formalize the translation theorem.
