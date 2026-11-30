# External-results audit: 2026 VP--VNP claims

## Bottom line

The November 2026 VP--VNP artifacts establish formal Lean 4 proofs of
`VP ≠ VNP` over every field (pending human mathematical peer review), and
supply reusable straight-line arithmetic-circuit definitions, `VP ⊆ VNP`, and
superpolynomial lower-bound-to-separation machinery.  They do **not** by
themselves settle Boolean `P ≠ NP`; this repository imports their reusable
structural theorems without local axioms and factors the remaining Boolean
bridge into explicit hypotheses (`WitnessSimulationBridge` and
`CircuitLiftBridge`).

## Audited upstream artifacts

### 1. Anthropic `formal-math/vp-vnp`

* **Repository / path:** [`anthropics/formal-math`, `vp-vnp/`](https://github.com/anthropics/formal-math/tree/main/vp-vnp)
* **Pinned commit:** `db8472ee0fe3ebea21765160a6e3a04f5eaba4c5`
* **Toolchain / license:** `leanprover/lean4:v4.33.1` + Mathlib `0df444a3`, Apache-2.0
* **Public statements (`Statement.lean`, `Solution.lean`):**
  * `MainTheorem`: `∃ c > 0` (`c = 1 / 1600^2` in `Paper/Fields.lean`) such that over every field `F` of characteristic `p`, for large `m ≥ m₀`, every straight-line circuit computing the Hamiltonian cycle polynomial `hc F m` (and `perm F m` for `p ≠ 2`) has `> m ^ (c * (log₂ m) ^ (1/3))` gates (`Beyond c m s`).
  * `MainTheoremApprox` / `SeparationClosure`: border-circuit analogue (`¬ VNP F ⊆ VPBar F`).
  * `Separation`: `∀ F [Field F], VP F ⊂ VNP F` (proved via `hc_mem_VNP` and `exists_beyond_poly`).
* **Adapted locally (pure Lean 4 core, no axioms):**
  `IsStep`, `ArithComputes`, `ArithComputes.mono`, `ArithComputes.mapRing`,
  `ArithComputes.renameVars`, `ArithComputes.join`, `CSize`, `ConcreteVP`,
  `ConcreteVNP`, `concrete_vp_subset_vnp`, and
  `concrete_vp_ne_vnp_of_superpoly_vnp_witness` in
  `src/PNP/Lib/Algebraic/ArithmeticCircuits.lean`.

### 2. OpenAI `math` (`VP and VNP are different`)

* **Repository / path:** [`openai/math`](https://github.com/openai/math/blob/main/lean/OAI/Computability/VPVNP/ClassSeparation.lean) and [`ComparatorChallenges/ArithmeticHierarchy.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ArithmeticHierarchy.lean)
* **Pinned commit:** `3344da59991ed94f9ba711217b29c1d760badfa6`
* **Toolchain:** `leanprover/lean4:v4.34.1`
* **Public statements:**
  * `Standalone.vp_ne_vnp`: `(IsVP : Family F (fun n => Fin n × Bool) → Prop) ≠ IsVNP` over every field `F`.
  * Border lower bound `exp(Ω((log n)^(5/4)))` and arithmetic hierarchy separations `VF ⊂ VBP ⊂ VP ⊂ VNP`.
* **Adapted locally:** `PolynomiallyBounded` convention and direct `VP ≠ VNP` (`A.vp ≠ A.vnp`) assumption entry points in `Valiant.lean` and `AlgebraicBoundary.lean`.

## How `VP ≠ VNP` connects to `P ≠ NP` in this repository

1. **Equivalence with proper inclusion (`valiant_iff_vp_ne_vnp`):** Because `VP ⊆ VNP` is proved (`concrete_vp_subset_vnp`), assuming `VP ≠ VNP` is equivalent to `VP ⊂ VNP`.
2. **Factored Witness-Simulation Bridge (`WitnessSimulationBridge`):** Maps `VNP` families to `NP` languages (`vnp_to_np`, e.g. `HC_m ↦ DirHAMCYCLE`) such that `P` membership implies `VP` membership (`p_to_vp`). Constructively implies `P ≠ NP` from `VP ≠ VNP` (`vpNeVNPWitnessBridgeRoute`).
3. **Linear-Size Boolean Circuit Arithmetization (`arithmetize_bool_circuit`):** Proved unconditionally in `BoolArithmetization.lean`: any `s`-gate straight-line Boolean circuit compiles to a `(2 + 5 * s)`-gate integer arithmetic circuit agreeing on `{0, 1}^V`. `CircuitLiftBridge` isolates the two remaining unproven steps (`P ⊆ P/poly` compilation and degree-bounded polynomial lift from decision indicators to `f ∈ VNP`), yielding `superpolyCircuitLiftRoute`.
