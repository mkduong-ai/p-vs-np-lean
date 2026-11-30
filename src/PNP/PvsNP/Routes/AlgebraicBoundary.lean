import PNP.Lib.Algebraic.Valiant
import PNP.Lib.Algebraic.ArithmeticCircuits
import PNP.Lib.Algebraic.BoolArithmetization
import PNP.Lib.Audit.ExternalArtifacts
import PNP.PvsNP.Canonical.BooleanProblem
import PNP.PvsNP.Routes.LowerBound

/-!
# The VP--VNP boundary and conditional `P ≠ NP` routes

This module connects the `VP ≠ VNP` assumption—and concrete superpolynomial
arithmetic-circuit lower bounds of the form established in the November 2026
`vp-vnp` / `openai/math` artifacts—to Boolean `NegativeResolution` (`P ≠ NP`).

Every deduction makes the Boolean-to-algebraic bridge an explicit hypothesis:
1. `negative_resolution_of_valiant_and_transfer`: abstract `VP ⊂ VNP` + transfer.
2. `negative_resolution_of_vp_ne_vnp_and_transfer`: direct `VP ≠ VNP` assumption + transfer.
3. `negative_resolution_of_vp_ne_vnp_and_witness_bridge`: `VP ≠ VNP` + factored
   `WitnessSimulationBridge` (`VNP → NP` and `P → VP`).
4. `negative_resolution_of_concrete_vp_ne_vnp`: concrete straight-line circuit
   `ConcreteVP ≠ ConcreteVNP` + `WitnessSimulationBridge`.
5. `negative_resolution_of_superpoly_circuit_lower_bound`: superpolynomial
   arithmetic circuit lower bound (e.g. on `HC_m` over `Int`) + `CircuitLiftBridge`
   (combining `P ⊆ P/poly`, proved linear-size `arithmetize_bool_circuit`, and
   degree-bounded algebraic lift).
-/

namespace PNP

universe u v

/-- VP--VNP gives a Boolean separation only when a transfer theorem is supplied. -/
theorem negative_resolution_of_valiant_and_transfer (M : ComplexityModel Input)
    (A : AlgebraicModel Family) (T : ValiantToCookTransfer Input M Family A)
    (h : ValiantConjecture A) : NegativeResolution M :=
  T.separates_boolean h

/-- Direct `VP ≠ VNP` assumption (`A.vp ≠ A.vnp`) plus transfer yields `P ≠ NP`. -/
theorem negative_resolution_of_vp_ne_vnp_and_transfer (M : ComplexityModel Input)
    (A : AlgebraicModel Family) (T : ValiantToCookTransfer Input M Family A)
    (hNe : A.vp ≠ A.vnp) : NegativeResolution M :=
  T.separates_boolean (valiant_of_vp_ne_vnp A hNe)

/--
Assuming `VP ≠ VNP` and a factored `WitnessSimulationBridge` (`VNP → NP` and
`P → VP`), `P ≠ NP` follows constructively without `Classical.choice`.
-/
theorem negative_resolution_of_vp_ne_vnp_and_witness_bridge (M : ComplexityModel Input)
    (A : AlgebraicModel Family) (B : WitnessSimulationBridge Input M Family A)
    (hNe : A.vp ≠ A.vnp) : NegativeResolution M :=
  p_ne_np_of_vp_ne_vnp_and_witness_bridge M A B hNe

/--
Concrete straight-line arithmetic circuit specialization: assuming
`ConcreteVP ops ≠ ConcreteVNP ops` together with a `WitnessSimulationBridge`
yields `P ≠ NP`.
-/
theorem negative_resolution_of_concrete_vp_ne_vnp {R : Type v}
    (M : ComplexityModel Input) (ops : SemiringOps R)
    (B : WitnessSimulationBridge Input M (ArithPoint R) (concreteAlgebraicModel ops))
    (hNe : ConcreteVP ops ≠ ConcreteVNP ops) : NegativeResolution M :=
  p_ne_np_of_vp_ne_vnp_and_witness_bridge M (concreteAlgebraicModel ops) B hNe

/--
End-to-end circuit lower-bound route to `P ≠ NP`:
Given a target integer polynomial family `f` (such as `HC_m`), a superpolynomial
gate lower bound (`SuperpolyGrowth` + `HasCircuitLowerBound`), and a
`CircuitLiftBridge` for an `NP` language `L` (such as `DirHAMCYCLE`), `L ∉ P`
follows via linear-size Boolean circuit arithmetization (`arithmetize_bool_circuit`),
yielding `P ≠ NP`.
-/
theorem negative_resolution_of_superpoly_circuit_lower_bound
    (M : ComplexityModel Input) (L : Language Input) (f : ArithFamily Int)
    (Lower : Nat → Nat → Prop) (m₀ : Nat)
    (hGrowth : SuperpolyGrowth Lower m₀)
    (hBound : HasCircuitLowerBound intSemiringOps f Lower m₀)
    (B : CircuitLiftBridge Input M L f) : NegativeResolution M := by
  apply negative_resolution_of_np_witness M L B.inNP
  intro hP
  exact not_isConcreteVP_of_lower_bound intSemiringOps f Lower m₀ hGrowth hBound
    (isConcreteVP_of_p_via_arithmetization M L f B hP)

end PNP
