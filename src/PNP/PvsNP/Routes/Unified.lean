import PNP.PvsNP.Routes.UpperBound.SatSolverRoute
import PNP.PvsNP.Routes.DirectLowerBound.CandidateRoute
import PNP.PvsNP.Routes.AlgebraicBoundary

/-!
# Unified Routes and Mutual-Implication Equivalences

This module connects all `P = NP` and `P ≠ NP` routes (`Completeness` /
`SatSolverRoute`, `DirectLowerBound`, and `AlgebraicBoundary`) so that:
1. `PositiveResolution M ↔ ¬ NegativeResolution M` and
   `NegativeResolution M ↔ ¬ PositiveResolution M`.
2. For any `NPComplete` language `S`:
   - `PositiveResolution M ↔ P M S` (`P = NP` iff `S ∈ P`),
   - `NegativeResolution M ↔ ¬ P M S` (`P ≠ NP` iff `S ∉ P`).
3. Proving any `P = NP` witness refutes every `P ≠ NP` witness (direct or
   algebraic), and proving any `P ≠ NP` witness refutes every `P = NP` witness.
-/

namespace PNP

universe u

/-- `P = NP` holds if and only if `P ≠ NP` does not hold. -/
theorem positive_iff_not_negative {Input : Type u} (M : ComplexityModel Input) :
    PositiveResolution M ↔ ¬ NegativeResolution M :=
  ⟨fun hPos hNeg => hNeg hPos,
   fun hNotNeg => Classical.byContradiction hNotNeg⟩

/-- `P ≠ NP` holds if and only if `P = NP` does not hold. -/
theorem negative_iff_not_positive {Input : Type u} (M : ComplexityModel Input) :
    NegativeResolution M ↔ ¬ PositiveResolution M :=
  Iff.rfl

/-- For any `NPComplete` language `S`, `P = NP` iff `S ∈ P`. -/
theorem np_complete_in_p_iff_positive {Input : Type u} (M : ComplexityModel Input)
    (R : ReductionModel Input M) (S : Language Input)
    (hComplete : NPComplete Input M R S) :
    P M S ↔ PositiveResolution M :=
  ⟨fun hP => positive_resolution_of_complete_language_in_p M R S hComplete hP,
   fun hPos => by rw [hPos]; exact hComplete.inNP⟩

/-- For any `NPComplete` language `S`, `P ≠ NP` iff `S ∉ P`. -/
theorem np_complete_not_in_p_iff_negative {Input : Type u} (M : ComplexityModel Input)
    (R : ReductionModel Input M) (S : Language Input)
    (hComplete : NPComplete Input M R S) :
    ¬ P M S ↔ NegativeResolution M := by
  rw [np_complete_in_p_iff_positive M R S hComplete]
  rfl

/-- Proving `P = NP` via `SatSolverWitness` refutes every direct lower-bound witness. -/
theorem sat_solver_refutes_direct_lower_bound (S : Language BitString)
    (R : ReductionModel BitString canonicalModel)
    (w : SatSolverWitness S R) :
    ¬ (∃ L : Language BitString, CanonicalNP L ∧ ¬ CanonicalP L) := by
  have hPos := positive_resolution_of_sat_solver S R w
  rw [← negative_resolution_iff_direct_lower_bound]
  exact (positive_iff_not_negative canonicalModel).mp hPos

/-- Proving `P = NP` via `SatSolverWitness` refutes the algebraic circuit-lift lower bound. -/
theorem sat_solver_refutes_algebraic_lower_bound (S : Language BitString)
    (R : ReductionModel BitString canonicalModel)
    (w : SatSolverWitness S R)
    (L : Language BitString) (f : ArithFamily Int)
    (Lower : Nat → Nat → Prop) (m₀ : Nat)
    (hGrowth : SuperpolyGrowth Lower m₀)
    (B : CircuitLiftBridge BitString canonicalModel L f) :
    ¬ HasCircuitLowerBound intSemiringOps f Lower m₀ := by
  intro hBound
  have hNeg := negative_resolution_of_superpoly_circuit_lower_bound
    canonicalModel L f Lower m₀ hGrowth hBound B
  exact hNeg (positive_resolution_of_sat_solver S R w)

/-- Proving `P ≠ NP` via a direct witness refutes `CanonicalP S` for any `NPComplete` `S`. -/
theorem direct_lower_bound_refutes_sat_solver (w : DirectLowerBoundWitness)
    (S : Language BitString) (R : ReductionModel BitString canonicalModel)
    (hComplete : NPComplete BitString canonicalModel R S) :
    ¬ CanonicalP S := by
  have hNeg := negative_resolution_of_direct_lower_bound w
  exact (np_complete_not_in_p_iff_negative canonicalModel R S hComplete).mpr hNeg

/-- Proving `P ≠ NP` via the algebraic circuit-lift route refutes `CanonicalP S` for any `NPComplete` `S`. -/
theorem algebraic_lower_bound_refutes_sat_solver
    (L : Language BitString) (f : ArithFamily Int)
    (Lower : Nat → Nat → Prop) (m₀ : Nat)
    (hGrowth : SuperpolyGrowth Lower m₀)
    (hBound : HasCircuitLowerBound intSemiringOps f Lower m₀)
    (B : CircuitLiftBridge BitString canonicalModel L f)
    (S : Language BitString) (R : ReductionModel BitString canonicalModel)
    (hComplete : NPComplete BitString canonicalModel R S) :
    ¬ CanonicalP S := by
  have hNeg := negative_resolution_of_superpoly_circuit_lower_bound
    canonicalModel L f Lower m₀ hGrowth hBound B
  exact (np_complete_not_in_p_iff_negative canonicalModel R S hComplete).mpr hNeg

end PNP
