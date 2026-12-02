import PNP.Statements

/-!
# Proofs of the public statements

The names in this module match `PNP.Statements`.  This separation keeps the
claimed interface easy to inspect and prevents later implementation detail from
obscuring what has actually been established.
-/

namespace PNP

universe u v

theorem pSubsetNP (M : ComplexityModel Input) : PSubsetNPStatement M :=
  p_subset_np M

theorem completeLanguageRoute (M : ComplexityModel Input)
    (R : ReductionModel Input M) (S : Language Input) :
    CompleteLanguageRouteStatement M R S := by
  intro hComplete hSP
  exact positive_resolution_of_complete_language_in_p M R S hComplete hSP

theorem witnessRoute (M : ComplexityModel Input) (L : Language Input) :
    WitnessRouteStatement M L := by
  intro hNP hNotP
  exact negative_resolution_of_np_witness M L hNP hNotP

theorem algebraicTransferRoute (M : ComplexityModel Input)
    (A : AlgebraicModel Family) : AlgebraicTransferRouteStatement M A := by
  intro T h
  exact negative_resolution_of_valiant_and_transfer M A T h

theorem concreteVPSubsetVNP {R : Type u} (ops : SemiringOps R) :
    ConcreteVPSubsetVNPStatement ops :=
  concrete_vp_subset_vnp ops

theorem concreteSuperpolySeparation {R : Type u} (ops : SemiringOps R)
    (f : ArithFamily R) (Lower : Nat → Nat → Prop) (m₀ : Nat) :
    ConcreteSuperpolySeparationStatement ops f Lower m₀ := by
  intro hVNP hGrowth hBound
  exact concrete_vp_ne_vnp_of_superpoly_vnp_witness ops f Lower m₀ hVNP hGrowth hBound

theorem boolCircuitArithmetization {V : Type u} (b : BoolExpr V) (s : Nat) :
    BoolCircuitArithmetizationStatement b s := by
  intro hBool
  exact arithmetize_bool_circuit hBool

theorem vpNeVNPWitnessBridgeRoute (M : ComplexityModel Input)
    (A : AlgebraicModel Family) : VPNeVNPWitnessBridgeRouteStatement M A := by
  intro B hNe
  exact negative_resolution_of_vp_ne_vnp_and_witness_bridge M A B hNe

theorem superpolyCircuitLiftRoute (M : ComplexityModel Input)
    (L : Language Input) (f : ArithFamily Int)
    (Lower : Nat → Nat → Prop) (m₀ : Nat) :
    SuperpolyCircuitLiftRouteStatement M L f Lower m₀ := by
  intro hGrowth hBound B
  exact negative_resolution_of_superpoly_circuit_lower_bound M L f Lower m₀ hGrowth hBound B

theorem canonicalPSubsetNP : CanonicalPSubsetNPStatement :=
  canonical_p_subset_np

theorem canonicalPSubsetPPoly : CanonicalPSubsetPPolyStatement :=
  canonical_p_subset_p_poly

theorem hcInConcreteVNP : HCInConcreteVNPStatement :=
  hc_in_concrete_vnp

theorem cookLevinCircuitSAT : CookLevinCircuitSATStatement :=
  cook_levin_circuit_sat

theorem timeHierarchyDiagonalization (f g : Nat → Nat) :
    TimeHierarchyDiagonalizationStatement f g :=
  time_hierarchy_diagonalization f g

theorem dtimeZeroStrictSubsetOne : DTIMEZeroStrictSubsetOneStatement :=
  dtime_zero_strict_subset_dtime_one

theorem positiveResolutionIffSatInP (S : Language BitString)
    (R : ReductionModel BitString canonicalModel) :
    PositiveResolutionIffSatInPStatement S R :=
  positive_resolution_iff_sat_in_p S R

theorem negativeResolutionIffDirectLowerBound :
    NegativeResolutionIffDirectLowerBoundStatement :=
  negative_resolution_iff_direct_lower_bound

theorem positiveIffNotNegative (M : ComplexityModel Input) :
    PositiveIffNotNegativeStatement M :=
  positive_iff_not_negative M

theorem satSolverRefutesDirectLowerBound (S : Language BitString)
    (R : ReductionModel BitString canonicalModel) :
    SatSolverRefutesDirectLowerBoundStatement S R :=
  sat_solver_refutes_direct_lower_bound S R

theorem satSolverRefutesAlgebraicLowerBound (S : Language BitString)
    (R : ReductionModel BitString canonicalModel)
    (L : Language BitString) (f : ArithFamily Int)
    (Lower : Nat → Nat → Prop) (m₀ : Nat) :
    SatSolverRefutesAlgebraicLowerBoundStatement S R L f Lower m₀ :=
  fun w hGrowth B => sat_solver_refutes_algebraic_lower_bound S R w L f Lower m₀ hGrowth B

end PNP
