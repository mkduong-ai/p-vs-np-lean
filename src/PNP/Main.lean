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

end PNP
