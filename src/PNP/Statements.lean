import PNP.PvsNP.Routes.Completeness
import PNP.PvsNP.Routes.LowerBound
import PNP.PvsNP.Routes.AlgebraicBoundary

/-!
# Public theorem statements

This module is the stable, compact contract for the current development.  It
contains only proposition definitions; `PNP.Main` proves their counterparts.
The eventual exact Boolean P-versus-NP theorem will be added here only after a
concrete Turing-machine model has been audited.
-/

namespace PNP

universe u v

def PSubsetNPStatement (M : ComplexityModel Input) : Prop :=
  ClassSubset (P M) (NP M)

def CompleteLanguageRouteStatement (M : ComplexityModel Input)
    (R : ReductionModel Input M) (S : Language Input) : Prop :=
  NPComplete Input M R S → P M S → PositiveResolution M

def WitnessRouteStatement (M : ComplexityModel Input) (L : Language Input) : Prop :=
  NP M L → (¬ P M L) → NegativeResolution M

def AlgebraicTransferRouteStatement (M : ComplexityModel Input)
    (A : AlgebraicModel Family) : Prop :=
  ValiantToCookTransfer Input M Family A → ValiantConjecture A → NegativeResolution M

end PNP
