import PNP.Lib.Algebraic.Valiant
import PNP.Lib.Audit.ExternalArtifacts
import PNP.PvsNP.Canonical.BooleanProblem

/-!
# The VP--VNP boundary

This module makes the unproved Boolean-transfer step explicit.  It is the
correct location for an audited import of an arithmetic-circuit development,
should one later be translated into this project's exact definitions.
-/

namespace PNP

universe u v

/-- VP--VNP gives a Boolean separation only when a transfer theorem is supplied. -/
theorem negative_resolution_of_valiant_and_transfer (M : ComplexityModel Input)
    (A : AlgebraicModel Family) (T : ValiantToCookTransfer Input M Family A)
    (h : ValiantConjecture A) : NegativeResolution M :=
  T.separates_boolean h

end PNP
