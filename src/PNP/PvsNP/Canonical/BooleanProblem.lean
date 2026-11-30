import PNP.Lib.Classes

/-!
# Canonical Boolean target

This is the stable target vocabulary for the new development.  The next step
is to instantiate `ComplexityModel` with encodings and polynomial-time Turing
machines, rather than treating the current abstract interface as that proof.
-/

namespace PNP

universe u

/-- The positive resolution target for a concrete Boolean complexity model. -/
def PositiveResolution (M : ComplexityModel Input) : Prop := P M = NP M

/-- The negative resolution target for a concrete Boolean complexity model. -/
def NegativeResolution (M : ComplexityModel Input) : Prop := P M ≠ NP M

/-- A small test model used only to test generic infrastructure. -/
def allEasyModel (Input : Type u) : ComplexityModel Input where
  deterministic := fun _ => True
  verifiable := fun _ => True
  deterministic_implies_verifiable := by
    intro _ _
    trivial

/-- The abstract interface does not bake in a negative answer. -/
example (Input : Type u) : PositiveResolution (allEasyModel Input) := by
  apply p_eq_np_of_np_subset_p
  intro L hL
  trivial

end PNP
