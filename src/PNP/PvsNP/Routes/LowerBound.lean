import PNP.PvsNP.Canonical.BooleanProblem

/-!
# The witness/lower-bound route

An eventual lower-bound proof must instantiate this theorem with a fully
specified language and an exact machine lower bound.
-/

namespace PNP

universe u

/-- An NP witness outside P yields the negative resolution. -/
theorem negative_resolution_of_np_witness (M : ComplexityModel Input) (L : Language Input)
    (hNP : NP M L) (hNotP : ¬ P M L) : NegativeResolution M :=
  p_ne_np_of_np_witness M L hNP hNotP

end PNP
