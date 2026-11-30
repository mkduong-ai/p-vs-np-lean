import PNP.Lib.Reductions
import PNP.PvsNP.Canonical.BooleanProblem

/-!
# The completeness route

When an actual SAT syntax, evaluator, machine model, and Cook--Levin theorem
are formalized, this module is where their instantiation of the generic theorem
will live.  No SAT algorithm is claimed here.
-/

namespace PNP

universe u

/-- A designated NP-complete language in P yields the positive resolution. -/
theorem positive_resolution_of_complete_language_in_p (M : ComplexityModel Input)
    (R : ReductionModel Input M) (S : Language Input) (hComplete : NPComplete Input M R S)
    (hSP : P M S) : PositiveResolution M :=
  p_eq_np_of_np_complete_in_p M R S hComplete hSP

end PNP
