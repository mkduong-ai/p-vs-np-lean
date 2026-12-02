import PNP.PvsNP.Canonical.Verifiers
import PNP.PvsNP.Routes.Completeness

/-!
# `P = NP` Route via a Polynomial-Time SAT / NP-Complete Solver

This module packages the `P = NP` upper-bound route on `canonicalModel`:
a deterministic `TM` solving an `NPComplete` language `S` in polynomial time
(`CanonicalP S`) yields `PositiveResolution canonicalModel`, and conversely
`PositiveResolution canonicalModel` implies `CanonicalP S` for every
`CanonicalNP` (in particular, `NPComplete`) language `S`.
-/

namespace PNP

/-- Witness for the `P = NP` route on `canonicalModel`: an `NPComplete` language in `CanonicalP`. -/
structure SatSolverWitness (S : Language BitString)
    (R : ReductionModel BitString canonicalModel) where
  complete : NPComplete BitString canonicalModel R S
  inP : CanonicalP S

/-- A polynomial-time solver for an `NPComplete` language proves `P = NP`. -/
theorem positive_resolution_of_sat_solver (S : Language BitString)
    (R : ReductionModel BitString canonicalModel)
    (w : SatSolverWitness S R) :
    PositiveResolution canonicalModel :=
  positive_resolution_of_complete_language_in_p canonicalModel R S w.complete w.inP

/-- Conversely, `P = NP` implies every `NPComplete` language is in `CanonicalP`. -/
theorem sat_solver_of_positive_resolution (S : Language BitString)
    (R : ReductionModel BitString canonicalModel)
    (hComplete : NPComplete BitString canonicalModel R S)
    (hPos : PositiveResolution canonicalModel) :
    CanonicalP S := by
  change P canonicalModel S
  rw [hPos]
  exact hComplete.inNP

/-- Equivalence: `P = NP` iff an `NPComplete` language `S` is in `CanonicalP`. -/
theorem positive_resolution_iff_sat_in_p (S : Language BitString)
    (R : ReductionModel BitString canonicalModel)
    (hComplete : NPComplete BitString canonicalModel R S) :
    PositiveResolution canonicalModel ↔ CanonicalP S :=
  ⟨sat_solver_of_positive_resolution S R hComplete,
   fun hP => positive_resolution_of_sat_solver S R ⟨hComplete, hP⟩⟩

end PNP
