import PNP.PvsNP.Canonical.Verifiers
import PNP.PvsNP.Routes.LowerBound

/-!
# `P ≠ NP` Route A: Direct Witness Lower Bound

This module packages the direct `P ≠ NP` lower-bound route on `canonicalModel`:
exhibiting any `L : Language BitString` with `CanonicalNP L` and `¬ CanonicalP L`
proves `NegativeResolution canonicalModel`, and conversely
`NegativeResolution canonicalModel` implies the existence of such a witness `L`.
-/

namespace PNP

/-- Witness for the direct `P ≠ NP` route: a `CanonicalNP` language outside `CanonicalP`. -/
structure DirectLowerBoundWitness where
  lang : Language BitString
  inNP : CanonicalNP lang
  notInP : ¬ CanonicalP lang

/-- A `CanonicalNP` language outside `CanonicalP` proves `P ≠ NP`. -/
theorem negative_resolution_of_direct_lower_bound (w : DirectLowerBoundWitness) :
    NegativeResolution canonicalModel :=
  negative_resolution_of_np_witness canonicalModel w.lang w.inNP w.notInP

/-- Conversely, `P ≠ NP` implies some `CanonicalNP` language is not in `CanonicalP`. -/
theorem direct_lower_bound_of_negative_resolution
    (hNeg : NegativeResolution canonicalModel) :
    ∃ L : Language BitString, CanonicalNP L ∧ ¬ CanonicalP L := by
  apply Classical.byContradiction
  intro hNone
  have hSub : ClassSubset (NP canonicalModel) (P canonicalModel) := by
    intro L hNP
    apply Classical.byContradiction
    intro hNotP
    exact hNone ⟨L, hNP, hNotP⟩
  exact hNeg (p_eq_np_of_np_subset_p canonicalModel hSub)

/-- Equivalence: `P ≠ NP` iff there exists `L ∈ CanonicalNP` with `L ∉ CanonicalP`. -/
theorem negative_resolution_iff_direct_lower_bound :
    NegativeResolution canonicalModel ↔
      ∃ L : Language BitString, CanonicalNP L ∧ ¬ CanonicalP L :=
  ⟨direct_lower_bound_of_negative_resolution,
   fun ⟨L, hNP, hNotP⟩ => negative_resolution_of_direct_lower_bound ⟨L, hNP, hNotP⟩⟩

end PNP
