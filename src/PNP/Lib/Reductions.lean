import PNP.Lib.Classes

/-!
# Reductions and completeness

The field `pullbackP` is not an assumption about the real world: a concrete
Turing-machine implementation must prove it from encoding, polynomial-bound,
and machine-composition lemmas.  Keeping it explicit prevents a hidden
reduction theorem from entering a purported P-versus-NP proof.
-/

namespace PNP

universe u

/-- An abstract polynomial-time many-one reduction layer. -/
structure ReductionModel (Input : Type u) (M : ComplexityModel Input) where
  reduces : Language Input → Language Input → Prop
  pullbackP : ∀ L K, reduces L K → P M K → P M L

/-- A language to which every NP language reduces. -/
structure NPComplete (Input : Type u) (M : ComplexityModel Input)
    (R : ReductionModel Input M) (S : Language Input) : Prop where
  inNP : NP M S
  reduces_to : ∀ L, NP M L → R.reduces L S

/-- The general completeness route: any NP-complete P language collapses P and NP. -/
theorem p_eq_np_of_np_complete_in_p (M : ComplexityModel Input)
    (R : ReductionModel Input M) (S : Language Input) (hComplete : NPComplete Input M R S)
    (hSP : P M S) : P M = NP M := by
  apply p_eq_np_of_np_subset_p M
  intro L hL
  exact R.pullbackP L S (hComplete.reduces_to L hL) hSP

end PNP
