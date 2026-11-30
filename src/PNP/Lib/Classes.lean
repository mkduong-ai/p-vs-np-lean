import PNP.Lib.Language

/-!
# Abstract P and NP classes

The current interface is intentionally weaker than a Turing-machine model.
It supports audited logical infrastructure while the canonical machine
semantics is developed in `PNP.PvsNP.Canonical`.
-/

namespace PNP

universe u

/--
The minimum interface required for the elementary P/NP arguments.

For the intended model, `deterministic L` means a deterministic machine decides
`L` in polynomial time; `verifiable L` means a polynomial-time verifier accepts
exactly the members of `L` using a polynomially bounded witness.
-/
structure ComplexityModel (Input : Type u) where
  deterministic : Language Input → Prop
  verifiable : Language Input → Prop
  deterministic_implies_verifiable : ∀ L, deterministic L → verifiable L

/-- Deterministic polynomial-time languages, relative to a model. -/
def P (M : ComplexityModel Input) : ComplexityClass Input :=
  fun L => M.deterministic L

/-- Polynomially verifiable languages, relative to a model. -/
def NP (M : ComplexityModel Input) : ComplexityClass Input :=
  fun L => M.verifiable L

/-- The standard inclusion, supplied by the concrete machine model. -/
theorem p_subset_np (M : ComplexityModel Input) : ClassSubset (P M) (NP M) := by
  intro L hL
  exact M.deterministic_implies_verifiable L hL

/-- A reverse inclusion is sufficient for equality. -/
theorem p_eq_np_of_np_subset_p (M : ComplexityModel Input)
    (h : ClassSubset (NP M) (P M)) : P M = NP M := by
  funext L
  apply propext
  constructor
  · intro hL
    exact p_subset_np M hL
  · intro hL
    exact h hL

/-- Given `P ⊆ NP`, equality is equivalent to the reverse inclusion. -/
theorem p_eq_np_iff_np_subset_p (M : ComplexityModel Input) :
    P M = NP M ↔ ClassSubset (NP M) (P M) := by
  constructor
  · intro h L hL
    rw [h]
    exact hL
  · exact p_eq_np_of_np_subset_p M

/-- One NP language outside P separates the two classes. -/
theorem p_ne_np_of_np_witness (M : ComplexityModel Input) (L : Language Input)
    (hNP : NP M L) (hNotP : ¬ P M L) : P M ≠ NP M := by
  intro hEq
  apply hNotP
  rw [hEq]
  exact hNP

end PNP
