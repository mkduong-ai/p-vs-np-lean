import PNP.Lib.Classes

/-!
# Abstract algebraic-complexity boundary

This file does not identify its `vp` and `vnp` fields with the textbook
definitions.  That task belongs to a separately audited arithmetic-circuit
instantiation.  The purpose here is to express, mechanically, which extra
theorem would be needed to reach the Boolean P-versus-NP problem.
-/

namespace PNP

universe u v

/-- A family-level algebraic-complexity model. -/
structure AlgebraicModel (Family : Type v) where
  vp : ComplexityClass Family
  vnp : ComplexityClass Family
  vp_subset_vnp : ClassSubset vp vnp

/-- Proper inclusion of two language or polynomial-family classes. -/
def ProperSubset {X : Type u} (A B : ComplexityClass X) : Prop :=
  ClassSubset A B ∧ ¬ ClassSubset B A

/-- Valiant's conjecture in a supplied algebraic model. -/
def ValiantConjecture (A : AlgebraicModel Family) : Prop :=
  ProperSubset A.vp A.vnp

/-- Proper VP--VNP separation implies class inequivalence. -/
theorem vp_ne_vnp_of_valiant (A : AlgebraicModel Family)
    (h : ValiantConjecture A) : A.vp ≠ A.vnp := by
  intro hEq
  apply h.2
  intro f hfvnp
  rw [hEq]
  exact hfvnp

/-- Because `VP ⊆ VNP` holds in every `AlgebraicModel`, `VP ≠ VNP` implies proper inclusion. -/
theorem valiant_of_vp_ne_vnp (A : AlgebraicModel Family)
    (hNe : A.vp ≠ A.vnp) : ValiantConjecture A := by
  refine ⟨A.vp_subset_vnp, ?_⟩
  intro hSub
  apply hNe
  funext f
  apply propext
  constructor
  · intro hvp
    exact A.vp_subset_vnp hvp
  · intro hvnp
    exact hSub hvnp

/-- `ValiantConjecture` (`VP ⊂ VNP`) is equivalent to `VP ≠ VNP`. -/
theorem valiant_iff_vp_ne_vnp (A : AlgebraicModel Family) :
    ValiantConjecture A ↔ A.vp ≠ A.vnp :=
  ⟨vp_ne_vnp_of_valiant A, valiant_of_vp_ne_vnp A⟩

/-- Any explicit family in `VNP \ VP` establishes `ValiantConjecture` (`VP ⊂ VNP`). -/
theorem valiant_of_vnp_witness (A : AlgebraicModel Family) (f : Language Family)
    (hVNP : A.vnp f) (hNotVP : ¬ A.vp f) : ValiantConjecture A := by
  refine ⟨A.vp_subset_vnp, ?_⟩
  intro hSub
  exact hNotVP (hSub hVNP)

/-- Any explicit family in `VNP \ VP` separates `VP` from `VNP`. -/
theorem vp_ne_vnp_of_vnp_witness (A : AlgebraicModel Family) (f : Language Family)
    (hVNP : A.vnp f) (hNotVP : ¬ A.vp f) : A.vp ≠ A.vnp :=
  vp_ne_vnp_of_valiant A (valiant_of_vnp_witness A f hVNP hNotVP)

/--
Any deduction from VP--VNP to Boolean P--NP must provide this bridge as a
separate theorem.  It is a named hypothesis, never an implicit conversion.
-/
structure ValiantToCookTransfer (Input : Type u) (M : ComplexityModel Input)
    (Family : Type v) (A : AlgebraicModel Family) : Prop where
  separates_boolean : ValiantConjecture A → P M ≠ NP M

/--
Factored algebraic-to-Boolean simulation bridge.

Instead of treating `VP ≠ VNP → P ≠ NP` as an opaque implication, this structure
splits the transfer into a family-to-language map `decisionOf` satisfying:
1. every `VNP` family maps to a language in `NP`; and
2. if that decision language lies in `P`, then the `VNP` family lies in `VP`.

Under `P = NP`, every `VNP` family would collapse into `VP`, contradicting `VP ≠ VNP`.
-/
structure WitnessSimulationBridge (Input : Type u) (M : ComplexityModel Input)
    (Family : Type v) (A : AlgebraicModel Family) where
  decisionOf : Language Family → Language Input
  vnp_to_np : ∀ f, A.vnp f → NP M (decisionOf f)
  p_to_vp : ∀ f, A.vnp f → P M (decisionOf f) → A.vp f

/-- Constructively derives `ValiantToCookTransfer` from a `WitnessSimulationBridge`. -/
theorem valiant_transfer_of_witness_bridge (M : ComplexityModel Input)
    (A : AlgebraicModel Family) (B : WitnessSimulationBridge Input M Family A) :
    ValiantToCookTransfer Input M Family A := by
  refine ⟨?_⟩
  intro hValiant hPEqNP
  apply vp_ne_vnp_of_valiant A hValiant
  funext f
  apply propext
  constructor
  · intro hvp
    exact A.vp_subset_vnp hvp
  · intro hvnp
    apply B.p_to_vp f hvnp
    rw [hPEqNP]
    exact B.vnp_to_np f hvnp

/-- Assuming `VP ≠ VNP` and a `WitnessSimulationBridge`, `P ≠ NP` follows constructively. -/
theorem p_ne_np_of_vp_ne_vnp_and_witness_bridge (M : ComplexityModel Input)
    (A : AlgebraicModel Family) (B : WitnessSimulationBridge Input M Family A)
    (hNe : A.vp ≠ A.vnp) : P M ≠ NP M :=
  (valiant_transfer_of_witness_bridge M A B).separates_boolean
    (valiant_of_vp_ne_vnp A hNe)

end PNP
