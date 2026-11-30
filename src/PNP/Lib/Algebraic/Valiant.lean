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

/--
Any deduction from VP--VNP to Boolean P--NP must provide this bridge as a
separate theorem.  It is a named hypothesis, never an implicit conversion.
-/
structure ValiantToCookTransfer (Input : Type u) (M : ComplexityModel Input)
    (Family : Type v) (A : AlgebraicModel Family) : Prop where
  separates_boolean : ValiantConjecture A → P M ≠ NP M

end PNP
