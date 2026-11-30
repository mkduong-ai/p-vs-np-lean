import PNP.PvsNP.Routes.Completeness
import PNP.PvsNP.Routes.LowerBound
import PNP.PvsNP.Routes.AlgebraicBoundary

/-!
# Public theorem statements

This module is the stable, compact contract for the current development.  It
contains only proposition definitions; `PNP.Main` proves their counterparts.
The eventual exact Boolean P-versus-NP theorem will be added here only after a
concrete Turing-machine model has been audited.
-/

namespace PNP

universe u v

def PSubsetNPStatement (M : ComplexityModel Input) : Prop :=
  ClassSubset (P M) (NP M)

def CompleteLanguageRouteStatement (M : ComplexityModel Input)
    (R : ReductionModel Input M) (S : Language Input) : Prop :=
  NPComplete Input M R S → P M S → PositiveResolution M

def WitnessRouteStatement (M : ComplexityModel Input) (L : Language Input) : Prop :=
  NP M L → (¬ P M L) → NegativeResolution M

def AlgebraicTransferRouteStatement (M : ComplexityModel Input)
    (A : AlgebraicModel Family) : Prop :=
  ValiantToCookTransfer Input M Family A → ValiantConjecture A → NegativeResolution M

def ConcreteVPSubsetVNPStatement {R : Type u} (ops : SemiringOps R) : Prop :=
  ClassSubset (ConcreteVP ops) (ConcreteVNP ops)

def ConcreteSuperpolySeparationStatement {R : Type u} (ops : SemiringOps R)
    (f : ArithFamily R) (Lower : Nat → Nat → Prop) (m₀ : Nat) : Prop :=
  IsConcreteVNP ops f → SuperpolyGrowth Lower m₀ →
    HasCircuitLowerBound ops f Lower m₀ → ConcreteVP ops ≠ ConcreteVNP ops

def BoolCircuitArithmetizationStatement {V : Type u} (b : BoolExpr V) (s : Nat) : Prop :=
  BoolComputes b s →
    ArithComputes b.toPoly (2 + 5 * s) ∧
      ∀ x : V → Bool,
        b.toPoly.eval intSemiringOps (bitEnv x) = if b.eval x then 1 else 0

def VPNeVNPWitnessBridgeRouteStatement (M : ComplexityModel Input)
    (A : AlgebraicModel Family) : Prop :=
  WitnessSimulationBridge Input M Family A → A.vp ≠ A.vnp → NegativeResolution M

def SuperpolyCircuitLiftRouteStatement (M : ComplexityModel Input)
    (L : Language Input) (f : ArithFamily Int)
    (Lower : Nat → Nat → Prop) (m₀ : Nat) : Prop :=
  SuperpolyGrowth Lower m₀ →
    HasCircuitLowerBound intSemiringOps f Lower m₀ →
    CircuitLiftBridge Input M L f →
    NegativeResolution M

end PNP
