import PNP.PvsNP.Routes.Completeness
import PNP.PvsNP.Routes.LowerBound
import PNP.PvsNP.Routes.AlgebraicBoundary
import PNP.Lib.Algebraic.HamiltonianCycle
import PNP.PvsNP.Canonical.CookLevin
import PNP.PvsNP.Canonical.Encodings
import PNP.PvsNP.Canonical.TimeHierarchy
import PNP.PvsNP.Routes.Unified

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

def CanonicalPSubsetNPStatement : Prop :=
  ∀ L : Language BitString, CanonicalP L → CanonicalNP L

def CanonicalPSubsetPPolyStatement : Prop :=
  ∀ L : Language BitString, CanonicalP L →
    ∃ C : Nat, ∀ n : Nat, ∃ b : BoolExpr (Fin n),
      BoolComputes b (n ^ C + C) ∧
      ∀ x : Fin n → Bool, b.eval x = true ↔ L (List.ofFn x)

def HCInConcreteVNPStatement : Prop :=
  IsConcreteVNP intSemiringOps hcFamily

def CookLevinCircuitSATStatement : Prop :=
  ∀ L : Language BitString, CanonicalNP L →
    ∃ C : Nat, ∃ f : BitString → CircuitSATInstance,
      (∀ x : BitString, BoolComputes (f x).2 (x.length ^ C + C)) ∧
      (∀ x : BitString, L x ↔ CircuitSAT (f x))

def TimeHierarchyDiagonalizationStatement (f g : Nat → Nat) : Prop :=
  ClockedUniversalSimulator f g →
    ∃ L : Language BitString, DTIME g L ∧ ¬ DTIME f L

def DTIMEZeroStrictSubsetOneStatement : Prop :=
  ∃ L : Language BitString, DTIME (fun _ => 1) L ∧ ¬ DTIME (fun _ => 0) L

def PositiveResolutionIffSatInPStatement (S : Language BitString)
    (R : ReductionModel BitString canonicalModel) : Prop :=
  NPComplete BitString canonicalModel R S →
    (PositiveResolution canonicalModel ↔ CanonicalP S)

def NegativeResolutionIffDirectLowerBoundStatement : Prop :=
  NegativeResolution canonicalModel ↔
    ∃ L : Language BitString, CanonicalNP L ∧ ¬ CanonicalP L

def PositiveIffNotNegativeStatement (M : ComplexityModel Input) : Prop :=
  PositiveResolution M ↔ ¬ NegativeResolution M

def SatSolverRefutesDirectLowerBoundStatement (S : Language BitString)
    (R : ReductionModel BitString canonicalModel) : Prop :=
  SatSolverWitness S R → ¬ (∃ L : Language BitString, CanonicalNP L ∧ ¬ CanonicalP L)

def SatSolverRefutesAlgebraicLowerBoundStatement (S : Language BitString)
    (R : ReductionModel BitString canonicalModel)
    (L : Language BitString) (f : ArithFamily Int)
    (Lower : Nat → Nat → Prop) (m₀ : Nat) : Prop :=
  SatSolverWitness S R → SuperpolyGrowth Lower m₀ →
    CircuitLiftBridge BitString canonicalModel L f →
    ¬ HasCircuitLowerBound intSemiringOps f Lower m₀

end PNP
