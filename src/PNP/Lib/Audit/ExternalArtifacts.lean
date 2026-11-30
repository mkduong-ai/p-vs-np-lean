/-!
# External-result audit metadata

Values in this module are bibliographic metadata only.  They are deliberately
not axioms, hypotheses, or imported theorems.
-/

namespace PNP

/-- Review state of a cited external artifact. -/
inductive ReviewStatus where
  | proposed
  | kernelChecked
  | independentlyReplayed
  | mathematicallyReviewed
  deriving Repr, DecidableEq

/-- A version-pinned artifact that may be investigated by the project. -/
structure ExternalArtifact where
  title : String
  source : String
  commit : String
  license : String
  status : ReviewStatus
  importedAsAxiom : Bool
  notes : String
  deriving Repr

/-- Metadata for Anthropic's November 2026 `vp-vnp` Lean 4 artifact; not an axiom. -/
def anthropicVPVNP2026 : ExternalArtifact := {
  title := "VP ≠ VNP over every field"
  source := "https://github.com/anthropics/formal-math/tree/main/vp-vnp"
  commit := "db8472ee0fe3ebea21765160a6e3a04f5eaba4c5"
  license := "Apache-2.0"
  status := .kernelChecked
  importedAsAxiom := false
  notes := "Proves m^(c (log₂ m)^(1/3)) circuit and border lower bounds for HC_m over all fields and Perm_m away from char 2; circuit definitions and VP ⊆ VNP / lower-bound-to-separation lemmas adapted in ArithmeticCircuits.lean."
}

/-- Metadata for OpenAI's November 2026 `VP and VNP are different` Lean 4 artifact; not an axiom. -/
def openaiVPVNP2026 : ExternalArtifact := {
  title := "VP and VNP are different"
  source := "https://github.com/openai/math/blob/main/lean/OAI/Computability/VPVNP/ClassSeparation.lean"
  commit := "3344da59991ed94f9ba711217b29c1d760badfa6"
  license := "Repository terms (openai/math)"
  status := .kernelChecked
  importedAsAxiom := false
  notes := "Proves exact VP ≠ VNP over every field (`Standalone.vp_ne_vnp`) and border lower bounds exp(Ω((log n)^(5/4))); `PolynomiallyBounded` convention recorded in ArithmeticCircuits.lean."
}

end PNP
