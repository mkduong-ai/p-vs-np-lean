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
  status : ReviewStatus
  importedAsAxiom : Bool
  notes : String
  deriving Repr

/-- Metadata for the cited November 2026 VP--VNP artifact; not a theorem. -/
def anthropicVPVNP2026 : ExternalArtifact := {
  title := "VP ≠ VNP over every field"
  source := "https://github.com/anthropics/formal-math/tree/main/vp-vnp"
  status := .kernelChecked
  importedAsAxiom := false
  notes := "Requires a statement and mathematical audit; no Boolean transfer is claimed."
}

end PNP
