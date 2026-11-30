/-!
# Basic language-class vocabulary

This module is deliberately independent of `PNP.PvsNP`.  It is a suitable home
for background definitions and facts that later proof routes may share.
-/

namespace PNP

universe u

/-- A decision language over an input type. -/
abbrev Language (Input : Type u) : Type u := Input → Prop

/-- A class of decision languages. -/
abbrev ComplexityClass (Input : Type u) : Type u := Language Input → Prop

/-- Inclusion between two language classes. -/
def ClassSubset {Input : Type u} (A B : ComplexityClass Input) : Prop :=
  ∀ ⦃L : Language Input⦄, A L → B L

end PNP
