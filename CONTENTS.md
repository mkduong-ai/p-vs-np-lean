# Contents

| File | Purpose | Imports `PvsNP`? |
| --- | --- | --- |
| `src/PNP/Lib/Language.lean` | Basic language-class vocabulary | No |
| `src/PNP/Lib/Classes.lean` | Abstract P/NP interface and elementary lemmas | No |
| `src/PNP/Lib/Reductions.lean` | Completeness infrastructure | No |
| `src/PNP/Lib/Algebraic/Valiant.lean` | Abstract VP/VNP boundary | No |
| `src/PNP/Lib/Audit/ExternalArtifacts.lean` | External-result metadata only | No |
| `src/PNP/PvsNP/Canonical/BooleanProblem.lean` | Boolean target propositions | Yes |
| `src/PNP/PvsNP/Routes/Completeness.lean` | NP-complete-language route | Yes |
| `src/PNP/PvsNP/Routes/LowerBound.lean` | NP witness route | Yes |
| `src/PNP/PvsNP/Routes/AlgebraicBoundary.lean` | Conditional algebraic route | Yes |
| `src/PNP/Statements.lean` | All current public proposition definitions | Yes |
| `src/PNP/Main.lean` | Proofs of all public propositions | Yes |
| `src/PNP.lean` | Aggregate build target | Yes |
| `Challenge.lean` | Untrusted statement-only mirror | N/A |
| `scripts/PrintAxioms.lean` | Public-theorem axiom report | N/A |
