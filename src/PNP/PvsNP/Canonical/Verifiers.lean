import PNP.Lib.Classes
import PNP.PvsNP.Canonical.Machines

/-!
# Canonical polynomial-time verifiers, `CanonicalNP`, and `canonicalModel`

This module defines `CanonicalNP` using polynomially bounded witnesses on the
read-only witness tape of `TM`, proves `canonical_p_subset_np`, and instantiates
`canonicalModel : ComplexityModel BitString`.
-/

namespace PNP

/-- Canonical nondeterministic polynomial time `NP` over `BitString`. -/
def CanonicalNP (L : Language BitString) : Prop :=
  ∃ V : TM, ∃ c p : Nat, ∀ x : BitString,
    L x ↔ ∃ w : BitString, w.length ≤ x.length ^ p + p ∧
      V.acceptsIn x w (x.length ^ c + c) = true

/-- Wrap a deterministic `TM` so it ignores the witness tape (always reads `none`). -/
def TM.ignoreWitness (M : TM) : TM where
  extraStates := M.extraStates
  accept := M.accept
  step q c1 c2 _c3 := M.step q c1 c2 none

private theorem run_ignoreWitness (M : TM) (x w : BitString) (t : Nat) :
    M.ignoreWitness.run w (M.ignoreWitness.initConfig x) t =
      { state := (M.run [] (M.initConfig x) t).state
        head1 := (M.run [] (M.initConfig x) t).head1
        head2 := (M.run [] (M.initConfig x) t).head2
        head3 := (M.run [] (M.initConfig x) t).head3
        tape1 := (M.run [] (M.initConfig x) t).tape1
        tape2 := (M.run [] (M.initConfig x) t).tape2 } := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [TM.run, TM.stepConfig] at ih ⊢
    rw [ih]
    rfl

/-- Every `CanonicalP` language is in `CanonicalNP`. -/
theorem canonical_p_subset_np :
    ∀ L : Language BitString, CanonicalP L → CanonicalNP L := by
  rintro L ⟨M, c, hM⟩
  refine ⟨M.ignoreWitness, c, 0, fun x => ?_⟩
  have hIgn : ∀ w t, M.ignoreWitness.acceptsIn x w t = M.acceptsIn x [] t := by
    intro w t
    simp only [TM.acceptsIn, run_ignoreWitness]
    rfl
  constructor
  · intro hL
    refine ⟨[], by simp, ?_⟩
    rw [hIgn [] (x.length ^ c + c)]
    exact (hM x).mp hL
  · rintro ⟨w, _, hw⟩
    rw [hIgn w (x.length ^ c + c)] at hw
    exact (hM x).mpr hw

/-- Canonical concrete `ComplexityModel` over `BitString`. -/
def canonicalModel : ComplexityModel BitString where
  deterministic := CanonicalP
  verifiable := CanonicalNP
  deterministic_implies_verifiable := canonical_p_subset_np

end PNP
