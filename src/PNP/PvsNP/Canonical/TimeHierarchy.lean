import PNP.PvsNP.Canonical.Verifiers

/-!
# Time Hierarchy and Diagonalization for Canonical `TM`

This module defines deterministic time `DTIME f` over `TM` and proves:
1. `time_hierarchy_diagonalization`: given a `ClockedUniversalSimulator f g`
   (a universal `TM` that simulates any `TM` `M` for `f |x|` steps and negates
   its output within `g |x|` steps on padded encodings of `M`), there exists a
   language `L` in `DTIME g` that is not in `DTIME f`.
2. `dtime_zero_strict_subset_dtime_one`: an unconditional concrete separation
   on `TM` showing `DTIME (fun _ => 0) ⊊ DTIME (fun _ => 1)`.
-/

namespace PNP

/-- Deterministic time `DTIME f` over the canonical 3-tape `TM` model. -/
def DTIME (f : Nat → Nat) (L : Language BitString) : Prop :=
  ∃ M : TM, ∀ x : BitString, L x ↔ M.acceptsIn x [] (f x.length) = true

/--
A clocked universal simulator witnessing that `g` is large enough to simulate
and diagonalize over `f`-time `TM`s on sufficiently padded encodings.
-/
structure ClockedUniversalSimulator (f g : Nat → Nat) where
  univ : TM
  encode : TM → BitString
  n0 : TM → Nat
  diag_spec : ∀ M : TM, ∀ pad : BitString, pad.length ≥ n0 M →
    let x := encode M ++ pad
    univ.acceptsIn x [] (g x.length) = !(M.acceptsIn x [] (f x.length))

/--
**Time Hierarchy Diagonalization Theorem**:
Whenever `g` admits a `ClockedUniversalSimulator` over `f`-time `TM`s, there
exists a language `L ∈ DTIME g \ DTIME f`.
-/
theorem time_hierarchy_diagonalization (f g : Nat → Nat)
    (sim : ClockedUniversalSimulator f g) :
    ∃ L : Language BitString, DTIME g L ∧ ¬ DTIME f L := by
  let L : Language BitString := fun x => sim.univ.acceptsIn x [] (g x.length) = true
  refine ⟨L, ⟨sim.univ, fun _ => Iff.rfl⟩, ?_⟩
  rintro ⟨M, hM⟩
  let x : BitString := sim.encode M ++ List.replicate (sim.n0 M) false
  have hpad : (List.replicate (sim.n0 M) false).length ≥ sim.n0 M := by simp
  have hdiag := sim.diag_spec M (List.replicate (sim.n0 M) false) hpad
  have hLx := hM x
  dsimp only [L] at hLx
  rw [hdiag] at hLx
  dsimp only [x] at hLx
  cases h : M.acceptsIn (sim.encode M ++ List.replicate (sim.n0 M) false) []
      (f (sim.encode M ++ List.replicate (sim.n0 M) false).length) <;>
    simp_all

/-- A concrete 2-state `TM` that accepts iff the first input bit is `true`. -/
def firstBitTM : TM where
  extraStates := 1
  accept q := q.val == 1
  step _ c1 _ _ :=
    match c1 with
    | some true => (⟨1, by omega⟩, c1, false, none, false, false)
    | _ => (⟨0, by omega⟩, c1, false, none, false, false)

theorem firstBitTM_acceptsIn_one (x : BitString) :
    firstBitTM.acceptsIn x [] 1 = true ↔ x.head? = some true := by
  simp only [TM.acceptsIn, TM.run, TM.stepConfig, TM.initConfig, firstBitTM]
  cases x with
  | nil => simp
  | cons b bs =>
    cases b <;> simp

/--
**Unconditional Concrete `DTIME` Separation on `TM`**:
`DTIME (fun _ => 0) ⊊ DTIME (fun _ => 1)`.
-/
theorem dtime_zero_strict_subset_dtime_one :
    ∃ L : Language BitString, DTIME (fun _ => 1) L ∧ ¬ DTIME (fun _ => 0) L := by
  let L : Language BitString := fun x => x.head? = some true
  refine ⟨L, ⟨firstBitTM, fun x => (firstBitTM_acceptsIn_one x).symm⟩, ?_⟩
  rintro ⟨M, hM⟩
  have h0 := (hM []).mp
  have h1 := (hM [true]).mp
  have hnil : ¬ L [] := by simp [L]
  have htrue : L [true] := by simp [L]
  have hacc0 : M.acceptsIn [] [] 0 = M.acceptsIn [true] [] 0 := rfl
  have h_true : M.acceptsIn [true] [] 0 = true := h1 htrue
  rw [← hacc0] at h_true
  exact hnil ((hM []).mpr h_true)

end PNP
