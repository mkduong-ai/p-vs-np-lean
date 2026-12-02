import PNP.Lib.Language

/-!
# Canonical deterministic Turing machines and `CanonicalP`

This module defines binary strings (`BitString := List Bool`), deterministic
Turing machines (`TM`) with two read/write right-infinite tapes (input/work and
auxiliary work) plus a read-only witness tape, bounded-time execution
(`TM.run`, `TM.acceptsIn`), and `CanonicalP`.
-/

namespace PNP

/-- Canonical binary string input type. -/
abbrev BitString := List Bool

/-- Tape cell alphabet: `none` is blank, `some b` is bit `b`. -/
abbrev Cell := Option Bool

/--
Deterministic Turing machine over `{blank, false, true}`.
Tape 1 initially holds the input `x`, tape 2 is a blank work tape, and tape 3
is a read-only witness tape holding `w` (empty for deterministic `P` machines).
-/
structure TM where
  extraStates : Nat
  accept : Fin (extraStates + 1) → Bool
  step : Fin (extraStates + 1) → Cell → Cell → Cell →
    Fin (extraStates + 1) × Cell × Bool × Cell × Bool × Bool

/-- Instantaneous configuration of `M`. -/
structure TMConfig (M : TM) where
  state : Fin (M.extraStates + 1)
  head1 : Nat
  head2 : Nat
  head3 : Nat
  tape1 : Nat → Cell
  tape2 : Nat → Cell

namespace TM

/-- Single deterministic transition step given read-only witness `w`. -/
def stepConfig (M : TM) (w : BitString) (c : TMConfig M) : TMConfig M :=
  let (q', w1, d1, w2, d2, d3) :=
    M.step c.state (c.tape1 c.head1) (c.tape2 c.head2) w[c.head3]?
  { state := q'
    head1 := if d1 then c.head1 + 1 else c.head1 - 1
    head2 := if d2 then c.head2 + 1 else c.head2 - 1
    head3 := if d3 then c.head3 + 1 else c.head3 - 1
    tape1 := fun i => if i = c.head1 then w1 else c.tape1 i
    tape2 := fun i => if i = c.head2 then w2 else c.tape2 i }

/-- Run `M` for `t` steps starting from `c` with witness `w`. -/
def run (M : TM) (w : BitString) (c : TMConfig M) : Nat → TMConfig M
  | 0 => c
  | t + 1 => M.stepConfig w (M.run w c t)

/-- Initial configuration with `x` on tape 1 and blank tape 2. -/
def initConfig (M : TM) (x : BitString) : TMConfig M where
  state := 0
  head1 := 0
  head2 := 0
  head3 := 0
  tape1 := fun i => x[i]?
  tape2 := fun _ => none

/-- Whether `M` is in an accepting state after `t` steps on `(x, w)`. -/
def acceptsIn (M : TM) (x w : BitString) (t : Nat) : Bool :=
  M.accept (M.run w (M.initConfig x) t).state

theorem head1_le_steps (M : TM) (x w : BitString) (t : Nat) :
    (M.run w (M.initConfig x) t).head1 ≤ t := by
  induction t with
  | zero => simp [run, initConfig]
  | succ t ih =>
    simp only [run, stepConfig]
    split <;> omega

theorem head2_le_steps (M : TM) (x w : BitString) (t : Nat) :
    (M.run w (M.initConfig x) t).head2 ≤ t := by
  induction t with
  | zero => simp [run, initConfig]
  | succ t ih =>
    simp only [run, stepConfig]
    split <;> omega

theorem head3_le_steps (M : TM) (x w : BitString) (t : Nat) :
    (M.run w (M.initConfig x) t).head3 ≤ t := by
  induction t with
  | zero => simp [run, initConfig]
  | succ t ih =>
    simp only [run, stepConfig]
    split <;> omega

theorem tape1_eq_outside (M : TM) (x w : BitString) (t i : Nat) (hi : t ≤ i) :
    (M.run w (M.initConfig x) t).tape1 i = x[i]? := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hhead := head1_le_steps M x w t
    have hne : i ≠ (M.run w (M.initConfig x) t).head1 := by omega
    simp only [run, stepConfig, hne, ↓reduceIte]
    exact ih (by omega)

theorem tape2_eq_outside (M : TM) (x w : BitString) (t i : Nat) (hi : t ≤ i) :
    (M.run w (M.initConfig x) t).tape2 i = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hhead := head2_le_steps M x w t
    have hne : i ≠ (M.run w (M.initConfig x) t).head2 := by omega
    simp only [run, stepConfig, hne, ↓reduceIte]
    exact ih (by omega)

end TM

/-- Canonical deterministic polynomial time `P` over `BitString`. -/
def CanonicalP (L : Language BitString) : Prop :=
  ∃ M : TM, ∃ c : Nat, ∀ x : BitString,
    L x ↔ M.acceptsIn x [] (x.length ^ c + c) = true

end PNP
