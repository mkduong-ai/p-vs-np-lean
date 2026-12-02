import PNP.PvsNP.Canonical.CookLevin

/-!
# Binary Encodings for Straight-Line Boolean Circuits (`FlatCircuitSAT`)

This module defines a prefix-free binary encoding of straight-line Boolean
circuits (`FlatCircuit`) into `BitString`, proves exact roundtrip decoding
(`decode_encodeFlatCircuit`), and defines the encoded satisfiability language
`FlatCircuitSAT : Language BitString`.
-/

namespace PNP

/-- A gate in a straight-line Boolean circuit over `m` input variables. -/
inductive FlatGate where
  | var : Nat → FlatGate
  | const : Bool → FlatGate
  | not : Nat → FlatGate
  | and : Nat → Nat → FlatGate
  | or : Nat → Nat → FlatGate
  deriving DecidableEq, Repr

/-- A straight-line Boolean circuit: `numVars` free inputs and a list of gates. -/
structure FlatCircuit where
  numVars : Nat
  gates : List FlatGate
  deriving DecidableEq, Repr

/-- Evaluate a single `FlatGate` given input assignment `env` and prior gate values `vals`. -/
def FlatGate.eval (env : Nat → Bool) (vals : Array Bool) : FlatGate → Bool
  | .var v => env v
  | .const b => b
  | .not i => !(vals.getD i false)
  | .and i j => vals.getD i false && vals.getD j false
  | .or i j => vals.getD i false || vals.getD j false

/-- Evaluate all gates of a `FlatCircuit` sequentially and return the final gate's value. -/
def FlatCircuit.eval (c : FlatCircuit) (env : Nat → Bool) : Bool :=
  let vals := c.gates.foldl (fun acc g => acc.push (g.eval env acc)) #[]
  if vals.isEmpty then false else vals.getD (vals.size - 1) false

/-- A `FlatCircuit` is satisfiable if some assignment to its `numVars` inputs evaluates to `true`. -/
def FlatCircuit.Satisfiable (c : FlatCircuit) : Prop :=
  ∃ w : BitString, w.length = c.numVars ∧
    c.eval (fun i => w.getD i false) = true

/-- Prefix-free Elias-gamma-style binary encoding of `Nat` (`0 ↦ [false]`, `n+1` with unary prefix + binary). -/
def encodeNat (n : Nat) : BitString :=
  -- Unary length-prefixed: `n` `true`s followed by `false` (simple, total, prefix-free).
  List.replicate n true ++ [false]

/-- Decode a unary-encoded `Nat` from the prefix of a `BitString`. -/
def decodeNat : BitString → Option (Nat × BitString)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match decodeNat rest with
    | none => none
    | some (k, tail) => some (k + 1, tail)

theorem decodeNat_encodeNat (n : Nat) (rest : BitString) :
    decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [encodeNat, decodeNat]
  | succ n ih =>
    simp only [encodeNat, List.replicate_succ, List.cons_append, decodeNat]
    simp only [encodeNat] at ih
    rw [ih]

/-- Encode a `FlatGate` as a prefix-free `BitString`. -/
def encodeFlatGate : FlatGate → BitString
  | .var v => [false, false, false] ++ encodeNat v
  | .const b => [false, false, true, b]
  | .not i => [false, true, false] ++ encodeNat i
  | .and i j => [false, true, true] ++ encodeNat i ++ encodeNat j
  | .or i j => [true, false, false] ++ encodeNat i ++ encodeNat j

/-- Decode a `FlatGate` from the prefix of a `BitString`. -/
def decodeFlatGate : BitString → Option (FlatGate × BitString)
  | false :: false :: false :: rest =>
    (decodeNat rest).map fun (v, t) => (.var v, t)
  | false :: false :: true :: b :: rest =>
    some (.const b, rest)
  | false :: true :: false :: rest =>
    (decodeNat rest).map fun (i, t) => (.not i, t)
  | false :: true :: true :: rest =>
    match decodeNat rest with
    | none => none
    | some (i, t1) => (decodeNat t1).map fun (j, t2) => (.and i j, t2)
  | true :: false :: false :: rest =>
    match decodeNat rest with
    | none => none
    | some (i, t1) => (decodeNat t1).map fun (j, t2) => (.or i j, t2)
  | _ => none

theorem decodeFlatGate_encodeFlatGate (g : FlatGate) (rest : BitString) :
    decodeFlatGate (encodeFlatGate g ++ rest) = some (g, rest) := by
  cases g with
  | var v =>
    simp [encodeFlatGate, decodeFlatGate, decodeNat_encodeNat]
  | const b =>
    simp [encodeFlatGate, decodeFlatGate]
  | not i =>
    simp [encodeFlatGate, decodeFlatGate, decodeNat_encodeNat]
  | and i j =>
    simp [encodeFlatGate, List.append_assoc, decodeFlatGate, decodeNat_encodeNat]
  | or i j =>
    simp [encodeFlatGate, List.append_assoc, decodeFlatGate, decodeNat_encodeNat]

/-- Encode a list of `FlatGate`s with an explicit length prefix. -/
def encodeFlatGateList (gs : List FlatGate) : BitString :=
  encodeNat gs.length ++ gs.flatMap encodeFlatGate

private def decodeFlatGateListN : Nat → BitString → Option (List FlatGate × BitString)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match decodeFlatGate bs with
    | none => none
    | some (g, t1) =>
      match decodeFlatGateListN n t1 with
      | none => none
      | some (gs, t2) => some (g :: gs, t2)

private theorem decodeFlatGateListN_encode (gs : List FlatGate) (rest : BitString) :
    decodeFlatGateListN gs.length (gs.flatMap encodeFlatGate ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => simp [decodeFlatGateListN]
  | cons g gs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeFlatGateListN,
      decodeFlatGate_encodeFlatGate, ih]

/-- Encode a `FlatCircuit` as a `BitString`. -/
def encodeFlatCircuit (c : FlatCircuit) : BitString :=
  encodeNat c.numVars ++ encodeFlatGateList c.gates

/-- Decode a `FlatCircuit` from an exact `BitString`. -/
def decodeFlatCircuit (bs : BitString) : Option FlatCircuit :=
  match decodeNat bs with
  | none => none
  | some (numVars, rest1) =>
    match decodeNat rest1 with
    | none => none
    | some (len, rest2) =>
      match decodeFlatGateListN len rest2 with
      | some (gs, []) => some ⟨numVars, gs⟩
      | _ => none

theorem decode_encodeFlatCircuit (c : FlatCircuit) :
    decodeFlatCircuit (encodeFlatCircuit c) = some c := by
  simp only [encodeFlatCircuit, encodeFlatGateList, decodeFlatCircuit, decodeNat_encodeNat]
  have h := decodeFlatGateListN_encode c.gates []
  simp only [List.append_nil] at h
  rw [h]

/-- `FlatCircuitSAT` as a `Language BitString` over binary-encoded circuits. -/
def FlatCircuitSAT : Language BitString :=
  fun x => ∃ c : FlatCircuit, decodeFlatCircuit x = some c ∧ c.Satisfiable

end PNP
