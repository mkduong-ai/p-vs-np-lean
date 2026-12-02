import PNP.Lib.Algebraic.BoolArithmetization
import PNP.PvsNP.Canonical.Verifiers

/-!
# Boolean DAG builder, `TM` circuit compilation, and `P ⊆ P/poly`

This module implements a verified straight-line Boolean DAG builder
(`BoolBuilder`) that directly produces `BoolComputes` witnesses, compiles any
bounded-time `TM` into a polynomial-size `BoolExpr`, and proves `P ⊆ P/poly`
for `CanonicalP` (matching the `boolFamilyOfP` obligation of
`CircuitLiftBridge`).
-/

namespace PNP

section BoolBuilder

/-- Reverse-ordered gate list `revGates` is valid if every gate only references earlier gates. -/
def IsDagGate {V : Type} (rest : List (BoolExpr V)) : BoolExpr V → Prop
  | .var _ => True
  | .const _ => True
  | .not e => ∃ i, i < rest.length ∧ rest[rest.length - 1 - i]? = some e
  | .and e₁ e₂ =>
      (∃ i, i < rest.length ∧ rest[rest.length - 1 - i]? = some e₁) ∧
      (∃ j, j < rest.length ∧ rest[rest.length - 1 - j]? = some e₂)
  | .or e₁ e₂ =>
      (∃ i, i < rest.length ∧ rest[rest.length - 1 - i]? = some e₁) ∧
      (∃ j, j < rest.length ∧ rest[rest.length - 1 - j]? = some e₂)

inductive ValidDag {V : Type} : List (BoolExpr V) → Prop
  | nil : ValidDag []
  | cons {e : BoolExpr V} {rest : List (BoolExpr V)} :
      ValidDag rest → IsDagGate rest e → ValidDag (e :: rest)

/-- Verified straight-line Boolean circuit builder (gates stored in reverse order). -/
structure BoolBuilder (V : Type) where
  revGates : List (BoolExpr V)
  valid : ValidDag revGates

namespace BoolBuilder

def empty (V : Type) : BoolBuilder V := ⟨[], ValidDag.nil⟩

def size {V : Type} (b : BoolBuilder V) : Nat := b.revGates.length

def getGate {V : Type} (b : BoolBuilder V) (k : Nat) : BoolExpr V :=
  b.revGates[b.revGates.length - 1 - k]?.getD (.const false)

def evalGate {V : Type} (b : BoolBuilder V) (env : V → Bool) (k : Nat) : Bool :=
  (b.getGate k).eval env

private theorem getElem?_rev_eq {V : Type} (e : BoolExpr V) (rest : List (BoolExpr V))
    (k : Nat) (hk : k < rest.length) :
    (e :: rest)[(e :: rest).length - 1 - k]? = rest[rest.length - 1 - k]? := by
  have hlen : (e :: rest).length - 1 - k = (rest.length - 1 - k) + 1 := by
    simp only [List.length_cons]
    omega
  rw [hlen]
  rfl

private theorem getElem?_rev_head {V : Type} (e : BoolExpr V) (rest : List (BoolExpr V)) :
    (e :: rest)[(e :: rest).length - 1 - rest.length]? = some e := by
  have hlen : (e :: rest).length - 1 - rest.length = 0 := by
    simp only [List.length_cons]
    omega
  rw [hlen]
  rfl

private theorem getElem?_some_of_lt {V : Type} (l : List (BoolExpr V)) (k : Nat) (hk : k < l.length) :
    l[l.length - 1 - k]? = some (l[l.length - 1 - k]'(by omega)) :=
  List.getElem?_eq_getElem (by omega)

theorem valid_to_boolIsStep {V : Type} (b : BoolBuilder V) :
    ∀ k, k < b.size → BoolIsStep (b.getGate) k := by
  rcases b with ⟨rev, hval⟩
  induction rev with
  | nil =>
    intro k hk
    simp [size] at hk
  | cons e rest ih =>
    cases hval with
    | cons hrest hgate =>
      intro k hk
      simp only [size, List.length_cons] at hk
      by_cases hlt : k < rest.length
      · have ihk := ih hrest k hlt
        have heq : ∀ j, j < rest.length →
            getGate ⟨e :: rest, ValidDag.cons hrest hgate⟩ j = getGate ⟨rest, hrest⟩ j := by
          intro j hj
          simp only [getGate, getElem?_rev_eq e rest j hj]
        unfold BoolIsStep
        rw [heq k hlt]
        rcases ihk with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, hnot⟩ | ⟨i, hi, j, hj, hand⟩ | ⟨i, hi, j, hj, hor⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨c, hc⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨i, hi, by rw [heq i (Nat.lt_trans hi hlt), hnot]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj,
            by rw [heq i (Nat.lt_trans hi hlt), heq j (Nat.lt_trans hj hlt), hand]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj,
            by rw [heq i (Nat.lt_trans hi hlt), heq j (Nat.lt_trans hj hlt), hor]⟩)))
      · have hkeq : k = rest.length := by omega
        subst hkeq
        have hhead : getGate ⟨e :: rest, ValidDag.cons hrest hgate⟩ rest.length = e := by
          simp only [getGate, getElem?_rev_head]
          rfl
        have heq : ∀ j, j < rest.length →
            getGate ⟨e :: rest, ValidDag.cons hrest hgate⟩ j = getGate ⟨rest, hrest⟩ j := by
          intro j hj
          simp only [getGate, getElem?_rev_eq e rest j hj]
        unfold BoolIsStep
        rw [hhead]
        cases e with
        | var v => exact Or.inl ⟨v, rfl⟩
        | const c => exact Or.inr (Or.inl ⟨c, rfl⟩)
        | not e₁ =>
          rcases hgate with ⟨i, hi, his⟩
          refine Or.inr (Or.inr (Or.inl ⟨i, hi, ?_⟩))
          rw [heq i hi]
          simp only [getGate, his, Option.getD_some]
        | and e₁ e₂ =>
          rcases hgate with ⟨⟨i, hi, his⟩, ⟨j, hj, hjs⟩⟩
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩)))
          rw [heq i hi, heq j hj]
          simp only [getGate, his, hjs, Option.getD_some]
        | or e₁ e₂ =>
          rcases hgate with ⟨⟨i, hi, his⟩, ⟨j, hj, hjs⟩⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩)))
          rw [heq i hi, heq j hj]
          simp only [getGate, his, hjs, Option.getD_some]

theorem boolComputes_of_lt {V : Type} (b : BoolBuilder V) (k : Nat) (hk : k < b.size) :
    BoolComputes (b.getGate k) b.size :=
  ⟨b.getGate, b.valid_to_boolIsStep, k, hk, rfl⟩

/-- Extension relation between two `BoolBuilder`s: all existing gates evaluate identically. -/
def Extends {V : Type} (b b' : BoolBuilder V) : Prop :=
  b.size ≤ b'.size ∧ ∀ env k, k < b.size → b'.evalGate env k = b.evalGate env k

theorem Extends.refl {V : Type} (b : BoolBuilder V) : b.Extends b :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Extends.trans {V : Type} {b₁ b₂ b₃ : BoolBuilder V}
    (h12 : b₁.Extends b₂) (h23 : b₂.Extends b₃) : b₁.Extends b₃ :=
  ⟨Nat.le_trans h12.1 h23.1, fun env k hk =>
    (h23.2 env k (Nat.lt_of_lt_of_le hk h12.1)).trans (h12.2 env k hk)⟩

def pushVar {V : Type} (b : BoolBuilder V) (v : V) : BoolBuilder V × Nat :=
  (⟨.var v :: b.revGates, ValidDag.cons b.valid trivial⟩, b.size)

def pushConst {V : Type} (b : BoolBuilder V) (c : Bool) : BoolBuilder V × Nat :=
  (⟨.const c :: b.revGates, ValidDag.cons b.valid trivial⟩, b.size)

def pushNot {V : Type} (b : BoolBuilder V) (i : Nat) (hi : i < b.size) : BoolBuilder V × Nat :=
  (⟨.not (b.getGate i) :: b.revGates, ValidDag.cons b.valid
    ⟨i, hi, by simp only [getGate, getElem?_some_of_lt b.revGates i hi, Option.getD_some]⟩⟩,
   b.size)

def pushAnd {V : Type} (b : BoolBuilder V) (i j : Nat) (hi : i < b.size) (hj : j < b.size) :
    BoolBuilder V × Nat :=
  (⟨.and (b.getGate i) (b.getGate j) :: b.revGates, ValidDag.cons b.valid
    ⟨⟨i, hi, by simp only [getGate, getElem?_some_of_lt b.revGates i hi, Option.getD_some]⟩,
     ⟨j, hj, by simp only [getGate, getElem?_some_of_lt b.revGates j hj, Option.getD_some]⟩⟩⟩,
   b.size)

def pushOr {V : Type} (b : BoolBuilder V) (i j : Nat) (hi : i < b.size) (hj : j < b.size) :
    BoolBuilder V × Nat :=
  (⟨.or (b.getGate i) (b.getGate j) :: b.revGates, ValidDag.cons b.valid
    ⟨⟨i, hi, by simp only [getGate, getElem?_some_of_lt b.revGates i hi, Option.getD_some]⟩,
     ⟨j, hj, by simp only [getGate, getElem?_some_of_lt b.revGates j hj, Option.getD_some]⟩⟩⟩,
   b.size)

theorem extends_pushVar {V : Type} (b : BoolBuilder V) (v : V) : b.Extends (b.pushVar v).1 :=
  ⟨Nat.le_succ _, fun env k hk => by simp only [pushVar, evalGate, getGate, getElem?_rev_eq _ _ k hk]⟩

theorem extends_pushConst {V : Type} (b : BoolBuilder V) (c : Bool) : b.Extends (b.pushConst c).1 :=
  ⟨Nat.le_succ _, fun env k hk => by simp only [pushConst, evalGate, getGate, getElem?_rev_eq _ _ k hk]⟩

theorem extends_pushNot {V : Type} (b : BoolBuilder V) (i : Nat) (hi : i < b.size) :
    b.Extends (b.pushNot i hi).1 :=
  ⟨Nat.le_succ _, fun env k hk => by simp only [pushNot, evalGate, getGate, getElem?_rev_eq _ _ k hk]⟩

theorem extends_pushAnd {V : Type} (b : BoolBuilder V) (i j : Nat) (hi : i < b.size) (hj : j < b.size) :
    b.Extends (b.pushAnd i j hi hj).1 :=
  ⟨Nat.le_succ _, fun env k hk => by simp only [pushAnd, evalGate, getGate, getElem?_rev_eq _ _ k hk]⟩

theorem extends_pushOr {V : Type} (b : BoolBuilder V) (i j : Nat) (hi : i < b.size) (hj : j < b.size) :
    b.Extends (b.pushOr i j hi hj).1 :=
  ⟨Nat.le_succ _, fun env k hk => by simp only [pushOr, evalGate, getGate, getElem?_rev_eq _ _ k hk]⟩

theorem lt_pushVar {V : Type} (b : BoolBuilder V) (v : V) : (b.pushVar v).2 < (b.pushVar v).1.size :=
  Nat.lt_succ_self _

theorem lt_pushConst {V : Type} (b : BoolBuilder V) (c : Bool) : (b.pushConst c).2 < (b.pushConst c).1.size :=
  Nat.lt_succ_self _

theorem lt_pushNot {V : Type} (b : BoolBuilder V) (i : Nat) (hi : i < b.size) :
    (b.pushNot i hi).2 < (b.pushNot i hi).1.size :=
  Nat.lt_succ_self _

theorem lt_pushAnd {V : Type} (b : BoolBuilder V) (i j : Nat) (hi : i < b.size) (hj : j < b.size) :
    (b.pushAnd i j hi hj).2 < (b.pushAnd i j hi hj).1.size :=
  Nat.lt_succ_self _

theorem lt_pushOr {V : Type} (b : BoolBuilder V) (i j : Nat) (hi : i < b.size) (hj : j < b.size) :
    (b.pushOr i j hi hj).2 < (b.pushOr i j hi hj).1.size :=
  Nat.lt_succ_self _

theorem evalGate_pushVar {V : Type} (b : BoolBuilder V) (v : V) (env : V → Bool) :
    (b.pushVar v).1.evalGate env (b.pushVar v).2 = env v := by
  simp only [pushVar, evalGate, getGate, size, getElem?_rev_head, Option.getD_some, BoolExpr.eval]

theorem evalGate_pushConst {V : Type} (b : BoolBuilder V) (c : Bool) (env : V → Bool) :
    (b.pushConst c).1.evalGate env (b.pushConst c).2 = c := by
  simp only [pushConst, evalGate, getGate, size, getElem?_rev_head, Option.getD_some, BoolExpr.eval]

theorem evalGate_pushNot {V : Type} (b : BoolBuilder V) (i : Nat) (hi : i < b.size) (env : V → Bool) :
    (b.pushNot i hi).1.evalGate env (b.pushNot i hi).2 = !(b.evalGate env i) := by
  simp only [pushNot, evalGate, getGate, size, getElem?_rev_head, Option.getD_some, BoolExpr.eval]

theorem evalGate_pushAnd {V : Type} (b : BoolBuilder V) (i j : Nat) (hi : i < b.size) (hj : j < b.size)
    (env : V → Bool) :
    (b.pushAnd i j hi hj).1.evalGate env (b.pushAnd i j hi hj).2 =
      (b.evalGate env i && b.evalGate env j) := by
  simp only [pushAnd, evalGate, getGate, size, getElem?_rev_head, Option.getD_some, BoolExpr.eval]

theorem evalGate_pushOr {V : Type} (b : BoolBuilder V) (i j : Nat) (hi : i < b.size) (hj : j < b.size)
    (env : V → Bool) :
    (b.pushOr i j hi hj).1.evalGate env (b.pushOr i j hi hj).2 =
      (b.evalGate env i || b.evalGate env j) := by
  simp only [pushOr, evalGate, getGate, size, getElem?_rev_head, Option.getD_some, BoolExpr.eval]

end BoolBuilder

end BoolBuilder

section TMCompilation

/-- Encode a `Cell` (`Option Bool`) as a pair of Booleans `(isSome, bit)`. -/
def encodeCell : Cell → Bool × Bool
  | none => (false, false)
  | some false => (true, false)
  | some true => (true, true)

/-- Decode `(isSome, bit)` back to `Cell`. -/
def decodeCell (p : Bool × Bool) : Cell :=
  if p.1 then some p.2 else none

theorem decodeCell_encodeCell (c : Cell) : decodeCell (encodeCell c) = c := by
  cases c with
  | none => rfl
  | some b => cases b <;> rfl

/--
A bounded-size `BoolExpr` directly computing `fun x => M.acceptsIn (List.ofFn x) w T`
can be constructed in `O((T + 1) * (n + T + 2) * (M.extraStates + 1))` gates.
To keep the `BoolBuilder` state threading completely transparent without dependent
index plumbing, we build the circuit using a flat `GateId` (`Nat`) and a single
validity-preserving step function `TM.compileStep`.
-/
structure DagState (V : Type) where
  builder : BoolBuilder V

namespace DagState

def addVar {V : Type} (s : DagState V) (v : V) : DagState V × Nat :=
  let r := s.builder.pushVar v
  (⟨r.1⟩, r.2)

def addConst {V : Type} (s : DagState V) (c : Bool) : DagState V × Nat :=
  let r := s.builder.pushConst c
  (⟨r.1⟩, r.2)

def addNot {V : Type} (s : DagState V) (i : Nat) : DagState V × Nat :=
  if h : i < s.builder.size then
    let r := s.builder.pushNot i h
    (⟨r.1⟩, r.2)
  else
    s.addConst false

def addAnd {V : Type} (s : DagState V) (i j : Nat) : DagState V × Nat :=
  if h : i < s.builder.size ∧ j < s.builder.size then
    let r := s.builder.pushAnd i j h.1 h.2
    (⟨r.1⟩, r.2)
  else
    s.addConst false

def addOr {V : Type} (s : DagState V) (i j : Nat) : DagState V × Nat :=
  if h : i < s.builder.size ∧ j < s.builder.size then
    let r := s.builder.pushOr i j h.1 h.2
    (⟨r.1⟩, r.2)
  else
    s.addConst false

def addMux {V : Type} (s : DagState V) (sel a₁ a₀ : Nat) : DagState V × Nat :=
  let (s1, nsel) := s.addNot sel
  let (s2, t1) := s1.addAnd sel a₁
  let (s3, t2) := s2.addAnd nsel a₀
  s3.addOr t1 t2

def addEqBit {V : Type} (s : DagState V) (a b : Nat) : DagState V × Nat :=
  let (s1, na) := s.addNot a
  let (s2, nb) := s1.addNot b
  let (s3, t1) := s2.addAnd a b
  let (s4, t2) := s3.addAnd na nb
  s4.addOr t1 t2

def addOrList {V : Type} (s : DagState V) : List Nat → DagState V × Nat
  | [] => s.addConst false
  | g :: gs =>
    let (s1, acc) := s.addOrList gs
    s1.addOr g acc

def eval {V : Type} (s : DagState V) (env : V → Bool) (k : Nat) : Bool :=
  s.builder.evalGate env k

def ValidRef {V : Type} (s : DagState V) (k : Nat) : Prop :=
  k < s.builder.size

theorem addVar_size {V : Type} (s : DagState V) (v : V) :
    (s.addVar v).1.builder.size = s.builder.size + 1 := rfl

theorem addConst_size {V : Type} (s : DagState V) (c : Bool) :
    (s.addConst c).1.builder.size = s.builder.size + 1 := rfl

theorem addNot_size {V : Type} (s : DagState V) (i : Nat) :
    (s.addNot i).1.builder.size = s.builder.size + 1 := by
  unfold addNot; split <;> rfl

theorem addAnd_size {V : Type} (s : DagState V) (i j : Nat) :
    (s.addAnd i j).1.builder.size = s.builder.size + 1 := by
  unfold addAnd; split <;> rfl

theorem addOr_size {V : Type} (s : DagState V) (i j : Nat) :
    (s.addOr i j).1.builder.size = s.builder.size + 1 := by
  unfold addOr; split <;> rfl

theorem addMux_size {V : Type} (s : DagState V) (sel a₁ a₀ : Nat) :
    (s.addMux sel a₁ a₀).1.builder.size = s.builder.size + 4 := by
  simp only [addMux, addNot_size, addAnd_size, addOr_size]

theorem addEqBit_size {V : Type} (s : DagState V) (a b : Nat) :
    (s.addEqBit a b).1.builder.size = s.builder.size + 5 := by
  simp only [addEqBit, addNot_size, addAnd_size, addOr_size]

theorem addOrList_size {V : Type} (s : DagState V) (gs : List Nat) :
    (s.addOrList gs).1.builder.size = s.builder.size + gs.length + 1 := by
  induction gs generalizing s with
  | nil => simp [addOrList, addConst_size]
  | cons g gs ih =>
    simp only [addOrList, addOr_size, ih, List.length_cons]
    omega

theorem addVar_valid {V : Type} (s : DagState V) (v : V) :
    ValidRef (s.addVar v).1 (s.addVar v).2 := Nat.lt_succ_self _

theorem addConst_valid {V : Type} (s : DagState V) (c : Bool) :
    ValidRef (s.addConst c).1 (s.addConst c).2 := Nat.lt_succ_self _

theorem addNot_valid {V : Type} (s : DagState V) (i : Nat) :
    ValidRef (s.addNot i).1 (s.addNot i).2 := by
  unfold addNot; split <;> exact Nat.lt_succ_self _

theorem addAnd_valid {V : Type} (s : DagState V) (i j : Nat) :
    ValidRef (s.addAnd i j).1 (s.addAnd i j).2 := by
  unfold addAnd; split <;> exact Nat.lt_succ_self _

theorem addOr_valid {V : Type} (s : DagState V) (i j : Nat) :
    ValidRef (s.addOr i j).1 (s.addOr i j).2 := by
  unfold addOr; split <;> exact Nat.lt_succ_self _

theorem addVar_pres {V : Type} (s : DagState V) (v : V) (env : V → Bool) {k : Nat}
    (hk : ValidRef s k) : (s.addVar v).1.eval env k = s.eval env k :=
  (s.builder.extends_pushVar v).2 env k hk

theorem addConst_pres {V : Type} (s : DagState V) (c : Bool) (env : V → Bool) {k : Nat}
    (hk : ValidRef s k) : (s.addConst c).1.eval env k = s.eval env k :=
  (s.builder.extends_pushConst c).2 env k hk

theorem addNot_pres {V : Type} (s : DagState V) (i : Nat) (env : V → Bool) {k : Nat}
    (hk : ValidRef s k) : (s.addNot i).1.eval env k = s.eval env k := by
  unfold addNot
  split
  case isTrue h => exact (s.builder.extends_pushNot i h).2 env k hk
  case isFalse => exact s.addConst_pres false env hk

theorem addAnd_pres {V : Type} (s : DagState V) (i j : Nat) (env : V → Bool) {k : Nat}
    (hk : ValidRef s k) : (s.addAnd i j).1.eval env k = s.eval env k := by
  unfold addAnd
  split
  case isTrue h => exact (s.builder.extends_pushAnd i j h.1 h.2).2 env k hk
  case isFalse => exact s.addConst_pres false env hk

theorem addOr_pres {V : Type} (s : DagState V) (i j : Nat) (env : V → Bool) {k : Nat}
    (hk : ValidRef s k) : (s.addOr i j).1.eval env k = s.eval env k := by
  unfold addOr
  split
  case isTrue h => exact (s.builder.extends_pushOr i j h.1 h.2).2 env k hk
  case isFalse => exact s.addConst_pres false env hk

theorem eval_addVar {V : Type} (s : DagState V) (v : V) (env : V → Bool) :
    (s.addVar v).1.eval env (s.addVar v).2 = env v :=
  s.builder.evalGate_pushVar v env

theorem eval_addConst {V : Type} (s : DagState V) (c : Bool) (env : V → Bool) :
    (s.addConst c).1.eval env (s.addConst c).2 = c :=
  s.builder.evalGate_pushConst c env

theorem eval_addNot {V : Type} (s : DagState V) (i : Nat) (hi : ValidRef s i) (env : V → Bool) :
    (s.addNot i).1.eval env (s.addNot i).2 = !(s.eval env i) := by
  dsimp only [ValidRef] at hi
  unfold addNot
  rw [dif_pos hi]
  exact s.builder.evalGate_pushNot i hi env

theorem eval_addAnd {V : Type} (s : DagState V) (i j : Nat) (hi : ValidRef s i) (hj : ValidRef s j)
    (env : V → Bool) :
    (s.addAnd i j).1.eval env (s.addAnd i j).2 = (s.eval env i && s.eval env j) := by
  dsimp only [ValidRef] at hi hj
  unfold addAnd
  rw [dif_pos (And.intro hi hj)]
  exact s.builder.evalGate_pushAnd i j hi hj env

theorem eval_addOr {V : Type} (s : DagState V) (i j : Nat) (hi : ValidRef s i) (hj : ValidRef s j)
    (env : V → Bool) :
    (s.addOr i j).1.eval env (s.addOr i j).2 = (s.eval env i || s.eval env j) := by
  dsimp only [ValidRef] at hi hj
  unfold addOr
  rw [dif_pos (And.intro hi hj)]
  exact s.builder.evalGate_pushOr i j hi hj env

theorem eval_addMux {V : Type} (s : DagState V) (sel a₁ a₀ : Nat)
    (hs : ValidRef s sel) (h1 : ValidRef s a₁) (h0 : ValidRef s a₀) (env : V → Bool) :
    (s.addMux sel a₁ a₀).1.eval env (s.addMux sel a₁ a₀).2 =
      if s.eval env sel then s.eval env a₁ else s.eval env a₀ := by
  simp only [addMux]
  have hs1 : ValidRef (s.addNot sel).1 sel := Nat.lt_trans hs (by rw [addNot_size]; omega)
  have ha1 : ValidRef (s.addNot sel).1 a₁ := Nat.lt_trans h1 (by rw [addNot_size]; omega)
  have ha0 : ValidRef (s.addNot sel).1 a₀ := Nat.lt_trans h0 (by rw [addNot_size]; omega)
  have hns : ValidRef (s.addNot sel).1 (s.addNot sel).2 := addNot_valid s sel
  have hns2 : ValidRef ((s.addNot sel).1.addAnd sel a₁).1 (s.addNot sel).2 :=
    Nat.lt_trans hns (by rw [addAnd_size]; omega)
  have ha02 : ValidRef ((s.addNot sel).1.addAnd sel a₁).1 a₀ :=
    Nat.lt_trans ha0 (by rw [addAnd_size]; omega)
  have ht1 : ValidRef ((s.addNot sel).1.addAnd sel a₁).1 ((s.addNot sel).1.addAnd sel a₁).2 :=
    addAnd_valid _ _ _
  have ht13 : ValidRef (((s.addNot sel).1.addAnd sel a₁).1.addAnd (s.addNot sel).2 a₀).1
      ((s.addNot sel).1.addAnd sel a₁).2 := by
    change _ < (((s.addNot sel).1.addAnd sel a₁).1.addAnd (s.addNot sel).2 a₀).1.builder.size
    rw [addAnd_size]
    exact Nat.lt_succ_of_lt ht1
  have ht2 : ValidRef (((s.addNot sel).1.addAnd sel a₁).1.addAnd (s.addNot sel).2 a₀).1
      (((s.addNot sel).1.addAnd sel a₁).1.addAnd (s.addNot sel).2 a₀).2 :=
    addAnd_valid _ _ _
  rw [eval_addOr _ _ _ ht13 ht2, addAnd_pres _ _ _ _ ht1,
      eval_addAnd _ _ _ hs1 ha1, eval_addAnd _ _ _ hns2 ha02,
      addAnd_pres _ _ _ _ hns, addAnd_pres _ _ _ _ ha0,
      addNot_pres _ _ _ hs, addNot_pres _ _ _ h1, addNot_pres _ _ _ h0,
      eval_addNot _ _ hs]
  cases s.eval env sel <;> cases s.eval env a₁ <;> cases s.eval env a₀ <;> rfl

/-- `Extends` for `DagState`. -/
def Extends {V : Type} (s₁ s₂ : DagState V) : Prop :=
  s₁.builder.Extends s₂.builder

theorem Extends.refl {V : Type} (s : DagState V) : s.Extends s :=
  BoolBuilder.Extends.refl s.builder

theorem Extends.trans {V : Type} {s₁ s₂ s₃ : DagState V}
    (h12 : s₁.Extends s₂) (h23 : s₂.Extends s₃) : s₁.Extends s₃ :=
  BoolBuilder.Extends.trans h12 h23

theorem Extends.eval {V : Type} {s₁ s₂ : DagState V} (h : s₁.Extends s₂)
    (env : V → Bool) {k : Nat} (hk : ValidRef s₁ k) :
    s₂.eval env k = s₁.eval env k :=
  h.2 env k hk

theorem Extends.valid {V : Type} {s₁ s₂ : DagState V} (h : s₁.Extends s₂)
    {k : Nat} (hk : ValidRef s₁ k) : ValidRef s₂ k :=
  Nat.lt_of_lt_of_le hk h.1

theorem extends_addVar {V : Type} (s : DagState V) (v : V) : s.Extends (s.addVar v).1 :=
  s.builder.extends_pushVar v

theorem extends_addConst {V : Type} (s : DagState V) (c : Bool) : s.Extends (s.addConst c).1 :=
  s.builder.extends_pushConst c

theorem extends_addNot {V : Type} (s : DagState V) (i : Nat) : s.Extends (s.addNot i).1 :=
  ⟨by rw [addNot_size]; exact Nat.le_succ _, fun env _ hk => addNot_pres s i env hk⟩

theorem extends_addAnd {V : Type} (s : DagState V) (i j : Nat) : s.Extends (s.addAnd i j).1 :=
  ⟨by rw [addAnd_size]; exact Nat.le_succ _, fun env _ hk => addAnd_pres s i j env hk⟩

theorem extends_addOr {V : Type} (s : DagState V) (i j : Nat) : s.Extends (s.addOr i j).1 :=
  ⟨by rw [addOr_size]; exact Nat.le_succ _, fun env _ hk => addOr_pres s i j env hk⟩

theorem extends_addMux {V : Type} (s : DagState V) (sel a₁ a₀ : Nat) :
    s.Extends (s.addMux sel a₁ a₀).1 :=
  (extends_addNot s sel).trans
    ((extends_addAnd _ sel a₁).trans ((extends_addAnd _ _ a₀).trans (extends_addOr _ _ _)))

theorem extends_addEqBit {V : Type} (s : DagState V) (a b : Nat) :
    s.Extends (s.addEqBit a b).1 :=
  (extends_addNot s a).trans
    ((extends_addNot _ b).trans
      ((extends_addAnd _ a b).trans ((extends_addAnd _ _ _).trans (extends_addOr _ _ _))))

theorem addMux_valid {V : Type} (s : DagState V) (sel a₁ a₀ : Nat) :
    ValidRef (s.addMux sel a₁ a₀).1 (s.addMux sel a₁ a₀).2 :=
  addOr_valid _ _ _

theorem addEqBit_valid {V : Type} (s : DagState V) (a b : Nat) :
    ValidRef (s.addEqBit a b).1 (s.addEqBit a b).2 :=
  addOr_valid _ _ _

theorem eval_addEqBit {V : Type} (s : DagState V) (a b : Nat)
    (ha : ValidRef s a) (hb : ValidRef s b) (env : V → Bool) :
    (s.addEqBit a b).1.eval env (s.addEqBit a b).2 = (s.eval env a == s.eval env b) := by
  simp only [addEqBit]
  have ha1 : ValidRef (s.addNot a).1 a := (extends_addNot s a).valid ha
  have hb1 : ValidRef (s.addNot a).1 b := (extends_addNot s a).valid hb
  have hna1 : ValidRef (s.addNot a).1 (s.addNot a).2 := addNot_valid s a
  have ha2 : ValidRef ((s.addNot a).1.addNot b).1 a := (extends_addNot _ b).valid ha1
  have hb2 : ValidRef ((s.addNot a).1.addNot b).1 b := (extends_addNot _ b).valid hb1
  have hna2 : ValidRef ((s.addNot a).1.addNot b).1 (s.addNot a).2 := (extends_addNot _ b).valid hna1
  have hnb2 : ValidRef ((s.addNot a).1.addNot b).1 ((s.addNot a).1.addNot b).2 := addNot_valid _ b
  have hna3 : ValidRef (((s.addNot a).1.addNot b).1.addAnd a b).1 (s.addNot a).2 :=
    (extends_addAnd _ a b).valid hna2
  have hnb3 : ValidRef (((s.addNot a).1.addNot b).1.addAnd a b).1 ((s.addNot a).1.addNot b).2 :=
    (extends_addAnd _ a b).valid hnb2
  have ht1 : ValidRef (((s.addNot a).1.addNot b).1.addAnd a b).1
      (((s.addNot a).1.addNot b).1.addAnd a b).2 := addAnd_valid _ _ _
  have ht14 : ValidRef ((((s.addNot a).1.addNot b).1.addAnd a b).1.addAnd (s.addNot a).2
      ((s.addNot a).1.addNot b).2).1 (((s.addNot a).1.addNot b).1.addAnd a b).2 :=
    (extends_addAnd _ _ _).valid ht1
  have ht2 : ValidRef ((((s.addNot a).1.addNot b).1.addAnd a b).1.addAnd (s.addNot a).2
      ((s.addNot a).1.addNot b).2).1
      ((((s.addNot a).1.addNot b).1.addAnd a b).1.addAnd (s.addNot a).2
      ((s.addNot a).1.addNot b).2).2 := addAnd_valid _ _ _
  rw [eval_addOr _ _ _ ht14 ht2,
      (extends_addAnd _ _ _).eval env ht1,
      eval_addAnd _ _ _ ha2 hb2,
      eval_addAnd _ _ _ hna3 hnb3,
      (extends_addAnd _ a b).eval env hna2,
      (extends_addAnd _ a b).eval env hnb2,
      (extends_addNot _ b).eval env hna1,
      (extends_addNot _ b).eval env ha1,
      (extends_addNot _ b).eval env hb1,
      eval_addNot _ b hb1,
      (extends_addNot s a).eval env ha,
      (extends_addNot s a).eval env hb,
      eval_addNot s a ha]
  cases s.eval env a <;> cases s.eval env b <;> rfl

theorem extends_addOrList {V : Type} (s : DagState V) (gs : List Nat) :
    s.Extends (s.addOrList gs).1 := by
  induction gs generalizing s with
  | nil => exact extends_addConst s false
  | cons g gs ih =>
    simp only [addOrList]
    exact (ih s).trans (extends_addOr _ _ _)

theorem addOrList_valid {V : Type} (s : DagState V) (gs : List Nat) :
    ValidRef (s.addOrList gs).1 (s.addOrList gs).2 := by
  cases gs with
  | nil => exact addConst_valid s false
  | cons g gs => exact addOr_valid _ _ _

theorem eval_addOrList {V : Type} (s : DagState V) (gs : List Nat)
    (hgs : ∀ g ∈ gs, ValidRef s g) (env : V → Bool) :
    (s.addOrList gs).1.eval env (s.addOrList gs).2 = gs.any (fun g => s.eval env g) := by
  induction gs generalizing s with
  | nil => exact eval_addConst s false env
  | cons g gs ih =>
    simp only [addOrList, List.any_cons]
    have hg : ValidRef s g := hgs g (by simp)
    have hrest : ∀ g' ∈ gs, ValidRef s g' := fun g' hg' => hgs g' (by simp [hg'])
    have hExt := extends_addOrList s gs
    have hg1 : ValidRef (s.addOrList gs).1 g := hExt.valid hg
    have hacc : ValidRef (s.addOrList gs).1 (s.addOrList gs).2 := addOrList_valid s gs
    rw [eval_addOr _ _ _ hg1 hacc, hExt.eval env hg, ih s hrest]

end DagState

section BuildList

/-- Thread `DagState V` through a list of element builders. -/
def buildList {V α β : Type} (l : List α) (f : α → DagState V → DagState V × β)
    (s : DagState V) : DagState V × List β :=
  match l with
  | [] => (s, [])
  | a :: as =>
    let (s1, b) := f a s
    let (s2, bs) := buildList as f s1
    (s2, b :: bs)

theorem buildList_length {V α β : Type} (l : List α) (f : α → DagState V → DagState V × β)
    (s : DagState V) : (buildList l f s).2.length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a as ih => simp [buildList, ih]

theorem buildList_extends {V α β : Type} (l : List α) (f : α → DagState V → DagState V × β)
    (hf : ∀ a s, DagState.Extends s (f a s).1) (s : DagState V) :
    DagState.Extends s (buildList l f s).1 := by
  induction l generalizing s with
  | nil => exact DagState.Extends.refl s
  | cons a as ih => exact (hf a s).trans (ih (f a s).1)

theorem buildList_size_le {V α β : Type} (l : List α) (f : α → DagState V → DagState V × β)
    (K : Nat) (hf : ∀ a s, (f a s).1.builder.size ≤ s.builder.size + K) (s : DagState V) :
    (buildList l f s).1.builder.size ≤ s.builder.size + l.length * K := by
  induction l generalizing s with
  | nil => simp [buildList]
  | cons a as ih =>
    simp only [buildList, List.length_cons, Nat.succ_mul]
    have h1 := hf a s
    have h2 := ih (f a s).1
    omega

theorem buildList_spec_from {V α β : Type} (l : List α) (f : α → DagState V → DagState V × β)
    (P : α → DagState V → β → Prop)
    (hfExt : ∀ a st, DagState.Extends st (f a st).1)
    (hPmono : ∀ a {s₁ s₂ : DagState V} {b : β}, DagState.Extends s₁ s₂ → P a s₁ b → P a s₂ b)
    (s₀ : DagState V)
    (hfP : ∀ a st, DagState.Extends s₀ st → P a (f a st).1 (f a st).2)
    (s : DagState V) (hs : DagState.Extends s₀ s) (i : Nat) (hi : i < l.length) :
    P (l[i]'hi) (buildList l f s).1 ((buildList l f s).2[i]'(by rw [buildList_length]; exact hi)) := by
  induction l generalizing s i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [buildList, List.getElem_cons_zero]
      exact hPmono a (buildList_extends as f hfExt (f a s).1) (hfP a s hs)
    | succ i' =>
      simp only [buildList, List.getElem_cons_succ]
      exact ih (f a s).1 (hs.trans (hfExt a s)) i' (Nat.lt_of_succ_lt_succ hi)

theorem buildList_spec {V α β : Type} (l : List α) (f : α → DagState V → DagState V × β)
    (P : α → DagState V → β → Prop)
    (hfExt : ∀ a s, DagState.Extends s (f a s).1)
    (hPmono : ∀ a {s₁ s₂ : DagState V} {b : β}, DagState.Extends s₁ s₂ → P a s₁ b → P a s₂ b)
    (hfP : ∀ a s, P a (f a s).1 (f a s).2)
    (s : DagState V) (i : Nat) (hi : i < l.length) :
    P (l[i]'hi) (buildList l f s).1 ((buildList l f s).2[i]'(by rw [buildList_length]; exact hi)) :=
  buildList_spec_from l f P hfExt hPmono s (fun a st _ => hfP a st) s (DagState.Extends.refl s) i hi

end BuildList

section TMTableau

/-- All 3 possible `Cell` values. -/
def allCells : List Cell := [none, some false, some true]

theorem mem_allCells (c : Cell) : c ∈ allCells := by
  cases c with
  | none => simp [allCells]
  | some b => cases b <;> simp [allCells]

/-- Constant-size cell equality test: `decodeCell g = c`. -/
def addEqCellConst {V : Type} (s : DagState V) (g : Nat × Nat) : Cell → DagState V × Nat
  | none => s.addNot g.1
  | some false =>
    let (s1, ng2) := s.addNot g.2
    s1.addAnd g.1 ng2
  | some true => s.addAnd g.1 g.2

theorem addEqCellConst_size_le {V : Type} (s : DagState V) (g : Nat × Nat) (c : Cell) :
    (addEqCellConst s g c).1.builder.size ≤ s.builder.size + 2 := by
  cases c with
  | none => simp [addEqCellConst, DagState.addNot_size]
  | some b =>
    cases b with
    | false => simp [addEqCellConst, DagState.addNot_size, DagState.addAnd_size]
    | true => simp [addEqCellConst, DagState.addAnd_size]

theorem addEqCellConst_extends {V : Type} (s : DagState V) (g : Nat × Nat) (c : Cell) :
    DagState.Extends s (addEqCellConst s g c).1 := by
  cases c with
  | none => exact DagState.extends_addNot s g.1
  | some b =>
    cases b with
    | false => exact (DagState.extends_addNot s g.2).trans (DagState.extends_addAnd _ _ _)
    | true => exact DagState.extends_addAnd s g.1 g.2

theorem addEqCellConst_valid {V : Type} (s : DagState V) (g : Nat × Nat) (c : Cell) :
    DagState.ValidRef (addEqCellConst s g c).1 (addEqCellConst s g c).2 := by
  cases c with
  | none => exact DagState.addNot_valid s g.1
  | some b =>
    cases b with
    | false => exact DagState.addAnd_valid _ _ _
    | true => exact DagState.addAnd_valid s g.1 g.2

theorem eval_addEqCellConst {V : Type} (s : DagState V) (g : Nat × Nat)
    (hg1 : DagState.ValidRef s g.1) (hg2 : DagState.ValidRef s g.2)
    (c : Cell) (env : V → Bool) :
    (addEqCellConst s g c).1.eval env (addEqCellConst s g c).2 =
      decide (decodeCell (s.eval env g.1, s.eval env g.2) = c) := by
  cases c with
  | none =>
    simp only [addEqCellConst, DagState.eval_addNot s g.1 hg1 env]
    cases s.eval env g.1 <;> simp [decodeCell]
  | some b =>
    cases b with
    | false =>
      simp only [addEqCellConst]
      have hg1' : DagState.ValidRef (s.addNot g.2).1 g.1 := (DagState.extends_addNot s g.2).valid hg1
      have hng2 : DagState.ValidRef (s.addNot g.2).1 (s.addNot g.2).2 := DagState.addNot_valid s g.2
      rw [DagState.eval_addAnd _ _ _ hg1' hng2, (DagState.extends_addNot s g.2).eval env hg1,
          DagState.eval_addNot s g.2 hg2]
      cases s.eval env g.1 <;> cases s.eval env g.2 <;> simp [decodeCell]
    | true =>
      simp only [addEqCellConst, DagState.eval_addAnd s g.1 g.2 hg1 hg2 env]
      cases s.eval env g.1 <;> cases s.eval env g.2 <;> simp [decodeCell]

/-- Gate arrays representing a `TM` configuration at a single time step. -/
structure TMGates where
  state : List Nat
  head1 : List Nat
  head2 : List Nat
  head3 : List Nat
  tape1 : List (Nat × Nat)
  tape2 : List (Nat × Nat)

/--
Predicate stating that `g : TMGates` in `s : DagState V` faithfully encodes
`c : TMConfig M` under `env : V → Bool`, with all gate indices valid in `s`.
-/
def MatchesTM (M : TM) (W1 W2 W3 : Nat) (s : DagState V) (env : V → Bool)
    (g : TMGates) (c : TMConfig M) : Prop :=
  g.state.length = M.extraStates + 1 ∧
  g.head1.length = W1 ∧
  g.head2.length = W2 ∧
  g.head3.length = W3 ∧
  g.tape1.length = W1 ∧
  g.tape2.length = W2 ∧
  (∀ (q : Nat) (hq : q < g.state.length),
    DagState.ValidRef s (g.state[q]'hq) ∧ s.eval env (g.state[q]'hq) = decide (c.state.val = q)) ∧
  (∀ (i : Nat) (hi : i < g.head1.length),
    DagState.ValidRef s (g.head1[i]'hi) ∧ s.eval env (g.head1[i]'hi) = decide (c.head1 = i)) ∧
  (∀ (i : Nat) (hi : i < g.head2.length),
    DagState.ValidRef s (g.head2[i]'hi) ∧ s.eval env (g.head2[i]'hi) = decide (c.head2 = i)) ∧
  (∀ (i : Nat) (hi : i < g.head3.length),
    DagState.ValidRef s (g.head3[i]'hi) ∧ s.eval env (g.head3[i]'hi) = decide (c.head3 = i)) ∧
  (∀ (i : Nat) (hi : i < g.tape1.length),
    DagState.ValidRef s (g.tape1[i]'hi).1 ∧ DagState.ValidRef s (g.tape1[i]'hi).2 ∧
    decodeCell (s.eval env (g.tape1[i]'hi).1, s.eval env (g.tape1[i]'hi).2) = c.tape1 i) ∧
  (∀ (i : Nat) (hi : i < g.tape2.length),
    DagState.ValidRef s (g.tape2[i]'hi).1 ∧ DagState.ValidRef s (g.tape2[i]'hi).2 ∧
    decodeCell (s.eval env (g.tape2[i]'hi).1, s.eval env (g.tape2[i]'hi).2) = c.tape2 i)

theorem MatchesTM.mono {M : TM} {W1 W2 W3 : Nat} {s₁ s₂ : DagState V}
    (hExt : s₁.Extends s₂) {env : V → Bool} {g : TMGates} {c : TMConfig M}
    (h : MatchesTM M W1 W2 W3 s₁ env g c) : MatchesTM M W1 W2 W3 s₂ env g c := by
  rcases h with ⟨l1, l2, l3, l4, l5, l6, hs, hh1, hh2, hh3, ht1, ht2⟩
  refine ⟨l1, l2, l3, l4, l5, l6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; exact ⟨hExt.valid (hs q hq).1, by rw [hExt.eval env (hs q hq).1, (hs q hq).2]⟩
  · intro i hi; exact ⟨hExt.valid (hh1 i hi).1, by rw [hExt.eval env (hh1 i hi).1, (hh1 i hi).2]⟩
  · intro i hi; exact ⟨hExt.valid (hh2 i hi).1, by rw [hExt.eval env (hh2 i hi).1, (hh2 i hi).2]⟩
  · intro i hi; exact ⟨hExt.valid (hh3 i hi).1, by rw [hExt.eval env (hh3 i hi).1, (hh3 i hi).2]⟩
  · intro i hi
    refine ⟨hExt.valid (ht1 i hi).1, hExt.valid (ht1 i hi).2.1, ?_⟩
    rw [hExt.eval env (ht1 i hi).1, hExt.eval env (ht1 i hi).2.1]
    exact (ht1 i hi).2.2
  · intro i hi
    refine ⟨hExt.valid (ht2 i hi).1, hExt.valid (ht2 i hi).2.1, ?_⟩
    rw [hExt.eval env (ht2 i hi).1, hExt.eval env (ht2 i hi).2.1]
    exact (ht2 i hi).2.2

/-- Build initial `TMGates` for `M` on `n` input bits and `m` witness bits. -/
def initTMGates (M : TM) (T n m : Nat) : DagState (Fin (n + m)) × TMGates :=
  let W1 := max n (T + 2)
  let W2 := T + 2
  let W3 := T + 2
  let Q := M.extraStates + 1
  let s0 : DagState (Fin (n + m)) := ⟨BoolBuilder.empty (Fin (n + m))⟩
  let (s1, st) := buildList (List.finRange Q) (fun q s => s.addConst (decide (q.val == 0))) s0
  let (s2, h1) := buildList (List.finRange W1) (fun i s => s.addConst (decide (i.val == 0))) s1
  let (s3, h2) := buildList (List.finRange W2) (fun i s => s.addConst (decide (i.val == 0))) s2
  let (s4, h3) := buildList (List.finRange W3) (fun i s => s.addConst (decide (i.val == 0))) s3
  let (s5, t1) := buildList (List.finRange W1) (fun i s =>
    if hi : i.val < n then
      let (sa, a) := s.addConst true
      let (sb, b) := sa.addVar ⟨i.val, Nat.lt_add_right m hi⟩
      (sb, (a, b))
    else
      let (sa, a) := s.addConst false
      let (sb, b) := sa.addConst false
      (sb, (a, b))) s4
  let (s6, t2) := buildList (List.finRange W2) (fun _ s =>
    let (sa, a) := s.addConst false
    let (sb, b) := sa.addConst false
    (sb, (a, b))) s5
  (s6, { state := st, head1 := h1, head2 := h2, head3 := h3, tape1 := t1, tape2 := t2 })

theorem initTMGates_matches (M : TM) (T n m : Nat) (env : Fin (n + m) → Bool) :
    let res := initTMGates M T n m
    let x : BitString := List.ofFn (fun i : Fin n => env ⟨i.val, Nat.lt_add_right m i.isLt⟩)
    MatchesTM M (max n (T + 2)) (T + 2) (T + 2) res.1 env res.2 (M.initConfig x) := by
  dsimp only [initTMGates]
  let W1 := max n (T + 2)
  let W2 := T + 2
  let W3 := T + 2
  let Q := M.extraStates + 1
  let s0 : DagState (Fin (n + m)) := ⟨BoolBuilder.empty (Fin (n + m))⟩
  let r1 := buildList (List.finRange Q) (fun q s => s.addConst (decide (q.val == 0))) s0
  let r2 := buildList (List.finRange W1) (fun i s => s.addConst (decide (i.val == 0))) r1.1
  let r3 := buildList (List.finRange W2) (fun i s => s.addConst (decide (i.val == 0))) r2.1
  let r4 := buildList (List.finRange W3) (fun i s => s.addConst (decide (i.val == 0))) r3.1
  let r5 := buildList (List.finRange W1) (fun i s =>
    if hi : i.val < n then
      let (sa, a) := s.addConst true
      let (sb, b) := sa.addVar ⟨i.val, Nat.lt_add_right m hi⟩
      (sb, (a, b))
    else
      let (sa, a) := s.addConst false
      let (sb, b) := sa.addConst false
      (sb, (a, b))) r4.1
  let r6 := buildList (List.finRange W2) (fun _ s =>
    let (sa, a) := s.addConst false
    let (sb, b) := sa.addConst false
    (sb, (a, b))) r5.1
  have e12 : r1.1.Extends r2.1 := buildList_extends _ _ (fun _ s => DagState.extends_addConst s _) r1.1
  have e23 : r2.1.Extends r3.1 := buildList_extends _ _ (fun _ s => DagState.extends_addConst s _) r2.1
  have e34 : r3.1.Extends r4.1 := buildList_extends _ _ (fun _ s => DagState.extends_addConst s _) r3.1
  have e45 : r4.1.Extends r5.1 := buildList_extends _ _ (fun i s => by
    split
    · exact (DagState.extends_addConst s true).trans (DagState.extends_addVar _ _)
    · exact (DagState.extends_addConst s false).trans (DagState.extends_addConst _ false)) r4.1
  have e56 : r5.1.Extends r6.1 := buildList_extends (List.finRange W2)
    (fun _ s => let (sa, a) := s.addConst false; let (sb, b) := sa.addConst false; (sb, (a, b)))
    (fun _ s => (DagState.extends_addConst s false).trans (DagState.extends_addConst _ false)) r5.1
  have e16 := e12.trans (e23.trans (e34.trans (e45.trans e56)))
  have e26 := e23.trans (e34.trans (e45.trans e56))
  have e36 := e34.trans (e45.trans e56)
  have e46 := e45.trans e56
  refine ⟨by simp [buildList_length], by simp [buildList_length],
    by simp [buildList_length], by simp [buildList_length],
    by simp [buildList_length], by simp [buildList_length],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hq' : q < (List.finRange Q).length := by simpa [buildList_length] using hq
    have hsp := buildList_spec (List.finRange Q) (fun q s => s.addConst (decide (q.val == 0)))
      (fun (a : Fin Q) s g => DagState.ValidRef s g ∧ s.eval env g = decide (a.val = 0))
      (fun _ s => DagState.extends_addConst s _)
      (fun _ {_ _ _} hExt h => ⟨hExt.valid h.1, by rw [hExt.eval env h.1, h.2]⟩)
      (fun a s => ⟨DagState.addConst_valid s _, by rw [DagState.eval_addConst]; simp⟩)
      s0 q hq'
    simp only [List.getElem_finRange] at hsp
    refine ⟨e16.valid hsp.1, ?_⟩
    rw [e16.eval env hsp.1, hsp.2]
    simp [TM.initConfig, eq_comm]
  · intro i hi
    have hi' : i < (List.finRange W1).length := by simpa [buildList_length] using hi
    have hsp := buildList_spec (List.finRange W1) (fun i s => s.addConst (decide (i.val == 0)))
      (fun (a : Fin W1) s g => DagState.ValidRef s g ∧ s.eval env g = decide (a.val = 0))
      (fun _ s => DagState.extends_addConst s _)
      (fun _ {_ _ _} hExt h => ⟨hExt.valid h.1, by rw [hExt.eval env h.1, h.2]⟩)
      (fun a s => ⟨DagState.addConst_valid s _, by rw [DagState.eval_addConst]; simp⟩)
      r1.1 i hi'
    simp only [List.getElem_finRange] at hsp
    refine ⟨e26.valid hsp.1, ?_⟩
    rw [e26.eval env hsp.1, hsp.2]
    simp [TM.initConfig, eq_comm]
  · intro i hi
    have hi' : i < (List.finRange W2).length := by simpa [buildList_length] using hi
    have hsp := buildList_spec (List.finRange W2) (fun i s => s.addConst (decide (i.val == 0)))
      (fun (a : Fin W2) s g => DagState.ValidRef s g ∧ s.eval env g = decide (a.val = 0))
      (fun _ s => DagState.extends_addConst s _)
      (fun _ {_ _ _} hExt h => ⟨hExt.valid h.1, by rw [hExt.eval env h.1, h.2]⟩)
      (fun a s => ⟨DagState.addConst_valid s _, by rw [DagState.eval_addConst]; simp⟩)
      r2.1 i hi'
    simp only [List.getElem_finRange] at hsp
    refine ⟨e36.valid hsp.1, ?_⟩
    rw [e36.eval env hsp.1, hsp.2]
    simp [TM.initConfig, eq_comm]
  · intro i hi
    have hi' : i < (List.finRange W3).length := by simpa [buildList_length] using hi
    have hsp := buildList_spec (List.finRange W3) (fun i s => s.addConst (decide (i.val == 0)))
      (fun (a : Fin W3) s g => DagState.ValidRef s g ∧ s.eval env g = decide (a.val = 0))
      (fun _ s => DagState.extends_addConst s _)
      (fun _ {_ _ _} hExt h => ⟨hExt.valid h.1, by rw [hExt.eval env h.1, h.2]⟩)
      (fun a s => ⟨DagState.addConst_valid s _, by rw [DagState.eval_addConst]; simp⟩)
      r3.1 i hi'
    simp only [List.getElem_finRange] at hsp
    refine ⟨e46.valid hsp.1, ?_⟩
    rw [e46.eval env hsp.1, hsp.2]
    simp [TM.initConfig, eq_comm]
  · intro i hi
    have hi' : i < (List.finRange W1).length := by simpa [buildList_length] using hi
    let P5 : Fin W1 → DagState (Fin (n + m)) → Nat × Nat → Prop := fun a s p =>
      DagState.ValidRef s p.1 ∧ DagState.ValidRef s p.2 ∧
      decodeCell (s.eval env p.1, s.eval env p.2) =
        (List.ofFn (fun j : Fin n => env ⟨j.val, Nat.lt_add_right m j.isLt⟩))[a.val]?
    have hsp := buildList_spec (List.finRange W1)
      (fun i s =>
        if hi : i.val < n then
          let (sa, a) := s.addConst true
          let (sb, b) := sa.addVar ⟨i.val, Nat.lt_add_right m hi⟩
          (sb, (a, b))
        else
          let (sa, a) := s.addConst false
          let (sb, b) := sa.addConst false
          (sb, (a, b)))
      P5
      (fun i s => by
        split
        · exact (DagState.extends_addConst s true).trans (DagState.extends_addVar _ _)
        · exact (DagState.extends_addConst s false).trans (DagState.extends_addConst _ false))
      (fun _ {_ _ p} hExt h => ⟨hExt.valid h.1, hExt.valid h.2.1, by
        dsimp only [P5] at h ⊢
        rw [hExt.eval env h.1, hExt.eval env h.2.1]; exact h.2.2⟩)
      (fun a s => by
        dsimp only [P5]
        by_cases ha : a.val < n
        · simp only [dif_pos ha]
          have hv1 : DagState.ValidRef (s.addConst true).1 (s.addConst true).2 :=
            DagState.addConst_valid s true
          have hv1' : DagState.ValidRef ((s.addConst true).1.addVar ⟨a.val, Nat.lt_add_right m ha⟩).1
              (s.addConst true).2 :=
            (DagState.extends_addVar _ _).valid hv1
          refine ⟨hv1', DagState.addVar_valid _ _, ?_⟩
          rw [(DagState.extends_addVar _ _).eval env hv1, DagState.eval_addConst,
              DagState.eval_addVar]
          simp [decodeCell, ha]
        · simp only [dif_neg ha]
          have hv1 : DagState.ValidRef (s.addConst false).1 (s.addConst false).2 :=
            DagState.addConst_valid s false
          have hv1' : DagState.ValidRef ((s.addConst false).1.addConst false).1
              (s.addConst false).2 :=
            (DagState.extends_addConst _ false).valid hv1
          refine ⟨hv1', DagState.addConst_valid _ _, ?_⟩
          rw [(DagState.extends_addConst _ false).eval env hv1, DagState.eval_addConst,
              DagState.eval_addConst]
          have hge : (List.ofFn (fun j : Fin n => env ⟨j.val, Nat.lt_add_right m j.isLt⟩)).length ≤ a.val := by
            simp; omega
          simp [decodeCell, List.getElem?_eq_none hge])
      r4.1 i hi'
    simp only [List.getElem_finRange] at hsp
    refine ⟨e56.valid hsp.1, e56.valid hsp.2.1, ?_⟩
    rw [e56.eval env hsp.1, e56.eval env hsp.2.1]
    exact hsp.2.2
  · intro i hi
    have hi' : i < (List.finRange W2).length := by simpa [buildList_length] using hi
    let P6 : Fin W2 → DagState (Fin (n + m)) → Nat × Nat → Prop := fun _ s p =>
      DagState.ValidRef s p.1 ∧ DagState.ValidRef s p.2 ∧
      decodeCell (s.eval env p.1, s.eval env p.2) = none
    have hsp := buildList_spec (List.finRange W2)
      (fun _ s =>
        let (sa, a) := s.addConst false
        let (sb, b) := sa.addConst false
        (sb, (a, b)))
      P6
      (fun _ s => (DagState.extends_addConst s false).trans (DagState.extends_addConst _ false))
      (fun _ {_ _ p} hExt h => ⟨hExt.valid h.1, hExt.valid h.2.1, by
        dsimp only [P6] at h ⊢
        rw [hExt.eval env h.1, hExt.eval env h.2.1]; exact h.2.2⟩)
      (fun _ s => by
        have hv1 : DagState.ValidRef (s.addConst false).1 (s.addConst false).2 :=
          DagState.addConst_valid s false
        have hv1' : DagState.ValidRef ((s.addConst false).1.addConst false).1
            (s.addConst false).2 :=
          (DagState.extends_addConst _ false).valid hv1
        refine ⟨hv1', DagState.addConst_valid _ _, ?_⟩
        rw [(DagState.extends_addConst _ false).eval env hv1, DagState.eval_addConst,
            DagState.eval_addConst]
        rfl)
      r5.1 i hi'
    exact hsp

theorem initTMGates_size_le (M : TM) (T n m : Nat) :
    (initTMGates M T n m).1.builder.size ≤
      (M.extraStates + 1) + 3 * max n (T + 2) + 4 * (T + 2) := by
  dsimp only [initTMGates]
  let W1 := max n (T + 2)
  let W2 := T + 2
  let W3 := T + 2
  let Q := M.extraStates + 1
  let s0 : DagState (Fin (n + m)) := ⟨BoolBuilder.empty (Fin (n + m))⟩
  let r1 := buildList (List.finRange Q) (fun q s => s.addConst (decide (q.val == 0))) s0
  let r2 := buildList (List.finRange W1) (fun i s => s.addConst (decide (i.val == 0))) r1.1
  let r3 := buildList (List.finRange W2) (fun i s => s.addConst (decide (i.val == 0))) r2.1
  let r4 := buildList (List.finRange W3) (fun i s => s.addConst (decide (i.val == 0))) r3.1
  let r5 := buildList (List.finRange W1) (fun i s =>
    if hi : i.val < n then
      let (sa, a) := s.addConst true
      let (sb, b) := sa.addVar ⟨i.val, Nat.lt_add_right m hi⟩
      (sb, (a, b))
    else
      let (sa, a) := s.addConst false
      let (sb, b) := sa.addConst false
      (sb, (a, b))) r4.1
  let r6 := buildList (List.finRange W2) (fun _ s =>
    let (sa, a) := s.addConst false
    let (sb, b) := sa.addConst false
    (sb, (a, b))) r5.1
  have h1 : r1.1.builder.size ≤ s0.builder.size + Q * 1 := by
    simpa [r1, List.length_finRange] using buildList_size_le (List.finRange Q)
      (fun q s => s.addConst (decide (q.val == 0))) 1
      (fun _ s => by rw [DagState.addConst_size]; exact Nat.le_refl _) s0
  have h2 : r2.1.builder.size ≤ r1.1.builder.size + W1 * 1 := by
    simpa [r2, List.length_finRange] using buildList_size_le (List.finRange W1)
      (fun i s => s.addConst (decide (i.val == 0))) 1
      (fun _ s => by rw [DagState.addConst_size]; exact Nat.le_refl _) r1.1
  have h3 : r3.1.builder.size ≤ r2.1.builder.size + W2 * 1 := by
    simpa [r3, List.length_finRange] using buildList_size_le (List.finRange W2)
      (fun i s => s.addConst (decide (i.val == 0))) 1
      (fun _ s => by rw [DagState.addConst_size]; exact Nat.le_refl _) r2.1
  have h4 : r4.1.builder.size ≤ r3.1.builder.size + W3 * 1 := by
    simpa [r4, List.length_finRange] using buildList_size_le (List.finRange W3)
      (fun i s => s.addConst (decide (i.val == 0))) 1
      (fun _ s => by rw [DagState.addConst_size]; exact Nat.le_refl _) r3.1
  have h5 : r5.1.builder.size ≤ r4.1.builder.size + W1 * 2 := by
    simpa [r5, List.length_finRange] using buildList_size_le (List.finRange W1)
      (fun i s =>
        if hi : i.val < n then
          let (sa, a) := s.addConst true
          let (sb, b) := sa.addVar ⟨i.val, Nat.lt_add_right m hi⟩
          (sb, (a, b))
        else
          let (sa, a) := s.addConst false
          let (sb, b) := sa.addConst false
          (sb, (a, b)))
      2 (fun i s => by
        split
        · simp only [DagState.addVar_size, DagState.addConst_size]; omega
        · simp only [DagState.addConst_size]; omega) r4.1
  have h6 : r6.1.builder.size ≤ r5.1.builder.size + W2 * 2 := by
    simpa [r6, List.length_finRange] using buildList_size_le (List.finRange W2)
      (fun _ s =>
        let (sa, a) := s.addConst false
        let (sb, b) := sa.addConst false
        (sb, (a, b)))
      2 (fun _ s => by simp only [DagState.addConst_size]; omega) r5.1
  have hs0 : s0.builder.size = 0 := rfl
  change r6.1.builder.size ≤ Q + 3 * W1 + 4 * W2
  omega

private theorem list_any_eq_finRange_any {α : Type} (l : List α) (W : Nat) (hlen : l.length = W)
    (p : α → Bool) (q : Fin W → Bool)
    (h : ∀ i (hi : i < W), p (l[i]'(by omega)) = q ⟨i, hi⟩) :
    l.any p = (List.finRange W).any q := by
  have hiff : l.any p = true ↔ (List.finRange W).any q = true := by
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨a, ha, hpa⟩
      rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
      have hiW : i < W := by omega
      exact ⟨⟨i, hiW⟩, List.mem_finRange _, by rw [← h i hiW]; exact hpa⟩
    · rintro ⟨i, _, hqi⟩
      refine ⟨l[i.val]'(by omega), List.getElem_mem _, ?_⟩
      rw [h i.val i.isLt]
      exact hqi
  cases hl : l.any p <;> cases hq : (List.finRange W).any q <;> simp_all

private theorem any_finRange_eq_at (W k : Nat) (hk : k < W) (f g : Fin W → Bool)
    (h : ∀ i : Fin W, g i = (decide (k = i.val) && f i)) :
    (List.finRange W).any g = f ⟨k, hk⟩ := by
  by_cases hfk : f ⟨k, hk⟩ = true
  · rw [hfk, List.any_eq_true]
    refine ⟨⟨k, hk⟩, List.mem_finRange _, ?_⟩
    rw [h ⟨k, hk⟩]
    simp [hfk]
  · cases hfk' : f ⟨k, hk⟩
    · cases hany : (List.finRange W).any g
      · rfl
      · rw [List.any_eq_true] at hany
        rcases hany with ⟨i, _, hi⟩
        rw [h i] at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        have hik : i = ⟨k, hk⟩ := Fin.ext hi.1.symm
        subst hik
        rw [hi.2] at hfk'
        cases hfk'
    · exact False.elim (hfk hfk')

/-- Read the cell under `head` on `tape`. -/
def readTapeGates {V : Type} (s : DagState V) (head : List Nat) (tape : List (Nat × Nat)) :
    DagState V × (Nat × Nat) :=
  let r1 := buildList (List.finRange head.length)
    (fun i s => s.addAnd (head[i.val]'i.isLt) (tape[i.val]?.getD (0, 0)).1) s
  let r2 := buildList (List.finRange head.length)
    (fun i s => s.addAnd (head[i.val]'i.isLt) (tape[i.val]?.getD (0, 0)).2) r1.1
  let r3 := r2.1.addOrList r1.2
  let r4 := r3.1.addOrList r2.2
  (r4.1, (r3.2, r4.2))

theorem readTapeGates_extends {V : Type} (s : DagState V) (head : List Nat) (tape : List (Nat × Nat)) :
    DagState.Extends s (readTapeGates s head tape).1 := by
  dsimp only [readTapeGates]
  exact (buildList_extends _ _ (fun _ s => DagState.extends_addAnd s _ _) s).trans
    ((buildList_extends _ _ (fun _ s => DagState.extends_addAnd s _ _) _).trans
      ((DagState.extends_addOrList _ _).trans (DagState.extends_addOrList _ _)))

theorem readTapeGates_size_le {V : Type} (s : DagState V) (head : List Nat) (tape : List (Nat × Nat)) :
    (readTapeGates s head tape).1.builder.size ≤ s.builder.size + 4 * head.length + 2 := by
  dsimp only [readTapeGates]
  let r1 := buildList (List.finRange head.length)
    (fun i s => s.addAnd (head[i.val]'i.isLt) (tape[i.val]?.getD (0, 0)).1) s
  let r2 := buildList (List.finRange head.length)
    (fun i s => s.addAnd (head[i.val]'i.isLt) (tape[i.val]?.getD (0, 0)).2) r1.1
  let r3 := r2.1.addOrList r1.2
  let r4 := r3.1.addOrList r2.2
  have h1 : r1.1.builder.size ≤ s.builder.size + head.length * 1 := by
    simpa [r1, List.length_finRange] using buildList_size_le (List.finRange head.length)
      (fun i s => s.addAnd (head[i.val]'i.isLt) (tape[i.val]?.getD (0, 0)).1) 1
      (fun _ s => by rw [DagState.addAnd_size]; exact Nat.le_refl _) s
  have h2 : r2.1.builder.size ≤ r1.1.builder.size + head.length * 1 := by
    simpa [r2, List.length_finRange] using buildList_size_le (List.finRange head.length)
      (fun i s => s.addAnd (head[i.val]'i.isLt) (tape[i.val]?.getD (0, 0)).2) 1
      (fun _ s => by rw [DagState.addAnd_size]; exact Nat.le_refl _) r1.1
  have h3 : r3.1.builder.size = r2.1.builder.size + r1.2.length + 1 :=
    DagState.addOrList_size r2.1 r1.2
  have h4 : r4.1.builder.size = r3.1.builder.size + r2.2.length + 1 :=
    DagState.addOrList_size r3.1 r2.2
  have hl1 : r1.2.length = head.length := by simp [r1, buildList_length]
  have hl2 : r2.2.length = head.length := by simp [r2, buildList_length]
  change r4.1.builder.size ≤ s.builder.size + 4 * head.length + 2
  omega

theorem readTapeGates_valid {V : Type} (s : DagState V) (head : List Nat) (tape : List (Nat × Nat)) :
    DagState.ValidRef (readTapeGates s head tape).1 (readTapeGates s head tape).2.1 ∧
    DagState.ValidRef (readTapeGates s head tape).1 (readTapeGates s head tape).2.2 := by
  dsimp only [readTapeGates]
  exact ⟨(DagState.extends_addOrList _ _).valid (DagState.addOrList_valid _ _),
         DagState.addOrList_valid _ _⟩

theorem eval_readTapeGates {V : Type} (s : DagState V) (head : List Nat) (tape : List (Nat × Nat))
    (env : V → Bool) (hlen : head.length = tape.length) (k : Nat) (hk : k < head.length)
    (cTape : Nat → Cell)
    (hHead : ∀ i (hi : i < head.length),
      DagState.ValidRef s (head[i]'hi) ∧ s.eval env (head[i]'hi) = decide (k = i))
    (hTape : ∀ i (hi : i < tape.length),
      DagState.ValidRef s (tape[i]'hi).1 ∧ DagState.ValidRef s (tape[i]'hi).2 ∧
      decodeCell (s.eval env (tape[i]'hi).1, s.eval env (tape[i]'hi).2) = cTape i) :
    decodeCell
      ((readTapeGates s head tape).1.eval env (readTapeGates s head tape).2.1,
       (readTapeGates s head tape).1.eval env (readTapeGates s head tape).2.2) = cTape k := by
  dsimp only [readTapeGates]
  let f1 := fun (i : Fin head.length) (st : DagState V) =>
    st.addAnd (head[i.val]'i.isLt) (tape[i.val]?.getD (0, 0)).1
  let f2 := fun (i : Fin head.length) (st : DagState V) =>
    st.addAnd (head[i.val]'i.isLt) (tape[i.val]?.getD (0, 0)).2
  let r1 := buildList (List.finRange head.length) f1 s
  let r2 := buildList (List.finRange head.length) f2 r1.1
  let r3 := r2.1.addOrList r1.2
  let r4 := r3.1.addOrList r2.2
  have e1 : DagState.Extends s r1.1 :=
    buildList_extends _ f1 (fun _ st => DagState.extends_addAnd st _ _) s
  have e2 : DagState.Extends r1.1 r2.1 :=
    buildList_extends _ f2 (fun _ st => DagState.extends_addAnd st _ _) r1.1
  have e12 : DagState.Extends s r2.1 := e1.trans e2
  have e3 : DagState.Extends r2.1 r3.1 := DagState.extends_addOrList _ _
  have e4 : DagState.Extends r3.1 r4.1 := DagState.extends_addOrList _ _
  have hTapeGet : ∀ i (hi : i < tape.length), tape[i]?.getD (0, 0) = tape[i]'hi := by
    intro i hi; simp [List.getElem?_eq_getElem hi]
  have hr1Spec : ∀ i (hi : i < r1.2.length),
      DagState.ValidRef r2.1 (r1.2[i]'hi) ∧
      r2.1.eval env (r1.2[i]'hi) =
        (decide (k = i) && s.eval env (tape[i]'(by rw [← hlen]; simpa [r1, buildList_length] using hi)).1) := by
    intro i hi
    have hi' : i < (List.finRange head.length).length := by simpa [r1, buildList_length] using hi
    have hiL : i < head.length := by simpa using hi'
    let P1 : Fin head.length → DagState V → Nat → Prop := fun a st g =>
      DagState.ValidRef st g ∧
      st.eval env g = (decide (k = a.val) && s.eval env (tape[a.val]'(by omega)).1)
    have hsp := buildList_spec_from (List.finRange head.length) f1 P1
      (fun _ st => DagState.extends_addAnd st _ _)
      (fun _ {_ _ _} hExt h => ⟨hExt.valid h.1, by dsimp only [P1] at h ⊢; rw [hExt.eval env h.1, h.2]⟩)
      s
      (fun a st hExt => by
        dsimp only [P1, f1]
        have haT : a.val < tape.length := by omega
        rw [hTapeGet a.val haT]
        have vh := hExt.valid (hHead a.val a.isLt).1
        have vt := hExt.valid (hTape a.val haT).1
        refine ⟨DagState.addAnd_valid st _ _, ?_⟩
        rw [DagState.eval_addAnd st _ _ vh vt, hExt.eval env (hHead a.val a.isLt).1,
            hExt.eval env (hTape a.val haT).1, (hHead a.val a.isLt).2])
      s (DagState.Extends.refl s) i hi'
    simp only [P1, List.getElem_finRange, Fin.val_cast] at hsp
    exact ⟨e2.valid hsp.1, by rw [e2.eval env hsp.1, hsp.2]⟩
  have hr2Spec : ∀ i (hi : i < r2.2.length),
      DagState.ValidRef r3.1 (r2.2[i]'hi) ∧
      r3.1.eval env (r2.2[i]'hi) =
        (decide (k = i) && s.eval env (tape[i]'(by rw [← hlen]; simpa [r2, buildList_length] using hi)).2) := by
    intro i hi
    have hi' : i < (List.finRange head.length).length := by simpa [r2, buildList_length] using hi
    have hiL : i < head.length := by simpa using hi'
    let P2 : Fin head.length → DagState V → Nat → Prop := fun a st g =>
      DagState.ValidRef st g ∧
      st.eval env g = (decide (k = a.val) && s.eval env (tape[a.val]'(by omega)).2)
    have hsp := buildList_spec_from (List.finRange head.length) f2 P2
      (fun _ st => DagState.extends_addAnd st _ _)
      (fun _ {_ _ _} hExt h => ⟨hExt.valid h.1, by dsimp only [P2] at h ⊢; rw [hExt.eval env h.1, h.2]⟩)
      s
      (fun a st hExt => by
        dsimp only [P2, f2]
        have haT : a.val < tape.length := by omega
        rw [hTapeGet a.val haT]
        have vh := hExt.valid (hHead a.val a.isLt).1
        have vt := hExt.valid (hTape a.val haT).2.1
        refine ⟨DagState.addAnd_valid st _ _, ?_⟩
        rw [DagState.eval_addAnd st _ _ vh vt, hExt.eval env (hHead a.val a.isLt).1,
            hExt.eval env (hTape a.val haT).2.1, (hHead a.val a.isLt).2])
      r1.1 e1 i hi'
    simp only [P2, List.getElem_finRange, Fin.val_cast] at hsp
    exact ⟨e3.valid hsp.1, by rw [e3.eval env hsp.1, hsp.2]⟩
  have hr3Valid : DagState.ValidRef r3.1 r3.2 := DagState.addOrList_valid r2.1 r1.2
  have hr3Eval : r4.1.eval env r3.2 = s.eval env (tape[k]'(by omega)).1 := by
    rw [e4.eval env hr3Valid]
    have h1 := DagState.eval_addOrList r2.1 r1.2
      (fun g hg => by
        rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
        exact (hr1Spec i hi).1) env
    rw [h1]
    have hany : r1.2.any (fun g => r2.1.eval env g) =
        (List.finRange head.length).any (fun i : Fin head.length =>
          decide (k = i.val) && s.eval env (tape[i.val]'(by omega)).1) :=
      list_any_eq_finRange_any r1.2 head.length (by simp [r1, buildList_length]) _ _
        (fun i hi => (hr1Spec i (by simp [r1, buildList_length]; exact hi)).2)
    rw [hany, any_finRange_eq_at head.length k hk _ _ (fun _ => rfl)]
  have hr4Eval : r4.1.eval env r4.2 = s.eval env (tape[k]'(by omega)).2 := by
    have h1 := DagState.eval_addOrList r3.1 r2.2
      (fun g hg => by
        rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
        exact (hr2Spec i hi).1) env
    rw [h1]
    have hany : r2.2.any (fun g => r3.1.eval env g) =
        (List.finRange head.length).any (fun i : Fin head.length =>
          decide (k = i.val) && s.eval env (tape[i.val]'(by omega)).2) :=
      list_any_eq_finRange_any r2.2 head.length (by simp [r2, buildList_length]) _ _
        (fun i hi => (hr2Spec i (by simp [r2, buildList_length]; exact hi)).2)
    rw [hany, any_finRange_eq_at head.length k hk _ _ (fun _ => rfl)]
  change decodeCell (r4.1.eval env r3.2, r4.1.eval env r4.2) = cTape k
  rw [hr3Eval, hr4Eval]
  exact (hTape k (by omega)).2.2

/-- Read the read-only witness tape of length `m` under `head3`. -/
def readTape3Gates (n m : Nat) (s : DagState (Fin (n + m))) (head3 : List Nat) :
    DagState (Fin (n + m)) × (Nat × Nat) :=
  let r1 := buildList (List.finRange head3.length) (fun i st =>
    if i.val < m then (st, head3[i.val]'i.isLt) else st.addConst false) s
  let r2 := buildList (List.finRange head3.length) (fun i st =>
    if hi : i.val < m then
      let (sa, v) := st.addVar ⟨n + i.val, by omega⟩
      sa.addAnd (head3[i.val]'i.isLt) v
    else st.addConst false) r1.1
  let r3 := r2.1.addOrList r1.2
  let r4 := r3.1.addOrList r2.2
  (r4.1, (r3.2, r4.2))

theorem readTape3Gates_extends (n m : Nat) (s : DagState (Fin (n + m))) (head3 : List Nat) :
    DagState.Extends s (readTape3Gates n m s head3).1 := by
  dsimp only [readTape3Gates]
  exact (buildList_extends _ _ (fun i st => by
      split
      · exact DagState.Extends.refl st
      · exact DagState.extends_addConst st false) s).trans
    ((buildList_extends _ _ (fun i st => by
      split
      · exact (DagState.extends_addVar st _).trans (DagState.extends_addAnd _ _ _)
      · exact DagState.extends_addConst st false) _).trans
      ((DagState.extends_addOrList _ _).trans (DagState.extends_addOrList _ _)))

theorem readTape3Gates_size_le (n m : Nat) (s : DagState (Fin (n + m))) (head3 : List Nat) :
    (readTape3Gates n m s head3).1.builder.size ≤ s.builder.size + 5 * head3.length + 2 := by
  dsimp only [readTape3Gates]
  let r1 := buildList (List.finRange head3.length) (fun i st =>
    if i.val < m then (st, head3[i.val]'i.isLt) else st.addConst false) s
  let r2 := buildList (List.finRange head3.length) (fun i st =>
    if hi : i.val < m then
      let (sa, v) := st.addVar ⟨n + i.val, by omega⟩
      sa.addAnd (head3[i.val]'i.isLt) v
    else st.addConst false) r1.1
  let r3 := r2.1.addOrList r1.2
  let r4 := r3.1.addOrList r2.2
  have h1 : r1.1.builder.size ≤ s.builder.size + head3.length * 1 := by
    simpa [r1, List.length_finRange] using buildList_size_le (List.finRange head3.length)
      (fun i st => if i.val < m then (st, head3[i.val]'i.isLt) else st.addConst false) 1
      (fun _ st => by split; exact Nat.le_succ _; rw [DagState.addConst_size]; exact Nat.le_refl _) s
  let f2 : Fin head3.length → DagState (Fin (n + m)) → DagState (Fin (n + m)) × Nat :=
    fun i st =>
      if hi : i.val < m then
        let (sa, v) := st.addVar ⟨n + i.val, by omega⟩
        sa.addAnd (head3[i.val]'i.isLt) v
      else st.addConst false
  have h2_raw := buildList_size_le (List.finRange head3.length) f2 2
    (fun i st => by
      dsimp only [f2]
      by_cases hi : i.val < m
      · rw [dif_pos hi, DagState.addAnd_size, DagState.addVar_size]; omega
      · rw [dif_neg hi, DagState.addConst_size]; omega) r1.1
  have h2 : r2.1.builder.size ≤ r1.1.builder.size + head3.length * 2 := by
    simpa [r2, f2, List.length_finRange] using h2_raw
  have h3 : r3.1.builder.size = r2.1.builder.size + r1.2.length + 1 :=
    DagState.addOrList_size r2.1 r1.2
  have h4 : r4.1.builder.size = r3.1.builder.size + r2.2.length + 1 :=
    DagState.addOrList_size r3.1 r2.2
  have hl1 : r1.2.length = head3.length := by simp [r1, buildList_length]
  have hl2 : r2.2.length = head3.length := by simp [r2, buildList_length]
  change r4.1.builder.size ≤ s.builder.size + 5 * head3.length + 2
  omega

theorem readTape3Gates_valid (n m : Nat) (s : DagState (Fin (n + m))) (head3 : List Nat) :
    DagState.ValidRef (readTape3Gates n m s head3).1 (readTape3Gates n m s head3).2.1 ∧
    DagState.ValidRef (readTape3Gates n m s head3).1 (readTape3Gates n m s head3).2.2 := by
  dsimp only [readTape3Gates]
  exact ⟨(DagState.extends_addOrList _ _).valid (DagState.addOrList_valid _ _),
         DagState.addOrList_valid _ _⟩

theorem eval_readTape3Gates (n m : Nat) (s : DagState (Fin (n + m))) (head3 : List Nat)
    (env : Fin (n + m) → Bool) (k : Nat) (hk : k < head3.length)
    (hHead : ∀ i (hi : i < head3.length),
      DagState.ValidRef s (head3[i]'hi) ∧ s.eval env (head3[i]'hi) = decide (k = i)) :
    let w : BitString := List.ofFn (fun j : Fin m => env ⟨n + j.val, by omega⟩)
    decodeCell
      ((readTape3Gates n m s head3).1.eval env (readTape3Gates n m s head3).2.1,
       (readTape3Gates n m s head3).1.eval env (readTape3Gates n m s head3).2.2) = w[k]? := by
  dsimp only [readTape3Gates]
  let f1 := fun (i : Fin head3.length) (st : DagState (Fin (n + m))) =>
    if i.val < m then (st, head3[i.val]'i.isLt) else st.addConst false
  let f2 := fun (i : Fin head3.length) (st : DagState (Fin (n + m))) =>
    if hi : i.val < m then
      let (sa, v) := st.addVar ⟨n + i.val, by omega⟩
      sa.addAnd (head3[i.val]'i.isLt) v
    else st.addConst false
  let r1 := buildList (List.finRange head3.length) f1 s
  let r2 := buildList (List.finRange head3.length) f2 r1.1
  let r3 := r2.1.addOrList r1.2
  let r4 := r3.1.addOrList r2.2
  have e1 : DagState.Extends s r1.1 :=
    buildList_extends _ f1 (fun _ st => by
      dsimp only [f1]; split; exact DagState.Extends.refl st; exact DagState.extends_addConst st false) s
  have e2 : DagState.Extends r1.1 r2.1 :=
    buildList_extends _ f2 (fun _ st => by
      dsimp only [f2]; split
      · exact (DagState.extends_addVar st _).trans (DagState.extends_addAnd _ _ _)
      · exact DagState.extends_addConst st false) r1.1
  have e3 : DagState.Extends r2.1 r3.1 := DagState.extends_addOrList _ _
  have e4 : DagState.Extends r3.1 r4.1 := DagState.extends_addOrList _ _
  have hr1Spec : ∀ i (hi : i < r1.2.length),
      DagState.ValidRef r2.1 (r1.2[i]'hi) ∧
      r2.1.eval env (r1.2[i]'hi) = (decide (k = i) && decide (i < m)) := by
    intro i hi
    have hi' : i < (List.finRange head3.length).length := by simpa [r1, buildList_length] using hi
    let P1 : Fin head3.length → DagState (Fin (n + m)) → Nat → Prop := fun a st g =>
      DagState.ValidRef st g ∧ st.eval env g = (decide (k = a.val) && decide (a.val < m))
    have hsp := buildList_spec_from (List.finRange head3.length) f1 P1
      (fun _ st => by
        dsimp only [f1]; split; exact DagState.Extends.refl st; exact DagState.extends_addConst st false)
      (fun _ {_ _ _} hExt h => ⟨hExt.valid h.1, by dsimp only [P1] at h ⊢; rw [hExt.eval env h.1, h.2]⟩)
      s
      (fun a st hExt => by
        dsimp only [P1, f1]
        by_cases ham : a.val < m
        · simp only [if_pos ham]
          refine ⟨hExt.valid (hHead a.val a.isLt).1, ?_⟩
          rw [hExt.eval env (hHead a.val a.isLt).1, (hHead a.val a.isLt).2]
          simp [ham]
        · simp only [if_neg ham]
          refine ⟨DagState.addConst_valid st false, ?_⟩
          rw [DagState.eval_addConst]
          simp [ham])
      s (DagState.Extends.refl s) i hi'
    simp only [P1, List.getElem_finRange, Fin.val_cast] at hsp
    exact ⟨e2.valid hsp.1, by rw [e2.eval env hsp.1, hsp.2]⟩
  have hr2Spec : ∀ i (hi : i < r2.2.length),
      DagState.ValidRef r3.1 (r2.2[i]'hi) ∧
      r3.1.eval env (r2.2[i]'hi) =
        (decide (k = i) &&
          if him : i < m then env ⟨n + i, by omega⟩ else false) := by
    intro i hi
    have hi' : i < (List.finRange head3.length).length := by simpa [r2, buildList_length] using hi
    let P2 : Fin head3.length → DagState (Fin (n + m)) → Nat → Prop := fun a st g =>
      DagState.ValidRef st g ∧
      st.eval env g = (decide (k = a.val) && if ham : a.val < m then env ⟨n + a.val, by omega⟩ else false)
    have hsp := buildList_spec_from (List.finRange head3.length) f2 P2
      (fun _ st => by
        dsimp only [f2]; split
        · exact (DagState.extends_addVar st _).trans (DagState.extends_addAnd _ _ _)
        · exact DagState.extends_addConst st false)
      (fun _ {_ _ _} hExt h => ⟨hExt.valid h.1, by dsimp only [P2] at h ⊢; rw [hExt.eval env h.1, h.2]⟩)
      s
      (fun a st hExt => by
        dsimp only [P2, f2]
        by_cases ham : a.val < m
        · simp only [dif_pos ham]
          have hExt' := hExt.trans (DagState.extends_addVar st ⟨n + a.val, by omega⟩)
          have h1 := hExt'.valid (hHead a.val a.isLt).1
          have h2 := DagState.addVar_valid st ⟨n + a.val, by omega⟩
          refine ⟨DagState.addAnd_valid _ _ _, ?_⟩
          rw [DagState.eval_addAnd _ _ _ h1 h2,
              hExt'.eval env (hHead a.val a.isLt).1,
              (hHead a.val a.isLt).2, DagState.eval_addVar]
        · simp only [dif_neg ham]
          refine ⟨DagState.addConst_valid st false, ?_⟩
          rw [DagState.eval_addConst]
          simp)
      r1.1 e1 i hi'
    simp only [P2, List.getElem_finRange, Fin.val_cast] at hsp
    exact ⟨e3.valid hsp.1, by rw [e3.eval env hsp.1, hsp.2]⟩
  have hr3Valid : DagState.ValidRef r3.1 r3.2 := DagState.addOrList_valid r2.1 r1.2
  have hr3Eval : r4.1.eval env r3.2 = decide (k < m) := by
    rw [e4.eval env hr3Valid]
    have h1 := DagState.eval_addOrList r2.1 r1.2
      (fun g hg => by
        rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
        exact (hr1Spec i hi).1) env
    rw [h1]
    have hany : r1.2.any (fun g => r2.1.eval env g) =
        (List.finRange head3.length).any (fun i : Fin head3.length =>
          decide (k = i.val) && decide (i.val < m)) :=
      list_any_eq_finRange_any r1.2 head3.length (by simp [r1, buildList_length]) _ _
        (fun i hi => (hr1Spec i (by simp [r1, buildList_length]; exact hi)).2)
    rw [hany, any_finRange_eq_at head3.length k hk _ _ (fun _ => rfl)]
  have hr4Eval : r4.1.eval env r4.2 =
      if hkm : k < m then env ⟨n + k, by omega⟩ else false := by
    have h1 := DagState.eval_addOrList r3.1 r2.2
      (fun g hg => by
        rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
        exact (hr2Spec i hi).1) env
    rw [h1]
    have hany : r2.2.any (fun g => r3.1.eval env g) =
        (List.finRange head3.length).any (fun i : Fin head3.length =>
          decide (k = i.val) && if him : i.val < m then env ⟨n + i.val, by omega⟩ else false) :=
      list_any_eq_finRange_any r2.2 head3.length (by simp [r2, buildList_length]) _ _
        (fun i hi => (hr2Spec i (by simp [r2, buildList_length]; exact hi)).2)
    rw [hany, any_finRange_eq_at head3.length k hk _ _ (fun _ => rfl)]
  change decodeCell (r4.1.eval env r3.2, r4.1.eval env r4.2) = _
  rw [hr3Eval, hr4Eval]
  by_cases hkm : k < m
  · simp [decodeCell, hkm]
  · simp [decodeCell, hkm]

/-- Update a one-hot head position vector of length `W` given direction gate `dir`. -/
def updateHeadGates {V : Type} (s : DagState V) (head : List Nat) (dir : Nat) :
    DagState V × List Nat :=
  let (s1, ndir) := s.addNot dir
  buildList (List.finRange head.length) (fun i st =>
    if h0 : i.val = 0 then
      if h1 : 1 < head.length then
        let (sa, or01) := st.addOr (head[0]'(by omega)) (head[1]'h1)
        sa.addAnd or01 ndir
      else
        (st, head[0]'(by omega))
    else if h2 : i.val + 1 < head.length then
      let (sa, aL) := st.addAnd (head[i.val - 1]'(by omega)) dir
      let (sb, aR) := sa.addAnd (head[i.val + 1]'h2) ndir
      sb.addOr aL aR
    else
      st.addAnd (head[i.val - 1]'(by omega)) dir) s1

theorem updateHeadGates_length {V : Type} (s : DagState V) (head : List Nat) (dir : Nat) :
    (updateHeadGates s head dir).2.length = head.length := by
  simp [updateHeadGates, buildList_length]

theorem updateHeadGates_extends {V : Type} (s : DagState V) (head : List Nat) (dir : Nat) :
    DagState.Extends s (updateHeadGates s head dir).1 := by
  dsimp only [updateHeadGates]
  refine (DagState.extends_addNot s dir).trans ?_
  exact buildList_extends _ _ (fun i st => by
    by_cases h0 : i.val = 0
    · by_cases h1 : 1 < head.length
      · simp only [dif_pos h0, dif_pos h1]
        exact (DagState.extends_addOr _ _ _).trans (DagState.extends_addAnd _ _ _)
      · simp only [dif_pos h0, dif_neg h1]
        exact DagState.Extends.refl st
    · by_cases h2 : i.val + 1 < head.length
      · simp only [dif_neg h0, dif_pos h2]
        exact (DagState.extends_addAnd _ _ _).trans
          ((DagState.extends_addAnd _ _ _).trans (DagState.extends_addOr _ _ _))
      · simp only [dif_neg h0, dif_neg h2]
        exact DagState.extends_addAnd _ _ _) _

theorem updateHeadGates_size_le {V : Type} (s : DagState V) (head : List Nat) (dir : Nat) :
    (updateHeadGates s head dir).1.builder.size ≤ s.builder.size + 1 + 3 * head.length := by
  dsimp only [updateHeadGates]
  let r0 := s.addNot dir
  let f : Fin head.length → DagState V → DagState V × Nat := fun i st =>
    if h0 : i.val = 0 then
      if h1 : 1 < head.length then
        let (sa, or01) := st.addOr (head[0]'(by omega)) (head[1]'h1)
        sa.addAnd or01 r0.2
      else
        (st, head[0]'(by omega))
    else if h2 : i.val + 1 < head.length then
      let (sa, aL) := st.addAnd (head[i.val - 1]'(by omega)) dir
      let (sb, aR) := sa.addAnd (head[i.val + 1]'h2) r0.2
      sb.addOr aL aR
    else
      st.addAnd (head[i.val - 1]'(by omega)) dir
  have h1 := buildList_size_le (List.finRange head.length) f 3 (fun i st => by
    dsimp only [f]
    by_cases h0 : i.val = 0
    · by_cases h1 : 1 < head.length
      · rw [dif_pos h0, dif_pos h1, DagState.addAnd_size, DagState.addOr_size]; omega
      · rw [dif_pos h0, dif_neg h1]; simp
    · by_cases h2 : i.val + 1 < head.length
      · rw [dif_neg h0, dif_pos h2, DagState.addOr_size, DagState.addAnd_size, DagState.addAnd_size]; omega
      · rw [dif_neg h0, dif_neg h2, DagState.addAnd_size]; omega) r0.1
  have hr0 : r0.1.builder.size = s.builder.size + 1 := DagState.addNot_size s dir
  rw [List.length_finRange] at h1
  change (buildList (List.finRange head.length) f r0.1).1.builder.size ≤ s.builder.size + 1 + 3 * head.length
  omega

theorem eval_updateHeadGates {V : Type} (s : DagState V) (head : List Nat) (dir : Nat)
    (env : V → Bool) (k : Nat) (hk : k + 1 < head.length)
    (hDir : DagState.ValidRef s dir)
    (hHead : ∀ i (hi : i < head.length),
      DagState.ValidRef s (head[i]'hi) ∧ s.eval env (head[i]'hi) = decide (k = i)) :
    ∀ i (hi : i < (updateHeadGates s head dir).2.length),
      DagState.ValidRef (updateHeadGates s head dir).1 ((updateHeadGates s head dir).2[i]'hi) ∧
      (updateHeadGates s head dir).1.eval env ((updateHeadGates s head dir).2[i]'hi) =
        decide ((if s.eval env dir then k + 1 else k - 1) = i) := by
  dsimp only [updateHeadGates]
  let r0 := s.addNot dir
  have e0 : DagState.Extends s r0.1 := DagState.extends_addNot s dir
  have hr0v : DagState.ValidRef r0.1 r0.2 := DagState.addNot_valid s dir
  have hr0e : r0.1.eval env r0.2 = !(s.eval env dir) := DagState.eval_addNot s dir hDir env
  let f : Fin head.length → DagState V → DagState V × Nat := fun i st =>
    if h0 : i.val = 0 then
      if h1 : 1 < head.length then
        let (sa, or01) := st.addOr (head[0]'(by omega)) (head[1]'h1)
        sa.addAnd or01 r0.2
      else
        (st, head[0]'(by omega))
    else if h2 : i.val + 1 < head.length then
      let (sa, aL) := st.addAnd (head[i.val - 1]'(by omega)) dir
      let (sb, aR) := sa.addAnd (head[i.val + 1]'h2) r0.2
      sb.addOr aL aR
    else
      st.addAnd (head[i.val - 1]'(by omega)) dir
  let P : Fin head.length → DagState V → Nat → Prop := fun a st g =>
    DagState.ValidRef st g ∧
    st.eval env g = decide ((if s.eval env dir then k + 1 else k - 1) = a.val)
  intro i hi
  have hi' : i < (List.finRange head.length).length := by simpa [buildList_length] using hi
  have hsp := buildList_spec_from (List.finRange head.length) f P
    (fun a st => by
      dsimp only [f]
      by_cases h0 : a.val = 0
      · by_cases h1 : 1 < head.length
        · rw [dif_pos h0, dif_pos h1]; exact (DagState.extends_addOr _ _ _).trans (DagState.extends_addAnd _ _ _)
        · rw [dif_pos h0, dif_neg h1]; exact DagState.Extends.refl st
      · by_cases h2 : a.val + 1 < head.length
        · rw [dif_neg h0, dif_pos h2]
          exact (DagState.extends_addAnd _ _ _).trans
            ((DagState.extends_addAnd _ _ _).trans (DagState.extends_addOr _ _ _))
        · rw [dif_neg h0, dif_neg h2]; exact DagState.extends_addAnd _ _ _)
    (fun _ {_ _ _} hExt h => ⟨hExt.valid h.1, by dsimp only [P] at h ⊢; rw [hExt.eval env h.1, h.2]⟩)
    r0.1
    (fun a st hExt => by
      dsimp only [P, f]
      have hExtS : DagState.Extends s st := e0.trans hExt
      by_cases h0 : a.val = 0
      · have h1 : 1 < head.length := by omega
        rw [dif_pos h0, dif_pos h1]
        have vh0 := hExtS.valid (hHead 0 (by omega)).1
        have vh1 := hExtS.valid (hHead 1 h1).1
        have vor : DagState.ValidRef (st.addOr (head[0]'(by omega)) (head[1]'h1)).1
            (st.addOr (head[0]'(by omega)) (head[1]'h1)).2 := DagState.addOr_valid _ _ _
        have vnd : DagState.ValidRef (st.addOr (head[0]'(by omega)) (head[1]'h1)).1 r0.2 :=
          (DagState.extends_addOr _ _ _).valid (hExt.valid hr0v)
        refine ⟨DagState.addAnd_valid _ _ _, ?_⟩
        rw [DagState.eval_addAnd _ _ _ vor vnd,
            (DagState.extends_addOr _ _ _).eval env (hExt.valid hr0v),
            hExt.eval env hr0v, hr0e,
            DagState.eval_addOr st _ _ vh0 vh1,
            hExtS.eval env (hHead 0 (by omega)).1, (hHead 0 (by omega)).2,
            hExtS.eval env (hHead 1 h1).1, (hHead 1 h1).2]
        cases s.eval env dir <;> by_cases hk0 : k = 0 <;> by_cases hk1 : k = 1 <;>
          simp [h0, hk0, hk1] <;> omega
      · by_cases h2 : a.val + 1 < head.length
        · rw [dif_neg h0, dif_pos h2]
          let stL := st.addAnd (head[a.val - 1]'(by omega)) dir
          let stR := stL.1.addAnd (head[a.val + 1]'h2) r0.2
          have eL : DagState.Extends st stL.1 := DagState.extends_addAnd st _ _
          have eR : DagState.Extends stL.1 stR.1 := DagState.extends_addAnd stL.1 _ _
          have vhL := hExtS.valid (hHead (a.val - 1) (by omega)).1
          have vd := hExtS.valid hDir
          have vaL : DagState.ValidRef stL.1 stL.2 := DagState.addAnd_valid st _ _
          have vhR := eL.valid (hExtS.valid (hHead (a.val + 1) h2).1)
          have vnd := eL.valid (hExt.valid hr0v)
          have vaL2 : DagState.ValidRef stR.1 stL.2 := eR.valid vaL
          have vaR : DagState.ValidRef stR.1 stR.2 := DagState.addAnd_valid stL.1 _ _
          refine ⟨DagState.addOr_valid stR.1 stL.2 stR.2, ?_⟩
          change (stR.1.addOr stL.2 stR.2).1.eval env (stR.1.addOr stL.2 stR.2).2 = _
          rw [DagState.eval_addOr stR.1 stL.2 stR.2 vaL2 vaR,
              eR.eval env vaL,
              DagState.eval_addAnd st _ _ vhL vd,
              DagState.eval_addAnd stL.1 _ _ vhR vnd,
              eL.eval env (hExtS.valid (hHead (a.val + 1) h2).1),
              eL.eval env (hExt.valid hr0v),
              hExt.eval env hr0v, hr0e,
              hExtS.eval env (hHead (a.val - 1) (by omega)).1, (hHead (a.val - 1) (by omega)).2,
              hExtS.eval env (hHead (a.val + 1) h2).1, (hHead (a.val + 1) h2).2,
              hExtS.eval env hDir]
          cases s.eval env dir <;> simp <;> omega
        · rw [dif_neg h0, dif_neg h2]
          have vhL := hExtS.valid (hHead (a.val - 1) (by omega)).1
          have vd := hExtS.valid hDir
          refine ⟨DagState.addAnd_valid _ _ _, ?_⟩
          rw [DagState.eval_addAnd st _ _ vhL vd,
              hExtS.eval env (hHead (a.val - 1) (by omega)).1, (hHead (a.val - 1) (by omega)).2,
              hExtS.eval env hDir]
          cases s.eval env dir <;> simp <;> omega)
    r0.1 (DagState.Extends.refl r0.1) i hi'
  simpa [P, List.getElem_finRange] using hsp

/-- All `(q, c1, c2, c3)` transition table inputs for `M`. -/
def allTransitions (M : TM) : List (Fin (M.extraStates + 1) × Cell × Cell × Cell) :=
  (List.finRange (M.extraStates + 1)).flatMap fun q =>
    allCells.flatMap fun c1 =>
      allCells.flatMap fun c2 =>
        allCells.map fun c3 => (q, c1, c2, c3)

theorem length_allTransitions (M : TM) :
    (allTransitions M).length = (M.extraStates + 1) * 27 := by
  unfold allTransitions allCells
  have h1 : ∀ (l : List (Fin (M.extraStates + 1))),
      (l.flatMap fun q =>
        [none, some false, some true].flatMap fun c1 =>
          [none, some false, some true].flatMap fun c2 =>
            [none, some false, some true].map fun c3 => (q, c1, c2, c3)).length =
      l.length * 27 := by
    intro l
    induction l with
    | nil => simp
    | cons q qs ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp [List.flatMap_cons, List.length_map, List.length_cons, Nat.succ_mul]
      omega
  rw [h1, List.length_finRange]

theorem mem_allTransitions (M : TM) (q : Fin (M.extraStates + 1)) (c1 c2 c3 : Cell) :
    (q, c1, c2, c3) ∈ allTransitions M := by
  unfold allTransitions
  exact List.mem_flatMap.mpr ⟨q, List.mem_finRange q,
    List.mem_flatMap.mpr ⟨c1, mem_allCells c1,
      List.mem_flatMap.mpr ⟨c2, mem_allCells c2,
        List.mem_map.mpr ⟨c3, mem_allCells c3, rfl⟩⟩⟩⟩

private def matchSingleTrans {V : Type} (s : DagState V) (stGates : List Nat)
    (r1 r2 r3 : Nat × Nat) (tr : Fin Q × Cell × Cell × Cell) : DagState V × Nat :=
  let qg := stGates[tr.1.val]?.getD 0
  let (s1, e1) := addEqCellConst s r1 tr.2.1
  let (s2, e2) := addEqCellConst s1 r2 tr.2.2.1
  let (s3, e3) := addEqCellConst s2 r3 tr.2.2.2
  let (s4, a1) := s3.addAnd qg e1
  let (s5, a2) := s4.addAnd e2 e3
  s5.addAnd a1 a2

private theorem matchSingleTrans_extends {V : Type} (s : DagState V) (stGates : List Nat)
    (r1 r2 r3 : Nat × Nat) (tr : Fin Q × Cell × Cell × Cell) :
    DagState.Extends s (matchSingleTrans s stGates r1 r2 r3 tr).1 := by
  dsimp only [matchSingleTrans]
  exact (addEqCellConst_extends s r1 tr.2.1).trans
    ((addEqCellConst_extends _ r2 tr.2.2.1).trans
      ((addEqCellConst_extends _ r3 tr.2.2.2).trans
        ((DagState.extends_addAnd _ _ _).trans
          ((DagState.extends_addAnd _ _ _).trans (DagState.extends_addAnd _ _ _)))))

private theorem matchSingleTrans_size_le {V : Type} (s : DagState V) (stGates : List Nat)
    (r1 r2 r3 : Nat × Nat) (tr : Fin Q × Cell × Cell × Cell) :
    (matchSingleTrans s stGates r1 r2 r3 tr).1.builder.size ≤ s.builder.size + 9 := by
  dsimp only [matchSingleTrans]
  have h1 := addEqCellConst_size_le s r1 tr.2.1
  have h2 := addEqCellConst_size_le (addEqCellConst s r1 tr.2.1).1 r2 tr.2.2.1
  have h3 := addEqCellConst_size_le (addEqCellConst (addEqCellConst s r1 tr.2.1).1 r2 tr.2.2.1).1 r3 tr.2.2.2
  simp only [DagState.addAnd_size]
  omega

private theorem eval_matchSingleTrans {V : Type} (s : DagState V) (stGates : List Nat)
    (r1 r2 r3 : Nat × Nat) (tr : Fin Q × Cell × Cell × Cell) (env : V → Bool)
    (q0 : Fin Q) (c10 c20 c30 : Cell)
    (hstLen : stGates.length = Q)
    (hSt : ∀ q (hq : q < stGates.length),
      DagState.ValidRef s (stGates[q]'hq) ∧ s.eval env (stGates[q]'hq) = decide (q0.val = q))
    (hr1v : DagState.ValidRef s r1.1 ∧ DagState.ValidRef s r1.2)
    (hr1e : decodeCell (s.eval env r1.1, s.eval env r1.2) = c10)
    (hr2v : DagState.ValidRef s r2.1 ∧ DagState.ValidRef s r2.2)
    (hr2e : decodeCell (s.eval env r2.1, s.eval env r2.2) = c20)
    (hr3v : DagState.ValidRef s r3.1 ∧ DagState.ValidRef s r3.2)
    (hr3e : decodeCell (s.eval env r3.1, s.eval env r3.2) = c30) :
    DagState.ValidRef (matchSingleTrans s stGates r1 r2 r3 tr).1
      (matchSingleTrans s stGates r1 r2 r3 tr).2 ∧
    (matchSingleTrans s stGates r1 r2 r3 tr).1.eval env
      (matchSingleTrans s stGates r1 r2 r3 tr).2 =
      (decide (q0.val = tr.1.val) && decide (c10 = tr.2.1) &&
        decide (c20 = tr.2.2.1) && decide (c30 = tr.2.2.2)) := by
  dsimp only [matchSingleTrans]
  let a1 := addEqCellConst s r1 tr.2.1
  let a2 := addEqCellConst a1.1 r2 tr.2.2.1
  let a3 := addEqCellConst a2.1 r3 tr.2.2.2
  let b1 := a3.1.addAnd (stGates[tr.1.val]?.getD 0) a1.2
  let b2 := b1.1.addAnd a2.2 a3.2
  let b3 := b2.1.addAnd b1.2 b2.2
  have ext1 : DagState.Extends s a1.1 := addEqCellConst_extends s r1 tr.2.1
  have ext2 : DagState.Extends a1.1 a2.1 := addEqCellConst_extends a1.1 r2 tr.2.2.1
  have ext3 : DagState.Extends a2.1 a3.1 := addEqCellConst_extends a2.1 r3 tr.2.2.2
  have ext4 : DagState.Extends a3.1 b1.1 := DagState.extends_addAnd _ _ _
  have ext5 : DagState.Extends b1.1 b2.1 := DagState.extends_addAnd _ _ _
  have hqgLt : tr.1.val < stGates.length := by omega
  have hqgEq : stGates[tr.1.val]?.getD 0 = stGates[tr.1.val]'hqgLt := by
    simp [List.getElem?_eq_getElem hqgLt]
  have hqgV : DagState.ValidRef a3.1 (stGates[tr.1.val]?.getD 0) := by
    rw [hqgEq]; exact (ext1.trans (ext2.trans ext3)).valid (hSt tr.1.val hqgLt).1
  have hqgE : a3.1.eval env (stGates[tr.1.val]?.getD 0) = decide (q0.val = tr.1.val) := by
    rw [hqgEq, (ext1.trans (ext2.trans ext3)).eval env (hSt tr.1.val hqgLt).1,
        (hSt tr.1.val hqgLt).2]
  have ha1V : DagState.ValidRef a3.1 a1.2 :=
    (ext2.trans ext3).valid (addEqCellConst_valid s r1 tr.2.1)
  have ha1E : a3.1.eval env a1.2 = decide (c10 = tr.2.1) := by
    rw [(ext2.trans ext3).eval env (addEqCellConst_valid s r1 tr.2.1),
        eval_addEqCellConst s r1 hr1v.1 hr1v.2 tr.2.1 env, hr1e]
  have ha2V : DagState.ValidRef b1.1 a2.2 :=
    ext4.valid (ext3.valid (addEqCellConst_valid a1.1 r2 tr.2.2.1))
  have ha2E : b1.1.eval env a2.2 = decide (c20 = tr.2.2.1) := by
    rw [ext4.eval env (ext3.valid (addEqCellConst_valid a1.1 r2 tr.2.2.1)),
        ext3.eval env (addEqCellConst_valid a1.1 r2 tr.2.2.1),
        eval_addEqCellConst a1.1 r2 (ext1.valid hr2v.1) (ext1.valid hr2v.2) tr.2.2.1 env,
        ext1.eval env hr2v.1, ext1.eval env hr2v.2, hr2e]
  have ha3V : DagState.ValidRef b1.1 a3.2 :=
    ext4.valid (addEqCellConst_valid a2.1 r3 tr.2.2.2)
  have ha3E : b1.1.eval env a3.2 = decide (c30 = tr.2.2.2) := by
    rw [ext4.eval env (addEqCellConst_valid a2.1 r3 tr.2.2.2),
        eval_addEqCellConst a2.1 r3 ((ext1.trans ext2).valid hr3v.1) ((ext1.trans ext2).valid hr3v.2) tr.2.2.2 env,
        (ext1.trans ext2).eval env hr3v.1, (ext1.trans ext2).eval env hr3v.2, hr3e]
  have hb1V : DagState.ValidRef b2.1 b1.2 := ext5.valid (DagState.addAnd_valid _ _ _)
  have hb2V : DagState.ValidRef b2.1 b2.2 := DagState.addAnd_valid _ _ _
  refine ⟨DagState.addAnd_valid _ _ _, ?_⟩
  rw [DagState.eval_addAnd b2.1 b1.2 b2.2 hb1V hb2V,
      ext5.eval env (DagState.addAnd_valid _ _ _),
      DagState.eval_addAnd a3.1 _ a1.2 hqgV ha1V,
      DagState.eval_addAnd b1.1 a2.2 a3.2 ha2V ha3V,
      hqgE, ha1E, ha2E, ha3E]
  simp only [Bool.and_assoc]

private def filterTransOR {V : Type} (s : DagState V)
    (ml : List (Nat × (Fin Q × Cell × Cell × Cell)))
    (pred : Fin Q × Cell × Cell × Cell → Bool) : DagState V × Nat :=
  s.addOrList (ml.filterMap fun p => if pred p.2 then some p.1 else none)

private theorem eval_filterTransOR {V : Type} (s : DagState V)
    (ml : List (Nat × (Fin Q × Cell × Cell × Cell)))
    (pred : Fin Q × Cell × Cell × Cell → Bool) (env : V → Bool)
    (q0 : Fin Q) (c10 c20 c30 : Cell)
    (hMem : ∃ g, (g, (q0, c10, c20, c30)) ∈ ml)
    (hMl : ∀ p ∈ ml, DagState.ValidRef s p.1 ∧
      s.eval env p.1 = (decide (q0.val = p.2.1.val) && decide (c10 = p.2.2.1) &&
        decide (c20 = p.2.2.2.1) && decide (c30 = p.2.2.2.2))) :
    (filterTransOR s ml pred).1.eval env (filterTransOR s ml pred).2 =
      pred (q0, c10, c20, c30) := by
  dsimp only [filterTransOR]
  have hgs : ∀ g ∈ ml.filterMap (fun p => if pred p.2 then some p.1 else none),
      DagState.ValidRef s g := by
    intro g hg
    rcases List.mem_filterMap.mp hg with ⟨p, hp, hsome⟩
    split at hsome
    · injection hsome with hpeq
      subst hpeq
      exact (hMl p hp).1
    · cases hsome
  rw [DagState.eval_addOrList s _ hgs env]
  by_cases hpred : pred (q0, c10, c20, c30) = true
  · rw [hpred, List.any_eq_true]
    rcases hMem with ⟨g, hg⟩
    refine ⟨g, List.mem_filterMap.mpr ⟨(g, (q0, c10, c20, c30)), hg, by simp [hpred]⟩, ?_⟩
    rw [(hMl (g, (q0, c10, c20, c30)) hg).2]
    simp
  · cases hpred' : pred (q0, c10, c20, c30)
    · cases hany : (ml.filterMap fun p => if pred p.2 then some p.1 else none).any (fun g => s.eval env g)
      · rfl
      · rw [List.any_eq_true] at hany
        rcases hany with ⟨g, hg, hev⟩
        rcases List.mem_filterMap.mp hg with ⟨p, hp, hsome⟩
        split at hsome
        case isTrue hpPred =>
          injection hsome with hpeq
          subst hpeq
          rw [(hMl p hp).2] at hev
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hev
          rcases p with ⟨gp, ⟨qp, c1p, c2p, c3p⟩⟩
          have hqeq : q0 = qp := Fin.ext hev.1.1.1
          have hc1 : c10 = c1p := hev.1.1.2
          have hc2 : c20 = c2p := hev.1.2
          have hc3 : c30 = c3p := hev.2
          subst hqeq; subst hc1; subst hc2; subst hc3
          rw [hpPred] at hpred'
          cases hpred'
        case isFalse => cases hsome
    · exact False.elim (hpred hpred')

/-- Control signals extracted from the transition table at one step. -/
structure ControlGates where
  nextState : List Nat
  w1a : Nat
  w1b : Nat
  d1 : Nat
  w2a : Nat
  w2b : Nat
  d2 : Nat
  d3 : Nat

/-- Step 1 of `stepTMGates`: read all three tapes under their heads. -/
def stepReadTapes (n m : Nat) (s : DagState (Fin (n + m))) (g : TMGates) :
    DagState (Fin (n + m)) × ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) :=
  let r1 := readTapeGates s g.head1 g.tape1
  let r2 := readTapeGates r1.1 g.head2 g.tape2
  let r3 := readTape3Gates n m r2.1 g.head3
  (r3.1, (r1.2, r2.2, r3.2))

/-- Step 2 of `stepTMGates`: build transition-match gates for all `(q, c1, c2, c3)`. -/
def stepMatchTrans (M : TM) (s : DagState (Fin (n + m))) (stGates : List Nat)
    (r1 r2 r3 : Nat × Nat) :
    DagState (Fin (n + m)) × List (Nat × (Fin (M.extraStates + 1) × Cell × Cell × Cell)) :=
  buildList (allTransitions M) (fun tr st =>
    let (st', gate) := matchSingleTrans st stGates r1 r2 r3 tr
    (st', (gate, tr))) s

/-- Step 3 of `stepTMGates`: compute next state and write/direction control signals. -/
def stepControlSignals (M : TM) (s : DagState (Fin (n + m)))
    (ml : List (Nat × (Fin (M.extraStates + 1) × Cell × Cell × Cell))) :
    DagState (Fin (n + m)) × ControlGates :=
  let Q := M.extraStates + 1
  let stRes := buildList (List.finRange Q) (fun q' st =>
    filterTransOR st ml (fun tr => decide ((M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).1.val == q'.val))) s
  let w1aRes := filterTransOR stRes.1 ml (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.1).1)
  let w1bRes := filterTransOR w1aRes.1 ml (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.1).2)
  let d1Res := filterTransOR w1bRes.1 ml (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.1)
  let w2aRes := filterTransOR d1Res.1 ml (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.1).1)
  let w2bRes := filterTransOR w2aRes.1 ml (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.1).2)
  let d2Res := filterTransOR w2bRes.1 ml (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.2.1)
  let d3Res := filterTransOR d2Res.1 ml (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.2.2)
  (d3Res.1,
    { nextState := stRes.2, w1a := w1aRes.2, w1b := w1bRes.2, d1 := d1Res.2,
      w2a := w2aRes.2, w2b := w2bRes.2, d2 := d2Res.2, d3 := d3Res.2 })

private def addMuxPair {V : Type} (s : DagState V) (h w1 w2 : Nat) (c : Nat × Nat) :
    DagState V × (Nat × Nat) :=
  let (sa, b1) := s.addMux h w1 c.1
  let (sb, b2) := sa.addMux h w2 c.2
  (sb, (b1, b2))

private theorem addMuxPair_size_le {V : Type} (s : DagState V) (h w1 w2 : Nat) (c : Nat × Nat) :
    (addMuxPair s h w1 w2 c).1.builder.size ≤ s.builder.size + 8 := by
  dsimp only [addMuxPair]
  rw [DagState.addMux_size, DagState.addMux_size]
  omega

private theorem addMuxPair_extends {V : Type} (s : DagState V) (h w1 w2 : Nat) (c : Nat × Nat) :
    DagState.Extends s (addMuxPair s h w1 w2 c).1 := by
  dsimp only [addMuxPair]
  exact (DagState.extends_addMux s h w1 c.1).trans (DagState.extends_addMux (s.addMux h w1 c.1).1 h w2 c.2)

/-- Step 4 of `stepTMGates`: update tapes 1 & 2 and all three head vectors. -/
def stepUpdateTapesAndHeads (s : DagState (Fin (n + m))) (g : TMGates) (ctrl : ControlGates) :
    DagState (Fin (n + m)) × TMGates :=
  let nt1Res := buildList (List.finRange g.tape1.length) (fun i st =>
    addMuxPair st (g.head1[i.val]?.getD 0) ctrl.w1a ctrl.w1b (g.tape1[i.val]'i.isLt)) s
  let nt2Res := buildList (List.finRange g.tape2.length) (fun i st =>
    addMuxPair st (g.head2[i.val]?.getD 0) ctrl.w2a ctrl.w2b (g.tape2[i.val]'i.isLt)) nt1Res.1
  let nh1Res := updateHeadGates nt2Res.1 g.head1 ctrl.d1
  let nh2Res := updateHeadGates nh1Res.1 g.head2 ctrl.d2
  let nh3Res := updateHeadGates nh2Res.1 g.head3 ctrl.d3
  (nh3Res.1,
    { state := ctrl.nextState
      head1 := nh1Res.2
      head2 := nh2Res.2
      head3 := nh3Res.2
      tape1 := nt1Res.2
      tape2 := nt2Res.2 })

/-- One simulated step of `M` on `TMGates`. -/
def stepTMGates (M : TM) (n m : Nat) (s : DagState (Fin (n + m))) (g : TMGates) :
    DagState (Fin (n + m)) × TMGates :=
  let (s1, (r1, r2, r3)) := stepReadTapes n m s g
  let (s2, ml) := stepMatchTrans M s1 g.state r1 r2 r3
  let (s3, ctrl) := stepControlSignals M s2 ml
  stepUpdateTapesAndHeads s3 g ctrl

private theorem extends_filterTransOR {V : Type} (s : DagState V)
    (ml : List (Nat × (Fin Q × Cell × Cell × Cell)))
    (pred : Fin Q × Cell × Cell × Cell → Bool) :
    DagState.Extends s (filterTransOR s ml pred).1 :=
  DagState.extends_addOrList s _

private theorem filterTransOR_valid {V : Type} (s : DagState V)
    (ml : List (Nat × (Fin Q × Cell × Cell × Cell)))
    (pred : Fin Q × Cell × Cell × Cell → Bool) :
    DagState.ValidRef (filterTransOR s ml pred).1 (filterTransOR s ml pred).2 :=
  DagState.addOrList_valid s _

private theorem filterTransOR_size_le {V : Type} (s : DagState V)
    (ml : List (Nat × (Fin Q × Cell × Cell × Cell)))
    (pred : Fin Q × Cell × Cell × Cell → Bool) :
    (filterTransOR s ml pred).1.builder.size ≤ s.builder.size + ml.length + 1 := by
  dsimp only [filterTransOR]
  rw [DagState.addOrList_size]
  have hlen : (ml.filterMap fun p => if pred p.2 then some p.1 else none).length ≤ ml.length := by
    induction ml with
    | nil => simp
    | cons a as ih =>
      simp only [List.filterMap_cons]
      split <;> simp [List.length_cons] <;> omega
  omega

private theorem stepReadTapes_size_le (n m : Nat) (s : DagState (Fin (n + m))) (g : TMGates) :
    (stepReadTapes n m s g).1.builder.size ≤
      s.builder.size + 4 * g.head1.length + 4 * g.head2.length + 5 * g.head3.length + 6 := by
  dsimp only [stepReadTapes]
  have h1 := readTapeGates_size_le s g.head1 g.tape1
  have h2 := readTapeGates_size_le (readTapeGates s g.head1 g.tape1).1 g.head2 g.tape2
  have h3 := readTape3Gates_size_le n m (readTapeGates (readTapeGates s g.head1 g.tape1).1 g.head2 g.tape2).1 g.head3
  omega

private theorem stepMatchTrans_size_le (M : TM) (s : DagState (Fin (n + m))) (stGates : List Nat)
    (r1 r2 r3 : Nat × Nat) :
    (stepMatchTrans M s stGates r1 r2 r3).1.builder.size ≤
      s.builder.size + (M.extraStates + 1) * 243 := by
  dsimp only [stepMatchTrans]
  have h := @buildList_size_le (Fin (n + m)) (Fin (M.extraStates + 1) × Cell × Cell × Cell)
    (Nat × (Fin (M.extraStates + 1) × Cell × Cell × Cell))
    (allTransitions M)
    (fun tr st => ((matchSingleTrans st stGates r1 r2 r3 tr).1,
      ((matchSingleTrans st stGates r1 r2 r3 tr).2, tr)))
    9 (fun tr st => matchSingleTrans_size_le st stGates r1 r2 r3 tr) s
  rw [length_allTransitions, Nat.mul_assoc] at h
  exact h

private theorem arith_ctrl_size (a q : Nat) :
    a + (q * (q * 27 + 1)) + (q * 27 + 1) + (q * 27 + 1) + (q * 27 + 1) +
      (q * 27 + 1) + (q * 27 + 1) + (q * 27 + 1) + (q * 27 + 1) ≤
    a + 27 * q * q + 190 * q + 7 := by
  have h : q * (q * 27 + 1) = 27 * q * q + q := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q 27, ← Nat.mul_assoc, Nat.mul_comm q 27]
  omega

private theorem stepControlSignals_size_le (M : TM) (s : DagState (Fin (n + m)))
    (ml : List (Nat × (Fin (M.extraStates + 1) × Cell × Cell × Cell)))
    (hml : ml.length = (M.extraStates + 1) * 27) :
    (stepControlSignals M s ml).1.builder.size ≤
      s.builder.size + 27 * (M.extraStates + 1) * (M.extraStates + 1) + 190 * (M.extraStates + 1) + 7 := by
  dsimp only [stepControlSignals]
  have sst : (buildList (List.finRange (M.extraStates + 1)) (fun q' st =>
      filterTransOR st ml (fun tr => decide ((M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).1.val == q'.val))) s).1.builder.size ≤
      s.builder.size + (M.extraStates + 1) * ((M.extraStates + 1) * 27 + 1) := by
    have h := buildList_size_le (List.finRange (M.extraStates + 1)) (fun q' st =>
      filterTransOR st ml (fun tr => decide ((M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).1.val == q'.val)))
      ((M.extraStates + 1) * 27 + 1) (fun q' st => by
        have hf := filterTransOR_size_le st ml (fun tr => decide ((M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).1.val == q'.val))
        rw [hml] at hf; exact hf) s
    rwa [List.length_finRange] at h
  have hstep : ∀ (st : DagState (Fin (n + m))) (pred : _ → Bool) (k : Nat),
      st.builder.size ≤ k →
      (filterTransOR st ml pred).1.builder.size ≤ k + ((M.extraStates + 1) * 27 + 1) := by
    intro st pred k hk
    have hf := filterTransOR_size_le st ml pred
    rw [hml] at hf
    have hadd := Nat.add_le_add_right hk ((M.extraStates + 1) * 27 + 1)
    rw [← Nat.add_assoc] at hadd
    exact Nat.le_trans hf hadd
  have h1 := hstep _ (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.1).1) _ sst
  have h2 := hstep _ (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.1).2) _ h1
  have h3 := hstep _ (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.1) _ h2
  have h4 := hstep _ (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.1).1) _ h3
  have h5 := hstep _ (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.1).2) _ h4
  have h6 := hstep _ (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.2.1) _ h5
  have h7 := hstep _ (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.2.2) _ h6
  exact Nat.le_trans h7 (arith_ctrl_size s.builder.size (M.extraStates + 1))

private theorem arith_upd_size (a t1 t2 h1 h2 h3 : Nat) :
    (((((a + t1 * 8) + t2 * 8) + (1 + 3 * h1)) + (1 + 3 * h2)) + (1 + 3 * h3)) ≤
    a + 8 * t1 + 8 * t2 + 3 * h1 + 3 * h2 + 3 * h3 + 3 := by
  omega

private theorem stepUpdateTapesAndHeads_size_le (s : DagState (Fin (n + m))) (g : TMGates)
    (ctrl : ControlGates) :
    (stepUpdateTapesAndHeads s g ctrl).1.builder.size ≤
      s.builder.size + 8 * g.tape1.length + 8 * g.tape2.length +
        3 * g.head1.length + 3 * g.head2.length + 3 * g.head3.length + 3 := by
  dsimp only [stepUpdateTapesAndHeads]
  have snt1 := @buildList_size_le (Fin (n + m)) (Fin g.tape1.length) (Nat × Nat)
    (List.finRange g.tape1.length)
    (fun (i : Fin g.tape1.length) st =>
      addMuxPair st (g.head1[i.val]?.getD 0) ctrl.w1a ctrl.w1b (g.tape1[i.val]'i.isLt))
    8 (fun _ st => addMuxPair_size_le st _ _ _ _) s
  rw [List.length_finRange] at snt1
  let s1 := (buildList (List.finRange g.tape1.length)
    (fun (i : Fin g.tape1.length) st =>
      addMuxPair st (g.head1[i.val]?.getD 0) ctrl.w1a ctrl.w1b (g.tape1[i.val]'i.isLt)) s).1
  have snt2 := @buildList_size_le (Fin (n + m)) (Fin g.tape2.length) (Nat × Nat)
    (List.finRange g.tape2.length)
    (fun (i : Fin g.tape2.length) st =>
      addMuxPair st (g.head2[i.val]?.getD 0) ctrl.w2a ctrl.w2b (g.tape2[i.val]'i.isLt))
    8 (fun _ st => addMuxPair_size_le st _ _ _ _) s1
  rw [List.length_finRange] at snt2
  let s2 := (buildList (List.finRange g.tape2.length)
    (fun (i : Fin g.tape2.length) st =>
      addMuxPair st (g.head2[i.val]?.getD 0) ctrl.w2a ctrl.w2b (g.tape2[i.val]'i.isLt)) s1).1
  have h12 := Nat.le_trans snt2 (Nat.add_le_add_right snt1 _)
  have snh1' := updateHeadGates_size_le s2 g.head1 ctrl.d1
  rw [Nat.add_assoc] at snh1'
  have snh1 := Nat.le_trans snh1' (Nat.add_le_add_right h12 (1 + 3 * g.head1.length))
  let s3 := (updateHeadGates s2 g.head1 ctrl.d1).1
  have snh2' := updateHeadGates_size_le s3 g.head2 ctrl.d2
  rw [Nat.add_assoc] at snh2'
  have snh2 := Nat.le_trans snh2' (Nat.add_le_add_right snh1 (1 + 3 * g.head2.length))
  let s4 := (updateHeadGates s3 g.head2 ctrl.d2).1
  have snh3' := updateHeadGates_size_le s4 g.head3 ctrl.d3
  rw [Nat.add_assoc] at snh3'
  have snh3 := Nat.le_trans snh3' (Nat.add_le_add_right snh2 (1 + 3 * g.head3.length))
  exact Nat.le_trans snh3
    (arith_upd_size s.builder.size g.tape1.length g.tape2.length g.head1.length g.head2.length g.head3.length)

private theorem arith_step_size (a b c q : Nat) :
    ((((a + 4 * b + 4 * c + 5 * c + 6) + q * 243) +
      (27 * q * q + (190 * q + 7))) +
      (8 * b + (8 * c + (3 * b + (3 * c + (3 * c + 3)))))) ≤
    a + 433 * q + 27 * q * q + 15 * b + 23 * c + 16 := by
  omega

theorem stepTMGates_size_le (M : TM) (T n m : Nat) (s : DagState (Fin (n + m))) (g : TMGates)
    (h1 : g.head1.length = max n (T + 2))
    (h2 : g.head2.length = T + 2)
    (h3 : g.head3.length = T + 2)
    (ht1 : g.tape1.length = max n (T + 2))
    (ht2 : g.tape2.length = T + 2) :
    (stepTMGates M n m s g).1.builder.size ≤
      s.builder.size + 433 * (M.extraStates + 1) + 27 * (M.extraStates + 1) * (M.extraStates + 1) +
        15 * max n (T + 2) + 23 * (T + 2) + 16 := by
  dsimp only [stepTMGates]
  have hs1 := stepReadTapes_size_le n m s g
  rw [h1, h2, h3] at hs1
  generalize hread : stepReadTapes n m s g = r1 at hs1 ⊢
  have hs2 := Nat.le_trans (stepMatchTrans_size_le M r1.1 g.state r1.2.1 r1.2.2.1 r1.2.2.2)
    (Nat.add_le_add_right hs1 _)
  have hml : (stepMatchTrans M r1.1 g.state r1.2.1 r1.2.2.1 r1.2.2.2).2.length =
      (M.extraStates + 1) * 27 := by
    simp [stepMatchTrans, buildList_length, length_allTransitions]
  generalize hmatch : stepMatchTrans M r1.1 g.state r1.2.1 r1.2.2.1 r1.2.2.2 = r2 at hs2 hml ⊢
  have hs3' := stepControlSignals_size_le M r2.1 r2.2 hml
  rw [Nat.add_assoc, Nat.add_assoc] at hs3'
  have hs3 := Nat.le_trans hs3' (Nat.add_le_add_right hs2 _)
  generalize hctrl : stepControlSignals M r2.1 r2.2 = r3 at hs3 ⊢
  have hs4' := stepUpdateTapesAndHeads_size_le r3.1 g r3.2
  rw [h1, h2, h3, ht1, ht2, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc] at hs4'
  have hs4 := Nat.le_trans hs4' (Nat.add_le_add_right hs3 _)
  exact Nat.le_trans hs4
    (arith_step_size s.builder.size (max n (T + 2)) (T + 2) (M.extraStates + 1))

private theorem eval_addMuxPair {V : Type} (s : DagState V) (h w1 w2 : Nat) (c : Nat × Nat)
    (hh : DagState.ValidRef s h) (hw1 : DagState.ValidRef s w1) (hw2 : DagState.ValidRef s w2)
    (hc1 : DagState.ValidRef s c.1) (hc2 : DagState.ValidRef s c.2) (env : V → Bool) :
    DagState.ValidRef (addMuxPair s h w1 w2 c).1 (addMuxPair s h w1 w2 c).2.1 ∧
    DagState.ValidRef (addMuxPair s h w1 w2 c).1 (addMuxPair s h w1 w2 c).2.2 ∧
    (addMuxPair s h w1 w2 c).1.eval env (addMuxPair s h w1 w2 c).2.1 =
      (if s.eval env h then s.eval env w1 else s.eval env c.1) ∧
    (addMuxPair s h w1 w2 c).1.eval env (addMuxPair s h w1 w2 c).2.2 =
      (if s.eval env h then s.eval env w2 else s.eval env c.2) := by
  dsimp only [addMuxPair]
  let sa := s.addMux h w1 c.1
  have esa : DagState.Extends s sa.1 := DagState.extends_addMux s h w1 c.1
  let sb := sa.1.addMux h w2 c.2
  have esb : DagState.Extends sa.1 sb.1 := DagState.extends_addMux sa.1 h w2 c.2
  have hva : DagState.ValidRef sa.1 sa.2 := DagState.addMux_valid s h w1 c.1
  have hvb : DagState.ValidRef sb.1 sb.2 := DagState.addMux_valid sa.1 h w2 c.2
  refine ⟨esb.valid hva, hvb, ?_, ?_⟩
  · rw [esb.eval env hva, DagState.eval_addMux s h w1 c.1 hh hw1 hc1 env]
  · rw [DagState.eval_addMux sa.1 h w2 c.2 (esa.valid hh) (esa.valid hw2) (esa.valid hc2) env,
        esa.eval env hh, esa.eval env hw2, esa.eval env hc2]

private theorem stepReadTapes_spec (M : TM) (T n m : Nat) (s : DagState (Fin (n + m))) (g : TMGates)
    (env : Fin (n + m) → Bool) (c : TMConfig M)
    (hc1 : c.head1 < T + 1) (hc2 : c.head2 < T + 1) (hc3 : c.head3 < T + 1)
    (hMatch : MatchesTM M (max n (T + 2)) (T + 2) (T + 2) s env g c) :
    let w : BitString := List.ofFn (fun j : Fin m => env ⟨n + j.val, by omega⟩)
    let r := stepReadTapes n m s g
    DagState.Extends s r.1 ∧
    DagState.ValidRef r.1 r.2.1.1 ∧ DagState.ValidRef r.1 r.2.1.2 ∧
    DagState.ValidRef r.1 r.2.2.1.1 ∧ DagState.ValidRef r.1 r.2.2.1.2 ∧
    DagState.ValidRef r.1 r.2.2.2.1 ∧ DagState.ValidRef r.1 r.2.2.2.2 ∧
    decodeCell (r.1.eval env r.2.1.1, r.1.eval env r.2.1.2) = c.tape1 c.head1 ∧
    decodeCell (r.1.eval env r.2.2.1.1, r.1.eval env r.2.2.1.2) = c.tape2 c.head2 ∧
    decodeCell (r.1.eval env r.2.2.2.1, r.1.eval env r.2.2.2.2) = w[c.head3]? := by
  dsimp only [stepReadTapes]
  rcases hMatch with ⟨_, lH1, lH2, lH3, lT1, lT2, _, hH1, hH2, hH3, hT1, hT2⟩
  let r1 := readTapeGates s g.head1 g.tape1
  let r2 := readTapeGates r1.1 g.head2 g.tape2
  let r3 := readTape3Gates n m r2.1 g.head3
  have e1 : DagState.Extends s r1.1 := readTapeGates_extends s g.head1 g.tape1
  have e2 : DagState.Extends r1.1 r2.1 := readTapeGates_extends r1.1 g.head2 g.tape2
  have e3 : DagState.Extends r2.1 r3.1 := readTape3Gates_extends n m r2.1 g.head3
  have v1 := readTapeGates_valid s g.head1 g.tape1
  have v2 := readTapeGates_valid r1.1 g.head2 g.tape2
  have v3 := readTape3Gates_valid n m r2.1 g.head3
  refine ⟨e1.trans (e2.trans e3),
    (e2.trans e3).valid v1.1, (e2.trans e3).valid v1.2,
    e3.valid v2.1, e3.valid v2.2, v3.1, v3.2, ?_, ?_, ?_⟩
  · rw [(e2.trans e3).eval env v1.1, (e2.trans e3).eval env v1.2]
    exact eval_readTapeGates s g.head1 g.tape1 env (by omega) c.head1 (by omega) c.tape1 hH1 hT1
  · rw [e3.eval env v2.1, e3.eval env v2.2]
    exact eval_readTapeGates r1.1 g.head2 g.tape2 env (by omega) c.head2 (by omega) c.tape2
      (fun i hi => ⟨e1.valid (hH2 i hi).1, by rw [e1.eval env (hH2 i hi).1, (hH2 i hi).2]⟩)
      (fun i hi => ⟨e1.valid (hT2 i hi).1, e1.valid (hT2 i hi).2.1, by
        rw [e1.eval env (hT2 i hi).1, e1.eval env (hT2 i hi).2.1]; exact (hT2 i hi).2.2⟩)
  · exact eval_readTape3Gates n m r2.1 g.head3 env c.head3 (by omega)
      (fun i hi => ⟨(e1.trans e2).valid (hH3 i hi).1,
        by rw [(e1.trans e2).eval env (hH3 i hi).1, (hH3 i hi).2]⟩)

private theorem stepMatchTrans_spec (M : TM) (s : DagState (Fin (n + m))) (stGates : List Nat)
    (r1 r2 r3 : Nat × Nat) (env : Fin (n + m) → Bool)
    (q0 : Fin (M.extraStates + 1)) (c10 c20 c30 : Cell)
    (hstLen : stGates.length = M.extraStates + 1)
    (hSt : ∀ q (hq : q < stGates.length),
      DagState.ValidRef s (stGates[q]'hq) ∧ s.eval env (stGates[q]'hq) = decide (q0.val = q))
    (hr1v : DagState.ValidRef s r1.1 ∧ DagState.ValidRef s r1.2)
    (hr1e : decodeCell (s.eval env r1.1, s.eval env r1.2) = c10)
    (hr2v : DagState.ValidRef s r2.1 ∧ DagState.ValidRef s r2.2)
    (hr2e : decodeCell (s.eval env r2.1, s.eval env r2.2) = c20)
    (hr3v : DagState.ValidRef s r3.1 ∧ DagState.ValidRef s r3.2)
    (hr3e : decodeCell (s.eval env r3.1, s.eval env r3.2) = c30) :
    let mlRes := stepMatchTrans M s stGates r1 r2 r3
    DagState.Extends s mlRes.1 ∧
    (∃ gate, (gate, (q0, c10, c20, c30)) ∈ mlRes.2) ∧
    (∀ p ∈ mlRes.2, DagState.ValidRef mlRes.1 p.1 ∧
      mlRes.1.eval env p.1 =
        (decide (q0.val = p.2.1.val) && decide (c10 = p.2.2.1) &&
         decide (c20 = p.2.2.2.1) && decide (c30 = p.2.2.2.2))) := by
  dsimp only [stepMatchTrans]
  let Q := M.extraStates + 1
  let f : Fin Q × Cell × Cell × Cell → DagState (Fin (n + m)) →
      DagState (Fin (n + m)) × (Nat × (Fin Q × Cell × Cell × Cell)) :=
    fun tr st => ((matchSingleTrans st stGates r1 r2 r3 tr).1,
      ((matchSingleTrans st stGates r1 r2 r3 tr).2, tr))
  have hfExt : ∀ tr st, DagState.Extends st (f tr st).1 :=
    fun tr st => matchSingleTrans_extends st stGates r1 r2 r3 tr
  refine ⟨buildList_extends (allTransitions M) f hfExt s, ?_, ?_⟩
  · have hmem := mem_allTransitions M q0 c10 c20 c30
    rcases List.getElem_of_mem hmem with ⟨i, hi, heq⟩
    have hi' : i < (buildList (allTransitions M) f s).2.length := by
      simpa [buildList_length] using hi
    refine ⟨((buildList (allTransitions M) f s).2[i]'hi').1, ?_⟩
    let PM2 : Fin Q × Cell × Cell × Cell → DagState (Fin (n + m)) →
        Nat × (Fin Q × Cell × Cell × Cell) → Prop := fun tr _ q => q.2 = tr
    have hsp := buildList_spec (allTransitions M) f PM2 hfExt (fun _ {_ _ _} _ h => h)
      (fun _ _ => rfl) s i hi
    dsimp only [PM2] at hsp
    have hpair : (buildList (allTransitions M) f s).2[i]'hi' =
        (((buildList (allTransitions M) f s).2[i]'hi').1, (q0, c10, c20, c30)) :=
      Prod.ext rfl (by rw [hsp, heq])
    rw [← hpair]
    exact List.getElem_mem hi'
  · intro p hp
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    have hi' : i < (allTransitions M).length := by simpa [buildList_length] using hi
    let PM : Fin Q × Cell × Cell × Cell → DagState (Fin (n + m)) →
        Nat × (Fin Q × Cell × Cell × Cell) → Prop := fun tr st q =>
      q.2 = tr ∧ DagState.ValidRef st q.1 ∧
      st.eval env q.1 =
        (decide (q0.val = tr.1.val) && decide (c10 = tr.2.1) &&
         decide (c20 = tr.2.2.1) && decide (c30 = tr.2.2.2))
    have hsp := buildList_spec_from (allTransitions M) f PM hfExt
      (fun tr {_ _ q} hExt h => ⟨h.1, hExt.valid h.2.1, by
        dsimp only [PM] at h ⊢; rw [hExt.eval env h.2.1, h.2.2]⟩)
      s
      (fun tr st hExt => by
        dsimp only [PM, f]
        refine ⟨rfl, ?_⟩
        exact eval_matchSingleTrans st stGates r1 r2 r3 tr env q0 c10 c20 c30 hstLen
          (fun q hq => ⟨hExt.valid (hSt q hq).1, by rw [hExt.eval env (hSt q hq).1, (hSt q hq).2]⟩)
          ⟨hExt.valid hr1v.1, hExt.valid hr1v.2⟩ (by rw [hExt.eval env hr1v.1, hExt.eval env hr1v.2, hr1e])
          ⟨hExt.valid hr2v.1, hExt.valid hr2v.2⟩ (by rw [hExt.eval env hr2v.1, hExt.eval env hr2v.2, hr2e])
          ⟨hExt.valid hr3v.1, hExt.valid hr3v.2⟩ (by rw [hExt.eval env hr3v.1, hExt.eval env hr3v.2, hr3e]))
      s (DagState.Extends.refl s) i hi'
    dsimp only [PM] at hsp
    rw [hsp.1]
    exact hsp.2

private theorem stepControlSignals_spec (M : TM) (s : DagState (Fin (n + m)))
    (ml : List (Nat × (Fin (M.extraStates + 1) × Cell × Cell × Cell)))
    (env : Fin (n + m) → Bool)
    (q0 : Fin (M.extraStates + 1)) (c10 c20 c30 : Cell)
    (hMlMem : ∃ gate, (gate, (q0, c10, c20, c30)) ∈ ml)
    (hMlSpec : ∀ p ∈ ml, DagState.ValidRef s p.1 ∧
      s.eval env p.1 =
        (decide (q0.val = p.2.1.val) && decide (c10 = p.2.2.1) &&
         decide (c20 = p.2.2.2.1) && decide (c30 = p.2.2.2.2))) :
    let res := stepControlSignals M s ml
    let stepOut := M.step q0 c10 c20 c30
    DagState.Extends s res.1 ∧
    res.2.nextState.length = M.extraStates + 1 ∧
    (∀ q (hq : q < res.2.nextState.length),
      DagState.ValidRef res.1 (res.2.nextState[q]'hq) ∧
      res.1.eval env (res.2.nextState[q]'hq) = decide (stepOut.1.val = q)) ∧
    DagState.ValidRef res.1 res.2.w1a ∧ res.1.eval env res.2.w1a = (encodeCell stepOut.2.1).1 ∧
    DagState.ValidRef res.1 res.2.w1b ∧ res.1.eval env res.2.w1b = (encodeCell stepOut.2.1).2 ∧
    DagState.ValidRef res.1 res.2.d1 ∧ res.1.eval env res.2.d1 = stepOut.2.2.1 ∧
    DagState.ValidRef res.1 res.2.w2a ∧ res.1.eval env res.2.w2a = (encodeCell stepOut.2.2.2.1).1 ∧
    DagState.ValidRef res.1 res.2.w2b ∧ res.1.eval env res.2.w2b = (encodeCell stepOut.2.2.2.1).2 ∧
    DagState.ValidRef res.1 res.2.d2 ∧ res.1.eval env res.2.d2 = stepOut.2.2.2.2.1 ∧
    DagState.ValidRef res.1 res.2.d3 ∧ res.1.eval env res.2.d3 = stepOut.2.2.2.2.2 := by
  dsimp only [stepControlSignals]
  let Q := M.extraStates + 1
  let stRes := buildList (List.finRange Q) (fun q' st =>
    filterTransOR st ml (fun tr => decide ((M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).1.val == q'.val))) s
  let w1aRes := filterTransOR stRes.1 ml (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.1).1)
  let w1bRes := filterTransOR w1aRes.1 ml (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.1).2)
  let d1Res := filterTransOR w1bRes.1 ml (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.1)
  let w2aRes := filterTransOR d1Res.1 ml (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.1).1)
  let w2bRes := filterTransOR w2aRes.1 ml (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.1).2)
  let d2Res := filterTransOR w2bRes.1 ml (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.2.1)
  let d3Res := filterTransOR d2Res.1 ml (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.2.2)
  have eSt : DagState.Extends s stRes.1 :=
    buildList_extends _ _ (fun _ st => extends_filterTransOR st _ _) s
  have ew1a : DagState.Extends stRes.1 w1aRes.1 := extends_filterTransOR _ _ _
  have ew1b : DagState.Extends w1aRes.1 w1bRes.1 := extends_filterTransOR _ _ _
  have ed1 : DagState.Extends w1bRes.1 d1Res.1 := extends_filterTransOR _ _ _
  have ew2a : DagState.Extends d1Res.1 w2aRes.1 := extends_filterTransOR _ _ _
  have ew2b : DagState.Extends w2aRes.1 w2bRes.1 := extends_filterTransOR _ _ _
  have ed2 : DagState.Extends w2bRes.1 d2Res.1 := extends_filterTransOR _ _ _
  have ed3 : DagState.Extends d2Res.1 d3Res.1 := extends_filterTransOR _ _ _
  have eEnd := ew1a.trans (ew1b.trans (ed1.trans (ew2a.trans (ew2b.trans (ed2.trans ed3)))))
  have hFilter : ∀ (st : DagState (Fin (n + m))) (hExt : DagState.Extends s st)
      (pred : Fin Q × Cell × Cell × Cell → Bool),
      DagState.ValidRef (filterTransOR st ml pred).1 (filterTransOR st ml pred).2 ∧
      (filterTransOR st ml pred).1.eval env (filterTransOR st ml pred).2 = pred (q0, c10, c20, c30) := by
    intro st hExt pred
    refine ⟨filterTransOR_valid st ml pred, ?_⟩
    exact eval_filterTransOR st ml pred env q0 c10 c20 c30 hMlMem
      (fun p hp => ⟨hExt.valid (hMlSpec p hp).1, by rw [hExt.eval env (hMlSpec p hp).1, (hMlSpec p hp).2]⟩)
  have hw1a := hFilter stRes.1 eSt (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.1).1)
  have hw1b := hFilter w1aRes.1 (eSt.trans ew1a) (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.1).2)
  have hd1 := hFilter w1bRes.1 (eSt.trans (ew1a.trans ew1b)) (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.1)
  have hw2a := hFilter d1Res.1 (eSt.trans (ew1a.trans (ew1b.trans ed1))) (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.1).1)
  have hw2b := hFilter w2aRes.1 (eSt.trans (ew1a.trans (ew1b.trans (ed1.trans ew2a)))) (fun tr => (encodeCell (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.1).2)
  have hd2 := hFilter w2bRes.1 (eSt.trans (ew1a.trans (ew1b.trans (ed1.trans (ew2a.trans ew2b))))) (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.2.1)
  have hd3 := hFilter d2Res.1 (eSt.trans (ew1a.trans (ew1b.trans (ed1.trans (ew2a.trans (ew2b.trans ed2)))))) (fun tr => (M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).2.2.2.2.2)
  have ew1a_end := ew1b.trans (ed1.trans (ew2a.trans (ew2b.trans (ed2.trans ed3))))
  have ew1b_end := ed1.trans (ew2a.trans (ew2b.trans (ed2.trans ed3)))
  have ed1_end := ew2a.trans (ew2b.trans (ed2.trans ed3))
  have ew2a_end := ew2b.trans (ed2.trans ed3)
  have ew2b_end := ed2.trans ed3
  refine ⟨eSt.trans eEnd, by simp [stRes, buildList_length], ?_,
    ew1a_end.valid hw1a.1, by rw [ew1a_end.eval env hw1a.1, hw1a.2],
    ew1b_end.valid hw1b.1, by rw [ew1b_end.eval env hw1b.1, hw1b.2],
    ed1_end.valid hd1.1, by rw [ed1_end.eval env hd1.1, hd1.2],
    ew2a_end.valid hw2a.1, by rw [ew2a_end.eval env hw2a.1, hw2a.2],
    ew2b_end.valid hw2b.1, by rw [ew2b_end.eval env hw2b.1, hw2b.2],
    ed3.valid hd2.1, by rw [ed3.eval env hd2.1, hd2.2],
    hd3.1, hd3.2⟩
  intro q hq
  have hq' : q < (List.finRange Q).length := by simpa [stRes, buildList_length] using hq
  let PSt : Fin Q → DagState (Fin (n + m)) → Nat → Prop := fun q' st gate =>
    DagState.ValidRef st gate ∧ st.eval env gate = decide ((M.step q0 c10 c20 c30).1.val = q'.val)
  have hsp := buildList_spec_from (List.finRange Q)
    (fun q' st => filterTransOR st ml (fun tr => decide ((M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).1.val == q'.val)))
    PSt (fun _ st => extends_filterTransOR st _ _)
    (fun _ {_ _ _} hExt h => ⟨hExt.valid h.1, by dsimp only [PSt] at h ⊢; rw [hExt.eval env h.1, h.2]⟩)
    s
    (fun q' st hExt => by
      dsimp only [PSt]
      have hf := hFilter st hExt (fun tr => decide ((M.step tr.1 tr.2.1 tr.2.2.1 tr.2.2.2).1.val == q'.val))
      refine ⟨hf.1, ?_⟩
      rw [hf.2]
      simp)
    s (DagState.Extends.refl s) q hq'
  dsimp only [PSt] at hsp
  simp only [List.getElem_finRange, Fin.val_cast] at hsp
  exact ⟨eEnd.valid hsp.1, by rw [eEnd.eval env hsp.1, hsp.2]⟩

private theorem stepUpdateTapesAndHeads_spec (M : TM) (T n m : Nat)
    (s₀ s : DagState (Fin (n + m))) (g : TMGates) (ctrl : ControlGates)
    (env : Fin (n + m) → Bool) (c : TMConfig M) (w : BitString)
    (hExt₀ : DagState.Extends s₀ s)
    (hc1 : c.head1 < T + 1) (hc2 : c.head2 < T + 1) (hc3 : c.head3 < T + 1)
    (hMatch₀ : MatchesTM M (max n (T + 2)) (T + 2) (T + 2) s₀ env g c)
    (hCtrlStLen : ctrl.nextState.length = M.extraStates + 1)
    (hCtrlSt : ∀ q (hq : q < ctrl.nextState.length),
      DagState.ValidRef s (ctrl.nextState[q]'hq) ∧
      s.eval env (ctrl.nextState[q]'hq) = decide ((M.stepConfig w c).state.val = q))
    (hW1a : DagState.ValidRef s ctrl.w1a ∧ s.eval env ctrl.w1a = (encodeCell (M.step c.state (c.tape1 c.head1) (c.tape2 c.head2) w[c.head3]?).2.1).1)
    (hW1b : DagState.ValidRef s ctrl.w1b ∧ s.eval env ctrl.w1b = (encodeCell (M.step c.state (c.tape1 c.head1) (c.tape2 c.head2) w[c.head3]?).2.1).2)
    (hD1 : DagState.ValidRef s ctrl.d1 ∧ s.eval env ctrl.d1 = (M.step c.state (c.tape1 c.head1) (c.tape2 c.head2) w[c.head3]?).2.2.1)
    (hW2a : DagState.ValidRef s ctrl.w2a ∧ s.eval env ctrl.w2a = (encodeCell (M.step c.state (c.tape1 c.head1) (c.tape2 c.head2) w[c.head3]?).2.2.2.1).1)
    (hW2b : DagState.ValidRef s ctrl.w2b ∧ s.eval env ctrl.w2b = (encodeCell (M.step c.state (c.tape1 c.head1) (c.tape2 c.head2) w[c.head3]?).2.2.2.1).2)
    (hD2 : DagState.ValidRef s ctrl.d2 ∧ s.eval env ctrl.d2 = (M.step c.state (c.tape1 c.head1) (c.tape2 c.head2) w[c.head3]?).2.2.2.2.1)
    (hD3 : DagState.ValidRef s ctrl.d3 ∧ s.eval env ctrl.d3 = (M.step c.state (c.tape1 c.head1) (c.tape2 c.head2) w[c.head3]?).2.2.2.2.2) :
    MatchesTM M (max n (T + 2)) (T + 2) (T + 2)
      (stepUpdateTapesAndHeads s g ctrl).1 env (stepUpdateTapesAndHeads s g ctrl).2 (M.stepConfig w c) := by
  dsimp only [stepUpdateTapesAndHeads]
  rcases hMatch₀.mono hExt₀ with ⟨_, lH1, lH2, lH3, lT1, lT2, _, hH1, hH2, hH3, hT1, hT2⟩
  let f1 : Fin g.tape1.length → DagState (Fin (n + m)) → DagState (Fin (n + m)) × (Nat × Nat) :=
    fun i st => addMuxPair st (g.head1[i.val]?.getD 0) ctrl.w1a ctrl.w1b (g.tape1[i.val]'i.isLt)
  let f2 : Fin g.tape2.length → DagState (Fin (n + m)) → DagState (Fin (n + m)) × (Nat × Nat) :=
    fun i st => addMuxPair st (g.head2[i.val]?.getD 0) ctrl.w2a ctrl.w2b (g.tape2[i.val]'i.isLt)
  let nt1 := buildList (List.finRange g.tape1.length) f1 s
  let nt2 := buildList (List.finRange g.tape2.length) f2 nt1.1
  let nh1 := updateHeadGates nt2.1 g.head1 ctrl.d1
  let nh2 := updateHeadGates nh1.1 g.head2 ctrl.d2
  let nh3 := updateHeadGates nh2.1 g.head3 ctrl.d3
  have ent1 : DagState.Extends s nt1.1 := buildList_extends _ f1 (fun _ st => addMuxPair_extends st _ _ _ _) s
  have ent2 : DagState.Extends nt1.1 nt2.1 := buildList_extends _ f2 (fun _ st => addMuxPair_extends st _ _ _ _) nt1.1
  have enh1 : DagState.Extends nt2.1 nh1.1 := updateHeadGates_extends _ _ _
  have enh2 : DagState.Extends nh1.1 nh2.1 := updateHeadGates_extends _ _ _
  have enh3 : DagState.Extends nh2.1 nh3.1 := updateHeadGates_extends _ _ _
  have eAll := ent1.trans (ent2.trans (enh1.trans (enh2.trans enh3)))
  refine ⟨hCtrlStLen,
    by rw [updateHeadGates_length]; exact lH1,
    by rw [updateHeadGates_length]; exact lH2,
    by rw [updateHeadGates_length]; exact lH3,
    by simp [nt1, buildList_length, lT1],
    by simp [nt2, buildList_length, lT2],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨eAll.valid (hCtrlSt q hq).1, by rw [eAll.eval env (hCtrlSt q hq).1, (hCtrlSt q hq).2]⟩
  · have e12 := ent1.trans ent2
    have huh := eval_updateHeadGates nt2.1 g.head1 ctrl.d1 env c.head1 (by omega)
      (e12.valid hD1.1)
      (fun i hi => ⟨e12.valid (hH1 i hi).1, by rw [e12.eval env (hH1 i hi).1, (hH1 i hi).2]⟩)
    intro i hi
    have hres := huh i hi
    rw [e12.eval env hD1.1, hD1.2] at hres
    exact ⟨(enh2.trans enh3).valid hres.1, by rw [(enh2.trans enh3).eval env hres.1, hres.2]; rfl⟩
  · have e_nh1 := ent1.trans (ent2.trans enh1)
    have huh := eval_updateHeadGates nh1.1 g.head2 ctrl.d2 env c.head2 (by omega)
      (e_nh1.valid hD2.1)
      (fun i hi => ⟨e_nh1.valid (hH2 i hi).1, by rw [e_nh1.eval env (hH2 i hi).1, (hH2 i hi).2]⟩)
    intro i hi
    have hres := huh i hi
    rw [e_nh1.eval env hD2.1, hD2.2] at hres
    exact ⟨enh3.valid hres.1, by rw [enh3.eval env hres.1, hres.2]; rfl⟩
  · have e_nh2 := ent1.trans (ent2.trans (enh1.trans enh2))
    have huh := eval_updateHeadGates nh2.1 g.head3 ctrl.d3 env c.head3 (by omega)
      (e_nh2.valid hD3.1)
      (fun i hi => ⟨e_nh2.valid (hH3 i hi).1, by rw [e_nh2.eval env (hH3 i hi).1, (hH3 i hi).2]⟩)
    intro i hi
    have hres := huh i hi
    rw [e_nh2.eval env hD3.1, hD3.2] at hres
    exact ⟨hres.1, by rw [hres.2]; rfl⟩
  · intro i hi
    have hi' : i < (List.finRange g.tape1.length).length := by simpa [nt1, buildList_length] using hi
    let PT1 : Fin g.tape1.length → DagState (Fin (n + m)) → Nat × Nat → Prop := fun a st p =>
      DagState.ValidRef st p.1 ∧ DagState.ValidRef st p.2 ∧
      decodeCell (st.eval env p.1, st.eval env p.2) = (M.stepConfig w c).tape1 a.val
    have hsp := buildList_spec_from (List.finRange g.tape1.length) f1 PT1
      (fun _ st => addMuxPair_extends st _ _ _ _)
      (fun _ {_ _ p} hExt h => ⟨hExt.valid h.1, hExt.valid h.2.1, by
        dsimp only [PT1] at h ⊢; rw [hExt.eval env h.1, hExt.eval env h.2.1, h.2.2]⟩)
      s
      (fun a st hExt => by
        dsimp only [PT1, f1]
        have haH : a.val < g.head1.length := by omega
        have hhEq : g.head1[a.val]?.getD 0 = g.head1[a.val]'haH := by simp [List.getElem?_eq_getElem haH]
        rw [hhEq]
        have hm := eval_addMuxPair st (g.head1[a.val]'haH) ctrl.w1a ctrl.w1b (g.tape1[a.val]'a.isLt)
          (hExt.valid (hH1 a.val haH).1) (hExt.valid hW1a.1) (hExt.valid hW1b.1)
          (hExt.valid (hT1 a.val a.isLt).1) (hExt.valid (hT1 a.val a.isLt).2.1) env
        refine ⟨hm.1, hm.2.1, ?_⟩
        rw [hm.2.2.1, hm.2.2.2,
            hExt.eval env (hH1 a.val haH).1, (hH1 a.val haH).2,
            hExt.eval env hW1a.1, hW1a.2,
            hExt.eval env hW1b.1, hW1b.2,
            hExt.eval env (hT1 a.val a.isLt).1,
            hExt.eval env (hT1 a.val a.isLt).2.1]
        by_cases hca : c.head1 = a.val
        · simp [TM.stepConfig, hca]; exact decodeCell_encodeCell _
        · have hne : a.val ≠ c.head1 := fun h => hca h.symm
          simp [TM.stepConfig, hca, hne, (hT1 a.val a.isLt).2.2])
      s (DagState.Extends.refl s) i hi'
    dsimp only [PT1] at hsp
    simp only [List.getElem_finRange, Fin.val_cast] at hsp
    have eEnd1 := ent2.trans (enh1.trans (enh2.trans enh3))
    exact ⟨eEnd1.valid hsp.1, eEnd1.valid hsp.2.1, by
      rw [eEnd1.eval env hsp.1, eEnd1.eval env hsp.2.1, hsp.2.2]⟩
  · intro i hi
    have hi' : i < (List.finRange g.tape2.length).length := by simpa [nt2, buildList_length] using hi
    let PT2 : Fin g.tape2.length → DagState (Fin (n + m)) → Nat × Nat → Prop := fun a st p =>
      DagState.ValidRef st p.1 ∧ DagState.ValidRef st p.2 ∧
      decodeCell (st.eval env p.1, st.eval env p.2) = (M.stepConfig w c).tape2 a.val
    have hsp := buildList_spec_from (List.finRange g.tape2.length) f2 PT2
      (fun _ st => addMuxPair_extends st _ _ _ _)
      (fun _ {_ _ p} hExt h => ⟨hExt.valid h.1, hExt.valid h.2.1, by
        dsimp only [PT2] at h ⊢; rw [hExt.eval env h.1, hExt.eval env h.2.1, h.2.2]⟩)
      s
      (fun a st hExt => by
        dsimp only [PT2, f2]
        have haH : a.val < g.head2.length := by omega
        have hhEq : g.head2[a.val]?.getD 0 = g.head2[a.val]'haH := by simp [List.getElem?_eq_getElem haH]
        rw [hhEq]
        have hm := eval_addMuxPair st (g.head2[a.val]'haH) ctrl.w2a ctrl.w2b (g.tape2[a.val]'a.isLt)
          (hExt.valid (hH2 a.val haH).1) (hExt.valid hW2a.1) (hExt.valid hW2b.1)
          (hExt.valid (hT2 a.val a.isLt).1) (hExt.valid (hT2 a.val a.isLt).2.1) env
        refine ⟨hm.1, hm.2.1, ?_⟩
        rw [hm.2.2.1, hm.2.2.2,
            hExt.eval env (hH2 a.val haH).1, (hH2 a.val haH).2,
            hExt.eval env hW2a.1, hW2a.2,
            hExt.eval env hW2b.1, hW2b.2,
            hExt.eval env (hT2 a.val a.isLt).1,
            hExt.eval env (hT2 a.val a.isLt).2.1]
        by_cases hca : c.head2 = a.val
        · simp [TM.stepConfig, hca]; exact decodeCell_encodeCell _
        · have hne : a.val ≠ c.head2 := fun h => hca h.symm
          simp [TM.stepConfig, hca, hne, (hT2 a.val a.isLt).2.2])
      nt1.1 ent1 i hi'
    dsimp only [PT2] at hsp
    simp only [List.getElem_finRange, Fin.val_cast] at hsp
    have eEnd2 := enh1.trans (enh2.trans enh3)
    exact ⟨eEnd2.valid hsp.1, eEnd2.valid hsp.2.1, by
      rw [eEnd2.eval env hsp.1, eEnd2.eval env hsp.2.1, hsp.2.2]⟩

theorem stepTMGates_matches (M : TM) (T n m : Nat) (s : DagState (Fin (n + m))) (g : TMGates)
    (env : Fin (n + m) → Bool) (c : TMConfig M)
    (hc1 : c.head1 < T + 1) (hc2 : c.head2 < T + 1) (hc3 : c.head3 < T + 1)
    (hMatch : MatchesTM M (max n (T + 2)) (T + 2) (T + 2) s env g c) :
    let w : BitString := List.ofFn (fun j : Fin m => env ⟨n + j.val, by omega⟩)
    MatchesTM M (max n (T + 2)) (T + 2) (T + 2)
      (stepTMGates M n m s g).1 env (stepTMGates M n m s g).2 (M.stepConfig w c) := by
  dsimp only [stepTMGates]
  have hr := stepReadTapes_spec M T n m s g env c hc1 hc2 hc3 hMatch
  rcases hr with ⟨e1, vr1a, vr1b, vr2a, vr2b, vr3a, vr3b, er1, er2, er3⟩
  have hM1 := hMatch.mono e1
  have hm := stepMatchTrans_spec M (stepReadTapes n m s g).1 g.state
    (stepReadTapes n m s g).2.1 (stepReadTapes n m s g).2.2.1 (stepReadTapes n m s g).2.2.2 env
    c.state (c.tape1 c.head1) (c.tape2 c.head2)
    (List.ofFn (fun j : Fin m => env ⟨n + j.val, by omega⟩))[c.head3]?
    hM1.1 hM1.2.2.2.2.2.2.1 ⟨vr1a, vr1b⟩ er1 ⟨vr2a, vr2b⟩ er2 ⟨vr3a, vr3b⟩ er3
  rcases hm with ⟨e2, hMem, hMl⟩
  have hctrl := stepControlSignals_spec M _ _ env c.state (c.tape1 c.head1) (c.tape2 c.head2)
    (List.ofFn (fun j : Fin m => env ⟨n + j.val, by omega⟩))[c.head3]? hMem hMl
  rcases hctrl with ⟨e3, lSt, hSt, hw1a, ew1a, hw1b, ew1b, hd1, ed1, hw2a, ew2a, hw2b, ew2b, hd2, ed2, hd3, ed3⟩
  exact stepUpdateTapesAndHeads_spec M T n m s _ g _ env c
    (List.ofFn (fun j : Fin m => env ⟨n + j.val, by omega⟩))
    (e1.trans (e2.trans e3)) hc1 hc2 hc3 hMatch lSt hSt
    ⟨hw1a, ew1a⟩ ⟨hw1b, ew1b⟩ ⟨hd1, ed1⟩ ⟨hw2a, ew2a⟩ ⟨hw2b, ew2b⟩ ⟨hd2, ed2⟩ ⟨hd3, ed3⟩

/-- Iterate `stepTMGates` `t` times starting from `initTMGates M T n m`. -/
def runTMGates (M : TM) (T n m : Nat) : Nat → DagState (Fin (n + m)) × TMGates
  | 0 => initTMGates M T n m
  | t + 1 =>
    let (s, g) := runTMGates M T n m t
    stepTMGates M n m s g

theorem runTMGates_matches (M : TM) (T n m : Nat) (env : Fin (n + m) → Bool)
    (t : Nat) (ht : t ≤ T) :
    let x : BitString := List.ofFn (fun i : Fin n => env ⟨i.val, Nat.lt_add_right m i.isLt⟩)
    let w : BitString := List.ofFn (fun j : Fin m => env ⟨n + j.val, by omega⟩)
    MatchesTM M (max n (T + 2)) (T + 2) (T + 2)
      (runTMGates M T n m t).1 env (runTMGates M T n m t).2 (M.run w (M.initConfig x) t) := by
  induction t with
  | zero => exact initTMGates_matches M T n m env
  | succ t ih =>
    simp only [runTMGates, TM.run]
    have hih := ih (by omega)
    have h1 := TM.head1_le_steps M (List.ofFn fun i : Fin n => env ⟨i.val, Nat.lt_add_right m i.isLt⟩)
      (List.ofFn fun j : Fin m => env ⟨n + j.val, by omega⟩) t
    have h2 := TM.head2_le_steps M (List.ofFn fun i : Fin n => env ⟨i.val, Nat.lt_add_right m i.isLt⟩)
      (List.ofFn fun j : Fin m => env ⟨n + j.val, by omega⟩) t
    have h3 := TM.head3_le_steps M (List.ofFn fun i : Fin n => env ⟨i.val, Nat.lt_add_right m i.isLt⟩)
      (List.ofFn fun j : Fin m => env ⟨n + j.val, by omega⟩) t
    exact stepTMGates_matches M T n m (runTMGates M T n m t).1 (runTMGates M T n m t).2
      env _ (by omega) (by omega) (by omega) hih

private theorem runTMGates_lengths (M : TM) (T n m t : Nat) :
    let g := (runTMGates M T n m t).2
    g.head1.length = max n (T + 2) ∧
    g.head2.length = T + 2 ∧
    g.head3.length = T + 2 ∧
    g.tape1.length = max n (T + 2) ∧
    g.tape2.length = T + 2 := by
  have h := runTMGates_matches M T n m (fun _ => false) 0 (Nat.zero_le T)
  induction t with
  | zero =>
    rcases initTMGates_matches M T n m (fun _ => false) with ⟨_, l1, l2, l3, lt1, lt2, _⟩
    exact ⟨l1, l2, l3, lt1, lt2⟩
  | succ t ih =>
    rcases ih with ⟨l1, l2, l3, lt1, lt2⟩
    simp only [runTMGates, stepTMGates, stepUpdateTapesAndHeads, stepControlSignals,
      updateHeadGates_length, buildList_length, List.length_finRange]
    exact ⟨l1, l2, l3, lt1, lt2⟩

private theorem add_succ_mul_assoc (a t b1 b2 b3 b4 b5 : Nat) :
    (a + t * (b1 + b2 + b3 + b4 + b5)) + (b1 + (b2 + (b3 + (b4 + b5)))) =
    a + (t + 1) * (b1 + b2 + b3 + b4 + b5) := by
  rw [Nat.succ_mul]; omega

theorem runTMGates_size_le (M : TM) (T n m t : Nat) :
    (runTMGates M T n m t).1.builder.size ≤
      ((M.extraStates + 1) + 3 * max n (T + 2) + 4 * (T + 2)) +
      t * (433 * (M.extraStates + 1) + 27 * (M.extraStates + 1) * (M.extraStates + 1) +
        15 * max n (T + 2) + 23 * (T + 2) + 16) := by
  induction t with
  | zero =>
    simpa [runTMGates] using initTMGates_size_le M T n m
  | succ t ih =>
    simp only [runTMGates]
    rcases runTMGates_lengths M T n m t with ⟨l1, l2, l3, lt1, lt2⟩
    have hs := stepTMGates_size_le M T n m (runTMGates M T n m t).1 (runTMGates M T n m t).2 l1 l2 l3 lt1 lt2
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc] at hs
    exact Nat.le_trans hs (Nat.le_trans (Nat.add_le_add_right ih _)
      (Nat.le_of_eq (add_succ_mul_assoc _ t _ _ _ _ _)))

/-- Compile `M` running for `T` steps on `n` input bits and `m` witness bits into a `DagState` + output gate. -/
def compileTM (M : TM) (T n m : Nat) : DagState (Fin (n + m)) × Nat :=
  let (s, g) := runTMGates M T n m T
  let accGates := (List.finRange (M.extraStates + 1)).filterMap fun q =>
    if M.accept q then g.state[q.val]? else none
  s.addOrList accGates

/-- Output `BoolExpr` of `compileTM`. -/
def compileTMExpr (M : TM) (T n m : Nat) : BoolExpr (Fin (n + m)) :=
  let (s, out) := compileTM M T n m
  s.builder.getGate out

theorem compileTM_eval (M : TM) (T n m : Nat) (env : Fin (n + m) → Bool) :
    let x : BitString := List.ofFn (fun i : Fin n => env ⟨i.val, Nat.lt_add_right m i.isLt⟩)
    let w : BitString := List.ofFn (fun j : Fin m => env ⟨n + j.val, by omega⟩)
    (compileTMExpr M T n m).eval env = M.acceptsIn x w T := by
  dsimp only [compileTMExpr, compileTM]
  have hm := runTMGates_matches M T n m env T (Nat.le_refl T)
  rcases hm with ⟨lSt, _, _, _, _, _, hSt, _⟩
  let s := (runTMGates M T n m T).1
  let g := (runTMGates M T n m T).2
  let x : BitString := List.ofFn (fun i : Fin n => env ⟨i.val, Nat.lt_add_right m i.isLt⟩)
  let w : BitString := List.ofFn (fun j : Fin m => env ⟨n + j.val, by omega⟩)
  let c := M.run w (M.initConfig x) T
  let accGates := (List.finRange (M.extraStates + 1)).filterMap fun q =>
    if M.accept q then g.state[q.val]? else none
  have hgs : ∀ k ∈ accGates, DagState.ValidRef s k := by
    intro k hk
    rcases List.mem_filterMap.mp hk with ⟨q, _, hsome⟩
    split at hsome
    · have hq : q.val < g.state.length := by dsimp only [g]; rw [lSt]; exact q.isLt
      rw [List.getElem?_eq_getElem hq] at hsome
      injection hsome with hkeq
      subst hkeq
      exact (hSt q.val hq).1
    · cases hsome
  change (s.addOrList accGates).1.eval env (s.addOrList accGates).2 = M.accept c.state
  rw [DagState.eval_addOrList s accGates hgs env]
  by_cases hacc : M.accept c.state = true
  · rw [hacc, List.any_eq_true]
    have hq : c.state.val < g.state.length := by dsimp only [g]; rw [lSt]; exact c.state.isLt
    refine ⟨g.state[c.state.val]'hq, ?_, ?_⟩
    · exact List.mem_filterMap.mpr ⟨c.state, List.mem_finRange _, by
        simp [hacc, List.getElem?_eq_getElem hq]⟩
    · rw [(hSt c.state.val hq).2]
      simp only [c, x, w, beq_self_eq_true, decide_eq_true_eq]
  · cases hacc' : M.accept c.state
    · cases hany : accGates.any (fun k => s.eval env k)
      · rfl
      · rw [List.any_eq_true] at hany
        rcases hany with ⟨k, hk, hev⟩
        rcases List.mem_filterMap.mp hk with ⟨q, _, hsome⟩
        split at hsome
        case isTrue hqAcc =>
          have hq : q.val < g.state.length := by dsimp only [g]; rw [lSt]; exact q.isLt
          rw [List.getElem?_eq_getElem hq] at hsome
          injection hsome with hkeq
          subst hkeq
          rw [(hSt q.val hq).2] at hev
          simp only [decide_eq_true_eq] at hev
          have hcq : c.state = q := Fin.ext hev
          rw [hcq, hqAcc] at hacc'
          cases hacc'
        case isFalse => cases hsome
    · exact False.elim (hacc hacc')

private theorem boolComputes_mono {V : Type} {b : BoolExpr V} {s₁ s₂ : Nat}
    (hle : s₁ ≤ s₂) (h : BoolComputes b s₁) : BoolComputes b s₂ := by
  rcases h with ⟨l, hl, k, hk, hlk⟩
  refine ⟨fun j => if j < s₁ then l j else .const false, fun j hj => ?_,
    k, Nat.lt_of_lt_of_le hk hle, by simp [hk, hlk]⟩
  by_cases hjs₁ : j < s₁
  · unfold BoolIsStep
    simp only [hjs₁, ↓reduceIte]
    rcases hl j hjs₁ with ⟨v, hv⟩ | ⟨cb, hcb⟩ | ⟨i, hi, hn⟩ | ⟨i, hi, j', hj', ha⟩ | ⟨i, hi, j', hj', ho⟩
    · exact Or.inl ⟨v, hv⟩
    · exact Or.inr (Or.inl ⟨cb, hcb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, by simp [hi, Nat.lt_trans hi hjs₁, hn]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, j', hj',
        by simp [Nat.lt_trans hi hjs₁, Nat.lt_trans hj' hjs₁, ha]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j', hj',
        by simp [Nat.lt_trans hi hjs₁, Nat.lt_trans hj' hjs₁, ho]⟩)))
  · exact Or.inr (Or.inl ⟨false, by simp [hjs₁]⟩)

theorem compileTM_boolComputes (M : TM) (T n m : Nat) :
    BoolComputes (compileTMExpr M T n m)
      (((M.extraStates + 1) + 3 * max n (T + 2) + 4 * (T + 2)) +
        T * (433 * (M.extraStates + 1) + 27 * (M.extraStates + 1) * (M.extraStates + 1) +
          15 * max n (T + 2) + 23 * (T + 2) + 16) +
        (M.extraStates + 1) + 1) := by
  dsimp only [compileTMExpr, compileTM]
  let s := (runTMGates M T n m T).1
  let g := (runTMGates M T n m T).2
  let accGates := (List.finRange (M.extraStates + 1)).filterMap fun q =>
    if M.accept q then g.state[q.val]? else none
  have hbc := (s.addOrList accGates).1.builder.boolComputes_of_lt (s.addOrList accGates).2
    (DagState.addOrList_valid s accGates)
  have hlen : accGates.length ≤ M.extraStates + 1 := by
    have h1 : ∀ l : List (Fin (M.extraStates + 1)),
        (l.filterMap fun q => if M.accept q then g.state[q.val]? else none).length ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.filterMap_cons]
        by_cases ha : M.accept a = true <;> simp [ha]
        · cases g.state[a.val]? <;> simp [List.length_cons] <;> omega
        · omega
    calc accGates.length ≤ (List.finRange (M.extraStates + 1)).length := h1 _
      _ = M.extraStates + 1 := List.length_finRange
  have hsize : (s.addOrList accGates).1.builder.size ≤
      ((M.extraStates + 1) + 3 * max n (T + 2) + 4 * (T + 2)) +
        T * (433 * (M.extraStates + 1) + 27 * (M.extraStates + 1) * (M.extraStates + 1) +
          15 * max n (T + 2) + 23 * (T + 2) + 16) +
        (M.extraStates + 1) + 1 := by
    rw [DagState.addOrList_size]
    have hrun := runTMGates_size_le M T n m T
    change s.builder.size ≤ _ at hrun
    omega
  exact boolComputes_mono hsize hbc

private theorem nat_le_pow_two_base {n : Nat} (hn : 2 ≤ n) (m : Nat) : m ≤ n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ n ^ m := Nat.one_le_pow m n (by omega)
    calc m + 1 ≤ n ^ m + 1 := Nat.add_le_add_right ih 1
      _ ≤ n ^ m * 2 := by omega
      _ ≤ n ^ m * n := Nat.mul_le_mul_left _ hn
      _ = n ^ (m + 1) := (Nat.pow_succ n m).symm

/--
**`P ⊆ P/poly` for `CanonicalP`**:
Every language `L` in `CanonicalP` has a polynomial-size family of straight-line
Boolean circuits `b_n : BoolExpr (Fin n)` (`BoolComputes b_n (n ^ C + C)`)
deciding `L` on length-`n` binary inputs.
-/
theorem canonical_p_subset_p_poly (L : Language BitString) (hP : CanonicalP L) :
    ∃ C : Nat, ∀ n : Nat, ∃ b : BoolExpr (Fin n),
      BoolComputes b (n ^ C + C) ∧
      ∀ x : Fin n → Bool, b.eval x = true ↔ L (List.ofFn x) := by
  rcases hP with ⟨M, c, hM⟩
  let Q := M.extraStates + 1
  let K := 433 * Q + 27 * Q * Q + 2 * Q + 20
  let B := (c + 2) * (K + 50 * (c + 3)) + 10
  let C := 2 * c + 1 + B
  refine ⟨C, fun n => ?_⟩
  let T := n ^ c + c
  let b : BoolExpr (Fin n) := compileTMExpr M T n 0
  refine ⟨b, ?_, ?_⟩
  · refine boolComputes_mono ?_ (compileTM_boolComputes M T n 0)
    have hBound :
        ((Q + 3 * max n (T + 2) + 4 * (T + 2)) +
          T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) + Q + 1) ≤
        n ^ C + C := by
      rcases Nat.lt_or_ge n 2 with hn1 | hn2
      · have hT : T ≤ c + 1 := by
          dsimp only [T]
          have : n ^ c ≤ 1 := by
            rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hgt
            · have : n = 0 := by omega
              subst this; cases c <;> simp
            · simp
            · omega
          omega
        have hmax : max n (T + 2) ≤ c + 3 := by omega
        have h1 : Q + 3 * max n (T + 2) + 4 * (T + 2) + Q + 1 ≤ K + 50 * (c + 3) := by
          dsimp only [K]; omega
        have h2 : 433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16 ≤ K + 50 * (c + 3) := by
          dsimp only [K]; omega
        have hmul : T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) ≤
            (c + 1) * (K + 50 * (c + 3)) := Nat.mul_le_mul hT h2
        have hsum : (Q + 3 * max n (T + 2) + 4 * (T + 2)) +
            T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) + Q + 1 ≤
            (c + 2) * (K + 50 * (c + 3)) := by
          have hadd := Nat.add_le_add h1 hmul
          rw [show (c + 2) * (K + 50 * (c + 3)) = (K + 50 * (c + 3)) + (c + 1) * (K + 50 * (c + 3)) by
            rw [Nat.succ_mul]; omega]
          omega
        have hC : (c + 2) * (K + 50 * (c + 3)) ≤ C := by dsimp only [C, B]; omega
        exact Nat.le_trans hsum (Nat.le_trans hC (Nat.le_add_left C (n ^ C)))
      · have hn1 : 1 ≤ n := by omega
        have hpow_ge1 : 1 ≤ n ^ c := Nat.one_le_pow c n (by omega)
        have hT : T ≤ (c + 1) * n ^ c := by
          dsimp only [T]
          have : c ≤ c * n ^ c := Nat.le_mul_of_pos_right c hpow_ge1
          rw [Nat.succ_mul]
          omega
        have hT2 : T + 2 ≤ (c + 3) * n ^ c := by
          have : 2 ≤ 2 * n ^ c := Nat.le_mul_of_pos_right 2 hpow_ge1
          rw [show c + 3 = (c + 1) + 2 by omega, Nat.add_mul]
          omega
        have hnc1 : n ^ c ≤ n ^ (c + 1) := Nat.pow_le_pow_right hn1 (by omega)
        have hn_le : n ≤ n ^ (c + 1) := by
          calc n = n ^ 1 := (Nat.pow_one n).symm
            _ ≤ n ^ (c + 1) := Nat.pow_le_pow_right hn1 (by omega)
        have hmax : max n (T + 2) ≤ (c + 3) * n ^ (c + 1) := by
          have hT2' : T + 2 ≤ (c + 3) * n ^ (c + 1) :=
            Nat.le_trans hT2 (Nat.mul_le_mul_left (c + 3) hnc1)
          have hn' : n ≤ (c + 3) * n ^ (c + 1) :=
            Nat.le_trans hn_le (Nat.le_mul_of_pos_left _ (by omega))
          omega
        have hStepK : 433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16 ≤
            (K + 50 * (c + 3)) * n ^ (c + 1) := by
          have hpow1 : 1 ≤ n ^ (c + 1) := Nat.one_le_pow (c + 1) n (by omega)
          have h1 : 433 * Q + 27 * Q * Q + 16 ≤ K * n ^ (c + 1) :=
            Nat.le_trans (by dsimp only [K]; omega) (Nat.le_mul_of_pos_right K hpow1)
          have h2 : 15 * max n (T + 2) + 23 * (T + 2) ≤ 38 * (c + 3) * n ^ (c + 1) := by
            have hT2' : T + 2 ≤ (c + 3) * n ^ (c + 1) :=
              Nat.le_trans hT2 (Nat.mul_le_mul_left (c + 3) hnc1)
            have h15 : 15 * max n (T + 2) ≤ 15 * ((c + 3) * n ^ (c + 1)) := Nat.mul_le_mul_left 15 hmax
            have h23 : 23 * (T + 2) ≤ 23 * ((c + 3) * n ^ (c + 1)) := Nat.mul_le_mul_left 23 hT2'
            have hsum2 := Nat.add_le_add h15 h23
            rw [← Nat.add_mul, ← Nat.mul_assoc] at hsum2
            exact hsum2
          rw [Nat.add_mul]
          have h38 : 38 * (c + 3) ≤ 50 * (c + 3) := Nat.mul_le_mul_right _ (by omega)
          have h38' : 38 * (c + 3) * n ^ (c + 1) ≤ 50 * (c + 3) * n ^ (c + 1) :=
            Nat.mul_le_mul_right _ h38
          have hadd := Nat.add_le_add h1 h2
          rw [show 433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16 =
              (433 * Q + 27 * Q * Q + 16) + (15 * max n (T + 2) + 23 * (T + 2)) by omega]
          exact Nat.le_trans hadd (Nat.add_le_add_left h38' _)
        have hInit : Q + 3 * max n (T + 2) + 4 * (T + 2) + Q + 1 ≤
            (K + 50 * (c + 3)) * n ^ (2 * c + 1) := by
          have hpow2 : 1 ≤ n ^ (2 * c + 1) := Nat.one_le_pow (2 * c + 1) n (by omega)
          have hnc2 : n ^ (c + 1) ≤ n ^ (2 * c + 1) := Nat.pow_le_pow_right hn1 (by omega)
          have h1 : 2 * Q + 1 ≤ K * n ^ (2 * c + 1) :=
            Nat.le_trans (by dsimp only [K]; omega) (Nat.le_mul_of_pos_right K hpow2)
          have h2 : 3 * max n (T + 2) + 4 * (T + 2) ≤ 7 * (c + 3) * n ^ (2 * c + 1) := by
            have hmax2 : max n (T + 2) ≤ (c + 3) * n ^ (2 * c + 1) :=
              Nat.le_trans hmax (Nat.mul_le_mul_left (c + 3) hnc2)
            have hT2' : T + 2 ≤ (c + 3) * n ^ (2 * c + 1) :=
              Nat.le_trans hT2 (Nat.mul_le_mul_left (c + 3) (Nat.le_trans hnc1 hnc2))
            have h3 : 3 * max n (T + 2) ≤ 3 * ((c + 3) * n ^ (2 * c + 1)) := Nat.mul_le_mul_left 3 hmax2
            have h4 : 4 * (T + 2) ≤ 4 * ((c + 3) * n ^ (2 * c + 1)) := Nat.mul_le_mul_left 4 hT2'
            have hsum2 := Nat.add_le_add h3 h4
            rw [← Nat.add_mul, ← Nat.mul_assoc] at hsum2
            exact hsum2
          rw [Nat.add_mul]
          have h7 : 7 * (c + 3) * n ^ (2 * c + 1) ≤ 50 * (c + 3) * n ^ (2 * c + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          have htot := Nat.le_trans (Nat.add_le_add h1 h2) (Nat.add_le_add_left h7 _)
          omega
        have hmul : T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) ≤
            (c + 1) * (K + 50 * (c + 3)) * n ^ (2 * c + 1) := by
          calc T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16)
              ≤ ((c + 1) * n ^ c) * ((K + 50 * (c + 3)) * n ^ (c + 1)) := Nat.mul_le_mul hT hStepK
            _ = (c + 1) * (K + 50 * (c + 3)) * (n ^ c * n ^ (c + 1)) := by
                rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm (n ^ c) (K + 50 * (c + 3)) (n ^ (c + 1))]
            _ = (c + 1) * (K + 50 * (c + 3)) * n ^ (2 * c + 1) := by
                rw [← Nat.pow_add, show c + (c + 1) = 2 * c + 1 by omega]
        have hsum : (Q + 3 * max n (T + 2) + 4 * (T + 2)) +
            T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) + Q + 1 ≤
            B * n ^ (2 * c + 1) := by
          have hB : (c + 2) * (K + 50 * (c + 3)) ≤ B := by dsimp only [B]; omega
          have h1 : (K + 50 * (c + 3)) * n ^ (2 * c + 1) +
              (c + 1) * (K + 50 * (c + 3)) * n ^ (2 * c + 1) =
              (c + 2) * (K + 50 * (c + 3)) * n ^ (2 * c + 1) := by
            rw [Nat.add_comm ((K + 50 * (c + 3)) * n ^ (2 * c + 1)), ← Nat.add_mul, ← Nat.succ_mul]
          have h2 : (c + 2) * (K + 50 * (c + 3)) * n ^ (2 * c + 1) ≤ B * n ^ (2 * c + 1) :=
            Nat.mul_le_mul_right _ hB
          have hadd := Nat.add_le_add hInit hmul
          rw [h1] at hadd
          have hadd2 := Nat.le_trans hadd h2
          have heq : (Q + 3 * max n (T + 2) + 4 * (T + 2)) +
              T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) + Q + 1 =
              (Q + 3 * max n (T + 2) + 4 * (T + 2) + Q + 1) +
              T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) := by omega
          exact Nat.le_trans (Nat.le_of_eq heq) hadd2
        have hBpow : B ≤ n ^ B := nat_le_pow_two_base hn2 B
        have hfinal : B * n ^ (2 * c + 1) ≤ n ^ C := by
          calc B * n ^ (2 * c + 1) ≤ n ^ B * n ^ (2 * c + 1) := Nat.mul_le_mul_right _ hBpow
            _ = n ^ (B + (2 * c + 1)) := (Nat.pow_add n B (2 * c + 1)).symm
            _ = n ^ C := by rw [show B + (2 * c + 1) = C by dsimp only [C]; omega]
        exact Nat.le_trans hsum (Nat.le_trans hfinal (Nat.le_add_right (n ^ C) C))
    exact hBound
  · intro x
    have hev := compileTM_eval M T n 0 x
    have hL := hM (List.ofFn x)
    simp only [List.length_ofFn] at hL
    have hx : (List.ofFn (fun i : Fin n => x ⟨i.val, Nat.lt_add_right 0 i.isLt⟩)) = List.ofFn x := rfl
    have hw : (List.ofFn (fun j : Fin 0 => x ⟨n + j.val, by omega⟩)) = [] := by
      simp [List.ofFn_zero]
    rw [hx, hw] at hev
    rw [hev]
    exact hL.symm

end TMTableau

end TMCompilation

end PNP
