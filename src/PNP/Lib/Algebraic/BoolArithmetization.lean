import PNP.Lib.Algebraic.ArithmeticCircuits

/-!
# Straight-line Boolean circuits and linear-size arithmetization

This module proves constructively that every straight-line Boolean circuit of
`s` gates over `{var, const, not, and, or}` compiles into a straight-line
integer arithmetic circuit of `2 + 5 * s` gates (preserving DAG sharing, with no
tree-unfolding blowup) that agrees with the Boolean circuit on `{0, 1}^V`.

In the `VP ≠ VNP` approach to `P ≠ NP`, this theorem isolates what Boolean
circuit simulation (`P ⊆ P/poly`) gives for free—polynomial arithmetic *gate
count* on `{0, 1}` inputs—from the two genuine remaining proof obligations:
1. bounding syntactic *degree* (naive arithmetization of depth-`d` circuits can
   reach degree `2^d`), and
2. reducing the target `VNP` enumerator polynomial (e.g. `HC_m` or `Perm_m`) to
   Boolean decision queries.
-/

namespace PNP

universe u v

/-- Syntax of Boolean expressions over variables `V`. -/
inductive BoolExpr (V : Type v) where
  | var : V → BoolExpr V
  | const : Bool → BoolExpr V
  | not : BoolExpr V → BoolExpr V
  | and : BoolExpr V → BoolExpr V → BoolExpr V
  | or : BoolExpr V → BoolExpr V → BoolExpr V

namespace BoolExpr

/-- Evaluate a Boolean expression under assignment `env : V → Bool`. -/
def eval {V : Type v} (env : V → Bool) : BoolExpr V → Bool
  | .var v => env v
  | .const b => b
  | .not e => !(e.eval env)
  | .and e₁ e₂ => e₁.eval env && e₂.eval env
  | .or e₁ e₂ => e₁.eval env || e₂.eval env

/--
Standard multilinear arithmetization over `Int`:
* `¬u ↦ 1 + (-1) * u`
* `u ∧ v ↦ u * v`
* `u ∨ v ↦ (u + v) + (-1) * (u * v)`
-/
def toPoly {V : Type v} : BoolExpr V → PolyExpr Int V
  | .var v => .var v
  | .const b => .const (if b then 1 else 0)
  | .not e => .add (.const 1) (.mul (.const (-1)) e.toPoly)
  | .and e₁ e₂ => .mul e₁.toPoly e₂.toPoly
  | .or e₁ e₂ =>
      .add (.add e₁.toPoly e₂.toPoly)
        (.mul (.const (-1)) (.mul e₁.toPoly e₂.toPoly))

end BoolExpr

/-- Embed a Boolean input `V → Bool` into `{0, 1} ⊆ Int`. -/
def bitEnv {V : Type v} (x : V → Bool) : V → Int :=
  fun v => if x v then 1 else 0

private theorem bit_not (u : Bool) :
    intSemiringOps.add 1 (intSemiringOps.mul (-1) (if u then 1 else 0)) =
      if !u then 1 else 0 := by
  cases u <;> rfl

private theorem bit_and (u v : Bool) :
    intSemiringOps.mul (if u then 1 else 0) (if v then 1 else 0) =
      if (u && v) then 1 else 0 := by
  cases u <;> cases v <;> rfl

private theorem bit_or (u v : Bool) :
    intSemiringOps.add
        (intSemiringOps.add (if u then 1 else 0) (if v then 1 else 0))
        (intSemiringOps.mul (-1)
          (intSemiringOps.mul (if u then 1 else 0) (if v then 1 else 0))) =
      if (u || v) then 1 else 0 := by
  cases u <;> cases v <;> rfl

/-- Exact agreement of `BoolExpr.toPoly` with `BoolExpr.eval` on `{0, 1}^V`. -/
theorem BoolExpr.eval_toPoly {V : Type v} (b : BoolExpr V) (x : V → Bool) :
    b.toPoly.eval intSemiringOps (bitEnv x) = if b.eval x then 1 else 0 := by
  induction b with
  | var _ => rfl
  | const _ => rfl
  | not e ih =>
    simp only [toPoly, PolyExpr.eval, eval]
    rw [ih]
    exact bit_not (eval x e)
  | and e₁ e₂ ih₁ ih₂ =>
    simp only [toPoly, PolyExpr.eval, eval]
    rw [ih₁, ih₂]
    exact bit_and (eval x e₁) (eval x e₂)
  | or e₁ e₂ ih₁ ih₂ =>
    simp only [toPoly, PolyExpr.eval, eval]
    rw [ih₁, ih₂]
    exact bit_or (eval x e₁) (eval x e₂)

/--
Gate `k` of straight-line Boolean circuit `l` is a variable, constant, negation,
conjunction, or disjunction of earlier gates `< k`.
-/
def BoolIsStep {V : Type v} (l : Nat → BoolExpr V) (k : Nat) : Prop :=
  (∃ v : V, l k = .var v) ∨
  (∃ c : Bool, l k = .const c) ∨
  (∃ i, i < k ∧ l k = .not (l i)) ∨
  (∃ i, i < k ∧ ∃ j, j < k ∧ l k = .and (l i) (l j)) ∨
  (∃ i, i < k ∧ ∃ j, j < k ∧ l k = .or (l i) (l j))

/-- `b` is computed by a straight-line Boolean circuit with at most `s` gates. -/
def BoolComputes {V : Type v} (b : BoolExpr V) (s : Nat) : Prop :=
  ∃ l : Nat → BoolExpr V, (∀ k, k < s → BoolIsStep l k) ∧ ∃ k, k < s ∧ l k = b

/-- Output arithmetic gate index corresponding to Boolean gate `k`. -/
def arithSlot (k : Nat) : Nat := 2 + 5 * k + 4

/-- Append a 5-gate arithmetic block starting at `base`. -/
private def extendFive {V : Type v} (L₀ : Nat → PolyExpr Int V) (base : Nat)
    (g0 g1 g2 g3 g4 : PolyExpr Int V) (m : Nat) : PolyExpr Int V :=
  if m < base then L₀ m
  else if m = base then g0
  else if m = base + 1 then g1
  else if m = base + 2 then g2
  else if m = base + 3 then g3
  else g4

private theorem extendFive_lt {V : Type v} (L₀ : Nat → PolyExpr Int V) (base : Nat)
    (g0 g1 g2 g3 g4 : PolyExpr Int V) {m : Nat} (hm : m < base) :
    extendFive L₀ base g0 g1 g2 g3 g4 m = L₀ m :=
  if_pos hm

private theorem extendFive_0 {V : Type v} (L₀ : Nat → PolyExpr Int V) (base : Nat)
    (g0 g1 g2 g3 g4 : PolyExpr Int V) :
    extendFive L₀ base g0 g1 g2 g3 g4 base = g0 := by
  unfold extendFive
  rw [if_neg (by omega), if_pos rfl]

private theorem extendFive_1 {V : Type v} (L₀ : Nat → PolyExpr Int V) (base : Nat)
    (g0 g1 g2 g3 g4 : PolyExpr Int V) :
    extendFive L₀ base g0 g1 g2 g3 g4 (base + 1) = g1 := by
  unfold extendFive
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

private theorem extendFive_2 {V : Type v} (L₀ : Nat → PolyExpr Int V) (base : Nat)
    (g0 g1 g2 g3 g4 : PolyExpr Int V) :
    extendFive L₀ base g0 g1 g2 g3 g4 (base + 2) = g2 := by
  unfold extendFive
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

private theorem extendFive_3 {V : Type v} (L₀ : Nat → PolyExpr Int V) (base : Nat)
    (g0 g1 g2 g3 g4 : PolyExpr Int V) :
    extendFive L₀ base g0 g1 g2 g3 g4 (base + 3) = g3 := by
  unfold extendFive
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

private theorem extendFive_4 {V : Type v} (L₀ : Nat → PolyExpr Int V) (base : Nat)
    (g0 g1 g2 g3 g4 : PolyExpr Int V) :
    extendFive L₀ base g0 g1 g2 g3 g4 (base + 4) = g4 := by
  unfold extendFive
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private theorem extendFive_steps {V : Type v} {L₀ : Nat → PolyExpr Int V} {base : Nat}
    {g0 g1 g2 g3 g4 : PolyExpr Int V}
    (hSteps₀ : ∀ m, m < base → IsStep L₀ m)
    (h0 : IsStep (extendFive L₀ base g0 g1 g2 g3 g4) base)
    (h1 : IsStep (extendFive L₀ base g0 g1 g2 g3 g4) (base + 1))
    (h2 : IsStep (extendFive L₀ base g0 g1 g2 g3 g4) (base + 2))
    (h3 : IsStep (extendFive L₀ base g0 g1 g2 g3 g4) (base + 3))
    (h4 : IsStep (extendFive L₀ base g0 g1 g2 g3 g4) (base + 4)) :
    ∀ m, m < base + 5 → IsStep (extendFive L₀ base g0 g1 g2 g3 g4) m := by
  intro m hm
  by_cases hmb : m < base
  · unfold IsStep
    rw [extendFive_lt L₀ base g0 g1 g2 g3 g4 hmb]
    rcases hSteps₀ m hmb with hv | hc | ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by
        rw [extendFive_lt L₀ base g0 g1 g2 g3 g4 (Nat.lt_trans ha hmb),
            extendFive_lt L₀ base g0 g1 g2 g3 g4 (Nat.lt_trans hb hmb), hab]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by
        rw [extendFive_lt L₀ base g0 g1 g2 g3 g4 (Nat.lt_trans ha hmb),
            extendFive_lt L₀ base g0 g1 g2 g3 g4 (Nat.lt_trans hb hmb), hab]⟩))
  · by_cases hm0 : m = base
    · rw [hm0]; exact h0
    · by_cases hm1 : m = base + 1
      · rw [hm1]; exact h1
      · by_cases hm2 : m = base + 2
        · rw [hm2]; exact h2
        · by_cases hm3 : m = base + 3
          · rw [hm3]; exact h3
          · have hm4 : m = base + 4 := by omega
            rw [hm4]; exact h4

private theorem extendFive_out {V : Type v} {L₀ : Nat → PolyExpr Int V} {s : Nat}
    {l : Nat → BoolExpr V} {g0 g1 g2 g3 g4 : PolyExpr Int V}
    (hOut₀ : ∀ k, k < s → L₀ (arithSlot k) = (l k).toPoly)
    (hg4 : g4 = (l s).toPoly) :
    ∀ k, k < s + 1 →
      extendFive L₀ (2 + 5 * s) g0 g1 g2 g3 g4 (arithSlot k) = (l k).toPoly := by
  intro k hk
  by_cases hks : k < s
  · have hslot : arithSlot k < 2 + 5 * s := by dsimp [arithSlot]; omega
    rw [extendFive_lt _ _ _ _ _ _ _ hslot, hOut₀ k hks]
  · have hkeq : k = s := by omega
    have hslotEq : arithSlot s = (2 + 5 * s) + 4 := by dsimp [arithSlot]
    rw [hkeq, hslotEq, extendFive_4, hg4]

private theorem compile_bool_steps {V : Type v} :
    ∀ (s : Nat) (l : Nat → BoolExpr V),
      (∀ k, k < s → BoolIsStep l k) →
      ∃ L : Nat → PolyExpr Int V,
        (∀ m, m < 2 + 5 * s → IsStep L m) ∧
        (∀ k, k < s → L (arithSlot k) = (l k).toPoly) ∧
        L 0 = .const 1 ∧
        L 1 = .const (-1)
  | 0, _, _ => by
    let L : Nat → PolyExpr Int V := fun m =>
      if m = 0 then .const 1 else if m = 1 then .const (-1) else .const 0
    refine ⟨L, ?_, ?_, rfl, rfl⟩
    · intro m hm
      by_cases hm0 : m = 0
      · subst hm0; exact Or.inr (Or.inl ⟨1, rfl⟩)
      · have hm1 : m = 1 := by omega
        subst hm1; exact Or.inr (Or.inl ⟨-1, rfl⟩)
    · intro k hk
      omega
  | s + 1, l, hl => by
    rcases compile_bool_steps s l (fun k hk => hl k (by omega)) with
      ⟨L₀, hSteps₀, hOut₀, hOne₀, hNegOne₀⟩
    let base : Nat := 2 + 5 * s
    have h0b : 0 < base := by dsimp [base]; omega
    have h1b : 1 < base := by dsimp [base]; omega
    have hBoundEq : 2 + 5 * (s + 1) = base + 5 := by dsimp [base]; omega
    rw [hBoundEq]
    rcases hl s (Nat.lt_succ_self s) with
      ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, hnot⟩ | ⟨i, hi, j, hj, hand⟩ | ⟨i, hi, j, hj, hor⟩
    · -- Case `var v`
      let L := extendFive L₀ base (.var v) (.var v) (.var v) (.var v) (.var v)
      refine ⟨L, extendFive_steps hSteps₀
        (Or.inl ⟨v, extendFive_0 ..⟩)
        (Or.inl ⟨v, extendFive_1 ..⟩)
        (Or.inl ⟨v, extendFive_2 ..⟩)
        (Or.inl ⟨v, extendFive_3 ..⟩)
        (Or.inl ⟨v, extendFive_4 ..⟩),
        extendFive_out hOut₀ (by rw [hv, BoolExpr.toPoly]),
        (extendFive_lt _ _ _ _ _ _ _ h0b).trans hOne₀,
        (extendFive_lt _ _ _ _ _ _ _ h1b).trans hNegOne₀⟩
    · -- Case `const c`
      let val : Int := if c then 1 else 0
      let L := extendFive L₀ base (.const val) (.const val) (.const val) (.const val) (.const val)
      refine ⟨L, extendFive_steps hSteps₀
        (Or.inr (Or.inl ⟨val, extendFive_0 ..⟩))
        (Or.inr (Or.inl ⟨val, extendFive_1 ..⟩))
        (Or.inr (Or.inl ⟨val, extendFive_2 ..⟩))
        (Or.inr (Or.inl ⟨val, extendFive_3 ..⟩))
        (Or.inr (Or.inl ⟨val, extendFive_4 ..⟩)),
        extendFive_out hOut₀ (by rw [hc, BoolExpr.toPoly]),
        (extendFive_lt _ _ _ _ _ _ _ h0b).trans hOne₀,
        (extendFive_lt _ _ _ _ _ _ _ h1b).trans hNegOne₀⟩
    · -- Case `not (l i)`
      let g0 : PolyExpr Int V := .mul (.const (-1)) (l i).toPoly
      let g4 : PolyExpr Int V := .add (.const 1) g0
      let L := extendFive L₀ base g0 (.const 0) (.const 0) (.const 0) g4
      have hiSlot : arithSlot i < base := by dsimp [arithSlot, base]; omega
      refine ⟨L, extendFive_steps hSteps₀ ?_ ?_ ?_ ?_ ?_,
        extendFive_out hOut₀ (by rw [hnot, BoolExpr.toPoly]),
        (extendFive_lt _ _ _ _ _ _ _ h0b).trans hOne₀,
        (extendFive_lt _ _ _ _ _ _ _ h1b).trans hNegOne₀⟩
      · refine Or.inr (Or.inr (Or.inr ⟨1, h1b, arithSlot i, hiSlot, ?_⟩))
        rw [extendFive_0, extendFive_lt _ _ _ _ _ _ _ h1b, hNegOne₀,
            extendFive_lt _ _ _ _ _ _ _ hiSlot, hOut₀ i hi]
      · exact Or.inr (Or.inl ⟨0, extendFive_1 ..⟩)
      · exact Or.inr (Or.inl ⟨0, extendFive_2 ..⟩)
      · exact Or.inr (Or.inl ⟨0, extendFive_3 ..⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨0, by omega, base, by omega, ?_⟩))
        rw [extendFive_4, extendFive_lt _ _ _ _ _ _ _ h0b, hOne₀, extendFive_0]
    · -- Case `and (l i) (l j)`
      let g4 : PolyExpr Int V := .mul (l i).toPoly (l j).toPoly
      let L := extendFive L₀ base (.const 0) (.const 0) (.const 0) (.const 0) g4
      have hiSlot : arithSlot i < base := by dsimp [arithSlot, base]; omega
      have hjSlot : arithSlot j < base := by dsimp [arithSlot, base]; omega
      refine ⟨L, extendFive_steps hSteps₀
        (Or.inr (Or.inl ⟨0, extendFive_0 ..⟩))
        (Or.inr (Or.inl ⟨0, extendFive_1 ..⟩))
        (Or.inr (Or.inl ⟨0, extendFive_2 ..⟩))
        (Or.inr (Or.inl ⟨0, extendFive_3 ..⟩))
        ?_,
        extendFive_out hOut₀ (by rw [hand, BoolExpr.toPoly]),
        (extendFive_lt _ _ _ _ _ _ _ h0b).trans hOne₀,
        (extendFive_lt _ _ _ _ _ _ _ h1b).trans hNegOne₀⟩
      refine Or.inr (Or.inr (Or.inr ⟨arithSlot i, by omega, arithSlot j, by omega, ?_⟩))
      rw [extendFive_4, extendFive_lt _ _ _ _ _ _ _ hiSlot, hOut₀ i hi,
          extendFive_lt _ _ _ _ _ _ _ hjSlot, hOut₀ j hj]
    · -- Case `or (l i) (l j)`
      let g0 : PolyExpr Int V := .add (l i).toPoly (l j).toPoly
      let g1 : PolyExpr Int V := .mul (l i).toPoly (l j).toPoly
      let g2 : PolyExpr Int V := .mul (.const (-1)) g1
      let g4 : PolyExpr Int V := .add g0 g2
      let L := extendFive L₀ base g0 g1 g2 (.const 0) g4
      have hiSlot : arithSlot i < base := by dsimp [arithSlot, base]; omega
      have hjSlot : arithSlot j < base := by dsimp [arithSlot, base]; omega
      refine ⟨L, extendFive_steps hSteps₀ ?_ ?_ ?_ ?_ ?_,
        extendFive_out hOut₀ (by rw [hor, BoolExpr.toPoly]),
        (extendFive_lt _ _ _ _ _ _ _ h0b).trans hOne₀,
        (extendFive_lt _ _ _ _ _ _ _ h1b).trans hNegOne₀⟩
      · refine Or.inr (Or.inr (Or.inl ⟨arithSlot i, hiSlot, arithSlot j, hjSlot, ?_⟩))
        rw [extendFive_0, extendFive_lt _ _ _ _ _ _ _ hiSlot, hOut₀ i hi,
            extendFive_lt _ _ _ _ _ _ _ hjSlot, hOut₀ j hj]
      · refine Or.inr (Or.inr (Or.inr ⟨arithSlot i, by omega, arithSlot j, by omega, ?_⟩))
        rw [extendFive_1, extendFive_lt _ _ _ _ _ _ _ hiSlot, hOut₀ i hi,
            extendFive_lt _ _ _ _ _ _ _ hjSlot, hOut₀ j hj]
      · refine Or.inr (Or.inr (Or.inr ⟨1, by omega, base + 1, by omega, ?_⟩))
        rw [extendFive_2, extendFive_lt _ _ _ _ _ _ _ h1b, hNegOne₀, extendFive_1]
      · exact Or.inr (Or.inl ⟨0, extendFive_3 ..⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨base, by omega, base + 2, by omega, ?_⟩))
        rw [extendFive_4, extendFive_0, extendFive_2]

/--
**Linear-size DAG arithmetization theorem**:
Every `s`-gate straight-line Boolean circuit computing `b` compiles into a
`(2 + 5 * s)`-gate straight-line integer arithmetic circuit computing `b.toPoly`,
which agrees with `b` on `{0, 1}^V`.
-/
theorem arithmetize_bool_circuit {V : Type v} {b : BoolExpr V} {s : Nat}
    (hBool : BoolComputes b s) :
    ArithComputes b.toPoly (2 + 5 * s) ∧
      ∀ x : V → Bool,
        b.toPoly.eval intSemiringOps (bitEnv x) = if b.eval x then 1 else 0 := by
  refine ⟨?_, BoolExpr.eval_toPoly b⟩
  rcases hBool with ⟨l, hl, out, hout, rfl⟩
  rcases compile_bool_steps s l hl with ⟨L, hSteps, hOut, _, _⟩
  refine ⟨L, hSteps, arithSlot out, ?_, hOut out hout⟩
  dsimp [arithSlot]
  omega

/--
Explicit two-stage pipeline from a Boolean language `L ∈ P` to a concrete `VP`
polynomial family `f` over `Int`:
1. `P ⊆ P/poly` (`boolFamilyOfP`): `P M L` yields polynomial-size Boolean
   circuits (which `arithmetize_bool_circuit` automatically turns into
   polynomial-size `Int` arithmetic circuits on `{0, 1}^n`); and
2. `liftArithmetizedToVP`: those polynomial-size `{0, 1}` arithmetic circuits
   lift to degree-bounded polynomial circuits computing `f` in `IsConcreteVP`.
-/
structure CircuitLiftBridge (Input : Type u) (M : ComplexityModel Input)
    (L : Language Input) (f : ArithFamily Int) where
  inNP : NP M L
  arityOf : Nat → Nat
  boolFamilyOfP : P M L →
    ∃ C : Nat, ∀ n : Nat, ∃ b : BoolExpr (Fin (arityOf n)),
      BoolComputes b (n ^ C + C)
  liftArithmetizedToVP :
    (∃ C : Nat, ∀ n : Nat, ∃ p : PolyExpr Int (Fin (arityOf n)),
      ArithComputes p (2 + 5 * (n ^ C + C))) →
    IsConcreteVP intSemiringOps f

/--
Under a `CircuitLiftBridge`, `P M L` implies `IsConcreteVP intSemiringOps f` by
applying `arithmetize_bool_circuit` at each input length `n` and lifting.
-/
theorem isConcreteVP_of_p_via_arithmetization (M : ComplexityModel Input)
    (L : Language Input) (f : ArithFamily Int)
    (B : CircuitLiftBridge Input M L f) (hP : P M L) :
    IsConcreteVP intSemiringOps f := by
  apply B.liftArithmetizedToVP
  rcases B.boolFamilyOfP hP with ⟨C, hCirc⟩
  refine ⟨C, fun n => ?_⟩
  rcases hCirc n with ⟨b, hb⟩
  exact ⟨b.toPoly, (arithmetize_bool_circuit hb).1⟩

end PNP
