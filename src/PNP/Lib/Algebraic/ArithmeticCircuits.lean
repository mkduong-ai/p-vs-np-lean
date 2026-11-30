import PNP.Lib.Algebraic.Valiant

/-!
# Concrete straight-line arithmetic circuits, `VP`, and `VNP`

This module formalizes concrete straight-line arithmetic circuits, polynomial
degree bounds, Boolean hypercube summation, and concrete `VP`/`VNP` classes in
pure Lean 4 core (without Mathlib dependencies), instantiating `AlgebraicModel`.

Circuit step definitions (`IsStep`, `ArithComputes`, `CSize`), structural
closure lemmas (`mono`, `mapRing`, `renameVars`, `join`), `VP ⊆ VNP`, and the
superpolynomial lower-bound-to-separation deduction are adapted to Lean 4 core
from:
* Anthropic, `formal-math/vp-vnp` (`Statement.lean`, `Nc/Final/CClasses.lean`,
  `Paper/Rate.lean`, `Paper/Fields.lean`), Apache-2.0, commit `db8472ee`; and
* OpenAI, `math/lean/ComparatorChallenges/ArithmeticHierarchy.lean`, commit
  `3344da59`.
-/

namespace PNP

universe u v

/-- Minimal operations needed to evaluate arithmetic circuits over `R`. -/
structure SemiringOps (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R

/-- Standard integer semiring operations. -/
def intSemiringOps : SemiringOps Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul

/-- Formal multivariate polynomial syntax tree over scalars `R` and variables `V`. -/
inductive PolyExpr (R : Type u) (V : Type v) where
  | var : V → PolyExpr R V
  | const : R → PolyExpr R V
  | add : PolyExpr R V → PolyExpr R V → PolyExpr R V
  | mul : PolyExpr R V → PolyExpr R V → PolyExpr R V

namespace PolyExpr

/-- Evaluate a formal polynomial expression in `R` under variable assignment `env`. -/
def eval {R : Type u} {V : Type v} (ops : SemiringOps R) (env : V → R) :
    PolyExpr R V → R
  | .var v => env v
  | .const a => a
  | .add p q => ops.add (eval ops env p) (eval ops env q)
  | .mul p q => ops.mul (eval ops env p) (eval ops env q)

/-- Syntactic total degree upper bound of a formal polynomial expression. -/
def synDegree {R : Type u} {V : Type v} : PolyExpr R V → Nat
  | .var _ => 1
  | .const _ => 0
  | .add p q => Nat.max p.synDegree q.synDegree
  | .mul p q => p.synDegree + q.synDegree

/-- Map scalar constants along `φ : R → S`. -/
def mapRing {R : Type u} {S : Type u} {V : Type v} (φ : R → S) :
    PolyExpr R V → PolyExpr S V
  | .var v => .var v
  | .const a => .const (φ a)
  | .add p q => .add (mapRing φ p) (mapRing φ q)
  | .mul p q => .mul (mapRing φ p) (mapRing φ q)

/-- Rename variables along `f : V → W`. -/
def renameVars {R : Type u} {V W : Type v} (f : V → W) :
    PolyExpr R V → PolyExpr R W
  | .var v => .var (f v)
  | .const a => .const a
  | .add p q => .add (renameVars f p) (renameVars f q)
  | .mul p q => .mul (renameVars f p) (renameVars f q)

theorem synDegree_renameVars {R : Type u} {V W : Type v} (f : V → W)
    (p : PolyExpr R V) : (p.renameVars f).synDegree = p.synDegree := by
  induction p with
  | var _ => rfl
  | const _ => rfl
  | add p q ihp ihq => simp [renameVars, synDegree, ihp, ihq]
  | mul p q ihp ihq => simp [renameVars, synDegree, ihp, ihq]

theorem eval_renameVars {R : Type u} {V W : Type v} (ops : SemiringOps R)
    (f : V → W) (env : W → R) (p : PolyExpr R V) :
    (p.renameVars f).eval ops env = p.eval ops (fun v => env (f v)) := by
  induction p with
  | var _ => rfl
  | const _ => rfl
  | add p q ihp ihq => simp [renameVars, eval, ihp, ihq]
  | mul p q ihp ihq => simp [renameVars, eval, ihp, ihq]

end PolyExpr

/--
Gate `k` of straight-line program `l` is a variable, scalar constant, or the
sum or product of two earlier gates `i, j < k`.
-/
def IsStep {R : Type u} {V : Type v} (l : Nat → PolyExpr R V) (k : Nat) : Prop :=
  (∃ v : V, l k = .var v) ∨
  (∃ a : R, l k = .const a) ∨
  (∃ i, i < k ∧ ∃ j, j < k ∧ l k = .add (l i) (l j)) ∨
  (∃ i, i < k ∧ ∃ j, j < k ∧ l k = .mul (l i) (l j))

/-- `p` is computed by a straight-line arithmetic circuit of at most `s` gates. -/
def ArithComputes {R : Type u} {V : Type v} (p : PolyExpr R V) (s : Nat) : Prop :=
  ∃ l : Nat → PolyExpr R V, (∀ k, k < s → IsStep l k) ∧ ∃ k, k < s ∧ l k = p

namespace ArithComputes

/-- Padding a circuit with constant gates preserves computation for larger size bounds. -/
theorem mono {R : Type u} {V : Type v} (zero : R) {p : PolyExpr R V} {s t : Nat}
    (h : ArithComputes p s) (hst : s ≤ t) : ArithComputes p t := by
  rcases h with ⟨l, hl, a, ha, rfl⟩
  refine ⟨fun k => if k < s then l k else .const zero, ?_, a, Nat.lt_of_lt_of_le ha hst, ?_⟩
  · intro k hk
    by_cases hks : k < s
    · rcases hl k hks with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨v, by simp [hks, hv]⟩
      · exact Or.inr (Or.inl ⟨c, by simp [hks, hc]⟩)
      · have his : i < s := Nat.lt_trans hi hks
        have hjs : j < s := Nat.lt_trans hj hks
        exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hks, his, hjs, hij]⟩))
      · have his : i < s := Nat.lt_trans hi hks
        have hjs : j < s := Nat.lt_trans hj hks
        exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hks, his, hjs, hij]⟩))
    · exact Or.inr (Or.inl ⟨zero, by simp [hks]⟩)
  · simp [ha]

/-- Mapping scalar constants preserves circuit gate count. -/
theorem mapRing {R S : Type u} {V : Type v} (φ : R → S) {p : PolyExpr R V} {s : Nat}
    (h : ArithComputes p s) : ArithComputes (p.mapRing φ) s := by
  rcases h with ⟨l, hl, a, ha, rfl⟩
  refine ⟨fun k => (l k).mapRing φ, ?_, a, ha, rfl⟩
  intro k hk
  rcases hl k hk with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
  · exact Or.inl ⟨v, by simp [hv, PolyExpr.mapRing]⟩
  · exact Or.inr (Or.inl ⟨φ c, by simp [hc, PolyExpr.mapRing]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hij, PolyExpr.mapRing]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hij, PolyExpr.mapRing]⟩))

/-- Variable renaming preserves circuit gate count. -/
theorem renameVars {R : Type u} {V W : Type v} (f : V → W) {p : PolyExpr R V} {s : Nat}
    (h : ArithComputes p s) : ArithComputes (p.renameVars f) s := by
  rcases h with ⟨l, hl, a, ha, rfl⟩
  refine ⟨fun k => (l k).renameVars f, ?_, a, ha, rfl⟩
  intro k hk
  rcases hl k hk with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
  · exact Or.inl ⟨f v, by simp [hv, PolyExpr.renameVars]⟩
  · exact Or.inr (Or.inl ⟨c, by simp [hc, PolyExpr.renameVars]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hij, PolyExpr.renameVars]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hij, PolyExpr.renameVars]⟩))

/-- Concatenating two circuits with one binary output gate uses `s + t + 1` gates. -/
theorem join {R : Type u} {V : Type v} {p q r : PolyExpr R V} {s t : Nat}
    (hp : ArithComputes p s) (hq : ArithComputes q t)
    (hr : r = .add p q ∨ r = .mul p q) : ArithComputes r (s + t + 1) := by
  rcases hp with ⟨l, hl, a, ha, rfl⟩
  rcases hq with ⟨l', hl', b, hb, rfl⟩
  let L : Nat → PolyExpr R V := fun k =>
    if k < s then l k else if k < s + t then l' (k - s) else r
  have hL1 : ∀ k, k < s → L k = l k := fun k hk => if_pos hk
  have hL2 : ∀ k, k < t → L (s + k) = l' k := by
    intro k hk
    have hns : ¬ (s + k < s) := by omega
    have hst : s + k < s + t := by omega
    simp [L, hns, hst]
  have hL3 : L (s + t) = r := by
    have hns : ¬ (s + t < s) := by omega
    have hnst : ¬ (s + t < s + t) := by omega
    simp [L, hns, hnst]
  refine ⟨L, ?_, s + t, by omega, hL3⟩
  intro k hk
  by_cases hks : k < s
  · unfold IsStep
    rw [hL1 k hks]
    rcases hl k hks with hv | hc | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj,
        by rw [hL1 i (by omega), hL1 j (by omega), hij]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj,
        by rw [hL1 i (by omega), hL1 j (by omega), hij]⟩))
  · by_cases hkst : k < s + t
    · have hksub : k - s < t := by omega
      have hkeq : s + (k - s) = k := by omega
      unfold IsStep
      rw [← hkeq, hL2 (k - s) hksub]
      rcases hl' (k - s) hksub with hv | hc | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl hv
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (Or.inl ⟨s + i, by omega, s + j, by omega,
          by rw [hL2 i (by omega), hL2 j (by omega), hij]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨s + i, by omega, s + j, by omega,
          by rw [hL2 i (by omega), hL2 j (by omega), hij]⟩))
    · have hkeq : k = s + t := by omega
      subst hkeq
      unfold IsStep
      rw [hL3]
      rcases hr with hr | hr
      · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, s + b, by omega,
          by rw [hL1 a ha, hL2 b hb, hr]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, s + b, by omega,
          by rw [hL1 a ha, hL2 b hb, hr]⟩))

end ArithComputes

/-- Joint gate-count and syntactic-degree bound (`CSize` in `vp-vnp`). -/
def CSize {R : Type u} {V : Type v} (p : PolyExpr R V) (s d : Nat) : Prop :=
  ArithComputes p s ∧ p.synDegree ≤ d

namespace CSize

theorem mono {R : Type u} {V : Type v} (zero : R) {p : PolyExpr R V} {s d s' d' : Nat}
    (h : CSize p s d) (hs : s ≤ s') (hd : d ≤ d') : CSize p s' d' :=
  ⟨h.1.mono zero hs, Nat.le_trans h.2 hd⟩

theorem var {R : Type u} {V : Type v} (v : V) : CSize (.var v : PolyExpr R V) 1 1 :=
  ⟨⟨fun _ => .var v, fun _ _ => Or.inl ⟨v, rfl⟩, 0, by omega, rfl⟩, Nat.le_refl 1⟩

theorem const {R : Type u} {V : Type v} (a : R) : CSize (.const a : PolyExpr R V) 1 0 :=
  ⟨⟨fun _ => .const a, fun _ _ => Or.inr (Or.inl ⟨a, rfl⟩), 0, by omega, rfl⟩, Nat.le_refl 0⟩

theorem add {R : Type u} {V : Type v} {p q : PolyExpr R V} {s t d : Nat}
    (hp : CSize p s d) (hq : CSize q t d) : CSize (.add p q) (s + t + 1) d := by
  refine ⟨hp.1.join hq.1 (Or.inl rfl), ?_⟩
  have h1 := hp.2
  have h2 := hq.2
  simp only [PolyExpr.synDegree, Nat.max_def]
  split <;> omega

theorem mul {R : Type u} {V : Type v} {p q : PolyExpr R V} {s t d e : Nat}
    (hp : CSize p s d) (hq : CSize q t e) : CSize (.mul p q) (s + t + 1) (d + e) :=
  ⟨hp.1.join hq.1 (Or.inr rfl), Nat.add_le_add hp.2 hq.2⟩

end CSize

/--
A family of polynomial functions over `R` indexed by `n`, with `arity n` finite
input variables `Fin (arity n)`.
-/
structure ArithFamily (R : Type u) where
  arity : Nat → Nat
  evalAt : (n : Nat) → (Fin (arity n) → R) → R

/-- `f` at index `n` is computed by a size-`s`, degree-`d` arithmetic circuit. -/
def ComputesAt {R : Type u} (ops : SemiringOps R) (f : ArithFamily R)
    (n s d : Nat) : Prop :=
  ∃ p : PolyExpr R (Fin (f.arity n)),
    CSize p s d ∧ ∀ x : Fin (f.arity n) → R, p.eval ops x = f.evalAt n x

/-- OpenAI-style asymptotic polynomial bound (`PolynomiallyBounded`). -/
def PolynomiallyBounded (g : Nat → Nat) : Prop :=
  ∃ A d N : Nat, ∀ n, N ≤ n → g n ≤ A * n ^ d

/--
Family-level `VP` predicate: arity, syntactic degree, and exact straight-line
circuit size are bounded by `n ^ C + C` for all `n`.
-/
def IsConcreteVP {R : Type u} (ops : SemiringOps R) (f : ArithFamily R) : Prop :=
  ∃ C : Nat, ∀ n : Nat,
    f.arity n ≤ n ^ C + C ∧ ComputesAt ops f n (n ^ C + C) (n ^ C + C)

/-- Sum a function `g : (Fin m → Bool) → R` over all `2 ^ m` Boolean bit vectors. -/
def hypercubeSum {R : Type u} (ops : SemiringOps R) :
    (m : Nat) → ((Fin m → Bool) → R) → R
  | 0, g => g (fun i => Fin.elim0 i)
  | m + 1, g =>
      ops.add
        (hypercubeSum ops m (fun tail => g (Fin.cases false (fun j => tail j))))
        (hypercubeSum ops m (fun tail => g (Fin.cases true (fun j => tail j))))

/-- Extend an `a`-variable input `x` with an `m`-bit Boolean witness `e` in `{0, 1}^m`. -/
def extendBits {R : Type u} (ops : SemiringOps R) {a m : Nat}
    (x : Fin a → R) (e : Fin m → Bool) : Fin (a + m) → R :=
  fun idx =>
    if h : idx.val < a then
      x ⟨idx.val, h⟩
    else
      if e ⟨idx.val - a, by omega⟩ then ops.one else ops.zero

/--
Family-level `VNP` predicate: `f` is obtained by summing an `IsConcreteVP`
verifier family over `r n` Boolean witness variables in `{0, 1}^{r n}`.
-/
def IsConcreteVNP {R : Type u} (ops : SemiringOps R) (f : ArithFamily R) : Prop :=
  ∃ (r : Nat → Nat) (evalWit : (n : Nat) → (Fin (f.arity n + r n) → R) → R),
    IsConcreteVP ops { arity := fun n => f.arity n + r n, evalAt := evalWit } ∧
    ∀ n (x : Fin (f.arity n) → R),
      f.evalAt n x = hypercubeSum ops (r n) (fun e => evalWit n (extendBits ops x e))

/--
`IsConcreteVP → IsConcreteVNP` (adapted from Valiant 1979 / `vp-vnp` `vp_subset_vnp`):
every `VP` family is a `VNP` sum over zero witness bits (`r n = 0`).
-/
theorem isConcreteVP_implies_isConcreteVNP {R : Type u} (ops : SemiringOps R)
    (f : ArithFamily R) (hf : IsConcreteVP ops f) : IsConcreteVNP ops f := by
  rcases hf with ⟨C, hC⟩
  refine ⟨fun _ => 0, fun n z => f.evalAt n (fun i => z ⟨i.val, by omega⟩), ?_, ?_⟩
  · refine ⟨C, fun n => ?_⟩
    rcases hC n with ⟨hArity, p, hpCSize, hpEval⟩
    refine ⟨by dsimp only; omega, ?_⟩
    let embed : Fin (f.arity n) → Fin (f.arity n + 0) :=
      fun i => ⟨i.val, Nat.lt_add_right 0 i.isLt⟩
    refine ⟨p.renameVars embed, ?_, ?_⟩
    · refine ⟨hpCSize.1.renameVars embed, ?_⟩
      rw [PolyExpr.synDegree_renameVars]
      exact hpCSize.2
    · intro z
      rw [PolyExpr.eval_renameVars]
      exact hpEval (fun i => z ⟨i.val, Nat.lt_add_right 0 i.isLt⟩)
  · intro n x
    simp only [hypercubeSum]
    have harg : (fun i : Fin (f.arity n) =>
        extendBits ops x (fun j : Fin 0 => Fin.elim0 j) ⟨i.val, by omega⟩) = x := by
      funext i
      have hi : i.val < f.arity n := i.isLt
      simp [extendBits, hi]
    rw [harg]

/--
Evaluation-graph point type used to embed `ArithFamily R` injectively into
`Language (ArithPoint R)` so concrete `VP` and `VNP` instantiate `ComplexityClass`.
-/
structure ArithPoint (R : Type u) where
  index : Nat
  arity : Nat
  input : Fin arity → R
  value : R

/-- Graph of an `ArithFamily R` as a predicate (`Language (ArithPoint R)`). -/
def familyGraph {R : Type u} (f : ArithFamily R) : Language (ArithPoint R) :=
  fun pt => ∃ h : pt.arity = f.arity pt.index, f.evalAt pt.index (h ▸ pt.input) = pt.value

theorem familyGraph_injective {R : Type u} (ops : SemiringOps R)
    {f g : ArithFamily R} (hEq : familyGraph f = familyGraph g) : f = g := by
  have hArity : f.arity = g.arity := by
    funext n
    let z : Fin (f.arity n) → R := fun _ => ops.zero
    have hfMem : familyGraph f ⟨n, f.arity n, z, f.evalAt n z⟩ := ⟨rfl, rfl⟩
    rw [hEq] at hfMem
    rcases hfMem with ⟨h, _⟩
    exact h
  cases f with
  | mk fa fe =>
    cases g with
    | mk ga ge =>
      simp only at hArity
      subst hArity
      congr
      funext n x
      have hfMem : familyGraph ⟨fa, fe⟩ ⟨n, fa n, x, fe n x⟩ := ⟨rfl, rfl⟩
      rw [hEq] at hfMem
      dsimp only [familyGraph] at hfMem
      rcases hfMem with ⟨hw, hVal⟩
      have hwrfl : hw = rfl := Subsingleton.elim hw rfl
      subst hwrfl
      exact hVal.symm

/-- Concrete `VP` as a `ComplexityClass (ArithPoint R)`. -/
def ConcreteVP {R : Type u} (ops : SemiringOps R) : ComplexityClass (ArithPoint R) :=
  fun L => ∃ f : ArithFamily R, L = familyGraph f ∧ IsConcreteVP ops f

/-- Concrete `VNP` as a `ComplexityClass (ArithPoint R)`. -/
def ConcreteVNP {R : Type u} (ops : SemiringOps R) : ComplexityClass (ArithPoint R) :=
  fun L => ∃ f : ArithFamily R, L = familyGraph f ∧ IsConcreteVNP ops f

/-- Class-level inclusion `ConcreteVP ⊆ ConcreteVNP`. -/
theorem concrete_vp_subset_vnp {R : Type u} (ops : SemiringOps R) :
    ClassSubset (ConcreteVP ops) (ConcreteVNP ops) := by
  rintro L ⟨f, rfl, hf⟩
  exact ⟨f, rfl, isConcreteVP_implies_isConcreteVNP ops f hf⟩

/-- Concrete instantiation of `AlgebraicModel` using straight-line arithmetic circuits. -/
def concreteAlgebraicModel {R : Type u} (ops : SemiringOps R) :
    AlgebraicModel (ArithPoint R) where
  vp := ConcreteVP ops
  vnp := ConcreteVNP ops
  vp_subset_vnp := concrete_vp_subset_vnp ops

/--
Abstract property of a superpolynomial size lower-bound predicate `Lower m s`
(such as `Beyond c m s := m ^ (c * (log₂ m) ^ (1/3)) < s` in `vp-vnp` or
`exp(c * (log m) ^ (5/4)) < s` in `openai/math`): for every polynomial exponent
`C`, some `m ≥ m₀` fails `Lower m (m ^ C + C)`.
-/
def SuperpolyGrowth (Lower : Nat → Nat → Prop) (m₀ : Nat) : Prop :=
  ∀ C : Nat, ∃ m : Nat, m₀ ≤ m ∧ ¬ Lower m (m ^ C + C)

/-- Every circuit computing `f` at index `m ≥ m₀` obeys gate lower bound `Lower m s`. -/
def HasCircuitLowerBound {R : Type u} (ops : SemiringOps R) (f : ArithFamily R)
    (Lower : Nat → Nat → Prop) (m₀ : Nat) : Prop :=
  ∀ m : Nat, m₀ ≤ m → ∀ s d : Nat, ComputesAt ops f m s d → Lower m s

/--
Any polynomial family obeying a superpolynomial gate lower bound lies outside
`IsConcreteVP` (adapted from `vp-vnp` `Paper.cor_allclasses`).
-/
theorem not_isConcreteVP_of_lower_bound {R : Type u} (ops : SemiringOps R)
    (f : ArithFamily R) (Lower : Nat → Nat → Prop) (m₀ : Nat)
    (hGrowth : SuperpolyGrowth Lower m₀)
    (hBound : HasCircuitLowerBound ops f Lower m₀) :
    ¬ IsConcreteVP ops f := by
  rintro ⟨C, hC⟩
  rcases hGrowth C with ⟨m, hm, hNotLower⟩
  exact hNotLower (hBound m hm (m ^ C + C) (m ^ C + C) (hC m).2)

/-- Graph-level non-membership in `ConcreteVP` from a superpolynomial lower bound. -/
theorem not_in_concrete_vp_of_lower_bound {R : Type u} (ops : SemiringOps R)
    (f : ArithFamily R) (Lower : Nat → Nat → Prop) (m₀ : Nat)
    (hGrowth : SuperpolyGrowth Lower m₀)
    (hBound : HasCircuitLowerBound ops f Lower m₀) :
    ¬ ConcreteVP ops (familyGraph f) := by
  rintro ⟨g, hEq, hgVP⟩
  have hfg : f = g := familyGraph_injective ops hEq
  subst hfg
  exact not_isConcreteVP_of_lower_bound ops f Lower m₀ hGrowth hBound hgVP

/--
An `IsConcreteVNP` family (such as the Hamiltonian cycle polynomial `HC_m` or
permanent `Perm_m`) with a superpolynomial circuit lower bound establishes
`ValiantConjecture` (`ConcreteVP ⊂ ConcreteVNP`).
-/
theorem concrete_valiant_of_superpoly_vnp_witness {R : Type u} (ops : SemiringOps R)
    (f : ArithFamily R) (Lower : Nat → Nat → Prop) (m₀ : Nat)
    (hVNP : IsConcreteVNP ops f)
    (hGrowth : SuperpolyGrowth Lower m₀)
    (hBound : HasCircuitLowerBound ops f Lower m₀) :
    ValiantConjecture (concreteAlgebraicModel ops) :=
  valiant_of_vnp_witness (concreteAlgebraicModel ops) (familyGraph f)
    ⟨f, rfl, hVNP⟩
    (not_in_concrete_vp_of_lower_bound ops f Lower m₀ hGrowth hBound)

/--
An `IsConcreteVNP` family with a superpolynomial circuit lower bound separates
`ConcreteVP` from `ConcreteVNP` (`ConcreteVP ≠ ConcreteVNP`).
-/
theorem concrete_vp_ne_vnp_of_superpoly_vnp_witness {R : Type u} (ops : SemiringOps R)
    (f : ArithFamily R) (Lower : Nat → Nat → Prop) (m₀ : Nat)
    (hVNP : IsConcreteVNP ops f)
    (hGrowth : SuperpolyGrowth Lower m₀)
    (hBound : HasCircuitLowerBound ops f Lower m₀) :
    ConcreteVP ops ≠ ConcreteVNP ops :=
  vp_ne_vnp_of_valiant (concreteAlgebraicModel ops)
    (concrete_valiant_of_superpoly_vnp_witness ops f Lower m₀ hVNP hGrowth hBound)

end PNP
