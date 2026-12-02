import PNP.Lib.Algebraic.ArithmeticCircuits

/-!
# Explicit Hamiltonian Cycle polynomial family `HC_m ∈ IsConcreteVNP`

This module defines the directed Hamiltonian cycle polynomial family `hcFamily`
over `Int` (`m * m` edge variables) and proves constructively that
`IsConcreteVNP intSemiringOps hcFamily`.

A Boolean witness matrix `p : Fin m → Fin m → Bool` encodes a cycle ordering
`(v_0, v_1, ..., v_{m-1})` with `v_0 = 0` (`p_{0,0} = true`), where `p_{t,v}`
indicates that vertex `v` appears at step `t`. The verifier polynomial checks
row/column permutation constraints and `p_{0,0} = 1`, then multiplies the step
edge weights `∑_{u,v} p_{t,u} * p_{t+1,v} * x_{u,v}`.
-/

namespace PNP

section ListHelpers

/-- Fold a list of `PolyExpr` with addition. -/
def sumPolyList {R : Type} (zero : R) {V : Type} : List (PolyExpr R V) → PolyExpr R V
  | [] => .const zero
  | [p] => p
  | p :: ps => .add p (sumPolyList zero ps)

/-- Fold a list of `PolyExpr` with multiplication. -/
def prodPolyList {R : Type} (one : R) {V : Type} : List (PolyExpr R V) → PolyExpr R V
  | [] => .const one
  | [p] => p
  | p :: ps => .mul p (prodPolyList one ps)

theorem eval_sumPolyList {V : Type} (env : V → Int) (ps : List (PolyExpr Int V)) :
    (sumPolyList 0 ps).eval intSemiringOps env =
      ps.foldr (fun p acc => p.eval intSemiringOps env + acc) 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp [sumPolyList, intSemiringOps]
    | cons q qs =>
      simp only [sumPolyList, PolyExpr.eval, intSemiringOps] at ih ⊢
      rw [ih]
      rfl

theorem eval_prodPolyList {V : Type} (env : V → Int) (ps : List (PolyExpr Int V)) :
    (prodPolyList 1 ps).eval intSemiringOps env =
      ps.foldr (fun p acc => p.eval intSemiringOps env * acc) 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp [prodPolyList, intSemiringOps]
    | cons q qs =>
      simp only [prodPolyList, PolyExpr.eval, intSemiringOps] at ih ⊢
      rw [ih]
      rfl

theorem csize_sumPolyList {V : Type} (ps : List (PolyExpr Int V)) (s d : Nat)
    (h : ∀ p ∈ ps, CSize p s d) :
    CSize (sumPolyList 0 ps) (ps.length * (s + 1) + 1) d := by
  induction ps with
  | nil =>
    exact (CSize.const 0).mono 0 (by simp) (Nat.zero_le _)
  | cons p ps ih =>
    cases ps with
    | nil =>
      have hp := h p (by simp)
      exact hp.mono 0 (by simp; omega) (Nat.le_refl _)
    | cons q qs =>
      have hp := h p (by simp)
      have hps := ih (fun r hr => h r (by simp [hr]))
      have hadd := CSize.add hp hps
      refine hadd.mono 0 ?_ (Nat.le_refl _)
      simp only [List.length_cons, Nat.succ_mul]
      omega

theorem csize_prodPolyList {V : Type} (ps : List (PolyExpr Int V)) (s d : Nat)
    (h : ∀ p ∈ ps, CSize p s d) :
    CSize (prodPolyList 1 ps) (ps.length * (s + 1) + 1) (ps.length * d) := by
  induction ps with
  | nil =>
    exact (CSize.const 1).mono 0 (by simp) (by simp)
  | cons p ps ih =>
    cases ps with
    | nil =>
      have hp := h p (by simp)
      exact hp.mono 0 (by simp; omega) (by simp)
    | cons q qs =>
      have hp := h p (by simp)
      have hps := ih (fun r hr => h r (by simp [hr]))
      have hmul := CSize.mul hp hps
      refine hmul.mono 0 ?_ ?_
      · simp only [List.length_cons, Nat.succ_mul]; omega
      · simp only [List.length_cons, Nat.succ_mul]; omega

end ListHelpers

section CycleSpec

/-- Canonical list `[0, 1, ..., m - 1] : List (Fin m)`. -/
def finList (m : Nat) : List (Fin m) :=
  List.finRange m

theorem mem_finList {m : Nat} (i : Fin m) : i ∈ finList m :=
  List.mem_finRange i

theorem nodup_finList (m : Nat) : (finList m).Nodup :=
  List.nodup_finRange m

theorem length_finList (m : Nat) : (finList m).length = m :=
  List.length_finRange

/-- Ordered pairs `(i, j)` in `Fin m` with `i.val < j.val`. -/
def orderedPairs (m : Nat) : List (Fin m × Fin m) :=
  (finList m).flatMap fun i =>
    ((finList m).filter (fun j => decide (i.val < j.val))).map fun j => (i, j)

theorem length_orderedPairs_le (m : Nat) : (orderedPairs m).length ≤ m * m := by
  unfold orderedPairs
  have hlen : ∀ i : Fin m,
      (((finList m).filter (fun j => decide (i.val < j.val))).map fun j => (i, j)).length ≤ m := by
    intro i
    rw [List.length_map]
    calc ((finList m).filter _).length ≤ (finList m).length := List.length_filter_le _ _
      _ = m := length_finList m
  have hflat : ∀ (l : List (Fin m)),
      (l.flatMap fun i => ((finList m).filter (fun j => decide (i.val < j.val))).map fun j => (i, j)).length
        ≤ l.length * m := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := hlen a
      omega
  calc (orderedPairs m).length ≤ (finList m).length * m := hflat (finList m)
    _ = m * m := by rw [length_finList]

/-- Count how many elements of `l` satisfy `pred`. -/
def countTrue {α : Type} (pred : α → Bool) (l : List α) : Nat :=
  l.foldr (fun a acc => if pred a then acc + 1 else acc) 0

theorem countTrue_eq_length_filter {α : Type} (pred : α → Bool) (l : List α) :
    countTrue pred l = (l.filter pred).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [countTrue, List.foldr_cons, List.filter_cons]
    cases h : pred a <;> simp_all [countTrue]

/-- Check whether `e : Fin (m * m) → Bool` is a valid cycle-order permutation matrix with `e(0,0) = true`. -/
def isValidCycleMatrix (m : Nat) (e : Fin (m * m) → Bool) : Bool :=
  match m with
  | 0 => true
  | m' + 1 =>
    let n := m' + 1
    e ⟨0, Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos m')⟩ &&
    (finList n).all (fun t =>
      decide (countTrue (fun v => e ⟨t.val * n + v.val, by
        have ht := t.isLt; have hv := v.isLt
        calc t.val * n + v.val < t.val * n + n := Nat.add_lt_add_left hv _
          _ = (t.val + 1) * n := by rw [Nat.succ_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n ht⟩) (finList n) == 1)) &&
    (finList n).all (fun v =>
      decide (countTrue (fun t => e ⟨t.val * n + v.val, by
        have ht := t.isLt; have hv := v.isLt
        calc t.val * n + v.val < t.val * n + n := Nat.add_lt_add_left hv _
          _ = (t.val + 1) * n := by rw [Nat.succ_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n ht⟩) (finList n) == 1))

/-- Weight of the cycle encoded by `e` under edge weights `x`. -/
def cycleWeight (m : Nat) (x : Fin (m * m) → Int) (e : Fin (m * m) → Bool) : Int :=
  match m with
  | 0 => 1
  | m' + 1 =>
    let n := m' + 1
    (finList n).foldr (fun t acc =>
      let tNext : Fin n := ⟨(t.val + 1) % n, Nat.mod_lt _ (Nat.succ_pos m')⟩
      let stepSum := (finList n).foldr (fun u accU =>
        (finList n).foldr (fun v accV =>
          let b1 := e ⟨t.val * n + u.val, by
            have ht := t.isLt; have hu := u.isLt
            calc t.val * n + u.val < t.val * n + n := Nat.add_lt_add_left hu _
              _ = (t.val + 1) * n := by rw [Nat.succ_mul]
              _ ≤ n * n := Nat.mul_le_mul_right n ht⟩
          let b2 := e ⟨tNext.val * n + v.val, by
            have ht := tNext.isLt; have hv := v.isLt
            calc tNext.val * n + v.val < tNext.val * n + n := Nat.add_lt_add_left hv _
              _ = (tNext.val + 1) * n := by rw [Nat.succ_mul]
              _ ≤ n * n := Nat.mul_le_mul_right n ht⟩
          let w := if b1 && b2 then x ⟨u.val * n + v.val, by
            have hu := u.isLt; have hv := v.isLt
            calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left hv _
              _ = (u.val + 1) * n := by rw [Nat.succ_mul]
              _ ≤ n * n := Nat.mul_le_mul_right n hu⟩ else 0
          w + accV) accU) 0
      stepSum * acc) 1

/--
The directed Hamiltonian cycle polynomial family `HC_m` over `Int` (`m * m` edge
variables). At index `m`, `hcFamily.evalAt m x` sums the cycle weight over all
Hamiltonian cycles `(v_0 = 0, v_1, ..., v_{m-1})`.
-/
def hcFamily : ArithFamily Int where
  arity m := m * m
  evalAt m x :=
    hypercubeSum intSemiringOps (m * m)
      (fun e => if isValidCycleMatrix m e then cycleWeight m x e else 0)

end CycleSpec

section CircuitConstruction

private def pairIdx (n : Nat) (a b : Fin n) : Fin (n * n) :=
  ⟨a.val * n + b.val, by
    have ha := a.isLt; have hb := b.isLt
    calc a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left hb _
      _ = (a.val + 1) * n := by rw [Nat.succ_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n ha⟩

private def xVar (n : Nat) (u v : Fin n) : PolyExpr Int (Fin (n * n + n * n)) :=
  .var ⟨(pairIdx n u v).val, Nat.lt_add_right (n * n) (pairIdx n u v).isLt⟩

private def pVar (n : Nat) (t v : Fin n) : PolyExpr Int (Fin (n * n + n * n)) :=
  .var ⟨n * n + (pairIdx n t v).val, Nat.add_lt_add_left (pairIdx n t v).isLt (n * n)⟩

private def rowSumPoly (n : Nat) (t : Fin n) : PolyExpr Int (Fin (n * n + n * n)) :=
  sumPolyList 0 ((finList n).map (fun v => pVar n t v))

private def colSumPoly (n : Nat) (v : Fin n) : PolyExpr Int (Fin (n * n + n * n)) :=
  sumPolyList 0 ((finList n).map (fun t => pVar n t v))

private def notBothPoly (a b : PolyExpr Int (Fin (n * n + n * n))) :
    PolyExpr Int (Fin (n * n + n * n)) :=
  .add (.const 1) (.mul (.const (-1)) (.mul a b))

private def rowUniqPoly (n : Nat) (t : Fin n) : PolyExpr Int (Fin (n * n + n * n)) :=
  prodPolyList 1 ((orderedPairs n).map (fun (v₁, v₂) => notBothPoly (pVar n t v₁) (pVar n t v₂)))

private def colUniqPoly (n : Nat) (v : Fin n) : PolyExpr Int (Fin (n * n + n * n)) :=
  prodPolyList 1 ((orderedPairs n).map (fun (t₁, t₂) => notBothPoly (pVar n t₁ v) (pVar n t₂ v)))

private def stepEdgePoly (n : Nat) (hn : 0 < n) (t : Fin n) :
    PolyExpr Int (Fin (n * n + n * n)) :=
  let tNext : Fin n := ⟨(t.val + 1) % n, Nat.mod_lt _ hn⟩
  let terms := (finList n).flatMap fun u =>
    (finList n).map fun v =>
      .mul (.mul (pVar n t u) (pVar n tNext v)) (xVar n u v)
  sumPolyList 0 terms

/--
Polynomial expression computing the `VNP` verifier for `hcFamily` at index `m`
in `m * m + m * m` variables `(x, p)`.
-/
def hcWitPoly : (m : Nat) → PolyExpr Int (Fin (m * m + m * m))
  | 0 => .const 1
  | m' + 1 =>
    let n := m' + 1
    let rowAll := prodPolyList 1 ((finList n).map (rowSumPoly n))
    let rowUniqAll := prodPolyList 1 ((finList n).map (rowUniqPoly n))
    let colAll := prodPolyList 1 ((finList n).map (colSumPoly n))
    let colUniqAll := prodPolyList 1 ((finList n).map (colUniqPoly n))
    let pin00 := pVar n ⟨0, Nat.succ_pos m'⟩ ⟨0, Nat.succ_pos m'⟩
    let edges := prodPolyList 1 ((finList n).map (stepEdgePoly n (Nat.succ_pos m')))
    .mul (.mul (.mul rowAll rowUniqAll) (.mul colAll colUniqAll)) (.mul pin00 edges)

end CircuitConstruction

section EvaluationProof

private theorem foldr_add_bit_eq_countTrue {α : Type} (f : α → Bool) (l : List α) :
    l.foldr (fun a acc => (if f a then (1 : Int) else 0) + acc) 0 =
      (countTrue f l : Int) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons, countTrue] at ih ⊢
    rw [ih]
    cases f a <;> simp <;> omega

private theorem foldr_notBoth_eq {α : Type} (f : α → Bool) (l : List (α × α)) :
    l.foldr (fun (p : α × α) acc =>
        (1 + (-1) * ((if f p.1 then (1 : Int) else 0) *
          (if f p.2 then (1 : Int) else 0))) * acc) 1 =
      if l.all (fun p => !(f p.1 && f p.2)) then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons, List.all_cons]
    rw [ih]
    have hb : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> simp
    rcases hb (f p.1) with h1 | h1 <;> rcases hb (f p.2) with h2 | h2 <;>
      rcases hb (ps.all (fun p => !(f p.1 && f p.2))) with h3 | h3
    all_goals
      simp only [h1, h2]
      rw [h3]
      simp

private theorem countTrue_le_one_iff_no_pair {m : Nat} (f : Fin m → Bool) :
    (countTrue f (finList m) ≤ 1) ↔
      (orderedPairs m).all (fun p => !(f p.1 && f p.2)) = true := by
  rw [countTrue_eq_length_filter]
  have hnd : ((finList m).filter f).Nodup := (nodup_finList m).filter f
  have hall :
      (orderedPairs m).all (fun p => !(f p.1 && f p.2)) = true ↔
        ∀ i j : Fin m, i.val < j.val → !(f i && f j) = true := by
    simp only [orderedPairs, List.all_eq_true, List.mem_flatMap, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · intro h i j hij
      have := h (i, j) ⟨i, mem_finList i, j, ⟨mem_finList j, hij⟩, rfl⟩
      simpa using this
    · intro h p hp
      rcases hp with ⟨i, _, j, ⟨_, hij⟩, rfl⟩
      simpa using h i j hij
  rw [hall]
  constructor
  · intro hle i j hij
    by_cases hfi : f i = true
    · by_cases hfj : f j = true
      · exfalso
        have hi : i ∈ (finList m).filter f := List.mem_filter.mpr ⟨mem_finList i, hfi⟩
        have hj : j ∈ (finList m).filter f := List.mem_filter.mpr ⟨mem_finList j, hfj⟩
        have hne : i ≠ j := fun heq => by subst heq; exact Nat.lt_irrefl _ hij
        cases hfilt : (finList m).filter f with
        | nil => rw [hfilt] at hi; cases hi
        | cons a as =>
          rw [hfilt] at hi hj hle
          simp only [List.length_cons] at hle
          have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst has
          simp only [List.mem_singleton] at hi hj
          exact hne (hi.trans hj.symm)
      · cases hfjc : f j <;> simp_all
    · cases hfic : f i <;> simp_all
  · intro hno
    cases hfilt : (finList m).filter f with
    | nil => simp
    | cons a as =>
      cases as with
      | nil => simp
      | cons b bs =>
        exfalso
        have ha : a ∈ (finList m).filter f := by rw [hfilt]; simp
        have hb : b ∈ (finList m).filter f := by rw [hfilt]; simp
        have hfa := (List.mem_filter.mp ha).2
        have hfb := (List.mem_filter.mp hb).2
        rw [hfilt, List.nodup_cons] at hnd
        have hne : a ≠ b := fun heq => hnd.1 (by simp [heq])
        have hlt : a.val < b.val ∨ b.val < a.val := by
          rcases Nat.lt_trichotomy a.val b.val with h | h | h
          · exact Or.inl h
          · exact False.elim (hne (Fin.ext h))
          · exact Or.inr h
        rcases hlt with hab | hba
        · have := hno a b hab; simp [hfa, hfb] at this
        · have := hno b a hba; simp [hfa, hfb] at this

private theorem countTrue_mul_uniq {m : Nat} (f : Fin m → Bool) :
    (countTrue f (finList m) : Int) *
        (if (orderedPairs m).all (fun p => !(f p.1 && f p.2)) then (1 : Int) else 0) =
      if countTrue f (finList m) == 1 then 1 else 0 := by
  by_cases h1 : countTrue f (finList m) = 1
  · have hle : countTrue f (finList m) ≤ 1 := by omega
    have hall := (countTrue_le_one_iff_no_pair f).mp hle
    rw [hall]
    simp [h1]
  · by_cases h0 : countTrue f (finList m) = 0
    · simp [h0]
    · have hgt : ¬ (countTrue f (finList m) ≤ 1) := by omega
      have hall : (orderedPairs m).all (fun p => !(f p.1 && f p.2)) = false := by
        cases hc : (orderedPairs m).all (fun p => !(f p.1 && f p.2))
        · rfl
        · exact False.elim (hgt ((countTrue_le_one_iff_no_pair f).mpr hc))
      have hbeq : (countTrue f (finList m) == 1) = false := by
        cases hb : (countTrue f (finList m) == 1)
        · rfl
        · exact False.elim (h1 (beq_iff_eq.mp hb))
      rw [hall, hbeq]
      simp

private theorem foldr_map_eval {α : Type} (env : V → Int) (g : α → PolyExpr Int V) (l : List α) :
    (l.map g).foldr (fun p acc => p.eval intSemiringOps env * acc) 1 =
      l.foldr (fun a acc => (g a).eval intSemiringOps env * acc) 1 := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

private theorem foldr_map_add_eval {α : Type} (env : V → Int) (g : α → PolyExpr Int V) (l : List α) :
    (l.map g).foldr (fun p acc => p.eval intSemiringOps env + acc) 0 =
      l.foldr (fun a acc => (g a).eval intSemiringOps env + acc) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

private theorem foldr_prod_eq_all {α : Type} (P : α → Bool) (l : List α) :
    l.foldr (fun a acc => (if P a then (1 : Int) else 0) * acc) 1 =
      if l.all P then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons, List.all_cons]
    rw [ih]
    have hb : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> simp
    rcases hb (P a) with hpa | hpa <;> rcases hb (as.all P) with hall | hall <;>
      simp [hpa, hall]

private theorem foldr_mul_pair {α : Type} (A B : α → Int) (l : List α) :
    l.foldr (fun a acc => A a * acc) 1 * l.foldr (fun a acc => B a * acc) 1 =
      l.foldr (fun a acc => (A a * B a) * acc) 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons]
    rw [← ih]
    calc (A a * as.foldr (fun a acc => A a * acc) 1) *
          (B a * as.foldr (fun a acc => B a * acc) 1)
        = A a * (as.foldr (fun a acc => A a * acc) 1 *
            (B a * as.foldr (fun a acc => B a * acc) 1)) := Int.mul_assoc _ _ _
      _ = A a * (B a * (as.foldr (fun a acc => A a * acc) 1 *
            as.foldr (fun a acc => B a * acc) 1)) := by
          congr 1; exact Int.mul_left_comm _ _ _
      _ = (A a * B a) * (as.foldr (fun a acc => A a * acc) 1 *
            as.foldr (fun a acc => B a * acc) 1) := (Int.mul_assoc _ _ _).symm

private theorem extendBits_xVar (n : Nat) (x : Fin (n * n) → Int) (e : Fin (n * n) → Bool)
    (u v : Fin n) :
    (xVar n u v).eval intSemiringOps (extendBits intSemiringOps x e) =
      x (pairIdx n u v) := by
  simp only [xVar, PolyExpr.eval, extendBits]
  have hlt : (pairIdx n u v).val < n * n := (pairIdx n u v).isLt
  simp [hlt]

private theorem extendBits_pVar (n : Nat) (x : Fin (n * n) → Int) (e : Fin (n * n) → Bool)
    (t v : Fin n) :
    (pVar n t v).eval intSemiringOps (extendBits intSemiringOps x e) =
      if e (pairIdx n t v) then 1 else 0 := by
  simp only [pVar, PolyExpr.eval, extendBits, intSemiringOps]
  have hge : ¬ (n * n + (pairIdx n t v).val < n * n) := by omega
  simp [hge]

private theorem foldr_map_init {α : Type} (g : α → Int) (l : List α) (init : Int) :
    (l.map g).foldr (fun z acc => z + acc) init =
      l.foldr (fun a acc => g a + acc) init := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

private theorem foldr_flatMap_add {α β : Type} (f : α → β → Int) (la : List α) (lb : List β) :
    (la.flatMap (fun a => lb.map (f a))).foldr (fun z acc => z + acc) 0 =
      la.foldr (fun a accA => lb.foldr (fun b accB => f a b + accB) accA) 0 := by
  induction la with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.foldr_append, List.foldr_cons]
    rw [ih, foldr_map_init]

theorem hcWitPoly_eval (m : Nat) (x : Fin (m * m) → Int) (e : Fin (m * m) → Bool) :
    (hcWitPoly m).eval intSemiringOps (extendBits intSemiringOps x e) =
      if isValidCycleMatrix m e then cycleWeight m x e else 0 := by
  cases m with
  | zero => rfl
  | succ m' =>
    let n := m' + 1
    let env := extendBits intSemiringOps x e
    have hPV : ∀ t v : Fin n, (pVar n t v).eval intSemiringOps env =
        if e (pairIdx n t v) then 1 else 0 := fun t v => extendBits_pVar n x e t v
    have hRowSum : ∀ t : Fin n,
        (rowSumPoly n t).eval intSemiringOps env =
          (countTrue (fun v => e (pairIdx n t v)) (finList n) : Int) := by
      intro t
      rw [rowSumPoly, eval_sumPolyList, foldr_map_add_eval]
      simp only [hPV]
      exact foldr_add_bit_eq_countTrue (fun v => e (pairIdx n t v)) (finList n)
    have hColSum : ∀ v : Fin n,
        (colSumPoly n v).eval intSemiringOps env =
          (countTrue (fun t => e (pairIdx n t v)) (finList n) : Int) := by
      intro v
      rw [colSumPoly, eval_sumPolyList, foldr_map_add_eval]
      simp only [hPV]
      exact foldr_add_bit_eq_countTrue (fun t => e (pairIdx n t v)) (finList n)
    have hRowUniq : ∀ t : Fin n,
        (rowUniqPoly n t).eval intSemiringOps env =
          if (orderedPairs n).all (fun p => !(e (pairIdx n t p.1) && e (pairIdx n t p.2)))
          then 1 else 0 := by
      intro t
      rw [rowUniqPoly, eval_prodPolyList, foldr_map_eval]
      simp only [notBothPoly, PolyExpr.eval, hPV]
      dsimp only [intSemiringOps]
      exact foldr_notBoth_eq (fun v => e (pairIdx n t v)) (orderedPairs n)
    have hColUniq : ∀ v : Fin n,
        (colUniqPoly n v).eval intSemiringOps env =
          if (orderedPairs n).all (fun p => !(e (pairIdx n p.1 v) && e (pairIdx n p.2 v)))
          then 1 else 0 := by
      intro v
      rw [colUniqPoly, eval_prodPolyList, foldr_map_eval]
      simp only [notBothPoly, PolyExpr.eval, hPV]
      dsimp only [intSemiringOps]
      exact foldr_notBoth_eq (fun t => e (pairIdx n t v)) (orderedPairs n)
    have hRowProd :
        (prodPolyList 1 ((finList n).map (rowSumPoly n))).eval intSemiringOps env *
          (prodPolyList 1 ((finList n).map (rowUniqPoly n))).eval intSemiringOps env =
        if (finList n).all (fun t => decide (countTrue (fun v => e (pairIdx n t v)) (finList n) == 1))
        then 1 else 0 := by
      rw [eval_prodPolyList, eval_prodPolyList, foldr_map_eval, foldr_map_eval]
      simp only [hRowSum, hRowUniq]
      rw [foldr_mul_pair]
      simp only [countTrue_mul_uniq]
      simpa using foldr_prod_eq_all
        (fun t => decide (countTrue (fun v => e (pairIdx n t v)) (finList n) == 1)) (finList n)
    have hColProd :
        (prodPolyList 1 ((finList n).map (colSumPoly n))).eval intSemiringOps env *
          (prodPolyList 1 ((finList n).map (colUniqPoly n))).eval intSemiringOps env =
        if (finList n).all (fun v => decide (countTrue (fun t => e (pairIdx n t v)) (finList n) == 1))
        then 1 else 0 := by
      rw [eval_prodPolyList, eval_prodPolyList, foldr_map_eval, foldr_map_eval]
      simp only [hColSum, hColUniq]
      rw [foldr_mul_pair]
      simp only [countTrue_mul_uniq]
      simpa using foldr_prod_eq_all
        (fun v => decide (countTrue (fun t => e (pairIdx n t v)) (finList n) == 1)) (finList n)
    have hEdges :
        (prodPolyList 1 ((finList n).map (stepEdgePoly n (Nat.succ_pos m')))).eval intSemiringOps env =
          cycleWeight (m' + 1) x e := by
      rw [eval_prodPolyList, foldr_map_eval]
      unfold cycleWeight
      congr 1
      funext t acc
      congr 1
      rw [stepEdgePoly, eval_sumPolyList]
      have hterm : ∀ u v : Fin n,
          ((PolyExpr.mul (PolyExpr.mul (pVar n t u)
            (pVar n ⟨(t.val + 1) % n, Nat.mod_lt _ (Nat.succ_pos m')⟩ v))
            (xVar n u v)).eval intSemiringOps env) =
          if e (pairIdx n t u) &&
              e (pairIdx n ⟨(t.val + 1) % n, Nat.mod_lt _ (Nat.succ_pos m')⟩ v)
          then x (pairIdx n u v) else 0 := by
        intro u v
        have hXV : (xVar n u v).eval intSemiringOps env = x (pairIdx n u v) :=
          extendBits_xVar n x e u v
        simp only [PolyExpr.eval, hPV, hXV]
        dsimp only [intSemiringOps]
        have hb : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> simp
        rcases hb (e (pairIdx n t u)) with h1 | h1 <;>
          rcases hb (e (pairIdx n ⟨(t.val + 1) % n, Nat.mod_lt _ (Nat.succ_pos m')⟩ v)) with h2 | h2 <;>
          simp [h1, h2]
      -- Match flatMap foldr with nested foldr
      have hmap : ∀ lu lv : List (Fin n),
          (lu.flatMap fun u => lv.map fun v =>
            PolyExpr.mul (PolyExpr.mul (pVar n t u)
              (pVar n ⟨(t.val + 1) % n, Nat.mod_lt _ (Nat.succ_pos m')⟩ v))
              (xVar n u v)).foldr
            (fun p acc => p.eval intSemiringOps env + acc) 0 =
          (lu.flatMap fun u => lv.map fun v =>
            if e (pairIdx n t u) &&
                e (pairIdx n ⟨(t.val + 1) % n, Nat.mod_lt _ (Nat.succ_pos m')⟩ v)
            then x (pairIdx n u v) else 0).foldr (fun z acc => z + acc) 0 := by
        intro lu lv
        have hstep : ∀ (u : Fin n) (vs : List (Fin n)) (init₁ init₂ : Int),
            init₁ = init₂ →
            (vs.map fun v => PolyExpr.mul (PolyExpr.mul (pVar n t u)
              (pVar n ⟨(t.val + 1) % n, Nat.mod_lt _ (Nat.succ_pos m')⟩ v))
              (xVar n u v)).foldr (fun p acc => p.eval intSemiringOps env + acc) init₁ =
            (vs.map fun v => if e (pairIdx n t u) &&
                e (pairIdx n ⟨(t.val + 1) % n, Nat.mod_lt _ (Nat.succ_pos m')⟩ v)
              then x (pairIdx n u v) else 0).foldr (fun z acc => z + acc) init₂ := by
          intro u vs init₁ init₂ hinit
          induction vs with
          | nil => exact hinit
          | cons v vs ihv =>
            simp only [List.map_cons, List.foldr_cons]
            rw [ihv, hterm u v]
        induction lu with
        | nil => rfl
        | cons u us ihu =>
          simp only [List.flatMap_cons, List.foldr_append]
          exact hstep u lv _ _ ihu
      rw [hmap (finList n) (finList n), foldr_flatMap_add]
      rfl
    have hPin : (pVar n ⟨0, Nat.succ_pos m'⟩ ⟨0, Nat.succ_pos m'⟩).eval intSemiringOps env =
        if e ⟨0, Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos m')⟩ then 1 else 0 := by
      rw [hPV]
      congr 1
      simp [pairIdx]
    simp only [hcWitPoly, PolyExpr.eval, intSemiringOps]
    change
      (((prodPolyList 1 ((finList n).map (rowSumPoly n))).eval intSemiringOps env *
          (prodPolyList 1 ((finList n).map (rowUniqPoly n))).eval intSemiringOps env) *
        ((prodPolyList 1 ((finList n).map (colSumPoly n))).eval intSemiringOps env *
          (prodPolyList 1 ((finList n).map (colUniqPoly n))).eval intSemiringOps env)) *
        ((pVar n ⟨0, Nat.succ_pos m'⟩ ⟨0, Nat.succ_pos m'⟩).eval intSemiringOps env *
          (prodPolyList 1 ((finList n).map (stepEdgePoly n (Nat.succ_pos m')))).eval intSemiringOps env) =
      if isValidCycleMatrix (m' + 1) e then cycleWeight (m' + 1) x e else 0
    rw [hRowProd, hColProd, hPin, hEdges]
    simp only [isValidCycleMatrix]
    let b0 := e ⟨0, Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos m')⟩
    let bR := (finList (m' + 1)).all (fun t => decide (countTrue (fun v => e ⟨t.val * (m' + 1) + v.val, by
      have ht := t.isLt; have hv := v.isLt
      calc t.val * (m' + 1) + v.val < t.val * (m' + 1) + (m' + 1) := Nat.add_lt_add_left hv _
        _ = (t.val + 1) * (m' + 1) := by rw [Nat.succ_mul]
        _ ≤ (m' + 1) * (m' + 1) := Nat.mul_le_mul_right (m' + 1) ht⟩) (finList (m' + 1)) == 1))
    let bC := (finList (m' + 1)).all (fun v => decide (countTrue (fun t => e ⟨t.val * (m' + 1) + v.val, by
      have ht := t.isLt; have hv := v.isLt
      calc t.val * (m' + 1) + v.val < t.val * (m' + 1) + (m' + 1) := Nat.add_lt_add_left hv _
        _ = (t.val + 1) * (m' + 1) := by rw [Nat.succ_mul]
        _ ≤ (m' + 1) * (m' + 1) := Nat.mul_le_mul_right (m' + 1) ht⟩) (finList (m' + 1)) == 1))
    have hR' : (finList n).all (fun t => decide (countTrue (fun v => e (pairIdx n t v)) (finList n) == 1)) = bR := rfl
    have hC' : (finList n).all (fun v => decide (countTrue (fun t => e (pairIdx n t v)) (finList n) == 1)) = bC := rfl
    rw [hR', hC']
    have h0' : (if e ⟨0, Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos m')⟩ = true then (1 : Int) else 0) =
        if b0 = true then 1 else 0 := rfl
    change (if bR = true then (1 : Int) else 0) * (if bC = true then (1 : Int) else 0) *
        ((if b0 = true then (1 : Int) else 0) * cycleWeight (m' + 1) x e) =
      if ((b0 && bR) && bC) = true then cycleWeight (m' + 1) x e else 0
    have hb : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> simp
    rcases hb b0 with h0 | h0 <;> rcases hb bR with hR | hR <;> rcases hb bC with hC | hC <;>
      · simp [h0, hR, hC]

end EvaluationProof

section SizeBounds

theorem csize_hcWitPoly (m : Nat) :
    CSize (hcWitPoly m) (m ^ 10 + 100) (m ^ 10 + 100) := by
  cases m with
  | zero =>
    exact (CSize.const 1).mono 0 (by simp) (by simp)
  | succ m' =>
    let n := m' + 1
    have hn1 : 1 ≤ n := Nat.succ_pos m'
    have hRowSum : ∀ t : Fin n, CSize (rowSumPoly n t) (n * 2 + 1) 1 := by
      intro t
      rw [rowSumPoly]
      have h := csize_sumPolyList ((finList n).map (fun v => pVar n t v)) 1 1 (by
        intro p hp
        rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
        exact CSize.var _)
      simpa [length_finList] using h
    have hColSum : ∀ v : Fin n, CSize (colSumPoly n v) (n * 2 + 1) 1 := by
      intro v
      rw [colSumPoly]
      have h := csize_sumPolyList ((finList n).map (fun t => pVar n t v)) 1 1 (by
        intro p hp
        rcases List.mem_map.mp hp with ⟨t, _, rfl⟩
        exact CSize.var _)
      simpa [length_finList] using h
    have hNB : ∀ a b : PolyExpr Int (Fin (n * n + n * n)),
        (∃ v, a = .var v) → (∃ w, b = .var w) →
        CSize (notBothPoly a b) 7 2 := by
      rintro a b ⟨v, rfl⟩ ⟨w, rfl⟩
      exact CSize.add ((CSize.const 1).mono 0 (Nat.le_refl _) (by omega))
        (CSize.mul (CSize.const (-1)) (CSize.mul (CSize.var v) (CSize.var w)))
    have hRowUniq : ∀ t : Fin n, CSize (rowUniqPoly n t) (n * n * 8 + 1) (n * n * 2) := by
      intro t
      rw [rowUniqPoly]
      have h := csize_prodPolyList
        ((orderedPairs n).map (fun (v₁, v₂) => notBothPoly (pVar n t v₁) (pVar n t v₂)))
        7 2 (by
          intro p hp
          rcases List.mem_map.mp hp with ⟨⟨v₁, v₂⟩, _, rfl⟩
          exact hNB _ _ ⟨_, rfl⟩ ⟨_, rfl⟩)
      have hlen : ((orderedPairs n).map (fun (v₁, v₂) => notBothPoly (pVar n t v₁) (pVar n t v₂))).length ≤ n * n := by
        rw [List.length_map]; exact length_orderedPairs_le n
      exact h.mono 0 (Nat.add_le_add_right (Nat.mul_le_mul_right 8 hlen) 1)
        (Nat.mul_le_mul_right 2 hlen)
    have hColUniq : ∀ v : Fin n, CSize (colUniqPoly n v) (n * n * 8 + 1) (n * n * 2) := by
      intro v
      rw [colUniqPoly]
      have h := csize_prodPolyList
        ((orderedPairs n).map (fun (t₁, t₂) => notBothPoly (pVar n t₁ v) (pVar n t₂ v)))
        7 2 (by
          intro p hp
          rcases List.mem_map.mp hp with ⟨⟨t₁, t₂⟩, _, rfl⟩
          exact hNB _ _ ⟨_, rfl⟩ ⟨_, rfl⟩)
      have hlen : ((orderedPairs n).map (fun (t₁, t₂) => notBothPoly (pVar n t₁ v) (pVar n t₂ v))).length ≤ n * n := by
        rw [List.length_map]; exact length_orderedPairs_le n
      exact h.mono 0 (Nat.add_le_add_right (Nat.mul_le_mul_right 8 hlen) 1)
        (Nat.mul_le_mul_right 2 hlen)
    have hStep : ∀ t : Fin n,
        CSize (stepEdgePoly n hn1 t) (n * n * 6 + 1) 3 := by
      intro t
      rw [stepEdgePoly]
      have h := csize_sumPolyList
        ((finList n).flatMap fun u => (finList n).map fun v =>
          PolyExpr.mul (PolyExpr.mul (pVar n t u)
            (pVar n ⟨(t.val + 1) % n, Nat.mod_lt _ hn1⟩ v)) (xVar n u v))
        5 3 (by
          intro p hp
          rcases List.mem_flatMap.mp hp with ⟨u, _, hp'⟩
          rcases List.mem_map.mp hp' with ⟨v, _, rfl⟩
          exact CSize.mul (CSize.mul (CSize.var _) (CSize.var _)) (CSize.var _))
      have hlen : ((finList n).flatMap fun u => (finList n).map fun v =>
          PolyExpr.mul (PolyExpr.mul (pVar n t u)
            (pVar n ⟨(t.val + 1) % n, Nat.mod_lt _ hn1⟩ v)) (xVar n u v)).length = n * n := by
        clear h
        have h1 : ∀ l : List (Fin n),
            (l.flatMap fun u => (finList n).map fun v =>
              PolyExpr.mul (PolyExpr.mul (pVar n t u)
                (pVar n ⟨(t.val + 1) % n, Nat.mod_lt _ hn1⟩ v)) (xVar n u v)).length = l.length * n := by
          intro l
          induction l with
          | nil => simp
          | cons a as ih => simp [ih, length_finList, Nat.succ_mul]; omega
        rw [h1 (finList n), length_finList]
      rw [hlen] at h
      exact h
    have hRowAll := csize_prodPolyList ((finList n).map (rowSumPoly n)) (n * 2 + 1) 1 (by
      intro p hp; rcases List.mem_map.mp hp with ⟨t, _, rfl⟩; exact hRowSum t)
    have hColAll := csize_prodPolyList ((finList n).map (colSumPoly n)) (n * 2 + 1) 1 (by
      intro p hp; rcases List.mem_map.mp hp with ⟨v, _, rfl⟩; exact hColSum v)
    have hRowUniqAll := csize_prodPolyList ((finList n).map (rowUniqPoly n)) (n * n * 8 + 1) (n * n * 2) (by
      intro p hp; rcases List.mem_map.mp hp with ⟨t, _, rfl⟩; exact hRowUniq t)
    have hColUniqAll := csize_prodPolyList ((finList n).map (colUniqPoly n)) (n * n * 8 + 1) (n * n * 2) (by
      intro p hp; rcases List.mem_map.mp hp with ⟨v, _, rfl⟩; exact hColUniq v)
    have hEdges := csize_prodPolyList
      ((finList n).map (stepEdgePoly n hn1)) (n * n * 6 + 1) 3 (by
        intro p hp; rcases List.mem_map.mp hp with ⟨t, _, rfl⟩; exact hStep t)
    simp only [List.length_map, length_finList] at hRowAll hColAll hRowUniqAll hColUniqAll hEdges
    have hPin : CSize (pVar n ⟨0, hn1⟩ ⟨0, hn1⟩) 1 1 := CSize.var _
    have hAll := CSize.mul
      (CSize.mul (CSize.mul hRowAll hRowUniqAll) (CSize.mul hColAll hColUniqAll))
      (CSize.mul hPin hEdges)
    have hn2 : n ≤ n * n := Nat.le_mul_self n
    have hn3 : n * n ≤ n * (n * n) := Nat.le_mul_of_pos_left (n * n) hn1
    have hn3pow : n * (n * n) = n ^ 3 := by
      simp [Nat.pow_succ, Nat.mul_comm]
    have h34 : 36 * (n * (n * n)) + 16 ≤ n ^ 10 + 100 := by
      rw [hn3pow]
      rcases Nat.eq_or_lt_of_le hn1 with heq | hgt
      · rw [← heq]; decide
      · have h6 : 64 ≤ n ^ 6 := by
          calc 64 = 2 ^ 6 := by decide
            _ ≤ n ^ 6 := Nat.pow_le_pow_left hgt 6
        have h36 : 36 ≤ n ^ 6 := by omega
        have h9 : 36 * n ^ 3 ≤ n ^ 9 := by
          calc 36 * n ^ 3 ≤ n ^ 6 * n ^ 3 := Nat.mul_le_mul_right _ h36
            _ = n ^ 9 := (Nat.pow_add n 6 3).symm
        have h9_10 : n ^ 9 ≤ n ^ 10 := Nat.pow_le_pow_right hn1 (by omega)
        omega
    refine hAll.mono 0 ?_ ?_
    · change _ ≤ n ^ 10 + 100
      have ha1 : n * (n * 2 + 1 + 1) + 1 ≤ 4 * (n * (n * n)) + 1 := by
        have hmul : n * (n * 2 + 1 + 1) = 2 * (n * n) + 2 * n := by
          rw [show n * 2 + 1 + 1 = 2 * n + 2 by omega, Nat.mul_add,
            ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
        rw [hmul]
        omega
      have ha2 : n * (n * n * 8 + 1 + 1) + 1 ≤ 10 * (n * (n * n)) + 1 := by
        have hmul : n * (n * n * 8 + 1 + 1) = 8 * (n * (n * n)) + 2 * n := by
          rw [show n * n * 8 + 1 + 1 = 8 * (n * n) + 2 by omega, Nat.mul_add,
            ← Nat.mul_assoc, Nat.mul_comm n 8, Nat.mul_assoc, Nat.mul_comm n 2]
        rw [hmul]
        omega
      have ha3 : n * (n * n * 6 + 1 + 1) + 1 ≤ 8 * (n * (n * n)) + 1 := by
        have hmul : n * (n * n * 6 + 1 + 1) = 6 * (n * (n * n)) + 2 * n := by
          rw [show n * n * 6 + 1 + 1 = 6 * (n * n) + 2 by omega, Nat.mul_add,
            ← Nat.mul_assoc, Nat.mul_comm n 6, Nat.mul_assoc, Nat.mul_comm n 2]
        rw [hmul]
        omega
      omega
    · change _ ≤ n ^ 10 + 100
      have hd1 : n * 1 ≤ n * (n * n) := Nat.le_trans (by omega) hn3
      have hd2 : n * (n * n * 2) = 2 * (n * (n * n)) := by
        rw [Nat.mul_comm (n * n) 2, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
      have hd3 : n * 3 ≤ 3 * (n * (n * n)) := by
        rw [Nat.mul_comm n 3]
        exact Nat.mul_le_mul_left 3 (Nat.le_trans hn2 hn3)
      omega

/-- Explicit proof that the Hamiltonian cycle polynomial family `hcFamily` lies in `IsConcreteVNP`. -/
theorem hc_in_concrete_vnp : IsConcreteVNP intSemiringOps hcFamily := by
  refine ⟨fun m => m * m, fun m z => (hcWitPoly m).eval intSemiringOps z, ?_, ?_⟩
  · refine ⟨100, fun m => ?_⟩
    have hpow10 : m ^ 10 ≤ m ^ 100 := by
      cases m with
      | zero => simp
      | succ m' => exact Nat.pow_le_pow_right (Nat.succ_pos m') (by omega)
    refine ⟨?_, ?_⟩
    · simp only [hcFamily]
      cases m with
      | zero => simp
      | succ m' =>
        let n := m' + 1
        have hn1 : 1 ≤ n := Nat.succ_pos m'
        rcases Nat.eq_or_lt_of_le hn1 with heq | hgt
        · show n * n + n * n ≤ n ^ 100 + 100
          rw [← heq]
          decide
        · have h8 : 2 ≤ n ^ 8 := by
            calc 2 ≤ 2 ^ 8 := by decide
              _ ≤ n ^ 8 := Nat.pow_le_pow_left hgt 8
          have h2n : 2 * (n * n) ≤ n ^ 8 * (n * n) := Nat.mul_le_mul_right _ h8
          have h10 : n ^ 8 * (n * n) = n ^ 10 := by
            have : n * n = n ^ 2 := by simp [Nat.pow_succ]
            rw [this, ← Nat.pow_add]
          have hpow' : n ^ 10 ≤ n ^ 100 := Nat.pow_le_pow_right hn1 (by omega)
          show n * n + n * n ≤ n ^ 100 + 100
          omega
    · refine ⟨hcWitPoly m, ?_, fun _ => rfl⟩
      exact (csize_hcWitPoly m).mono 0 (by omega) (by omega)
  · intro m x
    simp only [hcFamily]
    congr 1
    funext e
    exact (hcWitPoly_eval m x e).symm

end SizeBounds

end PNP
