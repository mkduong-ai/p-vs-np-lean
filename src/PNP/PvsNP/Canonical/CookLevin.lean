import PNP.PvsNP.Canonical.Circuits

/-!
# Cook–Levin Theorem (CircuitSAT Reduction from `CanonicalNP`)

This module formalizes the Cook–Levin reduction from any language `L` in
`CanonicalNP` to Boolean circuit satisfiability (`CircuitSAT`):

Given a `CanonicalNP` verifier `V` running in time `T = n ^ c + c` on
witnesses of length `≤ m = n ^ p + p`, we specialize the first `n` inputs of
`compileTMExpr V T n k` (`0 ≤ k ≤ m`) to the fixed input `x : BitString` and
disjoin over `k ≤ m` to obtain a straight-line Boolean circuit
`verifierToCircuit V c p x : BoolExpr (Fin (x.length ^ p + p))` of polynomial
gate count `BoolComputes _ (x.length ^ C + C)` such that
`L x ↔ (verifierToCircuit V c p x).Satisfiable`.
-/

namespace PNP

namespace BoolExpr

/-- A Boolean expression is satisfiable if some variable assignment evaluates to `true`. -/
def Satisfiable {V : Type u} (b : BoolExpr V) : Prop :=
  ∃ env : V → Bool, b.eval env = true

/--
Map each variable `v : V` either to a Boolean constant `inl b` or to a new
variable `inr w : W`.
-/
def mapOrConst {V W : Type _} (f : V → Bool ⊕ W) : BoolExpr V → BoolExpr W
  | .var v =>
    match f v with
    | .inl b => .const b
    | .inr w => .var w
  | .const b => .const b
  | .not e => .not (e.mapOrConst f)
  | .and e₁ e₂ => .and (e₁.mapOrConst f) (e₂.mapOrConst f)
  | .or e₁ e₂ => .or (e₁.mapOrConst f) (e₂.mapOrConst f)

theorem eval_mapOrConst {V W : Type _} (f : V → Bool ⊕ W) (e : BoolExpr V)
    (env : W → Bool) :
    (e.mapOrConst f).eval env =
      e.eval (fun v => match f v with | .inl b => b | .inr w => env w) := by
  induction e with
  | var v =>
    simp only [mapOrConst, eval]
    cases f v <;> rfl
  | const b => rfl
  | not e ih => simp only [mapOrConst, eval, ih]
  | and e₁ e₂ ih₁ ih₂ => simp only [mapOrConst, eval, ih₁, ih₂]
  | or e₁ e₂ ih₁ ih₂ => simp only [mapOrConst, eval, ih₁, ih₂]

theorem boolComputes_mapOrConst {V W : Type _} (f : V → Bool ⊕ W)
    {e : BoolExpr V} {s : Nat} (h : BoolComputes e s) :
    BoolComputes (e.mapOrConst f) s := by
  rcases h with ⟨l, hstep, k, hk, hlk⟩
  refine ⟨fun i => (l i).mapOrConst f, fun i hi => ?_, k, hk, by dsimp only; rw [hlk]⟩
  rcases hstep i hi with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, hnot⟩ | ⟨j, hj, j', hj', hand⟩ | ⟨j, hj, j', hj', hor⟩
  · cases hfv : f v with
    | inl b => exact Or.inr (Or.inl ⟨b, by dsimp only; rw [hv]; simp [mapOrConst, hfv]⟩)
    | inr w => exact Or.inl ⟨w, by dsimp only; rw [hv]; simp [mapOrConst, hfv]⟩
  · exact Or.inr (Or.inl ⟨c, by dsimp only; rw [hc]; rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, by dsimp only; rw [hnot]; rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, j', hj', by dsimp only; rw [hand]; rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, j', hj', by dsimp only; rw [hor]; rfl⟩)))

end BoolExpr

private theorem boolComputes_mono_cl {V : Type _} {b : BoolExpr V} {s₁ s₂ : Nat}
    (hs : s₁ ≤ s₂) (h : BoolComputes b s₁) : BoolComputes b s₂ := by
  rcases h with ⟨l, hl, k, hk, hkb⟩
  refine ⟨fun j => if j < s₁ then l j else .const false, fun j hj => ?_, k, Nat.lt_of_lt_of_le hk hs, by simp [hk, hkb]⟩
  by_cases hjs₁ : j < s₁
  · unfold BoolIsStep
    simp only [hjs₁, ↓reduceIte]
    rcases hl j hjs₁ with ⟨v, hv⟩ | ⟨cb, hcb⟩ | ⟨i, hi, hn⟩ | ⟨i, hi, j', hj', ha⟩ | ⟨i, hi, j', hj', ho⟩
    · exact Or.inl ⟨v, hv⟩
    · exact Or.inr (Or.inl ⟨cb, hcb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, by simp [Nat.lt_trans hi hjs₁, hn]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, j', hj',
        by simp [Nat.lt_trans hi hjs₁, Nat.lt_trans hj' hjs₁, ha]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j', hj',
        by simp [Nat.lt_trans hi hjs₁, Nat.lt_trans hj' hjs₁, ho]⟩)))
  · exact Or.inr (Or.inl ⟨false, by simp [hjs₁]⟩)

/-- A `CircuitSAT` instance: a number of free variables `m` and a `BoolExpr (Fin m)`. -/
abbrev CircuitSATInstance := Σ m : Nat, BoolExpr (Fin m)

/-- The `CircuitSAT` language on `CircuitSATInstance`. -/
def CircuitSAT : Language CircuitSATInstance :=
  fun ⟨_, b⟩ => b.Satisfiable

theorem boolComputes_const {V : Type _} (b : Bool) :
    BoolComputes (.const b : BoolExpr V) 1 := by
  refine ⟨fun _ => .const b, fun i hi => ?_, 0, by omega, rfl⟩
  exact Or.inr (Or.inl ⟨b, rfl⟩)

theorem boolComputes_or {V : Type _} {e₁ e₂ : BoolExpr V} {s₁ s₂ : Nat}
    (h₁ : BoolComputes e₁ s₁) (h₂ : BoolComputes e₂ s₂) :
    BoolComputes (.or e₁ e₂) (s₁ + s₂ + 1) := by
  rcases h₁ with ⟨l₁, hs₁, k₁, hk₁, hlk₁⟩
  rcases h₂ with ⟨l₂, hs₂, k₂, hk₂, hlk₂⟩
  let l : Nat → BoolExpr V := fun i =>
    if i < s₁ then l₁ i
    else if i < s₁ + s₂ then l₂ (i - s₁)
    else .or (l₁ k₁) (l₂ k₂)
  refine ⟨l, fun i hi => ?_, s₁ + s₂, by omega, ?_⟩
  · by_cases hi1 : i < s₁
    · unfold BoolIsStep
      simp only [l, hi1, ↓reduceIte]
      rcases hs₁ i hi1 with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, hn⟩ | ⟨j, hj, j', hj', ha⟩ | ⟨j, hj, j', hj', ho⟩
      · exact Or.inl ⟨v, hv⟩
      · exact Or.inr (Or.inl ⟨c, hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hj, by simp [hj, Nat.lt_trans hj hi1, hn]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, j', hj',
          by simp [Nat.lt_trans hj hi1, Nat.lt_trans hj' hi1, ha]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, j', hj',
          by simp [Nat.lt_trans hj hi1, Nat.lt_trans hj' hi1, ho]⟩)))
    · by_cases hi2 : i < s₁ + s₂
      · unfold BoolIsStep
        simp only [l, hi1, hi2, ↓reduceIte]
        have him : i - s₁ < s₂ := by omega
        rcases hs₂ (i - s₁) him with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, hn⟩ | ⟨j, hj, j', hj', ha⟩ | ⟨j, hj, j', hj', ho⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨c, hc⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨s₁ + j, by omega, ?_⟩))
          have h1 : ¬ (s₁ + j < s₁) := by omega
          have h2 : s₁ + j < s₁ + s₂ := by omega
          simp [h1, h2, hn]
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s₁ + j, by omega, s₁ + j', by omega, ?_⟩)))
          have h1 : ¬ (s₁ + j < s₁) := by omega
          have h2 : s₁ + j < s₁ + s₂ := by omega
          have h3 : ¬ (s₁ + j' < s₁) := by omega
          have h4 : s₁ + j' < s₁ + s₂ := by omega
          simp [h1, h2, h3, h4, ha]
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨s₁ + j, by omega, s₁ + j', by omega, ?_⟩)))
          have h1 : ¬ (s₁ + j < s₁) := by omega
          have h2 : s₁ + j < s₁ + s₂ := by omega
          have h3 : ¬ (s₁ + j' < s₁) := by omega
          have h4 : s₁ + j' < s₁ + s₂ := by omega
          simp [h1, h2, h3, h4, ho]
      · have hieq : i = s₁ + s₂ := by omega
        subst hieq
        unfold BoolIsStep
        simp only [l, Nat.lt_irrefl, ↓reduceIte, show ¬ (s₁ + s₂ < s₁) by omega]
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨k₁, by omega, s₁ + k₂, by omega, ?_⟩)))
        have h1 : ¬ (s₁ + k₂ < s₁) := by omega
        have h2 : s₁ + k₂ < s₁ + s₂ := by omega
        simp [hk₁, h1, h2]
  · simp only [l, show ¬ (s₁ + s₂ < s₁) by omega, Nat.lt_irrefl, ↓reduceIte, hlk₁, hlk₂]

/-- Disjoin a list of `BoolExpr V` into a single `BoolExpr V`. -/
def orExprList {V : Type _} : List (BoolExpr V) → BoolExpr V
  | [] => .const false
  | e :: es => .or e (orExprList es)

theorem eval_orExprList {V : Type _} (es : List (BoolExpr V)) (env : V → Bool) :
    (orExprList es).eval env = true ↔ ∃ e ∈ es, e.eval env = true := by
  induction es with
  | nil => simp [orExprList, BoolExpr.eval]
  | cons e es ih =>
    simp only [orExprList, BoolExpr.eval, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro (he | hes)
      · exact ⟨e, Or.inl rfl, he⟩
      · rcases ih.mp hes with ⟨e', hm, he'⟩
        exact ⟨e', Or.inr hm, he'⟩
    · rintro ⟨e', rfl | hm, he'⟩
      · exact Or.inl he'
      · exact Or.inr (ih.mpr ⟨e', hm, he'⟩)

theorem boolComputes_orExprList {V : Type _} (es : List (BoolExpr V)) (S : Nat)
    (hS : ∀ e ∈ es, BoolComputes e S) :
    BoolComputes (orExprList es) (es.length * (S + 1) + 1) := by
  induction es with
  | nil =>
    simpa [orExprList] using boolComputes_const false
  | cons e es ih =>
    simp only [orExprList, List.length_cons]
    have he := hS e (List.mem_cons_self)
    have hes := ih (fun e' hm => hS e' (List.mem_cons_of_mem e hm))
    have hor := boolComputes_or he hes
    have hle : S + (es.length * (S + 1) + 1) + 1 ≤ (es.length + 1) * (S + 1) + 1 := by
      rw [Nat.succ_mul]; omega
    exact boolComputes_mono_cl hle hor

/--
Specialize `compileTMExpr V T x.length k` to fixed input `x : BitString` and
witness length `k ≤ m`, mapping the `k` witness inputs into `Fin m`.
-/
def specializedTMBranch (V : TM) (T : Nat) (x : BitString) (m k : Nat)
    (hk : k ≤ m) : BoolExpr (Fin m) :=
  (compileTMExpr V T x.length k).mapOrConst fun i =>
    if hi : i.val < x.length then
      .inl (x[i.val]'hi)
    else
      .inr ⟨i.val - x.length, by omega⟩

theorem eval_specializedTMBranch (V : TM) (T : Nat) (x : BitString) (m k : Nat)
    (hk : k ≤ m) (env : Fin m → Bool) :
    (specializedTMBranch V T x m k hk).eval env =
      V.acceptsIn x (List.ofFn (fun j : Fin k => env ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) T := by
  dsimp only [specializedTMBranch]
  rw [BoolExpr.eval_mapOrConst, compileTM_eval]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hnot : ¬ (x.length + i < x.length) := by omega
      simp [hnot]

/--
Cook–Levin circuit reduction for a `CanonicalNP` verifier `(V, c, p)` on input `x`:
disjoins `specializedTMBranch` over all witness lengths `k ≤ m = |x|^p + p`.
-/
def verifierToCircuit (V : TM) (c p : Nat) (x : BitString) :
    BoolExpr (Fin (x.length ^ p + p)) :=
  let T := x.length ^ c + c
  let m := x.length ^ p + p
  orExprList ((List.finRange (m + 1)).map fun k =>
    specializedTMBranch V T x m k.val (Nat.lt_succ_iff.mp k.isLt))

theorem verifierToCircuit_satisfiable_iff (V : TM) (c p : Nat) (x : BitString) :
    (verifierToCircuit V c p x).Satisfiable ↔
      ∃ w : BitString, w.length ≤ x.length ^ p + p ∧
        V.acceptsIn x w (x.length ^ c + c) = true := by
  let T := x.length ^ c + c
  let m := x.length ^ p + p
  dsimp only [verifierToCircuit, BoolExpr.Satisfiable]
  constructor
  · rintro ⟨env, henv⟩
    rw [eval_orExprList] at henv
    rcases henv with ⟨e, heMem, heEval⟩
    rcases List.mem_map.mp heMem with ⟨k, _, rfl⟩
    rw [eval_specializedTMBranch] at heEval
    exact ⟨List.ofFn (fun j : Fin k.val => env ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp k.isLt)⟩),
      by simp [Nat.lt_succ_iff.mp k.isLt], heEval⟩
  · rintro ⟨w, hwm, hwAcc⟩
    let env : Fin m → Bool := fun j => if hj : j.val < w.length then w[j.val]'hj else false
    refine ⟨env, ?_⟩
    rw [eval_orExprList]
    let k : Fin (m + 1) := ⟨w.length, Nat.lt_succ_of_le hwm⟩
    refine ⟨specializedTMBranch V T x m k.val (Nat.lt_succ_iff.mp k.isLt),
      List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩, ?_⟩
    rw [eval_specializedTMBranch]
    have hwEq : List.ofFn (fun j : Fin w.length => env ⟨j.val, Nat.lt_of_lt_of_le j.isLt hwm⟩) = w := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [env, hi2]
    change V.acceptsIn x (List.ofFn (fun j : Fin w.length => env ⟨j.val, Nat.lt_of_lt_of_le j.isLt hwm⟩)) T = true
    rw [hwEq]
    exact hwAcc

private theorem nat_le_pow_two_base_cl {n : Nat} (hn : 2 ≤ n) (m : Nat) : m ≤ n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ n ^ m := Nat.one_le_pow m n (by omega)
    calc m + 1 ≤ n ^ m + 1 := Nat.add_le_add_right ih 1
      _ ≤ n ^ m * 2 := by omega
      _ ≤ n ^ m * n := Nat.mul_le_mul_left _ hn
      _ = n ^ (m + 1) := (Nat.pow_succ n m).symm

/--
**Cook–Levin Theorem (`CanonicalNP ≤_p CircuitSAT`)**:
Every language `L` in `CanonicalNP` has a polynomial-size Boolean circuit
reduction `x ↦ ⟨x.length ^ p + p, verifierToCircuit V c p x⟩ : CircuitSATInstance`
with `BoolComputes _ (x.length ^ C + C)` such that `L x ↔ CircuitSAT (f x)`.
-/
theorem cook_levin_circuit_sat (L : Language BitString) (hNP : CanonicalNP L) :
    ∃ C : Nat, ∃ f : BitString → CircuitSATInstance,
      (∀ x : BitString, BoolComputes (f x).2 (x.length ^ C + C)) ∧
      (∀ x : BitString, L x ↔ CircuitSAT (f x)) := by
  rcases hNP with ⟨V, c, p, hV⟩
  let Q := V.extraStates + 1
  let K := 433 * Q + 27 * Q * Q + 2 * Q + 20
  let B := (c + 2) * (K + 50 * (c + 3)) + 10
  let D := 2 * c + 1 + B
  let E := (p + 2) * (B + 2) + 10
  let C := D + p + E
  refine ⟨C, fun x => ⟨x.length ^ p + p, verifierToCircuit V c p x⟩, fun x => ?_, fun x => ?_⟩
  · let n := x.length
    let T := n ^ c + c
    let m := n ^ p + p
    let S := ((Q + 3 * max n (T + 2) + 4 * (T + 2)) +
        T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) + Q + 1)
    have hEach : ∀ e ∈ (List.finRange (m + 1)).map (fun k =>
        specializedTMBranch V T x m k.val (Nat.lt_succ_iff.mp k.isLt)),
        BoolComputes e S := by
      intro e he
      rcases List.mem_map.mp he with ⟨k, _, rfl⟩
      exact BoolExpr.boolComputes_mapOrConst _ (compileTM_boolComputes V T n k.val)
    have hList := boolComputes_orExprList
      ((List.finRange (m + 1)).map fun k =>
        specializedTMBranch V T x m k.val (Nat.lt_succ_iff.mp k.isLt))
      S hEach
    have hLen : ((List.finRange (m + 1)).map fun k =>
        specializedTMBranch V T x m k.val (Nat.lt_succ_iff.mp k.isLt)).length = m + 1 := by
      simp [List.length_finRange]
    rw [hLen] at hList
    refine boolComputes_mono_cl ?_ hList
    have hBound : (m + 1) * (S + 1) + 1 ≤ n ^ C + C := by
      rcases Nat.lt_or_ge n 2 with hn1 | hn2
      · have hT : T ≤ c + 1 := by
          dsimp only [T]
          have : n ^ c ≤ 1 := by
            rcases Nat.lt_trichotomy n 1 with hn0 | h1 | hgt
            · have h0 : n = 0 := by omega
              rw [h0]; cases c <;> simp
            · rw [h1]; simp
            · omega
          omega
        have hm : m ≤ p + 1 := by
          dsimp only [m]
          have : n ^ p ≤ 1 := by
            rcases Nat.lt_trichotomy n 1 with hn0 | h1 | hgt
            · have h0 : n = 0 := by omega
              rw [h0]; cases p <;> simp
            · rw [h1]; simp
            · omega
          omega
        have hmax : max n (T + 2) ≤ c + 3 := by omega
        have hS1 : Q + 3 * max n (T + 2) + 4 * (T + 2) + Q + 1 ≤ K + 50 * (c + 3) := by
          dsimp only [K]; omega
        have hS2 : 433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16 ≤ K + 50 * (c + 3) := by
          dsimp only [K]; omega
        have hmulT : T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) ≤
            (c + 1) * (K + 50 * (c + 3)) := Nat.mul_le_mul hT hS2
        have hS : S ≤ B := by
          dsimp only [S, B]
          have : (K + 50 * (c + 3)) + (c + 1) * (K + 50 * (c + 3)) = (c + 2) * (K + 50 * (c + 3)) := by
            rw [Nat.add_comm (K + 50 * (c + 3)), ← Nat.succ_mul]
          omega
        have hm1 : m + 1 ≤ p + 2 := by omega
        have hprod : (m + 1) * (S + 1) ≤ (p + 2) * (B + 1) :=
          Nat.mul_le_mul hm1 (Nat.add_le_add_right hS 1)
        have hE : (p + 2) * (B + 1) + 1 ≤ E := by
          dsimp only [E]
          have : (p + 2) * (B + 1) ≤ (p + 2) * (B + 2) := Nat.mul_le_mul_left _ (by omega)
          omega
        have hEC : E ≤ C := by dsimp only [C]; omega
        omega
      · have hn1 : 1 ≤ n := by omega
        have hpow_ge1 : 1 ≤ n ^ c := Nat.one_le_pow c n hn1
        have hT : T ≤ (c + 1) * n ^ c := by
          dsimp only [T]
          calc n ^ c + c ≤ n ^ c + c * n ^ c := Nat.add_le_add_left (Nat.le_mul_of_pos_right c hpow_ge1) _
            _ = (c + 1) * n ^ c := by rw [Nat.add_comm (n ^ c), ← Nat.succ_mul]
        have hT2 : T + 2 ≤ (c + 3) * n ^ c := by
          dsimp only [T]
          calc n ^ c + c + 2 ≤ n ^ c + (c + 2) * n ^ c := by
                have := Nat.le_mul_of_pos_right (c + 2) hpow_ge1; omega
            _ = (c + 3) * n ^ c := by
                rw [show c + 3 = 1 + (c + 2) by omega, Nat.add_mul 1 (c + 2), Nat.one_mul]
        have hnc1 : n ^ c ≤ n ^ (c + 1) := Nat.pow_le_pow_right hn1 (Nat.le_succ c)
        have hn_le : n ≤ n ^ (c + 1) := by
          simpa using Nat.pow_le_pow_right hn1 (Nat.le_add_left 1 c)
        have hmax : max n (T + 2) ≤ (c + 3) * n ^ (c + 1) := by
          apply Nat.max_le.mpr
          constructor
          · exact Nat.le_trans hn_le (Nat.le_mul_of_pos_left _ (by omega))
          · exact Nat.le_trans hT2 (Nat.mul_le_mul_left _ hnc1)
        have hpow_c1 : 1 ≤ n ^ (c + 1) := Nat.one_le_pow (c + 1) n hn1
        have hStepK : 433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16 ≤
            (K + 50 * (c + 3)) * n ^ (c + 1) := by
          have h1 : 433 * Q + 27 * Q * Q + 16 ≤ K * n ^ (c + 1) := by
            have hK0 : 433 * Q + 27 * Q * Q + 16 ≤ K := by dsimp only [K]; omega
            exact Nat.le_trans hK0 (Nat.le_mul_of_pos_right K hpow_c1)
          have h2 : 15 * max n (T + 2) ≤ 15 * ((c + 3) * n ^ (c + 1)) := Nat.mul_le_mul_left 15 hmax
          have h3 : 23 * (T + 2) ≤ 23 * ((c + 3) * n ^ (c + 1)) :=
            Nat.mul_le_mul_left 23 (Nat.le_trans hT2 (Nat.mul_le_mul_left _ hnc1))
          have h4 : 15 * ((c + 3) * n ^ (c + 1)) + 23 * ((c + 3) * n ^ (c + 1)) ≤
              50 * (c + 3) * n ^ (c + 1) := by
            rw [← Nat.mul_assoc 15, ← Nat.mul_assoc 23, ← Nat.add_mul]
            exact Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul]
          omega
        have hInit : Q + 3 * max n (T + 2) + 4 * (T + 2) + Q + 1 ≤
            (K + 50 * (c + 3)) * n ^ (2 * c + 1) := by
          have hpow2 : 1 ≤ n ^ (2 * c + 1) := Nat.one_le_pow (2 * c + 1) n hn1
          have hnc2 : n ^ (c + 1) ≤ n ^ (2 * c + 1) := Nat.pow_le_pow_right hn1 (by omega)
          have h1 : 2 * Q + 1 ≤ K * n ^ (2 * c + 1) := by
            have hK0 : 2 * Q + 1 ≤ K := by dsimp only [K]; omega
            exact Nat.le_trans hK0 (Nat.le_mul_of_pos_right K hpow2)
          have h2 : 3 * max n (T + 2) ≤ 3 * ((c + 3) * n ^ (2 * c + 1)) :=
            Nat.mul_le_mul_left 3 (Nat.le_trans hmax (Nat.mul_le_mul_left _ hnc2))
          have h3 : 4 * (T + 2) ≤ 4 * ((c + 3) * n ^ (2 * c + 1)) :=
            Nat.mul_le_mul_left 4 (Nat.le_trans hT2 (Nat.mul_le_mul_left _ (Nat.le_trans hnc1 hnc2)))
          have h4 : 3 * ((c + 3) * n ^ (2 * c + 1)) + 4 * ((c + 3) * n ^ (2 * c + 1)) ≤
              50 * (c + 3) * n ^ (2 * c + 1) := by
            rw [← Nat.mul_assoc 3, ← Nat.mul_assoc 4, ← Nat.add_mul]
            exact Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul]
          omega
        have hmulT : T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) ≤
            (c + 1) * (K + 50 * (c + 3)) * n ^ (2 * c + 1) := by
          calc T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16)
              ≤ ((c + 1) * n ^ c) * ((K + 50 * (c + 3)) * n ^ (c + 1)) := Nat.mul_le_mul hT hStepK
            _ = (c + 1) * (K + 50 * (c + 3)) * (n ^ c * n ^ (c + 1)) := by
                rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm (n ^ c) (K + 50 * (c + 3)) (n ^ (c + 1))]
            _ = (c + 1) * (K + 50 * (c + 3)) * n ^ (2 * c + 1) := by
                rw [← Nat.pow_add, show c + (c + 1) = 2 * c + 1 by omega]
        have hS_bound : S ≤ B * n ^ (2 * c + 1) := by
          have hB : (c + 2) * (K + 50 * (c + 3)) ≤ B := by dsimp only [B]; omega
          have h1 : (K + 50 * (c + 3)) * n ^ (2 * c + 1) +
              (c + 1) * (K + 50 * (c + 3)) * n ^ (2 * c + 1) =
              (c + 2) * (K + 50 * (c + 3)) * n ^ (2 * c + 1) := by
            rw [Nat.add_comm ((K + 50 * (c + 3)) * n ^ (2 * c + 1)), ← Nat.add_mul, ← Nat.succ_mul]
          have h2 : (c + 2) * (K + 50 * (c + 3)) * n ^ (2 * c + 1) ≤ B * n ^ (2 * c + 1) :=
            Nat.mul_le_mul_right _ hB
          have hadd := Nat.add_le_add hInit hmulT
          rw [h1] at hadd
          have hadd2 := Nat.le_trans hadd h2
          dsimp only [S]
          have heq : (Q + 3 * max n (T + 2) + 4 * (T + 2)) +
              T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) + Q + 1 =
              (Q + 3 * max n (T + 2) + 4 * (T + 2) + Q + 1) +
              T * (433 * Q + 27 * Q * Q + 15 * max n (T + 2) + 23 * (T + 2) + 16) := by omega
          exact Nat.le_trans (Nat.le_of_eq heq) hadd2
        have hD_le : B * n ^ (2 * c + 1) ≤ n ^ D := by
          have hBpow : B ≤ n ^ B := nat_le_pow_two_base_cl hn2 B
          calc B * n ^ (2 * c + 1) ≤ n ^ B * n ^ (2 * c + 1) := Nat.mul_le_mul_right _ hBpow
            _ = n ^ (2 * c + 1 + B) := by rw [← Nat.pow_add, Nat.add_comm B]
            _ = n ^ D := rfl
        have hS_pow : S + 1 ≤ 2 * n ^ D := by
          have h1 : 1 ≤ n ^ D := Nat.one_le_pow D n hn1
          have hSD : S ≤ n ^ D := Nat.le_trans hS_bound hD_le
          omega
        have hm1 : m + 1 ≤ (p + 2) * n ^ p := by
          dsimp only [m]
          have hpowp : 1 ≤ n ^ p := Nat.one_le_pow p n hn1
          have hp1 : p + 1 ≤ (p + 1) * n ^ p := Nat.le_mul_of_pos_right (p + 1) hpowp
          calc n ^ p + p + 1 ≤ n ^ p + (p + 1) * n ^ p := by omega
            _ = (p + 2) * n ^ p := by rw [Nat.add_comm (n ^ p), ← Nat.succ_mul]
        have hE_le : 2 * (p + 2) ≤ n ^ E := by
          have hE0 : 2 * (p + 2) ≤ E := by
            dsimp only [E]
            have : (p + 2) * 2 ≤ (p + 2) * (B + 2) := Nat.mul_le_mul_left _ (by omega)
            omega
          exact Nat.le_trans hE0 (nat_le_pow_two_base_cl hn2 E)
        calc (m + 1) * (S + 1) + 1
            ≤ ((p + 2) * n ^ p) * (2 * n ^ D) + 1 := Nat.add_le_add_right (Nat.mul_le_mul hm1 hS_pow) 1
          _ = (2 * (p + 2)) * (n ^ D * n ^ p) + 1 := by
              rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm (n ^ p) 2 (n ^ D),
                Nat.mul_comm (n ^ p) (n ^ D), ← Nat.mul_assoc (p + 2) 2, Nat.mul_comm (p + 2) 2,
                Nat.mul_assoc]
          _ ≤ n ^ E * (n ^ D * n ^ p) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hE_le) 1
          _ = n ^ C + 1 := by
              rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_comm E (D + p)]
          _ ≤ n ^ C + C := Nat.add_le_add_left (by dsimp only [C, E]; omega) _
    exact hBound
  · rw [hV x]
    exact (verifierToCircuit_satisfiable_iff V c p x).symm

end PNP
