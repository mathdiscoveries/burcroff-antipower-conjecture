/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import BurcroffAntipower.ExactSmall

import Mathlib.Tactic

/-!
# Formal Alphabet-Free CNF Encoding & Verified RUP Proof Checker (`N_α(5, 5) = 55`)

Formalizes:
1. Propositional CNF semantics (`Lit`, `Clause`, `CNF`, `Eval`, `SatisfiesClause`,
   `Satisfies`, `Unsat`, plus variable-renaming preservation `unsat_mapCNF_iff`).
2. A **verified RUP (Reverse Unit Propagation) proof checker** (`isRUP`, `checkRUPProof`)
   with an unconditional soundness theorem `checkRUPProof_sound : checkRUPProof F proof = true → Unsat F`.
3. The **exact alphabet-free CNF encoding** `burcroffCNF n k r`
   (equality variables `eq p q` for `0 ≤ p < q < n`, transitivity clauses, no-`k`-power
   adjacent-equality clauses, equal-pair selector flags `beq s m a b` (one-sided implication:
   `beq s m a b = true` forces block `a` to equal block `b`), and
   no-`r`-antipower disjunction clauses), together with BOTH directions of equisatisfiability
   (for `k ≥ 1, r ≥ 1`):
   - `word_satisfies_burcroffCNF` & `not_existsAvoidingAny_of_unsat`:
     any avoiding word extends to a satisfying assignment (hence UNSAT implies no avoiding word);
   - `existsAvoidingAny_of_sat`: conversely, any satisfying assignment yields an avoiding
     equivalence relation and therefore an avoiding word;
   - `not_existsAvoidingAny_iff_unsat_burcroffCNF`: exact biconditional equivalence.
4. Kernel-exercised end-to-end RUP refutations on `burcroffCNF 2 2 2` and `burcroffCNF 4 2 3`.
5. **Headline Burcroff `k = 5` Theorems** (`burcroff_k5_exact_of_unsat`, `burcroff_k5_exact`,
   `burcroff_k5_burcroffN`): combining the unconditional length-54 binary witness
   `witness_5_5_bin` with the explicitly parameterized unsatisfiability or RUP certificate
   hypothesis for `burcroffCNF 55 5 5` yields `∀ α ≥ 2, IsExactThreshold α 5 5 55`
   (and `burcroffN α 5 5 = 55`).
-/

@[expose] public section

namespace BurcroffAntipower

section PropositionalCNF

/-- Propositional literal over variable type `V`. -/
inductive Lit (V : Type) : Type
  | pos (v : V) : Lit V
  | neg (v : V) : Lit V
  deriving DecidableEq, Repr

/-- Logical negation of a literal. -/
def Lit.negate {V : Type} : Lit V → Lit V
  | .pos v => .neg v
  | .neg v => .pos v

theorem Lit.negate_negate {V : Type} (l : Lit V) : l.negate.negate = l := by
  cases l <;> rfl

/-- Variable renaming on a literal. -/
def Lit.mapVar {V₁ V₂ : Type} (φ : V₁ → V₂) : Lit V₁ → Lit V₂
  | .pos v => .pos (φ v)
  | .neg v => .neg (φ v)

/-- Disjunctive clause of literals. -/
abbrev Clause (V : Type) := List (Lit V)

/-- Conjunctive normal form formula. -/
abbrev CNF (V : Type) := List (Clause V)

/-- Boolean truth assignment to variables `V`. -/
abbrev Eval (V : Type) := V → Bool

/-- Evaluate a literal under truth assignment `σ`. -/
def evalLit {V : Type} (σ : Eval V) (l : Lit V) : Bool :=
  Lit.casesOn (motive := fun _ => Bool) l (fun v => σ v) (fun v => !(σ v))

theorem evalLit_negate {V : Type} (σ : Eval V) (l : Lit V) :
    evalLit σ l.negate = !(evalLit σ l) := by
  cases l <;> simp [Lit.negate, evalLit]

theorem evalLit_mapVar {V₁ V₂ : Type} (φ : V₁ → V₂) (σ : Eval V₂) (l : Lit V₁) :
    evalLit σ (l.mapVar φ) = evalLit (σ ∘ φ) l := by
  cases l <;> rfl

/-- Assignment `σ` satisfies clause `c` iff at least one literal of `c` evaluates to `true`. -/
def SatisfiesClause {V : Type} (σ : Eval V) (c : Clause V) : Prop :=
  ∃ l ∈ c, evalLit σ l = true

/-- Assignment `σ` satisfies CNF `F` iff it satisfies every clause in `F`. -/
def Satisfies {V : Type} (σ : Eval V) (F : CNF V) : Prop :=
  ∀ c ∈ F, SatisfiesClause σ c

/-- CNF `F` is unsatisfiable iff no truth assignment satisfies it. -/
def Unsat {V : Type} (F : CNF V) : Prop :=
  ∀ σ : Eval V, ¬ Satisfies σ F

/-- Rename all variables in a CNF via `φ : V₁ → V₂` (e.g. mapping structured variables to
DIMACS `ℕ` indices). -/
def mapCNF {V₁ V₂ : Type} (φ : V₁ → V₂) (F : CNF V₁) : CNF V₂ :=
  F.map (List.map (Lit.mapVar φ))

theorem satisfies_mapCNF_of_comp {V₁ V₂ : Type} (φ : V₁ → V₂) (σ : Eval V₂) (F : CNF V₁) :
    Satisfies σ (mapCNF φ F) ↔ Satisfies (σ ∘ φ) F := by
  unfold Satisfies SatisfiesClause mapCNF
  constructor
  · intro h c hc
    rcases h (c.map (Lit.mapVar φ)) (List.mem_map_of_mem hc) with ⟨l', hl', hev⟩
    rcases List.mem_map.1 hl' with ⟨l, hl, rfl⟩
    exact ⟨l, hl, by rwa [evalLit_mapVar] at hev⟩
  · intro h c' hc'
    rcases List.mem_map.1 hc' with ⟨c, hc, rfl⟩
    rcases h c hc with ⟨l, hl, hev⟩
    exact ⟨l.mapVar φ, List.mem_map_of_mem hl, by rwa [evalLit_mapVar]⟩

/-- Injective variable renaming (such as DIMACS integer encoding) preserves unsatisfiability. -/
theorem unsat_mapCNF_iff {V₁ V₂ : Type} {φ : V₁ → V₂} (hφ : Function.Injective φ) (F : CNF V₁) :
    Unsat (mapCNF φ F) ↔ Unsat F := by
  classical
  constructor
  · intro hunsat σ hsat
    let σ' : Eval V₂ := fun v₂ =>
      if hex : ∃ v₁, φ v₁ = v₂ then σ (Classical.choose hex) else false
    have hcomp : σ' ∘ φ = σ := by
      funext v₁
      have hex : ∃ x, φ x = φ v₁ := ⟨v₁, rfl⟩
      dsimp [σ']
      simp only [hex, ↓reduceDIte]
      have hch : φ (Classical.choose hex) = φ v₁ := Classical.choose_spec hex
      rw [hφ hch]
    apply hunsat σ'
    rw [satisfies_mapCNF_of_comp, hcomp]
    exact hsat
  · intro hunsat σ hsat
    exact hunsat (σ ∘ φ) ((satisfies_mapCNF_of_comp φ σ F).1 hsat)

end PropositionalCNF

section RUPChecker

/-- Classification of a clause under a list `assign` of literals currently assumed `true`. -/
inductive ClauseStatus (V : Type) : Type
  | sat : ClauseStatus V
  | conflict : ClauseStatus V
  | unit (u : Lit V) : ClauseStatus V
  | unresolved : ClauseStatus V

/-- Classify clause `c` under assumed-true literals `assign`. -/
def classifyClause {V : Type} [DecidableEq V] (assign : List (Lit V)) (c : Clause V) :
    ClauseStatus V :=
  if c.any (fun l => decide (l ∈ assign)) then .sat
  else
    match c.filter (fun l => !(decide (l.negate ∈ assign))) with
    | [] => .conflict
    | [u] => .unit u
    | _ :: _ :: _ => .unresolved

theorem classifyClause_ne_conflict {V : Type} [DecidableEq V]
    {σ : Eval V} {assign : List (Lit V)} {c : Clause V}
    (hassign : ∀ l ∈ assign, evalLit σ l = true)
    (hsat : SatisfiesClause σ c) :
    classifyClause assign c ≠ .conflict := by
  rcases hsat with ⟨l₀, hl₀_mem, hl₀_true⟩
  unfold classifyClause
  split
  · intro h; cases h
  · have hl₀_flt : l₀ ∈ c.filter (fun l => !(decide (l.negate ∈ assign))) := by
      rw [List.mem_filter]
      refine ⟨hl₀_mem, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hneg
      have hnt := hassign l₀.negate hneg
      rw [evalLit_negate, hl₀_true] at hnt
      cases hnt
    cases hf : c.filter (fun l => !(decide (l.negate ∈ assign))) with
    | nil =>
      rw [hf] at hl₀_flt
      cases hl₀_flt
    | cons a rest =>
      cases rest <;> intro h <;> cases h

theorem classifyClause_unit_sound {V : Type} [DecidableEq V]
    {σ : Eval V} {assign : List (Lit V)} {c : Clause V} {u : Lit V}
    (hassign : ∀ l ∈ assign, evalLit σ l = true)
    (hsat : SatisfiesClause σ c)
    (hunit : classifyClause assign c = .unit u) :
    evalLit σ u = true := by
  rcases hsat with ⟨l₀, hl₀_mem, hl₀_true⟩
  unfold classifyClause at hunit
  split at hunit
  · cases hunit
  · have hl₀_flt : l₀ ∈ c.filter (fun l => !(decide (l.negate ∈ assign))) := by
      rw [List.mem_filter]
      refine ⟨hl₀_mem, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hneg
      have hnt := hassign l₀.negate hneg
      rw [evalLit_negate, hl₀_true] at hnt
      cases hnt
    cases hf : c.filter (fun l => !(decide (l.negate ∈ assign))) with
    | nil =>
      rw [hf] at hunit; cases hunit
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hf] at hunit hl₀_flt
        cases hunit
        simp only [List.mem_singleton] at hl₀_flt
        rwa [← hl₀_flt]
      | cons b rest' =>
        rw [hf] at hunit; cases hunit

/-- Outcome of one unit-propagation pass over a clause database. -/
inductive PassResult (V : Type) : Type
  | conflict : PassResult V
  | progress (assign' : List (Lit V)) : PassResult V
  | stuck : PassResult V

/-- One linear scan of unit propagation over `db`. -/
def rupPassGo {V : Type} [DecidableEq V] :
    CNF V → List (Lit V) → Bool → PassResult V
  | [], assign, true => .progress assign
  | [], _, false => .stuck
  | c :: cs, assign, changed =>
    match classifyClause assign c with
    | .sat => rupPassGo cs assign changed
    | .conflict => .conflict
    | .unit u =>
      if decide (u.negate ∈ assign) then .conflict
      else if decide (u ∈ assign) then rupPassGo cs assign changed
      else rupPassGo cs (u :: assign) true
    | .unresolved => rupPassGo cs assign changed

theorem rupPassGo_sound {V : Type} [DecidableEq V]
    {σ : Eval V} (db : CNF V) :
    ∀ (assign : List (Lit V)) (changed : Bool),
      Satisfies σ db →
      (∀ l ∈ assign, evalLit σ l = true) →
      rupPassGo db assign changed ≠ .conflict ∧
      (∀ assign', rupPassGo db assign changed = .progress assign' →
        ∀ l ∈ assign', evalLit σ l = true) := by
  induction db with
  | nil =>
    intro assign changed _ hassign
    cases changed
    · exact ⟨(by intro h; cases h), fun _ h => by cases h⟩
    · exact ⟨(by intro h; cases h), fun assign' h => by cases h; exact hassign⟩
  | cons c cs ih =>
    intro assign changed hsat hassign
    have hc : SatisfiesClause σ c := hsat c (List.mem_cons_self)
    have hcs : Satisfies σ cs := fun cl hcl => hsat cl (List.mem_cons_of_mem c hcl)
    dsimp only [rupPassGo]
    cases hcls : classifyClause assign c with
    | sat => exact ih assign changed hcs hassign
    | conflict =>
      exact absurd hcls (classifyClause_ne_conflict hassign hc)
    | unresolved => exact ih assign changed hcs hassign
    | unit u =>
      have hu : evalLit σ u = true := classifyClause_unit_sound hassign hc hcls
      by_cases hneg : u.negate ∈ assign
      · have hnt := hassign u.negate hneg
        rw [evalLit_negate, hu] at hnt
        cases hnt
      · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
        by_cases hmem : u ∈ assign
        · simp only [decide_eq_true hmem, ↓reduceIte]
          exact ih assign changed hcs hassign
        · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte]
          refine ih (u :: assign) true hcs fun l hl => ?_
          rcases List.mem_cons.1 hl with rfl | hl'
          · exact hu
          · exact hassign l hl'

/-- Iterated unit propagation with bounded pass fuel. -/
def rupLoop {V : Type} [DecidableEq V] (db : CNF V) : ℕ → List (Lit V) → Bool
  | 0, _ => false
  | fuel + 1, assign =>
    match rupPassGo db assign false with
    | .conflict => true
    | .progress assign' => rupLoop db fuel assign'
    | .stuck => false

theorem rupLoop_sound {V : Type} [DecidableEq V]
    {σ : Eval V} (db : CNF V) (hsat : Satisfies σ db) :
    ∀ (fuel : ℕ) (assign : List (Lit V)),
      (∀ l ∈ assign, evalLit σ l = true) →
      rupLoop db fuel assign = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ h; cases h
  | succ fuel ih =>
    intro assign hassign hloop
    dsimp only [rupLoop] at hloop
    have ⟨hne, hprog⟩ := rupPassGo_sound db assign false hsat hassign
    cases hres : rupPassGo db assign false with
    | conflict => exact hne hres
    | stuck => rw [hres] at hloop; cases hloop
    | progress assign' =>
      rw [hres] at hloop
      exact ih assign' (hprog assign' hres) hloop

/-- Check whether `assign` directly contains a complementary pair `l` and `l.negate`. -/
def hasContradiction {V : Type} [DecidableEq V] (assign : List (Lit V)) : Bool :=
  assign.any (fun l => decide (l.negate ∈ assign))

/-- Reverse Unit Propagation (RUP) step checker: returns `true` only if assuming all literals
of `c` false leads to a unit-propagation conflict in `db`. -/
def isRUP {V : Type} [DecidableEq V] (db : CNF V) (c : Clause V) : Bool :=
  let init := c.map Lit.negate
  if hasContradiction init then true
  else rupLoop db (db.length + 1) init

/-- **Soundness of a Single RUP Step**: if `isRUP db c = true`, then every model of `db`
also satisfies `c`. -/
theorem isRUP_sound {V : Type} [DecidableEq V] {db : CNF V} {c : Clause V}
    (hrup : isRUP db c = true) :
    ∀ σ : Eval V, Satisfies σ db → SatisfiesClause σ c := by
  intro σ hsat
  by_contra hnot
  have hall_false : ∀ l ∈ c, evalLit σ l = false := by
    intro l hl
    cases hev : evalLit σ l
    · rfl
    · exact absurd ⟨l, hl, hev⟩ hnot
  have hinit : ∀ l ∈ c.map Lit.negate, evalLit σ l = true := by
    intro l hl
    rcases List.mem_map.1 hl with ⟨l0, hl0, rfl⟩
    rw [evalLit_negate, hall_false l0 hl0]
    rfl
  unfold isRUP at hrup
  dsimp only at hrup
  split at hrup
  · rename_i hcontra
    unfold hasContradiction at hcontra
    rw [List.any_eq_true] at hcontra
    rcases hcontra with ⟨l, hl_mem, hneg_dec⟩
    have hneg_mem : l.negate ∈ c.map Lit.negate := of_decide_eq_true hneg_dec
    have h1 := hinit l hl_mem
    have h2 := hinit l.negate hneg_mem
    rw [evalLit_negate, h1] at h2
    cases h2
  · exact rupLoop_sound db hsat (db.length + 1) (c.map Lit.negate) hinit hrup

/-- **Verified RUP Unsatisfiability Proof Checker**: checks a sequence of RUP-derived clauses
culminating in the empty clause `[]`. -/
def checkRUPProof {V : Type} [DecidableEq V] : CNF V → List (Clause V) → Bool
  | _, [] => false
  | db, c :: cs =>
    if isRUP db c then
      if c.isEmpty then true
      else checkRUPProof (c :: db) cs
    else false

/-- **Soundness of `checkRUPProof`**: any accepted RUP proof certifies `Unsat F`. -/
theorem checkRUPProof_sound {V : Type} [DecidableEq V] :
    ∀ (F : CNF V) (proof : List (Clause V)),
      checkRUPProof F proof = true → Unsat F := by
  intro F proof
  induction proof generalizing F with
  | nil =>
    intro h; cases h
  | cons c cs ih =>
    intro hchk σ hsat
    dsimp only [checkRUPProof] at hchk
    split at hchk
    · rename_i hrup
      have hcsat : SatisfiesClause σ c := isRUP_sound hrup σ hsat
      split at hchk
      · rename_i hempty
        cases c with
        | nil =>
          rcases hcsat with ⟨l, hl, _⟩
          cases hl
        | cons _ _ => cases hempty
      · have hsat' : Satisfies σ (c :: F) := fun cl hcl => by
          rcases List.mem_cons.1 hcl with rfl | hmem
          · exact hcsat
          · exact hsat cl hmem
        exact ih (c :: F) hchk σ hsat'
    · cases hchk

end RUPChecker

section BurcroffCNFEncoding

/-- Variables of the alphabet-free CNF encoding:
- `eq p q` (`p < q`): position `p` and position `q` carry the same letter;
- `beq s m a b` (`a < b`): selector flag at start `s` and block length `m` whose truth forces
  block `a` to equal block `b` (the CNF enforces only the one-sided implication
  `beq s m a b → block a = block b`, selecting an equal pair). -/
inductive BurcroffVar : Type
  | eq (p q : ℕ) : BurcroffVar
  | beq (s m a b : ℕ) : BurcroffVar
  deriving DecidableEq, Repr

/-- Transitivity clauses for all triples `0 ≤ p < q < s < n`. -/
def transClauses (n : ℕ) : CNF BurcroffVar :=
  (List.range n).flatMap fun p =>
    (List.range n).flatMap fun q =>
      if p < q then
        (List.range n).flatMap fun s =>
          if q < s then
            [ [.neg (.eq p q), .neg (.eq q s), .pos (.eq p s)],
              [.neg (.eq p q), .neg (.eq p s), .pos (.eq q s)],
              [.neg (.eq q s), .neg (.eq p s), .pos (.eq p q)] ]
          else []
      else []

/-- No-`k`-power clauses: for every `1 ≤ m` with `k * m ≤ n` and every start `s ≤ n - k * m`,
forbid all `(k - 1) * m` adjacent equalities `w[s + t] = w[s + t + m]`. -/
def powerClauses (n k : ℕ) : CNF BurcroffVar :=
  (List.range (n / k)).flatMap fun m0 =>
    let m := m0 + 1
    (List.range (n - k * m + 1)).map fun s =>
      (List.range ((k - 1) * m)).map fun t =>
        .neg (.eq (s + t) (s + t + m))

/-- One-sided equal-pair selector implication clauses (`beq s m a b → block a = block b`) and
the no-`r`-antipower disjunction clause at `(s, m)`. -/
def antipowerClausesAt (r s m : ℕ) : CNF BurcroffVar :=
  let tseitin : CNF BurcroffVar :=
    (List.range r).flatMap fun a =>
      (List.range r).flatMap fun b =>
        if a < b then
          (List.range m).map fun t =>
            [.neg (.beq s m a b), .pos (.eq (s + a * m + t) (s + b * m + t))]
        else []
  let disj : Clause BurcroffVar :=
    (List.range r).flatMap fun a =>
      (List.range r).flatMap fun b =>
        if a < b then [.pos (.beq s m a b)] else []
  tseitin ++ [disj]

/-- All no-`r`-antipower clauses for length `n`. -/
def antipowerClauses (n r : ℕ) : CNF BurcroffVar :=
  (List.range (n / r)).flatMap fun m0 =>
    let m := m0 + 1
    (List.range (n - r * m + 1)).flatMap fun s =>
      antipowerClausesAt r s m

/-- **Exact Alphabet-Free Burcroff CNF** `burcroffCNF n k r`:
for `k ≥ 1` and `r ≥ 1`, satisfiable iff there exists a `(k, r)`-avoiding word of length `n`
over SOME alphabet. -/
def burcroffCNF (n k r : ℕ) : CNF BurcroffVar :=
  transClauses n ++ powerClauses n k ++ antipowerClauses n r

/-- Canonical satisfying assignment induced by a word `w : Fin n → A`. -/
noncomputable def wordEval {n : ℕ} {A : Type*} (w : Fin n → A) : Eval BurcroffVar :=
  open Classical in
  fun v => match v with
    | .eq p q =>
      if hp : p < n then
        if hq : q < n then decide (w ⟨p, hp⟩ = w ⟨q, hq⟩) else false
      else false
    | .beq s m a b =>
      (List.range m).all fun t =>
        if h1 : s + a * m + t < n then
          if h2 : s + b * m + t < n then decide (w ⟨s + a * m + t, h1⟩ = w ⟨s + b * m + t, h2⟩)
          else false
        else false

theorem wordEval_eq_true_iff {n : ℕ} {A : Type*} (w : Fin n → A)
    {p q : ℕ} (hp : p < n) (hq : q < n) :
    wordEval w (.eq p q) = true ↔ w ⟨p, hp⟩ = w ⟨q, hq⟩ := by
  classical
  simp [wordEval, hp, hq]

/-- **Forward Encoding Soundness**: for `k ≥ 1` and `r ≥ 1`, every `(k, r)`-avoiding word
`w : Fin n → A` over ANY alphabet extends to a satisfying assignment of `burcroffCNF n k r`. -/
theorem word_satisfies_burcroffCNF {n k r : ℕ} {A : Type*} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (w : Fin n → A) (hw : Avoids k r w) :
    Satisfies (wordEval w) (burcroffCNF n k r) := by
  classical
  intro c hc
  unfold burcroffCNF at hc
  simp only [List.mem_append] at hc
  rcases hc with (hc_trans | hc_pow) | hc_anti
  · -- Transitivity clauses
    unfold transClauses at hc_trans
    simp only [List.mem_flatMap, List.mem_range] at hc_trans
    rcases hc_trans with ⟨p, hp, q, hq, hrest⟩
    split at hrest
    · rename_i hpq
      simp only [List.mem_flatMap, List.mem_range] at hrest
      rcases hrest with ⟨s, hs, hcl⟩
      split at hcl
      · rename_i hqs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        have hps : p < s := lt_trans hpq hqs
        rcases hcl with rfl | rfl | rfl
        · -- [¬eq(p,q), ¬eq(q,s), eq(p,s)]
          by_cases h1 : w ⟨p, hp⟩ = w ⟨q, hq⟩
          · by_cases h2 : w ⟨q, hq⟩ = w ⟨s, hs⟩
            · refine ⟨.pos (.eq p s), by simp, ?_⟩
              exact (wordEval_eq_true_iff w hp hs).2 (h1.trans h2)
            · refine ⟨.neg (.eq q s), by simp, ?_⟩
              simp [evalLit, wordEval, hq, hs, h2]
          · refine ⟨.neg (.eq p q), by simp, ?_⟩
            simp [evalLit, wordEval, hp, hq, h1]
        · -- [¬eq(p,q), ¬eq(p,s), eq(q,s)]
          by_cases h1 : w ⟨p, hp⟩ = w ⟨q, hq⟩
          · by_cases h2 : w ⟨p, hp⟩ = w ⟨s, hs⟩
            · refine ⟨.pos (.eq q s), by simp, ?_⟩
              exact (wordEval_eq_true_iff w hq hs).2 (h1.symm.trans h2)
            · refine ⟨.neg (.eq p s), by simp, ?_⟩
              simp [evalLit, wordEval, hp, hs, h2]
          · refine ⟨.neg (.eq p q), by simp, ?_⟩
            simp [evalLit, wordEval, hp, hq, h1]
        · -- [¬eq(q,s), ¬eq(p,s), eq(p,q)]
          by_cases h1 : w ⟨q, hq⟩ = w ⟨s, hs⟩
          · by_cases h2 : w ⟨p, hp⟩ = w ⟨s, hs⟩
            · refine ⟨.pos (.eq p q), by simp, ?_⟩
              exact (wordEval_eq_true_iff w hp hq).2 (h2.trans h1.symm)
            · refine ⟨.neg (.eq p s), by simp, ?_⟩
              simp [evalLit, wordEval, hp, hs, h2]
          · refine ⟨.neg (.eq q s), by simp, ?_⟩
            simp [evalLit, wordEval, hq, hs, h1]
      · cases hcl
    · cases hrest
  · -- No-k-power clauses
    unfold powerClauses at hc_pow
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hc_pow
    rcases hc_pow with ⟨m0, hm0, s, hs, rfl⟩
    let m := m0 + 1
    have hm : 1 ≤ m := Nat.succ_pos m0
    have hkm_le : k * m ≤ n := by
      have hmul : (m0 + 1) * k ≤ n := (Nat.le_div_iff_mul_le (by omega)).1 hm0
      rw [Nat.mul_comm] at hmul; exact hmul
    have hskm : s + k * m ≤ n := by dsimp only [m] at *; omega
    by_contra hnot
    apply hw.1
    rw [hasPower_iff_adj hk]
    refine ⟨s, m, hskm, hm, fun t ht => ?_⟩
    have h1 : s + t < n := by
      have : (k - 1) * m ≤ k * m := Nat.mul_le_mul_right m (Nat.sub_le k 1)
      omega
    have h2 : s + t + m < n := by
      have : (k - 1) * m + m = k * m := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hlmem : Lit.neg (BurcroffVar.eq (s + t) (s + t + m)) ∈
        (List.range ((k - 1) * m)).map fun t => Lit.neg (BurcroffVar.eq (s + t) (s + t + m)) :=
      List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩
    have hfalse : evalLit (wordEval w) (.neg (.eq (s + t) (s + t + m))) = false := by
      cases hev : evalLit (wordEval w) (.neg (.eq (s + t) (s + t + m)))
      · rfl
      · exact absurd ⟨_, hlmem, hev⟩ hnot
    have htrue : wordEval w (.eq (s + t) (s + t + m)) = true := by
      simpa [evalLit] using hfalse
    exact (wordEval_eq_true_iff w h1 h2).1 htrue
  · -- No-r-antipower & Tseitin clauses
    unfold antipowerClauses at hc_anti
    simp only [List.mem_flatMap, List.mem_range] at hc_anti
    rcases hc_anti with ⟨m0, hm0, s, hs, hcl⟩
    let m := m0 + 1
    have hm : 1 ≤ m := Nat.succ_pos m0
    have hrm_le : r * m ≤ n := by
      have hmul : (m0 + 1) * r ≤ n := (Nat.le_div_iff_mul_le (by omega)).1 hm0
      rw [Nat.mul_comm] at hmul; exact hmul
    have hsrm : s + r * m ≤ n := by dsimp only [m] at *; omega
    unfold antipowerClausesAt at hcl
    simp only [List.mem_append, List.mem_singleton] at hcl
    rcases hcl with htse | rfl
    · -- Tseitin clause [¬beq(s,m,a,b), eq(s+a*m+t, s+b*m+t)]
      simp only [List.mem_flatMap, List.mem_range] at htse
      rcases htse with ⟨a, ha, b, hb, hrest⟩
      split at hrest
      · rename_i hab
        simp only [List.mem_map, List.mem_range] at hrest
        rcases hrest with ⟨t, ht, rfl⟩
        by_cases hbeq : wordEval w (.beq s m a b) = true
        · refine ⟨.pos (.eq (s + a * m + t) (s + b * m + t)), by simp [m], ?_⟩
          dsimp only [wordEval] at hbeq
          have hall := List.all_eq_true.1 hbeq t (List.mem_range.2 ht)
          simpa [evalLit, wordEval] using hall
        · refine ⟨.neg (.beq s m a b), by simp [m], ?_⟩
          simp [evalLit, hbeq]
      · cases hrest
    · -- Disjunction clause [beq(s,m,a,b) | a < b < r]
      by_contra hnot
      apply hw.2
      refine ⟨s, m, hsrm, hm, fun a b hab hblk => ?_⟩
      -- Without loss of generality `a < b` (using symmetry of `block` equality)
      have hpair : ∀ (x y : Fin r), x.val < y.val →
          block w s m hsrm x = block w s m hsrm y → False := by
        intro x y hxy hxyeq
        have hlmem : Lit.pos (BurcroffVar.beq s m x.val y.val) ∈
            (List.range r).flatMap fun a =>
              (List.range r).flatMap fun b =>
                if a < b then [Lit.pos (BurcroffVar.beq s m a b)] else [] := by
          simp only [List.mem_flatMap, List.mem_range]
          refine ⟨x.val, x.isLt, y.val, y.isLt, ?_⟩
          simp [hxy]
        apply hnot
        refine ⟨.pos (.beq s m x.val y.val), hlmem, ?_⟩
        dsimp [evalLit, wordEval]
        rw [List.all_eq_true]
        intro t ht
        rw [List.mem_range] at ht
        have hx : s + x.val * m + t < n := by
          have h1 : (x.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m x.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hy : s + y.val * m + t < n := by
          have h1 : (y.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m y.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        simp only [hx, hy, ↓reduceDIte, decide_eq_true_eq]
        exact congrFun hxyeq ⟨t, ht⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hpair a b hlt hblk
      · exact hpair b a hgt hblk.symm

/-- **Unsatisfiability Implies Alphabet-Free Non-Existence**:
for `k ≥ 1` and `r ≥ 1`, if `burcroffCNF n k r` is unsatisfiable, then NO word of length `n`
over ANY alphabet avoids `(k, r)`. -/
theorem not_existsAvoidingAny_of_unsat {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hunsat : Unsat (burcroffCNF n k r)) : ¬ ExistsAvoidingAny n k r := by
  rintro ⟨A, w, hw⟩
  exact hunsat (wordEval w) (word_satisfies_burcroffCNF hk hr w hw)

/-- **Converse Encoding Soundness**: for `k ≥ 1` and `r ≥ 1`, any satisfying assignment of
`burcroffCNF n k r` induces a `(k, r)`-avoiding equivalence relation on `Fin n` and hence an
avoiding word. -/
theorem existsAvoidingAny_of_sat {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hsat : ∃ σ : Eval BurcroffVar, Satisfies σ (burcroffCNF n k r)) :
    ExistsAvoidingAny n k r := by
  rcases hsat with ⟨σ, hσ⟩
  let R : Fin n → Fin n → Prop := fun x y =>
    x = y ∨ (x.val < y.val ∧ σ (.eq x.val y.val) = true) ∨
            (y.val < x.val ∧ σ (.eq y.val x.val) = true)
  have htrans_cl : ∀ {p q s : ℕ}, p < q → q < s → s < n →
      (σ (.eq p q) = true → σ (.eq q s) = true → σ (.eq p s) = true) ∧
      (σ (.eq p q) = true → σ (.eq p s) = true → σ (.eq q s) = true) ∧
      (σ (.eq q s) = true → σ (.eq p s) = true → σ (.eq p q) = true) := by
    intro p q s hpq hqs hs
    have hmem_tri : ∀ cl ∈ [ [.neg (.eq p q), .neg (.eq q s), .pos (.eq p s)],
                             [.neg (.eq p q), .neg (.eq p s), .pos (.eq q s)],
                             [.neg (.eq q s), .neg (.eq p s), .pos (.eq p q)] ],
        cl ∈ burcroffCNF n k r := by
      intro cl hcl
      unfold burcroffCNF
      simp only [List.mem_append]
      left; left
      unfold transClauses
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨p, by omega, q, by omega, ?_⟩
      simp only [hpq, ↓reduceIte, List.mem_flatMap, List.mem_range]
      refine ⟨s, hs, ?_⟩
      simp only [hqs, ↓reduceIte]
      exact hcl
    refine ⟨?_, ?_, ?_⟩
    · intro h1 h2
      rcases hσ [.neg (.eq p q), .neg (.eq q s), .pos (.eq p s)]
          (hmem_tri _ (by simp)) with ⟨l, hl, hev⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp [evalLit, h1] at hev
      · simp [evalLit, h2] at hev
      · simpa [evalLit] using hev
    · intro h1 h2
      rcases hσ [.neg (.eq p q), .neg (.eq p s), .pos (.eq q s)]
          (hmem_tri _ (by simp)) with ⟨l, hl, hev⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp [evalLit, h1] at hev
      · simp [evalLit, h2] at hev
      · simpa [evalLit] using hev
    · intro h1 h2
      rcases hσ [.neg (.eq q s), .neg (.eq p s), .pos (.eq p q)]
          (hmem_tri _ (by simp)) with ⟨l, hl, hev⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp [evalLit, h1] at hev
      · simp [evalLit, h2] at hev
      · simpa [evalLit] using hev
  have hR_equiv : Equivalence R := by
    refine ⟨fun x => Or.inl rfl, fun h => ?_, @fun x y z hxy hyz => ?_⟩
    · rcases h with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h2)
    · rcases hxy with rfl | ⟨h1, he1⟩ | ⟨h1, he1⟩
      · exact hyz
      · rcases hyz with rfl | ⟨h2, he2⟩ | ⟨h2, he2⟩
        · exact Or.inr (Or.inl ⟨h1, he1⟩)
        · exact Or.inr (Or.inl ⟨lt_trans h1 h2, (htrans_cl h1 h2 z.isLt).1 he1 he2⟩)
        · rcases lt_trichotomy x.val z.val with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨hlt, (htrans_cl hlt h2 y.isLt).2.2 he2 he1⟩)
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (Or.inr ⟨hgt, (htrans_cl hgt h1 y.isLt).2.2 he1 he2⟩)
      · rcases hyz with rfl | ⟨h2, he2⟩ | ⟨h2, he2⟩
        · exact Or.inr (Or.inr ⟨h1, he1⟩)
        · rcases lt_trichotomy x.val z.val with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨hlt, (htrans_cl h1 hlt z.isLt).2.1 he1 he2⟩)
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (Or.inr ⟨hgt, (htrans_cl h2 hgt x.isLt).2.1 he2 he1⟩)
        · exact Or.inr (Or.inr ⟨lt_trans h2 h1, (htrans_cl h2 h1 x.isLt).1 he2 he1⟩)
  rw [existsAvoidingAny_iff_equivRel]
  refine ⟨R, hR_equiv, ?_, ?_⟩
  · -- ¬ HasPowerRel k R
    rintro ⟨s, m, hskm, hm, hall⟩
    have hm_div : m - 1 < n / k := by
      have hle : m ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega)
      omega
    have hs_lt : s < n - k * m + 1 := by omega
    have hcl_mem : ((List.range ((k - 1) * m)).map fun t =>
        Lit.neg (.eq (s + t) (s + t + m))) ∈ burcroffCNF n k r := by
      unfold burcroffCNF
      simp only [List.mem_append]
      left; right
      unfold powerClauses
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨m - 1, hm_div, s, ?_, ?_⟩
      · have hm1 : m - 1 + 1 = m := by omega
        rw [hm1]; exact hs_lt
      · have hm1 : m - 1 + 1 = m := by omega
        rw [hm1]
    rcases hσ _ hcl_mem with ⟨l, hl, hev⟩
    rcases List.mem_map.1 hl with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    have hq : t / m < k - 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 ht
    have hrem : t % m < m := Nat.mod_lt t (by omega)
    have hdiv : t / m * m + t % m = t := by
      have := Nat.div_add_mod t m; rw [Nat.mul_comm] at this; exact this
    have hrel := hall ⟨t / m, by omega⟩ ⟨t / m + 1, by omega⟩ ⟨t % m, hrem⟩
    have hidx1 : s + t / m * m + t % m = s + t := by omega
    have hidx2 : s + (t / m + 1) * m + t % m = s + t + m := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rcases hrel with heq | ⟨_, htrue⟩ | ⟨hgt, _⟩
    · have := congrArg Fin.val heq; dsimp at this; omega
    · simp only [hidx1, hidx2] at htrue
      simp [evalLit, htrue] at hev
    · dsimp at hgt; omega
  · -- ¬ HasAntipowerRel r R
    rintro ⟨s, m, hsrm, hm, hall⟩
    have hm_div : m - 1 < n / r := by
      have hle : m ≤ n / r := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega)
      omega
    have hs_lt : s < n - r * m + 1 := by omega
    have hm1 : m - 1 + 1 = m := by omega
    have hanti_mem : ∀ cl ∈ antipowerClausesAt r s m, cl ∈ burcroffCNF n k r := by
      intro cl hcl
      unfold burcroffCNF
      simp only [List.mem_append]
      right
      unfold antipowerClauses
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨m - 1, hm_div, s, ?_, ?_⟩
      · rw [hm1]; exact hs_lt
      · rw [hm1]; exact hcl
    let disj : Clause BurcroffVar :=
      (List.range r).flatMap fun a =>
        (List.range r).flatMap fun b =>
          if a < b then [.pos (.beq s m a b)] else []
    have hdisj_mem : disj ∈ burcroffCNF n k r :=
      hanti_mem disj (by unfold antipowerClausesAt; simp [disj])
    rcases hσ disj hdisj_mem with ⟨l, hl, hev⟩
    simp only [disj, List.mem_flatMap, List.mem_range] at hl
    rcases hl with ⟨a, ha, b, hb, hlit⟩
    split at hlit
    · rename_i hab
      simp only [List.mem_singleton] at hlit
      subst hlit
      have hbeq_true : σ (.beq s m a b) = true := by simpa [evalLit] using hev
      apply hall ⟨a, ha⟩ ⟨b, hb⟩ (by intro h; simp at h; omega)
      intro p
      have htse_mem : [Lit.neg (.beq s m a b),
          .pos (.eq (s + a * m + p.val) (s + b * m + p.val))] ∈ burcroffCNF n k r := by
        apply hanti_mem
        unfold antipowerClausesAt
        simp only [List.mem_append, List.mem_flatMap, List.mem_range]
        left
        refine ⟨a, ha, b, hb, ?_⟩
        simp only [hab, ↓reduceIte, List.mem_map, List.mem_range]
        exact ⟨p.val, p.isLt, rfl⟩
      rcases hσ _ htse_mem with ⟨l', hl', hev'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl
      · simp [evalLit, hbeq_true] at hev'
      · have heq_true : σ (.eq (s + a * m + p.val) (s + b * m + p.val)) = true := by
          simpa [evalLit] using hev'
        have hlt_pos : s + a * m + p.val < s + b * m + p.val := by
          have : a * m + m ≤ b * m := by
            have := Nat.mul_le_mul_right m (show a + 1 ≤ b by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; exact this
          omega
        exact Or.inr (Or.inl ⟨hlt_pos, heq_true⟩)
    · cases hlit

/-- **Exact Equisatisfiability Biconditional**:
for `k ≥ 1` and `r ≥ 1`, a `(k, r)`-avoiding word of length `n` exists over some alphabet iff
`burcroffCNF n k r` is satisfiable. -/
theorem existsAvoidingAny_iff_sat_burcroffCNF {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ExistsAvoidingAny n k r ↔ ∃ σ : Eval BurcroffVar, Satisfies σ (burcroffCNF n k r) :=
  ⟨fun ⟨_, w, hw⟩ => ⟨wordEval w, word_satisfies_burcroffCNF hk hr w hw⟩,
   existsAvoidingAny_of_sat hk hr⟩

/-- **Exact Unsatisfiability Biconditional**:
for `k ≥ 1` and `r ≥ 1`, NO word of length `n` over ANY alphabet avoids `(k, r)` iff
`burcroffCNF n k r` is UNSAT. -/
theorem not_existsAvoidingAny_iff_unsat_burcroffCNF {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ¬ ExistsAvoidingAny n k r ↔ Unsat (burcroffCNF n k r) := by
  rw [existsAvoidingAny_iff_sat_burcroffCNF hk hr]
  unfold Unsat
  push Not
  rfl

end BurcroffCNFEncoding

section KernelRUPTests

/-- Concrete 1-step RUP refutation of `burcroffCNF 2 2 2`. -/
def rup_proof_2_2 : List (Clause BurcroffVar) := [[]]

theorem rup_check_2_2 : checkRUPProof (burcroffCNF 2 2 2) rup_proof_2_2 = true := rfl

/-- End-to-end kernel-exercised RUP pipeline on `(2, 2)` at length `2`. -/
theorem not_existsAvoidingAny_2_2_via_rup : ¬ ExistsAvoidingAny 2 2 2 :=
  not_existsAvoidingAny_of_unsat (by omega) (by omega)
    (checkRUPProof_sound (burcroffCNF 2 2 2) rup_proof_2_2 rup_check_2_2)

/-- Concrete 3-step RUP refutation of `burcroffCNF 4 2 3` exercising clause-database
extension (`e(0, 2)`, then `e(1, 3)`, then conflict `[]`). -/
def rup_proof_4_2_3 : List (Clause BurcroffVar) :=
  [[.pos (.eq 0 2)], [.pos (.eq 1 3)], []]

theorem rup_check_4_2_3 : checkRUPProof (burcroffCNF 4 2 3) rup_proof_4_2_3 = true := rfl

/-- End-to-end kernel-exercised multi-step RUP pipeline on `(2, 3)` at length `4`. -/
theorem not_existsAvoidingAny_2_3_via_rup : ¬ ExistsAvoidingAny 4 2 3 :=
  not_existsAvoidingAny_of_unsat (by omega) (by omega)
    (checkRUPProof_sound (burcroffCNF 4 2 3) rup_proof_4_2_3 rup_check_4_2_3)

end KernelRUPTests

section HeadlineBurcroffK5

/-- **Headline Burcroff Conjecture 7.1 (`k = 5`, UNSAT-parameterized form)**:
given `Unsat (burcroffCNF 55 5 5)`, for EVERY alphabet size `α ≥ 2`,
`IsExactThreshold α 5 5 55` (and `IsExactThresholdAny 5 5 55`). -/
theorem burcroff_k5_exact_of_unsat
    (h_unsat_55 : Unsat (burcroffCNF 55 5 5)) :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 5 5 55) ∧ IsExactThresholdAny 5 5 55 :=
  burcroff_independence_sandwich (by omega) (witness_5_5_bin 2 le_rfl)
    (not_existsAvoidingAny_of_unsat (by omega) (by omega) h_unsat_55)

/-- **Headline Burcroff Conjecture 7.1 (`k = 5`, RUP-certificate form)**:
conditional on a RUP proof accepted by Lean's `checkRUPProof` for `burcroffCNF 55 5 5`, for EVERY
alphabet size `α ≥ 2`, `N_α(5, 5) = 55`. Note: this standalone package does not supply such a
Lean proof; the companion paper separately reports an external CaDiCaL/DRAT-trim/lrat-check
refutation rather than executing Lean's `checkRUPProof` on the 240,400-lemma LRAT proof (see
`BARRIERS.md`). -/
theorem burcroff_k5_exact
    (h_rup_55 : ∃ proof, checkRUPProof (burcroffCNF 55 5 5) proof = true) :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 5 5 55) ∧ IsExactThresholdAny 5 5 55 := by
  rcases h_rup_55 with ⟨proof, hproof⟩
  exact burcroff_k5_exact_of_unsat (checkRUPProof_sound (burcroffCNF 55 5 5) proof hproof)

/-- Exact `burcroffN` equality corollary for `k = 5`: `∀ α ≥ 2, burcroffN α 5 5 = 55`. -/
theorem burcroff_k5_burcroffN
    (h_rup_55 : ∃ proof, checkRUPProof (burcroffCNF 55 5 5) proof = true) :
    (∀ α : ℕ, 2 ≤ α → burcroffN α 5 5 = 55) ∧ burcroffNAny 5 5 = 55 := by
  have h := burcroff_k5_exact h_rup_55
  exact ⟨fun α hα => burcroffN_eq_of_isExactThreshold (h.1 α hα),
         burcroffNAny_eq_of_isExactThresholdAny h.2⟩

/-- Companion UNSAT-parameterized bridge for `N_α(6, 5) = 56` (`∀ α ≥ 2`). -/
theorem burcroff_6_5_exact_of_unsat
    (h_unsat_56 : Unsat (burcroffCNF 56 6 5)) :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 6 5 56) ∧ IsExactThresholdAny 6 5 56 :=
  burcroff_independence_sandwich (by omega) (witness_6_5_bin_1 2 le_rfl)
    (not_existsAvoidingAny_of_unsat (by omega) (by omega) h_unsat_56)

/-- Companion RUP-certificate bridge for `N_α(4, 4) = 24` (`∀ α ≥ 2`). -/
theorem burcroff_k4_exact_of_rup
    (h_rup_24 : ∃ proof, checkRUPProof (burcroffCNF 24 4 4) proof = true) :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 4 4 24) ∧ IsExactThresholdAny 4 4 24 := by
  rcases h_rup_24 with ⟨proof, hproof⟩
  exact burcroff_independence_sandwich (by omega) (witness_4_4_bin 2 le_rfl)
    (not_existsAvoidingAny_of_unsat (by omega) (by omega)
      (checkRUPProof_sound (burcroffCNF 24 4 4) proof hproof))

/-- Companion RUP-certificate bridge for `N_α(3, 4) = 21` (`∀ α ≥ 3`), sharpening the
unconditional separation `N_2(3, 4) = 19 < 21 ≤ N_α(3, 4)` to the exact value `21`. -/
theorem burcroff_3_4_ge3_exact_of_rup
    (h_rup_21 : ∃ proof, checkRUPProof (burcroffCNF 21 3 4) proof = true) :
    (∀ α : ℕ, 3 ≤ α → IsExactThreshold α 3 4 21) ∧ IsExactThresholdAny 3 4 21 := by
  rcases h_rup_21 with ⟨proof, hproof⟩
  exact burcroff_threshold_sandwich_from (by omega) (witness_3_4_tern 3 le_rfl)
    (not_existsAvoidingAny_of_unsat (by omega) (by omega)
      (checkRUPProof_sound (burcroffCNF 21 3 4) proof hproof))

/-- Companion RUP-certificate bridge for `N_α(3, 5) = 44` (`∀ α ≥ 3`). -/
theorem burcroff_3_5_ge3_exact_of_rup
    (h_rup_44 : ∃ proof, checkRUPProof (burcroffCNF 44 3 5) proof = true) :
    (∀ α : ℕ, 3 ≤ α → IsExactThreshold α 3 5 44) ∧ IsExactThresholdAny 3 5 44 := by
  rcases h_rup_44 with ⟨proof, hproof⟩
  exact burcroff_threshold_sandwich_from (by omega) (witness_3_5_tern 3 le_rfl)
    (not_existsAvoidingAny_of_unsat (by omega) (by omega)
      (checkRUPProof_sound (burcroffCNF 44 3 5) proof hproof))

end HeadlineBurcroffK5

end BurcroffAntipower
