/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

@[expose] public section

namespace BurcroffAntipower

/-- The `j`-th consecutive block of length `m` starting at position `i` in `w : Fin n → A`. -/
def block {n : ℕ} {A : Type*} (w : Fin n → A) (i m : ℕ) {t : ℕ}
    (h : i + t * m ≤ n) (j : Fin t) : Fin m → A :=
  fun p =>
    w ⟨i + j.val * m + p.val,
      Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left p.isLt (i + j.val * m))
        (Nat.le_trans
          (Nat.le_of_eq
            ((Nat.add_assoc i (j.val * m) m).trans
              (congrArg (fun x : ℕ => i + x) (Nat.succ_mul j.val m).symm)))
          (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right m j.isLt) i) h))⟩

/-- A word `w : Fin n → A` contains a `k`-power of non-empty blocks (`m ≥ 1`). -/
def HasPower {n : ℕ} {A : Type*} (k : ℕ) (w : Fin n → A) : Prop :=
  ∃ (i m : ℕ) (h : i + k * m ≤ n), 1 ≤ m ∧
    ∀ a b : Fin k, block w i m h a = block w i m h b

/-- A word `w : Fin n → A` contains an `r`-antipower of non-empty blocks (`m ≥ 1`). -/
def HasAntipower {n : ℕ} {A : Type*} (r : ℕ) (w : Fin n → A) : Prop :=
  ∃ (i m : ℕ) (h : i + r * m ≤ n), 1 ≤ m ∧
    ∀ a b : Fin r, a ≠ b → block w i m h a ≠ block w i m h b

/-- A word `w` avoids `(k, r)` iff it contains neither a `k`-power nor an `r`-antipower. -/
def Avoids {n : ℕ} {A : Type*} (k r : ℕ) (w : Fin n → A) : Prop :=
  ¬ HasPower k w ∧ ¬ HasAntipower r w

/-- Some word of length `n` over an `α`-letter alphabet avoids `(k, r)`. -/
def ExistsAvoiding (α n k r : ℕ) : Prop :=
  ∃ w : Fin n → Fin α, Avoids k r w

/-- Some word of length `n` over some alphabet avoids `(k, r)`. -/
def ExistsAvoidingAny (n k r : ℕ) : Prop :=
  ∃ (A : Type) (w : Fin n → A), Avoids k r w

/-- `M ≥ 1` is the exact threshold `N_α(k, r)`: an `α`-ary avoiding word of length `M - 1`
exists and none of length `M` does. -/
def IsExactThreshold (α k r M : ℕ) : Prop :=
  1 ≤ M ∧ ExistsAvoiding α (M - 1) k r ∧ ¬ ExistsAvoiding α M k r

/-- `M ≥ 1` is the exact alphabet-free threshold `N_any(k, r)`. -/
def IsExactThresholdAny (k r M : ℕ) : Prop :=
  1 ≤ M ∧ ExistsAvoidingAny (M - 1) k r ∧ ¬ ExistsAvoidingAny M k r

/-- Least length `n` with no `α`-ary `(k, r)`-avoiding word. -/
noncomputable def burcroffN (α k r : ℕ) : ℕ :=
  sInf {n : ℕ | ¬ ExistsAvoiding α n k r}

/-- Least length `n` with no `(k, r)`-avoiding word over any alphabet. -/
noncomputable def burcroffNAny (k r : ℕ) : ℕ :=
  sInf {n : ℕ | ¬ ExistsAvoidingAny n k r}

/-- Canonical restricted growth string (first-occurrence) predicate. -/
def IsRGF {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, ∀ c < f i, ∃ j : Fin n, j.val < i.val ∧ f j = c

/-- Interpret a `List ℕ` as a word `Fin l.length → ℕ`. -/
def wordOfList (l : List ℕ) : Fin l.length → ℕ :=
  fun i => l[i.val]'i.isLt

/-- The binary palindrome `P = (abbb)^5 (abb)^2 ((abbb)^4 (abb)^2)^2 (abbb)^5 a` of length 91. -/
def wit_6_6_bin_91 : List ℕ :=
  [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1,
   0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1,
   1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1,
   0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1,
   1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0]

/-- Propositional literal over variable type `V`. -/
inductive Lit (V : Type) : Type
  | pos (v : V) : Lit V
  | neg (v : V) : Lit V
  deriving DecidableEq, Repr

/-- Disjunctive clause of literals. -/
abbrev Clause (V : Type) := List (Lit V)

/-- Conjunctive normal form formula. -/
abbrev CNF (V : Type) := List (Clause V)

/-- Boolean truth assignment to variables `V`. -/
abbrev Eval (V : Type) := V → Bool

/-- Evaluate a literal under truth assignment `σ`. -/
def evalLit {V : Type} (σ : Eval V) (l : Lit V) : Bool :=
  Lit.casesOn (motive := fun _ => Bool) l (fun v => σ v) (fun v => !(σ v))

/-- Assignment `σ` satisfies clause `c` iff at least one literal of `c` is `true`. -/
def SatisfiesClause {V : Type} (σ : Eval V) (c : Clause V) : Prop :=
  ∃ l ∈ c, evalLit σ l = true

/-- Assignment `σ` satisfies CNF `F` iff it satisfies every clause in `F`. -/
def Satisfies {V : Type} (σ : Eval V) (F : CNF V) : Prop :=
  ∀ c ∈ F, SatisfiesClause σ c

/-- CNF `F` is unsatisfiable iff no truth assignment satisfies it. -/
def Unsat {V : Type} (F : CNF V) : Prop :=
  ∀ σ : Eval V, ¬ Satisfies σ F

/-- Variables of the alphabet-free CNF encoding `burcroffCNF`: position-equality variables
`eq p q` and equal-pair selector flags `beq s m a b` (whose truth forces block `a` to equal
block `b`). -/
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

/-- No-`k`-power clauses for length `n`. -/
def powerClauses (n k : ℕ) : CNF BurcroffVar :=
  (List.range (n / k)).flatMap fun m0 =>
    let m := m0 + 1
    (List.range (n - k * m + 1)).map fun s =>
      (List.range ((k - 1) * m)).map fun t =>
        .neg (.eq (s + t) (s + t + m))

/-- Equal-pair selector implication clauses (`beq s m a b → block a = block b`) and
no-`r`-antipower disjunction at `(s, m)`. -/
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

/-- Exact alphabet-free CNF formula `burcroffCNF n k r`. -/
def burcroffCNF (n k r : ℕ) : CNF BurcroffVar :=
  transClauses n ++ powerClauses n k ++ antipowerClauses n r

/-- Conditional Burcroff Conjecture at `k = 5`: assuming `Unsat (burcroffCNF 55 5 5)`,
`N_α(5, 5) = 55` for every `α ≥ 2` and the alphabet-free threshold is `55`. -/
theorem burcroff_k5_exact_of_unsat
    (h_unsat_55 : Unsat (burcroffCNF 55 5 5)) :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 5 5 55) ∧ IsExactThresholdAny 5 5 55 := by sorry

/-- Unconditional lower bound at `k = 5`: a binary length-54 word avoids `(5, 5)`. -/
theorem witness_5_5_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 54 5 5 := by sorry

/-- Binary palindrome `P` of length 91 avoids `(6, 6)` and witnesses length-91
avoidance for every `α ≥ 2`. -/
theorem witness_6_6_P :
    wit_6_6_bin_91.length = 91 ∧ (∀ x ∈ wit_6_6_bin_91, x < 2) ∧
      wit_6_6_bin_91.reverse = wit_6_6_bin_91 ∧
      Avoids 6 6 (wordOfList wit_6_6_bin_91) ∧
      (∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 91 6 6) := by sorry

/-- Unconditional off-diagonal alphabet separation at `(2, 4)`:
`N_2(2, 4) = 4 < 16 = N_α(2, 4)` for every `α ≥ 3`. -/
theorem off_diagonal_2_4_refutes_conj :
    IsExactThreshold 2 2 4 4 ∧
    (∀ α : ℕ, 3 ≤ α → IsExactThreshold α 2 4 16) ∧
    (∀ α : ℕ, 3 ≤ α → burcroffN 2 2 4 < burcroffN α 2 4) := by sorry

/-- Unconditional off-diagonal alphabet separation at `(3, 4)`:
`N_2(3, 4) = 19` while for every `α ≥ 3` a word of length 20 avoids `(3, 4)`, so
`N_α(3, 4) ≠ 19`. -/
theorem off_diagonal_3_4_refutes_conj :
    IsExactThreshold 2 3 4 19 ∧
    (∀ α : ℕ, 3 ≤ α → ExistsAvoiding α 20 3 4) ∧
    (∀ α : ℕ, 3 ≤ α → ¬ IsExactThreshold α 3 4 19) := by sorry

/-- Unconditional strict numerical separation on `burcroffN` at `(3, 4)`:
`burcroffN 2 3 4 = 19 < 21 ≤ burcroffN α 3 4` for every `α ≥ 3`. -/
theorem off_diagonal_3_4_burcroffN_lt :
    burcroffN 2 3 4 = 19 ∧
    (∀ α : ℕ, 3 ≤ α → 21 ≤ burcroffN α 3 4) ∧
    (∀ α : ℕ, 3 ≤ α → burcroffN 2 3 4 < burcroffN α 3 4) := by sorry

/-- Finite existence theorem (arbitrary alphabet): for all `k ≥ 2` and `r ≥ 2`, some word
length admits no `(k, r)`-avoiding word over any alphabet. -/
theorem exists_not_existsAvoidingAny {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    ∃ N : ℕ, ¬ ExistsAvoidingAny N k r := by sorry

/-- Unconditional lower bounds: `92 ≤ burcroffN α 6 6` (`α ≥ 2`), `92 ≤ burcroffNAny 6 6`,
`21 ≤ burcroffN α 3 4` (`α ≥ 3`), and `21 ≤ burcroffNAny 3 4`. -/
theorem cor_lower_unconditional :
    (∀ α : ℕ, 2 ≤ α → 92 ≤ burcroffN α 6 6) ∧ 92 ≤ burcroffNAny 6 6 ∧
    (∀ α : ℕ, 3 ≤ α → 21 ≤ burcroffN α 3 4) ∧ 21 ≤ burcroffNAny 3 4 := by sorry

/-- Alphabet-threshold sandwich lemma. -/
theorem burcroff_threshold_sandwich_from {α₀ k r M : ℕ}
    (hM : 1 ≤ M)
    (hlow : ExistsAvoiding α₀ (M - 1) k r)
    (hhigh : ¬ ExistsAvoidingAny M k r) :
    (∀ α : ℕ, α₀ ≤ α → IsExactThreshold α k r M) ∧ IsExactThresholdAny k r M := by sorry

/-- Bounded-alphabet reduction to restricted growth strings. -/
theorem existsAvoiding_iff_rgf {α n k r : ℕ} :
    ExistsAvoiding α n k r ↔
      ∃ f : Fin n → ℕ, IsRGF f ∧ (∀ i : Fin n, f i < α) ∧ Avoids k r f := by sorry

/-- Alphabet-free reduction to restricted growth strings. -/
theorem existsAvoidingAny_iff_rgf {n k r : ℕ} :
    ExistsAvoidingAny n k r ↔ ∃ f : Fin n → ℕ, IsRGF f ∧ Avoids k r f := by sorry

/-- Exact equisatisfiability of `burcroffCNF n k r` for `k ≥ 1, r ≥ 1`. -/
theorem not_existsAvoidingAny_iff_unsat_burcroffCNF {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ¬ ExistsAvoidingAny n k r ↔ Unsat (burcroffCNF n k r) := by sorry

/-- Unary alphabet base case: `N_1(k, r) = k` for `k ≥ 1, r ≥ 2`. -/
theorem isExactThreshold_one {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    IsExactThreshold 1 k r k := by sorry

/-- Exact threshold `N_α(2, 2) = 2` for every `α ≥ 2` and over arbitrary alphabets. -/
theorem exact_2_2 :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 2 2 2) ∧ IsExactThresholdAny 2 2 2 := by sorry

/-- Exact threshold `N_α(3, 3) = 9` for every `α ≥ 2` and over arbitrary alphabets. -/
theorem exact_3_3 :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 3 3 9) ∧ IsExactThresholdAny 3 3 9 := by sorry

/-- Exact threshold `N_α(2, 3) = 4` for every `α ≥ 2` and over arbitrary alphabets. -/
theorem exact_2_3 :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 2 3 4) ∧ IsExactThresholdAny 2 3 4 := by sorry

/-- Exact threshold `N_α(4, 3) = 12` for every `α ≥ 2` and over arbitrary alphabets. -/
theorem exact_4_3 :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 4 3 12) ∧ IsExactThresholdAny 4 3 12 := by sorry

/-- Exact threshold `N_α(5, 3) = 12` for every `α ≥ 2` and over arbitrary alphabets. -/
theorem exact_5_3 :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 5 3 12) ∧ IsExactThresholdAny 5 3 12 := by sorry

/-- Unconditional lower bound and three pairwise distinct binary canonical RGF avoiding
witnesses of length 55 for `(6, 5)`, yielding `56 ≤ burcroffN α 6 5` (`α ≥ 2`) and
`56 ≤ burcroffNAny 6 5`. -/
theorem witness_6_5_lower :
    (∃ w₁ w₂ w₃ : Fin 55 → ℕ,
      IsRGF w₁ ∧ IsRGF w₂ ∧ IsRGF w₃ ∧
      (∀ i, w₁ i < 2) ∧ (∀ i, w₂ i < 2) ∧ (∀ i, w₃ i < 2) ∧
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      Avoids 6 5 w₁ ∧ Avoids 6 5 w₂ ∧ Avoids 6 5 w₃) ∧
    (∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 55 6 5 ∧ 56 ≤ burcroffN α 6 5) ∧
    56 ≤ burcroffNAny 6 5 := by sorry

end BurcroffAntipower
