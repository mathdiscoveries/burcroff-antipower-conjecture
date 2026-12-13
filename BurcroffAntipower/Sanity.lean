/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import BurcroffAntipower.PaperStatements
public import BurcroffAntipower.SATCert

import Mathlib.Tactic

/-!
# Hypothesis-Satisfiability Witnesses and Affirmative / Negative Definition Tests

Provides 26 affirmative/negative kernel-checked definition test pairs (52 theorems)
exercising core definitions and inductive types from `Challenge.lean` (the `Clause` alias
is exercised through `CNF` and `SatisfiesClause` without a separate pair), together with
7 exact `∃ …, True` hypothesis-satisfiability or binder-inhabitation witnesses for the
quantified unconditional compared theorems carrying leading binders (zero-binder theorems
such as `exact_5_3` and the conditional theorem `burcroff_k5_exact_of_unsat` have no
separate witness here).
-/

@[expose] public section

namespace BurcroffAntipower

section NonVacuityWitnesses

theorem witness_5_5_bin_nonvacuous :
    ∃ (α : ℕ), ∃ (_ : 2 ≤ α), True :=
  ⟨2, le_rfl, trivial⟩

theorem exists_not_existsAvoidingAny_nonvacuous :
    ∃ (k : ℕ), ∃ (r : ℕ), ∃ (_ : 2 ≤ k), ∃ (_ : 2 ≤ r), True :=
  ⟨2, 2, le_rfl, le_rfl, trivial⟩

theorem burcroff_threshold_sandwich_from_nonvacuous :
    ∃ (α₀ : ℕ), ∃ (k : ℕ), ∃ (r : ℕ), ∃ (M : ℕ),
      ∃ (_ : 1 ≤ M), ∃ (_ : ExistsAvoiding α₀ (M - 1) k r),
      ∃ (_ : ¬ ExistsAvoidingAny M k r), True :=
  ⟨2, 2, 2, 2, by omega, witness_2_2_bin 2 le_rfl, not_existsAvoidingAny_2_2, trivial⟩

theorem existsAvoiding_iff_rgf_nonvacuous :
    ∃ (_ : ℕ), ∃ (_ : ℕ), ∃ (_ : ℕ), ∃ (_ : ℕ), True :=
  ⟨2, 1, 2, 2, trivial⟩

theorem existsAvoidingAny_iff_rgf_nonvacuous :
    ∃ (_ : ℕ), ∃ (_ : ℕ), ∃ (_ : ℕ), True :=
  ⟨1, 2, 2, trivial⟩

theorem not_existsAvoidingAny_iff_unsat_burcroffCNF_nonvacuous :
    ∃ (_ : ℕ), ∃ (k : ℕ), ∃ (r : ℕ), ∃ (_ : 1 ≤ k), ∃ (_ : 1 ≤ r), True :=
  ⟨2, 2, 2, by omega, by omega, trivial⟩

theorem isExactThreshold_one_nonvacuous :
    ∃ (k : ℕ), ∃ (r : ℕ), ∃ (_ : 1 ≤ k), ∃ (_ : 2 ≤ r), True :=
  ⟨2, 2, by omega, le_rfl, trivial⟩

end NonVacuityWitnesses

section DefinitionTests

theorem sanity_block_pos :
    block (t := 1) (wordOfList [0, 1]) 0 1 (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 :=
  rfl

theorem sanity_block_neg :
    block (t := 2) (wordOfList [0, 1]) 0 1 (by decide) ⟨0, by decide⟩ ≠
      block (t := 2) (wordOfList [0, 1]) 0 1 (by decide) ⟨1, by decide⟩ := fun h => by
  have h0 := congrFun h ⟨0, by decide⟩
  exact absurd h0 (by decide)

theorem sanity_hasPower_pos : HasPower 3 (wordOfList [0, 0, 0]) :=
  ⟨0, 1, by decide, le_rfl,
    (hasPowerAt_drop_iff [0, 0, 0] 0 3 1 (by omega) (by omega) (by decide)).1 rfl⟩

theorem sanity_hasPower_neg : ¬ HasPower 3 (wordOfList [0, 0, 1, 0, 1, 0, 0, 1]) :=
  ((avoidsListBool_eq_true_iff 3 3 (by omega) (by omega) [0, 0, 1, 0, 1, 0, 0, 1]).1 rfl).1

theorem sanity_hasAntipower_pos : HasAntipower 3 (wordOfList [0, 1, 2]) :=
  ⟨0, 1, by decide, le_rfl,
    (allBlocksDistinct_drop_iff [0, 1, 2] 0 1 3 (by decide)).1 rfl⟩

theorem sanity_hasAntipower_neg : ¬ HasAntipower 3 (wordOfList [0, 0, 1, 0, 1, 0, 0, 1]) :=
  ((avoidsListBool_eq_true_iff 3 3 (by omega) (by omega) [0, 0, 1, 0, 1, 0, 0, 1]).1 rfl).2

theorem sanity_avoids_pos : Avoids 3 3 (wordOfList [0, 0, 1, 0, 1, 0, 0, 1]) :=
  (avoidsListBool_eq_true_iff 3 3 (by omega) (by omega) [0, 0, 1, 0, 1, 0, 0, 1]).1 rfl

theorem sanity_avoids_neg : ¬ Avoids 3 3 (wordOfList [0, 0, 0]) :=
  fun h => h.1 sanity_hasPower_pos

theorem sanity_existsAvoiding_pos : ExistsAvoiding 2 1 2 2 :=
  witness_2_2_bin 2 le_rfl

theorem sanity_existsAvoiding_neg : ¬ ExistsAvoiding 2 2 2 2 :=
  (exact_2_2.1 2 le_rfl).2.2

theorem sanity_existsAvoidingAny_pos : ExistsAvoidingAny 1 2 2 :=
  exact_2_2.2.2.1

theorem sanity_existsAvoidingAny_neg : ¬ ExistsAvoidingAny 2 2 2 :=
  not_existsAvoidingAny_2_2

theorem sanity_isExactThreshold_pos : IsExactThreshold 2 2 2 2 :=
  exact_2_2.1 2 le_rfl

theorem sanity_isExactThreshold_neg : ¬ IsExactThreshold 2 2 2 3 :=
  fun h => (exact_2_2.1 2 le_rfl).2.2 h.2.1

theorem sanity_isExactThresholdAny_pos : IsExactThresholdAny 2 2 2 :=
  exact_2_2.2

theorem sanity_isExactThresholdAny_neg : ¬ IsExactThresholdAny 2 2 3 :=
  fun h => exact_2_2.2.2.2 h.2.1

theorem sanity_burcroffN_pos : burcroffN 2 2 2 = 2 :=
  burcroffN_eq_of_isExactThreshold (exact_2_2.1 2 le_rfl)

theorem sanity_burcroffN_neg : burcroffN 2 2 2 ≠ 3 := by
  rw [sanity_burcroffN_pos]
  decide

theorem sanity_burcroffNAny_pos : burcroffNAny 2 2 = 2 :=
  burcroffNAny_eq_of_isExactThresholdAny exact_2_2.2

theorem sanity_burcroffNAny_neg : burcroffNAny 2 2 ≠ 3 := by
  rw [sanity_burcroffNAny_pos]
  decide

theorem sanity_isRGF_pos : IsRGF (wordOfList [0, 1, 0]) :=
  isRGF_wordOfList_binary [0, 1, 0] (by decide) rfl fun i =>
    of_decide_eq_true
      ((List.all_eq_true.1 (rfl : ([0, 1, 0] : List ℕ).all (fun x => decide (x < 2)) = true)) _
        (List.getElem_mem i.isLt))

theorem sanity_isRGF_neg : ¬ IsRGF (wordOfList [1]) := fun h => by
  rcases h ⟨0, by decide⟩ 0 (by decide) with ⟨j, hj, _⟩
  exact Nat.not_lt_zero j.val hj

theorem sanity_wordOfList_pos : wordOfList [0, 1] ⟨0, by decide⟩ = 0 := rfl

theorem sanity_wordOfList_neg : wordOfList [0, 1] ⟨0, by decide⟩ ≠ 1 := by decide

theorem sanity_wit_6_6_bin_91_pos : wit_6_6_bin_91.length = 91 := rfl

theorem sanity_wit_6_6_bin_91_neg : wit_6_6_bin_91.length ≠ 92 := by decide

theorem sanity_lit_pos : Lit.pos (0 : ℕ) = Lit.pos 0 := rfl

theorem sanity_lit_neg : Lit.pos (0 : ℕ) ≠ Lit.neg 0 := by decide

theorem sanity_cnf_pos : @Eq (CNF ℕ) [] [] := rfl

theorem sanity_cnf_neg : ¬ @Eq (CNF ℕ) [] [[.pos 0]] :=
  fun h => Nat.noConfusion (congrArg List.length h)

theorem sanity_eval_pos : @Eq (Eval ℕ) (fun _ => true) (fun _ => true) := rfl

theorem sanity_eval_neg : ¬ @Eq (Eval ℕ) (fun _ => true) (fun _ => false) :=
  fun h => Bool.noConfusion (congrFun h 0)

theorem sanity_evalLit_pos : evalLit (fun _ : ℕ => true) (.pos 0) = true := rfl

theorem sanity_evalLit_neg : evalLit (fun _ : ℕ => true) (.neg 0) ≠ true := by decide

theorem sanity_satisfiesClause_pos : SatisfiesClause (fun _ : ℕ => true) [.pos 0] :=
  ⟨.pos 0, by simp, rfl⟩

theorem sanity_satisfiesClause_neg : ¬ SatisfiesClause (fun _ : ℕ => true) ([] : Clause ℕ) := by
  rintro ⟨l, hl, _⟩
  cases hl

theorem sanity_satisfies_pos : Satisfies (fun _ : ℕ => true) ([] : CNF ℕ) :=
  fun _ hc => nomatch hc

theorem sanity_satisfies_neg : ¬ Satisfies (fun _ : ℕ => true) ([[]] : CNF ℕ) := fun h => by
  rcases h [] (by simp) with ⟨l, hl, _⟩
  cases hl

theorem sanity_unsat_pos : Unsat (burcroffCNF 2 2 2) :=
  checkRUPProof_sound (burcroffCNF 2 2 2) rup_proof_2_2 rup_check_2_2

theorem sanity_unsat_neg : ¬ Unsat ([] : CNF BurcroffVar) :=
  fun h => h (fun _ => false) (fun _ hc => nomatch hc)

theorem sanity_burcroffVar_pos : BurcroffVar.eq 0 1 = BurcroffVar.eq 0 1 := rfl

theorem sanity_burcroffVar_neg : BurcroffVar.eq 0 1 ≠ BurcroffVar.beq 0 1 0 1 := by decide

theorem sanity_transClauses_pos : (transClauses 3).length = 3 := rfl

theorem sanity_transClauses_neg : (transClauses 3).length ≠ 0 := by decide

theorem sanity_powerClauses_pos : (powerClauses 2 2).length = 1 := rfl

theorem sanity_powerClauses_neg : (powerClauses 2 2).length ≠ 0 := by decide

theorem sanity_antipowerClausesAt_pos : (antipowerClausesAt 2 0 1).length = 2 := rfl

theorem sanity_antipowerClausesAt_neg : (antipowerClausesAt 2 0 1).length ≠ 0 := by decide

theorem sanity_antipowerClauses_pos : (antipowerClauses 2 2).length = 2 := rfl

theorem sanity_antipowerClauses_neg : (antipowerClauses 2 2).length ≠ 0 := by decide

theorem sanity_burcroffCNF_pos : (burcroffCNF 2 2 2).length = 3 := rfl

theorem sanity_burcroffCNF_neg : (burcroffCNF 2 2 2).length ≠ 0 := by decide

end DefinitionTests

end BurcroffAntipower
