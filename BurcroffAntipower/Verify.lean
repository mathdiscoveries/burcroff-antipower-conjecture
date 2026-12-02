/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import BurcroffAntipower

/-!
# Axiom Verification Audit for `BurcroffAntipower`

Prints the Lean 4 kernel axioms used by every formalized theorem and lemma in
`BurcroffAntipower`. A clean audit must show ONLY Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — never `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Faithful definitions, reductions, sandwich lemmas, and finite existence (Defs.lean: 36 decls)
#print axioms BurcroffAntipower.block_eq_iff
#print axioms BurcroffAntipower.hasPower_iff_adj
#print axioms BurcroffAntipower.hasPower_iff_of_eq_iff
#print axioms BurcroffAntipower.hasAntipower_iff_of_eq_iff
#print axioms BurcroffAntipower.avoids_iff_of_eq_iff
#print axioms BurcroffAntipower.avoids_comp_injective
#print axioms BurcroffAntipower.avoids_subword
#print axioms BurcroffAntipower.avoids_prefix
#print axioms BurcroffAntipower.existsAvoiding_of_le
#print axioms BurcroffAntipower.existsAvoidingAny_of_le
#print axioms BurcroffAntipower.existsAvoiding_mono_alpha
#print axioms BurcroffAntipower.existsAvoidingAny_of_existsAvoiding
#print axioms BurcroffAntipower.isExactThreshold_iff_forall
#print axioms BurcroffAntipower.isExactThresholdAny_iff_forall
#print axioms BurcroffAntipower.isExactThreshold_unique
#print axioms BurcroffAntipower.isExactThresholdAny_unique
#print axioms BurcroffAntipower.burcroffN_eq_of_isExactThreshold
#print axioms BurcroffAntipower.burcroffNAny_eq_of_isExactThresholdAny
#print axioms BurcroffAntipower.le_burcroffN_of_existsAvoiding
#print axioms BurcroffAntipower.burcroffN_le_of_not_existsAvoiding
#print axioms BurcroffAntipower.isExactThreshold_one
#print axioms BurcroffAntipower.exists_word_of_equivRel
#print axioms BurcroffAntipower.avoidsRel_iff_avoids
#print axioms BurcroffAntipower.avoids_implies_existsAvoiding_self
#print axioms BurcroffAntipower.existsAvoidingAny_iff_equivRel
#print axioms BurcroffAntipower.existsAvoidingAny_iff_fin_n
#print axioms BurcroffAntipower.exists_rgf_eq_iff
#print axioms BurcroffAntipower.rgf_lt_alpha_of_fin
#print axioms BurcroffAntipower.existsAvoidingAny_iff_rgf
#print axioms BurcroffAntipower.existsAvoiding_iff_rgf
#print axioms BurcroffAntipower.burcroff_threshold_sandwich_from
#print axioms BurcroffAntipower.burcroff_independence_sandwich
#print axioms BurcroffAntipower.exists_not_existsAvoidingAny
#print axioms BurcroffAntipower.exists_not_existsAvoiding
#print axioms BurcroffAntipower.le_burcroffN_of_existsAvoiding_ge2
#print axioms BurcroffAntipower.le_burcroffNAny_of_existsAvoidingAny_ge2

-- Decidable avoidance checker & unconditional lower-bound witnesses (Witnesses.lean: 30 decls)
#print axioms BurcroffAntipower.takeEq_eq_true_iff
#print axioms BurcroffAntipower.takeEq_drop_iff
#print axioms BurcroffAntipower.hasPowerAt_drop_iff
#print axioms BurcroffAntipower.blockDistinctFromLater_drop_iff
#print axioms BurcroffAntipower.allBlocksDistinct_drop_lt_iff
#print axioms BurcroffAntipower.allBlocksDistinct_drop_iff
#print axioms BurcroffAntipower.avoidsListGo_eq_true_iff
#print axioms BurcroffAntipower.avoidsListBool_eq_true_iff
#print axioms BurcroffAntipower.existsAvoiding_of_avoidsListBool
#print axioms BurcroffAntipower.witness_2_2_bin
#print axioms BurcroffAntipower.witness_3_3_bin
#print axioms BurcroffAntipower.witness_4_4_bin
#print axioms BurcroffAntipower.witness_5_5_bin
#print axioms BurcroffAntipower.witness_5_5_tern
#print axioms BurcroffAntipower.witness_6_6_bin_91
#print axioms BurcroffAntipower.witness_6_6_bin
#print axioms BurcroffAntipower.witness_2_3_bin
#print axioms BurcroffAntipower.witness_2_4_bin
#print axioms BurcroffAntipower.witness_2_4_tern
#print axioms BurcroffAntipower.witness_4_3_bin
#print axioms BurcroffAntipower.witness_5_3_bin
#print axioms BurcroffAntipower.witness_3_4_bin
#print axioms BurcroffAntipower.witness_3_4_tern
#print axioms BurcroffAntipower.witness_3_5_bin
#print axioms BurcroffAntipower.witness_3_5_tern
#print axioms BurcroffAntipower.isRGF_wordOfList_binary
#print axioms BurcroffAntipower.witness_6_5_bin_1
#print axioms BurcroffAntipower.witness_6_5_bin_2
#print axioms BurcroffAntipower.witness_6_5_bin_3
#print axioms BurcroffAntipower.witness_6_5_lower

-- Kernel RGF DFS refuter & unconditional exact thresholds / off-diagonal refutations (ExactSmall.lean: 26 decls)
#print axioms BurcroffAntipower.hasPower_of_matchesRev
#print axioms BurcroffAntipower.hasAntipower_of_matchesRev
#print axioms BurcroffAntipower.not_avoids_of_hasBadSuffixRev
#print axioms BurcroffAntipower.checkChoices_eq_true_iff
#print axioms BurcroffAntipower.lt_branchLim
#print axioms BurcroffAntipower.refuteFrom_sound
#print axioms BurcroffAntipower.refuteAny_sound
#print axioms BurcroffAntipower.refuteAlpha_sound
#print axioms BurcroffAntipower.not_existsAvoidingAny_2_2
#print axioms BurcroffAntipower.not_existsAvoidingAny_3_3
#print axioms BurcroffAntipower.not_existsAvoidingAny_2_3
#print axioms BurcroffAntipower.not_existsAvoiding_2_4_bin
#print axioms BurcroffAntipower.not_existsAvoidingAny_2_4
#print axioms BurcroffAntipower.not_existsAvoidingAny_4_3
#print axioms BurcroffAntipower.not_existsAvoidingAny_5_3
#print axioms BurcroffAntipower.not_existsAvoiding_3_4_bin
#print axioms BurcroffAntipower.exact_2_2
#print axioms BurcroffAntipower.exact_3_3
#print axioms BurcroffAntipower.exact_2_3
#print axioms BurcroffAntipower.exact_2_4_bin
#print axioms BurcroffAntipower.exact_2_4_ge3
#print axioms BurcroffAntipower.off_diagonal_2_4_refutes_conj
#print axioms BurcroffAntipower.exact_4_3
#print axioms BurcroffAntipower.exact_5_3
#print axioms BurcroffAntipower.exact_3_4_bin
#print axioms BurcroffAntipower.off_diagonal_3_4_refutes_conj

-- Alphabet-free CNF encoding, RUP proof-checker soundness, and k=5 / (6,5) bridges (SATCert.lean: 28 decls)
#print axioms BurcroffAntipower.Lit.negate_negate
#print axioms BurcroffAntipower.evalLit_negate
#print axioms BurcroffAntipower.evalLit_mapVar
#print axioms BurcroffAntipower.satisfies_mapCNF_of_comp
#print axioms BurcroffAntipower.unsat_mapCNF_iff
#print axioms BurcroffAntipower.classifyClause_ne_conflict
#print axioms BurcroffAntipower.classifyClause_unit_sound
#print axioms BurcroffAntipower.rupPassGo_sound
#print axioms BurcroffAntipower.rupLoop_sound
#print axioms BurcroffAntipower.isRUP_sound
#print axioms BurcroffAntipower.checkRUPProof_sound
#print axioms BurcroffAntipower.wordEval_eq_true_iff
#print axioms BurcroffAntipower.word_satisfies_burcroffCNF
#print axioms BurcroffAntipower.not_existsAvoidingAny_of_unsat
#print axioms BurcroffAntipower.existsAvoidingAny_of_sat
#print axioms BurcroffAntipower.existsAvoidingAny_iff_sat_burcroffCNF
#print axioms BurcroffAntipower.not_existsAvoidingAny_iff_unsat_burcroffCNF
#print axioms BurcroffAntipower.rup_check_2_2
#print axioms BurcroffAntipower.not_existsAvoidingAny_2_2_via_rup
#print axioms BurcroffAntipower.rup_check_4_2_3
#print axioms BurcroffAntipower.not_existsAvoidingAny_2_3_via_rup
#print axioms BurcroffAntipower.burcroff_k5_exact_of_unsat
#print axioms BurcroffAntipower.burcroff_k5_exact
#print axioms BurcroffAntipower.burcroff_k5_burcroffN
#print axioms BurcroffAntipower.burcroff_6_5_exact_of_unsat
#print axioms BurcroffAntipower.burcroff_k4_exact_of_rup
#print axioms BurcroffAntipower.burcroff_3_4_ge3_exact_of_rup
#print axioms BurcroffAntipower.burcroff_3_5_ge3_exact_of_rup

-- Companion paper statements and unconditional lower bounds (PaperStatements.lean: 10 decls)
#print axioms BurcroffAntipower.witness_6_6_P
#print axioms BurcroffAntipower.lt_of_isExactThreshold_of_existsAvoiding
#print axioms BurcroffAntipower.burcroffN_eq_zero_of_forall_existsAvoiding
#print axioms BurcroffAntipower.lower_bounds_6_6_3_4
#print axioms BurcroffAntipower.cor_lower_unconditional
#print axioms BurcroffAntipower.off_diagonal_3_4_burcroffN_lt
#print axioms BurcroffAntipower.sanity_aababaab_avoids
#print axioms BurcroffAntipower.sanity_aaa_power
#print axioms BurcroffAntipower.sanity_abc_antipower
#print axioms BurcroffAntipower.sanity_aababaaba_fails

-- Non-vacuity witnesses and affirmative/negative definition tests (Sanity.lean: 55 decls)
#print axioms BurcroffAntipower.witness_5_5_bin_nonvacuous
#print axioms BurcroffAntipower.exists_not_existsAvoidingAny_nonvacuous
#print axioms BurcroffAntipower.burcroff_threshold_sandwich_from_nonvacuous
#print axioms BurcroffAntipower.existsAvoiding_iff_rgf_nonvacuous
#print axioms BurcroffAntipower.existsAvoidingAny_iff_rgf_nonvacuous
#print axioms BurcroffAntipower.not_existsAvoidingAny_iff_unsat_burcroffCNF_nonvacuous
#print axioms BurcroffAntipower.isExactThreshold_one_nonvacuous
#print axioms BurcroffAntipower.sanity_block_pos
#print axioms BurcroffAntipower.sanity_block_neg
#print axioms BurcroffAntipower.sanity_hasPower_pos
#print axioms BurcroffAntipower.sanity_hasPower_neg
#print axioms BurcroffAntipower.sanity_hasAntipower_pos
#print axioms BurcroffAntipower.sanity_hasAntipower_neg
#print axioms BurcroffAntipower.sanity_avoids_pos
#print axioms BurcroffAntipower.sanity_avoids_neg
#print axioms BurcroffAntipower.sanity_existsAvoiding_pos
#print axioms BurcroffAntipower.sanity_existsAvoiding_neg
#print axioms BurcroffAntipower.sanity_existsAvoidingAny_pos
#print axioms BurcroffAntipower.sanity_existsAvoidingAny_neg
#print axioms BurcroffAntipower.sanity_isExactThreshold_pos
#print axioms BurcroffAntipower.sanity_isExactThreshold_neg
#print axioms BurcroffAntipower.sanity_isExactThresholdAny_pos
#print axioms BurcroffAntipower.sanity_isExactThresholdAny_neg
#print axioms BurcroffAntipower.sanity_burcroffN_pos
#print axioms BurcroffAntipower.sanity_burcroffN_neg
#print axioms BurcroffAntipower.sanity_burcroffNAny_pos
#print axioms BurcroffAntipower.sanity_burcroffNAny_neg
#print axioms BurcroffAntipower.sanity_isRGF_pos
#print axioms BurcroffAntipower.sanity_isRGF_neg
#print axioms BurcroffAntipower.sanity_wordOfList_pos
#print axioms BurcroffAntipower.sanity_wordOfList_neg
#print axioms BurcroffAntipower.sanity_wit_6_6_bin_91_pos
#print axioms BurcroffAntipower.sanity_wit_6_6_bin_91_neg
#print axioms BurcroffAntipower.sanity_lit_pos
#print axioms BurcroffAntipower.sanity_lit_neg
#print axioms BurcroffAntipower.sanity_cnf_pos
#print axioms BurcroffAntipower.sanity_cnf_neg
#print axioms BurcroffAntipower.sanity_eval_pos
#print axioms BurcroffAntipower.sanity_eval_neg
#print axioms BurcroffAntipower.sanity_evalLit_pos
#print axioms BurcroffAntipower.sanity_evalLit_neg
#print axioms BurcroffAntipower.sanity_satisfiesClause_pos
#print axioms BurcroffAntipower.sanity_satisfiesClause_neg
#print axioms BurcroffAntipower.sanity_satisfies_pos
#print axioms BurcroffAntipower.sanity_satisfies_neg
#print axioms BurcroffAntipower.sanity_unsat_pos
#print axioms BurcroffAntipower.sanity_unsat_neg
#print axioms BurcroffAntipower.sanity_burcroffVar_pos
#print axioms BurcroffAntipower.sanity_burcroffVar_neg
#print axioms BurcroffAntipower.sanity_transClauses_pos
#print axioms BurcroffAntipower.sanity_transClauses_neg
#print axioms BurcroffAntipower.sanity_powerClauses_pos
#print axioms BurcroffAntipower.sanity_powerClauses_neg
#print axioms BurcroffAntipower.sanity_antipowerClausesAt_pos
#print axioms BurcroffAntipower.sanity_antipowerClausesAt_neg
#print axioms BurcroffAntipower.sanity_antipowerClauses_pos
#print axioms BurcroffAntipower.sanity_antipowerClauses_neg
#print axioms BurcroffAntipower.sanity_burcroffCNF_pos
#print axioms BurcroffAntipower.sanity_burcroffCNF_neg
