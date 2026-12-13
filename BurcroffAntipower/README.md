# `BurcroffAntipower` — Lean 4 Formalization

Lean 4 + Mathlib formalization (`v4.35.0`) of **Burcroff's Conjecture 33 / Conjecture 7.1 at `k = 5`** (`N_α(5, 5) = 55` for every alphabet size `α ≥ 2`, given the externally DRAT/LRAT-certified unsatisfiability of `burcroffCNF 55 5 5`), **unconditional off-diagonal alphabet separations** (`N_2(2, 4) = 4 < 16 = N_α(2, 4)` and `N_2(3, 4) = 19 < 21 ≤ N_α(3, 4)` for all `α ≥ 3`), **Fici–Restivo–Silva–Zamboni's finite existence theorem**, and **unconditional lower bounds at `(6, 6)` and `(6, 5)`**. Built with **zero `sorry`**, **zero `native_decide`**, and **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Module Structure

| File | Purpose |
|---|---|
| `BurcroffAntipower.lean` | Library root importing all six modules |
| `BurcroffAntipower/Defs.lean` | Faithful definitions (`block`, `HasPower`, `HasAntipower`, `Avoids`, `ExistsAvoiding`, `ExistsAvoidingAny`, `IsExactThreshold`, `IsExactThresholdAny`, `burcroffN`, `burcroffNAny`), prefix/subword closure, alphabet monotonicity, `N_1(k, r) = k`, equivalence-relation reduction, canonical RGF reduction, master sandwich corollaries, and the pure-kernel proof of Fici–Restivo–Silva–Zamboni's finite existence theorem (`exists_not_existsAvoidingAny`) |
| `BurcroffAntipower/Witnesses.lean` | Fast boolean avoidance checker `avoidsListBool`, exact biconditional soundness `avoidsListBool_eq_true_iff`, and kernel-verified lower-bound witnesses (diagonal `k = 2..6` up to length 91, off-diagonal witnesses, and three pairwise distinct binary length-55 avoiding words for `(6, 5)`) |
| `BurcroffAntipower/ExactSmall.lean` | Pure-kernel canonical RGF / bounded-alphabet DFS refuter `refuteFrom`, soundness proofs (`refuteAny_sound`, `refuteAlpha_sound`), unconditional exact small thresholds, and unconditional off-diagonal separations at `(2, 4)` and `(3, 4)` |
| `BurcroffAntipower/SATCert.lean` | Propositional CNF semantics, variable-renaming invariance, verified RUP proof checker (`checkRUPProof`, `checkRUPProof_sound`), exact alphabet-free CNF encoding `burcroffCNF n k r` with both directions of equisatisfiability, kernel-exercised RUP proofs on `(2, 2)` and `(2, 3)`, and the parameterized `k = 5` and `(6, 5)` threshold bridges |
| `BurcroffAntipower/PaperStatements.lean` | Companion paper statement wrappers (`witness_6_6_P`, `lower_bounds_6_6_3_4`, `cor_lower_unconditional`, `off_diagonal_3_4_burcroffN_lt`) and closed Boolean sanity examples |
| `BurcroffAntipower/Sanity.lean` | Hypothesis-satisfiability witnesses and affirmative/negative definition tests covering every public symbol in `Challenge.lean` |
| `BurcroffAntipower/Verify.lean` | `#print axioms` audit over every public theorem and lemma in the library |
| `BurcroffAntipower/BARRIERS.md` | Explicit accounting of the three `external_compute_scale` steps outside the pure Lean 4 kernel |

## Compared Theorem Mapping (`Challenge.lean` / `comparator.json`)

| Claim / Result | Lean Declaration | Status |
|---|---|---|
| Theorem 2 (`k = 5`): `N_α(5, 5) = 55` (`α ≥ 2`) and alphabet-free threshold `55` | `BurcroffAntipower.burcroff_k5_exact_of_unsat` | Lean 4 given external DRAT/LRAT certificate `Unsat (burcroffCNF 55 5 5)` |
| Theorem 2 lower bound: length-54 binary witness avoiding `(5, 5)` | `BurcroffAntipower.witness_5_5_bin` | Unconditional pure-kernel Lean 4 |
| Proposition 3: length-91 binary palindrome `P` avoids `(6, 6)` | `BurcroffAntipower.witness_6_6_P` | Unconditional pure-kernel Lean 4 |
| Theorem 5: `N_2(2, 4) = 4 < 16 = N_α(2, 4)` (`α ≥ 3`) | `BurcroffAntipower.off_diagonal_2_4_refutes_conj` | Unconditional pure-kernel Lean 4 |
| Theorem 6: `N_2(3, 4) = 19`, length-20 avoider (`α ≥ 3`), `N_α(3, 4) ≠ 19` | `BurcroffAntipower.off_diagonal_3_4_refutes_conj` | Unconditional pure-kernel Lean 4 |
| Strict `burcroffN` separation at `(3, 4)`: `19 < 21 ≤ N_α(3, 4)` (`α ≥ 3`) | `BurcroffAntipower.off_diagonal_3_4_burcroffN_lt` | Unconditional pure-kernel Lean 4 |
| Finite existence theorem for all `k ≥ 2, r ≥ 2` over arbitrary alphabets | `BurcroffAntipower.exists_not_existsAvoidingAny` | Unconditional pure-kernel Lean 4 |
| Corollary 17 (unconditional): `N_α(6, 6) ≥ 92` (`α ≥ 2`) and `N_α(3, 4) ≥ 21` (`α ≥ 3`) | `BurcroffAntipower.cor_lower_unconditional` | Unconditional pure-kernel Lean 4 |
| Lemma 11: alphabet-threshold sandwich | `BurcroffAntipower.burcroff_threshold_sandwich_from` | Unconditional pure-kernel Lean 4 |
| Lemma 12: bounded- and arbitrary-alphabet RGF reductions | `BurcroffAntipower.existsAvoiding_iff_rgf`, `existsAvoidingAny_iff_rgf` | Unconditional pure-kernel Lean 4 |
| Lemma 13: exact CNF equisatisfiability (`k, r ≥ 1`) | `BurcroffAntipower.not_existsAvoidingAny_iff_unsat_burcroffCNF` | Unconditional pure-kernel Lean 4 |
| Unary base case `N_1(k, r) = k` (`k ≥ 1, r ≥ 2`) | `BurcroffAntipower.isExactThreshold_one` | Unconditional pure-kernel Lean 4 |
| Exact small thresholds `(2, 2) = 2`, `(3, 3) = 9`, `(2, 3) = 4`, `(4, 3) = 12`, `(5, 3) = 12` | `exact_2_2`, `exact_3_3`, `exact_2_3`, `exact_4_3`, `exact_5_3` | Unconditional pure-kernel Lean 4 |
| Proposition 15 lower bound: 3 binary length-55 RGFs & `N_α(6, 5) ≥ 56` | `BurcroffAntipower.witness_6_5_lower` | Unconditional pure-kernel Lean 4 |

See `BurcroffAntipower/BARRIERS.md` for the full trust-boundary accounting of the three `external_compute_scale` steps outside the kernel.
