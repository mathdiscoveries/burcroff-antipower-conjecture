# Burcroff (2018) Antipower Conjecture at k = 5, Off-Diagonal Alphabet Separations, and k = 6 Lower Bound

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/burcroff-antipower-conjecture
- **Repository:** https://github.com/mathdiscoveries/burcroff-antipower-conjecture
- **License:** Apache-2.0

## Scope and Trust Boundary

This package proves 19 compared theorems in `Solution.lean` and the imported `BurcroffAntipower` library in Lean 4 + Mathlib (`zero sorry` in `Solution.lean` and library modules, `zero native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only; `Challenge.lean` intentionally holds 19 `sorry` specification placeholders per the Palomar Comparator interface):

- **3 of 5 main results** proved unconditionally in pure-kernel Lean 4 (`witness_6_6_P`, `off_diagonal_2_4_refutes_conj`, `off_diagonal_3_4_refutes_conj`, plus the strengthened strict numerical separation `off_diagonal_3_4_burcroffN_lt`).
- **1 of 5 main results** (`burcroff_k5_exact_of_unsat`, establishing `N_alpha(5, 5) = 55` for all `alpha >= 2`) proved in Lean 4 **conditionally** on the single explicit unproved hypothesis `Unsat (burcroffCNF 55 5 5)`; the companion paper (Section 4.1) and companion verification archive (`https://mathdiscoveries.org/results/burcroff-antipower-conjecture`) separately report an external CaDiCaL / DRAT-trim / `lrat-check` refutation of that CNF, which is not pinned in this repository and is not verified inside this standalone Lean package (see `BurcroffAntipower/BARRIERS.md`).
- **1 of 5 main results** (`N_2(6, 6) = 92` and uniqueness of `P`) has its length-91 palindrome lower bound proved unconditionally in pure-kernel Lean 4 (`witness_6_6_P`, `cor_lower_unconditional`), while its binary exhaustive upper bound and uniqueness (960,927,037 binary RGF nodes) remain outside Lean due to compute scale.
- **Unconditional finite existence and lower bounds:** proves Fici, Restivo, Silva, and Zamboni's arbitrary-alphabet existence theorem (`exists_not_existsAvoidingAny`, for `k, r >= 2`) inside the Lean 4 kernel, yielding unconditional lower bounds `92 <= burcroffN alpha 6 6` (`alpha >= 2`), `21 <= burcroffN alpha 3 4` (`alpha >= 3`), and `56 <= burcroffN alpha 6 5` (`alpha >= 2`), together with the corresponding alphabet-free bounds on `burcroffNAny` and three pairwise distinct binary length-55 avoiding words in `witness_6_5_lower`.

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Amanda Burcroff**, *"(k, lambda)-Anti-Powers and Other Patterns in Words"* ([arXiv:1807.07945](https://arxiv.org/abs/1807.07945), [doi:10.37236/8032](https://doi.org/10.37236/8032)) — Poses Conjecture 33 (arXiv Conjecture 7.1) that N_alpha(k, k) is independent of alpha >= 2, and establishes the cases k = 3 and k = 4.
- **Gabriele Fici, Antonio Restivo, Manuel Silva, Luca Q. Zamboni**, *"Anti-powers in infinite words"* ([arXiv:1606.02868](https://arxiv.org/abs/1606.02868), [doi:10.1016/j.jcta.2018.02.009](https://doi.org/10.1016/j.jcta.2018.02.009)) — Introduces antipowers and proves Theorem 14 (finite existence of N(k, r) for k, r >= 2 over any alphabet) and small binary values (2, 2), (2, 3), (3, 3), (4, 3); independently proved in Lean via exists_not_existsAvoidingAny and exact_*.
- **Lukas Fleischer, Samin Riasat, Jeffrey Shallit**, *"New Bounds on Antipowers in Words"* ([arXiv:1912.08147](https://arxiv.org/abs/1912.08147)) — Studies orderly words (restricted growth strings) and records binary thresholds N_2(2, 4) = 4 and N_2(3, 4) = 19.
- **Samin Riasat**, *"Powers and Anti-Powers in Binary Words"* ([http://hdl.handle.net/10012/14974](http://hdl.handle.net/10012/14974)) — Records binary values N_2(2, 4) = 4, N_2(3, 4) = 19, N_2(5, 5) = 55, and N_2(6, 5) = 56.
- **Jeffrey Shallit**, *"Sequence A274543"* ([OEIS A274543](https://oeis.org/A274543)) — Records binary diagonal values 1, 2, 9, 24, 55 for k <= 5 and the length-8 word aababaab.
- **Luís Cruz-Filipe, Marijn J. H. Heule, Warren A. Hunt Jr., Matt Kaufmann, Peter Schneider-Kamp**, *"Efficient Certified RAT Verification"* ([arXiv:1612.02353](https://arxiv.org/abs/1612.02353), [doi:10.1007/978-3-319-63046-5_14](https://doi.org/10.1007/978-3-319-63046-5_14)) — CADE 26, LNCS 10395 (2017), 220–236. Cited for tool provenance: introduces the LRAT proof format and checker used in the external SAT refutation of `burcroffCNF(55, 5, 5)` reported in the companion paper.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review will be performed through the Palomar submission pipeline upon submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
