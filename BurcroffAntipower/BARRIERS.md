# Claims Outside the Pure Lean 4 Kernel, with Their Barriers

All 19 compared theorems are proved in `Solution.lean` and its imported `BurcroffAntipower`
library modules in Lean 4 + Mathlib with zero `sorry`, zero `native_decide`, and standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) only (`Challenge.lean` intentionally
contains 19 `sorry` specification placeholders targeting the Palomar Comparator interface;
the bundled receipt records a local kernel build and local specification-comparison check,
while independent mechanical verification in the Palomar submission pipeline is pending
submission). Eighteen of the 19 compared theorems are 100% unconditional in
the pure Lean 4 kernel. One compared theorem (`burcroff_k5_exact_of_unsat`) takes one explicit
SAT unsatisfiability hypothesis, and two companion exhaustive-search upper bounds/uniqueness
claims have their lower bounds proved in Lean 4 while their upper bounds remain outside the
kernel due to compute scale.

## 1. Theorem 2 (`thm_k5`): Conditional Premise `Unsat (burcroffCNF 55 5 5)`

- **Lean theorem:** `BurcroffAntipower.burcroff_k5_exact_of_unsat`
- **Explicit hypothesis:** `h_unsat_55 : Unsat (burcroffCNF 55 5 5)` (unproved hypothesis within
  this standalone Lean package, registered as `external_compute_scale` on
  `BurcroffAntipower.Unsat`).
- **What IS proved unconditionally in the Lean 4 kernel:**
  - Exact equisatisfiability in both directions (`not_existsAvoidingAny_iff_unsat_burcroffCNF`):
    for all `k >= 1` and `r >= 1`, no word of length `n` over any alphabet avoids `(k, r)` iff
    `burcroffCNF n k r` is unsatisfiable (eliminating any over-constrained CNF bug).
  - Unconditional length-54 binary witness (`witness_5_5_bin`) and length-54 ternary witness
    (`witness_5_5_tern`), plus the alphabet-threshold sandwich (`burcroff_threshold_sandwich_from`).
  - Soundness of the pure-Lean RUP proof checker (`checkRUPProof_sound`) and injective variable
    renaming (`unsat_mapCNF_iff`), exercised end-to-end in the kernel on `(2, 2)` and `(2, 3)`.
- **Barrier class:** `external_compute_scale`.
- **Irreducible compute scale:** `burcroffCNF 55 5 5` has `4,345` variables and `90,937`
  clauses. Replaying a `240,400`-lemma core LRAT/RUP refutation over `90,937` clauses (or
  traversing the `146,833,637`-node equivalent alphabet-free restricted growth string search
  tree) inside the pure Lean 4 kernel without `native_decide` exceeds pure-kernel reduction
  scale by several orders of magnitude.
- **Reported external computation (outside this standalone Lean package):** Separately from
  this Lean repository, the companion paper (Section 4.1) and companion verification archive
  at `https://mathdiscoveries.org/results/burcroff-antipower-conjecture` report an external
  SAT refutation of `burcroffCNF 55 5 5`. In that companion workflow, Lean's own `#eval`
  symbolic dump of `burcroffCNF 55 5 5` (SHA-256
  `32141a443cdb78a48a6233cf45e84e2d972c65062be29182f52224eec264022a`) is checked byte-for-byte
  against a Python clause mirror before injective first-appearance DIMACS variable numbering
  (corresponding to `unsat_mapCNF_iff`), yielding the checked DIMACS CNF (SHA-256
  `aa8ad815cb51301153689504a77dc0ce4c6caea436bee806ef63a2315ac62c16`). CaDiCaL 3.1.0 is
  reported to produce a DRAT proof with `440,961` added clauses (SHA-256
  `631e29df70c9712ccc5e807dcc7106dfbb0abb4cb10ef5e28f50b13858134e41`, `93,145,694` bytes);
  DRAT-trim is reported to verify it in `203.9 s` (`s VERIFIED`, `0` RAT lemmas) and emit a
  core LRAT proof with `240,400` added clauses (SHA-256
  `9156deab108c228c9bbddb62094b9e2558b11113e393051894d0052fee48f2b0`, `120,614,358` bytes),
  checked by `lrat-check` in `18.98 s` (`c VERIFIED`). The companion archive also reports an
  equivalent alphabet-free restricted growth string search in parallel C (`146,833,637`
  nonempty nodes, `32.4 s`). Neither the DIMACS/DRAT/LRAT files nor the companion replay
  scripts are shipped or checked in this standalone Lean repository (the DIMACS CNF, replay
  scripts, and verification receipts are bundled in the companion archive, from which the
  DRAT/LRAT proofs are regenerable), so within this package `burcroff_k5_exact_of_unsat`
  remains strictly conditional on `Unsat (burcroffCNF 55 5 5)`.

## 2. Theorem 4 (`thm_k6`): Binary Exhaustive Upper Bound `N_2(6, 6) <= 92` and Uniqueness of `P`

- **What IS proved unconditionally in the Lean 4 kernel:**
  - `witness_6_6_P`: the binary palindrome `P = (abbb)^5(abb)^2((abbb)^4(abb)^2)^2(abbb)^5 a`
    has length `91`, uses only letters `0` and `1`, equals its reversal, and avoids `(6, 6)`.
  - `cor_lower_unconditional`: `92 <= burcroffN alpha 6 6` for every `alpha >= 2` and
    `92 <= burcroffNAny 6 6` (combining `witness_6_6_P` with the kernel-proved existence
    theorem `exists_not_existsAvoidingAny`).
  - `existsAvoiding_iff_rgf`: exact reduction of binary `(6, 6)`-avoidance to binary
    restricted growth strings.
- **What remains outside Lean:** `¬ ExistsAvoiding 2 92 6 6` (`N_2(6, 6) <= 92`) and that
  `P` is the unique binary avoiding word of length `91` up to swapping the two letters.
- **Barrier class:** `external_compute_scale`.
- **Irreducible compute scale:** the exhaustive binary restricted growth string search tree
  up to length `92` contains `960,927,037` nonempty nodes (`677.6 s` in parallel C); a direct
  SAT encoding at length `92` has `14,495` variables and `82,451` clauses and did not produce
  a compact certificate. Almost one billion search nodes is far beyond pure-kernel Lean 4
  reduction without `native_decide`.

## 3. Proposition 15 (`prop_k65`): Alphabet-Free Upper Bound `N_alpha(6, 5) <= 56` and Uniqueness

- **What IS proved unconditionally in the Lean 4 kernel:**
  - `witness_6_5_lower`: three pairwise distinct binary canonical restricted growth
    strings of length `55` avoiding `(6, 5)`, giving `ExistsAvoiding alpha 55 6 5` and
    `56 <= burcroffN alpha 6 5` for every `alpha >= 2`, plus `56 <= burcroffNAny 6 5`.
  - `burcroff_6_5_exact_of_unsat`: parameterized exact threshold bridge given
    `Unsat (burcroffCNF 56 6 5)`.
- **What remains outside Lean:** `¬ ExistsAvoidingAny 56 6 5` (`N_alpha(6, 5) <= 56` for
  `alpha >= 2`) and
  that the three binary words are the only `(6, 5)`-avoiding words of length `55` up to letter
  renaming.
- **Barrier class:** `external_compute_scale`.
- **Irreducible compute scale:** the alphabet-free restricted growth string search tree for
  `(6, 5)` up to length `56` contains `716,759,060` nonempty nodes (`228.3 s` in parallel C),
  far beyond pure-kernel Lean 4 evaluation.

## Formerly Outside Lean, Now Proved Unconditionally in Pure-Kernel Lean 4

- **Corollary 17 (`cor_lower`) & Fici–Restivo–Silva–Zamboni Finite Existence Theorem:**
  previously relied on citing Theorem 14 of Fici, Restivo, Silva, and Zamboni (JCTA 2018 /
  arXiv:1606.02868) outside Lean to exclude the `sInf ∅ = 0` edge case for `burcroffN`. This
  package now proves `exists_not_existsAvoidingAny` unconditionally in pure-kernel Lean 4 for
  every `k >= 2, r >= 2` via pigeonhole over block-length collisions, upgrading
  `cor_lower_unconditional` (`92 <= burcroffN alpha 6 6` for `alpha >= 2`,
  `21 <= burcroffN alpha 3 4` for `alpha >= 3`) and `off_diagonal_3_4_burcroffN_lt`
  (`burcroffN 2 3 4 = 19 < 21 <= burcroffN alpha 3 4`) to 100% pure-kernel Lean 4.
- **Proposition 15 lower bound (`witness_6_5_lower`):** previously had no Lean coverage; all
  three binary length-55 canonical RGF witnesses and `56 <= burcroffN alpha 6 5` are now
  proved unconditionally in pure-kernel Lean 4.
