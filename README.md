# Burcroff (2018) Antipower Conjecture at k = 5, Off-Diagonal Alphabet Separations, and k = 6 Lower Bound

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/burcroff-antipower-conjecture
- **Repository:** https://github.com/mathdiscoveries/burcroff-antipower-conjecture
- **License:** Apache-2.0

## Scope and Trust Boundary

This package proves 19 compared theorems in Lean 4 + Mathlib (`zero sorry`, `zero native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):

- **3 of 5 main results** proved unconditionally in pure-kernel Lean 4 (`witness_6_6_P`, `off_diagonal_2_4_refutes_conj`, `off_diagonal_3_4_refutes_conj`, plus the strengthened strict numerical separation `off_diagonal_3_4_burcroffN_lt`).
- **1 of 5 main results** (`burcroff_k5_exact_of_unsat`, settling `N_alpha(5, 5) = 55` for all `alpha >= 2`) proved in Lean 4 given the single explicit hypothesis `Unsat (burcroffCNF 55 5 5)`, discharged externally by a verified DRAT/LRAT SAT certificate (documented in `BurcroffAntipower/BARRIERS.md`).
- **1 of 5 main results** (`N_2(6, 6) = 92` and uniqueness of `P`) has its length-91 palindrome lower bound proved unconditionally in pure-kernel Lean 4 (`witness_6_6_P`, `cor_lower_unconditional`), while its binary exhaustive upper bound and uniqueness (960,927,037 binary RGF nodes) remain outside Lean due to compute scale.
- **Unconditional finite existence and lower bounds:** proves Fici, Restivo, Silva, and Zamboni's arbitrary-alphabet existence theorem (`exists_not_existsAvoidingAny`) inside the Lean 4 kernel, yielding unconditional lower bounds `92 <= burcroffN alpha 6 6`, `21 <= burcroffN alpha 3 4`, and `56 <= burcroffN alpha 6 5` (together with three pairwise distinct binary length-55 avoiding words in `witness_6_5_lower`).

## Build and Check

```bash
lake build
```

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
