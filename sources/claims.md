# Claims Ledger (`burcroff-antipower-conjecture`)

Informal mathematical claims for the `BurcroffAntipower` Lean 4 formalization and companion manuscript.

## Notation

- A **word of length `n`** over an alphabet `A` is a map `w : {0, ..., n - 1} → A` (`Fin n → A`).
- For start `i`, block length `m ≥ 1`, and count `t` with `i + t * m ≤ n`, the `j`-th block (`0 ≤ j < t`) is the length-`m` factor `p ↦ w(i + j * m + p)`.
- `w` has a **`k`-power** if some `i` and `m ≥ 1` with `i + k * m ≤ n` make all `k` consecutive blocks equal; `w` has an **`r`-antipower** if some `i` and `m ≥ 1` with `i + r * m ≤ n` make all `r` consecutive blocks pairwise distinct. `w` **avoids `(k, r)`** if it contains neither.
- `ExistsAvoiding α n k r` means some word of length `n` over `{0, ..., α - 1}` avoids `(k, r)`; `ExistsAvoidingAny n k r` means some word of length `n` over some alphabet avoids `(k, r)`.
- `M ≥ 1` is the **exact threshold** `N_α(k, r) = M` (`IsExactThreshold α k r M`) when an `α`-ary avoiding word of length `M - 1` exists and no `α`-ary avoiding word of length `M` exists; the **alphabet-free threshold** (`IsExactThresholdAny k r M`) replaces `ExistsAvoiding α` by `ExistsAvoidingAny`.
- `burcroffN α k r` (resp. `burcroffNAny k r`) is the least `n ∈ ℕ` with `¬ ExistsAvoiding α n k r` (resp. `¬ ExistsAvoidingAny n k r`), i.e., `sInf` over `ℕ` (equal to `0` if the set were empty).
- A **restricted growth string** (`IsRGF f`) is a map `f : Fin n → ℕ` such that every `c < f i` already occurs as `f j` for some `j < i`.
- `burcroffCNF n k r` is the alphabet-free CNF formula over equality variables `eq p q` (`0 ≤ p < q < n`) and Tseitin block-equality variables `beq s m a b` (`a < b < r`) combining transitivity clauses, no-`k`-power clauses, and no-`r`-antipower clauses.
- `P = (abbb)^5 (abb)^2 ((abbb)^4 (abb)^2)^2 (abbb)^5 a` is the length-91 binary word encoded over `{0, 1}` (with `a = 0, b = 1`) as `wit_6_6_bin_91`.

## Main Claims (5)

**thm_k5 (Theorem 2: The case k = 5, given Unsat of burcroffCNF(55, 5, 5)).** Given that `burcroffCNF(55, 5, 5)` is unsatisfiable, for every alphabet size `α ≥ 2`, `N_α(5, 5) = 55` (some word of length 54 over `α` letters avoids `(5, 5)` and none of length 55 does), and the alphabet-free threshold is also 55.

**thm_k5_lower (Theorem 2 unconditional lower bound).** For every alphabet size `α ≥ 2`, there exists a word of length 54 over an `α`-letter alphabet avoiding `(5, 5)`.

**prop_k6_witness (Proposition 3: Record binary palindrome at k = 6).** The binary word `P = (abbb)^5 (abb)^2 ((abbb)^4 (abb)^2)^2 (abbb)^5 a` (`wit_6_6_bin_91`, with `a = 0, b = 1`) has length 91, uses only letters `< 2`, equals its reversal, and has no 6-power and no 6-antipower; hence for every `α ≥ 2`, some word of length 91 over `α` letters avoids `(6, 6)`.

**thm_k6 (Theorem 4: Binary threshold at k = 6, external compute).** `N_2(6, 6) = 92`, and up to swapping the two letters `P` is the only binary word of length 91 avoiding `(6, 6)`. (The length-91 lower bound `P` and `92 ≤ N_α(6, 6)` are proved unconditionally in Lean 4; the binary upper bound `¬ ExistsAvoiding 2 92 6 6` and uniqueness of `P` rest on an external 960,927,037-node binary RGF search.)

**thm_sep24 (Theorem 5: Off-diagonal alphabet separation at (2, 4)).** `N_2(2, 4) = 4`, and `N_α(2, 4) = 16` for every `α ≥ 3`; in particular `burcroffN 2 2 4 < burcroffN α 2 4` for every `α ≥ 3`.

**thm_sep34 (Theorem 6: Off-diagonal alphabet separation at (3, 4)).** `N_2(3, 4) = 19`; for every `α ≥ 3`, some word of length 20 over `α` letters avoids `(3, 4)`, and so `N_α(3, 4) ≠ 19` (i.e., `¬ IsExactThreshold α 3 4 19`).

## Supporting and Upgraded Pure-Kernel Claims

**thm_sep34_strict (Unconditional strict burcroffN separation at (3, 4)).** `burcroffN 2 3 4 = 19`, `21 ≤ burcroffN α 3 4` for every `α ≥ 3`, and hence `burcroffN 2 3 4 < burcroffN α 3 4` for every `α ≥ 3`.

**thm_finite_existence (Fici–Restivo–Silva–Zamboni finite existence theorem).** For all `k ≥ 2` and `r ≥ 2`, there exists a natural number `N` such that no word of length `N` over any alphabet avoids `(k, r)`.

**cor_lower (Corollary 17: Unconditional lower bounds for larger alphabets).** For every `α ≥ 2`, `92 ≤ burcroffN α 6 6` (and `92 ≤ burcroffNAny 6 6`), and for every `α ≥ 3`, `21 ≤ burcroffN α 3 4` (and `21 ≤ burcroffNAny 3 4`).

**lem_sandwich (Lemma 11: Alphabet-threshold sandwich).** For all natural numbers `α₀, k, r` and `M ≥ 1`, if some word of length `M - 1` over `α₀` letters avoids `(k, r)` and no word of length `M` over any alphabet avoids `(k, r)`, then `N_α(k, r) = M` for every `α ≥ α₀` and the alphabet-free threshold is also `M`.

**lem_rgf (Lemma 12: Bounded-alphabet reduction to restricted growth strings).** For all `α, n, k, r`, a word of length `n` over `α` letters avoiding `(k, r)` exists if and only if a restricted growth string of length `n` with all values strictly below `α` avoids `(k, r)`.

**lem_rgf_any (Lemma 12: Alphabet-free reduction to restricted growth strings).** For all `n, k, r`, a word of length `n` over some alphabet avoiding `(k, r)` exists if and only if a restricted growth string of length `n` avoids `(k, r)`.

**lem_cnf (Lemma 13: Exact CNF equisatisfiability).** For `k ≥ 1`, `r ≥ 1`, and every `n`, no word of length `n` over any alphabet avoids `(k, r)` if and only if `burcroffCNF n k r` is unsatisfiable.

**prop_unary (Unary alphabet base case).** For all `k ≥ 1` and `r ≥ 2`, `N_1(k, r) = k`.

**prop_k2 (Exact threshold at (2, 2)).** For every `α ≥ 2`, `N_α(2, 2) = 2`, and the alphabet-free threshold is also 2.

**prop_k3 (Proposition 14: Burcroff's case k = 3).** For every `α ≥ 2`, `N_α(3, 3) = 9`, and the alphabet-free threshold is also 9.

**prop_23 (Exact threshold at (2, 3)).** For every `α ≥ 2`, `N_α(2, 3) = 4`, and the alphabet-free threshold is also 4.

**prop_43 (Exact threshold at (4, 3)).** For every `α ≥ 2`, `N_α(4, 3) = 12`, and the alphabet-free threshold is also 12.

**prop_53 (Exact threshold at (5, 3)).** For every `α ≥ 2`, `N_α(5, 3) = 12`, and the alphabet-free threshold is also 12.

**prop_k65_lower (Proposition 15 unconditional lower bound and 3 binary witnesses).** There exist three pairwise distinct binary canonical restricted growth strings of length 55 avoiding `(6, 5)`; hence for every `α ≥ 2`, `ExistsAvoiding α 55 6 5` and `56 ≤ burcroffN α 6 5`, and `56 ≤ burcroffNAny 6 5`.

**prop_k65_upper (Proposition 15 upper bound and uniqueness, external compute).** For every `α ≥ 2`, `N_α(6, 5) = 56`, and up to letter renaming there are exactly 3 words of length 55 over any alphabet avoiding `(6, 5)`, all binary. (The 3 binary length-55 witnesses and `56 ≤ N_α(6, 5)` are proved unconditionally in Lean 4; the upper bound `¬ ExistsAvoidingAny 56 6 5` and uniqueness rest on an external 716,759,060-node RGF search.)

## Not Claimed

- `N_α(6, 6)` for `α ≥ 3` (in particular `N_3(6, 6) = 92` is NOT claimed as Lean-checked or certificate-backed here).
- Burcroff's Conjecture 33 for `k ≥ 7` or for `k = 6, α ≥ 3`.
- In-kernel verification of the 240,400-lemma LRAT proof of `Unsat (burcroffCNF 55 5 5)`, the 960,927,037-node binary `(6, 6)` search, or the 716,759,060-node `(6, 5)` search.
