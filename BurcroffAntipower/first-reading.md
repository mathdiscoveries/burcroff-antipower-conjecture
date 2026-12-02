# Blind first reading: `BurcroffAntipower` (module `Challenge`)

## 1. Packet identity and coverage

- Canonical SHA-256 of `fidelity-packet.json` (sorted keys, compact separators, `ensure_ascii=False`): `8e4369a409295744f8c44261438a07b94215a2ac61cd5a5c1876185ff2994d81` (recomputed; matches). Raw file SHA-256: `f7475d8df8468d1d2a01c6fe5a4e17116274ce61ff3d48cc28f2103d6b2fadeb`.
- Counts: 27 definitions/inductives, 19 theorem statements, 9 footgun entries. `backtranslation.json` covers exactly these 27 and 19 names (checked by script).
- Sources used: only the packet. No paper, ledger, proofs or doc comments were consulted. No `lean` or `lake` was run.

## 2. Definitions (27)

**Words and factors**

- `block w i m h j p` (with implicit `t` and `h : i + t*m ≤ n`, `j : Fin t`, `p : Fin m`) is `w (i + j*m + p)`. So `block w i m h j` is the j-th of t consecutive length-m blocks starting at position i. The equation `block.eq_1` restates this.
- `HasPower k w`: there are `i, m` with `i + k*m ≤ n`, `1 ≤ m`, and all k blocks are equal (as functions `Fin m → A`). So w contains a factor that is a k-th power with a non-empty root. Edge cases: `k = 0` is always true (vacuous over `Fin 0`, witnessed by `i = 0, m = 1`, since `0 ≤ n` holds even for `n = 0`). `k = 1` is true iff `n ≥ 1`. For `n = 0, k ≥ 1` it is false.
- `HasAntipower r w`: the same window shape with `1 ≤ m`, and the r blocks are pairwise distinct. Edge cases: `r = 0` is always true, `r = 1` iff `n ≥ 1`, and `n = 0, r ≥ 1` is false.
- `Avoids k r w := ¬HasPower k w ∧ ¬HasAntipower r w`. A is any type in universe `u_1`. `Avoids 0 r w` and `Avoids k 0 w` are always false. With `k = 1` or `r = 1`, only the empty word avoids. For `k, r ≥ 1` the empty word avoids.
- `ExistsAvoiding α n k r`: some `w : Fin n → Fin α` avoids. If `n = 0` this holds for every α (including `α = 0`) iff `k, r ≥ 1`. If `α = 0` and `n ≥ 1` it is false.
- `ExistsAvoidingAny n k r`: some `A : Type` (universe 0 only) and some `w : Fin n → A` avoid.
- `IsExactThreshold α k r M := 1 ≤ M ∧ ExistsAvoiding α (M-1) k r ∧ ¬ExistsAvoiding α M k r`. The guard `1 ≤ M` stops `M - 1` from truncating. The avoiding words are closed under taking factors, so having no avoider at M means having none at any length ≥ M. This definition is therefore equivalent to `burcroffN α k r = M`. That equivalence follows from the definitions; the packet does not state it as a theorem.
- `IsExactThresholdAny k r M`: the same as above, with `ExistsAvoidingAny`. It is equivalent to `burcroffNAny k r = M`.
- `burcroffN α k r := sInf {n | ¬ExistsAvoiding α n k r}`. `burcroffNAny k r := sInf {n | ¬ExistsAvoidingAny n k r}`. Junk value: `sInf ∅ = 0`. Other edge cases:
  - `k = 0` or `r = 0` gives 0, because every n is in the set.
  - `α = 0` with `k, r ≥ 1` gives 1.
  - `α = 1` with `k ≥ 1, r ≥ 2` gives k.
  - `k = 1` or `r = 1` (with the other ≥ 1) gives 1.
  - For `k, r ≥ 2` the set is non-empty by `exists_not_existsAvoidingAny`. That result transfers to `Fin α` because an avoider over `Fin α` is an avoider over a Type. So in this range the value is a genuine minimum.
- `IsRGF f` (`f : Fin n → ℕ`): every value below `f i` occurs at an earlier position. This is the restricted growth condition: `f 0 = 0`, each new value is one more than the previous maximum, and it is vacuous for `n = 0`.
- `wordOfList l : Fin l.length → ℕ` is `i ↦ l[i]` (equation `wordOfList.eq_1`).
- `wit_6_6_bin_91 : List ℕ`. Unwinding the nested `have y := … :: y` bindings gives this word (index 0 on the left):
  `0111011101110111011101101101110111011101110110110111011101110111011011011101110111011101110`
  It has 16 chunks of lengths 5,6,5,6,5,6,6,6,5,6,6,6,5,6,6,6, for 91 letters in total.

**SAT encoding**

- `Lit V` has the constructors `pos v` and `neg v`. `Clause V := List (Lit V)` is read as a disjunction; the empty clause is unsatisfiable. `CNF V := List (Clause V)` is read as a conjunction; the empty CNF is satisfiable. `Eval V := V → Bool`.
- `evalLit σ l` works through `Lit.casesOn`: `pos v ↦ σ v` and `neg v ↦ !σ v`. `SatisfiesClause σ c` means some literal in c evaluates to `true`. `Satisfies σ F` means every clause of F is satisfied. `Unsat F` means no σ satisfies F.
- `BurcroffVar : Type` has two constructors:
  - `eq p q`, read as "letter p equals letter q".
  - `beq s m a b`, a Tseitin variable for "in the window at s with block length m, block a equals block b".

  The type itself imposes no ordering or range constraints.
- `transClauses n`: for every `p < q < s < n`, three 3-clauses that make each pair of `eq` facts imply the third. Together they make `eq` on pairs `p<q` an equivalence relation, i.e. a set partition of the positions. The list is empty for `n < 3`.
- `powerClauses n k`: for `m = 1..⌊n/k⌋` and `s = 0..n-k*m`, the clause `⋁_{t<(k-1)m} ¬eq(s+t, s+t+m)`, meaning the window does not have period m. Edge cases:
  - `k = 0`: `n/0 = 0`, so there are no clauses.
  - `k = 1`: each clause is empty, so the CNF is unsatisfiable for `n ≥ 1`. This is consistent with `HasPower 1`.
  - `n - k*m` never truncates, because `m ≤ n/k`.
- `antipowerClausesAt r s m`: for each pair `a<b<r` and each `t<m`, the clause `¬beq(s,m,a,b) ∨ eq(s+am+t, s+bm+t)`, followed by one clause `⋁_{a<b<r} beq(s,m,a,b)`. Only the direction "beq implies equality" is encoded, which is enough for satisfiability. For `r ≤ 1` the disjunction is the empty clause.
- `antipowerClauses n r`: the clauses above for `m = 1..⌊n/r⌋` and `s = 0..n-r*m`. For `r = 0` there are no clauses. The subtraction never truncates.
- `burcroffCNF n k r := transClauses n ++ powerClauses n k ++ antipowerClauses n r`.

## 3. Theorems (19), read literally

1. `burcroff_k5_exact_of_unsat`. **CONDITIONAL.** It assumes `Unsat (burcroffCNF 55 5 5)` and concludes `IsExactThreshold α 5 5 55` for every `α ≥ 2`, together with `IsExactThresholdAny 5 5 55`. The UNSAT hypothesis is not proved in this packet, and no theorem in the packet discharges it. Without it, only the lower bound `burcroffN α 5 5 ≥ 55` is established (from `witness_5_5_bin`). By `not_existsAvoidingAny_iff_unsat_burcroffCNF`, the hypothesis is equivalent to "no word of length 55 over any alphabet avoids 5-powers and 5-antipowers".
2. `burcroff_threshold_sandwich_from`: for `1 ≤ M`, suppose some word of length M−1 over `Fin α₀` avoids, and no word of length M over any Type avoids. Then `IsExactThreshold α k r M` holds for all `α ≥ α₀`, and `IsExactThresholdAny k r M` holds. The hypothesis `1 ≤ M` neutralises the `M - 1` footgun.
3. `cor_lower_unconditional`: **lower bounds only**:
   - `92 ≤ burcroffN α 6 6` for `α ≥ 2`;
   - `92 ≤ burcroffNAny 6 6`;
   - `21 ≤ burcroffN α 3 4` for `α ≥ 3`;
   - `21 ≤ burcroffNAny 3 4`.

   A positive lower bound on an `sInf` also forces the set to be non-empty, so the junk value 0 cannot make these true vacuously.
4. `exact_2_2`, `exact_2_3`, `exact_3_3`, `exact_4_3`, `exact_5_3`: for every `α ≥ 2`, and also over any alphabet, the exact thresholds for `(k,r)` are:
   - (2,2): 2
   - (2,3): 4
   - (3,3): 9
   - (4,3): 12
   - (5,3): 12

   In words: a word of length M−1 avoids, and no word of length M over any alphabet does.
5. `existsAvoidingAny_iff_rgf`: `ExistsAvoidingAny n k r` holds iff some restricted growth function `f : Fin n → ℕ` avoids. There are no side conditions.
6. `existsAvoiding_iff_rgf`: `ExistsAvoiding α n k r` holds iff some restricted growth function with all values `< α` avoids.
7. `exists_not_existsAvoidingAny`: for `k, r ≥ 2`, there is some N with no avoider over any Type. This is existence only; no bound is given.
8. `isExactThreshold_one`: for `k ≥ 1, r ≥ 2`, `IsExactThreshold 1 k r k`. That is, the one-letter alphabet has threshold k.
9. `not_existsAvoidingAny_iff_unsat_burcroffCNF`: for `k, r ≥ 1`, "no length-n avoider over any Type" holds iff `Unsat (burcroffCNF n k r)`. This is the correctness of the SAT encoding. Nothing is claimed for k = 0 or r = 0.
10. `off_diagonal_2_4_refutes_conj`:
    - `IsExactThreshold 2 2 4 4`;
    - `IsExactThreshold α 2 4 16` for all `α ≥ 3`;
    - `burcroffN 2 2 4 < burcroffN α 2 4` for all `α ≥ 3`.

    **Flag:** the name refers to a conjecture that is not stated anywhere in the packet. Formally, the theorem only says that the (2,4) threshold depends on the alphabet size: 4 for binary, 16 for α ≥ 3.
11. `off_diagonal_3_4_burcroffN_lt`:
    - `burcroffN 2 3 4 = 19`;
    - `21 ≤ burcroffN α 3 4` for `α ≥ 3` (a lower bound only);
    - the strict inequality between the two.
12. `off_diagonal_3_4_refutes_conj`:
    - `IsExactThreshold 2 3 4 19`;
    - `ExistsAvoiding α 20 3 4` for `α ≥ 3`;
    - `¬IsExactThreshold α 3 4 19` for `α ≥ 3`.

    **Flag:** this also names an unstated conjecture. No exact value is given for α ≥ 3.
13. `witness_5_5_bin`: for all `α ≥ 2`, `ExistsAvoiding α 54 5 5`. The witness is not exhibited in the packet.
14. `witness_6_5_lower`:
    - there are three pairwise distinct binary restricted growth words of length 55, each avoiding 6-powers and 5-antipowers;
    - for `α ≥ 2`, `ExistsAvoiding α 55 6 5` and `56 ≤ burcroffN α 6 5`;
    - `56 ≤ burcroffNAny 6 5`.

    These are lower bounds only. The witnesses are existential.
15. `witness_6_6_P`: `wit_6_6_bin_91` has length 91, is binary, and is a palindrome. `Avoids 6 6 (wordOfList wit_6_6_bin_91)` holds, and `ExistsAvoiding α 91 6 6` holds for all `α ≥ 2`. This gives a lower bound of 92 only. Reading "P" as "palindrome" is an interpretation of the name.

(Item 4 covers 5 theorems, so the list covers 19 theorems in total.)

## 4. Footguns (9), assessed

| # | Declaration | Kind | Assessment |
|---|---|---|---|
| 1 | `IsExactThreshold` | nat_truncating_sub (`M - 1`) | Harmless: the conjunct `1 ≤ M` rules out `M = 0`. |
| 2 | `IsExactThresholdAny` | nat_truncating_sub | Harmless, for the same reason. |
| 3 | `antipowerClauses` | division_operator (`n / r`) | Floor division, used as the bound on m (`r*m ≤ n`), which is exact. When `r = 0`, `n/0 = 0` gives no antipower clauses. The theorem using it requires `1 ≤ r`, so this is harmless in every stated theorem. |
| 4 | `antipowerClauses` | nat_truncating_sub (`n - r*m + 1`) | Never truncates, because `m ≤ ⌊n/r⌋`. |
| 5 | `burcroffN` | junk_value_api (`sInf`) | `sInf ∅ = 0`. Every theorem about `burcroffN` either states a positive lower bound (which forces non-emptiness) or an equality to 19, or compares values whose lower bounds are positive. No result depends on the junk value. A reader should still know that `burcroffN α k r = 0` for k = 0 or r = 0. |
| 6 | `burcroffNAny` | junk_value_api | Same as row 5. Non-emptiness for `k, r ≥ 2` is also given by `exists_not_existsAvoidingAny`. |
| 7 | `burcroff_threshold_sandwich_from` | nat_truncating_sub | `M - 1` sits under the hypothesis `1 ≤ M`, so it is harmless. |
| 8 | `powerClauses` | division_operator | `n/k` with `k = 0` gives no clauses. The SAT theorem requires `1 ≤ k`, so this is harmless. |
| 9 | `powerClauses` | nat_truncating_sub (`n - k*m`, `(k-1)*m`) | `n - k*m` never truncates. `(k-1)` truncates only at `k = 0`, where no clauses are produced. For `k = 1` the clauses are empty, which matches `HasPower 1 w ↔ n ≥ 1`. |

None of the 9 footguns changes the meaning of any theorem statement.

## 5. Flags and spot-checks

**Flags**

- (F1) `burcroff_k5_exact_of_unsat` is conditional on an unproved UNSAT hypothesis. The exact value 55 for (5,5) is **not** established by the packet, only `≥ 55`.
- (F2) `cor_lower_unconditional`, `witness_5_5_bin`, `witness_6_5_lower`, `witness_6_6_P` and the α ≥ 3 part of the (3,4) results are lower bounds only.
- (F3) Two theorem names contain "refutes_conj", but no conjecture is formalised in the packet. Their formal content is that the threshold depends on the alphabet size, as recorded above.
- (F4) `ExistsAvoidingAny` and `burcroffNAny` quantify only over alphabets in `Type` (universe 0), while `Avoids` is universe-polymorphic. This is mathematically immaterial (by `existsAvoidingAny_iff_rgf`, ℕ suffices), but it is worth noting.

**Bounded Python spot-checks**

Each check below was computed by me directly from the packet's definitions. All ran in the foreground, under `nice -n 19` and `timeout`, and each finished in under 30 s.

- Decoding `wit_6_6_bin_91`: length 91, binary, palindrome, no 6-power, no 6-antipower. All confirmed.
- Exact thresholds by restricted growth depth-first search, for α = 2, 3, 4 and for an unbounded alphabet:
  - (2,2) = 2, (2,3) = 4, (3,3) = 9, (4,3) = 12, (5,3) = 12. All match.
  - (2,4): 4 at α = 2, and 16 at α = 3, 4, 5 and unbounded. Both match.
  - (3,4): 19 at α = 2. Matches.
  - (3,4) at α = 3: an avoider of length 20 exists (`01020201020201020102`) and none of length 21 exists. This suggests the threshold at α = 3 is 21. The packet states only `≥ 21`.
- `isExactThreshold_one`: confirmed for k ≤ 4, 2 ≤ r ≤ 4.
- (5,5) binary: an avoider of length 54 exists, and none of length 55 exists. This supports the UNSAT hypothesis of F1 for the binary alphabet only. It does not cover arbitrary alphabets, so the hypothesis remains unproved here.
- (6,5) binary: at least 3 distinct restricted growth avoiders of length 55 were found.
- SAT encoding (my own rebuild of `burcroffCNF` checked by brute force against restricted-growth enumeration): equivalence confirmed for n ≤ 5, 1 ≤ k, r ≤ 3, wherever the variable count is ≤ 18.

## Verdict

The packet's statements say what a straightforward reading of their names suggests, with these exceptions:
- (F1) the (5,5) exact value is conditional;
- (F2) several results are lower bounds only;
- (F3) the "refutes_conj" names refer to a conjecture that is not formalised.

No footgun changes the meaning of any theorem, and no theorem holds vacuously through a junk value.
