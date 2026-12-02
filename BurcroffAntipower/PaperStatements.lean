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
# Companion Paper Statements and Unconditional Lower Bounds

- `witness_6_6_P`: the binary palindrome `P = wit_6_6_bin_91` has length 91, uses letters `0`
  and `1`, equals its reversal, and avoids `(6, 6)`; hence every alphabet of at least two
  letters admits a `(6, 6)`-avoiding word of length 91.
- `lower_bounds_6_6_3_4`: conditional threshold lower bounds (preserving the exact signature
  cited in the companion manuscript).
- `cor_lower_unconditional`: **100% unconditional** lower bounds `92 ≤ burcroffN α 6 6`
  (`α ≥ 2`), `92 ≤ burcroffNAny 6 6`, `21 ≤ burcroffN α 3 4` (`α ≥ 3`), and
  `21 ≤ burcroffNAny 3 4`, derived inside the Lean 4 kernel by combining the kernel-checked
  witnesses with `exists_not_existsAvoidingAny`.
- `off_diagonal_3_4_burcroffN_lt`: **100% unconditional** strict numerical separation
  `burcroffN 2 3 4 = 19 < 21 ≤ burcroffN α 3 4` for every `α ≥ 3`.
- `burcroffN_eq_zero_of_forall_existsAvoiding`: documents the `sInf ∅ = 0` convention.
- `sanity_*`: closed Boolean examples of the avoidance checker `avoidsListBool`.
-/

@[expose] public section

namespace BurcroffAntipower

section PaperStatements

/-- The binary word `P` (`wit_6_6_bin_91`, with `a = 0` and `b = 1`) has length 91, uses only
the letters `0` and `1`, is a palindrome, and avoids `(6, 6)`; hence for every `α ≥ 2` some
word of length 91 over `α` letters avoids `(6, 6)`. -/
theorem witness_6_6_P :
    wit_6_6_bin_91.length = 91 ∧ (∀ x ∈ wit_6_6_bin_91, x < 2) ∧
      wit_6_6_bin_91.reverse = wit_6_6_bin_91 ∧
      Avoids 6 6 (wordOfList wit_6_6_bin_91) ∧
      (∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 91 6 6) :=
  ⟨rfl, by decide, witness_6_6_bin_91.2,
    (avoidsListBool_eq_true_iff 6 6 (by omega) (by omega) wit_6_6_bin_91).1 rfl,
    witness_6_6_bin_91.1⟩

/-- An avoiding word of length `n` over `α` letters makes every exact threshold over `α`
letters strictly larger than `n`. -/
theorem lt_of_isExactThreshold_of_existsAvoiding {α n k r M : ℕ}
    (hM : IsExactThreshold α k r M) (h : ExistsAvoiding α n k r) : n < M :=
  ((isExactThreshold_iff_forall.1 hM).2 n).1 h

/-- `burcroffN` is an infimum over `ℕ`, and the infimum of the empty set of natural numbers
is `0`: if every length has an avoiding word over `α` letters, then `burcroffN α k r = 0`. -/
theorem burcroffN_eq_zero_of_forall_existsAvoiding {α k r : ℕ}
    (h : ∀ n, ExistsAvoiding α n k r) : burcroffN α k r = 0 := by
  have hempty : {n : ℕ | ¬ ExistsAvoiding α n k r} = ∅ := by
    ext n
    simp [h n]
  unfold burcroffN
  rw [hempty, Nat.sInf_empty]

/-- Threshold lower bounds for `(6, 6)` (`α ≥ 2`) and `(3, 4)` (`α ≥ 3`), stated both for any
exact threshold `M` and for `burcroffN` given finiteness. -/
theorem lower_bounds_6_6_3_4 :
    (∀ α : ℕ, 2 ≤ α →
      (∀ M : ℕ, IsExactThreshold α 6 6 M → 92 ≤ M) ∧
      ((∃ N, ¬ ExistsAvoiding α N 6 6) → 92 ≤ burcroffN α 6 6)) ∧
    (∀ α : ℕ, 3 ≤ α →
      (∀ M : ℕ, IsExactThreshold α 3 4 M → 21 ≤ M) ∧
      ((∃ N, ¬ ExistsAvoiding α N 3 4) → 21 ≤ burcroffN α 3 4)) := by
  refine ⟨fun α hα => ⟨fun M hM => ?_, fun hfin => ?_⟩,
    fun α hα => ⟨fun M hM => ?_, fun hfin => ?_⟩⟩
  · have := lt_of_isExactThreshold_of_existsAvoiding hM (witness_6_6_bin_91.1 α hα)
    omega
  · have := le_burcroffN_of_existsAvoiding hfin (witness_6_6_bin_91.1 α hα)
    omega
  · have := lt_of_isExactThreshold_of_existsAvoiding hM (witness_3_4_tern α hα)
    omega
  · have := le_burcroffN_of_existsAvoiding hfin (witness_3_4_tern α hα)
    omega

/-- **Unconditional Lower Bounds**: for every `α ≥ 2`, `92 ≤ burcroffN α 6 6` (and
`92 ≤ burcroffNAny 6 6`), and for every `α ≥ 3`, `21 ≤ burcroffN α 3 4` (and
`21 ≤ burcroffNAny 3 4`). Proved unconditionally inside Lean 4 via
`exists_not_existsAvoidingAny`. -/
theorem cor_lower_unconditional :
    (∀ α : ℕ, 2 ≤ α → 92 ≤ burcroffN α 6 6) ∧ 92 ≤ burcroffNAny 6 6 ∧
    (∀ α : ℕ, 3 ≤ α → 21 ≤ burcroffN α 3 4) ∧ 21 ≤ burcroffNAny 3 4 :=
  ⟨fun α hα => le_burcroffN_of_existsAvoiding_ge2 (by omega) (by omega) (witness_6_6_bin_91.1 α hα),
   le_burcroffNAny_of_existsAvoidingAny_ge2 (by omega) (by omega)
     (existsAvoidingAny_of_existsAvoiding (witness_6_6_bin_91.1 2 le_rfl)),
   fun α hα => le_burcroffN_of_existsAvoiding_ge2 (by omega) (by omega) (witness_3_4_tern α hα),
   le_burcroffNAny_of_existsAvoidingAny_ge2 (by omega) (by omega)
     (existsAvoidingAny_of_existsAvoiding (witness_3_4_tern 3 le_rfl))⟩

/-- **Unconditional Strict Separation on `burcroffN` at `(3, 4)`**:
`burcroffN 2 3 4 = 19`, `21 ≤ burcroffN α 3 4`, and hence `burcroffN 2 3 4 < burcroffN α 3 4`
for every `α ≥ 3`. -/
theorem off_diagonal_3_4_burcroffN_lt :
    burcroffN 2 3 4 = 19 ∧
    (∀ α : ℕ, 3 ≤ α → 21 ≤ burcroffN α 3 4) ∧
    (∀ α : ℕ, 3 ≤ α → burcroffN 2 3 4 < burcroffN α 3 4) := by
  have h19 : burcroffN 2 3 4 = 19 := burcroffN_eq_of_isExactThreshold exact_3_4_bin
  refine ⟨h19, cor_lower_unconditional.2.2.1, fun α hα => ?_⟩
  have h21 := cor_lower_unconditional.2.2.1 α hα
  omega

/-! ### Sanity examples (closed Boolean equalities, checked by `rfl`) -/

/-- Sanity example: `aababaab` has no 3-power and no 3-antipower. -/
theorem sanity_aababaab_avoids : avoidsListBool 3 3 [0, 0, 1, 0, 1, 0, 0, 1] = true := rfl

/-- Sanity example: `aaa` is a 3-power, so it does not avoid `(3, 3)`. -/
theorem sanity_aaa_power : avoidsListBool 3 3 [0, 0, 0] = false := rfl

/-- Sanity example: `abc` is a 3-antipower (three distinct blocks of length 1). -/
theorem sanity_abc_antipower : avoidsListBool 3 3 [0, 1, 2] = false := rfl

/-- Sanity example: `aababaaba` has a 3-power or a 3-antipower. -/
theorem sanity_aababaaba_fails : avoidsListBool 3 3 [0, 0, 1, 0, 1, 0, 0, 1, 0] = false := rfl

end PaperStatements

end BurcroffAntipower
