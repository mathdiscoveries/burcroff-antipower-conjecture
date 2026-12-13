/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import BurcroffAntipower.Defs

import Mathlib.Tactic

/-!
# Unconditional Kernel-Verified Lower-Bound Witnesses

Implements a fast pure-Lean boolean avoidance checker `avoidsListBool` on `List ℕ`, proves
its exact biconditional equivalence `avoidsListBool_eq_true_iff` with the mathematical
predicate `Avoids k r (wordOfList l)`, and verifies all diagonal and off-diagonal
lower-bound witnesses purely in the Lean 4 kernel (`rfl` / `decide`, ZERO `native_decide`):

- Diagonal binary witnesses:
  - `(2, 2)`: length 1 (`N_α(2, 2) ≥ 2`)
  - `(3, 3)`: length 8 (`aababaab`, `N_α(3, 3) ≥ 9`)
  - `(4, 4)`: length 23 (`abbabbababbabbababbabba`, `N_α(4, 4) ≥ 24`)
  - `(5, 5)`: length 54 (`aaabababaaababababaaababababaaabababaaababababaaababab`, `N_α(5, 5) ≥ 55`)
  - `(5, 5)` ternary witness of length 54 (using all 3 letters, giving `ExistsAvoiding α 54 5 5` for `α ≥ 3`)
  - `(6, 6)`: length 91 binary palindrome (`N_α(6, 6) ≥ 92`, and hence `≥ 91`)
- Off-diagonal witnesses:
  - `(2, 3)`: binary length 3 (`N_α(2, 3) ≥ 4`)
  - `(2, 4)`: binary length 3 (`N_2(2, 4) ≥ 4`) and ternary length 15 (`N_{≥3}(2, 4) ≥ 16`)
  - `(4, 3)` and `(5, 3)`: binary length 11 (`N_α(4, 3) ≥ 12`, `N_α(5, 3) ≥ 12`)
  - `(3, 4)`: binary length 18 (`N_2(3, 4) ≥ 19`) and ternary length 20 (`N_{≥3}(3, 4) ≥ 21`)
  - `(3, 5)`: binary length 40 (`N_2(3, 5) ≥ 41`) and ternary length 43 (`N_{≥3}(3, 5) ≥ 44`)
  - `(6, 5)`: three pairwise distinct binary canonical RGF avoiding witnesses of length 55 (`N_α(6, 5) ≥ 56`)
-/

@[expose] public section

namespace BurcroffAntipower

section DecidableChecker

/-- Interpret a `List ℕ` as a word `Fin l.length → ℕ`. -/
def wordOfList (l : List ℕ) : Fin l.length → ℕ :=
  fun i => l[i.val]'i.isLt

/-- Check whether two lists both have length at least `m` and agree on their first `m` entries. -/
def takeEq : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | m + 1, x :: xs, y :: ys => (x == y) && takeEq m xs ys
  | _ + 1, _, _ => false

theorem takeEq_eq_true_iff (m : ℕ) (u v : List ℕ) :
    takeEq m u v = true ↔
      ∃ (hu : m ≤ u.length) (hv : m ≤ v.length),
        ∀ p : Fin m,
          u[p.val]'(Nat.lt_of_lt_of_le p.isLt hu) =
          v[p.val]'(Nat.lt_of_lt_of_le p.isLt hv) := by
  induction m generalizing u v with
  | zero =>
    simp only [takeEq, true_iff]
    exact ⟨Nat.zero_le _, Nat.zero_le _, fun p => Fin.elim0 p⟩
  | succ m ih =>
    cases u with
    | nil =>
      simp only [takeEq, Bool.false_eq_true, List.length_nil, false_iff]
      rintro ⟨hu, _⟩
      omega
    | cons x xs =>
      cases v with
      | nil =>
        simp only [takeEq, Bool.false_eq_true, List.length_nil, false_iff]
        rintro ⟨_, hv, _⟩
        omega
      | cons y ys =>
        simp only [takeEq, Bool.and_eq_true, beq_iff_eq, ih xs ys]
        constructor
        · rintro ⟨hxy, hu, hv, hall⟩
          refine ⟨Nat.succ_le_succ hu, Nat.succ_le_succ hv, fun p => ?_⟩
          refine Fin.cases ?_ ?_ p
          · exact hxy
          · intro q
            exact hall q
        · rintro ⟨hu, hv, hall⟩
          refine ⟨hall ⟨0, Nat.zero_lt_succ m⟩, Nat.le_of_succ_le_succ hu,
            Nat.le_of_succ_le_succ hv, fun q => ?_⟩
          exact hall q.succ

theorem takeEq_drop_iff (l : List ℕ) (a b m : ℕ)
    (ha : a + m ≤ l.length) (hb : b + m ≤ l.length) :
    takeEq m (l.drop a) (l.drop b) = true ↔
      ∀ p : Fin m,
        l[a + p.val]'(by have := p.isLt; omega) =
        l[b + p.val]'(by have := p.isLt; omega) := by
  rw [takeEq_eq_true_iff]
  have hua : m ≤ (l.drop a).length := by simp; omega
  have hvb : m ≤ (l.drop b).length := by simp; omega
  constructor
  · rintro ⟨_, _, hall⟩ p
    have hp := hall p
    simp only [List.getElem_drop] at hp
    exact hp
  · intro hall
    refine ⟨hua, hvb, fun p => ?_⟩
    simp only [List.getElem_drop]
    exact hall p

/-- Check whether `s` starts with a `k`-power of block length `m` (using adjacent comparison). -/
def hasPowerAt (k m : ℕ) (s : List ℕ) : Bool :=
  takeEq ((k - 1) * m) s (s.drop m)

theorem hasPowerAt_drop_iff (l : List ℕ) (i k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h : i + k * m ≤ l.length) :
    hasPowerAt k m (l.drop i) = true ↔
      ∀ a b : Fin k, block (wordOfList l) i m h a = block (wordOfList l) i m h b := by
  unfold hasPowerAt
  rw [List.drop_drop]
  have hkm : (k - 1) * m + m = k * m := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have ha : i + (k - 1) * m ≤ l.length := by omega
  have hb : (i + m) + (k - 1) * m ≤ l.length := by omega
  rw [takeEq_drop_iff l i (i + m) ((k - 1) * m) ha hb]
  constructor
  · intro hadj a b
    have hstep : ∀ j : ℕ, (hj : j < k) → ∀ p : Fin m,
        l[i + j * m + p.val]'(by
          have h1 : (j + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hp := p.isLt; omega) =
        l[i + p.val]'(by
          have h1 : 1 * m ≤ k * m := Nat.mul_le_mul_right m hk
          rw [Nat.one_mul] at h1
          have hp := p.isLt; omega) := by
      intro j
      induction j with
      | zero =>
        intro _ p
        congr 1
        simp
      | succ j ih =>
        intro hj p
        have hj' : j < k := by omega
        have ht : j * m + p.val < (k - 1) * m := by
          have h1 : (j + 1) * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hp := p.isLt; omega
        have hEq := hadj ⟨j * m + p.val, ht⟩
        have hEq' :
            l[i + (j + 1) * m + p.val]'(by
              have h1 : (j + 1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
              rw [Nat.add_mul, Nat.one_mul] at h1
              have hp := p.isLt; omega) =
            l[i + j * m + p.val]'(by
              have h1 : (j + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj'
              rw [Nat.add_mul, Nat.one_mul] at h1
              have hp := p.isLt; omega) := by
          symm
          dsimp at hEq
          convert hEq using 2
          · omega
          · rw [Nat.add_mul, Nat.one_mul]; omega
        exact hEq'.trans (ih hj' p)
    funext p
    dsimp [block, wordOfList]
    exact (hstep a.val a.isLt p).trans (hstep b.val b.isLt p).symm
  · intro hall t
    have hq : t.val / m < k - 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 t.isLt
    have hr : t.val % m < m := Nat.mod_lt t.val (by omega)
    have hdiv : t.val / m * m + t.val % m = t.val := by
      have := Nat.div_add_mod t.val m
      rw [Nat.mul_comm] at this
      exact this
    let a : Fin k := ⟨t.val / m, by omega⟩
    let b : Fin k := ⟨t.val / m + 1, by omega⟩
    let p : Fin m := ⟨t.val % m, hr⟩
    have hab := congrFun (hall a b) p
    dsimp [block, wordOfList, a, b, p] at hab
    convert hab using 2
    · omega
    · rw [Nat.add_mul, Nat.one_mul]; omega

/-- Check that `cur`'s first `m` elements differ from each of the next `rem` consecutive
length-`m` blocks starting at `rest`. -/
def blockDistinctFromLater (m : ℕ) (cur : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | rem + 1, rest => !(takeEq m cur rest) && blockDistinctFromLater m cur rem (rest.drop m)

theorem blockDistinctFromLater_drop_iff (l : List ℕ) (x y m rem : ℕ)
    (hx : x + m ≤ l.length) (hy : y + rem * m ≤ l.length) :
    blockDistinctFromLater m (l.drop x) rem (l.drop y) = true ↔
      ∀ d : ℕ, (hd : d < rem) →
        ¬ (∀ p : Fin m,
          l[x + p.val]'(by have := p.isLt; omega) =
          l[y + d * m + p.val]'(by
            have h1 : (d + 1) * m ≤ rem * m := Nat.mul_le_mul_right m hd
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hp := p.isLt; omega)) := by
  induction rem generalizing y with
  | zero =>
    simp [blockDistinctFromLater]
  | succ rem ih =>
    have hy0 : y + m ≤ l.length := by
      rw [Nat.succ_mul] at hy; omega
    have hy1 : (y + m) + rem * m ≤ l.length := by
      rw [Nat.succ_mul] at hy; omega
    simp only [blockDistinctFromLater, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.drop_drop, takeEq_drop_iff l x y m hx hy0,
      ih (y + m) hy1]
    constructor
    · rintro ⟨h0, hrest⟩ d hd
      cases d with
      | zero =>
        intro hall
        apply h0
        intro p
        have hp := hall p
        simpa using hp
      | succ d =>
        have hd' : d < rem := Nat.lt_of_succ_lt_succ hd
        intro hall
        apply hrest d hd'
        intro p
        have hp := hall p
        convert hp using 2
        rw [Nat.succ_mul]; omega
    · intro hall
      refine ⟨?_, fun d hd => ?_⟩
      · intro heq
        apply hall 0 (Nat.zero_lt_succ rem)
        intro p
        have hp := heq p
        simpa using hp
      · intro heq
        apply hall (d + 1) (Nat.succ_lt_succ hd)
        intro p
        have hp := heq p
        convert hp using 2
        rw [Nat.succ_mul]; omega

/-- Check that `r` consecutive blocks of length `m` starting at `cur` are pairwise distinct. -/
def allBlocksDistinct (m : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | r + 1, cur =>
    let next := cur.drop m
    blockDistinctFromLater m cur r next && allBlocksDistinct m r next

theorem allBlocksDistinct_drop_lt_iff (l : List ℕ) (i m r : ℕ)
    (h : i + r * m ≤ l.length) :
    allBlocksDistinct m r (l.drop i) = true ↔
      ∀ a b : ℕ, (hab : a < b) → (hb : b < r) →
        ¬ (∀ p : Fin m,
          l[i + a * m + p.val]'(by
            have h1 : (a + 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hp := p.isLt; omega) =
          l[i + b * m + p.val]'(by
            have h1 : (b + 1) * m ≤ r * m := Nat.mul_le_mul_right m hb
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hp := p.isLt; omega)) := by
  induction r generalizing i with
  | zero =>
    simp [allBlocksDistinct]
  | succ r ih =>
    have hi0 : i + m ≤ l.length := by rw [Nat.succ_mul] at h; omega
    have hi1 : (i + m) + r * m ≤ l.length := by rw [Nat.succ_mul] at h; omega
    simp only [allBlocksDistinct, Bool.and_eq_true, List.drop_drop,
      blockDistinctFromLater_drop_iff l i (i + m) m r hi0 hi1, ih (i + m) hi1]
    constructor
    · rintro ⟨h0, hrest⟩ a b hab hb
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b =>
          intro hall
          apply h0 b (Nat.lt_of_succ_lt_succ hb)
          intro p
          have hp := hall p
          convert hp using 2
          · simp
          · rw [Nat.succ_mul]; omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          intro hall
          apply hrest a b (Nat.lt_of_succ_lt_succ hab) (Nat.lt_of_succ_lt_succ hb)
          intro p
          have hp := hall p
          convert hp using 2 <;> (rw [Nat.succ_mul]; omega)
    · intro hall
      refine ⟨fun d hd => ?_, fun a b hab hb => ?_⟩
      · intro heq
        apply hall 0 (d + 1) (Nat.zero_lt_succ d) (Nat.succ_lt_succ hd)
        intro p
        have hp := heq p
        convert hp using 2
        · simp
        · rw [Nat.succ_mul]; omega
      · intro heq
        apply hall (a + 1) (b + 1) (Nat.succ_lt_succ hab) (Nat.succ_lt_succ hb)
        intro p
        have hp := heq p
        convert hp using 2 <;> (rw [Nat.succ_mul]; omega)

theorem allBlocksDistinct_drop_iff (l : List ℕ) (i m r : ℕ)
    (h : i + r * m ≤ l.length) :
    allBlocksDistinct m r (l.drop i) = true ↔
      ∀ a b : Fin r, a ≠ b → block (wordOfList l) i m h a ≠ block (wordOfList l) i m h b := by
  rw [allBlocksDistinct_drop_lt_iff l i m r h]
  constructor
  · intro hlt a b hab hblk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h2
    · exact hlt a.val b.val h1 b.isLt (fun p => congrFun hblk p)
    · exact hlt b.val a.val h2 a.isLt (fun p => (congrFun hblk p).symm)
  · intro hall a b hab hb heq
    apply hall ⟨a, by omega⟩ ⟨b, hb⟩ (by intro h'; simp at h'; omega)
    funext p
    exact heq p

/-- Check that `s` (of length `len`) does not begin with a `k`-power of any block length `m ≥ 1`. -/
def noPowerAtStart (k : ℕ) (s : List ℕ) (len : ℕ) : Bool :=
  (List.range (len / k)).all (fun m0 => !(hasPowerAt k (m0 + 1) s))

/-- Check that `s` (of length `len`) does not begin with an `r`-antipower of any block length `m ≥ 1`. -/
def noAntipowerAtStart (r : ℕ) (s : List ℕ) (len : ℕ) : Bool :=
  (List.range (len / r)).all (fun m0 => !(allBlocksDistinct (m0 + 1) r s))

/-- Tail-walking helper checking every starting position `i` of a word. -/
def avoidsListGo (k r : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, len =>
    noPowerAtStart k (x :: xs) len &&
    noAntipowerAtStart r (x :: xs) len &&
    avoidsListGo k r xs (len - 1)

/-- Fast decidable `(k, r)`-avoidance checker on `List ℕ`. -/
def avoidsListBool (k r : ℕ) (l : List ℕ) : Bool :=
  avoidsListGo k r l l.length

theorem avoidsListGo_eq_true_iff (k r : ℕ) (l : List ℕ) :
    avoidsListGo k r l l.length = true ↔
      ∀ i < l.length,
        noPowerAtStart k (l.drop i) (l.length - i) = true ∧
        noAntipowerAtStart r (l.drop i) (l.length - i) = true := by
  induction l with
  | nil =>
    simp [avoidsListGo]
  | cons x xs ih =>
    simp only [avoidsListGo, List.length_cons, Nat.add_sub_cancel, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨⟨hp0, ha0⟩, hrest⟩ i hi
      cases i with
      | zero =>
        simpa using ⟨hp0, ha0⟩
      | succ i =>
        have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
        simpa [Nat.succ_sub_succ] using hrest i hi'
    · intro hall
      refine ⟨?_, fun i hi => ?_⟩
      · have h0 := hall 0 (Nat.zero_lt_succ xs.length)
        simpa using h0
      · have hs := hall (i + 1) (Nat.succ_lt_succ hi)
        simpa [Nat.succ_sub_succ] using hs

/-- **Exact Biconditional Soundness of `avoidsListBool`**:
for `1 ≤ k` and `1 ≤ r`, `avoidsListBool k r l = true` iff `wordOfList l` avoids `(k, r)`. -/
theorem avoidsListBool_eq_true_iff (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (l : List ℕ) :
    avoidsListBool k r l = true ↔ Avoids k r (wordOfList l) := by
  unfold avoidsListBool
  rw [avoidsListGo_eq_true_iff]
  have hp_iff :
      (∀ i < l.length, noPowerAtStart k (l.drop i) (l.length - i) = true) ↔
        ¬ HasPower k (wordOfList l) := by
    unfold noPowerAtStart
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    constructor
    · rintro hall ⟨i, m, h, hm, hblk⟩
      have hkm_pos : 1 ≤ k * m := by
        have := Nat.mul_le_mul hk hm; simpa using this
      have hi : i < l.length := by omega
      have hm_div : m - 1 < (l.length - i) / k := by
        have hmul : k * m ≤ l.length - i := by omega
        have hle : m ≤ (l.length - i) / k := (Nat.le_div_iff_mul_le (by omega)).2 (by
          rw [Nat.mul_comm]; exact hmul)
        omega
      have hne := hall i hi (m - 1) hm_div
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at hne
      exact hne ((hasPowerAt_drop_iff l i k m hk hm h).2 hblk)
    · intro hno i hi m0 hm0
      have hm : 1 ≤ m0 + 1 := Nat.succ_pos m0
      have hle : m0 + 1 ≤ (l.length - i) / k := hm0
      have hmul : (m0 + 1) * k ≤ l.length - i := (Nat.le_div_iff_mul_le (by omega)).1 hle
      have h : i + k * (m0 + 1) ≤ l.length := by rw [Nat.mul_comm] at hmul; omega
      intro hpow
      exact hno ⟨i, m0 + 1, h, hm, (hasPowerAt_drop_iff l i k (m0 + 1) hk hm h).1 hpow⟩
  have ha_iff :
      (∀ i < l.length, noAntipowerAtStart r (l.drop i) (l.length - i) = true) ↔
        ¬ HasAntipower r (wordOfList l) := by
    unfold noAntipowerAtStart
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    constructor
    · rintro hall ⟨i, m, h, hm, hblk⟩
      have hrm_pos : 1 ≤ r * m := by
        have := Nat.mul_le_mul hr hm; simpa using this
      have hi : i < l.length := by omega
      have hm_div : m - 1 < (l.length - i) / r := by
        have hmul : r * m ≤ l.length - i := by omega
        have hle : m ≤ (l.length - i) / r := (Nat.le_div_iff_mul_le (by omega)).2 (by
          rw [Nat.mul_comm]; exact hmul)
        omega
      have hne := hall i hi (m - 1) hm_div
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at hne
      exact hne ((allBlocksDistinct_drop_iff l i m r h).2 hblk)
    · intro hno i hi m0 hm0
      have hm : 1 ≤ m0 + 1 := Nat.succ_pos m0
      have hle : m0 + 1 ≤ (l.length - i) / r := hm0
      have hmul : (m0 + 1) * r ≤ l.length - i := (Nat.le_div_iff_mul_le (by omega)).1 hle
      have h : i + r * (m0 + 1) ≤ l.length := by rw [Nat.mul_comm] at hmul; omega
      intro hanti
      exact hno ⟨i, m0 + 1, h, hm, (allBlocksDistinct_drop_iff l i (m0 + 1) r h).1 hanti⟩
  unfold Avoids
  rw [← hp_iff, ← ha_iff]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
    fun ⟨h1, h2⟩ i hi => ⟨h1 i hi, h2 i hi⟩⟩

/-- Turn a kernel-verified `List ℕ` witness into `∀ β ≥ α, ExistsAvoiding β l.length k r`. -/
theorem existsAvoiding_of_avoidsListBool {α k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (l : List ℕ)
    (hav : avoidsListBool k r l = true)
    (hbound : l.all (fun x => decide (x < α)) = true) :
    ∀ β : ℕ, α ≤ β → ExistsAvoiding β l.length k r := by
  have havW : Avoids k r (wordOfList l) := (avoidsListBool_eq_true_iff k r hk hr l).1 hav
  have hlt : ∀ i : Fin l.length, l[i.val] < α := by
    intro i
    have hmem : l[i.val] ∈ l := List.getElem_mem i.isLt
    have hb := (List.all_eq_true.1 hbound) _ hmem
    exact of_decide_eq_true hb
  let w : Fin l.length → Fin α := fun i => ⟨l[i.val], hlt i⟩
  have hw : Avoids k r w :=
    (avoids_iff_of_eq_iff w (wordOfList l) fun _ _ => Fin.ext_iff).2 havW
  exact fun β hβ => existsAvoiding_mono_alpha hβ ⟨w, hw⟩

end DecidableChecker

section ConcreteWitnesses

/-! ### Explicit Diagonal Witnesses (`k = 2, 3, 4, 5, 6`) -/

/-- Binary witness `a` of length 1 avoiding `(2, 2)`. -/
def wit_2_2_bin : List ℕ := [0]

/-- Binary witness `aababaab` of length 8 avoiding `(3, 3)`. -/
def wit_3_3_bin : List ℕ := [0, 0, 1, 0, 1, 0, 0, 1]

/-- Binary witness `abbabbababbabbababbabba` of length 23 avoiding `(4, 4)`. -/
def wit_4_4_bin : List ℕ :=
  [0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0]

/-- Binary witness `aaabababaaababababaaababababaaabababaaababababaaababab` of length 54
avoiding `(5, 5)` (`N_α(5, 5) ≥ 55`). -/
def wit_5_5_bin : List ℕ :=
  [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1,
   0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1,
   0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]

/-- Ternary witness `ababababacababababacabababacababababacababababacababab` of length 54
avoiding `(5, 5)` and using all three letters `{0, 1, 2}` (giving `ExistsAvoiding α 54 5 5` for `α ≥ 3`). -/
def wit_5_5_tern : List ℕ :=
  [0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1,
   0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1,
   0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1]

/-- Binary palindrome witness of length 91 avoiding `(6, 6)` (`N_α(6, 6) ≥ 92`):
`abbbabbbabbbabbbabbbabbabbabbbabbbabbbabbbabbabbabbbabbbabbbabbbabbabbabbbabbbabbbabbbabbba`. -/
def wit_6_6_bin_91 : List ℕ :=
  [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1,
   0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1,
   1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1,
   0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1,
   1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0]

/-! ### Explicit Off-Diagonal Witnesses -/

/-- Binary witness `aba` of length 3 avoiding `(2, 3)`. -/
def wit_2_3_bin : List ℕ := [0, 1, 0]

/-- Binary witness `aba` of length 3 avoiding `(2, 4)`. -/
def wit_2_4_bin : List ℕ := [0, 1, 0]

/-- Ternary witness `abacabcbacabacb` of length 15 avoiding `(2, 4)`. -/
def wit_2_4_tern : List ℕ := [0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1]

/-- Binary witness `aaababaaaba` of length 11 avoiding `(4, 3)` and `(5, 3)`. -/
def wit_4_3_bin : List ℕ := [0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0]

/-- Binary witness `aabaabbaababaabaab` of length 18 avoiding `(3, 4)`. -/
def wit_3_4_bin : List ℕ := [0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1]

/-- Ternary witness `abcbabcbababcbababcb` of length 20 avoiding `(3, 4)`. -/
def wit_3_4_tern : List ℕ := [0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 2, 1]

/-- Binary witness `abbabaababbabaababbaabbabaababbabaababba` of length 40 avoiding `(3, 5)`. -/
def wit_3_5_bin : List ℕ :=
  [0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0,
   0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0]

/-- Ternary witness `ababacabacababacacabacabacacababacabacababa` of length 43 avoiding `(3, 5)`. -/
def wit_3_5_tern : List ℕ :=
  [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2,
   0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0]

/-! ### Unconditional Lower-Bound Theorems (pure kernel reduction) -/

theorem witness_2_2_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 1 2 2 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 2) (r := 2) (by omega) (by omega)
    wit_2_2_bin rfl rfl

theorem witness_3_3_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 8 3 3 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 3) (r := 3) (by omega) (by omega)
    wit_3_3_bin rfl rfl

theorem witness_4_4_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 23 4 4 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 4) (r := 4) (by omega) (by omega)
    wit_4_4_bin rfl rfl

/-- **Unconditional `k = 5` Lower Bound**: for every `α ≥ 2`, there exists a length-54
`(5, 5)`-avoiding word over `α` letters (existence-only in the theorem statement; proved using
the binary witness `wit_5_5_bin`). -/
theorem witness_5_5_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 54 5 5 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 5) (r := 5) (by omega) (by omega)
    wit_5_5_bin rfl rfl

/-- Existence of a length-54 `(5, 5)`-avoiding word for every `α ≥ 3`, proved using the
concrete length-54 ternary witness `wit_5_5_tern` containing all 3 letters (`0`, `1`, `2`). -/
theorem witness_5_5_tern :
    (∀ α : ℕ, 3 ≤ α → ExistsAvoiding α 54 5 5) ∧
    (0 ∈ wit_5_5_tern ∧ 1 ∈ wit_5_5_tern ∧ 2 ∈ wit_5_5_tern) :=
  ⟨existsAvoiding_of_avoidsListBool (α := 3) (k := 5) (r := 5) (by omega) (by omega)
    wit_5_5_tern rfl rfl, by decide⟩

/-- **Unconditional `k = 6` Lower Bound (`N_α(6, 6) ≥ 92` for all `α ≥ 2`)**:
verified by pure kernel reduction on the length-91 binary palindrome witness. -/
theorem witness_6_6_bin_91 :
    (∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 91 6 6) ∧ wit_6_6_bin_91.reverse = wit_6_6_bin_91 :=
  ⟨existsAvoiding_of_avoidsListBool (α := 2) (k := 6) (r := 6) (by omega) (by omega)
    wit_6_6_bin_91 rfl rfl, rfl⟩

/-- Corollary: `N_α(6, 6) ≥ 91` for all `α ≥ 2` (prefix of length 90). -/
theorem witness_6_6_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 90 6 6 :=
  fun α hα => existsAvoiding_of_le (by omega) (witness_6_6_bin_91.1 α hα)

theorem witness_2_3_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 3 2 3 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 2) (r := 3) (by omega) (by omega)
    wit_2_3_bin rfl rfl

theorem witness_2_4_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 3 2 4 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 2) (r := 4) (by omega) (by omega)
    wit_2_4_bin rfl rfl

theorem witness_2_4_tern : ∀ α : ℕ, 3 ≤ α → ExistsAvoiding α 15 2 4 :=
  existsAvoiding_of_avoidsListBool (α := 3) (k := 2) (r := 4) (by omega) (by omega)
    wit_2_4_tern rfl rfl

theorem witness_4_3_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 11 4 3 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 4) (r := 3) (by omega) (by omega)
    wit_4_3_bin rfl rfl

theorem witness_5_3_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 11 5 3 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 5) (r := 3) (by omega) (by omega)
    wit_4_3_bin rfl rfl

theorem witness_3_4_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 18 3 4 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 3) (r := 4) (by omega) (by omega)
    wit_3_4_bin rfl rfl

/-- Existence of a length-20 `(3, 4)`-avoiding word for every `α ≥ 3`, proved using the
concrete length-20 ternary witness `wit_3_4_tern` (`abcbabcbababcbababcb`). -/
theorem witness_3_4_tern : ∀ α : ℕ, 3 ≤ α → ExistsAvoiding α 20 3 4 :=
  existsAvoiding_of_avoidsListBool (α := 3) (k := 3) (r := 4) (by omega) (by omega)
    wit_3_4_tern rfl rfl

theorem witness_3_5_bin : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 40 3 5 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 3) (r := 5) (by omega) (by omega)
    wit_3_5_bin rfl rfl

theorem witness_3_5_tern : ∀ α : ℕ, 3 ≤ α → ExistsAvoiding α 43 3 5 :=
  existsAvoiding_of_avoidsListBool (α := 3) (k := 3) (r := 5) (by omega) (by omega)
    wit_3_5_tern rfl rfl

/-- First binary length-55 canonical RGF witness avoiding `(6, 5)`:
`aaaaabaaabaaabaaabaaaaabaaabaaabaaaaabaaabaaabaaabaaaba`. -/
def wit_6_5_bin_1 : List ℕ :=
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
   0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
   0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0]

/-- Second binary length-55 canonical RGF witness avoiding `(6, 5)`:
`abaaabaaabaaabaaabaaaaabaaabaaabaaaaabaaabaaabaaabaaaaa`. -/
def wit_6_5_bin_2 : List ℕ :=
  [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
   0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
   0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0]

/-- Third binary length-55 canonical RGF witness avoiding `(6, 5)`:
`abaaabaaabaaabaaabaaaaabaaabaaabaaaaabaaabaaabaaabaaaba`. -/
def wit_6_5_bin_3 : List ℕ :=
  [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
   0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
   0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0]

/-- Any non-empty binary list starting with `0` defines a canonical restricted growth string. -/
theorem isRGF_wordOfList_binary (l : List ℕ) (hlen : 0 < l.length)
    (h0 : l[0]'hlen = 0) (hbin : ∀ i : Fin l.length, l[i.val] < 2) :
    IsRGF (wordOfList l) := by
  intro i c hc
  have hi : l[i.val] < 2 := hbin i
  have hc0 : c = 0 := by dsimp [wordOfList] at hc; omega
  have hi_pos : 0 < i.val := by
    by_contra hiz
    have h0eq : i.val = 0 := by omega
    have hw0 : wordOfList l i = 0 := by
      dsimp [wordOfList]
      simp only [h0eq]
      exact h0
    omega
  exact ⟨⟨0, hlen⟩, hi_pos, by dsimp [wordOfList]; rw [h0, hc0]⟩

theorem witness_6_5_bin_1 : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 55 6 5 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 6) (r := 5) (by omega) (by omega)
    wit_6_5_bin_1 rfl rfl

theorem witness_6_5_bin_2 : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 55 6 5 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 6) (r := 5) (by omega) (by omega)
    wit_6_5_bin_2 rfl rfl

theorem witness_6_5_bin_3 : ∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 55 6 5 :=
  existsAvoiding_of_avoidsListBool (α := 2) (k := 6) (r := 5) (by omega) (by omega)
    wit_6_5_bin_3 rfl rfl

/-- Unconditional pure-kernel lower bound and three pairwise distinct binary avoiding witnesses
for `(6, 5)`: there are three pairwise distinct binary canonical restricted growth strings of
length 55 avoiding `(6, 5)`, yielding `ExistsAvoiding α 55 6 5` and `56 ≤ burcroffN α 6 5` for
every `α ≥ 2`, together with `56 ≤ burcroffNAny 6 5`. -/
theorem witness_6_5_lower :
    (∃ w₁ w₂ w₃ : Fin 55 → ℕ,
      IsRGF w₁ ∧ IsRGF w₂ ∧ IsRGF w₃ ∧
      (∀ i, w₁ i < 2) ∧ (∀ i, w₂ i < 2) ∧ (∀ i, w₃ i < 2) ∧
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      Avoids 6 5 w₁ ∧ Avoids 6 5 w₂ ∧ Avoids 6 5 w₃) ∧
    (∀ α : ℕ, 2 ≤ α → ExistsAvoiding α 55 6 5 ∧ 56 ≤ burcroffN α 6 5) ∧
    56 ≤ burcroffNAny 6 5 := by
  let w₁ : Fin 55 → ℕ := wordOfList wit_6_5_bin_1
  let w₂ : Fin 55 → ℕ := wordOfList wit_6_5_bin_2
  let w₃ : Fin 55 → ℕ := wordOfList wit_6_5_bin_3
  have hb₁ : ∀ i : Fin 55, w₁ i < 2 := fun i =>
    of_decide_eq_true
      ((List.all_eq_true.1 (rfl : wit_6_5_bin_1.all (fun x => decide (x < 2)) = true)) _
        (List.getElem_mem i.isLt))
  have hb₂ : ∀ i : Fin 55, w₂ i < 2 := fun i =>
    of_decide_eq_true
      ((List.all_eq_true.1 (rfl : wit_6_5_bin_2.all (fun x => decide (x < 2)) = true)) _
        (List.getElem_mem i.isLt))
  have hb₃ : ∀ i : Fin 55, w₃ i < 2 := fun i =>
    of_decide_eq_true
      ((List.all_eq_true.1 (rfl : wit_6_5_bin_3.all (fun x => decide (x < 2)) = true)) _
        (List.getElem_mem i.isLt))
  have hrgf₁ : IsRGF w₁ :=
    isRGF_wordOfList_binary wit_6_5_bin_1 (by decide) rfl hb₁
  have hrgf₂ : IsRGF w₂ :=
    isRGF_wordOfList_binary wit_6_5_bin_2 (by decide) rfl hb₂
  have hrgf₃ : IsRGF w₃ :=
    isRGF_wordOfList_binary wit_6_5_bin_3 (by decide) rfl hb₃
  have hne₁₂ : w₁ ≠ w₂ := fun h => by
    have h1 := congrFun h ⟨1, by decide⟩
    exact absurd h1 (by decide)
  have hne₁₃ : w₁ ≠ w₃ := fun h => by
    have h1 := congrFun h ⟨1, by decide⟩
    exact absurd h1 (by decide)
  have hne₂₃ : w₂ ≠ w₃ := fun h => by
    have h53 := congrFun h ⟨53, by decide⟩
    exact absurd h53 (by decide)
  have hav₁ : Avoids 6 5 w₁ :=
    (avoidsListBool_eq_true_iff 6 5 (by omega) (by omega) wit_6_5_bin_1).1 rfl
  have hav₂ : Avoids 6 5 w₂ :=
    (avoidsListBool_eq_true_iff 6 5 (by omega) (by omega) wit_6_5_bin_2).1 rfl
  have hav₃ : Avoids 6 5 w₃ :=
    (avoidsListBool_eq_true_iff 6 5 (by omega) (by omega) wit_6_5_bin_3).1 rfl
  refine ⟨⟨w₁, w₂, w₃,
    hrgf₁, hrgf₂, hrgf₃, hb₁, hb₂, hb₃, hne₁₂, hne₁₃, hne₂₃, hav₁, hav₂, hav₃⟩,
    fun α hα => ⟨witness_6_5_bin_1 α hα,
      le_burcroffN_of_existsAvoiding_ge2 (by omega) (by omega) (witness_6_5_bin_1 α hα)⟩,
    le_burcroffNAny_of_existsAvoidingAny_ge2 (by omega) (by omega)
      (existsAvoidingAny_of_existsAvoiding (witness_6_5_bin_1 2 le_rfl))⟩

end ConcreteWitnesses

end BurcroffAntipower
