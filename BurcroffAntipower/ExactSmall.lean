/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import BurcroffAntipower.Witnesses

import Mathlib.Tactic

/-!
# Unconditional Exact Alphabet-Free Upper Bounds & Off-Diagonal Separation

Implements a kernel-verified canonical Restricted Growth Function (RGF) DFS refutation
engine `refuteFrom` (handling both arbitrary alphabets `alphaOpt = none` and bounded
alphabets `alphaOpt = some α`) and proves its soundness (`refuteAny_sound`,
`refuteAlpha_sound`) against `ExistsAvoidingAny` and `ExistsAvoiding`.

All upper bounds in this file are proved **100% unconditionally in the Lean 4 kernel**
(`rfl`, ZERO `native_decide`, ZERO external hypotheses):

- **Diagonal exact values**:
  - `N_α(2, 2) = 2` for all `α ≥ 2` (`exact_2_2`)
  - `N_α(3, 3) = 9` for all `α ≥ 2` (`exact_3_3`)
- **Off-diagonal alphabet-independent values**:
  - `N_α(2, 3) = 4` for all `α ≥ 2` (`exact_2_3`)
  - `N_α(4, 3) = 12` for all `α ≥ 2` (`exact_4_3`)
  - `N_α(5, 3) = 12` for all `α ≥ 2` (`exact_5_3`)
- **Off-diagonal alphabet-dependent separations (refuting off-diagonal independence)**:
  - `N_2(2, 4) = 4 < 16 = N_α(2, 4)` for all `α ≥ 3` (`exact_2_4_bin`, `exact_2_4_ge3`,
    `off_diagonal_2_4_refutes_conj`)
  - `N_2(3, 4) = 19` and `N_α(3, 4) ≠ 19` (with existence of a length-20 avoiding word) for all
    `α ≥ 3` (`exact_3_4_bin`, `off_diagonal_3_4_refutes_conj`; strict `burcroffN` separation
    `19 < 21 ≤ burcroffN α 3 4` is proved in `PaperStatements.lean`)
-/

@[expose] public section

namespace BurcroffAntipower

section RGFRefuter

/-- `rev` equals the prefix `f[0 .. rev.length - 1]` stored in reverse order. -/
def MatchesRev {n : ℕ} (f : Fin n → ℕ) (rev : List ℕ) : Prop :=
  ∃ hlen : rev.length ≤ n,
    ∀ j : Fin rev.length, rev[j.val] = f ⟨rev.length - 1 - j.val, by have := j.isLt; omega⟩

/-- Every prefix entry `f j` (`j < len`) is strictly below `used`. -/
def UsedBound {n : ℕ} (f : Fin n → ℕ) (len used : ℕ) : Prop :=
  ∀ j : Fin n, j.val < len → f j < used

/-- Check whether the original prefix (of length `len`, stored in reverse order as `rev`) ends
in a `k`-power or an `r`-antipower (equivalently, whether `rev` starts with one). -/
def hasBadSuffixRev (k r : ℕ) (rev : List ℕ) (len : ℕ) : Bool :=
  !(noPowerAtStart k rev len) || !(noAntipowerAtStart r rev len)

/-- Reversing blocks preserves `HasPower`: if `rev` matches a prefix of `f` in reverse and
`rev` starts with a `k`-power of block length `m`, then `f` has a `k`-power. -/
theorem hasPower_of_matchesRev {n k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {f : Fin n → ℕ} {rev : List ℕ} (hmatch : MatchesRev f rev)
    (hkm : k * m ≤ rev.length) (hpow : hasPowerAt k m rev = true) :
    HasPower k f := by
  rcases hmatch with ⟨hlen, hrev⟩
  have h0 : 0 + k * m ≤ rev.length := by omega
  have hblk := (hasPowerAt_drop_iff rev 0 k m hk hm h0).1 (by simpa using hpow)
  let i : ℕ := rev.length - k * m
  have hi : i + k * m ≤ n := by omega
  refine ⟨i, m, hi, hm, fun a b => funext fun p => ?_⟩
  let a' : Fin k := ⟨k - 1 - a.val, by omega⟩
  let b' : Fin k := ⟨k - 1 - b.val, by omega⟩
  let p' : Fin m := ⟨m - 1 - p.val, by omega⟩
  have heq := congrFun (hblk a' b') p'
  dsimp [block, wordOfList, a', b', p'] at heq ⊢
  have hidx_a : 0 + (k - 1 - a.val) * m + (m - 1 - p.val) < rev.length := by
    have h1 : (k - 1 - a.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hp := p.isLt; omega
  have hidx_b : 0 + (k - 1 - b.val) * m + (m - 1 - p.val) < rev.length := by
    have h1 : (k - 1 - b.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hp := p.isLt; omega
  have ha_eq := hrev ⟨0 + (k - 1 - a.val) * m + (m - 1 - p.val), hidx_a⟩
  have hb_eq := hrev ⟨0 + (k - 1 - b.val) * m + (m - 1 - p.val), hidx_b⟩
  have hval_a : rev.length - 1 - (0 + (k - 1 - a.val) * m + (m - 1 - p.val)) =
      i + a.val * m + p.val := by
    have h1 : (k - 1 - a.val) * m + a.val * m + m = k * m := by
      rw [← Nat.add_mul]
      have : k - 1 - a.val + a.val = k - 1 := by omega
      rw [this, ← Nat.succ_mul]
      congr 1; omega
    have hp := p.isLt
    omega
  have hval_b : rev.length - 1 - (0 + (k - 1 - b.val) * m + (m - 1 - p.val)) =
      i + b.val * m + p.val := by
    have h1 : (k - 1 - b.val) * m + b.val * m + m = k * m := by
      rw [← Nat.add_mul]
      have : k - 1 - b.val + b.val = k - 1 := by omega
      rw [this, ← Nat.succ_mul]
      congr 1; omega
    have hp := p.isLt
    omega
  have hfa : rev[0 + (k - 1 - a.val) * m + (m - 1 - p.val)] =
      f ⟨i + a.val * m + p.val, by
        have h1 : (a.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m a.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hp := p.isLt; omega⟩ := by
    rw [ha_eq]; congr 1; exact Fin.ext hval_a
  have hfb : rev[0 + (k - 1 - b.val) * m + (m - 1 - p.val)] =
      f ⟨i + b.val * m + p.val, by
        have h1 : (b.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m b.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hp := p.isLt; omega⟩ := by
    rw [hb_eq]; congr 1; exact Fin.ext hval_b
  exact hfa.symm.trans (heq.trans hfb)

/-- Reversing blocks preserves `HasAntipower`: if `rev` matches a prefix of `f` in reverse
and `rev` starts with an `r`-antipower of block length `m`, then `f` has an `r`-antipower. -/
theorem hasAntipower_of_matchesRev {n r m : ℕ} (hm : 1 ≤ m)
    {f : Fin n → ℕ} {rev : List ℕ} (hmatch : MatchesRev f rev)
    (hrm : r * m ≤ rev.length) (hanti : allBlocksDistinct m r rev = true) :
    HasAntipower r f := by
  rcases hmatch with ⟨hlen, hrev⟩
  have h0 : 0 + r * m ≤ rev.length := by omega
  have hblk := (allBlocksDistinct_drop_iff rev 0 m r h0).1 (by simpa using hanti)
  let i : ℕ := rev.length - r * m
  have hi : i + r * m ≤ n := by omega
  refine ⟨i, m, hi, hm, fun a b hab hfeq => ?_⟩
  let a' : Fin r := ⟨r - 1 - a.val, by omega⟩
  let b' : Fin r := ⟨r - 1 - b.val, by omega⟩
  have hab' : a' ≠ b' := by
    intro h'
    have hval : r - 1 - a.val = r - 1 - b.val := congrArg Fin.val h'
    apply hab
    exact Fin.ext (by omega)
  apply hblk a' b' hab'
  funext p'
  let p : Fin m := ⟨m - 1 - p'.val, by omega⟩
  have hfp := congrFun hfeq p
  dsimp [block, wordOfList, a', b', p] at hfp ⊢
  have hidx_a : 0 + (r - 1 - a.val) * m + p'.val < rev.length := by
    have h1 : (r - 1 - a.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hp := p'.isLt; omega
  have hidx_b : 0 + (r - 1 - b.val) * m + p'.val < rev.length := by
    have h1 : (r - 1 - b.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hp := p'.isLt; omega
  have ha_eq := hrev ⟨0 + (r - 1 - a.val) * m + p'.val, hidx_a⟩
  have hb_eq := hrev ⟨0 + (r - 1 - b.val) * m + p'.val, hidx_b⟩
  have hval_a : rev.length - 1 - (0 + (r - 1 - a.val) * m + p'.val) =
      i + a.val * m + (m - 1 - p'.val) := by
    have h1 : (r - 1 - a.val) * m + a.val * m + m = r * m := by
      rw [← Nat.add_mul]
      have : r - 1 - a.val + a.val = r - 1 := by omega
      rw [this, ← Nat.succ_mul]
      congr 1; omega
    have hp := p'.isLt
    omega
  have hval_b : rev.length - 1 - (0 + (r - 1 - b.val) * m + p'.val) =
      i + b.val * m + (m - 1 - p'.val) := by
    have h1 : (r - 1 - b.val) * m + b.val * m + m = r * m := by
      rw [← Nat.add_mul]
      have : r - 1 - b.val + b.val = r - 1 := by omega
      rw [this, ← Nat.succ_mul]
      congr 1; omega
    have hp := p'.isLt
    omega
  rw [ha_eq, hb_eq]
  convert hfp using 2 <;> exact Fin.ext (by omega)

/-- If `hasBadSuffixRev k r rev rev.length = true`, no `(k, r)`-avoiding word extends `rev`. -/
theorem not_avoids_of_hasBadSuffixRev {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {f : Fin n → ℕ} {rev : List ℕ} (hmatch : MatchesRev f rev)
    (hbad : hasBadSuffixRev k r rev rev.length = true) : ¬ Avoids k r f := by
  intro hav
  unfold hasBadSuffixRev at hbad
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at hbad
  rcases hbad with hpow | hanti
  · unfold noPowerAtStart at hpow
    rw [List.all_eq_true] at hpow
    push Not at hpow
    rcases hpow with ⟨m0, hm0_mem, hm0_ne⟩
    rw [List.mem_range] at hm0_mem
    have hmul : (m0 + 1) * k ≤ rev.length := (Nat.le_div_iff_mul_le (by omega)).1 hm0_mem
    have hkm : k * (m0 + 1) ≤ rev.length := by rw [Nat.mul_comm]; exact hmul
    have hpt : hasPowerAt k (m0 + 1) rev = true := by
      cases h : hasPowerAt k (m0 + 1) rev <;> simp_all
    exact hav.1 (hasPower_of_matchesRev hk (Nat.succ_pos m0) hmatch hkm hpt)
  · unfold noAntipowerAtStart at hanti
    rw [List.all_eq_true] at hanti
    push Not at hanti
    rcases hanti with ⟨m0, hm0_mem, hm0_ne⟩
    rw [List.mem_range] at hm0_mem
    have hmul : (m0 + 1) * r ≤ rev.length := (Nat.le_div_iff_mul_le (by omega)).1 hm0_mem
    have hrm : r * (m0 + 1) ≤ rev.length := by rw [Nat.mul_comm]; exact hmul
    have hat : allBlocksDistinct (m0 + 1) r rev = true := by
      cases h : allBlocksDistinct (m0 + 1) r rev <;> simp_all
    exact hav.2 (hasAntipower_of_matchesRev (Nat.succ_pos m0) hmatch hrm hat)

/-- Check a boolean predicate for all `c < lim`. -/
def checkChoices (go : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | c + 1 => go c && checkChoices go c

theorem checkChoices_eq_true_iff (go : ℕ → Bool) (lim : ℕ) :
    checkChoices go lim = true ↔ ∀ c < lim, go c = true := by
  induction lim with
  | zero =>
    simp [checkChoices]
  | succ lim ih =>
    simp only [checkChoices, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hl, hlt⟩ c hc
      by_cases hceq : c = lim
      · subst hceq; exact hl
      · exact hlt c (by omega)
    · intro hall
      exact ⟨hall lim (Nat.lt_succ_self lim), fun c hc => hall c (Nat.lt_succ_of_lt hc)⟩

/-- Branching limit on the next letter given `alphaOpt` and `used` letters so far. -/
def branchLim (alphaOpt : Option ℕ) (used : ℕ) : ℕ :=
  match alphaOpt with
  | none => used + 1
  | some α => min α (used + 1)

/-- Pure-kernel canonical RGF DFS refuter: returns `true` only when no `(k, r)`-avoiding
canonical RGF word of length `len + rem` (restricted to letters `< α` when `alphaOpt = some α`)
extends the reversed prefix `rev` of length `len` having `used` distinct letters so far. -/
def refuteFrom (k r : ℕ) (alphaOpt : Option ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | rem + 1, rev, len, used =>
    let lim := branchLim alphaOpt used
    let nextLen := len + 1
    checkChoices (fun c =>
      let nextRev := c :: rev
      if hasBadSuffixRev k r nextRev nextLen then true
      else
        let nextUsed := if c == used then used + 1 else used
        refuteFrom k r alphaOpt rem nextRev nextLen nextUsed) lim

/-- Optional alphabet upper bound on all entries of `f`. -/
def AlphaBound (alphaOpt : Option ℕ) {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ α : ℕ, alphaOpt = some α → ∀ i : Fin n, f i < α

theorem lt_branchLim {alphaOpt : Option ℕ} {used c : ℕ}
    (hc_le : c ≤ used) (hα : ∀ α, alphaOpt = some α → c < α) :
    c < branchLim alphaOpt used := by
  cases alphaOpt with
  | none => simp only [branchLim]; omega
  | some α =>
    simp only [branchLim]
    exact lt_min (hα α rfl) (by omega)

/-- **Core Soundness Theorem for `refuteFrom`**:
if `refuteFrom k r alphaOpt rem rev len used = true`, then no canonical RGF word `f` of
length `len + rem` respecting `alphaOpt` extends `rev` while avoiding `(k, r)`. -/
theorem refuteFrom_sound {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (alphaOpt : Option ℕ)
    (rem : ℕ) :
    ∀ (rev : List ℕ) (len used : ℕ), rev.length = len →
      ∀ (f : Fin (len + rem) → ℕ),
      refuteFrom k r alphaOpt rem rev len used = true →
      IsRGF f →
      AlphaBound alphaOpt f →
      MatchesRev f rev →
      UsedBound f len used →
      ¬ Avoids k r f := by
  induction rem with
  | zero =>
    intro rev len used _ f href
    simp [refuteFrom] at href
  | succ rem ih =>
    intro rev len used hrevlen f href hrgf halpha hmatch hused hav
    dsimp only [refuteFrom] at href
    rw [checkChoices_eq_true_iff] at href
    have hlen_lt : len < len + (rem + 1) := by omega
    let c : ℕ := f ⟨len, hlen_lt⟩
    have hc_le_used : c ≤ used := by
      by_contra hgt
      have hlt : used < c := by omega
      rcases hrgf ⟨len, hlen_lt⟩ used hlt with ⟨j, hjlt, hjval⟩
      have hju := hused j hjlt
      omega
    have hc_lt_lim : c < branchLim alphaOpt used :=
      lt_branchLim hc_le_used (fun α hopt => halpha α hopt ⟨len, hlen_lt⟩)
    have hbranch := href c hc_lt_lim
    let nextRev : List ℕ := c :: rev
    have hnextMatch : MatchesRev f nextRev := by
      refine ⟨by simp [nextRev, hrevlen], fun j => ?_⟩
      refine Fin.cases ?_ ?_ j
      · simp only [nextRev, List.length_cons, Fin.val_zero, List.getElem_cons_zero, hrevlen,
          Nat.add_sub_cancel, Nat.sub_zero, c]
      · intro j0
        rcases hmatch with ⟨_, hm⟩
        have hj0 := hm j0
        simp only [nextRev, List.length_cons, Fin.val_succ, List.getElem_cons_succ, hrevlen] at hj0 ⊢
        rw [hj0]
        congr 1
        exact Fin.ext (by dsimp; omega)
    split at hbranch
    · rename_i hbad
      have hbad' : hasBadSuffixRev k r nextRev nextRev.length = true := by
        simpa [nextRev, hrevlen] using hbad
      exact not_avoids_of_hasBadSuffixRev hk hr hnextMatch hbad' hav
    · let nextUsed : ℕ := if c == used then used + 1 else used
      have hnextUsed : UsedBound f (len + 1) nextUsed := by
        intro j hj
        by_cases hjlt : j.val < len
        · have hju := hused j hjlt
          dsimp [nextUsed]
          split <;> omega
        · have hjeq : j = ⟨len, hlen_lt⟩ := Fin.ext (by dsimp; omega)
          subst hjeq
          dsimp [nextUsed, c]
          split
          · rename_i hce
            have hce' : f ⟨len, hlen_lt⟩ = used := beq_iff_eq.1 hce
            omega
          · rename_i hne
            have hne' : f ⟨len, hlen_lt⟩ ≠ used := by
              intro heq; exact hne (beq_iff_eq.2 heq)
            omega
      have hadd : len + 1 + rem = len + (rem + 1) := by omega
      let f' : Fin (len + 1 + rem) → ℕ := fun i => f ⟨i.val, by omega⟩
      have hrgf' : IsRGF f' := by
        intro i d hd
        rcases hrgf ⟨i.val, by omega⟩ d hd with ⟨j, hjlt, hjval⟩
        exact ⟨⟨j.val, by omega⟩, hjlt, hjval⟩
      have halpha' : AlphaBound alphaOpt f' := fun α hopt i =>
        halpha α hopt ⟨i.val, by omega⟩
      have hnextMatch' : MatchesRev f' nextRev := by
        rcases hnextMatch with ⟨hl, hm⟩
        refine ⟨by omega, fun j => ?_⟩
        exact hm j
      have hnextUsed' : UsedBound f' (len + 1) nextUsed := by
        intro j hj
        exact hnextUsed ⟨j.val, by omega⟩ hj
      have hav' : Avoids k r f' := by
        have heq : ∀ x y : Fin (len + 1 + rem), f' x = f' y ↔
            f (Fin.cast hadd x) = f (Fin.cast hadd y) := fun _ _ => Iff.rfl
        have havCast : Avoids k r (f ∘ Fin.cast hadd) := by
          constructor
          · rintro ⟨i, m, h, hm, hall⟩
            apply hav.1
            refine ⟨i, m, by omega, hm, fun a b => funext fun p => ?_⟩
            exact congrFun (hall a b) p
          · rintro ⟨i, m, h, hm, hall⟩
            apply hav.2
            refine ⟨i, m, by omega, hm, fun a b hab hblk => ?_⟩
            apply hall a b hab
            funext p
            exact congrFun hblk p
        exact (avoids_iff_of_eq_iff f' (f ∘ Fin.cast hadd) heq).2 havCast
      exact ih nextRev (len + 1) nextUsed (by simp [nextRev, hrevlen]) f'
        hbranch hrgf' halpha' hnextMatch' hnextUsed' hav'

/-- **Alphabet-Free Kernel Refutation Soundness**:
if `refuteFrom k r none n [] 0 0 = true`, then NO word of length `n` over ANY alphabet
avoids `(k, r)`. -/
theorem refuteAny_sound {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (href : refuteFrom k r none n [] 0 0 = true) : ¬ ExistsAvoidingAny n k r := by
  intro hex
  rcases existsAvoidingAny_iff_rgf.1 hex with ⟨f, hrgf, hav⟩
  let f' : Fin (0 + n) → ℕ := fun i => f ⟨i.val, by omega⟩
  have hrgf' : IsRGF f' := by
    intro i d hd
    rcases hrgf ⟨i.val, by omega⟩ d hd with ⟨j, hjlt, hjval⟩
    exact ⟨⟨j.val, by omega⟩, hjlt, hjval⟩
  have hav' : Avoids k r f' := by
    constructor
    · rintro ⟨i, m, h, hm, hall⟩
      apply hav.1
      refine ⟨i, m, by omega, hm, fun a b => funext fun p => ?_⟩
      exact congrFun (hall a b) p
    · rintro ⟨i, m, h, hm, hall⟩
      apply hav.2
      refine ⟨i, m, by omega, hm, fun a b hab hblk => ?_⟩
      apply hall a b hab
      funext p
      exact congrFun hblk p
  exact refuteFrom_sound hk hr none n [] 0 0 rfl f' href hrgf'
    (fun _ h => by cases h)
    ⟨Nat.zero_le _, fun j => Fin.elim0 j⟩ (fun j hj => by omega) hav'

/-- **Bounded-Alphabet Kernel Refutation Soundness**:
if `refuteFrom k r (some α) n [] 0 0 = true`, then NO `α`-ary word of length `n`
avoids `(k, r)`. -/
theorem refuteAlpha_sound {α n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (href : refuteFrom k r (some α) n [] 0 0 = true) : ¬ ExistsAvoiding α n k r := by
  intro hex
  rcases existsAvoiding_iff_rgf.1 hex with ⟨f, hrgf, hlt, hav⟩
  let f' : Fin (0 + n) → ℕ := fun i => f ⟨i.val, by omega⟩
  have hrgf' : IsRGF f' := by
    intro i d hd
    rcases hrgf ⟨i.val, by omega⟩ d hd with ⟨j, hjlt, hjval⟩
    exact ⟨⟨j.val, by omega⟩, hjlt, hjval⟩
  have hav' : Avoids k r f' := by
    constructor
    · rintro ⟨i, m, h, hm, hall⟩
      apply hav.1
      refine ⟨i, m, by omega, hm, fun a b => funext fun p => ?_⟩
      exact congrFun (hall a b) p
    · rintro ⟨i, m, h, hm, hall⟩
      apply hav.2
      refine ⟨i, m, by omega, hm, fun a b hab hblk => ?_⟩
      apply hall a b hab
      funext p
      exact congrFun hblk p
  exact refuteFrom_sound hk hr (some α) n [] 0 0 rfl f' href hrgf'
    (fun _ h i => by cases h; exact hlt ⟨i.val, by omega⟩)
    ⟨Nat.zero_le _, fun j => Fin.elim0 j⟩ (fun j hj => by omega) hav'

end RGFRefuter

section UnconditionalExactTheorems

/-! ### Unconditional Alphabet-Free Upper Bounds (pure kernel `rfl`) -/

theorem not_existsAvoidingAny_2_2 : ¬ ExistsAvoidingAny 2 2 2 :=
  refuteAny_sound (by omega) (by omega) rfl

theorem not_existsAvoidingAny_3_3 : ¬ ExistsAvoidingAny 9 3 3 :=
  refuteAny_sound (by omega) (by omega) rfl

theorem not_existsAvoidingAny_2_3 : ¬ ExistsAvoidingAny 4 2 3 :=
  refuteAny_sound (by omega) (by omega) rfl

theorem not_existsAvoiding_2_4_bin : ¬ ExistsAvoiding 2 4 2 4 :=
  refuteAlpha_sound (by omega) (by omega) rfl

theorem not_existsAvoidingAny_2_4 : ¬ ExistsAvoidingAny 16 2 4 :=
  refuteAny_sound (by omega) (by omega) rfl

theorem not_existsAvoidingAny_4_3 : ¬ ExistsAvoidingAny 12 4 3 :=
  refuteAny_sound (by omega) (by omega) rfl

theorem not_existsAvoidingAny_5_3 : ¬ ExistsAvoidingAny 12 5 3 :=
  refuteAny_sound (by omega) (by omega) rfl

theorem not_existsAvoiding_3_4_bin : ¬ ExistsAvoiding 2 19 3 4 :=
  refuteAlpha_sound (by omega) (by omega) rfl

/-! ### Unconditional Exact Threshold Theorems -/

/-- **`N_α(2, 2) = 2` for every alphabet size `α ≥ 2`** (and `N_any(2, 2) = 2`). -/
theorem exact_2_2 :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 2 2 2) ∧ IsExactThresholdAny 2 2 2 :=
  burcroff_independence_sandwich (by omega) (witness_2_2_bin 2 le_rfl) not_existsAvoidingAny_2_2

/-- **`N_α(3, 3) = 9` for every alphabet size `α ≥ 2`** (and `N_any(3, 3) = 9`). -/
theorem exact_3_3 :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 3 3 9) ∧ IsExactThresholdAny 3 3 9 :=
  burcroff_independence_sandwich (by omega) (witness_3_3_bin 2 le_rfl) not_existsAvoidingAny_3_3

/-- **`N_α(2, 3) = 4` for every alphabet size `α ≥ 2`** (off-diagonal `r > k` without
alphabet dependence, refuting the naive guess that `r > k` always implies dependence). -/
theorem exact_2_3 :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 2 3 4) ∧ IsExactThresholdAny 2 3 4 :=
  burcroff_independence_sandwich (by omega) (witness_2_3_bin 2 le_rfl) not_existsAvoidingAny_2_3

/-- **`N_2(2, 4) = 4`** unconditionally. -/
theorem exact_2_4_bin : IsExactThreshold 2 2 4 4 :=
  ⟨by omega, witness_2_4_bin 2 le_rfl, not_existsAvoiding_2_4_bin⟩

/-- **`N_α(2, 4) = 16` for every alphabet size `α ≥ 3`** (and `N_any(2, 4) = 16`). -/
theorem exact_2_4_ge3 :
    (∀ α : ℕ, 3 ≤ α → IsExactThreshold α 2 4 16) ∧ IsExactThresholdAny 2 4 16 :=
  burcroff_threshold_sandwich_from (by omega) (witness_2_4_tern 3 le_rfl) not_existsAvoidingAny_2_4

/-- **Unconditional Off-Diagonal Separation at `(2, 4)`**:
`N_2(2, 4) = 4 < 16 = N_α(2, 4)` for every `α ≥ 3`. -/
theorem off_diagonal_2_4_refutes_conj :
    IsExactThreshold 2 2 4 4 ∧
    (∀ α : ℕ, 3 ≤ α → IsExactThreshold α 2 4 16) ∧
    (∀ α : ℕ, 3 ≤ α → burcroffN 2 2 4 < burcroffN α 2 4) := by
  refine ⟨exact_2_4_bin, exact_2_4_ge3.1, fun α hα => ?_⟩
  rw [burcroffN_eq_of_isExactThreshold exact_2_4_bin,
      burcroffN_eq_of_isExactThreshold (exact_2_4_ge3.1 α hα)]
  omega

/-- **`N_α(4, 3) = 12` for every alphabet size `α ≥ 2`**. -/
theorem exact_4_3 :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 4 3 12) ∧ IsExactThresholdAny 4 3 12 :=
  burcroff_independence_sandwich (by omega) (witness_4_3_bin 2 le_rfl) not_existsAvoidingAny_4_3

/-- **`N_α(5, 3) = 12` for every alphabet size `α ≥ 2`**. -/
theorem exact_5_3 :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α 5 3 12) ∧ IsExactThresholdAny 5 3 12 :=
  burcroff_independence_sandwich (by omega) (witness_5_3_bin 2 le_rfl) not_existsAvoidingAny_5_3

/-- **`N_2(3, 4) = 19`** unconditionally (pure kernel RGF refutation at length 19). -/
theorem exact_3_4_bin : IsExactThreshold 2 3 4 19 :=
  ⟨by omega, witness_3_4_bin 2 le_rfl, not_existsAvoiding_3_4_bin⟩

/-- **HEADLINE UNCONDITIONAL OFF-DIAGONAL SEPARATION AT `(3, 4)`**:
`N_2(3, 4) = 19`, while for every alphabet size `α ≥ 3` there exists a `(3, 4)`-avoiding word
of length `20` and therefore `¬ IsExactThreshold α 3 4 19` (the compared statement is
existence-only; this proof instantiates the existence conjunct via `witness_3_4_tern`, which
verifies the concrete length-20 ternary word `abcbabcbababcbababcb`). -/
theorem off_diagonal_3_4_refutes_conj :
    IsExactThreshold 2 3 4 19 ∧
    (∀ α : ℕ, 3 ≤ α → ExistsAvoiding α 20 3 4) ∧
    (∀ α : ℕ, 3 ≤ α → ¬ IsExactThreshold α 3 4 19) := by
  refine ⟨exact_3_4_bin, witness_3_4_tern, fun α hα h19 => ?_⟩
  exact h19.2.2 (existsAvoiding_of_le (by omega) (witness_3_4_tern α hα))

end UnconditionalExactTheorems

end BurcroffAntipower
