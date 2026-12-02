/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic

/-!
# Faithful Definitions, Alphabet-Free Reduction & Finite Existence for Burcroff's Power/Anti-Power Problem

Formalizes powers, anti-powers, and exact avoidance thresholds `N_α(k, r)` following
Fici–Restivo–Silva–Zamboni (JCTA 2018) and Burcroff (EJC 25(4) 2018, #P4.41):

- `block`, `HasPower`, `HasAntipower`, `Avoids`: words `w : Fin n → A` over an arbitrary
  alphabet type `A`.
- `hasPower_iff_adj`: exact equivalence between `k`-powers and `(k - 1) * m` adjacent
  position equalities (used directly in the alphabet-free SAT encoding).
- `avoids_prefix`, `avoids_subword`, `existsAvoiding_of_le`, `existsAvoidingAny_of_le`:
  downward closure of avoidance in word length.
- `existsAvoiding_mono_alpha`: upward monotonicity in alphabet size `α`.
- `IsExactThreshold`, `IsExactThresholdAny`, `burcroffN`, `burcroffNAny`: exact threshold
  characterizations and uniqueness, plus `N_1(k, r) = k` (`isExactThreshold_one`).
- `existsAvoidingAny_iff_equivRel`, `existsAvoidingAny_iff_fin_n`: the alphabet-free
  equivalence-relation reduction (`ExistsAvoidingAny n k r ↔ ∃ R, Equivalence R ∧ AvoidsRel k r R ↔ ExistsAvoiding n n k r`).
- `IsRGF`, `existsAvoidingAny_iff_rgf`, `existsAvoiding_iff_rgf`: canonical Restricted Growth
  Function (first-occurrence) reduction for both arbitrary and bounded alphabets.
- `burcroff_independence_sandwich`, `burcroff_threshold_sandwich_from`: master sandwich
  corollaries turning a binary (or `α₀`-ary) lower-bound witness and an alphabet-free
  upper bound into an exact threshold for every alphabet size `α ≥ α₀`.
- `exists_not_existsAvoidingAny`, `exists_not_existsAvoiding`,
  `le_burcroffN_of_existsAvoiding_ge2`, `le_burcroffNAny_of_existsAvoidingAny_ge2`:
  pure-kernel proof of Fici–Restivo–Silva–Zamboni's finite existence theorem for all
  `k ≥ 2, r ≥ 2` over arbitrary alphabets, yielding unconditional lower bounds on
  `burcroffN` and `burcroffNAny`.
-/

@[expose] public section

namespace BurcroffAntipower

section WordDefs

/-- The `j`-th consecutive block of length `m` starting at position `i` in `w : Fin n → A`. -/
def block {n : ℕ} {A : Type*} (w : Fin n → A) (i m : ℕ) {t : ℕ}
    (h : i + t * m ≤ n) (j : Fin t) : Fin m → A :=
  fun p =>
    w ⟨i + j.val * m + p.val,
      Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left p.isLt (i + j.val * m))
        (Nat.le_trans
          (Nat.le_of_eq
            ((Nat.add_assoc i (j.val * m) m).trans
              (congrArg (fun x : ℕ => i + x) (Nat.succ_mul j.val m).symm)))
          (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right m j.isLt) i) h))⟩

/-- A word `w : Fin n → A` contains a `k`-power: `k` consecutive identical non-empty blocks
of some common length `m ≥ 1`. -/
def HasPower {n : ℕ} {A : Type*} (k : ℕ) (w : Fin n → A) : Prop :=
  ∃ (i m : ℕ) (h : i + k * m ≤ n), 1 ≤ m ∧
    ∀ a b : Fin k, block w i m h a = block w i m h b

/-- A word `w : Fin n → A` contains an `r`-antipower: `r` consecutive pairwise distinct
non-empty blocks of some common length `m ≥ 1`. -/
def HasAntipower {n : ℕ} {A : Type*} (r : ℕ) (w : Fin n → A) : Prop :=
  ∃ (i m : ℕ) (h : i + r * m ≤ n), 1 ≤ m ∧
    ∀ a b : Fin r, a ≠ b → block w i m h a ≠ block w i m h b

/-- A word `w` avoids `(k, r)` if it contains neither a `k`-power nor an `r`-antipower. -/
def Avoids {n : ℕ} {A : Type*} (k r : ℕ) (w : Fin n → A) : Prop :=
  ¬ HasPower k w ∧ ¬ HasAntipower r w

theorem block_eq_iff {n : ℕ} {A : Type*} (w : Fin n → A) (i m : ℕ) {t : ℕ}
    (h : i + t * m ≤ n) (a b : Fin t) :
    block w i m h a = block w i m h b ↔
      ∀ p : Fin m, block w i m h a p = block w i m h b p :=
  ⟨fun heq p => congrFun heq p, fun hall => funext hall⟩

/-- Adjacent-shift characterization of a `k`-power (for `1 ≤ k`): all `k` consecutive blocks
of length `m` starting at `i` are equal iff `w[i + t] = w[i + t + m]` for all `t < (k - 1) * m`. -/
theorem hasPower_iff_adj {n k : ℕ} {A : Type*} (hk : 1 ≤ k) (w : Fin n → A) :
    HasPower k w ↔
      ∃ (i m : ℕ) (h : i + k * m ≤ n), 1 ≤ m ∧
        ∀ t : ℕ, (ht : t < (k - 1) * m) →
          w ⟨i + t, by
            have h1 : (k - 1) * m ≤ k * m := Nat.mul_le_mul_right m (Nat.sub_le k 1)
            omega⟩ =
          w ⟨i + t + m, by
            have h1 : (k - 1) * m + m = k * m := by
              rw [← Nat.succ_mul]
              congr 1
              omega
            omega⟩ := by
  constructor
  · rintro ⟨i, m, h, hm, hall⟩
    refine ⟨i, m, h, hm, fun t ht => ?_⟩
    have hq : t / m < k - 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 ht
    have hr : t % m < m := Nat.mod_lt t (by omega)
    have hdiv : t / m * m + t % m = t := by
      have := Nat.div_add_mod t m
      rw [Nat.mul_comm] at this
      exact this
    let a : Fin k := ⟨t / m, by omega⟩
    let b : Fin k := ⟨t / m + 1, by omega⟩
    let p : Fin m := ⟨t % m, hr⟩
    have hab := congrFun (hall a b) p
    dsimp [block, a, b, p] at hab
    have hidx1 : i + t / m * m + t % m = i + t := by omega
    have hidx2 : i + (t / m + 1) * m + t % m = i + t + m := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    convert hab using 2
    · exact Fin.ext (by dsimp; omega)
    · exact Fin.ext (by dsimp; exact hidx2.symm)
  · rintro ⟨i, m, h, hm, hadj⟩
    refine ⟨i, m, h, hm, fun a b => ?_⟩
    have hstep : ∀ j : ℕ, (hj : j < k) → ∀ p : Fin m,
        w ⟨i + j * m + p.val, by
          have h1 : (j + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hp := p.isLt; omega⟩ =
        w ⟨i + p.val, by
          have h1 : 1 * m ≤ k * m := Nat.mul_le_mul_right m hk
          rw [Nat.one_mul] at h1
          have hp := p.isLt; omega⟩ := by
      intro j
      induction j with
      | zero =>
        intro _ p
        congr 1
        exact Fin.ext (by simp)
      | succ j ih =>
        intro hj p
        have hj' : j < k := by omega
        have ht : j * m + p.val < (k - 1) * m := by
          have h1 : (j + 1) * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hp := p.isLt; omega
        have hEq := hadj (j * m + p.val) ht
        have hEq' :
            w ⟨i + (j + 1) * m + p.val, by
              have h1 : (j + 1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
              rw [Nat.add_mul, Nat.one_mul] at h1
              have hp := p.isLt; omega⟩ =
            w ⟨i + j * m + p.val, by
              have h1 : (j + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj'
              rw [Nat.add_mul, Nat.one_mul] at h1
              have hp := p.isLt; omega⟩ := by
          symm
          convert hEq using 2
          · exact Fin.ext (by dsimp; omega)
          · exact Fin.ext (by dsimp; rw [Nat.add_mul, Nat.one_mul]; omega)
        exact hEq'.trans (ih hj' p)
    funext p
    dsimp [block]
    exact (hstep a.val a.isLt p).trans (hstep b.val b.isLt p).symm

/-- `HasPower` depends only on the equality pattern of positions in the word. -/
theorem hasPower_iff_of_eq_iff {n k : ℕ} {A₁ A₂ : Type*}
    (w₁ : Fin n → A₁) (w₂ : Fin n → A₂)
    (heq : ∀ x y : Fin n, w₁ x = w₁ y ↔ w₂ x = w₂ y) :
    HasPower k w₁ ↔ HasPower k w₂ := by
  constructor <;> rintro ⟨i, m, h, hm, hall⟩ <;> refine ⟨i, m, h, hm, fun a b => funext fun p => ?_⟩
  · exact (heq _ _).1 (congrFun (hall a b) p)
  · exact (heq _ _).2 (congrFun (hall a b) p)

/-- `HasAntipower` depends only on the equality pattern of positions in the word. -/
theorem hasAntipower_iff_of_eq_iff {n r : ℕ} {A₁ A₂ : Type*}
    (w₁ : Fin n → A₁) (w₂ : Fin n → A₂)
    (heq : ∀ x y : Fin n, w₁ x = w₁ y ↔ w₂ x = w₂ y) :
    HasAntipower r w₁ ↔ HasAntipower r w₂ := by
  constructor <;> rintro ⟨i, m, h, hm, hall⟩ <;> refine ⟨i, m, h, hm, fun a b hab hblk => ?_⟩
  · apply hall a b hab
    funext p
    exact (heq _ _).2 (congrFun hblk p)
  · apply hall a b hab
    funext p
    exact (heq _ _).1 (congrFun hblk p)

/-- `Avoids` depends only on the equality pattern of positions in the word. -/
theorem avoids_iff_of_eq_iff {n k r : ℕ} {A₁ A₂ : Type*}
    (w₁ : Fin n → A₁) (w₂ : Fin n → A₂)
    (heq : ∀ x y : Fin n, w₁ x = w₁ y ↔ w₂ x = w₂ y) :
    Avoids k r w₁ ↔ Avoids k r w₂ := by
  unfold Avoids
  rw [hasPower_iff_of_eq_iff w₁ w₂ heq, hasAntipower_iff_of_eq_iff w₁ w₂ heq]

/-- Post-composing a word with an injective map preserves `(k, r)`-avoidance. -/
theorem avoids_comp_injective {n k r : ℕ} {A₁ A₂ : Type*}
    (w : Fin n → A₁) {g : A₁ → A₂} (hg : Function.Injective g) :
    Avoids k r (g ∘ w) ↔ Avoids k r w :=
  avoids_iff_of_eq_iff (g ∘ w) w fun _ _ => hg.eq_iff

/-- Every contiguous subword of a `(k, r)`-avoiding word also avoids `(k, r)`. -/
theorem avoids_subword {n m k r : ℕ} {A : Type*} (w : Fin n → A)
    (a : ℕ) (ham : a + m ≤ n) (hw : Avoids k r w) :
    Avoids k r (fun j : Fin m => w ⟨a + j.val, by omega⟩) := by
  constructor
  · rintro ⟨i, len, h, hlen, hall⟩
    apply hw.1
    refine ⟨a + i, len, by omega, hlen, fun x y => funext fun p => ?_⟩
    have hxy := congrFun (hall x y) p
    dsimp [block] at hxy ⊢
    convert hxy using 2 <;> (apply Fin.ext; dsimp; omega)
  · rintro ⟨i, len, h, hlen, hall⟩
    apply hw.2
    refine ⟨a + i, len, by omega, hlen, fun x y hxy hblk => ?_⟩
    apply hall x y hxy
    funext p
    have hp := congrFun hblk p
    dsimp [block] at hp ⊢
    convert hp using 2 <;> (apply Fin.ext; dsimp; omega)

/-- Every prefix of a `(k, r)`-avoiding word also avoids `(k, r)`. -/
theorem avoids_prefix {n m k r : ℕ} {A : Type*} (w : Fin n → A)
    (hmn : m ≤ n) (hw : Avoids k r w) :
    Avoids k r (fun j : Fin m => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmn⟩) := by
  have hsub := avoids_subword (m := m) w 0 (by omega) hw
  have hfun : (fun j : Fin m => w ⟨0 + j.val, by omega⟩) =
      (fun j : Fin m => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmn⟩) := by
    funext j; congr 1; exact Fin.ext (Nat.zero_add j.val)
  rwa [hfun] at hsub

end WordDefs

section Thresholds

/-- There exists a word of length `n` over an `α`-letter alphabet avoiding `(k, r)`. -/
def ExistsAvoiding (α n k r : ℕ) : Prop :=
  ∃ w : Fin n → Fin α, Avoids k r w

/-- There exists a word of length `n` over some alphabet avoiding `(k, r)`. -/
def ExistsAvoidingAny (n k r : ℕ) : Prop :=
  ∃ (A : Type) (w : Fin n → A), Avoids k r w

/-- Downward closure of `ExistsAvoiding` in word length `n`. -/
theorem existsAvoiding_of_le {α m n k r : ℕ} (hmn : m ≤ n)
    (h : ExistsAvoiding α n k r) : ExistsAvoiding α m k r := by
  rcases h with ⟨w, hw⟩
  exact ⟨fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmn⟩, avoids_prefix w hmn hw⟩

/-- Downward closure of `ExistsAvoidingAny` in word length `n`. -/
theorem existsAvoidingAny_of_le {m n k r : ℕ} (hmn : m ≤ n)
    (h : ExistsAvoidingAny n k r) : ExistsAvoidingAny m k r := by
  rcases h with ⟨A, w, hw⟩
  exact ⟨A, fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmn⟩, avoids_prefix w hmn hw⟩

/-- Upward monotonicity of `ExistsAvoiding` in alphabet size `α`. -/
theorem existsAvoiding_mono_alpha {α β n k r : ℕ} (hαβ : α ≤ β)
    (h : ExistsAvoiding α n k r) : ExistsAvoiding β n k r := by
  rcases h with ⟨w, hw⟩
  refine ⟨Fin.castLE hαβ ∘ w, ?_⟩
  exact (avoids_comp_injective w (Fin.castLE_injective hαβ)).2 hw

/-- Any `α`-letter avoiding word witnesses `ExistsAvoidingAny`. -/
theorem existsAvoidingAny_of_existsAvoiding {α n k r : ℕ}
    (h : ExistsAvoiding α n k r) : ExistsAvoidingAny n k r := by
  rcases h with ⟨w, hw⟩
  exact ⟨Fin α, w, hw⟩

/-- `M` is the exact Burcroff threshold `N_α(k, r)`: there exists an `α`-ary avoiding word
of length `M - 1`, and no `α`-ary avoiding word of length `M` (with `M ≥ 1`). -/
def IsExactThreshold (α k r M : ℕ) : Prop :=
  1 ≤ M ∧ ExistsAvoiding α (M - 1) k r ∧ ¬ ExistsAvoiding α M k r

/-- `M` is the exact alphabet-free threshold `N_any(k, r)`. -/
def IsExactThresholdAny (k r M : ℕ) : Prop :=
  1 ≤ M ∧ ExistsAvoidingAny (M - 1) k r ∧ ¬ ExistsAvoidingAny M k r

/-- Full characterization: `IsExactThreshold α k r M` holds iff `ExistsAvoiding α n k r ↔ n < M`
for every `n` (and `1 ≤ M`). -/
theorem isExactThreshold_iff_forall {α k r M : ℕ} :
    IsExactThreshold α k r M ↔ 1 ≤ M ∧ ∀ n, ExistsAvoiding α n k r ↔ n < M := by
  constructor
  · rintro ⟨hM, hpred, hnone⟩
    refine ⟨hM, fun n => ⟨fun hn => ?_, fun hlt => existsAvoiding_of_le (by omega) hpred⟩⟩
    by_contra hge
    exact hnone (existsAvoiding_of_le (by omega) hn)
  · rintro ⟨hM, hall⟩
    exact ⟨hM, (hall (M - 1)).2 (by omega), fun h => by have := (hall M).1 h; omega⟩

/-- Full characterization for the alphabet-free threshold. -/
theorem isExactThresholdAny_iff_forall {k r M : ℕ} :
    IsExactThresholdAny k r M ↔ 1 ≤ M ∧ ∀ n, ExistsAvoidingAny n k r ↔ n < M := by
  constructor
  · rintro ⟨hM, hpred, hnone⟩
    refine ⟨hM, fun n => ⟨fun hn => ?_, fun hlt => existsAvoidingAny_of_le (by omega) hpred⟩⟩
    by_contra hge
    exact hnone (existsAvoidingAny_of_le (by omega) hn)
  · rintro ⟨hM, hall⟩
    exact ⟨hM, (hall (M - 1)).2 (by omega), fun h => by have := (hall M).1 h; omega⟩

/-- Uniqueness of the exact threshold `N_α(k, r)`. -/
theorem isExactThreshold_unique {α k r M₁ M₂ : ℕ}
    (h₁ : IsExactThreshold α k r M₁) (h₂ : IsExactThreshold α k r M₂) : M₁ = M₂ := by
  have hf₁ := (isExactThreshold_iff_forall.1 h₁).2
  have hf₂ := (isExactThreshold_iff_forall.1 h₂).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁.2.2 ((hf₂ M₁).2 hlt)
  · exact h₂.2.2 ((hf₁ M₂).2 hgt)

/-- Uniqueness of the exact alphabet-free threshold `N_any(k, r)`. -/
theorem isExactThresholdAny_unique {k r M₁ M₂ : ℕ}
    (h₁ : IsExactThresholdAny k r M₁) (h₂ : IsExactThresholdAny k r M₂) : M₁ = M₂ := by
  have hf₁ := (isExactThresholdAny_iff_forall.1 h₁).2
  have hf₂ := (isExactThresholdAny_iff_forall.1 h₂).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁.2.2 ((hf₂ M₁).2 hlt)
  · exact h₂.2.2 ((hf₁ M₂).2 hgt)

/-- The Burcroff function `N_α(k, r)`: least length `n` with no `α`-ary `(k, r)`-avoiding word. -/
noncomputable def burcroffN (α k r : ℕ) : ℕ :=
  sInf {n : ℕ | ¬ ExistsAvoiding α n k r}

/-- The alphabet-free Burcroff function `N_any(k, r)`. -/
noncomputable def burcroffNAny (k r : ℕ) : ℕ :=
  sInf {n : ℕ | ¬ ExistsAvoidingAny n k r}

theorem burcroffN_eq_of_isExactThreshold {α k r M : ℕ}
    (h : IsExactThreshold α k r M) : burcroffN α k r = M := by
  have hf := (isExactThreshold_iff_forall.1 h).2
  unfold burcroffN
  apply le_antisymm
  · exact Nat.sInf_le h.2.2
  · exact le_csInf ⟨M, h.2.2⟩ fun n hn => by
      by_contra hlt
      exact hn ((hf n).2 (by omega))

theorem burcroffNAny_eq_of_isExactThresholdAny {k r M : ℕ}
    (h : IsExactThresholdAny k r M) : burcroffNAny k r = M := by
  have hf := (isExactThresholdAny_iff_forall.1 h).2
  unfold burcroffNAny
  apply le_antisymm
  · exact Nat.sInf_le h.2.2
  · exact le_csInf ⟨M, h.2.2⟩ fun n hn => by
      by_contra hlt
      exact hn ((hf n).2 (by omega))

theorem le_burcroffN_of_existsAvoiding {α n k r : ℕ}
    (hfin : ∃ N, ¬ ExistsAvoiding α N k r) (h : ExistsAvoiding α n k r) :
    n + 1 ≤ burcroffN α k r := by
  unfold burcroffN
  refine le_csInf hfin fun m hm => ?_
  by_contra hlt
  exact hm (existsAvoiding_of_le (by omega) h)

theorem burcroffN_le_of_not_existsAvoiding {α n k r : ℕ}
    (h : ¬ ExistsAvoiding α n k r) : burcroffN α k r ≤ n :=
  Nat.sInf_le h

/-- On a unary alphabet (`α = 1`), `N_1(k, r) = k` for all `k ≥ 1` and `r ≥ 2`.
This explains why Burcroff's alphabet-independence conjecture requires `α ≥ 2`. -/
theorem isExactThreshold_one {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    IsExactThreshold 1 k r k := by
  refine ⟨hk, ?_, ?_⟩
  · refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
    · rintro ⟨i, m, h, hm, _⟩
      have : k * 1 ≤ k * m := Nat.mul_le_mul_left k hm
      omega
    · rintro ⟨i, m, h, hm, hall⟩
      have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by
        intro heq; simp at heq
      apply hall ⟨0, by omega⟩ ⟨1, by omega⟩ h01
      funext p
      rfl
  · rintro ⟨w, hw⟩
    apply hw.1
    refine ⟨0, 1, by omega, le_rfl, fun a b => funext fun p => ?_⟩
    exact Subsingleton.elim _ _

end Thresholds

section EquivRelReduction

/-- Two blocks of length `m` starting at `i` are equivalent under `R` if they are
`R`-related at every offset `p : Fin m`. -/
def BlockEq {n : ℕ} (R : Fin n → Fin n → Prop) (i m : ℕ) {t : ℕ}
    (h : i + t * m ≤ n) (a b : Fin t) : Prop :=
  ∀ p : Fin m,
    R ⟨i + a.val * m + p.val, by
        have hj : a.val + 1 ≤ t := a.isLt
        have h1 : (a.val + 1) * m ≤ t * m := Nat.mul_le_mul_right m hj
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hp := p.isLt; omega⟩
      ⟨i + b.val * m + p.val, by
        have hj : b.val + 1 ≤ t := b.isLt
        have h1 : (b.val + 1) * m ≤ t * m := Nat.mul_le_mul_right m hj
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hp := p.isLt; omega⟩

/-- A relation `R` on `Fin n` has a `k`-power. -/
def HasPowerRel {n : ℕ} (k : ℕ) (R : Fin n → Fin n → Prop) : Prop :=
  ∃ (i m : ℕ) (h : i + k * m ≤ n), 1 ≤ m ∧
    ∀ a b : Fin k, BlockEq R i m h a b

/-- A relation `R` on `Fin n` has an `r`-antipower. -/
def HasAntipowerRel {n : ℕ} (r : ℕ) (R : Fin n → Fin n → Prop) : Prop :=
  ∃ (i m : ℕ) (h : i + r * m ≤ n), 1 ≤ m ∧
    ∀ a b : Fin r, a ≠ b → ¬ BlockEq R i m h a b

/-- A relation `R` on `Fin n` avoids `(k, r)`. -/
def AvoidsRel {n : ℕ} (k r : ℕ) (R : Fin n → Fin n → Prop) : Prop :=
  ¬ HasPowerRel k R ∧ ¬ HasAntipowerRel r R

/-- Every equivalence relation `R` on `Fin n` is realized as the kernel of an explicit
word `w : Fin n → Fin n` (mapping each position to the least element of its equivalence class). -/
theorem exists_word_of_equivRel {n : ℕ} (R : Fin n → Fin n → Prop) (hR : Equivalence R) :
    ∃ w : Fin n → Fin n, ∀ x y : Fin n, w x = w y ↔ R x y := by
  classical
  have hex : ∀ x : Fin n, ∃ m : ℕ, ∃ hm : m < n, R x ⟨m, hm⟩ :=
    fun x => ⟨x.val, x.isLt, hR.refl x⟩
  let f : Fin n → Fin n := fun x =>
    ⟨Nat.find (hex x), (Nat.find_spec (hex x)).1⟩
  refine ⟨f, fun x y => ?_⟩
  constructor
  · intro hxy
    have hval : Nat.find (hex x) = Nat.find (hex y) := congrArg Fin.val hxy
    have hx : R x (f x) := (Nat.find_spec (hex x)).2
    have hy : R y (f y) := (Nat.find_spec (hex y)).2
    rw [hxy] at hx
    exact hR.trans hx (hR.symm hy)
  · intro hxy
    apply Fin.ext
    dsimp [f]
    apply le_antisymm
    · apply Nat.find_min'
      exact ⟨(Nat.find_spec (hex y)).1, hR.trans hxy (Nat.find_spec (hex y)).2⟩
    · apply Nat.find_min'
      exact ⟨(Nat.find_spec (hex x)).1, hR.trans (hR.symm hxy) (Nat.find_spec (hex x)).2⟩

theorem avoidsRel_iff_avoids {n k r : ℕ} {A : Type*} (w : Fin n → A)
    (R : Fin n → Fin n → Prop) (heq : ∀ x y : Fin n, w x = w y ↔ R x y) :
    AvoidsRel k r R ↔ Avoids k r w := by
  have hblk : ∀ (i m t : ℕ) (h : i + t * m ≤ n) (a b : Fin t),
      BlockEq R i m h a b ↔ block w i m h a = block w i m h b := by
    intro i m t h a b
    rw [block_eq_iff]
    constructor <;> intro hall p
    · exact (heq _ _).2 (hall p)
    · exact (heq _ _).1 (hall p)
  have hp : HasPowerRel k R ↔ HasPower k w := by
    constructor <;> rintro ⟨i, m, h, hm, hall⟩ <;> refine ⟨i, m, h, hm, fun a b => ?_⟩
    · exact (hblk i m k h a b).1 (hall a b)
    · exact (hblk i m k h a b).2 (hall a b)
  have ha : HasAntipowerRel r R ↔ HasAntipower r w := by
    constructor <;> rintro ⟨i, m, h, hm, hall⟩ <;> refine ⟨i, m, h, hm, fun a b hab => ?_⟩
    · exact fun he => hall a b hab ((hblk i m r h a b).2 he)
    · exact fun he => hall a b hab ((hblk i m r h a b).1 he)
  unfold AvoidsRel Avoids
  rw [hp, ha]

/-- Any avoiding word over an arbitrary universe `Type*` can be realized over `Fin n`. -/
theorem avoids_implies_existsAvoiding_self {n k r : ℕ} {A : Type*}
    (w : Fin n → A) (hw : Avoids k r w) : ExistsAvoiding n n k r := by
  let R : Fin n → Fin n → Prop := fun x y => w x = w y
  have hR : Equivalence R := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  rcases exists_word_of_equivRel R hR with ⟨w', hw'⟩
  exact ⟨w', (avoids_iff_of_eq_iff w' w hw').2 hw⟩

/-- **Alphabet-Free Equivalence-Relation Reduction Theorem**:
a `(k, r)`-avoiding word of length `n` exists over some alphabet iff there exists an
equivalence relation on `Fin n` avoiding `(k, r)`. -/
theorem existsAvoidingAny_iff_equivRel {n k r : ℕ} :
    ExistsAvoidingAny n k r ↔
      ∃ R : Fin n → Fin n → Prop, Equivalence R ∧ AvoidsRel k r R := by
  constructor
  · rintro ⟨A, w, hw⟩
    let R : Fin n → Fin n → Prop := fun x y => w x = w y
    refine ⟨R, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩, ?_⟩
    exact (avoidsRel_iff_avoids w R fun _ _ => Iff.rfl).2 hw
  · rintro ⟨R, hR, hav⟩
    rcases exists_word_of_equivRel R hR with ⟨w, hw⟩
    exact ⟨Fin n, w, (avoidsRel_iff_avoids w R hw).1 hav⟩

/-- **Finite-Alphabet Cap Theorem**: a `(k, r)`-avoiding word of length `n` exists over
some alphabet iff one exists over `Fin n`. -/
theorem existsAvoidingAny_iff_fin_n {n k r : ℕ} :
    ExistsAvoidingAny n k r ↔ ExistsAvoiding n n k r := by
  constructor
  · rintro ⟨A, w, hw⟩
    exact avoids_implies_existsAvoiding_self w hw
  · exact existsAvoidingAny_of_existsAvoiding

end EquivRelReduction

section RGFReduction

/-- Canonical Restricted Growth Function (first-occurrence) property: every letter value `c`
strictly smaller than `f i` already appeared at some strictly earlier index `j < i`. -/
def IsRGF {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, ∀ c < f i, ∃ j : Fin n, j.val < i.val ∧ f j = c

/-- Every word `w : Fin n → A` has a canonical RGF `f : Fin n → ℕ` with the exact same
position-equality pattern. -/
theorem exists_rgf_eq_iff {n : ℕ} {A : Type*} (w : Fin n → A) :
    ∃ f : Fin n → ℕ, IsRGF f ∧ ∀ x y : Fin n, f x = f y ↔ w x = w y := by
  classical
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun x => Fin.elim0 x⟩
  | succ m ih =>
    let w0 : Fin m → A := fun i => w i.castSucc
    rcases ih w0 with ⟨f0, hf0_rgf, hf0_eq⟩
    -- Let `u` be the least natural number not in the range of `f0`
    have hbound : ∃ u : ℕ, ∀ j : Fin m, f0 j < u := by
      induction m with
      | zero => exact ⟨0, fun j => Fin.elim0 j⟩
      | succ m' ihm' =>
        -- Actually just take the sum or max over `Finset.univ`
        refine ⟨(Finset.univ.sup f0) + 1, fun j => ?_⟩
        exact Nat.lt_succ_of_le (Finset.le_sup (f := f0) (Finset.mem_univ j))
    let u : ℕ := Nat.find hbound
    have hu_gt : ∀ j : Fin m, f0 j < u := Nat.find_spec hbound
    have hu_surj : ∀ c < u, ∃ j : Fin m, f0 j = c := by
      intro c hc
      have hne : ¬ ∀ j : Fin m, f0 j < u - 1 := by
        have hlt : u - 1 < u := by omega
        exact Nat.find_min hbound hlt
      push Not at hne
      rcases hne with ⟨j0, hj0⟩
      have hfj0 : f0 j0 = u - 1 := by have := hu_gt j0; omega
      by_cases hceq : c = u - 1
      · exact ⟨j0, hfj0.trans hceq.symm⟩
      · have hclt : c < f0 j0 := by omega
        rcases hf0_rgf j0 c hclt with ⟨j1, _, hj1⟩
        exact ⟨j1, hj1⟩
    by_cases hex : ∃ j : Fin m, w j.castSucc = w (Fin.last m)
    · let jw := Classical.choose hex
      have hjw : w jw.castSucc = w (Fin.last m) := Classical.choose_spec hex
      let f : Fin (m + 1) → ℕ := Fin.snoc f0 (f0 jw)
      refine ⟨f, ?_, ?_⟩
      · intro i c hc
        refine Fin.lastCases ?_ ?_ i c hc
        · intro c hc
          simp only [f, Fin.snoc_last] at hc
          rcases hf0_rgf jw c hc with ⟨j1, _, hj1⟩
          exact ⟨j1.castSucc, j1.isLt, by simp [f, Fin.snoc_castSucc, hj1]⟩
        · intro i0 c hc
          simp only [f, Fin.snoc_castSucc] at hc
          rcases hf0_rgf i0 c hc with ⟨j1, hj1lt, hj1⟩
          exact ⟨j1.castSucc, hj1lt, by simp [f, Fin.snoc_castSucc, hj1]⟩
      · intro x y
        refine Fin.lastCases ?_ ?_ x <;> refine Fin.lastCases ?_ ?_ y
        · simp [f]
        · intro y0
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
          rw [hf0_eq jw y0]
          dsimp [w0]
          rw [hjw]
        · intro x0
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
          rw [hf0_eq x0 jw]
          dsimp [w0]
          rw [hjw]
        · intro y0 x0
          simp only [f, Fin.snoc_castSucc]
          exact hf0_eq x0 y0
    · let f : Fin (m + 1) → ℕ := Fin.snoc f0 u
      refine ⟨f, ?_, ?_⟩
      · intro i c hc
        refine Fin.lastCases ?_ ?_ i c hc
        · intro c hc
          simp only [f, Fin.snoc_last] at hc
          rcases hu_surj c hc with ⟨j1, hj1⟩
          exact ⟨j1.castSucc, j1.isLt, by simp [f, Fin.snoc_castSucc, hj1]⟩
        · intro i0 c hc
          simp only [f, Fin.snoc_castSucc] at hc
          rcases hf0_rgf i0 c hc with ⟨j1, hj1lt, hj1⟩
          exact ⟨j1.castSucc, hj1lt, by simp [f, Fin.snoc_castSucc, hj1]⟩
      · intro x y
        refine Fin.lastCases ?_ ?_ x <;> refine Fin.lastCases ?_ ?_ y
        · simp [f]
        · intro y0
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
          have h1 : u ≠ f0 y0 := ne_of_gt (hu_gt y0)
          have h2 : w (Fin.last m) ≠ w y0.castSucc := fun heq => hex ⟨y0, heq.symm⟩
          exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        · intro x0
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
          have h1 : f0 x0 ≠ u := ne_of_lt (hu_gt x0)
          have h2 : w x0.castSucc ≠ w (Fin.last m) := fun heq => hex ⟨x0, heq⟩
          exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        · intro y0 x0
          simp only [f, Fin.snoc_castSucc]
          exact hf0_eq x0 y0

/-- If `f` is an RGF with the same equality pattern as an `α`-letter word `w`, then every
value of `f` is strictly below `α`. -/
theorem rgf_lt_alpha_of_fin {α n : ℕ} (w : Fin n → Fin α) (f : Fin n → ℕ)
    (hf : IsRGF f) (heq : ∀ x y : Fin n, f x = f y ↔ w x = w y) :
    ∀ i : Fin n, f i < α := by
  classical
  intro i
  by_contra hge
  have hle : α ≤ f i := Nat.le_of_not_lt hge
  have hpre : ∀ c : Fin (α + 1), ∃ j : Fin n, f j = c.val := by
    intro c
    by_cases hceq : c.val = f i
    · exact ⟨i, hceq.symm⟩
    · have hclt : c.val < f i := by omega
      rcases hf i c.val hclt with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
  let g : Fin (α + 1) → Fin n := fun c => Classical.choose (hpre c)
  have hg : ∀ c : Fin (α + 1), f (g c) = c.val := fun c => Classical.choose_spec (hpre c)
  have hinj : Function.Injective (w ∘ g) := by
    intro c₁ c₂ hwc
    have hfc : f (g c₁) = f (g c₂) := (heq (g c₁) (g c₂)).2 hwc
    exact Fin.ext ((hg c₁).symm.trans (hfc.trans (hg c₂)))
  have hcard := Fintype.card_le_of_injective (w ∘ g) hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- **Alphabet-Free RGF Reduction**: avoiding words over any alphabet correspond to
avoiding canonical Restricted Growth Functions. -/
theorem existsAvoidingAny_iff_rgf {n k r : ℕ} :
    ExistsAvoidingAny n k r ↔ ∃ f : Fin n → ℕ, IsRGF f ∧ Avoids k r f := by
  constructor
  · rintro ⟨A, w, hw⟩
    rcases exists_rgf_eq_iff w with ⟨f, hrgf, heq⟩
    exact ⟨f, hrgf, (avoids_iff_of_eq_iff f w heq).2 hw⟩
  · rintro ⟨f, _, hav⟩
    exact ⟨ℕ, f, hav⟩

/-- **Bounded-Alphabet RGF Reduction**: `α`-ary avoiding words correspond to avoiding RGFs
with all values strictly below `α`. -/
theorem existsAvoiding_iff_rgf {α n k r : ℕ} :
    ExistsAvoiding α n k r ↔
      ∃ f : Fin n → ℕ, IsRGF f ∧ (∀ i : Fin n, f i < α) ∧ Avoids k r f := by
  constructor
  · rintro ⟨w, hw⟩
    rcases exists_rgf_eq_iff w with ⟨f, hrgf, heq⟩
    exact ⟨f, hrgf, rgf_lt_alpha_of_fin w f hrgf heq, (avoids_iff_of_eq_iff f w heq).2 hw⟩
  · rintro ⟨f, _, hlt, hav⟩
    let w : Fin n → Fin α := fun i => ⟨f i, hlt i⟩
    refine ⟨w, (avoids_iff_of_eq_iff w f ?_).2 hav⟩
    intro x y
    exact Fin.ext_iff

end RGFReduction

section MasterSandwich

/-- **General Alphabet-Threshold Sandwich**: if an `α₀`-ary avoiding word of length `M - 1`
exists and NO avoiding word of length `M` exists over ANY alphabet, then `N_α(k, r) = M`
for every alphabet size `α ≥ α₀` (and `N_any(k, r) = M`). -/
theorem burcroff_threshold_sandwich_from {α₀ k r M : ℕ}
    (hM : 1 ≤ M)
    (hlow : ExistsAvoiding α₀ (M - 1) k r)
    (hhigh : ¬ ExistsAvoidingAny M k r) :
    (∀ α : ℕ, α₀ ≤ α → IsExactThreshold α k r M) ∧ IsExactThresholdAny k r M := by
  refine ⟨fun α hα => ?_, ⟨hM, existsAvoidingAny_of_existsAvoiding hlow, hhigh⟩⟩
  exact ⟨hM, existsAvoiding_mono_alpha hα hlow,
    fun h => hhigh (existsAvoidingAny_of_existsAvoiding h)⟩

/-- **Burcroff Alphabet-Independence Sandwich** (`α₀ = 2`): a binary avoiding word of length
`M - 1` together with an alphabet-free refutation at length `M` proves `N_α(k, r) = M`
simultaneously for EVERY alphabet size `α ≥ 2`. -/
theorem burcroff_independence_sandwich {k r M : ℕ}
    (hM : 1 ≤ M)
    (hbin : ExistsAvoiding 2 (M - 1) k r)
    (hany : ¬ ExistsAvoidingAny M k r) :
    (∀ α : ℕ, 2 ≤ α → IsExactThreshold α k r M) ∧ IsExactThresholdAny k r M :=
  burcroff_threshold_sandwich_from hM hbin hany

end MasterSandwich

section FiniteExistence

/-- **Fici–Restivo–Silva–Zamboni Finite Existence Theorem** (arbitrary alphabet):
for all `k ≥ 2` and `r ≥ 2`, there exists a word length `N` such that no word of length `N`
over any alphabet avoids both `k`-powers and `r`-antipowers. -/
theorem exists_not_existsAvoidingAny {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    ∃ N : ℕ, ¬ ExistsAvoidingAny N k r := by
  classical
  let B : ℕ := r * r
  let M : ℕ := k * r * B
  let N : ℕ := r * (M + B)
  refine ⟨N, ?_⟩
  rintro ⟨A, w, hw⟩
  have hB_pos : 1 ≤ B := by
    have : 2 * 2 ≤ r * r := Nat.mul_le_mul hr hr
    dsimp only [B]; omega
  have hM_pos : 1 ≤ M := by
    have hkr : 2 * 2 ≤ k * r := Nat.mul_le_mul hk hr
    have hM4 : 4 * 1 ≤ k * r * B := Nat.mul_le_mul hkr hB_pos
    dsimp only [M]; omega
  have hfit : ∀ j : Fin (B + 1), 0 + r * (M + j.val) ≤ N := by
    intro j
    have hj : M + j.val ≤ M + B := Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) M
    have hrm : r * (M + j.val) ≤ r * (M + B) := Nat.mul_le_mul_left r hj
    simpa [N] using hrm
  have hstep : ∀ j : Fin (B + 1),
      ∃ p : Fin r × Fin r, p.1.val < p.2.val ∧
        block w 0 (M + j.val) (hfit j) p.1 = block w 0 (M + j.val) (hfit j) p.2 := by
    intro j
    have hm_pos : 1 ≤ M + j.val := by omega
    have hnot : ¬ ∀ a b : Fin r, a ≠ b →
        block w 0 (M + j.val) (hfit j) a ≠ block w 0 (M + j.val) (hfit j) b := fun hall =>
      hw.2 ⟨0, M + j.val, hfit j, hm_pos, hall⟩
    push Not at hnot
    rcases hnot with ⟨a, b, hab, heq⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨(a, b), hlt, heq⟩
    · exact ⟨(b, a), hgt, heq.symm⟩
  let f : Fin (B + 1) → Fin r × Fin r := fun j => Classical.choose (hstep j)
  have hf : ∀ j : Fin (B + 1), (f j).1.val < (f j).2.val ∧
      block w 0 (M + j.val) (hfit j) (f j).1 = block w 0 (M + j.val) (hfit j) (f j).2 :=
    fun j => Classical.choose_spec (hstep j)
  have hcard : Fintype.card (Fin r × Fin r) < Fintype.card (Fin (B + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, B]
    omega
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨j₁, j₂, hjne, hfeq⟩
  have horient : ∃ (i₁ i₂ : Fin (B + 1)), i₁.val < i₂.val ∧ f i₁ = f i₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
    · exact ⟨j₁, j₂, hlt, hfeq⟩
    · exact ⟨j₂, j₁, hgt, hfeq.symm⟩
  rcases horient with ⟨i₁, i₂, hi_lt, hfi⟩
  let a : Fin r := (f i₁).1
  let b : Fin r := (f i₁).2
  have hab : a.val < b.val := (hf i₁).1
  have hblk₁ : block w 0 (M + i₁.val) (hfit i₁) a = block w 0 (M + i₁.val) (hfit i₁) b :=
    (hf i₁).2
  have hblk₂ : block w 0 (M + i₂.val) (hfit i₂) a = block w 0 (M + i₂.val) (hfit i₂) b := by
    have h2 := (hf i₂).2
    rw [← hfi] at h2
    exact h2
  let m₁ : ℕ := M + i₁.val
  let m₂ : ℕ := M + i₂.val
  let d : ℕ := b.val - a.val
  let Δ : ℕ := m₂ - m₁
  let p : ℕ := d * Δ
  let s : ℕ := a.val * m₂ + d * m₁
  have hm₁₂ : m₁ < m₂ := by dsimp only [m₁, m₂]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hΔ_le : Δ ≤ B := by
    have hi₂ : i₂.val ≤ B := Nat.le_of_lt_succ i₂.isLt
    dsimp only [Δ, m₁, m₂]; omega
  have hd_pos : 1 ≤ d := by dsimp only [d]; omega
  have hd_lt : d < r := by have hb := b.isLt; dsimp only [d]; omega
  have hp_pos : 1 ≤ p := Nat.succ_le_of_lt (Nat.mul_pos hd_pos hΔ_pos)
  have had_le : a.val + (k - 1) * d ≤ k * r := by
    have ha_le : a.val ≤ r := le_of_lt a.isLt
    have hd_le : d ≤ r := le_of_lt hd_lt
    have h1 : (k - 1) * d ≤ (k - 1) * r := Nat.mul_le_mul_left (k - 1) hd_le
    have h2 : r + (k - 1) * r = k * r := by
      have : 1 + (k - 1) = k := by omega
      calc r + (k - 1) * r = 1 * r + (k - 1) * r := by rw [Nat.one_mul]
        _ = (1 + (k - 1)) * r := (Nat.add_mul 1 (k - 1) r).symm
        _ = k * r := by rw [this]
    omega
  have hbound_m₁ : (a.val + (k - 1) * d) * Δ ≤ m₁ := by
    have h1 : (a.val + (k - 1) * d) * Δ ≤ (k * r) * B := Nat.mul_le_mul had_le hΔ_le
    dsimp only [m₁, M]; omega
  have hkp_le_m₁ : (k - 1) * p ≤ m₁ := by
    have h1 : (k - 1) * p = ((k - 1) * d) * Δ := by dsimp only [p]; rw [Nat.mul_assoc]
    have h2 : ((k - 1) * d) * Δ ≤ (a.val + (k - 1) * d) * Δ :=
      Nat.mul_le_mul_right Δ (Nat.le_add_left _ _)
    omega
  have hdm₂ : d * m₁ + p = d * m₂ := by
    dsimp only [p]
    rw [← Nat.mul_add]
    congr 1
    dsimp only [Δ]; omega
  have hbm₂ : a.val * m₂ + d * m₂ = b.val * m₂ := by
    rw [← Nat.add_mul]
    congr 1
    dsimp only [d]; omega
  have hkp : k * p = p + (k - 1) * p := by
    have : 1 + (k - 1) = k := by omega
    calc k * p = (1 + (k - 1)) * p := by rw [this]
      _ = 1 * p + (k - 1) * p := Nat.add_mul 1 (k - 1) p
      _ = p + (k - 1) * p := by rw [Nat.one_mul]
  have hskp_eq : s + k * p = b.val * m₂ + (k - 1) * p := by
    dsimp only [s]
    omega
  have hrm₂ : r * m₂ ≤ N := by simpa [m₂] using hfit i₂
  have ha1 : a.val * m₂ + m₂ ≤ r * m₂ := by
    simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right m₂ a.isLt
  have hb1 : b.val * m₂ + m₂ ≤ r * m₂ := by
    simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right m₂ b.isLt
  have hskp_le : s + k * p ≤ N := by omega
  apply hw.1
  rw [hasPower_iff_adj (by omega : 1 ≤ k)]
  refine ⟨s, p, hskp_le, hp_pos, fun t ht => ?_⟩
  have hq₁_lt : a.val * Δ + t < m₁ := by
    have h1 : (a.val + (k - 1) * d) * Δ = a.val * Δ + (k - 1) * p := by
      dsimp only [p]; rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have ht_lt_m₂ : t < m₂ := by omega
  have heq₁ := congrFun hblk₁ ⟨a.val * Δ + t, hq₁_lt⟩
  have heq₂ := congrFun hblk₂ ⟨t, ht_lt_m₂⟩
  dsimp [block] at heq₁ heq₂
  have ham₂ : a.val * m₁ + a.val * Δ = a.val * m₂ := by
    rw [← Nat.mul_add]; congr 1; dsimp only [Δ]; omega
  have hbm₁ : b.val * m₁ = a.val * m₁ + d * m₁ := by
    rw [← Nat.add_mul]; congr 1; dsimp only [d]; omega
  have hidx_a₁ : a.val * m₂ + t = 0 + a.val * m₁ + (a.val * Δ + t) := by omega
  have hidx_b₁ : 0 + b.val * m₁ + (a.val * Δ + t) = s + t := by dsimp only [s]; omega
  have hidx_a₂ : a.val * m₂ + t = 0 + a.val * m₂ + t := by omega
  have hidx_b₂ : 0 + b.val * m₂ + t = s + t + p := by dsimp only [s]; omega
  have hw_x : w ⟨a.val * m₂ + t, by omega⟩ = w ⟨s + t, by omega⟩ :=
    (congrArg w (Fin.ext hidx_a₁)).trans (heq₁.trans (congrArg w (Fin.ext hidx_b₁)))
  have hw_y : w ⟨a.val * m₂ + t, by omega⟩ = w ⟨s + t + p, by omega⟩ :=
    (congrArg w (Fin.ext hidx_a₂)).trans (heq₂.trans (congrArg w (Fin.ext hidx_b₂)))
  exact (congrArg w (Fin.ext rfl)).trans (hw_x.symm.trans (hw_y.trans (congrArg w (Fin.ext rfl))))

/-- For every alphabet size `α` and `k ≥ 2, r ≥ 2`, some word length admits no `α`-ary
`(k, r)`-avoiding word. -/
theorem exists_not_existsAvoiding {α k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    ∃ N : ℕ, ¬ ExistsAvoiding α N k r := by
  rcases exists_not_existsAvoidingAny hk hr with ⟨N, hN⟩
  exact ⟨N, fun h => hN (existsAvoidingAny_of_existsAvoiding h)⟩

/-- Unconditional lower bound on `burcroffN α k r` for `k ≥ 2, r ≥ 2` from an avoiding word. -/
theorem le_burcroffN_of_existsAvoiding_ge2 {α n k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (h : ExistsAvoiding α n k r) : n + 1 ≤ burcroffN α k r :=
  le_burcroffN_of_existsAvoiding (exists_not_existsAvoiding hk hr) h

/-- Unconditional lower bound on `burcroffNAny k r` for `k ≥ 2, r ≥ 2` from an avoiding word. -/
theorem le_burcroffNAny_of_existsAvoidingAny_ge2 {n k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (h : ExistsAvoidingAny n k r) : n + 1 ≤ burcroffNAny k r := by
  unfold burcroffNAny
  refine le_csInf (exists_not_existsAvoidingAny hk hr) fun m hm => ?_
  by_contra hlt
  exact hm (existsAvoidingAny_of_le (by omega) h)

end FiniteExistence

end BurcroffAntipower
