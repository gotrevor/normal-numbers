/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SquareWindow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Robust choices: the tree behind `TopDimension.JointSetCellsGrow` (integer part)

Lane E, lap 10.

A **node** is an `x`-cell `X` at depth `n` and a `y`-cell `Y` at depth `n - 1` (`Node n X Y`):
`X` and `Y` are free, `X` starts with the 20-bit prefix `P` (so the multiplier `w = x ≈ 0.5202`
is pinned to a cell of width `2^(-20)`), and the look-ahead
`t = X² / 2^(n+1) - Y` lies in `[1/64, 20/64)`.  Then `x²` lies in the `y`-cell for every `x` of
the `x`-cell (`node_cell`).

A child appends `s` bits `h` to `X` and `s` bits `j` to `Y`:
`t' = 2^s t + w h - j - (h / 2^(n+1)) (1 - h / 2^s)`.

* `chk`: a checker on boxes `t ∈ [a, a + 1) / 2^p`: some block length `s ≤ p - 3` has two blocks
  `h` (free, leading bit `0`) whose child box lies in the target again, or else both halves of
  the box pass.  `cert` (`native_decide`): every box `a ∈ [16, 320)` at `p = 10` passes with at most
  eight halvings (546 leaves, `s ≤ 14`).
* `node_step`: **every node has two children with distinct `x`-cells, at most 15 bits deeper.**
  No carry from below can break it: the box is the whole range of the unknown low bits.
* `node_root`: the tree is not empty (`n = 40`).

Why variable block length: with a fixed block length the bad boxes (fewer than two children) have
density about `10^(-4)` at 16 bits and never vanish (`experiments/ruler_zero/probe10_robust.js`);
with the block length chosen per box they are gone.  Control: the resonant multiplier `w = 1/2`
fails the same check (`experiments/ruler_zero/probe10_tree.py control`).
-/

namespace NormalNumbers.BorelClass.TopGrow

open NormalNumbers.BorelClass.SquareWindow

/-- The 20-bit prefix of `x` (`x ≈ 0.5202`). -/
def P : ℕ := 0b10000101001010101010

/-- The root `x`-cell, depth `40`. -/
def X0 : ℕ := 0b1000010100101010101000001010101010001010

/-- The root `y`-cell, depth `39`: `X0² / 2^41`. -/
def Y0 : ℕ := 0b010001010100010101010010000010100101000

/-- The multiplier box at precision `p ≤ 20`: `⌊w 2^p⌋` for every `w` in the prefix cell. -/
def bOf (p : ℕ) : ℕ := P / 2 ^ (20 - p)

/-- The child `(h, j)` of block length `s` maps the box `a` at precision `p` into the target
`[1/64, 20/64)`. -/
def OkChild (a p s h j : ℕ) : Prop :=
  Free h ∧ h < 2 ^ (s - 1) ∧ Free j ∧ j < 2 ^ (s - 1) ∧
    2 ^ (p - 6) + j * 2 ^ p + 1 ≤ 2 ^ s * a + h * bOf p ∧
    2 ^ s * a + h * bOf p + 2 ^ s + h ≤ 20 * 2 ^ (p - 6) + j * 2 ^ p

/-- Boolean form of `∃ j, OkChild a p s h j` (the only candidate is `j = ⌊(c₀ - 1) / 2^p⌋`). -/
def okChild (a p s h : ℕ) : Bool :=
  let c0 := 2 ^ s * a + h * bOf p
  let j := (c0 - 1) / 2 ^ p
  freeB h && decide (h < 2 ^ (s - 1)) && freeB j && decide (j < 2 ^ (s - 1)) &&
    decide (2 ^ (p - 6) + j * 2 ^ p + 1 ≤ c0) &&
    decide (c0 + 2 ^ s + h ≤ 20 * 2 ^ (p - 6) + j * 2 ^ p)

/-- Block length `s` has two good blocks for the box `a` at precision `p`. -/
def tryS (a p s : ℕ) : Bool :=
  decide (2 ≤ ((List.range (2 ^ (s - 1))).filter (okChild a p s)).length)

/-- Some block length `2 ≤ s ≤ p - 3` has two good blocks. -/
def tryBox (a p : ℕ) : Bool := (List.range (p - 4)).any fun i => tryS a p (i + 2)

/-- The checker: the box passes, or (with fuel) both of its halves do. -/
def chk : ℕ → ℕ → ℕ → Bool
  | 0, a, p => tryBox a p
  | fuel + 1, a, p => tryBox a p || (chk fuel (2 * a) (p + 1) && chk fuel (2 * a + 1) (p + 1))

/-- **The certificate**: every box `a ∈ [16, 320)` at precision `10` passes with fuel `8`. -/
theorem cert : (List.range 304).all (fun i => chk 8 (i + 16) 10) = true := by
  native_decide

/-- A node of the tree: see the module docstring. -/
structure Node (n X Y : ℕ) : Prop where
  hn : 40 ≤ n
  fX : Free X
  fY : Free Y
  pre : X / 2 ^ (n - 20) = P
  lo : (64 * Y + 1) * 2 ^ (n - 5) ≤ X * X
  hi : X * X < (64 * Y + 20) * 2 ^ (n - 5)

/-- Appending a free block with leading bit `0` to a free number keeps it free. -/
theorem free_append {X h s : ℕ} (hX : Free X) (hh : Free h) (hlt : h < 2 ^ (s - 1)) (_hs : 1 ≤ s) :
    Free (X * 2 ^ s + h) := by
  have hlt' : h < 2 ^ s :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hbit : h.testBit (s - 1) = false := Nat.testBit_eq_false_of_lt hlt
  rw [free_iff_testBit] at hX hh ⊢
  rintro i ⟨h1, h2⟩
  rw [mul_comm, Nat.testBit_two_pow_mul_add _ hlt'] at h1 h2
  by_cases hi : i + 1 < s
  · rw [if_pos (by omega)] at h1
    rw [if_pos hi] at h2
    exact hh i ⟨h1, h2⟩
  · by_cases hi' : i < s
    · have e : i = s - 1 := by omega
      rw [if_pos hi', e, hbit] at h1
      exact Bool.false_ne_true h1
    · rw [if_neg hi'] at h1
      rw [if_neg (by omega), show i + 1 - s = (i - s) + 1 by omega] at h2
      exact hX (i - s) ⟨h1, h2⟩

theorem okChild_sound {a p s h : ℕ} (hc : okChild a p s h = true) : ∃ j, OkChild a p s h j := by
  unfold okChild at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, freeB_iff] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  exact ⟨_, h1, h2, h3, h4, h5, h6⟩

/-- `X / D = P` as two inequalities. -/
theorem bounds_of_div_eq {X D P : ℕ} (hD : 0 < D) (h : X / D = P) :
    P * D ≤ X ∧ X + 1 ≤ (P + 1) * D := by
  subst h
  refine ⟨Nat.div_mul_le_self X D, ?_⟩
  have h1 := Nat.div_add_mod X D
  have h2 := Nat.mod_lt X hD
  have h3 : (X / D + 1) * D = D * (X / D) + D := by ring
  omega

private theorem child_lo {A M T G X Y R a b h j N2 : ℕ} (hTM : T * M = N2) (hG : 64 * G = T)
    (hR : X * X = Y * N2 + R) (ha : a * M ≤ R) (hb : b * M ≤ 2 * X)
    (hc : G + j * T + 1 ≤ A * a + h * b) :
    (64 * (Y * A + j) + 1) * (A * M * G) ≤ (X * A + h) * (X * A + h) := by
  subst hTM hG
  have hc' : G + j * (64 * G) ≤ A * a + h * b := by omega
  have e : (X * A + h) * (X * A + h) = A * A * (X * X) + A * h * (2 * X) + h * h := by ring
  calc (64 * (Y * A + j) + 1) * (A * M * G)
      = A * M * (A * Y * (64 * G) + (G + j * (64 * G))) := by ring
    _ ≤ A * M * (A * Y * (64 * G) + (A * a + h * b)) := by gcongr
    _ = A * A * (Y * (64 * G * M) + a * M) + A * h * (b * M) := by ring
    _ ≤ A * A * (Y * (64 * G * M) + R) + A * h * (2 * X) := by gcongr
    _ = A * A * (X * X) + A * h * (2 * X) := by rw [hR]
    _ ≤ (X * A + h) * (X * A + h) := by rw [e]; exact Nat.le_add_right _ _

private theorem child_hi {A M T G X Y R a b h j N2 : ℕ} (hA : 0 < A) (hhA : h ≤ A)
    (hTM : T * M = N2) (hG : 64 * G = T) (hR : X * X = Y * N2 + R) (ha : R + 1 ≤ (a + 1) * M)
    (hb : 2 * X + 2 ≤ (b + 1) * M) (hc : A * a + h * b + A + h ≤ 20 * G + j * T) :
    (X * A + h) * (X * A + h) < (64 * (Y * A + j) + 20) * (A * M * G) := by
  subst hTM hG
  have hhh : h * h ≤ A * h := Nat.mul_le_mul_right h hhA
  have e : (X * A + h) * (X * A + h) = A * A * (X * X) + A * h * (2 * X) + h * h := by ring
  have e' : A * A * (X * X + 1) + A * h * (2 * X + 2)
      = A * A * (X * X) + A * h * (2 * X) + A * A + 2 * (A * h) := by ring
  have h1 : (X * A + h) * (X * A + h) + A * A ≤ A * A * (X * X + 1) + A * h * (2 * X + 2) := by
    rw [e, e']; omega
  have h2 : A * A * (X * X + 1) + A * h * (2 * X + 2)
      ≤ A * M * (A * Y * (64 * G) + (A * a + h * b + A + h)) := by
    calc A * A * (X * X + 1) + A * h * (2 * X + 2)
        = A * A * (Y * (64 * G * M) + (R + 1)) + A * h * (2 * X + 2) := by rw [hR]; ring
      _ ≤ A * A * (Y * (64 * G * M) + (a + 1) * M) + A * h * ((b + 1) * M) := by gcongr
      _ = A * M * (A * Y * (64 * G) + (A * a + h * b + A + h)) := by ring
  have h3 : A * M * (A * Y * (64 * G) + (A * a + h * b + A + h))
      ≤ (64 * (Y * A + j) + 20) * (A * M * G) := by
    calc A * M * (A * Y * (64 * G) + (A * a + h * b + A + h))
        ≤ A * M * (A * Y * (64 * G) + (20 * G + j * (64 * G))) := by gcongr
      _ = (64 * (Y * A + j) + 20) * (A * M * G) := by ring
  have hAA : 0 < A * A := Nat.mul_pos hA hA
  exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_add_of_pos_right hAA) h1) (h2.trans h3)

/-- The arithmetic of one step: a good child of a node whose look-ahead lies in the box is a
node. -/
theorem node_child {n X Y R a p s h j : ℕ} (hN : Node n X Y) (hp : 10 ≤ p) (hp' : p ≤ 18)
    (hs : 2 ≤ s) (hs' : s + 3 ≤ p) (hR : X * X = Y * 2 ^ (n + 1) + R)
    (ha : a * 2 ^ (n + 1 - p) ≤ R) (ha' : R < (a + 1) * 2 ^ (n + 1 - p))
    (hc : OkChild a p s h j) : Node (n + s) (X * 2 ^ s + h) (Y * 2 ^ s + j) := by
  obtain ⟨hn, fX, fY, pre, -, -⟩ := hN
  obtain ⟨fh, hh, fj, hj, hlo, hhi⟩ := hc
  have hhs : h < 2 ^ s := lt_of_lt_of_le hh (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hTM : 2 ^ p * 2 ^ (n + 1 - p) = 2 ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  have hG : 64 * 2 ^ (p - 6) = 2 ^ p := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
  have hE : 2 ^ (n + s - 5) = 2 ^ s * 2 ^ (n + 1 - p) * 2 ^ (p - 6) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hM : 2 ^ (n + 1 - p) = 2 * 2 ^ (20 - p) * 2 ^ (n - 20) := by
    rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
  obtain ⟨hX1, hX2⟩ := bounds_of_div_eq (by positivity) pre
  have hb1 : bOf p * 2 ^ (20 - p) ≤ P := Nat.div_mul_le_self P _
  have hb2 : P + 1 ≤ (bOf p + 1) * 2 ^ (20 - p) :=
    (bounds_of_div_eq (X := P) (D := 2 ^ (20 - p)) (by positivity) rfl).2
  have hbl : bOf p * 2 ^ (n + 1 - p) ≤ 2 * X := by
    calc bOf p * 2 ^ (n + 1 - p) = 2 * (bOf p * 2 ^ (20 - p) * 2 ^ (n - 20)) := by rw [hM]; ring
      _ ≤ 2 * (P * 2 ^ (n - 20)) := by gcongr
      _ ≤ 2 * X := by gcongr
  have hbu : 2 * X + 2 ≤ (bOf p + 1) * 2 ^ (n + 1 - p) := by
    calc 2 * X + 2 = 2 * (X + 1) := by ring
      _ ≤ 2 * ((P + 1) * 2 ^ (n - 20)) := by gcongr
      _ ≤ 2 * ((bOf p + 1) * 2 ^ (20 - p) * 2 ^ (n - 20)) := by gcongr
      _ = (bOf p + 1) * 2 ^ (n + 1 - p) := by rw [hM]; ring
  refine ⟨by omega, free_append fX fh hh (by omega), free_append fY fj hj (by omega), ?_, ?_, ?_⟩
  · rw [show n + s - 20 = s + (n - 20) by omega, pow_add, ← Nat.div_div_eq_div_mul, mul_comm X,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hhs, add_zero]
    exact pre
  · rw [hE]
    exact child_lo hTM hG hR ha hbl hlo
  · rw [hE]
    exact child_hi (by positivity) hhs.le hTM hG hR (Nat.succ_le_of_lt ha') hbu hhi

/-- The conclusion of a step, as a predicate on the node. -/
def HasTwo (n X Y : ℕ) : Prop :=
  ∃ s h₁ h₂ j₁ j₂, 1 ≤ s ∧ s ≤ 15 ∧ h₁ ≠ h₂ ∧ h₁ < 2 ^ s ∧ h₂ < 2 ^ s ∧ j₁ < 2 ^ s ∧ j₂ < 2 ^ s ∧
    Node (n + s) (X * 2 ^ s + h₁) (Y * 2 ^ s + j₁) ∧ Node (n + s) (X * 2 ^ s + h₂) (Y * 2 ^ s + j₂)

theorem tryS_sound {a p s : ℕ} (h : tryS a p s = true) :
    ∃ h₁ h₂ j₁ j₂, h₁ ≠ h₂ ∧ OkChild a p s h₁ j₁ ∧ OkChild a p s h₂ j₂ := by
  unfold tryS at h
  rw [decide_eq_true_eq] at h
  have hnd : ((List.range (2 ^ (s - 1))).filter (okChild a p s)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hmem : ∀ x ∈ (List.range (2 ^ (s - 1))).filter (okChild a p s), okChild a p s x = true :=
    fun x hx => (List.mem_filter.mp hx).2
  generalize (List.range (2 ^ (s - 1))).filter (okChild a p s) = l at h hnd hmem
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h
  · simp at h
  · obtain ⟨j₁, hj₁⟩ := okChild_sound (hmem x (by simp))
    obtain ⟨j₂, hj₂⟩ := okChild_sound (hmem y (by simp))
    have hne : x ≠ y := by
      intro e
      subst e
      simp at hnd
    exact ⟨x, y, j₁, j₂, hne, hj₁, hj₂⟩

theorem tryBox_sound {n X Y R a p : ℕ} (hN : Node n X Y) (hp : 10 ≤ p) (hp' : p ≤ 18)
    (hR : X * X = Y * 2 ^ (n + 1) + R) (ha : a * 2 ^ (n + 1 - p) ≤ R)
    (ha' : R < (a + 1) * 2 ^ (n + 1 - p)) (hc : tryBox a p = true) : HasTwo n X Y := by
  unfold tryBox at hc
  rw [List.any_eq_true] at hc
  obtain ⟨i, hi, hS⟩ := hc
  rw [List.mem_range] at hi
  obtain ⟨h₁, h₂, j₁, j₂, hne, c₁, c₂⟩ := tryS_sound hS
  have hpow : 2 ^ (i + 2 - 1) ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨i + 2, h₁, h₂, j₁, j₂, by omega, by omega, hne,
    lt_of_lt_of_le c₁.2.1 hpow, lt_of_lt_of_le c₂.2.1 hpow,
    lt_of_lt_of_le c₁.2.2.2.1 hpow, lt_of_lt_of_le c₂.2.2.2.1 hpow,
    node_child hN hp hp' (by omega) (by omega) hR ha ha' c₁,
    node_child hN hp hp' (by omega) (by omega) hR ha ha' c₂⟩

theorem chk_sound : ∀ (fuel a p : ℕ), chk fuel a p = true → 10 ≤ p → p + fuel ≤ 18 →
    ∀ {n X Y R : ℕ}, Node n X Y → X * X = Y * 2 ^ (n + 1) + R → a * 2 ^ (n + 1 - p) ≤ R →
      R < (a + 1) * 2 ^ (n + 1 - p) → HasTwo n X Y := by
  intro fuel
  induction fuel with
  | zero =>
    intro a p h hp hpf n X Y R hN hR ha ha'
    exact tryBox_sound hN hp (by omega) hR ha ha' h
  | succ f ih =>
    intro a p h hp hpf n X Y R hN hR ha ha'
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact tryBox_sound hN hp (by omega) hR ha ha' h
    · have hn := hN.hn
      have hM : 2 ^ (n + 1 - p) = 2 * 2 ^ (n + 1 - (p + 1)) := by
        rw [← pow_succ']; congr 1; omega
      rw [hM] at ha ha'
      by_cases hlt : R < (2 * a + 1) * 2 ^ (n + 1 - (p + 1))
      · refine ih (2 * a) (p + 1) h1 (by omega) (by omega) hN hR ?_ hlt
        calc 2 * a * 2 ^ (n + 1 - (p + 1)) = a * (2 * 2 ^ (n + 1 - (p + 1))) := by ring
          _ ≤ R := ha
      · refine ih (2 * a + 1) (p + 1) h2 (by omega) (by omega) hN hR (not_lt.mp hlt) ?_
        calc R < (a + 1) * (2 * 2 ^ (n + 1 - (p + 1))) := ha'
          _ = (2 * a + 1 + 1) * 2 ^ (n + 1 - (p + 1)) := by ring

/-- **Every node has two children with distinct `x`-cells, at most 15 bits deeper.** -/
theorem node_step {n X Y : ℕ} (hN : Node n X Y) : HasTwo n X Y := by
  have hn := hN.hn
  have hE : 2 ^ (n + 1) = 64 * 2 ^ (n - 5) := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
  have hE' : 2 ^ (n - 5) = 16 * 2 ^ (n + 1 - 10) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hlo := hN.lo
  have hhi := hN.hi
  have hYX : Y * 2 ^ (n + 1) ≤ X * X := by
    calc Y * 2 ^ (n + 1) = 64 * Y * 2 ^ (n - 5) := by rw [hE]; ring
      _ ≤ (64 * Y + 1) * 2 ^ (n - 5) := by gcongr; omega
      _ ≤ X * X := hlo
  obtain ⟨R, hR⟩ : ∃ R, X * X = Y * 2 ^ (n + 1) + R := ⟨X * X - Y * 2 ^ (n + 1), by omega⟩
  have hMpos : 0 < 2 ^ (n + 1 - 10) := by positivity
  obtain ⟨ha1, ha2⟩ := bounds_of_div_eq hMpos (rfl : R / 2 ^ (n + 1 - 10) = R / 2 ^ (n + 1 - 10))
  -- the box index lies in `[16, 320)`
  have hRlo : 16 * 2 ^ (n + 1 - 10) ≤ R := by
    have e : (64 * Y + 1) * 2 ^ (n - 5) = Y * 2 ^ (n + 1) + 16 * 2 ^ (n + 1 - 10) := by
      rw [hE, ← hE']; ring
    omega
  have hRhi : R < 320 * 2 ^ (n + 1 - 10) := by
    have e : (64 * Y + 20) * 2 ^ (n - 5) = Y * 2 ^ (n + 1) + 320 * 2 ^ (n + 1 - 10) := by
      rw [hE, hE']; ring
    omega
  have h16 : 16 ≤ R / 2 ^ (n + 1 - 10) := (Nat.le_div_iff_mul_le hMpos).mpr hRlo
  have h320 : R / 2 ^ (n + 1 - 10) < 320 := (Nat.div_lt_iff_lt_mul hMpos).mpr hRhi
  have hcert := List.all_eq_true.mp cert (R / 2 ^ (n + 1 - 10) - 16) (List.mem_range.mpr (by omega))
  rw [show R / 2 ^ (n + 1 - 10) - 16 + 16 = R / 2 ^ (n + 1 - 10) by omega] at hcert
  exact chk_sound 8 _ 10 hcert le_rfl le_rfl hN hR ha1 (by omega)

/-- The root is a node. -/
theorem node_root : Node 40 X0 Y0 :=
  ⟨le_rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem P_eq : P = 545450 := by decide

/-- The `x`-cell of a node maps into its `y`-cell under squaring. -/
theorem node_cell {n X Y : ℕ} (hN : Node n X Y) :
    Y * 2 ^ (n + 1) ≤ X * X ∧ (X + 1) * (X + 1) ≤ (Y + 1) * 2 ^ (n + 1) := by
  obtain ⟨hn, -, -, pre, lo, hi⟩ := hN
  have hE : 2 ^ (n + 1) = 64 * 2 ^ (n - 5) := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
  have hD : 2 ^ (n - 5) = 32768 * 2 ^ (n - 20) := by
    rw [show (32768 : ℕ) = 2 ^ 15 by norm_num, ← pow_add]; congr 1; omega
  obtain ⟨-, hX⟩ := bounds_of_div_eq (by positivity) pre
  rw [P_eq] at hX
  rw [hD] at lo hi
  rw [hE, hD]
  generalize 2 ^ (n - 20) = D at *
  have e1 : (64 * Y + 1) * (32768 * D) = 2097152 * (Y * D) + 32768 * D := by ring
  have e2 : (64 * Y + 20) * (32768 * D) = 2097152 * (Y * D) + 655360 * D := by ring
  have e3 : Y * (64 * (32768 * D)) = 2097152 * (Y * D) := by ring
  have e4 : (Y + 1) * (64 * (32768 * D)) = 2097152 * (Y * D) + 2097152 * D := by ring
  have e5 : (X + 1) * (X + 1) = X * X + 2 * X + 1 := by ring
  have e6 : (545450 + 1) * D = 545451 * D := by ring
  rw [e1] at lo
  rw [e2] at hi
  rw [e3, e4, e5]
  omega

/-- The `x`-cell of a node lies strictly below `1`. -/
theorem node_lt {n X Y : ℕ} (hN : Node n X Y) : X + 1 < 2 ^ n := by
  obtain ⟨hn, -, -, pre, -, -⟩ := hN
  have hD : 2 ^ n = 1048576 * 2 ^ (n - 20) := by
    rw [show (1048576 : ℕ) = 2 ^ 20 by norm_num, ← pow_add]; congr 1; omega
  obtain ⟨-, hX⟩ := bounds_of_div_eq (by positivity) pre
  rw [P_eq] at hX
  have hpos : 0 < 2 ^ (n - 20) := by positivity
  rw [hD]
  generalize 2 ^ (n - 20) = D at *
  omega

end NormalNumbers.BorelClass.TopGrow
