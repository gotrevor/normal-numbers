/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DyadicLevels

/-!
# The Kempner control, closed at the target widths

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

* `peak`, `kempner_two_word_window`: on every zero-based window `[N, 2N + 9)`, `3K`
  alone contains every two-bit word (the peak `01100` across each late power-of-two digit),
  while `DyadicLevels.no_111_kempner` shows `K`, `3K`, `5K` all omit `111` after digit `4`.  So
  an all-four-pairs bounded-window theorem for one multiplier does not give `111` in the trio.
* `covers_of_table`: a finite table (every nonzero `k`-bit code is a padded factor of `F` at
  an offset `< b + k`) gives recurrence of every nonzero `k`-word in `F K`
  (`DyadicLevels.recurs_iff_kempner`).
* `minimal_three`, `minimal_four`, `minimal_five`: `F = 23`, `2479`,
  `73743071` (bit lengths `5`, `12`, `27` `= 2^k - k`) make every nonzero `k`-word recur in
  `F K` for `k = 3, 4, 5`, and no multiplier below `2^(2^k - k)` does
  (`DyadicLevels.dictionary_bound_kempner`).  The tables are checked by `decide`.

**Calibration (kernel), finite.**  Minimum BIT LENGTH among multipliers for the Kempner
control only; nothing about `1/√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.KempnerControl

open DyadicLevels


/-- The peak `01100` of `3K` across a late power-of-two digit `T`. -/
theorem peak (j : ℕ) (hj : 2 ≤ j) :
    let x := (3:ℝ)*K
    let T := 2^(j+1)
    digit x (T-2) = 0 ∧ digit x (T-1) = 1 ∧ digit x T = 1 ∧
    digit x (T+1) = 0 ∧ digit x (T+2) = 0 := by
  dsimp only
  let A := 2^j
  have ha : 4 ≤ A := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have hT : 2^(j+1) = 2*A := by simp [A, pow_succ, Nat.mul_comm]
  have hU : 2^(j+1+1) = 4*A := by rw [pow_succ, hT]; omega
  have hpre (n : ℕ) (h1 : A < n) (h2 : n ≤ 2*A) :=
    template levels_kt 3 2 2 j n (by decide) (by decide) hj h1
      (show n ≤ kt (j+1) by simpa [kt,hT] using h2)
  have hpost (n : ℕ) (h1 : 2*A < n) (h2 : n ≤ 4*A) :=
    template levels_kt 3 2 2 (j+1) n (by decide) (by decide) (by omega)
      (show kt (j+1) < n by simpa [kt,hT] using h1)
      (show n ≤ kt (j+1+1) by simpa [kt,hU] using h2)
  have z (d : ℕ) (hd : 2 ≤ d) : (3:ℕ) / 2^d = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 3 < 2^2) (Nat.pow_le_pow_right (by decide) hd))
  simp only [kt,hT,hU] at hpre hpost
  norm_cast at hpre hpost
  rw [hT]
  change digit (3*α kt) _ = _ ∧ _
  simp only [K]
  rw [hpre (2*A-2) (by omega) (by omega), hpre (2*A-1) (by omega) (by omega),
      hpre (2*A) (by omega) (by omega), hpost (2*A+1) (by omega) (by omega),
      hpost (2*A+2) (by omega) (by omega)]
  rw [show 2*A-(2*A-2)=2 by omega, show 2*A-(2*A-1)=1 by omega,
      z (4*A-(2*A+1)) (by omega), z (4*A-(2*A+2)) (by omega), Nat.sub_self]
  decide

/-- Starts are zero-based. The digit function is one-based. -/
theorem kempner_two_word_window (N w : ℕ) (hw : w < 4) :
    ∃ i, N ≤ i ∧ i < 2*N+9 ∧
      2*digit (3*K) (i+1) + digit (3*K) (i+2) = (w:ℤ) := by
  let a := max 4 (N+2)
  let j := Nat.log 2 a
  have ha : 4 ≤ a := le_max_left _ _
  have hna : N+2 ≤ a := le_max_right _ _
  have hj : 2 ≤ j := Nat.le_log_of_pow_le (by decide) ha
  let T := 2^(j+1)
  have hlow : a < T := Nat.lt_pow_succ_log_self (by decide) _
  have ht : T ≤ 2*a := by
    have h := Nat.pow_log_le_self 2 (show a ≠ 0 by omega)
    dsimp [T,j]; rw [pow_succ]; omega
  have hhigh : T < 2*N+9 := by dsimp [a] at ht; omega
  obtain ⟨p0,p1,p2,p3,p4⟩ := peak j hj
  change digit (3*K) (T-2)=0 at p0
  change digit (3*K) (T-1)=1 at p1
  change digit (3*K) T=1 at p2
  change digit (3*K) (T+1)=0 at p3
  change digit (3*K) (T+2)=0 at p4
  interval_cases w
  · exact ⟨T, by omega, hhigh, by rw [p3,p4]; decide⟩
  · exact ⟨T-3, by omega, by omega, by
      rw [show T-3+1=T-2 by omega, show T-3+2=T-1 by omega,p0,p1]; decide⟩
  · exact ⟨T-1, by omega, by omega, by
      rw [show T-1+1=T by omega, show T-1+2=T+1 by omega,p2,p3]; decide⟩
  · exact ⟨T-2, by omega, by omega, by
      rw [show T-2+1=T-1 by omega, show T-2+2=T by omega,p1,p2]; decide⟩

/-- `bitZ` at a natural offset. -/
theorem bitZ_nat (F e ℓ : ℕ) :
    bitZ F ((e : ℤ) - ℓ) = if ℓ ≤ e then F.testBit (e - ℓ) else false := by
  unfold bitZ
  by_cases h : ℓ ≤ e
  · rw [if_pos (by omega), if_pos h, show ((e : ℤ) - ℓ).toNat = e - ℓ by omega]
  · rw [if_neg (by omega), if_neg h]

/-- Every nonzero `k`-letter word recurs in `F K`. -/
def Covers (F k : ℕ) : Prop := ∀ W : Fin k → Bool, (∃ i, W i = true) → Recurs (F * K) (ext W) k

/-- **From a finite table to recurrence of every nonzero word.** -/
theorem covers_of_table (F b k : ℕ)
    (htab : ∀ c < 2 ^ k, 0 < c → ∃ e < b + k, ∀ ℓ < k,
      c.testBit (k - 1 - ℓ) = if ℓ ≤ e then F.testBit (e - ℓ) else false) :
    Covers F k := by
  classical
  intro W hW
  set S : Finset ℕ := (Finset.univ.filter fun i : Fin k => W i = true).image fun i => k - 1 - i.val
  have hmem : ∀ ℓ (hℓ : ℓ < k), k - 1 - ℓ ∈ S ↔ W ⟨ℓ, hℓ⟩ = true := by
    intro ℓ hℓ
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, he⟩
      have : i = ⟨ℓ, hℓ⟩ := Fin.ext (show i.val = ℓ by have := i.2; omega)
      rw [← this]; exact hi
    · intro h; exact ⟨⟨ℓ, hℓ⟩, h, rfl⟩
  have hlt : FourRun.pw S < 2 ^ k := FourRun.pw_lt fun p hp => by
    simp only [S, Finset.mem_image] at hp
    obtain ⟨i, -, rfl⟩ := hp
    have := i.2; omega
  obtain ⟨i, hi⟩ := hW
  have hpos : 0 < FourRun.pw S := by
    have hin : k - 1 - i.val ∈ S := (hmem i.val i.2).mpr hi
    have := Finset.single_le_sum (f := fun p => 2 ^ p) (fun _ _ => Nat.zero_le _) hin
    exact lt_of_lt_of_le (by positivity) this
  obtain ⟨e, -, he⟩ := htab _ hlt hpos
  refine (recurs_iff_kempner F k (ext W)).mpr ⟨e, fun ℓ hℓ => ?_⟩
  rw [bitZ_nat, ← he ℓ hℓ]
  unfold ext
  rw [dif_pos hℓ]
  have := hmem ℓ hℓ
  rw [← FourRun.testBit_pw_iff] at this
  cases hw : W ⟨ℓ, hℓ⟩ <;> cases hb : (FourRun.pw S).testBit (k - 1 - ℓ) <;> simp_all

/-- No multiplier below `2^(2^k - k)` covers the nonzero `k`-words. -/
theorem bits_lower (F b k : ℕ) (hk : 1 ≤ k) (hF : F < 2 ^ b) (hC : Covers F k) : 2 ^ k - k ≤ b := by
  have := dictionary_bound_kempner F b k hk hF hC
  omega

/-- **Width 3**: `F = 23` (5 bits) covers, and every covering multiplier has `≥ 5` bits. -/
theorem minimal_three :
    2 ^ 4 ≤ 23 ∧ 23 < 2 ^ 5 ∧ Covers 23 3 ∧ ∀ F b, F < 2 ^ b → Covers F 3 → 5 ≤ b :=
  ⟨by norm_num, by norm_num, covers_of_table 23 5 3 (by decide),
    fun F b hF hC => by simpa using bits_lower F b 3 (by norm_num) hF hC⟩

/-- **Width 4**: `F = 2479` (12 bits) covers, and every covering multiplier has `≥ 12` bits. -/
theorem minimal_four :
    2 ^ 11 ≤ 2479 ∧ 2479 < 2 ^ 12 ∧ Covers 2479 4 ∧ ∀ F b, F < 2 ^ b → Covers F 4 → 12 ≤ b :=
  ⟨by norm_num, by norm_num, covers_of_table 2479 12 4 (by decide),
    fun F b hF hC => by simpa using bits_lower F b 4 (by norm_num) hF hC⟩

/-- **Width 5**: `F = 73743071` (27 bits) covers, and every covering multiplier has `≥ 27`
bits. -/
theorem minimal_five :
    2 ^ 26 ≤ 73743071 ∧ 73743071 < 2 ^ 27 ∧ Covers 73743071 5 ∧
      ∀ F b, F < 2 ^ b → Covers F 5 → 27 ≤ b :=
  ⟨by norm_num, by norm_num, covers_of_table 73743071 27 5 (by decide),
    fun F b hF hC => by simpa using bits_lower F b 5 (by norm_num) hF hC⟩

end NormalNumbers.SqrtTwoRoutes.KempnerControl
