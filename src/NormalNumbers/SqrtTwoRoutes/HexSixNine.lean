/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveWindow
import NormalNumbers.Bridge
import NormalNumbers.Pillai

/-!
# Hexadecimal sixes and nines: `x, 3x, 5x` all miss triples, exactly

A construction in which every integer multiple is simply normal, yet all three miss triples:
first milestone.  For a selector `e : ℕ → ℕ` with values in
`{0, 1}` put

  `x = Σ (6 + 3 e_j) / 16^(j+1) = 2/5 + 3 E`,  `E = Σ e_j / 16^(j+1)`.

By the geometric series `3x = 1 + Σ (3 + 9 e_j) / 16^(j+1)` and `5x = 2 + Σ 15 e_j / 16^(j+1)`
(`three_x`, `five_x`), so the fractional hexadecimal digits are exactly `6 / 9`, `3 / C`, `0 / F`
(`hex_x`, `hex_3x`, `hex_5x`; for `5x` the selector must take the value `0` arbitrarily late, the
`ProperDigits` condition for `F` tails).  In binary `x` uses the nibbles `0110 / 1001` and never
shows `000` or `111`; `3x` uses `0011 / 1100` and `5x` uses `0000 / 1111`, and both never show `010`
or `101` (`avoid`; teeth `pair_teeth`).  Hence no member of `x, 3x, 5x` ever has all eight
triples on any window (`never_member`).

The second milestone (for a selector with growing runs, the ones proportion of
`m x` tends to `1 / 2` for EVERY positive integer `m`) is not proved here.

**Weight.**  An explicit family of reals (rational or irrational by the selector) on which every
"count the ones of another multiple" method must fail, once the second milestone is in.  Nothing
about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.HexSixNine

open NormalNumbers TriplePin DepthOneKeys
open FiveWindow (Member)

/-! ## Base-16 series -/

theorem summable16 {s : ℕ → ℕ} (hs : ∀ i, s i ≤ 15) :
    Summable fun i => (s i : ℝ) / 16 ^ (i + 1) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)).mul_left 15)
  have h : (s i : ℝ) ≤ 15 := by exact_mod_cast hs i
  rw [div_le_iff₀ (by positivity), one_div, inv_pow]
  calc (s i : ℝ) ≤ 15 := h
    _ = 15 * (16 ^ i)⁻¹ * 16 ^ (i + 1) / 16 := by field_simp; ring
    _ ≤ 15 * (16 ^ i)⁻¹ * 16 ^ (i + 1) := by
        have : (0 : ℝ) ≤ 15 * (16 ^ i)⁻¹ * 16 ^ (i + 1) := by positivity
        linarith

theorem geo16 : ∑' i : ℕ, (1 : ℝ) / 16 ^ (i + 1) = 1 / 15 := by
  have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
  have e : ∀ i : ℕ, (1 : ℝ) / 16 ^ (i + 1) = (1 / 16) * (1 / 16) ^ i := fun i => by
    rw [pow_succ, one_div_pow]; field_simp
  simp only [e]
  rw [tsum_mul_left, h]
  norm_num

/-- `Σ (a + c e_j) / 16^(j+1) = a / 15 + c E`. -/
theorem rod_affine (a c : ℕ) {e : ℕ → ℕ} (he : ∀ j, e j < 2) :
    realOfDigits 16 (fun j => a + c * e j) = a / 15 + c * realOfDigits 16 e := by
  unfold realOfDigits
  have hE : Summable fun i => (e i : ℝ) / 16 ^ (i + 1) :=
    summable16 fun i => by have := he i; omega
  have hG : Summable fun i : ℕ => (1 : ℝ) / 16 ^ (i + 1) := by
    simpa using summable16 (s := fun _ => 1) (fun _ => by norm_num)
  have e1 : ∀ i, (((a + c * e i : ℕ) : ℝ) / ((16 : ℕ) : ℝ) ^ (i + 1)) =
      a * (1 / 16 ^ (i + 1)) + c * ((e i : ℝ) / 16 ^ (i + 1)) := fun i => by
    push_cast; ring
  simp only [e1]
  rw [(hG.mul_left _).tsum_add (hE.mul_left _), tsum_mul_left, tsum_mul_left, geo16]
  push_cast; ring

/-! ## The construction -/

variable {e : ℕ → ℕ}

/-- The number `x = Σ (6 + 3 e_j) / 16^(j+1)`. -/
noncomputable def xe (e : ℕ → ℕ) : ℝ := realOfDigits 16 (fun j => 6 + 3 * e j)

theorem three_x (he : ∀ j, e j < 2) :
    3 * xe e = 1 + realOfDigits 16 (fun j => 3 + 9 * e j) := by
  rw [xe, rod_affine 6 3 he, rod_affine 3 9 he]
  push_cast; ring

theorem five_x (he : ∀ j, e j < 2) : 5 * xe e = 2 + realOfDigits 16 (fun j => 0 + 15 * e j) := by
  rw [xe, rod_affine 6 3 he, rod_affine 0 15 he]
  push_cast; ring

theorem one_x : (1 : ℝ) * xe e = 0 + realOfDigits 16 (fun j => 6 + 3 * e j) := by
  rw [one_mul, zero_add]; rfl

/-- Exact fractional parts and hexadecimal digits for `m x`, `m = 1, 3, 5`. -/
theorem hex_of (k : ℤ) {y : ℝ} {s : ℕ → ℕ} (hy : y = k + realOfDigits 16 s) (hs : ∀ i, s i < 16)
    (hp : ProperDigits 16 s) :
    Int.fract y = realOfDigits 16 s ∧ digitOf 16 (Int.fract y) = s ∧
      Int.fract y ∈ Set.Ico (0 : ℝ) 1 := by
  have hI := realOfDigits_mem_Ico 16 (by norm_num) s hs hp
  have hf : Int.fract y = realOfDigits 16 s := by
    rw [hy, Int.fract_intCast_add, Int.fract_eq_self.2 hI]
  exact ⟨hf, by rw [hf]; exact digitOf_realOfDigits 16 (by norm_num) s hs hp, hf ▸ hI⟩

theorem proper_small {s : ℕ → ℕ} (hs : ∀ i, s i ≤ 14) : ProperDigits 16 s :=
  fun N => ⟨N, le_rfl, by have := hs N; omega⟩

theorem proper_five (h0 : ∀ N, ∃ j, N ≤ j ∧ e j = 0) :
    ProperDigits 16 (fun j => 0 + 15 * e j) := fun N => by
  obtain ⟨j, hj, h⟩ := h0 N
  exact ⟨j, hj, by simp [h]⟩

/-! ## From hexadecimal to binary digits -/

/-- Bit `r` (most significant first) of a nibble. -/
def nib (v r : ℕ) : ℕ := v / 2 ^ (3 - r) % 2

theorem bits_of_hex {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) {s : ℕ → ℕ}
    (hs : digitOf 16 y = s) (p : ℕ) : digitOf 2 y p = nib (s (p / 4)) (p % 4) := by
  have key := digitOf_pow_eq_blockNatVal 2 4 (by norm_num) (by norm_num) y hy (p / 4)
  rw [show (2 : ℕ) ^ 4 = 16 by norm_num, hs] at key
  norm_num [List.ofFn_succ, blockNatVal] at key
  have d0 := digitOf_lt 2 (by norm_num) y (4 * (p / 4))
  have d1 := digitOf_lt 2 (by norm_num) y (4 * (p / 4) + 1)
  have d2 := digitOf_lt 2 (by norm_num) y (4 * (p / 4) + 2)
  have d3 := digitOf_lt 2 (by norm_num) y (4 * (p / 4) + 3)
  have hr : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hp : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
  unfold nib
  rw [key]
  generalize hq : p / 4 = q at *
  generalize hrr : p % 4 = r at *
  subst hp
  interval_cases r <;> norm_num <;> omega

/-! ## Forbidden triples -/

/-- Bit `k < 8` of the byte formed by nibbles `u, v`. -/
def pb (u v k : ℕ) : ℕ := if k < 4 then nib u k else nib v (k - 4)

/-- No window of three bits of any two adjacent nibbles from `{a, b}` spells the triple `t`. -/
def pairOK (a b t : ℕ) : Bool :=
  [a, b].all fun u => [a, b].all fun v => (List.range 4).all fun r =>
    !((List.range 3).all fun j => pb u v (r + j) == (word3 t)[j]!)

theorem avoid_of_hex {y : ℝ} {s : ℕ → ℕ} {a b t : ℕ}
    (hd : ∀ p, digitOf 2 (Int.fract y) p = nib (s (p / 4)) (p % 4))
    (hS : ∀ q, s q = a ∨ s q = b) (hc : pairOK a b t = true) (n : ℕ) :
    ¬ OccursAt 2 y (word3 t) n := by
  intro ho
  have hw : ∀ j < 3, pb (s (n / 4)) (s (n / 4 + 1)) (n % 4 + j) = (word3 t)[j]! := by
    intro j hj
    have := ho j (by simp [word3]; omega)
    rw [hd] at this
    have h1 : (n + j) / 4 = if n % 4 + j < 4 then n / 4 else n / 4 + 1 := by split_ifs <;> omega
    have h2 : (n + j) % 4 = if n % 4 + j < 4 then n % 4 + j else n % 4 + j - 4 := by
      split_ifs <;> omega
    unfold pb
    rw [h1, h2] at this
    have hj' : (word3 t)[j]! = (word3 t)[j] := by
      simp [word3]; interval_cases j <;> rfl
    rw [hj']
    split_ifs at this ⊢ <;> exact this
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  simp only [pairOK, List.all_eq_true, List.mem_cons, List.mem_range, Bool.not_eq_true',
    List.all_eq_false, beq_iff_eq] at hc
  have hu := hS (n / 4)
  have hv := hS (n / 4 + 1)
  have hu' : s (n / 4) ∈ [a, b] := by rcases hu with h | h <;> simp [h]
  have hv' : s (n / 4 + 1) ∈ [a, b] := by rcases hv with h | h <;> simp [h]
  obtain ⟨j, hj, hne⟩ := hc _ (by simpa using hu') _ (by simpa using hv') _ hr
  exact hne (hw j hj)

theorem pair_x : pairOK 6 9 0 = true ∧ pairOK 6 9 7 = true := by decide
theorem pair_3x : pairOK 3 12 2 = true ∧ pairOK 3 12 5 = true := by decide
theorem pair_5x : pairOK 0 15 2 = true ∧ pairOK 0 15 5 = true := by decide

/-- **Teeth**: the same check fails for a triple that does occur (`010` in `0110 1001`, `000` in
`0011 0011` and in `0000`). -/
theorem pair_teeth : pairOK 6 9 2 = false ∧ pairOK 3 12 0 = false ∧ pairOK 0 15 0 = false := by
  decide

/-- Binary digits of `m x` from its hexadecimal digits. -/
theorem bin_of {y : ℝ} {k : ℤ} {s : ℕ → ℕ} (hy : y = k + realOfDigits 16 s) (hs : ∀ i, s i < 16)
    (hp : ProperDigits 16 s) : ∀ p, digitOf 2 (Int.fract y) p = nib (s (p / 4)) (p % 4) := by
  obtain ⟨-, hd, hI⟩ := hex_of k hy hs hp
  exact bits_of_hex hI hd

/-- **The forbidden triples.**  `x` misses `000` and `111`; `3x` and `5x` miss `010` and `101`. -/
theorem avoid (he : ∀ j, e j < 2) (h0 : ∀ N, ∃ j, N ≤ j ∧ e j = 0) (n : ℕ) :
    ¬ OccursAt 2 (xe e) (word3 0) n ∧ ¬ OccursAt 2 (xe e) (word3 7) n ∧
      ¬ OccursAt 2 (3 * xe e) (word3 2) n ∧ ¬ OccursAt 2 (3 * xe e) (word3 5) n ∧
      ¬ OccursAt 2 (5 * xe e) (word3 2) n ∧ ¬ OccursAt 2 (5 * xe e) (word3 5) n := by
  have s1 : ∀ q, 6 + 3 * e q = 6 ∨ 6 + 3 * e q = 9 := fun q => by have := he q; omega
  have s3 : ∀ q, 3 + 9 * e q = 3 ∨ 3 + 9 * e q = 12 := fun q => by have := he q; omega
  have s5 : ∀ q, 0 + 15 * e q = 0 ∨ 0 + 15 * e q = 15 := fun q => by have := he q; omega
  have b1 := bin_of (y := xe e) (k := 0) (by rw [Int.cast_zero, zero_add]; rfl)
    (fun i => by have := he i; omega) (proper_small fun i => by have := he i; omega)
  have b3 := bin_of (y := 3 * xe e) (k := 1) (by rw [three_x he, Int.cast_one])
    (fun i => by have := he i; omega) (proper_small fun i => by have := he i; omega)
  have b5 := bin_of (y := 5 * xe e) (k := 2) (by rw [five_x he]; norm_num)
    (fun i => by have := he i; omega) (proper_five h0)
  exact ⟨avoid_of_hex b1 s1 pair_x.1 n, avoid_of_hex b1 s1 pair_x.2 n,
    avoid_of_hex b3 s3 pair_3x.1 n, avoid_of_hex b3 s3 pair_3x.2 n,
    avoid_of_hex b5 s5 pair_5x.1 n, avoid_of_hex b5 s5 pair_5x.2 n⟩

/-- **No member of `x, 3x, 5x` ever has all eight triples**, on any window. -/
theorem never_member (he : ∀ j, e j < 2) (h0 : ∀ N, ∃ j, N ≤ j ∧ e j = 0) (N T : ℕ) :
    ¬ Member (xe e) N T := by
  rintro (h | h | h)
  · obtain ⟨n, -, -, ho⟩ := h 0 (by norm_num); exact (avoid he h0 n).1 ho
  · obtain ⟨n, -, -, ho⟩ := h 2 (by norm_num); exact (avoid he h0 n).2.2.1 ho
  · obtain ⟨n, -, -, ho⟩ := h 2 (by norm_num); exact (avoid he h0 n).2.2.2.2.1 ho

end NormalNumbers.SqrtTwoRoutes.HexSixNine
