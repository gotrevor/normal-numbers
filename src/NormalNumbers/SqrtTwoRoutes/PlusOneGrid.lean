/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.NafTriple
import NormalNumbers.SqrtTwoRoutes.SwitchGrid

/-!
# One-block grid for the modulus `2^K + 1`: legal width exactly `2K` (direction H calibration)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

Direction H asks whether legal labels below `2^(C b)` meet every residue mod every odd
`h ≤ 2^b`, which would make the four-run grid width `O(L)`.  The numerically extremal family is
`h = 2^K + 1`.  This file settles that family exactly.

* `signed`: every `v < 2^K` is `v - O K = a - 2c` with `a`, `c` having base-4 digits in `{0,1}`,
  `a < 2^K`, `2c < 2^K` (signed digits: `+` at even, `-` at odd positions; complementing the
  negative positions is a bijection).
* `cover`: for `K ≥ 1` every residue mod `2^K + 1` is `F` for a legal `F < 2^(2K)`.  Positive
  digits go in the low block, a negative `2^j` becomes `2^(K+j)` (as `2^K ≡ -1`); the blocks are
  separated by a zero bit, so legality is automatic.  The one residue the interval misses gets an
  explicit witness, by the parity of `K`.
* `miss`: no legal `F < 2^(2K-1)` is `≡ M_K + 1` (`M_K = ⌊2^(K+1)/3⌋`, the largest legal `K`-bit
  label).  Split `F = A + 2^K B`: then `F ≡ A - B ∈ [-M_(K-1), M_K]`, an interval of `2^K`
  integers.

**POSITIVE (calibration), elementary.**  For `h = 2^K + 1` the exact one-block width is `2K`,
i.e. `2 log₂ h + O(1)`.  Scope: this family only.  It shows the constant `2` in the direction H
numerics is attained, not that `O(log h)` width holds for every odd `h`, which stays OPEN (the
Fourier stress test: frequency one has `∑_(i<K) ‖2^i/h‖² < 1/3`, so a pure
large-sieve proof loses a log on this very family; the cover here is arithmetic).
-/

namespace NormalNumbers.SqrtTwoRoutes.PlusOneGrid

open FibCover NafTriple SwitchGrid

/-- Base-4 digits in `{0,1}`: bits only at even positions. -/
inductive Q4 : ℕ → Prop
  | zero : Q4 0
  | four (a : ℕ) : Q4 a → Q4 (4 * a)
  | four_one (a : ℕ) : Q4 a → Q4 (4 * a + 1)

theorem Q4.fib {a : ℕ} (h : Q4 a) : Fib a := by
  induction h with
  | zero => exact fib_zero
  | four a _ ih => exact fib_four_mul ih
  | four_one a _ ih => exact fib_four_mul_one ih

theorem q4_step {a d : ℕ} (ha : Q4 a) (hd : d ≤ 1) : Q4 (4 * a + d) := by
  interval_cases d
  · simpa using Q4.four a ha
  · exact Q4.four_one a ha

/-- The value of the odd-position mask below `2^K`. -/
def O : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | K + 2 => 4 * O K + 2

/-- **Signed digits.**  `v - O K = a - 2c` with even-position `a < 2^K` and `2c < 2^K`. -/
theorem signed (K : ℕ) : ∀ v : ℕ, v < 2 ^ K → ∃ a c : ℕ, Q4 a ∧ Q4 c ∧ a < 2 ^ K ∧ 2 * c < 2 ^ K ∧
    (a : ℤ) - 2 * c = v - O K := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    match K, ih with
    | 0, _ =>
      intro v hv
      have : v = 0 := by simp at hv; omega
      exact ⟨0, 0, .zero, .zero, by norm_num, by norm_num, by simp [this, O]⟩
    | 1, _ =>
      intro v hv
      have hv1 : v ≤ 1 := by simp at hv; omega
      refine ⟨v, 0, by simpa using q4_step Q4.zero hv1, .zero, hv, by norm_num, by simp [O]⟩
    | K + 2, ih =>
      intro v hv
      have hp : 2 ^ (K + 2) = 4 * 2 ^ K := by ring
      obtain ⟨a, c, ha, hc, ha2, hc2, he⟩ := ih K (by omega) (v / 4) (by omega)
      obtain ⟨q, d1, d0, hq, h1, h0, hvv⟩ : ∃ q d1 d0 : ℕ, q = v / 4 ∧ d1 = v / 2 % 2 ∧
          d0 = v % 2 ∧ v = 4 * q + 2 * d1 + d0 := ⟨_, _, _, rfl, rfl, rfl, by omega⟩
      have hd0 : d0 ≤ 1 := by omega
      have hd1 : d1 ≤ 1 := by omega
      rw [← hq] at he
      refine ⟨4 * a + d0, 4 * c + (1 - d1), q4_step ha hd0, q4_step hc (by omega),
        by omega, by omega, ?_⟩
      have hO : O (K + 2) = 4 * O K + 2 := rfl
      rw [hO, hvv]
      interval_cases d1 <;> push_cast <;> linear_combination 4 * he

/-- `G j = (4^j - 1)/3`: the even-position mask below `2^(2j)`. -/
def G : ℕ → ℕ
  | 0 => 0
  | j + 1 => 4 * G j + 1

theorem q4_G (j : ℕ) : Q4 (G j) := by
  induction j with
  | zero => exact .zero
  | succ j ih => exact Q4.four_one _ ih

theorem G_eq (j : ℕ) : 3 * G j + 1 = 4 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [G, pow_succ]; omega

theorem G_lt (j : ℕ) : G j < 4 ^ j := by have := G_eq j; omega

theorem O_even (j : ℕ) : O (2 * j) = 2 * G j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    show 4 * O (2 * j) + 2 = 2 * G (j + 1)
    simp only [G]; omega

theorem O_odd (j : ℕ) : O (2 * j + 1) = 2 * G j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring]
    show 4 * O (2 * j + 1) + 2 = 2 * G (j + 1)
    simp only [G]; omega

/-- A legal witness for the residue `2^K - O K` (the one the signed interval misses). -/
theorem top_witness (K : ℕ) (hK : 1 ≤ K) : ∃ F : ℕ, Fib F ∧ F < 2 ^ (2 * K) ∧
    ((2 ^ K + 1 : ℕ) : ℤ) ∣ (F : ℤ) - (2 ^ K - O K) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' K
  · -- `K = 2j`, `j = i + 1`: `F = 2^(2i+1) G j`.
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hG : Fib (G (i + 1)) := (q4_G _).fib
    refine ⟨2 ^ (2 * i + 1) * G (i + 1) + 0, concat fib_zero hG (by positivity), ?_, ?_⟩
    · have h1 := G_lt (i + 1)
      have h4 : 2 ^ (2 * i + 1) * 4 ^ (i + 1) < 2 ^ (2 * (2 * (i + 1))) := by
        rw [show 4 ^ (i + 1) = 2 ^ (2 * (i + 1)) by rw [pow_mul]; norm_num, ← pow_add]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      rw [add_zero]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 (by positivity)) h4.le
    · refine ⟨2 * G i, ?_⟩
      rw [O_even]
      have e1 := G_eq i
      have hu : (2 : ℤ) ^ (2 * i + 1) = 2 * 4 ^ i := by rw [pow_succ, pow_mul]; norm_num; ring
      have hk : (2 : ℤ) ^ (2 * (i + 1)) = 4 * 4 ^ i := by rw [pow_mul]; norm_num; ring
      have e1' : (3 : ℤ) * G i + 1 = 4 ^ i := by exact_mod_cast e1
      simp only [G]; push_cast; rw [hu, hk]
      linear_combination (2 : ℤ) * e1'
  · -- `K = 2j + 1`: `F = 2^(4j+1) + G j`.
    have hG : Fib (G j) := (q4_G _).fib
    have hGl : G j < 2 ^ (4 * j) := by
      have := G_lt j
      calc G j < 4 ^ j := this
        _ ≤ 2 ^ (4 * j) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
    refine ⟨2 ^ (4 * j + 1) * 1 + G j, concat hG (by decide) hGl, ?_, ?_⟩
    · have : 2 ^ (2 * (2 * j + 1)) = 2 ^ (4 * j + 1) * 2 := by
        rw [show 2 * (2 * j + 1) = 4 * j + 1 + 1 by ring, pow_succ]
      omega
    · refine ⟨3 * G j, ?_⟩
      rw [O_odd]
      have e1' : (3 : ℤ) * G j + 1 = 4 ^ j := by exact_mod_cast G_eq j
      have hu : (2 : ℤ) ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
      have hv : (2 : ℤ) ^ (4 * j + 1) = 2 * (4 ^ j) ^ 2 := by
        rw [pow_succ, show 4 * j = 2 * j * 2 by ring, pow_mul, pow_mul]; norm_num; ring
      push_cast; rw [hu, hv]
      linear_combination (-(2 : ℤ) * 4 ^ j) * e1'

/-- **Cover.**  Every residue mod `2^K + 1` is a legal `F < 2^(2K)`. -/
theorem cover (K : ℕ) (hK : 1 ≤ K) (r : ℤ) :
    ∃ F : ℕ, Fib F ∧ F < 2 ^ (2 * K) ∧ ((2 ^ K + 1 : ℕ) : ℤ) ∣ (F : ℤ) - r := by
  push_cast
  have hpos : (0 : ℤ) < 2 ^ K + 1 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = (r + O K) % (2 ^ K + 1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (r + O K) / (2 ^ K + 1) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Int.emod_nonneg _ hpos.ne'
  have hs1 : s < 2 ^ K + 1 := hs ▸ Int.emod_lt_of_pos _ hpos
  have hdef : s = r + O K - (2 ^ K + 1) * q := by rw [hs, hq]; exact Int.emod_def _ _
  rcases lt_or_ge s (2 ^ K) with hlt | hge
  · obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = s := ⟨s.toNat, Int.toNat_of_nonneg hs0⟩
    have hvK : v < 2 ^ K := by
      have : (v : ℤ) < ((2 ^ K : ℕ) : ℤ) := by rw [hv]; exact_mod_cast hlt
      exact_mod_cast this
    obtain ⟨a, c, ha, hc, ha2, hc2, he⟩ := signed K v hvK
    refine ⟨2 ^ (K + 1) * c + a, concat ha.fib hc.fib ha2, ?_, ?_⟩
    · have : 2 ^ (K + 1) * c + a < 2 ^ K * (2 * c + 1) := by rw [pow_succ]; nlinarith
      calc 2 ^ (K + 1) * c + a < 2 ^ K * (2 * c + 1) := this
        _ ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (2 * K) := by rw [← pow_add]; ring_nf
    · refine ⟨2 * c - q, ?_⟩
      push_cast; rw [pow_succ]
      linear_combination he + hv + hdef
  · have hsK : s = 2 ^ K := by
      have : s ≤ 2 ^ K := by omega
      omega
    obtain ⟨F, hF, hFl, hd⟩ := top_witness K hK
    refine ⟨F, hF, hFl, ?_⟩
    push_cast at hd
    have : (F : ℤ) - r = ((F : ℤ) - (2 ^ K - O K)) - (2 ^ K + 1) * q := by
      linear_combination hdef - hsK
    rw [this]
    exact dvd_sub hd (dvd_mul_right _ _)

/-- `cover` in `ZMod` form (the shape of `FourRun.GridW` with multiplier `1`). -/
theorem cover_zmod (K : ℕ) (hK : 1 ≤ K) (r : ZMod (2 ^ K + 1)) :
    ∃ F : ℕ, Fib F ∧ F < 2 ^ (2 * K) ∧ (F : ZMod (2 ^ K + 1)) = r := by
  obtain ⟨F, hF, hl, hd⟩ := cover K hK (r.val : ℤ)
  refine ⟨F, hF, hl, ?_⟩
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((r.val : ℕ) : ℤ) (F : ℤ) (2 ^ K + 1)).mpr hd
  simpa using this.symm

/-- Truncation keeps a number fibbinary. -/
theorem fib_mod_two_pow {y : ℕ} (h : Fib y) (K : ℕ) : Fib (y % 2 ^ K) := by
  unfold Fib at h ⊢
  rw [fib_iff] at h ⊢
  intro i hi
  rw [Nat.testBit_mod_two_pow] at hi ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  simp [h i hi.2]

/-- **Miss.**  No legal `F < 2^(2K-1)` is `≡ M_K + 1 (mod 2^K + 1)`, `M_K = ⌊2^(K+1)/3⌋`. -/
theorem miss (K : ℕ) (hK : 1 ≤ K) (F : ℕ) (hF : Fib F) (hlt : F < 2 ^ (2 * K - 1)) :
    ¬ ((2 ^ K + 1 : ℕ) : ℤ) ∣ (F : ℤ) - (2 ^ (K + 1) / 3 + 1 : ℕ) := by
  rintro ⟨k, hk⟩
  have hx : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
  have hp : 2 ^ (2 * K - 1) = 2 ^ K * 2 ^ (K - 1) := by rw [← pow_add]; congr 1; omega
  have hq : 2 ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  set A := F % 2 ^ K
  set B := F / 2 ^ K
  have hFAB : F = A + 2 ^ K * B := (Nat.mod_add_div F (2 ^ K)).symm
  have hB : B < 2 ^ (K - 1) := by
    apply Nat.div_lt_of_lt_mul; rw [← hp]; exact hlt
  have hA3 : 3 * A < 2 ^ (K + 1) := fib_lt K A (fib_mod_two_pow hF K) (Nat.mod_lt _ (by positivity))
  have hB3 : 3 * B < 2 ^ (K - 1 + 1) := fib_lt (K - 1) B (fib_div_two_pow hF K) hB
  rw [show K - 1 + 1 = K by omega] at hB3
  set x := 2 ^ K with hxdef
  set M := 2 ^ (K + 1) / 3 with hM
  have hM3 : 3 * M ≤ 2 * x := by omega
  have hAM : A ≤ M := by omega
  have hBM : B + M + 1 ≤ x := by omega
  -- `F - M - 1 = (A - B - M - 1) + B (x + 1)`.
  have hk' : ((A : ℤ) - B - M - 1) = (x + 1) * (k - B) := by
    rw [hFAB] at hk; push_cast at hk; linear_combination hk
  have h1 : ((A : ℤ) - B - M - 1) ≤ -1 := by
    have : (A : ℤ) ≤ M := by exact_mod_cast hAM
    have : (0 : ℤ) ≤ B := by positivity
    linarith
  have h2 : -(x : ℤ) ≤ ((A : ℤ) - B - M - 1) := by
    have : ((B : ℤ) + M + 1) ≤ x := by exact_mod_cast hBM
    have : (0 : ℤ) ≤ A := by positivity
    linarith
  have hx0 : (0 : ℤ) < x := by positivity
  rcases le_or_gt 0 (k - B) with h0 | h0
  · nlinarith
  · nlinarith

end NormalNumbers.SqrtTwoRoutes.PlusOneGrid
