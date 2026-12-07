/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlockPath
import NormalNumbers.SqrtTwoRoutes.WindowedBlockApprox
import NormalNumbers.SqrtTwoRoutes.WindowedBlockExplicit
import NormalNumbers.SqrtTwoRoutes.TwoFrequency

/-!
# The real orbit follows the 60-cell graph; `TwoPieceExtraction 7`

Read `WindowedBlockCert.lean`, `WindowedBlockPath.lean`, `WindowedBlockApprox.lean`.

`cell x n = ⌊60 · frac(2^n x)⌋₊`.  The cell is `< 60` (`cell_lt`), its successor is `2c` or
`2c + 1 (mod 60)` (`cell_succ`), the digit of `x` is `c / 30` (`dg_cell`), and the two bits of
`m x` at `n` are `code m c` for `m ∈ {1, 3, 5}` (`bits_code`, since `60 / (4m)` is an integer).
`twoPieceExtraction_seven` assembles these with the kernel certificate and the piece extraction.
That is the finite-graph input of the window theorems (`sqrtTwo_covers_four`, ...).
-/

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

open NormalNumbers TriplePin TwoFrequency WindowedBlockCert

/-- The 60-cell of the doubling orbit. -/
noncomputable def cell (x : ℝ) (n : ℕ) : ℕ := ⌊60 * orb x n⌋₊

theorem orb_nonneg (x : ℝ) (n : ℕ) : 0 ≤ orb x n := Int.fract_nonneg _
theorem orb_lt_one (x : ℝ) (n : ℕ) : orb x n < 1 := Int.fract_lt_one _

theorem cell_bounds (x : ℝ) (n : ℕ) :
    (cell x n : ℝ) ≤ 60 * orb x n ∧ 60 * orb x n < cell x n + 1 :=
  ⟨Nat.floor_le (by have := orb_nonneg x n; positivity), Nat.lt_floor_add_one _⟩

theorem cell_lt (x : ℝ) (n : ℕ) : cell x n < 60 := by
  have h := (cell_bounds x n).1
  have := orb_lt_one x n
  have : (cell x n : ℝ) < 60 := by linarith
  exact_mod_cast this

/-- The digit is `⌊2u⌋` with `u = orb x n`, as an integer. -/
theorem dg_int (x : ℝ) (n : ℕ) : (dg x n : ℤ) = ⌊2 * orb x n⌋ := dg_orb x n

theorem dg_cell (x : ℝ) (n : ℕ) : dg x n = cell x n / 30 := by
  have hb := cell_bounds x n
  have hlt := cell_lt x n
  have hd := dg_int x n
  rcases Nat.lt_or_ge (cell x n) 30 with h | h
  · have h' : (cell x n : ℝ) + 1 ≤ 30 := by exact_mod_cast h
    have : ⌊2 * orb x n⌋ = 0 := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> nlinarith [orb_nonneg x n]
    rw [this] at hd
    have : dg x n = 0 := by exact_mod_cast hd
    omega
  · have h' : (30 : ℝ) ≤ cell x n := by exact_mod_cast h
    have : ⌊2 * orb x n⌋ = 1 := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> nlinarith [orb_lt_one x n]
    rw [this] at hd
    have : dg x n = 1 := by exact_mod_cast hd
    omega

theorem cell_succ (x : ℝ) (n : ℕ) :
    cell x (n + 1) = 2 * cell x n % 60 ∨ cell x (n + 1) = (2 * cell x n + 1) % 60 := by
  have hb := cell_bounds x n
  have hb' := cell_bounds x (n + 1)
  have hlt' := cell_lt x (n + 1)
  have e : orb x (n + 1) = 2 * orb x n - (dg x n : ℝ) := by
    rw [orb_succ, Int.fract, ← dg_int]; push_cast; ring
  have hd := dg_le x n
  rw [e] at hb'
  set c := cell x n
  set c' := cell x (n + 1)
  set d := dg x n
  have h1 : (c' : ℝ) < 2 * c + 2 - 60 * d := by linarith [hb'.1, hb.2]
  have h2 : (2 * c : ℝ) - 60 * d < c' + 1 := by linarith [hb'.2, hb.1]
  have i1 : (c' : ℤ) < 2 * c + 2 - 60 * d := by exact_mod_cast h1
  have i2 : (2 * c : ℤ) - 60 * d < c' + 1 := by exact_mod_cast h2
  omega

theorem orb_mul (m : ℕ) (x : ℝ) (n : ℕ) : orb ((m : ℝ) * x) n = Int.fract (m * orb x n) := by
  unfold orb
  rw [show (2 : ℝ) ^ n * ((m : ℝ) * x) = m * Int.fract (2 ^ n * x) + ((m * ⌊2 ^ n * x⌋ : ℤ) : ℝ) by
    rw [Int.fract]; push_cast; ring, Int.fract_add_intCast]

/-- Two consecutive digits read `⌊4 u⌋`. -/
theorem two_bits (y : ℝ) (n : ℕ) :
    (2 * dg y n + dg y (n + 1) : ℤ) = ⌊4 * orb y n⌋ := by
  have e : orb y (n + 1) = 2 * orb y n - ⌊2 * orb y n⌋ := by rw [orb_succ, Int.fract]
  rw [dg_int, dg_int, e, show 2 * (2 * orb y n - ⌊2 * orb y n⌋) = 4 * orb y n -
    ((2 * ⌊2 * orb y n⌋ : ℤ) : ℝ) by push_cast; ring, Int.floor_sub_intCast]
  ring

theorem floor_four_fract (a : ℝ) : ⌊4 * Int.fract a⌋ = ⌊4 * a⌋ % 4 := by
  have e : 4 * Int.fract a = 4 * a - ((4 * ⌊a⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
  have h0 : 0 ≤ ⌊4 * Int.fract a⌋ := Int.floor_nonneg.mpr (by
    have := Int.fract_nonneg a; positivity)
  have h4 : ⌊4 * Int.fract a⌋ < 4 := by
    rw [Int.floor_lt]; have := Int.fract_lt_one a; push_cast; linarith
  rw [e, Int.floor_sub_intCast] at h0 h4 ⊢
  omega

/-- `⌊4 m t⌋ = c / q` where `60 = 4 m q` and `c = ⌊60 t⌋₊`. -/
theorem floor_scaled {t : ℝ} {c q m : ℕ} (hq : 0 < q) (hm : 4 * m * q = 60)
    (h1 : (c : ℝ) ≤ 60 * t) (h2 : 60 * t < c + 1) : ⌊4 * m * t⌋ = ((c / q : ℕ) : ℤ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (4 * m : ℝ) * t = 60 * t / q := by
    rw [eq_div_iff hqr.ne']
    have : (4 * m * q : ℝ) = 60 := by exact_mod_cast hm
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k, k = c / q := ⟨_, rfl⟩
  rw [← hk]
  have k1 : q * k ≤ c := hk ▸ Nat.mul_div_le c q
  have k2 : c + 1 ≤ q * (k + 1) := by
    have := Nat.lt_mul_div_succ c hq; rw [← hk] at this; linarith
  have r1 : ((q * k : ℕ) : ℝ) ≤ c := by exact_mod_cast k1
  have r2 : ((c + 1 : ℕ) : ℝ) ≤ ((q * (k + 1) : ℕ) : ℝ) := by exact_mod_cast k2
  push_cast at r1 r2
  rw [e, Int.floor_eq_iff, le_div_iff₀ hqr, div_lt_iff₀ hqr]
  have : ((k : ℤ) : ℝ) = (k : ℝ) := by norm_cast
  rw [this]
  constructor <;> nlinarith

theorem bits_code (x : ℝ) (n m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5) :
    2 * dg ((m : ℝ) * x) n + dg ((m : ℝ) * x) (n + 1) = code m (cell x n) := by
  have hb := cell_bounds x n
  have key : (2 * dg ((m : ℝ) * x) n + dg ((m : ℝ) * x) (n + 1) : ℤ)
      = ⌊4 * (m : ℝ) * orb x n⌋ % 4 := by
    rw [two_bits, orb_mul, floor_four_fract, ← mul_assoc]
  obtain ⟨q, hq, hmq⟩ : ∃ q, 0 < q ∧ 4 * m * q = 60 := by
    rcases hm with rfl | rfl | rfl
    · exact ⟨15, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
  rw [floor_scaled hq hmq hb.1 hb.2] at key
  have hc : code m (cell x n) = cell x n / q % 4 := by
    -- v4.36 port: qualified (`_root_.code` now also resolves).
    unfold WindowedBlockCert.code
    have : 4 * m * cell x n / 60 = cell x n / q := by
      rw [← hmq, Nat.mul_comm (4 * m) q, Nat.mul_comm (4 * m) (cell x n),
        Nat.mul_div_mul_right _ _ (by omega)]
    rw [this]
  rw [hc]
  have : ((2 * dg ((m : ℝ) * x) n + dg ((m : ℝ) * x) (n + 1) : ℕ) : ℤ)
      = ((cell x n / q % 4 : ℕ) : ℤ) := by push_cast; rw [key]; push_cast; rfl
  exact_mod_cast this

/-- **The finite-graph input of the window theorems**, discharged with uncovered length `7`. -/
theorem twoPieceExtraction_seven : TwoPieceExtraction 7 := by
  intro x N L hnc
  have hno : ¬ ∃ m ∈ ({1, 3, 5} : Finset ℕ), ∀ w < 4, ∃ i, N ≤ i ∧ i < N + L ∧
      2 * dg ((m : ℝ) * x) i + dg ((m : ℝ) * x) (i + 1) = w :=
    fun h => hnc (coversTwoBits_of_codes h)
  have miss : ∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) → ∃ w < 4, ∀ i, N ≤ i → i < N + L →
      2 * dg ((m : ℝ) * x) i + dg ((m : ℝ) * x) (i + 1) ≠ w := by
    intro m hm
    by_contra h
    push Not at h
    exact hno ⟨m, by rcases hm with rfl | rfl | rfl <;> simp, h⟩
  obtain ⟨w1, hw1, h1⟩ := miss 1 (Or.inl rfl)
  obtain ⟨w3, hw3, h3⟩ := miss 3 (Or.inr (Or.inl rfl))
  obtain ⟨w5, hw5, h5⟩ := miss 5 (Or.inr (Or.inr rfl))
  set key := 16 * w1 + 4 * w3 + w5 with hkey
  have H : Hyp key (cell x) := ⟨by omega, cell_lt x, cell_succ x⟩
  have hal : ∀ n, N ≤ n → n < N + L → alive key (cell x n) = true := by
    intro n hn1 hn2
    unfold alive
    have e1 : key / 16 = w1 := by omega
    have e3 : key / 4 % 4 = w3 := by omega
    have e5 : key % 4 = w5 := by omega
    rw [e1, e3, e5, ← bits_code x n 1 (Or.inl rfl), ← bits_code x n 3 (Or.inr (Or.inl rfl)),
      ← bits_code x n 5 (Or.inr (Or.inr rfl))]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨h1 n hn1 hn2, h3 n hn1 hn2⟩, h5 n hn1 hn2⟩
  obtain ⟨a1, b1, a2, b2, p1, p2, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ :=
    pieces H hal
  have per_of : ∀ {p a b : ℕ}, (∀ i, a ≤ i → i + p < b → cell x (i + p) = cell x i) →
      PeriodicOn x p a b := by
    intro p a b h i hi hib
    show dg x (i + p) = dg x i
    rw [dg_cell, dg_cell, h i hi hib]
  exact pieces_of_length_sum i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 (per_of i11) (per_of i12)

/-- **Unconditional.**  For every window `[N, N + L)` with `N + L > 4N + D`, one of `√2, 3√2, 5√2`
shows all four 2-bit words `00, 01, 10, 11` at starting positions in the window.  (Liouville for
`21√2`, with the downstream bridge, plus this file's finite-graph extraction.) -/
theorem sqrtTwo_covers_four_unconditional :
    ∃ D : ℝ, ∀ N L : ℕ, 4 * (N : ℝ) + D < ((N + L : ℕ) : ℝ) → CoversTwoBits (Real.sqrt 2) N L :=
  sqrtTwo_covers_four twoPieceExtraction_seven

/-- **Unconditional, explicit.**  For every `N`, one of `√2, 3√2, 5√2` shows all four 2-bit words
at starting positions in `[N, 4N + 65)` (`sqrtTwo_covers_four_explicit`). -/
theorem sqrtTwo_covers_four_explicit_unconditional (N : ℕ) :
    CoversTwoBits (Real.sqrt 2) N (3 * N + 65) :=
  sqrtTwo_covers_four_explicit twoPieceExtraction_seven N

end NormalNumbers.SqrtTwoRoutes.WindowedBlock
