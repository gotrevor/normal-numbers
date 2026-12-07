/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlockPath3
import NormalNumbers.SqrtTwoRoutes.WindowedBlockReal
import NormalNumbers.SqrtTwoRoutes.WindowedAlternating

/-!
# The real orbit follows the 840-cell graph; `AlternatingExtraction 16`

Read `WindowedBlockReal.lean` (the 2-bit version), `WindowedBlockCert3.lean` and
`WindowedAlternating.lean`.  `cell840 x n = ⌊840 · frac(2^n x)⌋₊` follows the graph.  Its three
bits of `m x` are `code m c` for `m ∈ {1, 3, 5, 7}` (`bits3_code`, since `840 / (8m)` is an
integer), and the digit of `x` is `c / 420`.  `alternatingExtraction_sixteen` assembles these with
the kernel certificate and `WindowedBlockCert3.pieces`.
-/

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

open NormalNumbers TriplePin TwoFrequency

/-- The 840-cell of the doubling orbit. -/
noncomputable def cell840 (x : ℝ) (n : ℕ) : ℕ := ⌊840 * orb x n⌋₊

theorem cell840_bounds (x : ℝ) (n : ℕ) :
    (cell840 x n : ℝ) ≤ 840 * orb x n ∧ 840 * orb x n < cell840 x n + 1 :=
  ⟨Nat.floor_le (by have := orb_nonneg x n; positivity), Nat.lt_floor_add_one _⟩

theorem cell840_lt (x : ℝ) (n : ℕ) : cell840 x n < 840 := by
  have h := (cell840_bounds x n).1
  have := orb_lt_one x n
  have : (cell840 x n : ℝ) < 840 := by linarith
  exact_mod_cast this

theorem dg_cell840 (x : ℝ) (n : ℕ) : dg x n = cell840 x n / 420 := by
  have hb := cell840_bounds x n
  have hlt := cell840_lt x n
  have hd := dg_int x n
  rcases Nat.lt_or_ge (cell840 x n) 420 with h | h
  · have h' : (cell840 x n : ℝ) + 1 ≤ 420 := by exact_mod_cast h
    have : ⌊2 * orb x n⌋ = 0 := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> nlinarith [orb_nonneg x n]
    rw [this] at hd
    have : dg x n = 0 := by exact_mod_cast hd
    omega
  · have h' : (420 : ℝ) ≤ cell840 x n := by exact_mod_cast h
    have : ⌊2 * orb x n⌋ = 1 := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> nlinarith [orb_lt_one x n]
    rw [this] at hd
    have : dg x n = 1 := by exact_mod_cast hd
    omega

theorem cell840_succ (x : ℝ) (n : ℕ) :
    cell840 x (n + 1) = 2 * cell840 x n % 840 ∨
      cell840 x (n + 1) = (2 * cell840 x n + 1) % 840 := by
  have hb := cell840_bounds x n
  have hb' := cell840_bounds x (n + 1)
  have hlt' := cell840_lt x (n + 1)
  have e : orb x (n + 1) = 2 * orb x n - (dg x n : ℝ) := by
    rw [orb_succ, Int.fract, ← dg_int]; push_cast; ring
  have hd := dg_le x n
  rw [e] at hb'
  set c := cell840 x n
  set c' := cell840 x (n + 1)
  set d := dg x n
  have h1 : (c' : ℝ) < 2 * c + 2 - 840 * d := by linarith [hb'.1, hb.2]
  have h2 : (2 * c : ℝ) - 840 * d < c' + 1 := by linarith [hb'.2, hb.1]
  have i1 : (c' : ℤ) < 2 * c + 2 - 840 * d := by exact_mod_cast h1
  have i2 : (2 * c : ℤ) - 840 * d < c' + 1 := by exact_mod_cast h2
  omega

/-- Three consecutive digits read `⌊8 u⌋`. -/
theorem three_bits (y : ℝ) (n : ℕ) :
    (4 * dg y n + 2 * dg y (n + 1) + dg y (n + 2) : ℤ) = ⌊8 * orb y n⌋ := by
  have h2 := two_bits y (n + 1)
  have e : orb y (n + 1) = 2 * orb y n - ⌊2 * orb y n⌋ := by rw [orb_succ, Int.fract]
  rw [e, show 4 * (2 * orb y n - ⌊2 * orb y n⌋) = 8 * orb y n -
    ((4 * ⌊2 * orb y n⌋ : ℤ) : ℝ) by push_cast; ring, Int.floor_sub_intCast] at h2
  rw [dg_int y n]
  linarith

theorem floor_eight_fract (a : ℝ) : ⌊8 * Int.fract a⌋ = ⌊8 * a⌋ % 8 := by
  have e : 8 * Int.fract a = 8 * a - ((8 * ⌊a⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
  have h0 : 0 ≤ ⌊8 * Int.fract a⌋ := Int.floor_nonneg.mpr (by
    have := Int.fract_nonneg a; positivity)
  have h8 : ⌊8 * Int.fract a⌋ < 8 := by
    rw [Int.floor_lt]; have := Int.fract_lt_one a; push_cast; linarith
  rw [e, Int.floor_sub_intCast] at h0 h8 ⊢
  omega

/-- `⌊8 m t⌋ = c / q` where `840 = 8 m q` and `c = ⌊840 t⌋₊`. -/
theorem floor_scaled840 {t : ℝ} {c q m : ℕ} (hq : 0 < q) (hm : 8 * m * q = 840)
    (h1 : (c : ℝ) ≤ 840 * t) (h2 : 840 * t < c + 1) : ⌊8 * m * t⌋ = ((c / q : ℕ) : ℤ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (8 * m : ℝ) * t = 840 * t / q := by
    rw [eq_div_iff hqr.ne']
    have : (8 * m * q : ℝ) = 840 := by exact_mod_cast hm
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

theorem bits3_code (x : ℝ) (n m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) :
    4 * dg ((m : ℝ) * x) n + 2 * dg ((m : ℝ) * x) (n + 1) + dg ((m : ℝ) * x) (n + 2)
      = WindowedBlockCert3.code m (cell840 x n) := by
  have hb := cell840_bounds x n
  have key : (4 * dg ((m : ℝ) * x) n + 2 * dg ((m : ℝ) * x) (n + 1) +
      dg ((m : ℝ) * x) (n + 2) : ℤ) = ⌊8 * (m : ℝ) * orb x n⌋ % 8 := by
    rw [three_bits, orb_mul, floor_eight_fract, ← mul_assoc]
  obtain ⟨q, hq, hmq⟩ : ∃ q, 0 < q ∧ 8 * m * q = 840 := by
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨105, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num⟩
    · exact ⟨21, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num⟩
  rw [floor_scaled840 hq hmq hb.1 hb.2] at key
  have hc : WindowedBlockCert3.code m (cell840 x n) = cell840 x n / q % 8 := by
    unfold WindowedBlockCert3.code
    have : 8 * m * cell840 x n / 840 = cell840 x n / q := by
      rw [← hmq, Nat.mul_comm (8 * m) q, Nat.mul_comm (8 * m) (cell840 x n),
        Nat.mul_div_mul_right _ _ (by omega)]
    rw [this]
  rw [hc]
  have : ((4 * dg ((m : ℝ) * x) n + 2 * dg ((m : ℝ) * x) (n + 1) +
      dg ((m : ℝ) * x) (n + 2) : ℕ) : ℤ) = ((cell840 x n / q % 8 : ℕ) : ℤ) := by
    push_cast; rw [key]; push_cast; rfl
  exact_mod_cast this

/-- A three-bit value pins the word. -/
theorem occurs_three_of_code (y : ℝ) (n a b c : ℕ) (_ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : 4 * dg y n + 2 * dg y (n + 1) + dg y (n + 2) = 4 * a + 2 * b + c) :
    OccursAt 2 y [a, b, c] n := by
  have d0 := dg_le y n
  have d1 := dg_le y (n + 1)
  have d2 := dg_le y (n + 2)
  have e0 : dg y n = a := by omega
  have e1 : dg y (n + 1) = b := by omega
  have e2 : dg y (n + 2) = c := by omega
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j
  · exact e0
  · exact e1
  · exact e2

/-- **The finite-graph input of the alternating window theorem**, with uncovered length `16`. -/
theorem alternatingExtraction_sixteen : AlternatingExtraction 16 := by
  intro x N L hnc
  have miss : ∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) → ∃ w, (w = 2 ∨ w = 5) ∧
      ∀ i, N ≤ i → i < N + L →
        4 * dg ((m : ℝ) * x) i + 2 * dg ((m : ℝ) * x) (i + 1) + dg ((m : ℝ) * x) (i + 2) ≠ w := by
    intro m hm
    by_contra h
    push Not at h
    obtain ⟨i2, hi2, hi2', e2⟩ := h 2 (Or.inl rfl)
    obtain ⟨i5, hi5, hi5', e5⟩ := h 5 (Or.inr rfl)
    exact hnc ⟨m, by rcases hm with rfl | rfl | rfl | rfl <;> simp,
      ⟨i2, hi2, hi2', occurs_three_of_code _ _ 0 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by rw [e2])⟩,
      ⟨i5, hi5, hi5', occurs_three_of_code _ _ 1 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by rw [e5])⟩⟩
  obtain ⟨w1, hw1, h1⟩ := miss 1 (Or.inl rfl)
  obtain ⟨w3, hw3, h3⟩ := miss 3 (Or.inr (Or.inl rfl))
  obtain ⟨w5, hw5, h5⟩ := miss 5 (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨w7, hw7, h7⟩ := miss 7 (Or.inr (Or.inr (Or.inr rfl)))
  set bit : ℕ → ℕ := fun w => if w = 5 then 1 else 0 with hbit
  set key := bit w1 + 2 * bit w3 + 4 * bit w5 + 8 * bit w7 with hkey
  have hf : ∀ w, (w = 2 ∨ w = 5) → ∀ i < 4, ∀ k, k / 2 ^ i % 2 = bit w →
      WindowedBlockCert3.forb k i = w := by
    intro w hw i _ k hk
    unfold WindowedBlockCert3.forb
    rcases hw with rfl | rfl <;> simp [hbit] at hk <;> simp [hk]
  have b1 : bit w1 ≤ 1 := by simp only [hbit]; split_ifs <;> omega
  have b3 : bit w3 ≤ 1 := by simp only [hbit]; split_ifs <;> omega
  have b5 : bit w5 ≤ 1 := by simp only [hbit]; split_ifs <;> omega
  have b7 : bit w7 ≤ 1 := by simp only [hbit]; split_ifs <;> omega
  have H : WindowedBlockCert3.Hyp key (cell840 x) := ⟨by omega, cell840_lt x, cell840_succ x⟩
  have hal : ∀ n, N ≤ n → n < N + L → WindowedBlockCert3.alive key (cell840 x n) = true := by
    intro n hn1 hn2
    unfold WindowedBlockCert3.alive
    rw [hf w1 hw1 0 (by norm_num) key (by omega), hf w3 hw3 1 (by norm_num) key (by omega),
      hf w5 hw5 2 (by norm_num) key (by omega), hf w7 hw7 3 (by norm_num) key (by omega),
      ← bits3_code x n 1 (Or.inl rfl), ← bits3_code x n 3 (Or.inr (Or.inl rfl)),
      ← bits3_code x n 5 (Or.inr (Or.inr (Or.inl rfl))),
      ← bits3_code x n 7 (Or.inr (Or.inr (Or.inr rfl)))]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨h1 n hn1 hn2, h3 n hn1 hn2⟩, h5 n hn1 hn2⟩, h7 n hn1 hn2⟩
  obtain ⟨a1, b1', a2, b2, p1, p2, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ :=
    WindowedBlockCert3.pieces H hal
  have per_of : ∀ {p a b : ℕ}, (∀ i, a ≤ i → i + p < b → cell840 x (i + p) = cell840 x i) →
      PeriodicOn x p a b := by
    intro p a b h i hi hib
    show dg x (i + p) = dg x i
    rw [dg_cell840, dg_cell840, h i hi hib]
  exact ⟨a1, b1', a2, b2, p1, p2, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, per_of i11,
    per_of i12⟩

/-- **Unconditional, explicit.**  For every `N`, one of `√2, 3√2, 5√2, 7√2` contains both `010`
and `101` at starting positions in `[N, 4N + 110)`. -/
theorem sqrtTwo_covers_alternating_unconditional (N : ℕ) :
    CoversAlternatingThree (Real.sqrt 2) N (3 * N + 110) :=
  sqrtTwo_covers_alternating_three_explicit alternatingExtraction_sixteen N

end NormalNumbers.SqrtTwoRoutes.WindowedBlock
