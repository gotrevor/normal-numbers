/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.LatticeAssembly

/-!
# The lattice ruler at its cap (lane E, lap 33)

Lane E, lap 33.  `LatticeAssembly.sevenThirdsMark`
proves the mark `7/3` at depth `κ = 9/4`.  The same count, `exceptions_le_lattice`, gives every
exponent `e = p/q` above the cap `3/(2 − log₂ φ) ≈ 2.2975` of the method: take the depth with
`2^n ≈ 16 H^e` and a divisor bound `τ(m)^k ≤ C m` with `2/k < e(2 − log₂ φ) − 3`.

* `lattice_count`: the count of `sevenThirdsMark` at any depth `n` with `16 H² ≤ 2^n`:
  `≤ 2 E₁ F + 4 R F` with `(R F)³ 2^n ≤ F³ 2^n + 8 X F²`, `X = 2^22 (9T + 1) H⁶`.
* `divisor_T`: a divisor bound `T` up to `577 H⁴` with `T^k ≤ (C + 1) 577 H⁴`.
* `capMark`: `3q < p (2 − log₂ φ) → ExceptionExponent p q`.
* `exceptionExponent_23_10`: the mark `23/10` (`φ^23 < 2^16`).

The cap itself is the limit of the method (first moment in the error, no correlations
between cells; `SecondMomentCap`).
-/

namespace NormalNumbers.BorelClass.LatticeCap

open NormalNumbers
open NormalNumbers.SqrtTwoRoutes
open NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.ExceptionCount
open NormalNumbers.BorelClass.LatticeMark
open NormalNumbers.BorelClass.LatticeAssembly

/-- The divisor bound up to `577 H⁴` from `τ(m)^k ≤ C m`. -/
theorem divisor_T {H k C : ℕ} (hH : 1 ≤ H)
    (hC : ∀ m : ℕ, m ≠ 0 → m.divisors.card ^ k ≤ C * m) :
    ∃ T : ℕ, 1 ≤ T ∧ (∀ m : ℕ, 1 ≤ m → m ≤ 577 * H ^ 4 → m.divisors.card ≤ T) ∧
      T ^ k ≤ (C + 1) * (577 * H ^ 4) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 577 * H ^ 4 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]; have : 1 ≤ H ^ 4 := Nat.one_le_pow _ _ hH; omega
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (Finset.Icc 1 M).sup fun m => m.divisors.card := ⟨_, rfl⟩
  have hTb : ∀ m : ℕ, 1 ≤ m → m ≤ 577 * H ^ 4 → m.divisors.card ≤ T := by
    intro m hm1 hm2
    have hmem : m ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hm1, by rw [hM]; exact hm2⟩
    rw [hT]
    exact Finset.le_sup (f := fun m => m.divisors.card) hmem
  have hT1 : 1 ≤ T := by
    have := hTb 1 le_rfl (by rw [← hM]; exact hM1)
    simpa using this
  refine ⟨T, hT1, hTb, ?_⟩
  obtain ⟨m, hm, hmT⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 M)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩ (fun m => m.divisors.card)
  rw [hT, hmT]
  have hm' := Finset.mem_Icc.mp hm
  calc m.divisors.card ^ k ≤ C * m := hC m (by omega)
    _ ≤ (C + 1) * (577 * H ^ 4) := by rw [← hM]; exact Nat.mul_le_mul (by omega) hm'.2

/-- **The lattice count at any depth.**  For `16 H² ≤ 2^n` and a divisor bound `T` up to
`577 H⁴`, some `R` has `#exceptions ≤ 2 E₁ F + 4 R F` and `(R F)³ 2^n ≤ F³ 2^n + 8 X F²`,
`F = fib (n + 2)`, `X = 2^22 (9T + 1) H⁶`. -/
theorem lattice_count {H n T : ℕ} (hnH : 16 * H ^ 2 ≤ 2 ^ n)
    (hTb : ∀ m : ℕ, 1 ≤ m → m ≤ 577 * H ^ 4 → m.divisors.card ≤ T) :
    ∃ R : ℕ, (exceptions H).ncard ≤ 2 * E₁ H n * Nat.fib (n + 2) + 4 * R * Nat.fib (n + 2) ∧
      (R * Nat.fib (n + 2)) ^ 3 * 2 ^ n ≤ Nat.fib (n + 2) ^ 3 * 2 ^ n +
        8 * (2 ^ 22 * (9 * T + 1) * H ^ 6) * Nat.fib (n + 2) ^ 2 := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = Nat.fib (n + 2) := ⟨_, rfl⟩
  rw [← hF]
  have hF1 : 1 ≤ F := by rw [hF]; exact Nat.fib_pos.mpr (by omega)
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = 2 ^ 22 * (9 * T + 1) * H ^ 6 := ⟨_, rfl⟩
  rw [← hX]
  have hex : ∃ r : ℕ, 1 ≤ r ∧ X ≤ r ^ 3 * F * 2 ^ n := by
    refine ⟨X + 1, by omega, ?_⟩
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    calc X ≤ X + 1 := by omega
      _ ≤ (X + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      _ = (X + 1) ^ 3 * 1 * 1 := by ring
      _ ≤ (X + 1) ^ 3 * F * 2 ^ n := by gcongr
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = Nat.find hex := ⟨_, rfl⟩
  have hRspec := Nat.find_spec hex
  rw [← hRdef] at hRspec
  obtain ⟨hR1, hRX⟩ := hRspec
  have hRmin : 2 ≤ R → (R - 1) ^ 3 * F * 2 ^ n < X := by
    intro h2R
    have := Nat.find_min hex (show R - 1 < Nat.find hex by omega)
    push Not at this
    exact this (by omega)
  have hE₀ : E₁ H n ≤ E₁ H n + R := Nat.le_add_right _ _
  have hcount := exceptions_le_lattice hnH hTb hE₀
  rw [← hF] at hcount
  have hXR : 2 ^ 22 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 / (2 ^ n * ((E₁ H n + R : ℕ) : ℝ) ^ 2) ≤
      (R : ℝ) * F := by
    have hXR' : (X : ℝ) ≤ (R : ℝ) ^ 3 * F * 2 ^ n := by exact_mod_cast hRX
    rw [hX] at hXR'
    push_cast at hXR'
    have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    have hRE : (R : ℝ) ≤ ((E₁ H n + R : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left R (E₁ H n)
    rw [div_le_iff₀ (by positivity)]
    have hsq : (R : ℝ) ^ 2 ≤ ((E₁ H n + R : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hRE 2
    have hRF : 0 ≤ (R : ℝ) * F * 2 ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq hRF]
  have hreal : ((exceptions H).ncard : ℝ) ≤ 2 * (E₁ H n : ℝ) * F + 4 * (R : ℝ) * F := by
    have e : ((E₁ H n + R : ℕ) : ℝ) * F = (E₁ H n : ℝ) * F + (R : ℝ) * F := by push_cast; ring
    linarith [hcount, hXR, e]
  refine ⟨R, by exact_mod_cast hreal, ?_⟩
  rcases Nat.lt_or_ge R 2 with hR2 | hR2
  · have : R = 1 := by omega
    rw [this, one_mul]; exact Nat.le_add_right _ _
  · have h1' := (hRmin hR2).le
    have h8 : R ^ 3 ≤ 8 * (R - 1) ^ 3 := by
      have : R ≤ 2 * (R - 1) := by omega
      calc R ^ 3 ≤ (2 * (R - 1)) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 8 * (R - 1) ^ 3 := by ring
    calc (R * F) ^ 3 * 2 ^ n = R ^ 3 * F * 2 ^ n * F ^ 2 := by ring
      _ ≤ 8 * (R - 1) ^ 3 * F * 2 ^ n * F ^ 2 := by gcongr
      _ = 8 * ((R - 1) ^ 3 * F * 2 ^ n) * F ^ 2 := by ring
      _ ≤ 8 * X * F ^ 2 := by gcongr
      _ ≤ F ^ 3 * 2 ^ n + 8 * X * F ^ 2 := Nat.le_add_left _ _

/-! ## The golden ratio in base 2 -/

open Real in
theorem logb_golden_le_one : Real.logb 2 goldenRatio ≤ 1 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) goldenRatio_pos, Real.rpow_one]
  exact goldenRatio_lt_two.le

open Real in
theorem half_le_logb_golden : 1 / 2 ≤ Real.logb 2 goldenRatio := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) goldenRatio_pos]
  have h : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ goldenRatio ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
      goldenRatio_sq]
    norm_num
    have := one_lt_goldenRatio
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) goldenRatio_pos.le (by norm_num)).mp h

open Real in
/-- `φ^n = (2^n)^(log₂ φ)`. -/
theorem golden_pow_eq (n : ℕ) :
    goldenRatio ^ n = ((2 : ℝ) ^ n) ^ Real.logb 2 goldenRatio := by
  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) goldenRatio_pos,
    Real.rpow_natCast]

open Real in
/-- `fib (n + 2) ≤ 2 φ^n`. -/
theorem fib_le_two_golden (n : ℕ) : (Nat.fib (n + 2) : ℝ) ≤ 2 * goldenRatio ^ n := by
  have h : goldenRatio * (Nat.fib (n + 2) : ℝ) + Nat.fib (n + 1) = goldenRatio ^ (n + 2) :=
    Real.goldenRatio_mul_fib_succ_add_fib (n + 1)
  have h0 : (0 : ℝ) ≤ Nat.fib (n + 1) := Nat.cast_nonneg _
  have hφ := goldenRatio_pos
  have h1 : (Nat.fib (n + 2) : ℝ) ≤ goldenRatio * goldenRatio ^ n := by
    have : goldenRatio * (Nat.fib (n + 2) : ℝ) ≤ goldenRatio * (goldenRatio * goldenRatio ^ n) := by
      rw [show goldenRatio * (goldenRatio * goldenRatio ^ n) = goldenRatio ^ (n + 2) by ring]
      linarith
    exact le_of_mul_le_mul_left this hφ
  have h2 : goldenRatio * goldenRatio ^ n ≤ 2 * goldenRatio ^ n :=
    mul_le_mul_of_nonneg_right goldenRatio_lt_two.le (by positivity)
  linarith

/-! ## The cap -/

set_option maxHeartbeats 1000000 in
open Real in
/-- **The lattice ruler at its cap.**  Every exponent `p/q` above `3/(2 − log₂ φ) ≈ 2.2975` is a
mark: `3q < p (2 − log₂ φ) → ExceptionExponent p q`.  Depth `n` least with `16 H^(p/q) ≤ 2^n`,
divisor bound `τ(m)^k ≤ C m` with `2/k ≤ (p/q)(2 − log₂ φ) − 3`. -/
@[blueprint (title := "Every exponent above 3/(2 - log2 phi) is a mark of the ruler")]
theorem capMark {p q : ℕ} (hq : 0 < q)
    (hpq : 3 * (q : ℝ) < p * (2 - Real.logb 2 goldenRatio)) : ExceptionExponent p q := by
  classical
  have hl1 : Real.logb 2 goldenRatio ≤ 1 := logb_golden_le_one
  have hlh : 1 / 2 ≤ Real.logb 2 goldenRatio := half_le_logb_golden
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.logb 2 goldenRatio := ⟨_, rfl⟩
  rw [← hl] at hl1 hlh hpq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (p : ℝ) / q := ⟨_, rfl⟩
  have hep : e * q = p := by rw [he]; field_simp
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hs : 3 < e * (2 - l) := by
    have h : 3 * (q : ℝ) < e * (2 - l) * q := by
      rw [mul_right_comm, hep]; exact hpq
    exact lt_of_mul_lt_mul_right h hq'.le
  have he2 : 2 ≤ e := by
    have : e * (2 - l) ≤ e * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) he0
    linarith
  -- the divisor exponent `k`
  have hs0 : 0 < e * (2 - l) - 3 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (e * (2 - l) - 3))
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hsk : 2 / (k : ℝ) ≤ e * (2 - l) - 3 := by
    rw [div_lt_iff₀ hs0] at hk
    rw [div_le_iff₀ hk0]; linarith
  obtain ⟨Ck, hCk⟩ := card_divisors_pow_le k
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (((Ck + 1) * 577 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast (by omega : 1 ≤ (Ck + 1) * 577)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 64 ^ 3 + 2 ^ 30 * 40 * D := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 3968 + 4 * M := ⟨_, rfl⟩
  refine ⟨⌈C₀ ^ q⌉₊, fun H => ?_⟩
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [exceptions_zero, Set.ncard_empty, zero_pow hq.ne']; exact Nat.zero_le _
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (H : ℝ) ^ e := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_rpow hH1 he0
  have hA0 : 0 < A := by linarith
  -- the depth
  have hexn : ∃ n : ℕ, 16 * A ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (16 * A) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Nat.find hexn := ⟨_, rfl⟩
  have hx1 : 16 * A ≤ (2 : ℝ) ^ n := by rw [hn]; exact Nat.find_spec hexn
  have hx2 : (2 : ℝ) ^ n ≤ 32 * A := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero]; linarith
    · have hmin := Nat.find_min hexn (show n - 1 < Nat.find hexn by omega)
      have hlt : (2 : ℝ) ^ (n - 1) < 16 * A := not_le.mp hmin
      have e2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      linarith
  have hH2A : (H : ℝ) ^ 2 ≤ A := by
    rw [hA, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by push_cast; linarith)
  have hnH : 16 * H ^ 2 ≤ 2 ^ n := by
    have : (16 : ℝ) * (H : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by linarith
    exact_mod_cast this
  obtain ⟨T, hT1, hTb, hTk⟩ := divisor_T (H := H) hH hCk
  obtain ⟨R, hcount, hRF⟩ := lattice_count hnH hTb
  -- casts
  have hcountR : ((exceptions H).ncard : ℝ) ≤
      2 * (E₁ H n : ℝ) * Nat.fib (n + 2) + 4 * (R : ℝ) * Nat.fib (n + 2) := by
    exact_mod_cast hcount
  have hRFR : ((R : ℝ) * Nat.fib (n + 2)) ^ 3 * (2 : ℝ) ^ n ≤ (Nat.fib (n + 2) : ℝ) ^ 3 * 2 ^ n +
      8 * (2 ^ 22 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6) * (Nat.fib (n + 2) : ℝ) ^ 2 := by
    exact_mod_cast hRF
  have hEn : E₁ H n * 2 ^ n ≤ 768 * H ^ 3 + 7 * 2 ^ n := by
    unfold E₁; rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hER : (E₁ H n : ℝ) * (2 : ℝ) ^ n ≤ 768 * (H : ℝ) ^ 3 + 7 * (2 : ℝ) ^ n := by
    exact_mod_cast hEn
  have hTkR : (T : ℝ) ^ k ≤ D * (H : ℝ) ^ 4 := by
    have : T ^ k ≤ ((Ck + 1) * 577) * H ^ 4 := by rw [mul_assoc]; exact hTk
    rw [hD]; exact_mod_cast this
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = Nat.fib (n + 2) := ⟨_, rfl⟩
  rw [← hF] at hcountR hRFR
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hxd] at hx1 hx2 hRFR hER
  have hx0 : 0 < x := by linarith
  have hFR : (F : ℝ) ≤ 2 * x ^ l := by
    rw [hF, hxd, hl, ← golden_pow_eq n]; exact fib_le_two_golden n
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hxl0 : 0 ≤ x ^ l := by positivity
  have hxl : x ^ l ≤ 32 * A := by
    calc x ^ l ≤ (32 * A) ^ l := Real.rpow_le_rpow hx0.le hx2 (by linarith)
      _ = (32 : ℝ) ^ l * A ^ l := Real.mul_rpow (by norm_num) hA0.le
      _ ≤ 32 * A := by
        have h1 : (32 : ℝ) ^ l ≤ 32 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32) hl1
        have h2 : A ^ l ≤ A := by simpa using Real.rpow_le_rpow_of_exponent_le hA1 hl1
        exact mul_le_mul h1 h2 (by positivity) (by norm_num)
  -- term one: the rank-three cells
  have key1 : (H : ℝ) ^ 3 * x ^ l ≤ A * x := by
    have h3 : (H : ℝ) ^ 3 ≤ A ^ (2 - l) := by
      rw [hA, ← Real.rpow_mul hH0.le, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (by push_cast; linarith)
    have h4 : A ^ (2 - l) = A * A ^ (1 - l) := by
      rw [show 2 - l = 1 + (1 - l) by ring, Real.rpow_add hA0, Real.rpow_one]
    have h5 : A ^ (1 - l) ≤ x ^ (1 - l) := Real.rpow_le_rpow hA0.le (by linarith) (by linarith)
    have h6 : x ^ (1 - l) * x ^ l = x := by
      rw [← Real.rpow_add hx0]; simp
    calc (H : ℝ) ^ 3 * x ^ l ≤ A * A ^ (1 - l) * x ^ l := by
          rw [← h4]; exact mul_le_mul_of_nonneg_right h3 hxl0
      _ ≤ A * x ^ (1 - l) * x ^ l := by gcongr
      _ = A * x := by rw [mul_assoc, h6]
  have term1 : (E₁ H n : ℝ) * F ≤ 1984 * A := by
    have h : (E₁ H n : ℝ) * F * x ≤ 1984 * A * x := by
      calc (E₁ H n : ℝ) * F * x = ((E₁ H n : ℝ) * x) * F := by ring
        _ ≤ (768 * (H : ℝ) ^ 3 + 7 * x) * (2 * x ^ l) :=
            mul_le_mul hER hFR hF0 (by positivity)
        _ = 1536 * ((H : ℝ) ^ 3 * x ^ l) + 14 * x * x ^ l := by ring
        _ ≤ 1536 * (A * x) + 14 * x * (32 * A) := by gcongr
        _ = 1984 * A * x := by ring
    exact le_of_mul_le_mul_right h hx0
  -- term two: the plane cells
  have hTR : (T : ℝ) ≤ D * (H : ℝ) ^ ((4 : ℝ) / k) := by
    have hpow : (D * (H : ℝ) ^ ((4 : ℝ) / k)) ^ k = D ^ k * (H : ℝ) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ ((4 : ℝ) / k)) k, ← Real.rpow_mul hH0.le,
        div_mul_cancel₀ _ hk0.ne']
      norm_num
    have hDk : D ≤ D ^ k := le_self_pow₀ hD1 (by omega)
    have h : (T : ℝ) ^ k ≤ (D * (H : ℝ) ^ ((4 : ℝ) / k)) ^ k := by
      rw [hpow]
      calc (T : ℝ) ^ k ≤ D * (H : ℝ) ^ 4 := hTkR
        _ ≤ D ^ k * (H : ℝ) ^ 4 := by gcongr
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp h
  have hexp : (H : ℝ) ^ ((4 : ℝ) / k) * (H : ℝ) ^ 6 * A ^ (2 * l - 1) ≤ A ^ 3 := by
    rw [hA, ← Real.rpow_mul hH0.le, ← Real.rpow_natCast ((H : ℝ) ^ e) 3, ← Real.rpow_mul hH0.le,
      ← Real.rpow_natCast (H : ℝ) 6, ← Real.rpow_add hH0, ← Real.rpow_add hH0]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    have h4k : (4 : ℝ) / k = 2 * (2 / k) := by ring
    push_cast
    nlinarith [hsk, h4k]
  have hx2l : x ^ l * x ^ l ≤ 32 * A ^ (2 * l - 1) * x := by
    have h1 : x ^ l * x ^ l = x ^ (2 * l - 1) * x := by
      rw [← Real.rpow_add hx0, show l + l = (2 * l - 1) + 1 by ring, Real.rpow_add hx0,
        Real.rpow_one]
    have h2 : x ^ (2 * l - 1) ≤ 32 * A ^ (2 * l - 1) := by
      calc x ^ (2 * l - 1) ≤ (32 * A) ^ (2 * l - 1) :=
            Real.rpow_le_rpow hx0.le hx2 (by linarith)
        _ = (32 : ℝ) ^ (2 * l - 1) * A ^ (2 * l - 1) := Real.mul_rpow (by norm_num) hA0.le
        _ ≤ 32 * A ^ (2 * l - 1) := by
          have : (32 : ℝ) ^ (2 * l - 1) ≤ 32 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32)
              (show 2 * l - 1 ≤ 1 by linarith)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 hx0.le
  have hX : 8 * (2 ^ 22 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6) * (F : ℝ) ^ 2 ≤
      2 ^ 30 * 40 * D * A ^ 3 * x := by
    have hT10 : 9 * (T : ℝ) + 1 ≤ 10 * T := by
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      linarith
    have hF2 : (F : ℝ) ^ 2 ≤ 4 * (x ^ l * x ^ l) := by
      calc (F : ℝ) ^ 2 ≤ (2 * x ^ l) ^ 2 := pow_le_pow_left₀ hF0 hFR 2
        _ = 4 * (x ^ l * x ^ l) := by ring
    have hHA : 0 ≤ (H : ℝ) ^ ((4 : ℝ) / k) := by positivity
    calc 8 * (2 ^ 22 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6) * (F : ℝ) ^ 2
        ≤ 8 * (2 ^ 22 * (10 * T) * (H : ℝ) ^ 6) * (4 * (x ^ l * x ^ l)) := by gcongr
      _ = 2 ^ 25 * 40 * T * (H : ℝ) ^ 6 * (x ^ l * x ^ l) := by ring
      _ ≤ 2 ^ 25 * 40 * (D * (H : ℝ) ^ ((4 : ℝ) / k)) * (H : ℝ) ^ 6 *
          (32 * A ^ (2 * l - 1) * x) := by gcongr
      _ = 2 ^ 30 * 40 * D * ((H : ℝ) ^ ((4 : ℝ) / k) * (H : ℝ) ^ 6 * A ^ (2 * l - 1)) * x := by
          ring
      _ ≤ 2 ^ 30 * 40 * D * A ^ 3 * x := by gcongr
  have term2 : (R : ℝ) * F ≤ M * A := by
    have hF3 : (F : ℝ) ^ 3 ≤ 64 ^ 3 * A ^ 3 := by
      calc (F : ℝ) ^ 3 ≤ (64 * A) ^ 3 := pow_le_pow_left₀ hF0 (by linarith) 3
        _ = 64 ^ 3 * A ^ 3 := by ring
    have h : ((R : ℝ) * F) ^ 3 ≤ M * A ^ 3 := by
      have h' : ((R : ℝ) * F) ^ 3 * x ≤ M * A ^ 3 * x := by
        calc ((R : ℝ) * F) ^ 3 * x ≤ (F : ℝ) ^ 3 * x +
              8 * (2 ^ 22 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6) * (F : ℝ) ^ 2 := hRFR
          _ ≤ 64 ^ 3 * A ^ 3 * x + 2 ^ 30 * 40 * D * A ^ 3 * x := by gcongr
          _ = M * A ^ 3 * x := by rw [hM]; ring
      exact le_of_mul_le_mul_right h' hx0
    have hM3 : M * A ^ 3 ≤ (M * A) ^ 3 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hM1 (by norm_num)) (by positivity)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp (h.trans hM3)
  -- assembly
  have htot : ((exceptions H).ncard : ℝ) ≤ C₀ * A := by
    rw [hC₀]; linarith [hcountR, term1, term2]
  have hAq : A ^ q = (H : ℝ) ^ p := by
    rw [hA, ← Real.rpow_natCast ((H : ℝ) ^ e) q, ← Real.rpow_mul hH0.le, hep, Real.rpow_natCast]
  have hfin : ((exceptions H).ncard : ℝ) ^ q ≤ C₀ ^ q * (H : ℝ) ^ p := by
    rw [← hAq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) htot q
  have hceil : C₀ ^ q * (H : ℝ) ^ p ≤ (⌈C₀ ^ q⌉₊ : ℝ) * (H : ℝ) ^ p :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast hfin.trans hceil

open Real in
/-- `log₂ φ < 16/23`, from `φ^23 = 28657 φ + 17711 < 2^16`. -/
theorem logb_golden_lt : Real.logb 2 goldenRatio < 16 / 23 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) goldenRatio_pos]
  have h23 : goldenRatio ^ 23 < ((2 : ℝ) ^ ((16 : ℝ) / 23)) ^ 23 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((16 : ℝ) / 23)) 23, ← Real.rpow_mul (by norm_num)]
    have hφ : goldenRatio * (Nat.fib 23 : ℝ) + Nat.fib 22 = goldenRatio ^ 23 :=
      Real.goldenRatio_mul_fib_succ_add_fib 22
    have h23 : Nat.fib 23 = 28657 := by decide
    have h22 : Nat.fib 22 = 17711 := by decide
    rw [h23, h22] at hφ
    have hs5 : √5 < 2.24 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hφlt : goldenRatio < 1.62 := by
      rw [Real.goldenRatio]; linarith
    rw [← hφ]
    norm_num
    linarith
  exact lt_of_pow_lt_pow_left₀ 23 (by positivity) h23

/-- **The mark `23/10`.**  The exceptions of height `≤ H` number `O(H^2.3)` (`capMark`). -/
@[blueprint (title := "The exception count of the ruler is O(H^2.3)")]
theorem exceptionExponent_23_10 : ExceptionExponent 23 10 :=
  capMark (by norm_num) (by push_cast; linarith [logb_golden_lt])

end NormalNumbers.BorelClass.LatticeCap
