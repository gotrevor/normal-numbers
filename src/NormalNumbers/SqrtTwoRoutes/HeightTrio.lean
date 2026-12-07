/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrioEleven

/-!
# The trio `{1, 3, 5}` window intercept is `log₂ H + O(1)` in the height of `3x`

Read `TrioEleven.lean` and `MonicJunction.lean`.

Let `y = 3x` be an irrational root of `a Y² + b Y + c` with integer coefficients of absolute value
at most `H`.

* `quad_sep` (explicit quadratic Liouville): `1/(4 H q²) ≤ |y − p/q|`.  From
  `P(z) = (z − y)(a(z + y) + b)`, `(2ay + b)² = b² − 4ac ≤ 5H²`, and `|a p² + b p q + c q²| ≥ 1`.
* `zeroRun_height`: a zero run `[u, v)` of `y` has `2^v < 8H · 4^u`.
* **`height_window`**: every `[N, 2N + log₂ H + 10)` has `11` in `x`, `3x` or `5x`.
* **`lower`**: for `y` the positive root of `Y² + H Y − 1` (`H ≥ 2`, height `H`, `0 < y < 1/H`,
  irrational since `H² < H² + 4 < (H + 1)²`), none of `x, 3x, 5x` has `11` at a start `i` with
  `i + 2 ≤ log₂ H`.  **`intercept_lower`**: an intercept `C` valid for this `x` has
  `log₂ H ≤ C + 1`.  This lower example is an initial run near an integer.

So the least intercept valid over heights `≤ H` lies in `[log₂ H − 1, log₂ H + 10]`.

**Weight.**  Two-sided: the uniform intercept over quadratic heights `≤ H` is `log₂ H + O(1)`,
quantifying why `TrioEleven`'s constant must depend on the polynomial.  A three-way disjunction;
`√2` alone stays open.
-/

namespace NormalNumbers.SqrtTwoRoutes.HeightTrio

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin TrioEleven PairSqrtCount

/-- **Explicit quadratic Liouville bound.** -/
theorem quad_sep {y : ℝ} {a b c : ℤ} {H : ℝ} (hy : Irrational y) (ha0 : a ≠ 0)
    (root : (a : ℝ) * y ^ 2 + b * y + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    1 / (4 * H * (q : ℝ) ^ 2) ≤ |y - p / q| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases far : 1 ≤ |y - p / q|
  · refine le_trans ?_ far
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg ((q : ℝ) - 1), show (1 : ℝ) ≤ q from by exact_mod_cast hq]
  push Not at far
  set z : ℝ := p / q
  have fac : (a : ℝ) * z ^ 2 + b * z + c = (z - y) * (a * (z + y) + b) := by
    have : (a : ℝ) * z ^ 2 + b * z + c =
        (a : ℝ) * z ^ 2 + b * z + c - (a * y ^ 2 + b * y + c) := by
      rw [root]; ring
    rw [this]; ring
  have disc : ((2 : ℝ) * a * y + b) ^ 2 = b ^ 2 - 4 * a * c := by
    have e : (a : ℝ) * y ^ 2 + b * y = -c := by linarith
    calc ((2 : ℝ) * a * y + b) ^ 2
        = 4 * (a : ℝ) * ((a : ℝ) * y ^ 2 + (b : ℝ) * y) + (b : ℝ) ^ 2 := by
          ring
      _ = (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) := by rw [e]; ring
  have d5 : ((2 : ℝ) * a * y + b) ^ 2 ≤ 9 * H ^ 2 := by
    rw [disc]
    have h1 : (b : ℝ) ^ 2 ≤ H ^ 2 := by
      have := sq_abs (b : ℝ); nlinarith [abs_nonneg (b : ℝ)]
    have h2 : -(4 * (a : ℝ) * c) ≤ 4 * H ^ 2 := by
      have := abs_mul (a : ℝ) c
      have h3 : |(a : ℝ) * c| ≤ H * H := by
        rw [this]; exact mul_le_mul ha hc (abs_nonneg _) (by linarith)
      nlinarith [neg_abs_le ((a : ℝ) * c)]
    nlinarith
  have tay : |(2 : ℝ) * a * y + b| ≤ 3 * H := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ 3 * H by linarith)]
    exact sq_le_sq.mp (by nlinarith)
  have big : |(a : ℝ) * (z + y) + b| ≤ 4 * H := by
    have e : (a : ℝ) * (z + y) + b = (2 * a * y + b) + a * (z - y) := by ring
    rw [e]
    calc |(2 * (a : ℝ) * y + b) + a * (z - y)| ≤ |2 * (a : ℝ) * y + b| + |(a : ℝ) * (z - y)| :=
          abs_add_le _ _
      _ ≤ 3 * H + H * 1 := by
          gcongr
          rw [abs_mul]
          exact mul_le_mul ha (by rw [abs_sub_comm]; exact far.le) (abs_nonneg _) (by linarith)
      _ = 4 * H := by ring
  -- the integer value is nonzero
  have num : (a : ℝ) * z ^ 2 + b * z + c =
      ((a * p ^ 2 + b * p * q + c * q ^ 2 : ℤ) : ℝ) / q ^ 2 := by
    simp only [z]; push_cast; field_simp
  have nz : a * p ^ 2 + b * p * q + c * q ^ 2 ≠ 0 := by
    intro h0
    have zero : (z - y) * (a * (z + y) + b) = 0 := by rw [← fac, num, h0]; simp
    rcases mul_eq_zero.mp zero with h | h
    · exact hy ⟨p / q, by simp only [z] at h; push_cast; linarith⟩
    · have ha0' : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
      have : y = (-(b : ℝ) - a * z) / a := by field_simp; linarith
      exact hy ⟨(-b - a * (p / q : ℚ)) / a, by rw [this]; simp only [z]; push_cast; ring⟩
  have one : (1 : ℝ) ≤ |((a * p ^ 2 + b * p * q + c * q ^ 2 : ℤ) : ℝ)| := by
    have := Int.one_le_abs nz
    exact_mod_cast this
  have key : 1 / (q : ℝ) ^ 2 ≤ |z - y| * (4 * H) := by
    have e1 : |(a : ℝ) * z ^ 2 + b * z + c| =
        |((a * p ^ 2 + b * p * q + c * q ^ 2 : ℤ) : ℝ)| / q ^ 2 := by
      rw [num, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)]
    have e2 : |(a : ℝ) * z ^ 2 + b * z + c| ≤ |z - y| * (4 * H) := by
      rw [fac, abs_mul]; exact mul_le_mul_of_nonneg_left big (abs_nonneg _)
    calc 1 / (q : ℝ) ^ 2 ≤ |((a * p ^ 2 + b * p * q + c * q ^ 2 : ℤ) : ℝ)| / q ^ 2 := by gcongr
      _ ≤ _ := e1 ▸ e2
  rw [abs_sub_comm] at key
  rw [div_le_iff₀ (by positivity)]
  have : 0 < H := by linarith
  calc (1 : ℝ) = 1 / (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := by field_simp
    _ ≤ |y - z| * (4 * H) * (q : ℝ) ^ 2 := by gcongr
    _ = |y - z| * (4 * H * (q : ℝ) ^ 2) := by ring

/-- **Zero runs of a quadratic irrational of height `H`.** -/
theorem zeroRun_height {y : ℝ} {a b c : ℤ} {H : ℝ} (hy : Irrational y) (ha0 : a ≠ 0)
    (root : (a : ℝ) * y ^ 2 + b * y + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (u v : ℕ) (huv : u ≤ v)
    (hrun : ∀ p, u ≤ p → p < v → dg y p = 0) : (2 : ℝ) ^ v < 8 * H * 2 ^ (2 * u) := by
  obtain ⟨P, hP⟩ := LinkGaps.dyadic_approx_of_run (a := Int.fract y) (w := 0)
    (Int.fract_nonneg y) le_rfl huv (fun i hi1 hi2 => by
      have := hrun i hi1 hi2
      unfold dg at this
      rw [this]; simp [digitOf])
  have happ : |y - ((P + ⌊y⌋ * 2 ^ u : ℤ) : ℝ) / ((2 ^ u : ℕ) : ℝ)| < 1 / 2 ^ v := by
    have : y - ((P + ⌊y⌋ * 2 ^ u : ℤ) : ℝ) / ((2 ^ u : ℕ) : ℝ) = (Int.fract y - 0) - P / 2 ^ u := by
      rw [Int.fract]; push_cast; field_simp; ring
    rw [this]; exact hP
  have sep := quad_sep hy ha0 root hH1 ha hb hc (P + ⌊y⌋ * 2 ^ u) (q := 2 ^ u) (by positivity)
  have hq : (((2 ^ u : ℕ) : ℝ)) ^ 2 = 2 ^ (2 * u) := by push_cast; rw [← pow_mul, mul_comm]
  rw [hq] at sep
  have h1 : 1 / (4 * H * 2 ^ (2 * u)) < 1 / (2 : ℝ) ^ v := lt_of_le_of_lt sep happ
  have hpos : (0 : ℝ) < 4 * H * 2 ^ (2 * u) := by positivity
  rw [div_lt_div_iff₀ hpos (by positivity)] at h1
  nlinarith [show (0 : ℝ) < 2 ^ (2 * u) by positivity]

/-- **The height window**: `11` in `x`, `3x` or `5x` in every `[N, 2N + log₂ H + 10)`. -/
theorem height_window {x : ℝ} {a b c : ℤ} {H : ℕ} (hy : Irrational (3 * x)) (ha0 : a ≠ 0)
    (root : (a : ℝ) * (3 * x) ^ 2 + b * (3 * x) + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (N : ℕ) :
    ∃ i, N ≤ i ∧ i < 2 * N + (Nat.log 2 H + 10) ∧ TrioHit 5 x i := by
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have run := zeroRun_height hy ha0 root hH ha hb hc
  obtain ⟨i, h1, h2, h3⟩ := trio_window_of (m := 5) (h := 0) (t := 3) (d := 2) (A := 8 * H)
    (by norm_num) (by norm_num) (by norm_num) run N (N + (Nat.log 2 H + 10)) (by
      have hlog : (H : ℝ) < 2 ^ (Nat.log 2 H + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) H
      have hmax : max (8 * (H : ℝ) * 2 ^ (2 * (0 + 1) + (3 + 1))) (2 ^ (0 + 3 + 2)) ≤
          2 ^ (Nat.log 2 H + 10) := by
        rw [max_le_iff]
        constructor
        · have : (2 : ℝ) ^ (Nat.log 2 H + 10) = 2 ^ (Nat.log 2 H + 1) * 512 := by
            rw [show Nat.log 2 H + 10 = (Nat.log 2 H + 1) + 9 by ring, pow_add]; norm_num
          rw [this]; norm_num; nlinarith
        · exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc max (8 * (H : ℝ) * 2 ^ (2 * (0 + 1) + (3 + 1))) (2 ^ (0 + 3 + 2)) * 2 ^ (2 * N)
          ≤ 2 ^ (Nat.log 2 H + 10) * 2 ^ (2 * N) := by gcongr
        _ = 2 ^ (N + (N + (Nat.log 2 H + 10))) := by rw [← pow_add]; ring_nf)
  exact ⟨i, h1, by omega, h3⟩

/-! ## The lower example -/

/-- A digit of a small nonnegative number vanishes. -/
theorem dg_small {z : ℝ} (hz : 0 ≤ z) {i : ℕ} (h : z * 2 ^ (i + 1) < 1) : dg z i = 0 := by
  have e := dg_eq z i
  unfold Adder.rdigit at e
  have f1 : ⌊z * 2 ^ (i + 1)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, h⟩
  have f2 : ⌊z * 2 ^ i⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, by
    have : z * 2 ^ i ≤ z * 2 ^ (i + 1) := by
      apply mul_le_mul_of_nonneg_left _ hz; exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith⟩
  rw [f1, f2] at e
  omega

/-- The positive root of `Y² + H Y − 1`. -/
noncomputable def ylow (H : ℕ) : ℝ := (Real.sqrt ((H : ℝ) ^ 2 + 4) - H) / 2

theorem ylow_root (H : ℕ) : ylow H ^ 2 + H * ylow H - 1 = 0 := by
  unfold ylow
  have := Real.sq_sqrt (show (0 : ℝ) ≤ (H : ℝ) ^ 2 + 4 by positivity)
  nlinarith

theorem ylow_pos (H : ℕ) : 0 < ylow H := by
  unfold ylow
  have : (H : ℝ) < Real.sqrt ((H : ℝ) ^ 2 + 4) :=
    (Real.lt_sqrt (by positivity)).mpr (by linarith)
  linarith

theorem ylow_lt (H : ℕ) : ylow H * H < 1 := by
  have r := ylow_root H
  have p := ylow_pos H
  nlinarith

theorem ylow_irrational {H : ℕ} (hH : 2 ≤ H) : Irrational (ylow H) := by
  have hsq : ¬IsSquare (H ^ 2 + 4) := by
    rintro ⟨r, hr⟩
    have lo : H < r := by nlinarith
    have hi : r < H + 1 := by nlinarith
    omega
  have hs : Irrational (Real.sqrt ((H ^ 2 + 4 : ℕ) : ℝ)) := irrational_sqrt_natCast_iff.mpr hsq
  push_cast at hs
  unfold ylow
  have := (hs.sub_natCast H).div_natCast (m := 2) (by norm_num)
  simpa using this

/-- **The lower example**: for `H ≥ 2`, `x = ylow H / 3` has `3x` a root of `Y² + H Y − 1` (height
`H`), and none of `x, 3x, 5x` has `11` at a start `i` with `i + 2 ≤ log₂ H`. -/
theorem lower {H : ℕ} (hH : 2 ≤ H) :
    Irrational (3 * (ylow H / 3)) ∧ (3 * (ylow H / 3)) ^ 2 + H * (3 * (ylow H / 3)) - 1 = 0 ∧
      ∀ i, i + 2 ≤ Nat.log 2 H → ¬TrioHit 5 (ylow H / 3) i := by
  have e3 : 3 * (ylow H / 3) = ylow H := by ring
  refine ⟨by rw [e3]; exact ylow_irrational hH, by rw [e3]; exact ylow_root H, ?_⟩
  intro i hi
  have p := ylow_pos H
  have l := ylow_lt H
  have hpow : (2 : ℝ) ^ (i + 2) ≤ H := by
    have := Nat.pow_le_of_le_log (b := 2) (by omega) hi
    exact_mod_cast this
  have Hpos : (0 : ℝ) < H := by positivity
  have small (k : ℝ) (hk0 : 0 ≤ k) (hk : k ≤ 5 / 3) (j : ℕ) (hj : j ≤ i) :
      dg (k * ylow H) j = 0 := by
    apply dg_small (by positivity)
    have h2 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (i + 1) * 2 = 2 ^ (i + 2) := by ring
    have : k * ylow H * 2 ^ (j + 1) ≤ 5 / 3 * ylow H * 2 ^ (i + 1) := by gcongr
    have : 5 / 3 * ylow H * 2 ^ (i + 1) < 1 := by
      have : ylow H * 2 ^ (i + 2) < 1 := by
        calc ylow H * 2 ^ (i + 2) ≤ ylow H * H := by gcongr
          _ < 1 := l
      nlinarith
    linarith
  unfold TrioHit Hit
  rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩)
  · have := small (1 / 3) (by norm_num) (by norm_num) i le_rfl
    rw [show 1 / 3 * ylow H = ylow H / 3 by ring] at this; omega
  · have := small 1 (by norm_num) (by norm_num) i le_rfl
    rw [show 3 * (ylow H / 3) = 1 * ylow H by ring] at h1; omega
  · have := small (5 / 3) (by norm_num) le_rfl i le_rfl
    rw [show ((5 : ℕ) : ℝ) * (ylow H / 3) = 5 / 3 * ylow H by push_cast; ring] at h1; omega

/-- **The intercept is at least `log₂ H − 1`**: if every window `[N, 2N + C)` has a trio hit for the
lower example, then `log₂ H ≤ C + 1`. -/
theorem intercept_lower {H C : ℕ} (hH : 2 ≤ H)
    (hC : ∀ N, ∃ i, N ≤ i ∧ i < 2 * N + C ∧ TrioHit 5 (ylow H / 3) i) : Nat.log 2 H ≤ C + 1 := by
  obtain ⟨i, _, hi, hit⟩ := hC 0
  by_contra hlt
  exact (lower hH).2.2 i (by omega) hit

end NormalNumbers.SqrtTwoRoutes.HeightTrio
