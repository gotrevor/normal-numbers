/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JointHeightNorm
import NormalNumbers.SqrtTwoRoutes.PairWindowNorm
import NormalNumbers.SqrtTwoRoutes.HeightMenu

/-!
# The height-uniform pair window `[N, max (3N + 2 log₂ H, 2N + 3 log₂ H) + O(1))`

Read `PairHeight.lean` and `JointHeightNorm.lean`.  The integer estimate and the bridge outline
use the constants `A = 108H`, `q = 2^(N+1)`, `E = 2^end`.

Let `3x` be an irrational root of `a Y² + b Y + c` with coefficients `≤ H`, and let
`P(X) = 9a X² + 3b X + c`, the polynomial of `x`, of height `9H`.

* `quad_lip`: `|P(z)| ≤ 4K |z − x|` for `|z − x| ≤ 1` when the coefficients are `≤ K`, using the
  discriminant estimate `|2Ax + B| ≤ 3K`.
* `value_ne`: `value 9a 3b c p q ≠ 0` for `q ≠ 0`, because `P` has no rational root.
* **`pair_norm_window`**: every `[N, max (3N + 2 log₂ H + 22) (2N + 3 log₂ H + 33))` has `11` in
  `x` or `3x`.  `window_structure` gives the two zero runs.  `zero_run_orb` gives the floors
  `p = ⌊2^(N+1) x⌋` and `B = ⌊2^i₀ · 3x⌋` with `d = B − 3Rp ∈ (−1, 3)`.  Then `quad_lip` gives
  `|L| R ≤ 108H q` and `2^end |U| ≤ 108H (qR)²`, and `joint_bound` finishes.  The case `i₀ = N` is
  one run of `3x` (`zeroRun_height`).
* **`pair_uniform_three`**: `Uniform Hit 3 3 33`, so at log-height coefficient `3` the pair's slope
  drops from `4` (`PairHeight.pair_height_window`) to `3`.

The coefficient `3` stays exact (`HeightMenu.pair_coefficient`).  At `β = 3` the infimum of
admissible slopes is now at most `3`.  It is at least `2` by `PairDiagonal.slope_at_three`, from
`α + β ≥ 5`; `α ≥ 1` already holds for any one fixed quadratic.  Whether the infimum is attained,
and its exact value in `[2, 3]`, are OPEN.

**Weight.**  A strictly sharper uniform pair window, slope `3` at `β = 3`, and at fixed height `H`
it is `3N + O_H(1)`.  This is the height-uniform analogue of
`PairWindowNorm.sqrtTwo_pair_window_three`.  It is still a disjunction; `√2` alone stays open.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairHeightNorm

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin PairSqrtCount HeightTrio JointHeightNorm
open TwoFrequency PairWindowNorm HeightMenu

/-- **Lipschitz bound at a root** of a quadratic with coefficients `≤ K`. -/
theorem quad_lip {x z A B C K : ℝ} (root : A * x ^ 2 + B * x + C = 0)
    (hA : |A| ≤ K) (hB : |B| ≤ K) (hC : |C| ≤ K) (hz : |z - x| ≤ 1) :
    |A * z ^ 2 + B * z + C| ≤ 4 * K * |z - x| := by
  have K0 : 0 ≤ K := le_trans (abs_nonneg _) hA
  have fac : A * z ^ 2 + B * z + C = (z - x) * (A * (z + x) + B) := by linear_combination root
  have disc : (2 * A * x + B) ^ 2 = B ^ 2 - 4 * A * C := by linear_combination 4 * A * root
  have d9 : (2 * A * x + B) ^ 2 ≤ (3 * K) ^ 2 := by
    rw [disc]
    have h1 : B ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    have h2 : -(4 * A * C) ≤ 4 * K ^ 2 := by
      have : |A * C| ≤ K * K := by rw [abs_mul]; exact mul_le_mul hA hC (abs_nonneg _) K0
      nlinarith [neg_abs_le (A * C)]
    nlinarith
  have t3 : |2 * A * x + B| ≤ 3 * K := by
    have := sq_le_sq.mp d9
    rwa [abs_of_nonneg (by linarith : 0 ≤ 3 * K)] at this
  have big : |A * (z + x) + B| ≤ 4 * K := by
    have e : A * (z + x) + B = (2 * A * x + B) + A * (z - x) := by ring
    rw [e]
    have : |A * (z - x)| ≤ K := by
      rw [abs_mul]; nlinarith [abs_nonneg A, abs_nonneg (z - x)]
    calc _ ≤ |2 * A * x + B| + |A * (z - x)| := abs_add_le _ _
      _ ≤ 3 * K + K := add_le_add t3 this
      _ = 4 * K := by ring
  rw [fac, abs_mul, mul_comm (4 * K)]
  exact mul_le_mul_of_nonneg_left big (abs_nonneg _)

theorem value_cast (a b c p q : ℤ) (hq : q ≠ 0) :
    ((value a b c p q : ℤ) : ℝ) =
      (q : ℝ) ^ 2 * ((a : ℝ) * ((p : ℝ) / q) ^ 2 + b * ((p : ℝ) / q) + c) := by
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  unfold value; push_cast; field_simp

/-- **No rational root**: the value of the polynomial of an irrational quadratic is nonzero. -/
theorem value_ne {x : ℝ} {a b c : ℤ} (hx : Irrational x) (ha0 : a ≠ 0)
    (root : (a : ℝ) * x ^ 2 + b * x + c = 0) (p q : ℤ) (hq : q ≠ 0) : value a b c p q ≠ 0 := by
  intro h0
  have h := value_cast a b c p q hq
  rw [h0] at h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  set z : ℝ := (p : ℝ) / q
  have hz : (a : ℝ) * z ^ 2 + b * z + c = 0 := by
    have : (q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hq'
    push_cast at h
    exact (mul_eq_zero.mp h.symm).resolve_left this
  have fac : (z - x) * (a * (z + x) + b) = 0 := by linear_combination hz - root
  rcases mul_eq_zero.mp fac with e | e
  · exact hx ⟨(p : ℚ) / q, by simp only [z] at e; push_cast; linarith⟩
  · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
    have : x = (-(b : ℝ) - a * z) / a := by field_simp; linarith
    exact hx ⟨(-b - a * ((p : ℚ) / q)) / a, by rw [this]; simp only [z]; push_cast; ring⟩

/-- **A floor approximant has a small value**: `0 ≤ qx − p < 1` gives
`|value p q| ≤ 4K q (qx − p)`. -/
theorem value_bound {x : ℝ} {a b c : ℤ} {K : ℝ} (root : (a : ℝ) * x ^ 2 + b * x + c = 0)
    (ha : |(a : ℝ)| ≤ K) (hb : |(b : ℝ)| ≤ K) (hc : |(c : ℝ)| ≤ K) (p q : ℤ) (hq : (1 : ℝ) ≤ q)
    (h0 : 0 ≤ (q : ℝ) * x - p) (h1 : (q : ℝ) * x - p < 1) :
    |((value a b c p q : ℤ) : ℝ)| ≤ 4 * K * q * ((q : ℝ) * x - p) := by
  have q0 : (0 : ℝ) < q := by linarith
  have qne : q ≠ 0 := by exact_mod_cast q0.ne'
  have e : (p : ℝ) / q - x = -(((q : ℝ) * x - p) / q) := by field_simp; ring
  have nn : 0 ≤ ((q : ℝ) * x - p) / q := div_nonneg h0 q0.le
  have hz : |(p : ℝ) / q - x| ≤ 1 := by
    rw [e, abs_neg, abs_of_nonneg nn, div_le_one q0]; linarith
  have lip := quad_lip root ha hb hc hz
  rw [e, abs_neg, abs_of_nonneg nn] at lip
  rw [value_cast a b c p q qne, abs_mul, abs_of_nonneg (by positivity)]
  calc (q : ℝ) ^ 2 * |(a : ℝ) * ((p : ℝ) / q) ^ 2 + b * ((p : ℝ) / q) + c|
      ≤ (q : ℝ) ^ 2 * (4 * K * (((q : ℝ) * x - p) / q)) :=
        mul_le_mul_of_nonneg_left lip (by positivity)
    _ = 4 * K * q * ((q : ℝ) * x - p) := by field_simp

/-- **Two zero runs, joint bound**: zero runs of `x` on `[u, i₀)` and of `3x` on `[i₀, v)` give
`2^v ≤ max (6A² q³) (81A³ q²)` with `q = 2^u`, whenever `12K ≤ A` and `|a| ≤ A`. -/
theorem two_runs {x : ℝ} {a b c : ℤ} {K : ℝ} (hx : Irrational x) (ha0 : a ≠ 0)
    (root : (a : ℝ) * x ^ 2 + b * x + c = 0) (ha : |(a : ℝ)| ≤ K) (hb : |(b : ℝ)| ≤ K)
    (hc : |(c : ℝ)| ≤ K) (A : ℤ) (hA : 12 * K ≤ A) (haA : |a| ≤ A) {u i₀ v : ℕ} (hi : u ≤ i₀)
    (hv : i₀ ≤ v) (r1 : orb x u * 2 ^ (i₀ - u) < 1) (r2 : orb (3 * x) i₀ * 2 ^ (v - i₀) < 1) :
    (2 : ℤ) ^ v ≤ max (6 * A ^ 2 * (2 ^ u) ^ 3) (81 * A ^ 3 * (2 ^ u) ^ 2) := by
  have K0 : 0 ≤ K := le_trans (abs_nonneg _) ha
  have A1 : 1 ≤ A := le_trans (Int.one_le_abs ha0) haA
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = ⌊(2 : ℝ) ^ u * x⌋ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = ⌊(2 : ℝ) ^ i₀ * (3 * x)⌋ := ⟨_, rfl⟩
  have hα : orb x u = (2 : ℝ) ^ u * x - p := by rw [hp]; rfl
  have hβ : orb (3 * x) i₀ = (2 : ℝ) ^ i₀ * (3 * x) - B := by rw [hB]; rfl
  have α0 : 0 ≤ (2 : ℝ) ^ u * x - p := hα ▸ Int.fract_nonneg _
  have α1 : (2 : ℝ) ^ u * x - p < 1 := hα ▸ Int.fract_lt_one _
  have β0 : 0 ≤ (2 : ℝ) ^ i₀ * (3 * x) - B := hβ ▸ Int.fract_nonneg _
  have β1 : (2 : ℝ) ^ i₀ * (3 * x) - B < 1 := hβ ▸ Int.fract_lt_one _
  rw [hα] at r1
  rw [hβ] at r2
  have hQ : (2 : ℤ) ^ u * 2 ^ (i₀ - u) = 2 ^ i₀ := by rw [← pow_add]; congr 1; omega
  have hQr : (2 : ℝ) ^ u * 2 ^ (i₀ - u) = 2 ^ i₀ := by rw [← pow_add]; congr 1; omega
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = B - 3 * 2 ^ (i₀ - u) * p := ⟨_, rfl⟩
  have hdr : (d : ℝ) =
      3 * 2 ^ (i₀ - u) * ((2 : ℝ) ^ u * x - p) - ((2 : ℝ) ^ i₀ * (3 * x) - B) := by
    rw [hd]; push_cast; rw [← hQr]; ring
  have R0 : (0 : ℝ) < 2 ^ (i₀ - u) := by positivity
  have d3 : |d| ≤ 3 := by
    have lo : (-1 : ℝ) < d := by rw [hdr]; nlinarith
    have hi' : (d : ℝ) < 3 := by rw [hdr]; nlinarith
    have lo' : (-1 : ℤ) < d := by exact_mod_cast lo
    have hi'' : d < 3 := by exact_mod_cast hi'
    rw [abs_le]; constructor <;> omega
  have eB : 3 * 2 ^ (i₀ - u) * p + d = B := by rw [hd]; ring
  have eQ : 3 * 2 ^ u * 2 ^ (i₀ - u) = (3 * 2 ^ i₀ : ℤ) := by rw [mul_assoc, hQ]
  -- the first value
  have qne : (2 : ℤ) ^ u ≠ 0 := by positivity
  have L0 := value_ne hx ha0 root p (2 ^ u) qne
  have lb := value_bound root ha hb hc p (2 ^ u) (by push_cast; exact one_le_pow₀ (by norm_num))
    (by push_cast; exact α0) (by push_cast; exact α1)
  push_cast at lb
  have left : |value a b c p (2 ^ u)| * 2 ^ (i₀ - u) ≤ A * 2 ^ u := by
    have : (|((value a b c p (2 ^ u) : ℤ) : ℝ)|) * 2 ^ (i₀ - u) ≤ A * 2 ^ u := by
      calc (|((value a b c p (2 ^ u) : ℤ) : ℝ)|) * 2 ^ (i₀ - u)
          ≤ 4 * K * 2 ^ u * ((2 : ℝ) ^ u * x - p) * 2 ^ (i₀ - u) := by gcongr
        _ = 4 * K * 2 ^ u * (((2 : ℝ) ^ u * x - p) * 2 ^ (i₀ - u)) := by ring
        _ ≤ 4 * K * 2 ^ u * 1 := by gcongr
        _ ≤ A * 2 ^ u := by
          have : (0 : ℝ) < 2 ^ u := by positivity
          nlinarith
    exact_mod_cast this
  -- the second value
  have Q3ne : (3 * 2 ^ i₀ : ℤ) ≠ 0 := by positivity
  have U0 := value_ne hx ha0 root B (3 * 2 ^ i₀) Q3ne
  have ub := value_bound root ha hb hc B (3 * 2 ^ i₀)
    (by push_cast; have : (1 : ℝ) ≤ 2 ^ i₀ := one_le_pow₀ (by norm_num); linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at ub
  have hβv : ((2 : ℝ) ^ i₀ * (3 * x) - B) * 2 ^ v ≤ 2 ^ i₀ := by
    have e : (2 : ℝ) ^ v = 2 ^ (v - i₀) * 2 ^ i₀ := by rw [← pow_add]; congr 1; omega
    rw [e, ← mul_assoc]
    have : (0 : ℝ) < 2 ^ i₀ := by positivity
    nlinarith
  have right : (2 : ℤ) ^ v * |value a b c B (3 * 2 ^ i₀)| ≤ A * (2 ^ u * 2 ^ (i₀ - u)) ^ 2 := by
    have : (2 : ℝ) ^ v * (|((value a b c B (3 * 2 ^ i₀) : ℤ) : ℝ)|) ≤
        A * ((2 : ℝ) ^ u * 2 ^ (i₀ - u)) ^ 2 := by
      rw [hQr]
      have e3 : (3 : ℝ) * 2 ^ i₀ * x - B = (2 : ℝ) ^ i₀ * (3 * x) - B := by ring
      rw [e3] at ub
      have : (0 : ℝ) < 2 ^ v := by positivity
      calc (2 : ℝ) ^ v * (|((value a b c B (3 * 2 ^ i₀) : ℤ) : ℝ)|)
          ≤ 2 ^ v * (4 * K * (3 * 2 ^ i₀) * ((2 : ℝ) ^ i₀ * (3 * x) - B)) := by gcongr
        _ = 12 * K * 2 ^ i₀ * (((2 : ℝ) ^ i₀ * (3 * x) - B) * 2 ^ v) := by ring
        _ ≤ 12 * K * 2 ^ i₀ * 2 ^ i₀ := by gcongr
        _ ≤ A * ((2 : ℝ) ^ i₀) ^ 2 := by
          have : (0 : ℝ) < ((2 : ℝ) ^ i₀) ^ 2 := by positivity
          nlinarith
    exact_mod_cast this
  have nest : (2 : ℤ) ^ u ∣ 2 ^ (i₀ - u) ∨ (2 : ℤ) ^ (i₀ - u) ∣ 2 ^ u := by
    rcases le_total u (i₀ - u) with h | h
    · exact Or.inl (pow_dvd_pow 2 h)
    · exact Or.inr (pow_dvd_pow 2 h)
  rw [← eB, ← eQ] at U0 right
  exact joint_bound (by positivity) (by positivity) (by omega) (by positivity) nest haA d3 L0 U0
    left right

/-- Both monomials sit below `2^v`. -/
theorem monomials {H l N v : ℕ} (hH : H < 2 * 2 ^ l) (v1 : 3 * N + 2 * l + 22 ≤ v)
    (v2 : 2 * N + 3 * l + 33 ≤ v) :
    max (6 * (108 * H : ℤ) ^ 2 * (2 ^ (N + 1)) ^ 3) (81 * (108 * H : ℤ) ^ 3 * (2 ^ (N + 1)) ^ 2)
      < 2 ^ v := by
  have A256 : (108 * H : ℤ) < 256 * 2 ^ l := by
    have : (H : ℤ) < 2 * 2 ^ l := by exact_mod_cast hH
    linarith
  have A0 : (0 : ℤ) ≤ 108 * H := by positivity
  have F0 : (0 : ℤ) < 2 ^ N := by positivity
  have P0 : (0 : ℤ) < 2 ^ l := by positivity
  refine max_lt ?_ ?_
  · have s : (108 * H : ℤ) ^ 2 < (256 * 2 ^ l) ^ 2 := pow_lt_pow_left₀ A256 A0 (by norm_num)
    calc 6 * (108 * H : ℤ) ^ 2 * (2 ^ (N + 1)) ^ 3 < 6 * (256 * 2 ^ l) ^ 2 * (2 ^ (N + 1)) ^ 3 := by
          gcongr
      _ = 3145728 * ((2 : ℤ) ^ l) ^ 2 * ((2 : ℤ) ^ N) ^ 3 := by ring
      _ ≤ 4194304 * ((2 : ℤ) ^ l) ^ 2 * ((2 : ℤ) ^ N) ^ 3 := by gcongr; norm_num
      _ = 2 ^ (3 * N + 2 * l + 22) := by ring
      _ ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) v1
  · have s : (108 * H : ℤ) ^ 3 < (256 * 2 ^ l) ^ 3 := pow_lt_pow_left₀ A256 A0 (by norm_num)
    calc 81 * (108 * H : ℤ) ^ 3 * (2 ^ (N + 1)) ^ 2
          < 81 * (256 * 2 ^ l) ^ 3 * (2 ^ (N + 1)) ^ 2 := by gcongr
      _ = 5435817984 * ((2 : ℤ) ^ l) ^ 3 * ((2 : ℤ) ^ N) ^ 2 := by ring
      _ ≤ 8589934592 * ((2 : ℤ) ^ l) ^ 3 * ((2 : ℤ) ^ N) ^ 2 := by gcongr; norm_num
      _ = 2 ^ (2 * N + 3 * l + 33) := by ring
      _ ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) v2

/-- **The height-uniform pair window** `[N, max (3N + 2 log₂ H + 22) (2N + 3 log₂ H + 33))`. -/
theorem pair_norm_window {x : ℝ} {a b c : ℤ} {H : ℕ} (hy : Irrational (3 * x)) (ha0 : a ≠ 0)
    (root : (a : ℝ) * (3 * x) ^ 2 + b * (3 * x) + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (N : ℕ) :
    ∃ i, N ≤ i ∧ i < max (3 * N + 2 * Nat.log 2 H + 22) (2 * N + 3 * Nat.log 2 H + 33) ∧
      Hit x i := by
  by_contra hno
  push Not at hno
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 H := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = max (3 * N + 2 * l + 22) (2 * N + 3 * l + 33) := ⟨_, rfl⟩
  rw [← hl, ← hv] at hno
  have v1 : 3 * N + 2 * l + 22 ≤ v := hv ▸ le_max_left _ _
  have v2 : 2 * N + 3 * l + 33 ≤ v := hv ▸ le_max_right _ _
  obtain ⟨i₀, hN, hL, hz, hz3⟩ := PairWindow.window_structure x N (v - N)
    (fun i h1 h2 hh => hno i h1 (by omega) (Or.inl hh))
    (fun i h1 h2 hh => hno i h1 (by omega) (Or.inr hh))
  rw [show N + (v - N) = v by omega] at hL hz3
  have Hr : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hHlt : H < 2 * 2 ^ l := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) H; rw [pow_succ, ← hl] at this; linarith
  rcases Nat.lt_or_ge i₀ (N + 1) with hi | hi
  · have z3 := zeroRun_height hy ha0 root Hr ha hb hc i₀ v hL hz3
    have hHr : (H : ℝ) < 2 * 2 ^ l := by exact_mod_cast hHlt
    have : (2 : ℝ) ^ (2 * i₀) ≤ 2 ^ (2 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    have up : 8 * (H : ℝ) * 2 ^ (2 * i₀) < 2 ^ v := by
      calc 8 * (H : ℝ) * 2 ^ (2 * i₀) ≤ 8 * H * 2 ^ (2 * N) := by gcongr
        _ < 8 * (2 * 2 ^ l) * 2 ^ (2 * N) := by gcongr
        _ = 2 ^ (2 * N + l + 4) := by ring
        _ ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · have hx : Irrational x := Irrational.of_natCast_mul 3 (by push_cast; exact hy)
    have root' : ((9 * a : ℤ) : ℝ) * x ^ 2 + ((3 * b : ℤ) : ℝ) * x + (c : ℝ) = 0 := by
      push_cast; linear_combination root
    have ha' : |((9 * a : ℤ) : ℝ)| ≤ 9 * H := by push_cast; rw [abs_mul]; norm_num; linarith
    have hb' : |((3 * b : ℤ) : ℝ)| ≤ 9 * H := by push_cast; rw [abs_mul]; norm_num; linarith
    have hc' : |(c : ℝ)| ≤ 9 * H := by linarith
    have haA : |9 * a| ≤ (108 * H : ℤ) := by
      have : |((9 * a : ℤ) : ℝ)| ≤ 108 * H := by linarith
      exact_mod_cast this
    have jb := two_runs hx (by positivity) root' ha' hb' hc' (108 * H) (by push_cast; linarith) haA
      hi hL (zero_run_orb x (N + 1) i₀ hi hz) (zero_run_orb (3 * x) i₀ v hL hz3)
    have := monomials hHlt v1 v2
    omega

/-- **Slope `3` at log-height coefficient `3`.** -/
theorem pair_uniform_three : Uniform Hit 3 3 33 := by
  intro x a b c H hy ha0 root hH ha hb hc N
  obtain ⟨i, h1, h2, h3⟩ := pair_norm_window hy ha0 root hH ha hb hc N
  refine ⟨i, h1, ?_, h3⟩
  have : i < 3 * N + 3 * Nat.log 2 H + 33 := by omega
  have : (i : ℝ) < ((3 * N + 3 * Nat.log 2 H + 33 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this; linarith

end NormalNumbers.SqrtTwoRoutes.PairHeightNorm
