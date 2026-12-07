/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HeightTrio

/-!
# A delayed trio gap: slope `2` and the `log₂ H` term are jointly sharp

Read `HeightTrio.lean`.

Fix `N ≥ 6`, `s ≥ 0`, `q = 2^N`, `k = 2^s`, `B = k q`.  Let `t = tt N s` be the positive root of
`t² + B t − k` and `x = xd N s = 1/2 − t`.  Then `0 < t < 1/q` and exactly `1/q − t = t²/B`.

* `xd_irrational`: `3x` is irrational, since `B² < B² + 4k < (B + 1)²`.
* `xd_root`: `y = 3x` is a root of `4Y² − 12(1 + B)Y + (9 + 18B − 36k)`, coefficients bounded by
  `hgt N s = 32B`, so `log₂ (hgt N s) = N + s + 5` (`log_hgt`).
* `early`: each of `x`, `3x`, `5x` has fractional part in `(3/8, 1/2)`, so **each already has `11`
  at start `1`**.
* `stream_zero_k`: for `m ≤ 5`, `m x = m(1/2 − 1/q) + m t²/B` is just above a `q`-dyadic, so every
  bit `j` of `m x` with `N ≤ j` and `2^(j+4) ≤ k 2^(3N)` is zero.  This and `gap_k`, `early_k`
  hold for every REAL `k > 0` (`tk N k`, the positive root of `t² + k 2^N t − k`), for reuse with
  non-dyadic `k`.
* **`gap`** (from `gap_k`): no start `i ∈ [N, 3N + s − 3)` has `11` in `x`, `3x` or `5x`.
* **`delayed_intercept`**: a trio window `[N, 2N + C)` at this `N` needs `log₂ H ≤ C + 7`.
* **`sharp`**: the same `x` has a hit in every `[M, 2M + log₂ H + 10)` (`height_window`) and none in
  `[N, 2N + log₂ H − 8)`.
* **`no_slope_below_two`**: no uniform window `[N, αN + log₂ H + β)` with `α < 2` holds over all
  quadratic `3x` (the family with `s = 0` refutes it).

**Fixed versus varying quadratic.**  The counterexample to a slope `α < 2` VARIES the quadratic with
`N`: `xd N 0` has height `2^(N+5)`.  For one fixed quadratic `x` nothing here bounds the slope from
below; `TrioEleven.trio_window` gives `[N, 2N + C_x)` and whether a fixed `x` admits a smaller slope
is untouched.  The statement is about uniformity in the height: with intercept `log₂ H + O(1)`, the
slope `2` cannot be lowered, and at slope `2` the `log₂ H` coefficient `1` cannot be lowered.

Numerical control (`experiments/delayed_trio/dt_probe.py`, `N ∈ {6,7,8}`, `s ∈ {0,1,3}`): the
first start `≥ N` with `11` is `3N + s` in all three streams, three past the proved gap end, and
all three have `11` at `1`.

**Weight.**  A sharpness statement for the uniform-in-height trio window, a three-way disjunction
throughout; it says nothing about `√2`, whose fixed height lies in the regime the family avoids.
-/

namespace NormalNumbers.SqrtTwoRoutes.DelayedTrio

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin TrioEleven PairSqrtCount HeightTrio

/-! ## The general delayed gap, for any real `k > 0` -/

/-- The positive root of `t² + k 2^N t − k`. -/
noncomputable def tk (N : ℕ) (k : ℝ) : ℝ :=
  (Real.sqrt ((k * 2 ^ N) ^ 2 + 4 * k) - k * 2 ^ N) / 2

theorem tk_root (N : ℕ) {k : ℝ} (hk : 0 < k) : tk N k ^ 2 + k * 2 ^ N * tk N k - k = 0 := by
  unfold tk
  have := Real.sq_sqrt (show (0 : ℝ) ≤ (k * 2 ^ N) ^ 2 + 4 * k by positivity)
  nlinarith

theorem tk_pos (N : ℕ) {k : ℝ} (hk : 0 < k) : 0 < tk N k := by
  unfold tk
  have : k * 2 ^ N < Real.sqrt ((k * 2 ^ N) ^ 2 + 4 * k) :=
    (Real.lt_sqrt (by positivity)).mpr (by linarith)
  linarith

/-- `1/2^N − t = t² / (k 2^N)`, exactly. -/
theorem tk_gap (N : ℕ) {k : ℝ} (hk : 0 < k) : 1 / 2 ^ N - tk N k = tk N k ^ 2 / (k * 2 ^ N) := by
  have r := tk_root N hk
  have h1 : (0 : ℝ) < 2 ^ N := by positivity
  rw [div_sub' (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  nlinarith

theorem tk_lt (N : ℕ) {k : ℝ} (hk : 0 < k) : tk N k < 1 / 2 ^ N := by
  have := tk_gap N hk
  have : 0 < tk N k ^ 2 / (k * 2 ^ N) := by have := tk_pos N hk; positivity
  linarith

/-- The perturbation `t²/(k 2^N)` is below `1/(k 2^(3N))`. -/
theorem tk_pert (N : ℕ) {k : ℝ} (hk : 0 < k) :
    tk N k ^ 2 / (k * 2 ^ N) < 1 / (k * 2 ^ (3 * N)) := by
  have p := tk_pos N hk
  have l := tk_lt N hk
  have sq : tk N k ^ 2 < (1 / 2 ^ N) ^ 2 := by gcongr
  have e : (1 : ℝ) / (k * 2 ^ (3 * N)) = (1 / 2 ^ N) ^ 2 / (k * 2 ^ N) := by
    rw [show 3 * N = N + N + N by ring, pow_add, pow_add]; field_simp
  rw [e]; gcongr

/-- A real just above a dyadic of level `j` has digit `0` at `j`. -/
theorem dg_zero_near {w e : ℝ} {K : ℤ} {j : ℕ} (hw : w * 2 ^ j = K + e * 2 ^ j) (he : 0 ≤ e)
    (h1 : e * 2 ^ (j + 1) < 1) : dg w j = 0 := by
  have d := dg_eq w j
  unfold Adder.rdigit at d
  have hj : e * 2 ^ j ≤ e * 2 ^ (j + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) he
  have p0 : 0 ≤ e * 2 ^ j := by positivity
  have f1 : ⌊w * 2 ^ (j + 1)⌋ = 2 * K := by
    have : w * 2 ^ (j + 1) = ((2 * K : ℤ) : ℝ) + e * 2 ^ (j + 1) := by
      push_cast; rw [pow_succ]; linear_combination 2 * hw
    rw [this, Int.floor_eq_iff]; constructor <;> push_cast <;> nlinarith
  have f2 : ⌊w * 2 ^ j⌋ = K := by
    rw [hw, Int.floor_eq_iff]; constructor <;> nlinarith
  rw [f1, f2] at d
  omega

/-- `(1/2 − 1/2^N) · 2^j` is an integer for `1 ≤ N ≤ j`. -/
theorem D_mul {N j : ℕ} (hN : 1 ≤ N) (hj : N ≤ j) :
    (1 / 2 - 1 / 2 ^ N : ℝ) * 2 ^ j = (((2 : ℤ) ^ (j - 1) - 2 ^ (j - N) : ℤ) : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show n + 1 + r - 1 = n + r by omega, show n + 1 + r - (n + 1) = r by omega]
  push_cast
  rw [pow_add, pow_add, pow_succ]
  field_simp
  ring

/-- **The gap bits, general `k`**: for `m ≤ 5`, bit `j` of `m (1/2 − t)` vanishes when `N ≤ j`
and `2^(j+4) ≤ k 2^(3N)`. -/
theorem stream_zero_k (m : ℕ) (hm : m ≤ 5) {N : ℕ} {k : ℝ} (hk : 0 < k) (hN : 1 ≤ N) (j : ℕ)
    (hj1 : N ≤ j) (hj2 : (2 : ℝ) ^ (j + 4) ≤ k * 2 ^ (3 * N)) :
    dg ((m : ℝ) * (1 / 2 - tk N k)) j = 0 := by
  set T := tk N k ^ 2 / (k * 2 ^ N)
  have hT0 : 0 ≤ T := by positivity
  have hT := tk_pert N hk
  apply dg_zero_near (K := m * ((2 : ℤ) ^ (j - 1) - 2 ^ (j - N))) (e := m * T)
  · have g : 1 / 2 ^ N - tk N k = T := tk_gap N hk
    have hx : 1 / 2 - tk N k = (1 / 2 - 1 / 2 ^ N) + T := by linarith
    rw [hx]
    have := D_mul hN hj1
    push_cast at this ⊢
    rw [← this]; ring
  · positivity
  · have hPpos : (0 : ℝ) < k * 2 ^ (3 * N) := by positivity
    have hQ : T * 2 ^ (j + 1) < 1 / 8 := by
      calc T * 2 ^ (j + 1) < 1 / (k * 2 ^ (3 * N)) * 2 ^ (j + 1) := by gcongr
        _ ≤ 1 / 8 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hPpos (by norm_num)]
          calc (2 : ℝ) ^ (j + 1) * 8 = 2 ^ (j + 4) := by ring
            _ ≤ _ := by linarith
    have hm' : (m : ℝ) ≤ 5 := by exact_mod_cast hm
    have hpos : 0 ≤ T * 2 ^ (j + 1) := by positivity
    calc (m : ℝ) * T * 2 ^ (j + 1) = m * (T * 2 ^ (j + 1)) := by ring
      _ ≤ 5 * (T * 2 ^ (j + 1)) := by gcongr
      _ < 1 := by linarith

/-- **The delayed gap, general `k`**: no `11` in `x`, `3x` or `5x` for `x = 1/2 − t` at a start
`i ≥ N` with `2^(i+4) ≤ k 2^(3N)`. -/
theorem gap_k {N : ℕ} {k : ℝ} (hk : 0 < k) (hN : 1 ≤ N) (i : ℕ) (h1 : N ≤ i)
    (h2 : (2 : ℝ) ^ (i + 4) ≤ k * 2 ^ (3 * N)) : ¬TrioHit 5 (1 / 2 - tk N k) i := by
  have z1 := stream_zero_k 1 (by norm_num) hk hN i h1 h2
  have z3 := stream_zero_k 3 (by norm_num) hk hN i h1 h2
  have z5 := stream_zero_k 5 le_rfl hk hN i h1 h2
  rw [Nat.cast_one, one_mul] at z1
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at z3
  unfold TrioHit Hit
  rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> omega

/-- Fractional part in `(3/8, 1/2)` gives `11` at start `1`. -/
theorem eleven_at_one {w f : ℝ} (n : ℤ) (hw : w = n + f) (h1 : 3 / 8 < f) (h2 : f < 1 / 2) :
    dg w 1 = 1 ∧ dg w 2 = 1 := by
  have d1 := dg_eq w 1
  have d2 := dg_eq w 2
  unfold Adder.rdigit at d1 d2
  have a1 : ⌊w * 2 ^ 1⌋ = 2 * n := by
    rw [Int.floor_eq_iff, hw]; push_cast; constructor <;> nlinarith
  have a2 : ⌊w * 2 ^ (1 + 1)⌋ = 4 * n + 1 := by
    rw [Int.floor_eq_iff, hw]; push_cast; constructor <;> nlinarith
  have a2' : ⌊w * 2 ^ 2⌋ = 4 * n + 1 := by
    rw [Int.floor_eq_iff, hw]; push_cast; constructor <;> nlinarith
  have a3 : ⌊w * 2 ^ (2 + 1)⌋ = 8 * n + 3 := by
    rw [Int.floor_eq_iff, hw]; push_cast; constructor <;> nlinarith
  rw [a1, a2] at d1
  rw [a2', a3] at d2
  omega

/-- **Each stream already has `11` at start `1`, general `k`.** -/
theorem early_k {N : ℕ} {k : ℝ} (hN : 6 ≤ N) (hk : 0 < k) :
    (dg (1 / 2 - tk N k) 1 = 1 ∧ dg (1 / 2 - tk N k) 2 = 1) ∧
    (dg (3 * (1 / 2 - tk N k)) 1 = 1 ∧ dg (3 * (1 / 2 - tk N k)) 2 = 1) ∧
    (dg (((5 : ℕ) : ℝ) * (1 / 2 - tk N k)) 1 = 1 ∧
      dg (((5 : ℕ) : ℝ) * (1 / 2 - tk N k)) 2 = 1) := by
  have p := tk_pos N hk
  have l := tk_lt N hk
  have h64 : (1 : ℝ) / 2 ^ N ≤ 1 / 64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ^ 6 ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN
    norm_num at this ⊢; linarith
  refine ⟨eleven_at_one 0 (f := 1 / 2 - tk N k) (by simp) (by linarith) (by linarith),
    eleven_at_one 1 (f := 1 / 2 - 3 * tk N k) (by push_cast; ring) (by linarith) (by linarith),
    eleven_at_one 2 (f := 1 / 2 - 5 * tk N k) (by push_cast; ring) (by linarith) (by linarith)⟩

/-! ## The powers-of-two family -/

/-- The positive root of `t² + 2^(N+s) t − 2^s`. -/
noncomputable def tt (N s : ℕ) : ℝ :=
  (Real.sqrt (((2 : ℝ) ^ (N + s)) ^ 2 + 4 * 2 ^ s) - 2 ^ (N + s)) / 2

/-- The delayed example `x = 1/2 − t`. -/
noncomputable def xd (N s : ℕ) : ℝ := 1 / 2 - tt N s

/-- The height bound `32 · 2^(N+s)`. -/
def hgt (N s : ℕ) : ℕ := 2 ^ (N + s + 5)

theorem log_hgt (N s : ℕ) : Nat.log 2 (hgt N s) = N + s + 5 := Nat.log_pow (by norm_num) _

theorem xd_eq (N s : ℕ) : xd N s = 1 / 2 - tk N (2 ^ s) := by
  unfold xd tt tk
  rw [show (2 : ℝ) ^ (N + s) = 2 ^ s * 2 ^ N by rw [pow_add, mul_comm]]

theorem tt_root (N s : ℕ) : tt N s ^ 2 + 2 ^ (N + s) * tt N s - 2 ^ s = 0 := by
  unfold tt
  have := Real.sq_sqrt (show (0 : ℝ) ≤ ((2 : ℝ) ^ (N + s)) ^ 2 + 4 * 2 ^ s by positivity)
  nlinarith

/-- **The gap**: no `11` in `x`, `3x` or `5x` at a start in `[N, 3N + s − 3)`. -/
theorem gap {N s : ℕ} (hN : 6 ≤ N) (i : ℕ) (h1 : N ≤ i) (h2 : i + 4 ≤ 3 * N + s) :
    ¬TrioHit 5 (xd N s) i := by
  rw [xd_eq]
  refine gap_k (by positivity) (by omega) i h1 ?_
  calc (2 : ℝ) ^ (i + 4) ≤ 2 ^ (s + 3 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 2 ^ s * 2 ^ (3 * N) := pow_add _ _ _

/-- **Each stream already has `11` at start `1`.** -/
theorem early {N s : ℕ} (hN : 6 ≤ N) :
    (dg (xd N s) 1 = 1 ∧ dg (xd N s) 2 = 1) ∧
    (dg (3 * xd N s) 1 = 1 ∧ dg (3 * xd N s) 2 = 1) ∧
    (dg (((5 : ℕ) : ℝ) * xd N s) 1 = 1 ∧ dg (((5 : ℕ) : ℝ) * xd N s) 2 = 1) := by
  rw [xd_eq]; exact early_k hN (by positivity)

theorem xd_irrational {N s : ℕ} (hN : 1 ≤ N) : Irrational (3 * xd N s) := by
  have hk : 4 * 2 ^ s < 2 * 2 ^ (N + s) + 1 := by
    have : 2 * 2 ^ s ≤ 2 ^ (N + s) := by
      rw [pow_add]; exact Nat.mul_le_mul_right _ (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN)
    omega
  have hsq : ¬IsSquare ((2 ^ (N + s)) ^ 2 + 4 * 2 ^ s) := by
    rintro ⟨r, hr⟩
    have k0 : 0 < 2 ^ s := by positivity
    have lo : 2 ^ (N + s) < r := by nlinarith
    have hi : r < 2 ^ (N + s) + 1 := by nlinarith
    omega
  have hs : Irrational (Real.sqrt (((2 ^ (N + s)) ^ 2 + 4 * 2 ^ s : ℕ) : ℝ)) :=
    irrational_sqrt_natCast_iff.mpr hsq
  have ht : Irrational (tt N s) := by
    have := (hs.sub_natCast (2 ^ (N + s))).div_natCast (m := 2) (by norm_num)
    push_cast at this
    unfold tt; exact this
  have e : 3 * xd N s = ((3 / 2 : ℚ) : ℝ) - ((3 : ℕ) : ℝ) * tt N s := by
    unfold xd; push_cast; ring
  rw [e]
  exact (ht.natCast_mul (by norm_num)).ratCast_sub _

/-- `y = 3x` is a root of `4Y² − 12(1 + B)Y + (9 + 18B − 36k)`. -/
theorem xd_root (N s : ℕ) :
    ((4 : ℤ) : ℝ) * (3 * xd N s) ^ 2 + ((-(12 * (1 + 2 ^ (N + s))) : ℤ) : ℝ) * (3 * xd N s) +
      ((9 + 18 * 2 ^ (N + s) - 36 * 2 ^ s : ℤ) : ℝ) = 0 := by
  have r := tt_root N s
  unfold xd; push_cast; linear_combination 36 * r

/-- The three coefficients are bounded by `hgt N s`. -/
theorem xd_height {N s : ℕ} (hN : 1 ≤ N) :
    |((4 : ℤ) : ℝ)| ≤ (hgt N s : ℝ) ∧
    |((-(12 * (1 + 2 ^ (N + s))) : ℤ) : ℝ)| ≤ (hgt N s : ℝ) ∧
    |((9 + 18 * 2 ^ (N + s) - 36 * 2 ^ s : ℤ) : ℝ)| ≤ (hgt N s : ℝ) := by
  have e : ((hgt N s : ℕ) : ℝ) = 32 * 2 ^ (N + s) := by
    unfold hgt; push_cast; rw [pow_add]; norm_num; ring
  have hB : (1 : ℝ) ≤ 2 ^ (N + s) := one_le_pow₀ (by norm_num)
  have hk : 2 * (2 : ℝ) ^ s ≤ 2 ^ (N + s) := by
    rw [pow_add]
    have : (2 : ℝ) ≤ 2 ^ N := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN
    have : (0 : ℝ) < 2 ^ s := by positivity
    nlinarith
  have k0 : (0 : ℝ) < 2 ^ s := by positivity
  rw [e]
  push_cast
  refine ⟨by rw [abs_of_pos (by norm_num)]; linarith, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- **A trio window at this `N` needs `log₂ H ≤ C + 7`.** -/
theorem delayed_intercept {N s C : ℕ} (hN : 6 ≤ N)
    (hC : ∃ i, N ≤ i ∧ i < 2 * N + C ∧ TrioHit 5 (xd N s) i) : Nat.log 2 (hgt N s) ≤ C + 7 := by
  obtain ⟨i, h1, h2, hit⟩ := hC
  rw [log_hgt]
  by_contra hlt
  exact gap hN i h1 (by omega) hit

/-- **Joint sharpness** for one member of the family: a hit in every `[M, 2M + log₂ H + 10)`, and
none in `[N, 2N + log₂ H − 8)`. -/
theorem sharp {N s : ℕ} (hN : 6 ≤ N) :
    (∀ M, ∃ i, M ≤ i ∧ i < 2 * M + (Nat.log 2 (hgt N s) + 10) ∧ TrioHit 5 (xd N s) i) ∧
    ∀ i, N ≤ i → i + 8 < 2 * N + Nat.log 2 (hgt N s) → ¬TrioHit 5 (xd N s) i := by
  obtain ⟨ha, hb, hc⟩ := xd_height (s := s) (by omega : 1 ≤ N)
  refine ⟨fun M => height_window (xd_irrational (by omega)) (by norm_num) (xd_root N s)
    (Nat.one_le_two_pow) ha hb hc M, fun i h1 h2 => gap hN i h1 (by rw [log_hgt] at h2; omega)⟩

/-- **No uniform slope below `2`**: no window `[N, αN + log₂ H + β)` with `α < 2` holds for every
irrational quadratic `3x` of height `≤ H`. -/
theorem no_slope_below_two {α β : ℝ} (hα : α < 2) :
    ¬∀ (x : ℝ) (a b c : ℤ) (H : ℕ), Irrational (3 * x) → a ≠ 0 →
      (a : ℝ) * (3 * x) ^ 2 + b * (3 * x) + c = 0 → 1 ≤ H →
      |(a : ℝ)| ≤ H → |(b : ℝ)| ≤ H → |(c : ℝ)| ≤ H →
      ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ (i : ℝ) < α * N + Nat.log 2 H + β ∧ TrioHit 5 x i := by
  intro hall
  obtain ⟨n, hn⟩ := exists_nat_gt ((β + 8) / (2 - α))
  have hN : 6 ≤ n + 6 := by omega
  obtain ⟨ha, hb, hc⟩ := xd_height (s := 0) (by omega : 1 ≤ n + 6)
  obtain ⟨i, h1, h2, hit⟩ := hall (xd (n + 6) 0) 4 _ _ (hgt (n + 6) 0)
    (xd_irrational (by omega)) (by norm_num) (xd_root (n + 6) 0) Nat.one_le_two_pow ha hb hc
    (n + 6)
  rw [log_hgt] at h2
  have hi : 3 * (n + 6) ≤ i + 3 := by
    by_contra hlt
    exact gap hN i h1 (by omega) hit
  have hi' : (3 : ℝ) * ((n : ℝ) + 6) ≤ i + 3 := by exact_mod_cast hi
  push_cast at h2
  have hpos : 0 < 2 - α := by linarith
  have := (div_lt_iff₀ hpos).mp hn
  nlinarith

end NormalNumbers.SqrtTwoRoutes.DelayedTrio
