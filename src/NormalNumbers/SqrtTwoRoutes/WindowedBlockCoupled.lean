/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlockReal

/-!
# Coupling the two periodic pieces: the window `[N, 3N + C)` for `√2, 3√2, 5√2`

Read `WindowedBlockApprox.lean`, `WindowedBlockExplicit.lean`, `WindowedBlockReal.lean`.

`WindowedBlockExplicit.lean` caps each periodic piece separately, using the norm
`882 Q² - A²` of one dyadic approximation `A / Q` to `y = 21√2`, so the second piece ends by
`2 · (2N + O(1)) + O(1)` and the window is `[N, 4N + 65)`.  Here the two approximations
`A / 2^a` and `B / 2^u` coming from the two pieces are compared.  With `H = 2^(u - a)`, the
integer `j = B - H A` is small (the gap `u - b` between the pieces is at most `7`), and the norm
`Δ = 882 · 4^u - B²` satisfies the integer identity
`Δ + j² = H · (H · (882 · 4^a - A²) - 2 A j)`.
So either `H ∣ Δ + j² ≠ 0`, which bounds `H` by `|Δ| + j²`, or `Δ = -j²`, in which case
`(B - j)(B + j) = 441 · 2^(2u + 1)` and the odd-part argument `signed_zero_bound_odd` gives
`|B| ≤ 883 |j|`, so `u` is bounded outright.  Either way the second piece ends by `3a + O(1)`
instead of `4a + O(1)`.

Scope.  Proved, with `twoPieceExtraction_seven` as the only finite-graph input:
* `signed_zero_bound_odd`: for odd `c`, `j ≠ 0` and `(B - j)(B + j) = c · 2^k` give
  `|B| ≤ (2c + 1)|j|`; `signed_zero_bound` is the case `c = 441`.
* `sqrtTwo_coupled_end_bound`: for two periodic pieces `[a, b)`, `[u, v)` of `√2` (periods in
  `[1, 3]`, `a ≤ b ≤ u ≤ v`, `u ≤ b + 7`), `v ≤ 2a + 62 ∨ v ≤ 3a + 32`, hence `v ≤ 3a + 62`.
* `sqrtTwo_covers_three_explicit(_unconditional)`: for every `N`, one of `√2, 3√2, 5√2` shows
  all four 2-bit words at starting positions in `[N, 3N + 77)`.
* `sqrtTwo_coupled_end_bound_sharp`: with the omitted gap kept symbolic,
  `v ≤ 3a + 3(u - b) + 36` (short pieces included, via the floor approximation).
* `sqrtTwo_covers_three_explicit_sharp(_unconditional)`: the same covering statement in
  `[N, 3N + 58)`.

Weight.  A coefficient improvement `4 → 3` in an unconditional explicit window for `√2`.  It uses
only the integer norm of `21√2` at two coupled scales.  Nothing here concerns single streams
(one fixed multiplier for all `N`) or words longer than 2 bits.
-/

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

/-! ## The signed zero case: an odd-part bound -/

/-- If `(B - j)(B + j)` is an odd constant `c` times a power of two and `j ≠ 0`, the two
factors share their smaller power of two with `2j`, so `|B| ≤ (2c + 1)|j|`. -/
theorem signed_zero_bound_odd {B j : ℤ} {c k : ℕ} (hc : Odd c) (hj : j ≠ 0)
    (h : (B - j) * (B + j) = c * 2 ^ k) : |B| ≤ (2 * c + 1) * |j| := by
  have hmn : (B - j).natAbs * (B + j).natAbs = c * 2 ^ k := by
    rw [← Int.natAbs_mul, h, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hc0 : 0 < c := hc.pos
  have hpos : 0 < c * 2 ^ k := by positivity
  have hm0 : (B - j).natAbs ≠ 0 := by intro h0; rw [h0, zero_mul] at hmn; omega
  have hn0 : (B + j).natAbs ≠ 0 := by intro h0; rw [h0, mul_zero] at hmn; omega
  have odd_le : ∀ o : ℕ, Odd o → o ∣ c * 2 ^ k → o ≤ c := fun o ho hd =>
    Nat.le_of_dvd hc0
      ((Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr ho)).dvd_of_dvd_mul_right hd)
  have hj2 : (0:ℤ) < |2 * j| := abs_pos.mpr (by omega)
  have aux : ∀ γ : ℕ, 2 ^ γ ∣ (B - j).natAbs → 2 ^ γ ∣ (B + j).natAbs →
      ((2 ^ γ : ℕ) : ℤ) ≤ 2 * |j| := by
    intro γ h1 h2
    have h1' := Int.natCast_dvd.mpr h1
    have h2' := Int.natCast_dvd.mpr h2
    have h3 : ((2 ^ γ : ℕ) : ℤ) ∣ 2 * j := by
      have := dvd_sub h2' h1'
      rwa [show B + j - (B - j) = 2 * j by ring] at this
    have := Int.le_of_dvd hj2 ((dvd_abs _ _).mpr h3)
    rwa [abs_mul, abs_two] at this
  obtain ⟨α, o₁, ho₁, hm⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  obtain ⟨β, o₂, ho₂, hn⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have h1 : o₁ ≤ c := odd_le o₁ ho₁ (hmn ▸ (Dvd.intro_left _ hm.symm).mul_right _)
  have h2 : o₂ ≤ c := odd_le o₂ ho₂ (hmn ▸ (Dvd.intro_left _ hn.symm).mul_left _)
  have hdm : 2 ^ α ∣ (B - j).natAbs := Dvd.intro _ hm.symm
  have hdn : 2 ^ β ∣ (B + j).natAbs := Dvd.intro _ hn.symm
  have hjn : 0 ≤ |j| := abs_nonneg j
  rcases le_total α β with hαβ | hβα
  · have h3 := aux α hdm ((pow_dvd_pow 2 hαβ).trans hdn)
    have h4 : |B - j| ≤ 2 * c * |j| := by
      have e : |B - j| = (((B - j).natAbs : ℕ) : ℤ) := Int.abs_eq_natAbs _
      rw [e, hm]; push_cast at h3 ⊢
      have : (o₁ : ℤ) ≤ c := by exact_mod_cast h1
      nlinarith [show (0:ℤ) ≤ 2 ^ α by positivity]
    calc |B| = |(B - j) + j| := by ring_nf
      _ ≤ |B - j| + |j| := abs_add_le _ _
      _ ≤ (2 * c + 1) * |j| := by linarith
  · have h3 := aux β ((pow_dvd_pow 2 hβα).trans hdm) hdn
    have h4 : |B + j| ≤ 2 * c * |j| := by
      have e : |B + j| = (((B + j).natAbs : ℕ) : ℤ) := Int.abs_eq_natAbs _
      rw [e, hn]; push_cast at h3 ⊢
      have : (o₂ : ℤ) ≤ c := by exact_mod_cast h2
      nlinarith [show (0:ℤ) ≤ 2 ^ β by positivity]
    calc |B| = |(B + j) + -j| := by ring_nf
      _ ≤ |B + j| + |-j| := abs_add_le _ _
      _ ≤ (2 * c + 1) * |j| := by rw [abs_neg]; linarith

/-- The case `c = 441` used for `882 · 4^u = 441 · 2^(2u + 1)`. -/
theorem signed_zero_bound {B j : ℤ} {k : ℕ} (hj : j ≠ 0)
    (h : (B - j) * (B + j) = 441 * 2 ^ k) : |B| ≤ 883 * |j| := by
  have := signed_zero_bound_odd (c := 441) (by decide) hj (by exact_mod_cast h)
  norm_num at this
  exact this

/-! ## The integer core -/

/-- The coupled bound in integers: `j = B - 2^(u - a) A` small, the norm `Δ = 882 · 4^u - B²`
nonzero and of size `< 4284 · 4^u / 2^v`, and `2^u` controlled by `|B|`. -/
theorem coupled_int_bound {A B : ℤ} {a u v : ℕ} (hau : a ≤ u) (hu : u ≤ 2 * a + 19)
    (hv : v ≤ 2 * u + 12) (hj : |B - 2 ^ (u - a) * A| ≤ 5417)
    (hΔ : |882 * ((2:ℤ) ^ u) ^ 2 - B ^ 2| * 2 ^ v < 4284 * ((2:ℤ) ^ u) ^ 2)
    (hB : 29 * (2:ℤ) ^ u < |B| + 42) (hne : 882 * ((2:ℤ) ^ u) ^ 2 - B ^ 2 ≠ 0) :
    v ≤ 2 * a + 62 ∨ v ≤ 3 * a + 32 := by
  have two : (1:ℤ) < 2 := by norm_num
  set H : ℤ := 2 ^ (u - a) with hH
  set Q : ℤ := 2 ^ a with hQ
  have hT : (2:ℤ) ^ u = H * Q := by rw [hH, hQ, ← pow_add]; congr 1; omega
  set j := B - H * A with hjdef
  set Δ := 882 * ((2:ℤ) ^ u) ^ 2 - B ^ 2 with hΔdef
  have hid : Δ + j ^ 2 = H * (H * (882 * Q ^ 2 - A ^ 2) - 2 * A * j) := by
    rw [hΔdef, hjdef, hT]; ring
  have hH0 : 0 < H := by positivity
  by_cases hz : Δ + j ^ 2 = 0
  · have hj0 : j ≠ 0 := by
      intro h0; apply hne; rw [h0] at hz; simpa using hz
    have hfac : (B - j) * (B + j) = 441 * 2 ^ (2 * u + 1) := by
      rw [show (2:ℤ) ^ (2 * u + 1) = 2 * ((2:ℤ) ^ u) ^ 2 by rw [pow_succ, pow_mul']; ring]
      linear_combination (-1 : ℤ) * hz + (-1 : ℤ) * hΔdef
    have hBb := signed_zero_bound hj0 hfac
    have hT18 : (2:ℤ) ^ u < 2 ^ 18 := by norm_num; linarith
    have hu18 : u < 18 := (pow_lt_pow_iff_right₀ two).mp hT18
    have hj1 : 1 ≤ j ^ 2 := by
      have : 0 < j ^ 2 := by positivity
      omega
    have hΔ1 : 1 ≤ |Δ| := by
      rw [show Δ = -j ^ 2 by linarith, abs_neg, abs_of_nonneg (sq_nonneg j)]; exact hj1
    have hu17 : ((2:ℤ) ^ u) ^ 2 ≤ ((2:ℤ) ^ 17) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) 2
    have h4 : (2:ℤ) ^ v ≤ |Δ| * 2 ^ v := le_mul_of_one_le_left (by positivity) hΔ1
    have h2v : (2:ℤ) ^ v < 2 ^ 47 := by norm_num at hu17 ⊢; linarith
    have := (pow_lt_pow_iff_right₀ two).mp h2v
    omega
  · have hdvd : H ∣ Δ + j ^ 2 := ⟨_, hid⟩
    have hle : H ≤ |Δ| + j ^ 2 := by
      have h1 := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hdvd)
      have h2 := abs_add_le Δ (j ^ 2)
      rw [abs_of_nonneg (sq_nonneg j)] at h2
      linarith
    have hj2 : j ^ 2 ≤ 5417 ^ 2 := by
      rw [← sq_abs j]; exact pow_le_pow_left₀ (abs_nonneg j) hj 2
    by_cases hHs : H < 2 ^ 26
    · left
      have := (pow_lt_pow_iff_right₀ two).mp hHs
      omega
    · right
      rw [not_lt] at hHs
      have h2Δ : H < 2 * |Δ| := by norm_num at hHs hj2; linarith
      have hT2 : ((2:ℤ) ^ u) ^ 2 = H * (H * Q ^ 2) := by rw [hT]; ring
      have key : H * 2 ^ v < H * (8568 * (H * Q ^ 2)) := by
        have h5 : H * 2 ^ v < 2 * |Δ| * 2 ^ v := mul_lt_mul_of_pos_right h2Δ (by positivity)
        rw [hT2] at hΔ
        linarith
      have key2 := lt_of_mul_lt_mul_left key hH0.le
      have hHQ : H * Q ^ 2 = 2 ^ (u + a) := by
        rw [hH, hQ, show u + a = (u - a) + a + a by omega, pow_add, pow_add]; ring
      have hpow : 8568 * (H * Q ^ 2) < 2 ^ (u + a + 14) := by
        rw [hHQ, pow_add (2:ℤ) (u + a) 14]
        have : (0:ℤ) < 2 ^ (u + a) := by positivity
        norm_num; linarith
      have := (pow_lt_pow_iff_right₀ two).mp (key2.trans hpow)
      omega

/-! ## The real estimates for `y = 21√2` -/

/-- One dyadic approximation `C / 2^s` to `21√2` with error `< 42 / 2^t`: its norm is nonzero
and small, and `2^s` is controlled by `|C|`. -/
theorem sqrtTwo_norm_facts {C : ℤ} {s t : ℕ} (hst : s ≤ t)
    (h : |21 * Real.sqrt 2 - C / 2 ^ s| < 42 / 2 ^ t) :
    |882 * ((2:ℤ) ^ s) ^ 2 - C ^ 2| * 2 ^ t < 4284 * ((2:ℤ) ^ s) ^ 2 ∧
    29 * (2:ℤ) ^ s < |C| + 42 ∧ 882 * ((2:ℤ) ^ s) ^ 2 - C ^ 2 ≠ 0 := by
  set y : ℝ := 21 * Real.sqrt 2 with hydef
  have hy₂ : y ^ 2 = 882 := by
    norm_num [y, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy29 : 29 < y := by nlinarith
  have hy30 : y < 30 := by nlinarith
  have hi : Irrational y := by
    simpa [y] using irrational_sqrt_two.natCast_mul (m := 21) (by norm_num)
  clear_value y
  set T : ℝ := (2:ℝ) ^ s with hTdef
  have hT0 : 0 < T := by positivity
  clear_value T
  set e := y - C / T with he
  have h' : |e| * 2 ^ t < 42 := (lt_div_iff₀ (by positivity)).mp h
  have hst' : T ≤ 2 ^ t := by rw [hTdef]; exact pow_le_pow_right₀ (by norm_num) hst
  have ht1 : (1:ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hTe : |T * e| < 42 := by
    rw [abs_mul, abs_of_pos hT0]
    nlinarith [abs_nonneg e]
  have hid₂ : ((882 * ((2:ℤ) ^ s) ^ 2 - C ^ 2 : ℤ) : ℝ) = (T * e) * (T * (2 * y - e)) := by
    push_cast
    rw [← hTdef, he]
    field_simp
    linear_combination (-(T ^ 2)) * hy₂
  have hid₃ : (C : ℝ) = T * y - T * e := by rw [he]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he42 : |e| < 42 := by nlinarith [abs_nonneg e]
    have hX : |2 * y - e| ≤ 102 := by
      have := abs_sub (2 * y) e
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * y)] at this
      linarith
    have h : |((882 * ((2:ℤ) ^ s) ^ 2 - C ^ 2 : ℤ) : ℝ)| * 2 ^ t < 4284 * T ^ 2 := by
      rw [hid₂, abs_mul, abs_mul, abs_mul, abs_of_pos hT0]
      calc T * |e| * (T * |2 * y - e|) * 2 ^ t
          = (|e| * 2 ^ t) * (T ^ 2 * |2 * y - e|) := by ring
        _ ≤ (|e| * 2 ^ t) * (T ^ 2 * 102) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ < 42 * (T ^ 2 * 102) := mul_lt_mul_of_pos_right h' (by positivity)
        _ = 4284 * T ^ 2 := by ring
    rw [hTdef] at h
    exact_mod_cast h
  · have h : 29 * T < |(C:ℝ)| + 42 := by
      have := le_abs_self (T * e)
      have := le_abs_self (C:ℝ)
      have := mul_lt_mul_of_pos_left hy29 hT0
      linarith
    rw [hTdef] at h
    exact_mod_cast h
  · intro hh
    have hhr : 882 * T ^ 2 - (C:ℝ) ^ 2 = 0 := by rw [hTdef]; exact_mod_cast hh
    have hmul : (y * T - C) * (y * T + C) = 0 := by nlinarith
    have hne (D : ℤ) : y ≠ (D:ℝ) / T := by
      intro hD
      apply hi
      exact ⟨(D:ℚ) / (2 ^ s : ℚ), by rw [hD, hTdef]; push_cast; ring⟩
    rcases mul_eq_zero.mp hmul with h | h
    · exact hne C ((eq_div_iff hT0.ne').2 (by linarith))
    · exact hne (-C) ((eq_div_iff hT0.ne').2 (by push_cast; linarith))

/-- Two dyadic approximations at the scales `2^a` and `2^u` differ by a small integer
`j = B - 2^(u - a) A`: `|j| < 42 · 2^(u - b) + 42`. -/
theorem sqrtTwo_coupled_j {A B : ℤ} {a b u v : ℕ} (hau : a ≤ u) (hbu : b ≤ u) (huv : u ≤ v)
    (hA : |21 * Real.sqrt 2 - A / 2 ^ a| < 42 / 2 ^ b)
    (hB : |21 * Real.sqrt 2 - B / 2 ^ u| < 42 / 2 ^ v) :
    |B - 2 ^ (u - a) * A| < 42 * 2 ^ (u - b) + 42 := by
  set y : ℝ := 21 * Real.sqrt 2
  clear_value y
  set T : ℝ := (2:ℝ) ^ u with hTdef
  have hT0 : 0 < T := by positivity
  have hub : T = 2 ^ (u - b) * 2 ^ b := by rw [hTdef, ← pow_add]; congr 1; omega
  have hua : T = 2 ^ (u - a) * 2 ^ a := by rw [hTdef, ← pow_add]; congr 1; omega
  have huv' : T ≤ 2 ^ v := by rw [hTdef]; exact pow_le_pow_right₀ (by norm_num) huv
  clear_value T
  set e₁ := y - A / 2 ^ a with he₁
  set e₂ := y - B / T with he₂
  have hA' : |e₁| * 2 ^ b < 42 := (lt_div_iff₀ (by positivity)).mp hA
  have hB' : |e₂| * 2 ^ v < 42 := (lt_div_iff₀ (by positivity)).mp hB
  have hTe₂ : |T * e₂| < 42 := by
    rw [abs_mul, abs_of_pos hT0]
    nlinarith [abs_nonneg e₂]
  have hTe₁ : |T * e₁| < 42 * 2 ^ (u - b) := by
    rw [abs_mul, abs_of_pos hT0, hub]
    have : (0:ℝ) < 2 ^ (u - b) := by positivity
    calc 2 ^ (u - b) * 2 ^ b * |e₁| = 2 ^ (u - b) * (|e₁| * 2 ^ b) := by ring
      _ < 2 ^ (u - b) * 42 := mul_lt_mul_of_pos_left hA' this
      _ = 42 * 2 ^ (u - b) := by ring
  have hid₁ : ((B - 2 ^ (u - a) * A : ℤ) : ℝ) = T * e₁ - T * e₂ := by
    push_cast
    rw [he₁, he₂]
    field_simp
    rw [hua]
    ring
  have h : |((B - 2 ^ (u - a) * A : ℤ) : ℝ)| < 42 * 2 ^ (u - b) + 42 := by
    rw [hid₁]
    calc |T * e₁ - T * e₂| ≤ |T * e₁| + |T * e₂| := abs_sub _ _
      _ < 42 * 2 ^ (u - b) + 42 := add_lt_add hTe₁ hTe₂
  have : ((|B - 2 ^ (u - a) * A| : ℤ) : ℝ) < ((42 * 2 ^ (u - b) + 42 : ℤ) : ℝ) := by
    push_cast at h ⊢; exact h
  exact_mod_cast this

/-! ## The coupled end bound and the window `[N, 3N + 77)` -/

/-- The per-piece cap of `covers_four_explicit`, for `√2`. -/
theorem sqrtTwo_piece_cap {a b p : ℕ} (h₁ : 1 ≤ p) (h₃ : p ≤ 3)
    (hp : PeriodicOn (Real.sqrt 2) p a b) : b ≤ 2 * a + 12 := by
  by_cases hlen : a + p ≤ b
  · obtain ⟨P, hP⟩ := periodicOn_approx_twentyone h₁ h₃ hlen hp
    have h := (sqrtTwo_explicit_dyadic P a).trans_lt hP
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
    have h' : (2:ℝ) ^ b < 2 ^ (2 * a + 13) := by
      rw [pow_add, mul_comm 2 a, pow_mul]
      nlinarith [sq_pos_of_pos (show 0 < (2:ℝ) ^ a by positivity)]
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h'
    omega
  · omega

/-- **The coupled end bound.**  Two periodic pieces `[a, b)`, `[u, v)` of `√2` with periods in
`[1, 3]` and gap `u - b ≤ 7`: the second ends by `2a + 62` or by `3a + 32`. -/
theorem sqrtTwo_coupled_end_bound {a b u v p q : ℕ} (hab : a ≤ b) (hbu : b ≤ u) (huv : u ≤ v)
    (hgap : u ≤ b + 7) (hp₁ : 1 ≤ p) (hp₃ : p ≤ 3) (hq₁ : 1 ≤ q) (hq₃ : q ≤ 3)
    (h₁ : PeriodicOn (Real.sqrt 2) p a b) (h₂ : PeriodicOn (Real.sqrt 2) q u v) :
    v ≤ 2 * a + 62 ∨ v ≤ 3 * a + 32 := by
  have c₁ := sqrtTwo_piece_cap hp₁ hp₃ h₁
  have c₂ := sqrtTwo_piece_cap hq₁ hq₃ h₂
  by_cases hl₁ : a + p ≤ b
  swap
  · left; omega
  by_cases hl₂ : u + q ≤ v
  swap
  · left; omega
  obtain ⟨A, hA⟩ := periodicOn_approx_twentyone hp₁ hp₃ hl₁ h₁
  obtain ⟨B, hB⟩ := periodicOn_approx_twentyone hq₁ hq₃ hl₂ h₂
  obtain ⟨hΔ, hT, hne⟩ := sqrtTwo_norm_facts huv hB
  have hj := sqrtTwo_coupled_j (by omega) hbu huv hA hB
  have hG : (2:ℤ) ^ (u - b) ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
  exact coupled_int_bound (A := A) (by omega) (by omega) c₂ (by norm_num at hG; omega) hΔ hT hne

theorem sqrtTwo_coupled_end_bound_linear {a b u v p q : ℕ} (hab : a ≤ b) (hbu : b ≤ u)
    (huv : u ≤ v) (hgap : u ≤ b + 7) (hp₁ : 1 ≤ p) (hp₃ : p ≤ 3) (hq₁ : 1 ≤ q) (hq₃ : q ≤ 3)
    (h₁ : PeriodicOn (Real.sqrt 2) p a b) (h₂ : PeriodicOn (Real.sqrt 2) q u v) :
    v ≤ 3 * a + 62 := by
  rcases sqrtTwo_coupled_end_bound hab hbu huv hgap hp₁ hp₃ hq₁ hq₃ h₁ h₂ with h | h <;> omega

/-- For every `N`, one of `√2, 3√2, 5√2` shows all four 2-bit words at starting positions in
`[N, 3N + 77)`, given the finite-graph extraction with uncovered length `7`. -/
theorem sqrtTwo_covers_three_explicit (H : TwoPieceExtraction 7) (N : ℕ) :
    CoversTwoBits (Real.sqrt 2) N (2 * N + 77) := by
  by_contra hbad
  obtain ⟨a, b, u, v, p, q, ha, hab, hbu, huv, hend, hgap, hp, hp', hq, hq', h₁, h₂⟩ :=
    H _ N (2 * N + 77) hbad
  rcases sqrtTwo_coupled_end_bound hab hbu huv (by omega) hp hp' hq hq' h₁ h₂ with h | h <;>
    omega

/-- **Unconditional, explicit.**  For every `N`, one of `√2, 3√2, 5√2` shows all four 2-bit
words `00, 01, 10, 11` at starting positions in `[N, 3N + 77)`. -/
theorem sqrtTwo_covers_three_explicit_unconditional (N : ℕ) :
    CoversTwoBits (Real.sqrt 2) N (2 * N + 77) :=
  sqrtTwo_covers_three_explicit twoPieceExtraction_seven N

/-! ## The sharp version: the window `[N, 3N + 58)` -/

/-- Every periodic piece, short ones included, gives a dyadic approximation to `21x` with
error `< 42 / 2^b`: a short piece (`b < a + p ≤ a + 3`) uses the floor. -/
theorem periodicOn_approx_any {x : ℝ} {p a b : ℕ} (hp₁ : 1 ≤ p) (hp₃ : p ≤ 3)
    (hp : PeriodicOn x p a b) : ∃ P : ℤ, |21 * x - P / 2 ^ a| < 42 / 2 ^ b := by
  by_cases hlen : a + p ≤ b
  · exact periodicOn_approx_twentyone hp₁ hp₃ hlen hp
  · refine ⟨⌊21 * x * 2 ^ a⌋, ?_⟩
    have hQ : (0:ℝ) < 2 ^ a := by positivity
    have hb : (2:ℝ) ^ b < 42 * 2 ^ a := by
      have : (2:ℝ) ^ b ≤ 2 ^ (a + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add] at this
      linarith
    have h1 := Int.floor_le (21 * x * 2 ^ a)
    have h2 := Int.lt_floor_add_one (21 * x * 2 ^ a)
    have e : 21 * x - (⌊21 * x * 2 ^ a⌋ : ℝ) / 2 ^ a =
        (21 * x * 2 ^ a - ⌊21 * x * 2 ^ a⌋) / 2 ^ a := by field_simp
    rw [e, abs_div, abs_of_pos hQ, abs_of_nonneg (by linarith),
      div_lt_div_iff₀ hQ (by positivity)]
    have hf : 21 * x * 2 ^ a - ⌊21 * x * 2 ^ a⌋ < 1 := by linarith
    nlinarith [mul_lt_mul_of_pos_right hf (show (0:ℝ) < 2 ^ b by positivity)]

/-- The signed zero case `Δ = -j²` of the sharp bound, over abstract integers
(`T = H Q = 2^u`, `S = 2^(v - u)`). -/
theorem sharp_case_zero {B j G H Q S Δ : ℤ} (hG1 : 1 ≤ G) (hQ1 : 1 ≤ Q) (hH0 : 0 < H)
    (hS0 : 0 < S) (hBb : |B| ≤ 883 * |j|) (hj' : |j| + 1 ≤ 84 * G)
    (hB2 : B ^ 2 = 882 * (H * Q) ^ 2 + j ^ 2) (hΔS : |Δ| * S < 4284 * (H * Q))
    (hΔ1 : 1 ≤ |Δ|) : H * Q * S < 2 ^ 37 * G ^ 3 * Q ^ 3 := by
  have hHQ : 0 < H * Q := by positivity
  have hT29 : 29 * (H * Q) ≤ |B| := by
    by_contra hc
    rw [not_le] at hc
    have h6 := mul_self_lt_mul_self (abs_nonneg B) hc
    nlinarith only [h6, sq_abs B, hB2, sq_nonneg j, sq_nonneg (H * Q)]
  have hTG : H * Q < 4096 * G := by linarith only [hT29, hBb, hj', hG1]
  have hSlt : S < 4284 * (H * Q) := by
    have : S ≤ |Δ| * S := le_mul_of_one_le_left hS0.le hΔ1
    linarith only [this, hΔS]
  have hGQ : 1 ≤ G * Q ^ 3 := one_le_mul_of_one_le_of_one_le hG1 (one_le_pow₀ hQ1)
  calc H * Q * S < H * Q * (4284 * (H * Q)) := mul_lt_mul_of_pos_left hSlt hHQ
    _ = 4284 * ((H * Q) * (H * Q)) := by ring
    _ ≤ 4284 * ((4096 * G) * (4096 * G)) := by
      nlinarith only [mul_self_le_mul_self hHQ.le hTG.le]
    _ ≤ 2 ^ 37 * G ^ 3 * Q ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hGQ (sq_nonneg G)]

/-- The case `Δ + j² ≠ 0` of the sharp bound, over abstract integers: `H ∣ Δ + j²` has been
turned into `H ≤ |Δ| + j²`. -/
theorem sharp_case_nonzero {G H Q S Δ j : ℤ} (hG1 : 1 ≤ G) (hQ1 : 1 ≤ Q) (hH0 : 0 < H)
    (hS0 : 0 < S) (hHlt : H < 4284 * G * Q) (hle : H ≤ |Δ| + j ^ 2) (hΔ1 : 1 ≤ |Δ|)
    (hj2 : 1 + j ^ 2 ≤ 7056 * G ^ 2) (hΔS : |Δ| * S < 4284 * (H * Q)) :
    H * Q * S < 2 ^ 37 * G ^ 3 * Q ^ 3 := by
  have hQ0 : 0 < Q := by linarith
  have hHΔ : H ≤ 7056 * G ^ 2 * |Δ| := by
    nlinarith only [hle, mul_nonneg (sub_nonneg.mpr hΔ1) (sq_nonneg j),
      mul_le_mul_of_nonneg_left hj2 (abs_nonneg Δ)]
  have hSlt : S < 7056 * 4284 * G ^ 2 * Q := by
    have h3 : H * S < H * (7056 * 4284 * G ^ 2 * Q) := by
      nlinarith only [mul_le_mul_of_nonneg_right hHΔ hS0.le,
        mul_lt_mul_of_pos_left hΔS (by positivity : (0:ℤ) < 7056 * G ^ 2)]
    exact lt_of_mul_lt_mul_left h3 hH0.le
  have hM : (0:ℤ) < G ^ 3 * Q ^ 3 := by positivity
  calc H * Q * S = H * (Q * S) := by ring
    _ < (4284 * G * Q) * (Q * (7056 * 4284 * G ^ 2 * Q)) :=
      mul_lt_mul'' hHlt (mul_lt_mul_of_pos_left hSlt hQ0) hH0.le (by positivity)
    _ = 4284 * 7056 * 4284 * (G ^ 3 * Q ^ 3) := by ring
    _ ≤ 2 ^ 37 * G ^ 3 * Q ^ 3 := by nlinarith only [hM]

/-- The sharp coupled bound in integers, with the gap `G = 2^(u - b)` kept symbolic and the
first piece capped by its own norm. -/
theorem coupled_int_bound_sharp {A B : ℤ} {a b u v : ℕ} (hab : a ≤ b) (hbu : b ≤ u)
    (huv : u ≤ v) (hj : |B - 2 ^ (u - a) * A| < 42 * 2 ^ (u - b) + 42)
    (hA : |882 * ((2:ℤ) ^ a) ^ 2 - A ^ 2| * 2 ^ b < 4284 * ((2:ℤ) ^ a) ^ 2)
    (hA0 : 882 * ((2:ℤ) ^ a) ^ 2 - A ^ 2 ≠ 0)
    (hΔ : |882 * ((2:ℤ) ^ u) ^ 2 - B ^ 2| * 2 ^ v < 4284 * ((2:ℤ) ^ u) ^ 2)
    (hne : 882 * ((2:ℤ) ^ u) ^ 2 - B ^ 2 ≠ 0) :
    v ≤ 3 * a + 3 * (u - b) + 36 := by
  have two : (1:ℤ) < 2 := by norm_num
  have hgoal : (2:ℤ) ^ (37 + 3 * (u - b) + 3 * a) =
      2 ^ 37 * ((2:ℤ) ^ (u - b)) ^ 3 * ((2:ℤ) ^ a) ^ 3 := by
    rw [pow_add, pow_add, pow_mul', pow_mul']
  suffices h : (2:ℤ) ^ v < 2 ^ (37 + 3 * (u - b) + 3 * a) by
    have := (pow_lt_pow_iff_right₀ two).mp h
    omega
  rw [hgoal]
  have hHGR : (2:ℤ) ^ (u - a) = 2 ^ (u - b) * 2 ^ (b - a) := by rw [← pow_add]; congr 1; omega
  have hT : (2:ℤ) ^ u = 2 ^ (u - a) * 2 ^ a := by rw [← pow_add]; congr 1; omega
  have hb : (2:ℤ) ^ b = 2 ^ (b - a) * 2 ^ a := by rw [← pow_add]; congr 1; omega
  have hv : (2:ℤ) ^ v = 2 ^ u * 2 ^ (v - u) := by rw [← pow_add]; congr 1; omega
  set G : ℤ := 2 ^ (u - b) with hG
  set R : ℤ := 2 ^ (b - a) with hR
  set S : ℤ := 2 ^ (v - u) with hS
  set H : ℤ := 2 ^ (u - a) with hH
  set Q : ℤ := 2 ^ a with hQ
  have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have hG0 : 0 < G := by positivity
  have hQ0 : 0 < Q := by positivity
  have hS0 : 0 < S := by positivity
  have hH0 : 0 < H := by positivity
  -- the first piece: `R < 4284 Q`, so `H < 4284 G Q`
  have hRQ : R < 4284 * Q := by
    rw [hb] at hA
    have h3 : R * Q ≤ |882 * Q ^ 2 - A ^ 2| * (R * Q) :=
      le_mul_of_one_le_left (by positivity) (Int.one_le_abs hA0)
    have h4 : R * Q < (4284 * Q) * Q := by linarith only [h3, hA]
    exact lt_of_mul_lt_mul_right h4 hQ0.le
  have hHlt : H < 4284 * G * Q := by
    rw [hHGR]
    linarith only [mul_lt_mul_of_pos_left hRQ hG0]
  set j := B - H * A with hjdef
  set Δ := 882 * ((2:ℤ) ^ u) ^ 2 - B ^ 2 with hΔdef
  have hid : Δ + j ^ 2 = H * (H * (882 * Q ^ 2 - A ^ 2) - 2 * A * j) := by
    rw [hΔdef, hjdef, hT]; ring
  -- the second scale: `|Δ| S < 4284 H Q`
  have hΔS : |Δ| * S < 4284 * (H * Q) := by
    rw [hv, hT] at hΔ
    have h3 : (H * Q) * (|Δ| * S) < (H * Q) * (4284 * (H * Q)) := by linarith only [hΔ]
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  have hΔ1 : 1 ≤ |Δ| := Int.one_le_abs hne
  have hj' : |j| + 1 ≤ 84 * G := by
    have := Int.add_one_le_of_lt hj
    linarith only [this, hG1]
  have hj2 : 1 + j ^ 2 ≤ 7056 * G ^ 2 := by
    have h5 := mul_self_le_mul_self (by positivity) hj'
    nlinarith only [h5, abs_nonneg j, sq_abs j]
  rw [hv, hT]
  by_cases hz : Δ + j ^ 2 = 0
  · have hj0 : j ≠ 0 := by
      intro h0; apply hne; rw [h0] at hz; simpa using hz
    have hfac : (B - j) * (B + j) = 441 * 2 ^ (2 * u + 1) := by
      rw [show (2:ℤ) ^ (2 * u + 1) = 2 * ((2:ℤ) ^ u) ^ 2 by rw [pow_succ, pow_mul']; ring]
      linear_combination (-1 : ℤ) * hz + (-1 : ℤ) * hΔdef
    have hB2 : B ^ 2 = 882 * (H * Q) ^ 2 + j ^ 2 := by
      rw [← hT]; linear_combination (-1 : ℤ) * hz + (-1 : ℤ) * hΔdef
    exact sharp_case_zero hG1 hQ1 hH0 hS0 (signed_zero_bound hj0 hfac) hj' hB2 hΔS hΔ1
  · have hdvd : H ∣ Δ + j ^ 2 := ⟨_, hid⟩
    have hle : H ≤ |Δ| + j ^ 2 := by
      have h1 := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hdvd)
      have h2 := abs_add_le Δ (j ^ 2)
      rw [abs_of_nonneg (sq_nonneg j)] at h2
      linarith only [h1, h2]
    exact sharp_case_nonzero hG1 hQ1 hH0 hS0 hHlt hle hΔ1 hj2 hΔS

/-- **The sharp coupled end bound.**  Two periodic pieces `[a, b)`, `[u, v)` of `√2` with
periods in `[1, 3]` and `a ≤ b ≤ u ≤ v` (no gap hypothesis, short pieces allowed):
`v ≤ 3a + 3(u - b) + 36`. -/
theorem sqrtTwo_coupled_end_bound_sharp {a b u v p q : ℕ} (hab : a ≤ b) (hbu : b ≤ u)
    (huv : u ≤ v) (hp₁ : 1 ≤ p) (hp₃ : p ≤ 3) (hq₁ : 1 ≤ q) (hq₃ : q ≤ 3)
    (h₁ : PeriodicOn (Real.sqrt 2) p a b) (h₂ : PeriodicOn (Real.sqrt 2) q u v) :
    v ≤ 3 * a + 3 * (u - b) + 36 := by
  obtain ⟨A, hA⟩ := periodicOn_approx_any hp₁ hp₃ h₁
  obtain ⟨B, hB⟩ := periodicOn_approx_any hq₁ hq₃ h₂
  obtain ⟨hΔA, -, hneA⟩ := sqrtTwo_norm_facts hab hA
  obtain ⟨hΔ, -, hne⟩ := sqrtTwo_norm_facts huv hB
  exact coupled_int_bound_sharp hab hbu huv (sqrtTwo_coupled_j (by omega) hbu huv hA hB)
    hΔA hneA hΔ hne

/-- For every `N`, one of `√2, 3√2, 5√2` shows all four 2-bit words at starting positions in
`[N, 3N + 58)`, given the finite-graph extraction with uncovered length `7`. -/
theorem sqrtTwo_covers_three_explicit_sharp (H : TwoPieceExtraction 7) (N : ℕ) :
    CoversTwoBits (Real.sqrt 2) N (2 * N + 58) := by
  by_contra hbad
  obtain ⟨a, b, u, v, p, q, ha, hab, hbu, huv, hend, hgap, hp, hp', hq, hq', h₁, h₂⟩ :=
    H _ N (2 * N + 58) hbad
  have := sqrtTwo_coupled_end_bound_sharp hab hbu huv hp hp' hq hq' h₁ h₂
  omega

/-- **Unconditional, explicit, sharp.**  For every `N`, one of `√2, 3√2, 5√2` shows all four
2-bit words `00, 01, 10, 11` at starting positions in `[N, 3N + 58)`. -/
theorem sqrtTwo_covers_three_explicit_sharp_unconditional (N : ℕ) :
    CoversTwoBits (Real.sqrt 2) N (2 * N + 58) :=
  sqrtTwo_covers_three_explicit_sharp twoPieceExtraction_seven N

end NormalNumbers.SqrtTwoRoutes.WindowedBlock
