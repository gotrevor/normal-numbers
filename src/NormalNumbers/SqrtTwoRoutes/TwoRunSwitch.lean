/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrioComplexity
import NormalNumbers.SqrtTwoRoutes.WindowedBlockApprox

/-!
# Two consecutive periodic runs of `√2`: a norm congruence couples the switch 🔀

`TrioComplexity.cap` bounds one `p`-periodic run `[a, E)` of
`√2` by `E < 2(a + p) + 5`; chaining it over two consecutive runs doubles twice.  Here the second run
is bounded by the SUM of the two entry positions.

Runs `p₁`-periodic on `[a, b₁)` and `p₂`-periodic on `[b, c)`, seam `b ≤ b₁ + s`.  With
`D = (2^{p₁} - 1)(2^{p₂} - 1)` the runs give integers `A`, `R` with `A / (D 2^a)` and `R / (D 2^b)`
close to `√2` (`periodicOn_approx`), and `R = 2^{b-a} A + B` with `|B| ≤ 2^{p₁+p₂+1+s}` (the two
approximants agree through the seam).  The norm `K = R² - 2 D² 4^b` satisfies `|K| ≲ 4^b / 2^c` and
the dyadic congruence `K ≡ B² (mod 2^{b-a})`.
* `K ≠ B²`: `2^{b-a} ≤ |K| + B²`, so `c < a + b + O(1)` or `b - a = O(1)`;
* `K = B²`, `B ≠ 0`: `(R - B)(R + B) = D² 2^{2b+1}`; the gcd of the factors divides `2B`, so one
  factor is `≤ 2|B| D²` (`small_factor`) and the other `≥ 4^b / |B|`, which bounds `b`;
* `K = B² = 0` is impossible (`√2` irrational).

* `switch_core`: the arithmetic, explicit constants.
* **`two_run_switch`**: `c < a + b + 2p₁ + 4p₂ + 2s + 9` (the bounded cases go through `cap`).

**Weight.**  An elementary Liouville-type coupling for the quadratic irrational `√2` (no novelty
claimed).  It is a step toward the depth-three trio keys: chaining it gives a
leading `5N` instead of `8N` for three cycles, which is still NOT inside `[N, 4N + 65)`, so no new
exclusion key follows from this file alone.  `experiments/two_run_switch_check.py`: 844626 run
pairs of `√2` below position 20000 satisfy it with slack (`c - (a+b+2p₁+4p₂+2s) ≤ -5`); a synthetic
digit string with two long runs violates it (control).
-/

namespace NormalNumbers.SqrtTwoRoutes.TwoRunSwitch

open NormalNumbers WindowedBlock

/-- If `u v = X 2^m` and `gcd u v ≤ G`, one factor is at most `G X`. -/
theorem small_factor {u v X m G : ℕ} (hX : 0 < X) (huv : u * v = X * 2 ^ m)
    (hg : Nat.gcd u v ≤ G) : u ≤ G * X ∨ v ≤ G * X := by
  obtain ⟨u', v', hc, hu, hv⟩ := Nat.exists_coprime u v
  have hodd : ¬ 2 ∣ u' ∨ ¬ 2 ∣ v' := by
    by_contra h
    push Not at h
    have := Nat.dvd_gcd h.1 h.2
    rw [hc.gcd_eq_one] at this
    omega
  have key : ∀ w w' : ℕ, w = w' * Nat.gcd u v → w ∣ u * v → ¬ 2 ∣ w' → w ≤ G * X := by
    intro w w' hw hwd h2
    have hcop : Nat.Coprime w' (2 ^ m) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2).symm
    have hd : w' ∣ X * 2 ^ m := huv ▸ (Dvd.intro _ hw.symm).trans hwd
    have hwX : w' ≤ X := Nat.le_of_dvd hX (hcop.dvd_of_dvd_mul_right hd)
    rw [hw]
    calc w' * Nat.gcd u v ≤ X * G := Nat.mul_le_mul hwX hg
      _ = G * X := Nat.mul_comm _ _
  rcases hodd with h | h
  · exact Or.inl (key u u' hu (dvd_mul_right _ _) h)
  · exact Or.inr (key v v' hv (dvd_mul_left _ _) h)

/-- The norm of a dyadic multiple of `D √2` never vanishes. -/
theorem norm_ne {x D : ℕ} (R : ℤ) (hD : 1 ≤ D) : R ^ 2 - 2 * D ^ 2 * (2 ^ x) ^ 2 ≠ 0 := by
  intro h0
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hR2 : (R : ℝ) ^ 2 = (Real.sqrt 2 * ((D * 2 ^ x : ℕ) : ℝ)) ^ 2 := by
    have : ((R ^ 2 - 2 * D ^ 2 * (2 ^ x) ^ 2 : ℤ) : ℝ) = 0 := by rw [h0]; simp
    push_cast at this ⊢
    rw [mul_pow, s2]; linarith
  have habs : |(R : ℝ)| = Real.sqrt 2 * ((D * 2 ^ x : ℕ) : ℝ) := by
    rw [← pow_left_inj₀ (abs_nonneg _) (by positivity) (two_ne_zero), sq_abs, hR2]
  have hirr := irrational_sqrt_two.mul_natCast (m := D * 2 ^ x) (by positivity)
  exact hirr.ne_int |R| (by rw [← habs]; push_cast; rfl)

/-- **The exceptional square case**: `R² - 2D²4^b = B²` with `|B| ≤ M` and `|R| < 3·2^t 2^b` forces
`2^b ≤ M(3·2^t + M)` (`(R - B)(R + B) = D² 2^{2b+1}`, gcd `| 2B`, `small_factor`). -/
theorem sq_exception {b t D M : ℕ} {R B : ℤ} (hD : 1 ≤ D)
    (hKB : R ^ 2 - 2 * D ^ 2 * (2 ^ b) ^ 2 = B ^ 2) (hB : |B| ≤ M)
    (hRn : R.natAbs < 3 * 2 ^ t * 2 ^ b) : 2 ^ b ≤ M * (3 * 2 ^ t + M) := by
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact norm_ne (x := b) R hD (by rw [hKB]; ring)
  have hprod : (R - B) * (R + B) = ((D ^ 2 * 2 ^ (2 * b + 1) : ℕ) : ℤ) := by
    push_cast
    have : R ^ 2 - 2 * D ^ 2 * (2 ^ b) ^ 2 = B ^ 2 := hKB
    have e2 : (2 : ℤ) ^ (2 * b + 1) = 2 * (2 ^ b) ^ 2 := by ring
    rw [e2]; linear_combination this
  have huv : (R - B).natAbs * (R + B).natAbs = D ^ 2 * 2 ^ (2 * b + 1) := by
    rw [← Int.natAbs_mul, hprod, Int.natAbs_natCast]
  have hBn : B.natAbs ≤ M := by
    have : (B.natAbs : ℤ) = |B| := Int.natCast_natAbs B
    omega
  have hg : Nat.gcd (R - B).natAbs (R + B).natAbs ≤ 2 * M := by
    have d1 : ((Nat.gcd (R - B).natAbs (R + B).natAbs : ℕ) : ℤ) ∣ R - B :=
      Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
    have d2 : ((Nat.gcd (R - B).natAbs (R + B).natAbs : ℕ) : ℤ) ∣ R + B :=
      Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)
    have d3 := Int.natCast_dvd.1 (dvd_sub d2 d1)
    have h2B : ((R + B) - (R - B)).natAbs = 2 * B.natAbs := by
      rw [show (R + B) - (R - B) = 2 * B by ring, Int.natAbs_mul]; rfl
    rw [h2B] at d3
    have := Nat.le_of_dvd (by have := Int.natAbs_pos.2 hB0; omega) d3
    omega
  have hw : ∀ w : ℕ, w ≤ R.natAbs + B.natAbs → 2 ^ (2 * b) ≤ M * w →
      2 ^ b ≤ M * (3 * 2 ^ t + M) := by
    intro w hw1 hw2
    have h1 : M * w ≤ M * (3 * 2 ^ t * 2 ^ b + M) := Nat.mul_le_mul_left _ (by omega)
    have h2 : M * (3 * 2 ^ t * 2 ^ b + M) ≤ M * (3 * 2 ^ t + M) * 2 ^ b := by
      have : M ≤ M * 2 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith
    have h3 : 2 ^ b * 2 ^ b ≤ M * (3 * 2 ^ t + M) * 2 ^ b := by
      rw [← pow_add, show b + b = 2 * b by ring]; omega
    exact Nat.le_of_mul_le_mul_right h3 (by positivity)
  have hD2 : 0 < D ^ 2 := by positivity
  rcases small_factor hD2 huv hg with h | h
  · refine hw (R + B).natAbs (Int.natAbs_add_le _ _) ?_
    have : (R - B).natAbs * (R + B).natAbs ≤ 2 * M * D ^ 2 * (R + B).natAbs :=
      Nat.mul_le_mul_right _ h
    rw [huv] at this
    have e3 : D ^ 2 * 2 ^ (2 * b + 1) = D ^ 2 * 2 * 2 ^ (2 * b) := by ring
    have e4 : 2 * M * D ^ 2 * (R + B).natAbs = D ^ 2 * 2 * (M * (R + B).natAbs) := by ring
    rw [e3, e4] at this
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  · refine hw (R - B).natAbs (Int.natAbs_sub_le _ _) ?_
    have : (R - B).natAbs * (R + B).natAbs ≤ (R - B).natAbs * (2 * M * D ^ 2) :=
      Nat.mul_le_mul_left _ h
    rw [huv] at this
    have e3 : D ^ 2 * 2 ^ (2 * b + 1) = D ^ 2 * 2 * 2 ^ (2 * b) := by ring
    have e4 : (R - B).natAbs * (2 * M * D ^ 2) = D ^ 2 * 2 * (M * (R - B).natAbs) := by ring
    rw [e3, e4] at this
    exact Nat.le_of_mul_le_mul_left this (by positivity)

/-- **The norm-congruence core** (`b = a + k`).  `R = 2^k A + B`, `|B| ≤ M`, and `R` is a good
approximation of `D 2^b √2`.  Then `c < 2a + k + 2t + 3`, or `2^k ≤ 2M²`, or `2^b ≤ M(3·2^t + M)`. -/
theorem switch_core {a k c t D M : ℕ} {A R B : ℤ} (hbc : a + k ≤ c) (hD : 1 ≤ D)
    (hDt : D < 2 ^ t) (hRB : R = 2 ^ k * A + B) (hB : |B| ≤ M)
    (happ : |(R : ℝ) - D * 2 ^ (a + k) * Real.sqrt 2| * 2 ^ c < 2 ^ t * 2 ^ (a + k)) :
    c < 2 * a + k + 2 * t + 3 ∨ 2 ^ k ≤ 2 * M ^ 2 ∨ 2 ^ (a + k) ≤ M * (3 * 2 ^ t + M) := by
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s2p : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have s2a : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hbc' : (2 : ℝ) ^ (a + k) ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hbc
  have hc0 : (0 : ℝ) < 2 ^ c := by positivity
  have hb1 : (1 : ℝ) ≤ 2 ^ (a + k) := one_le_pow₀ (by norm_num)
  have ht0 : (0 : ℝ) < 2 ^ t := by positivity
  have hDR : (D : ℝ) < 2 ^ t := by exact_mod_cast hDt
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDs : (D : ℝ) * Real.sqrt 2 ≤ 3 / 2 * 2 ^ t := by
    nlinarith [mul_le_mul_of_nonneg_left s2a.le (show (0 : ℝ) ≤ D by positivity)]
  have hb0 : (0 : ℝ) < 2 ^ (a + k) := by positivity
  generalize he : (R : ℝ) - D * 2 ^ (a + k) * Real.sqrt 2 = e at happ
  have hRe : (R : ℝ) = e + D * 2 ^ (a + k) * Real.sqrt 2 := by linarith
  have hea : 0 ≤ |e| := abs_nonneg e
  -- `|e| < 2^t`
  have het : |e| < 2 ^ t := by
    have : |e| * 2 ^ c < 2 ^ t * 2 ^ c := happ.trans_le (mul_le_mul_of_nonneg_left hbc' ht0.le)
    exact lt_of_mul_lt_mul_right this hc0.le
  -- the norm `K`
  have hK : ((R ^ 2 - 2 * D ^ 2 * (2 ^ (a + k)) ^ 2 : ℤ) : ℝ) =
      e * (e + 2 * D * 2 ^ (a + k) * Real.sqrt 2) := by
    push_cast; rw [hRe]
    linear_combination ((D : ℝ) ^ 2 * (2 ^ (a + k)) ^ 2) * s2
  generalize hKd : R ^ 2 - 2 * D ^ 2 * (2 ^ (a + k)) ^ 2 = K at hK
  have hf : |e + 2 * D * 2 ^ (a + k) * Real.sqrt 2| < 4 * 2 ^ t * 2 ^ (a + k) := by
    have h1 := abs_add_le e (2 * D * 2 ^ (a + k) * Real.sqrt 2)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * D * 2 ^ (a + k) * Real.sqrt 2 by positivity)] at h1
    have h2 : 2 * (D : ℝ) * 2 ^ (a + k) * Real.sqrt 2 ≤ 3 * 2 ^ t * 2 ^ (a + k) := by
      have := mul_le_mul_of_nonneg_left hDs (show (0 : ℝ) ≤ 2 * 2 ^ (a + k) by positivity)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hb1 ht0.le]
  have hKR : |(K : ℝ)| * 2 ^ c < 4 * (2 ^ t) ^ 2 * (2 ^ (a + k)) ^ 2 := by
    rw [hK, abs_mul]
    calc |e| * |e + 2 * D * 2 ^ (a + k) * Real.sqrt 2| * 2 ^ c
        = (|e| * 2 ^ c) * |e + 2 * D * 2 ^ (a + k) * Real.sqrt 2| := by ring
      _ < (2 ^ t * 2 ^ (a + k)) * (4 * 2 ^ t * 2 ^ (a + k)) :=
          mul_lt_mul'' happ hf (by positivity) (abs_nonneg _)
      _ = 4 * (2 ^ t) ^ 2 * (2 ^ (a + k)) ^ 2 := by ring
  have hKZ : |K| * 2 ^ c < 2 ^ (2 * t + 2 + 2 * (a + k)) := by
    have : (2 : ℝ) ^ (2 * t + 2 + 2 * (a + k)) = 4 * (2 ^ t) ^ 2 * (2 ^ (a + k)) ^ 2 := by ring
    rw [← this] at hKR
    exact_mod_cast hKR
  have hBsq : B ^ 2 ≤ (M : ℤ) ^ 2 := by
    have := sq_abs B; nlinarith [abs_nonneg B]
  by_cases hKB : K = B ^ 2
  · -- exceptional: `(R - B)(R + B) = D² 2^(2b+1)`
    right; right
    have hRn : R.natAbs < 3 * 2 ^ t * 2 ^ (a + k) := by
      have hRr : |(R : ℝ)| < 3 * 2 ^ t * 2 ^ (a + k) := by
        rw [hRe]
        have h1 := abs_add_le e (D * 2 ^ (a + k) * Real.sqrt 2)
        rw [abs_of_nonneg (show (0 : ℝ) ≤ D * 2 ^ (a + k) * Real.sqrt 2 by positivity)] at h1
        have := mul_le_mul_of_nonneg_left hDs hb0.le
        nlinarith [mul_le_mul_of_nonneg_left hb1 ht0.le]
      have : ((R.natAbs : ℕ) : ℝ) = |(R : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← this] at hRr
      exact_mod_cast hRr
    exact sq_exception hD (by rw [hKd, hKB]) hB hRn
  · -- the dyadic congruence `K ≡ B² mod 2^k`
    have hq : K - B ^ 2 = 2 ^ k * (2 ^ k * A ^ 2 + 2 * A * B - 2 * D ^ 2 * 2 ^ (2 * a + k)) := by
      rw [← hKd, hRB]; ring
    have hq0 : 2 ^ k * A ^ 2 + 2 * A * B - 2 * D ^ 2 * 2 ^ (2 * a + k) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact hKB (by linarith)
    have hkle : (2 : ℤ) ^ k ≤ |K| + M ^ 2 := by
      have h1 : (2 : ℤ) ^ k ≤ |K - B ^ 2| := by
        rw [hq, abs_mul, abs_of_pos (by positivity)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
      have h2 := abs_sub (K) (B ^ 2)
      rw [abs_of_nonneg (sq_nonneg B)] at h2
      linarith
    by_cases hsmall : 2 ^ k ≤ 2 * M ^ 2
    · exact Or.inr (Or.inl hsmall)
    · left
      have hs' : (2 * M ^ 2 : ℤ) < 2 ^ k := by exact_mod_cast (not_le.1 hsmall)
      have h3 : (2 : ℤ) ^ k * 2 ^ c < 2 * 2 ^ (2 * t + 2 + 2 * (a + k)) := by
        have : (2 : ℤ) ^ k < 2 * |K| := by linarith
        have hc0' : (0 : ℤ) < 2 ^ c := by positivity
        nlinarith
      have h4 : (2 : ℤ) ^ (k + c) < 2 ^ (2 * t + 3 + 2 * (a + k)) := by
        rw [pow_add, show 2 * t + 3 + 2 * (a + k) = (2 * t + 2 + 2 * (a + k)) + 1 by ring,
          pow_succ]; linarith
      have h5 : 2 ^ (k + c) < 2 ^ (2 * t + 3 + 2 * (a + k)) := by exact_mod_cast h4
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h5
      omega

/-- `periodicOn_approx` with the denominators cleared. -/
theorem approx_mul {x : ℝ} {p a E : ℕ} {P : ℤ} (hle : p ≤ E)
    (h : |((2 : ℝ) ^ p - 1) * x - P / 2 ^ a| < 1 / 2 ^ (E - p)) :
    |((2 : ℝ) ^ p - 1) * x * 2 ^ a - P| * 2 ^ E < 2 ^ p * 2 ^ a := by
  have ha : (0 : ℝ) < 2 ^ a := by positivity
  have hE : (2 : ℝ) ^ E = 2 ^ (E - p) * 2 ^ p := by rw [← pow_add, Nat.sub_add_cancel hle]
  have hc : (2 : ℝ) ^ a * (P / 2 ^ a) = P := by field_simp
  have h1 : ((2 : ℝ) ^ p - 1) * x * 2 ^ a - P = 2 ^ a * (((2 : ℝ) ^ p - 1) * x - P / 2 ^ a) := by
    linear_combination hc
  have h2 : |((2 : ℝ) ^ p - 1) * x - P / 2 ^ a| * 2 ^ (E - p) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at h
  rw [h1, abs_mul, abs_of_pos ha, hE]
  calc 2 ^ a * |((2 : ℝ) ^ p - 1) * x - P / 2 ^ a| * (2 ^ (E - p) * 2 ^ p)
      = (|((2 : ℝ) ^ p - 1) * x - P / 2 ^ a| * 2 ^ (E - p)) * (2 ^ a * 2 ^ p) := by ring
    _ < 1 * (2 ^ a * 2 ^ p) := mul_lt_mul_of_pos_right h2 (by positivity)
    _ = 2 ^ p * 2 ^ a := by ring

theorem q_of (p : ℕ) (hp : 1 ≤ p) : ∃ q : ℕ, (q : ℝ) = 2 ^ p - 1 ∧ 1 ≤ q ∧ q < 2 ^ p := by
  refine ⟨2 ^ p - 1, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  · have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  · have := Nat.one_le_two_pow (n := p); omega

/-- **Two consecutive periodic runs of `√2`**: digits `p₁`-periodic on `[a, b₁)`, then
`p₂`-periodic on `[b, c)`, with seam `b ≤ b₁ + s`.  Then `c < a + b + 2p₁ + 4p₂ + 2s + 9`
(independent doubling would give `c ≲ 2b`). -/
theorem two_run_switch {p1 p2 a b1 b c s : ℕ} (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2)
    (h1 : a + p1 ≤ b1) (h2 : b + p2 ≤ c) (hab : a ≤ b) (hseam : b ≤ b1 + s)
    (per1 : PeriodicOn (Real.sqrt 2) p1 a b1) (per2 : PeriodicOn (Real.sqrt 2) p2 b c) :
    c < a + b + 2 * p1 + 4 * p2 + 2 * s + 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  have hcap := TrioComplexity.cap (m := 1) (by norm_num) (by norm_num) hp2 h2
    (by simpa only [Nat.cast_one, one_mul] using per2)
  obtain ⟨P1, hP1⟩ := periodicOn_approx h1 per1
  obtain ⟨P2, hP2⟩ := periodicOn_approx h2 per2
  have e1 := approx_mul (by omega) hP1
  have e2 := approx_mul (by omega) hP2
  obtain ⟨q1, hq1r, hq1, hq1t⟩ := q_of p1 hp1
  obtain ⟨q2, hq2r, hq2, hq2t⟩ := q_of p2 hp2
  rw [← hq1r] at e1
  rw [← hq2r] at e2
  generalize hf1 : (q1 : ℝ) * Real.sqrt 2 * 2 ^ a - P1 = f1 at e1
  generalize hf2 : (q2 : ℝ) * Real.sqrt 2 * 2 ^ (a + k) - P2 = f2 at e2
  have hq1R : (1 : ℝ) ≤ q1 := by exact_mod_cast hq1
  have hq2R : (1 : ℝ) ≤ q2 := by exact_mod_cast hq2
  have hq1T : (q1 : ℝ) < 2 ^ p1 := by exact_mod_cast hq1t
  have hq2T : (q2 : ℝ) < 2 ^ p2 := by exact_mod_cast hq2t
  have hpow : (2 : ℝ) ^ (a + k) = 2 ^ a * 2 ^ k := pow_add _ _ _
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have ha0 : (0 : ℝ) < 2 ^ a := by positivity
  have hb1R : (0 : ℝ) < 2 ^ b1 := by positivity
  have hcR : (0 : ℝ) < 2 ^ c := by positivity
  have hbc : (2 : ℝ) ^ (a + k) ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
  have hseamR : (2 : ℝ) ^ (a + k) ≤ 2 ^ b1 * 2 ^ s := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hseam
  have htR : (2 : ℝ) ^ (p1 + p2) = 2 ^ p1 * 2 ^ p2 := pow_add _ _ _
  have hf1a : 0 ≤ |f1| := abs_nonneg _
  have hf2a : 0 ≤ |f2| := abs_nonneg _
  -- the approximation of `D 2^b √2` by `R = q₁ P₂`
  have happ : |((q1 * P2 : ℤ) : ℝ) - ((q1 * q2 : ℕ) : ℝ) * 2 ^ (a + k) * Real.sqrt 2| * 2 ^ c <
      2 ^ (p1 + p2) * 2 ^ (a + k) := by
    have hid : ((q1 * P2 : ℤ) : ℝ) - ((q1 * q2 : ℕ) : ℝ) * 2 ^ (a + k) * Real.sqrt 2 =
        -(q1 * f2) := by push_cast; rw [← hf2]; ring
    rw [hid, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q1)]
    have hx := mul_lt_mul_of_pos_left e2 (show (0 : ℝ) < q1 by positivity)
    have h3 : (q1 : ℝ) * (2 ^ p2 * 2 ^ (a + k)) ≤ 2 ^ p1 * 2 ^ p2 * 2 ^ (a + k) := by
      have := mul_le_mul_of_nonneg_right hq1T.le (show (0 : ℝ) ≤ 2 ^ p2 * 2 ^ (a + k) by positivity)
      linarith
    rw [htR, mul_assoc]; exact hx.trans_le h3
  -- the seam `B = R - 2^k A`
  have hBR : (((q1 * P2 - 2 ^ k * (q2 * P1)) : ℤ) : ℝ) = -(q1 * f2) + 2 ^ k * q2 * f1 := by
    push_cast; rw [← hf1, ← hf2, hpow]; ring
  have hB1 : (q1 : ℝ) * |f2| < 2 ^ (p1 + p2) := by
    have hx := mul_lt_mul_of_pos_left e2 (show (0 : ℝ) < q1 by positivity)
    have h3 : (q1 : ℝ) * |f2| * 2 ^ c < 2 ^ (p1 + p2) * 2 ^ c := by
      rw [htR]
      have hy := mul_le_mul_of_nonneg_right hq1T.le (show (0 : ℝ) ≤ 2 ^ p2 * 2 ^ (a + k) by positivity)
      calc (q1 : ℝ) * |f2| * 2 ^ c = q1 * (|f2| * 2 ^ c) := by ring
        _ < q1 * (2 ^ p2 * 2 ^ (a + k)) := hx
        _ ≤ 2 ^ p1 * (2 ^ p2 * 2 ^ (a + k)) := hy
        _ ≤ 2 ^ p1 * (2 ^ p2 * 2 ^ c) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbc (by positivity)) (by positivity)
        _ = 2 ^ p1 * 2 ^ p2 * 2 ^ c := by ring
    exact lt_of_mul_lt_mul_right h3 hcR.le
  have hB2 : 2 ^ k * (q2 : ℝ) * |f1| < 2 ^ (p1 + p2) * 2 ^ s := by
    have h3 : 2 ^ k * (q2 : ℝ) * |f1| * 2 ^ b1 < 2 ^ (p1 + p2) * 2 ^ s * 2 ^ b1 := by
      have h4 : 2 ^ k * (q2 : ℝ) * |f1| * 2 ^ b1 = 2 ^ k * q2 * (|f1| * 2 ^ b1) := by ring
      rw [h4]
      have h5 := mul_lt_mul_of_pos_left e1 (show (0 : ℝ) < 2 ^ k * q2 by positivity)
      have h6 : 2 ^ k * (q2 : ℝ) * (2 ^ p1 * 2 ^ a) ≤ 2 ^ (p1 + p2) * 2 ^ s * 2 ^ b1 := by
        have h7 : 2 ^ k * (q2 : ℝ) * (2 ^ p1 * 2 ^ a) = q2 * 2 ^ p1 * 2 ^ (a + k) := by
          rw [hpow]; ring
        rw [h7, htR]
        have h8 := mul_le_mul_of_nonneg_right hq2T.le (show (0 : ℝ) ≤ 2 ^ p1 by positivity)
        have h9 := mul_le_mul_of_nonneg_left hseamR (show (0 : ℝ) ≤ 2 ^ p1 * 2 ^ p2 by positivity)
        calc (q2 : ℝ) * 2 ^ p1 * 2 ^ (a + k) ≤ 2 ^ p2 * 2 ^ p1 * 2 ^ (a + k) :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = 2 ^ p1 * 2 ^ p2 * 2 ^ (a + k) := by ring
          _ ≤ 2 ^ p1 * 2 ^ p2 * (2 ^ b1 * 2 ^ s) := h9
          _ = 2 ^ p1 * 2 ^ p2 * 2 ^ s * 2 ^ b1 := by ring
      exact h5.trans_le h6
    exact lt_of_mul_lt_mul_right h3 hb1R.le
  have hBbound : |((q1 * P2 - 2 ^ k * (q2 * P1)) : ℤ)| ≤ ((2 ^ (p1 + p2 + 1 + s) : ℕ) : ℤ) := by
    have hr : |(((q1 * P2 - 2 ^ k * (q2 * P1)) : ℤ) : ℝ)| < 2 ^ (p1 + p2 + 1 + s) := by
      rw [hBR]
      have h3 := abs_add_le (-(q1 * f2)) (2 ^ k * q2 * f1)
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q1), abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k * q2)] at h3
      have h4 : (2 : ℝ) ^ (p1 + p2 + 1 + s) = 2 * 2 ^ (p1 + p2) * 2 ^ s := by ring
      have hs1 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ 2 ^ (p1 + p2) by positivity)
      linarith
    have : ((|((q1 * P2 - 2 ^ k * (q2 * P1)) : ℤ)| : ℤ) : ℝ) < ((2 ^ (p1 + p2 + 1 + s) : ℕ) : ℝ) := by
      have hr' := hr
      push_cast at hr' ⊢; exact hr'
    exact_mod_cast this.le
  have hD : 1 ≤ q1 * q2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hDt : q1 * q2 < 2 ^ (p1 + p2) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' hq1t hq2t
  rcases switch_core (A := q2 * P1) (R := q1 * P2) (B := q1 * P2 - 2 ^ k * (q2 * P1))
      (by omega) hD hDt (by ring) hBbound happ with h | h | h
  · omega
  · have hM : 2 * (2 ^ (p1 + p2 + 1 + s)) ^ 2 = 2 ^ (2 * (p1 + p2) + 3 + 2 * s) := by ring
    rw [hM] at h
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h
    omega
  · have hM : 2 ^ (p1 + p2 + 1 + s) * (3 * 2 ^ (p1 + p2) + 2 ^ (p1 + p2 + 1 + s)) ≤
        2 ^ (2 * (p1 + p2) + 4 + 2 * s) := by
      have e3 : 2 ^ (p1 + p2 + 1 + s) = 2 ^ (p1 + p2) * 2 * 2 ^ s := by ring
      have e4 : 2 ^ (2 * (p1 + p2) + 4 + 2 * s) = 16 * (2 ^ (p1 + p2) * 2 ^ (p1 + p2) * (2 ^ s * 2 ^ s)) := by ring
      rw [e3, e4]
      have hs1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have ht1 : 1 ≤ 2 ^ (p1 + p2) := Nat.one_le_two_pow
      have : 2 ^ (p1 + p2) * 2 ^ (p1 + p2) * 2 ^ s ≤ 2 ^ (p1 + p2) * 2 ^ (p1 + p2) * (2 ^ s * 2 ^ s) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
      have e5 : 2 ^ (p1 + p2) * 2 * 2 ^ s * (3 * 2 ^ (p1 + p2) + 2 ^ (p1 + p2) * 2 * 2 ^ s) =
          6 * (2 ^ (p1 + p2) * 2 ^ (p1 + p2) * 2 ^ s) +
            4 * (2 ^ (p1 + p2) * 2 ^ (p1 + p2) * (2 ^ s * 2 ^ s)) := by ring
      rw [e5]; omega
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (h.trans hM)
    omega

end NormalNumbers.SqrtTwoRoutes.TwoRunSwitch
