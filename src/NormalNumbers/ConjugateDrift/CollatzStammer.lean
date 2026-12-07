/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzBorel

/-!
# A transcendence criterion for `3x + 1` expansions

The first rung of the Collatz-Borel ladder (`CollatzBorel.lean`).  For binary expansions the
Borel ladder starts with: an algebraic irrational is not eventually periodic (trivial), then it is
not *stammering* (Ridout; Ferenczi-Mauduit; Adamczewski-Bugeaud).  The same rung exists for the
`3x + 1` parity sequence, with a threshold that pays for the growth of `3ᵗ`.

**The mechanism.**  Let `x ∈ ℤ₂` have `3x + 1` itinerary beginning `U V V V …` for `u + ℓ` steps
(`u = |U|`, `v = |V|`, period `v` on the window `[u, u + ℓ)`).  The point `r` with itinerary
`U V^∞` is the rational `P / (3^{t_U} D)`, `D = 2ᵛ - 3^{t_V}`, `P = 2ᵘ c_V - c_U D`, where
`2^{|W|} T^{|W|} x = 3^{t_W} x + c_W`.  The conjugacy to the shift is an isometry, so
`‖x · 3^{t_U} D - P‖₂ ≤ 2^{-(u + ℓ)}`, while `|P| ≤ 2 · 2^{u + v} 3^{t_U + t_V}`.  The
denominator's factor `3^{t_U}` is an `S`-unit for `S = {2, 3, ∞}`, so Ridout's theorem only
charges for `D`.  If the window is long enough that
`(2 · 2^{u + 2v} · 3^{t_U + 2 t_V})^{1 + ε} ≤ 2^{u + ℓ}` infinitely often, the approximants take
finitely many values, hence one value infinitely often, hence `x` is that rational.

**Reading the threshold.**  With `U` empty and `V` of length `v` with a fraction `δ` of ones, the
condition is `w > 2 + 2 δ log₂ 3` for `ℓ = w v`: a prefix `V^w` with `w ≥ 5.2` repetitions always
suffices, and `w > 3.6` suffices at density `δ = 1/2`.  For binary expansions the analogous
Ridout threshold is `w > 2`.  The identities and the size bound are checked exactly on 2000 random
`(U, V)` in `experiments/conjugate_drift/stammer_check.py`, with a perturbed `P` as failing
control.

**Next rung, on paper only** (`SharpStammering`): replacing Ridout by the `p`-adic Subspace
Theorem in three variables `(3^{t_U} 2ᵛ, 3^{t_U + t_V}, P)` makes both parts of the denominator
`S`-units and improves the threshold to `(ℓ - v) > log₂ 3 · (t_U + t_V) + ε (u + v)`, i.e.
`w > 1 + δ log₂ 3` for `U` empty.

**Weight.**  A conditional theorem: the Adamczewski-Bugeaud style argument moved from the binary
shift to the `3x + 1` map, with Ridout's theorem as a named hypothesis.  It rules out only
sequences with very long initial repetitions (zero entropy, far from the conjectured normality),
exactly as its binary ancestor does.  It says nothing about integer orbits.
-/

namespace NormalNumbers.ConjugateDrift.CollatzStammer

open Filter Topology Function
open NormalNumbers.ConjugateDrift.CollatzBorel

/-- Number of odd steps of the itinerary `b` in the window `[i, j)`. -/
def ones (b : ℕ → Bool) (i j : ℕ) : ℕ := ((Finset.Ico i j).filter (fun k => b k = true)).card

/-- **Ridout's theorem for `S = {2, 3, ∞}` at the 2-adic place**, as a literature hypothesis
(Ridout 1958; the two-variable case of Schlickewei's `p`-adic Subspace Theorem with the forms
`Y₁, Y₂` at `∞` and `3`, and `Y₁, x Y₁ - Y₂` at `2`).  For an algebraic 2-adic integer `x` and
`ε > 0`, the integer pairs with
`∏_{v ∈ S} |Y₁|_v · |Y₂|_∞ ‖x Y₁ - Y₂‖₂ |Y₂|₃ ≤ max(|Y₁|, |Y₂|)^{-ε}`
have only finitely many ratios `Y₂ / Y₁`.  (For rational `x` the statement is true and empty of
content: the exact solutions share one ratio.) -/
def RidoutTwoThree : Prop :=
  ∀ x : ℤ_[2], IsAlgebraic ℤ x → ∀ ε : ℝ, 0 < ε →
    ∃ R : Finset ℚ, ∀ Y₁ Y₂ : ℤ, Y₁ ≠ 0 →
      |(Y₁ : ℝ)| * (padicNorm 2 Y₁ : ℝ) * (padicNorm 3 Y₁ : ℝ) *
          (|(Y₂ : ℝ)| * ‖x * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2])‖ * (padicNorm 3 Y₂ : ℝ))
        ≤ (max |(Y₁ : ℝ)| |(Y₂ : ℝ)|) ^ (-ε) →
      (Y₂ : ℚ) / Y₁ ∈ R

/-- The itinerary `b` *stammers* with margin `ε`: for arbitrarily long prefixes `U V` (lengths
`u`, `v`), `b` has period `v` on the window `[u, u + ℓ)` and the window is long compared with the
height of the rational point of itinerary `U V^∞`. -/
def Stammers (b : ℕ → Bool) (ε : ℝ) : Prop :=
  ∀ N : ℕ, ∃ u v ℓ : ℕ, N ≤ u + v ∧ 0 < v ∧
    (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧
    ((2 : ℝ) * 2 ^ (u + 2 * v) * 3 ^ (ones b 0 (u + v) + ones b u (u + v))) ^ (1 + ε)
      ≤ 2 ^ (u + ℓ)

theorem ones_eq_sum (b : ℕ → Bool) (i j : ℕ) :
    ones b i j = ∑ k ∈ Finset.Ico i j, (if b k then 1 else 0) := by
  unfold ones; rw [Finset.card_filter]

theorem ones_succ (b : ℕ → Bool) {i j : ℕ} (h : i ≤ j) :
    ones b i (j + 1) = ones b i j + (if b j then 1 else 0) := by
  rw [ones_eq_sum, ones_eq_sum, Finset.sum_Ico_succ_top h]

theorem ones_add (b : ℕ → Bool) {i j k : ℕ} (h1 : i ≤ j) (h2 : j ≤ k) :
    ones b i j + ones b j k = ones b i k := by
  rw [ones_eq_sum, ones_eq_sum, ones_eq_sum, Finset.sum_Ico_consecutive _ h1 h2]

theorem ones_self (b : ℕ → Bool) (i : ℕ) : ones b i i = 0 := by simp [ones]

/-- Non-vacuity anchor: the constant even itinerary stammers.

English proof: `u = N`, `v = 1`, no ones, so the left side is
`(2 ^ (N + 3)) ^ (1 + ε) = 2 ^ ((N + 3) (1 + ε))`; take `ℓ = ⌈(N + 3) (1 + ε)⌉₊`. -/
theorem stammers_const_false (ε : ℝ) (hε : 0 < ε) : Stammers (fun _ => false) ε := by
  intro N
  refine ⟨N, 1, ⌈((N : ℝ) + 3) * (1 + ε)⌉₊, by omega, by omega, fun _ _ _ => rfl, ?_⟩
  have h0 : ∀ i j, ones (fun _ => false) i j = 0 := by intro i j; simp [ones]
  simp only [h0, add_zero, pow_zero, mul_one]
  have : (2 : ℝ) * 2 ^ (N + 2 * 1) = (2 : ℝ) ^ ((N : ℝ) + 3) := by
    rw [show (N : ℝ) + 3 = ((N + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
  rw [this, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := Nat.le_ceil (((N : ℝ) + 3) * (1 + ε))
  push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]

/-- Affine form of `k` steps: `2 ^ k * o (i + k) = 3 ^ t * o i + c` with `t` the number of odd
steps in `[i, i + k)` and `0 ≤ c ≤ 2 ^ k * 3 ^ t / 2`-ish; the bound used is `c < 2 ^ k * 3 ^ t`.

English proof: induction on `k`.  An even step doubles the power of two and
keeps `(t, c)`; an odd step sends `(t, c)` to `(t + 1, 3 c + 2 ^ k)`, and
`3 c + 2 ^ k < 2 ^ (k + 1) * 3 ^ (t + 1)`. -/
theorem affine_form {R : Type*} [CommRing R] (o : ℕ → R) (b : ℕ → Bool)
    (horb : IsOrbit (3 : R) 1 o b) (i k : ℕ) :
    ∃ c : ℕ, c < 2 ^ k * 3 ^ ones b i (i + k) ∧
      (2 : R) ^ k * o (i + k) = 3 ^ ones b i (i + k) * o i + c := by
  induction k with
  | zero => exact ⟨0, by simp, by simp [ones_self]⟩
  | succ k ih =>
    obtain ⟨c, hc, he⟩ := ih
    have hs := horb (i + k)
    rw [← add_assoc, ones_succ b (by omega)]
    cases hb : b (i + k)
    · refine ⟨c, by simp; rw [pow_succ]; nlinarith, ?_⟩
      simp only [hb, Bool.false_eq_true, if_false, add_zero] at hs ⊢
      rw [pow_succ, mul_assoc, hs]; linear_combination he
    · refine ⟨3 * c + 2 ^ k, ?_, ?_⟩
      · simp only [if_true, pow_succ]
        have : 0 < 3 ^ ones b i (i + k) := by positivity
        nlinarith
      · simp only [hb, if_true] at hs ⊢
        rw [pow_succ, mul_assoc, hs, pow_succ]; push_cast; linear_combination 3 * he

theorem orbit_diff (o o' : ℕ → ℤ_[2]) (b b' : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (horb' : IsOrbit (3 : ℤ_[2]) 1 o' b') (n : ℕ)
    (hb : ∀ k < n, b k = b' k) :
    (2 : ℤ_[2]) ^ n * (o n - o' n) = 3 ^ ones b 0 n * (o 0 - o' 0) := by
  induction n with
  | zero => simp [ones_self]
  | succ n ih =>
    have e := horb n; have e' := horb' n
    rw [← hb n (by omega)] at e'
    have ih := ih (fun k hk => hb k (by omega))
    rw [ones_succ b (by omega), pow_succ]
    cases hbn : b n <;> simp only [hbn, Bool.false_eq_true, if_false, if_true, add_zero,
      pow_succ] at e e' ⊢
    · linear_combination (2:ℤ_[2]) ^ n * (e - e') + ih
    · linear_combination (2:ℤ_[2]) ^ n * (e - e') + 3 * ih

theorem norm_three_pow (t : ℕ) : ‖(3 : ℤ_[2]) ^ t‖ = 1 := by
  rw [norm_pow]
  have h : ‖((3 : ℤ) : ℤ_[2])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    rw [PadicInt.norm_int_lt_one_iff_dvd] at h; norm_num at h
  simp only [Int.cast_ofNat] at h; simp [h]

/-- **The conjugacy is an isometry (one direction).**  Two 2-adic orbits with the same itinerary
for `n` steps start within `2⁻ⁿ`.

English proof: by `affine_form` for both, with the same `t` and the same `c`
(the constant depends only on the itinerary; prove the two-orbit statement by the same induction
rather than through the existential), `2 ^ n * (o n - o' n) = 3 ^ t * (o 0 - o' 0)`.  Norms:
`‖3 ^ t‖ = 1` and `‖o n - o' n‖ ≤ 1`, so `‖o 0 - o' 0‖ ≤ ‖(2 : ℤ_[2]) ^ n‖ = 2⁻ⁿ`. -/
theorem norm_sub_le_of_itinerary_eq (o o' : ℕ → ℤ_[2]) (b b' : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (horb' : IsOrbit (3 : ℤ_[2]) 1 o' b') (n : ℕ)
    (hb : ∀ k < n, b k = b' k) : ‖o 0 - o' 0‖ ≤ (2 : ℝ)⁻¹ ^ n := by
  have h := congrArg norm (orbit_diff o o' b b' horb horb' n hb)
  rw [norm_mul, norm_mul, norm_three_pow, one_mul] at h
  rw [← h]
  have h2 : ‖(2 : ℤ_[2]) ^ n‖ = (2 : ℝ)⁻¹ ^ n := by
    have := PadicInt.norm_p_pow (p := 2) n; simp at this ⊢; rw [this]
  rw [h2]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem real_bound {ε a m1 m2 e p3 A B M Q : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a) (ha : a ≤ A)
    (hm2 : 0 ≤ m2) (hB : m2 ≤ B) (he0 : 0 ≤ e) (he : e ≤ Q⁻¹) (hp0 : 0 ≤ p3) (hp : p3 ≤ 1)
    (hAB : A * B ≤ M) (hmax1 : 1 ≤ max m1 m2) (hmaxM : max m1 m2 ≤ M) (hQ : M ^ (1 + ε) ≤ Q) :
    a * (m2 * e * p3) ≤ (max m1 m2) ^ (-ε) := by
  have hM : 0 < M := by linarith
  have hMe : 0 < M ^ ε := Real.rpow_pos_of_pos hM _
  have hQ0 : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hM _) hQ
  rw [Real.rpow_add hM, Real.rpow_one] at hQ
  have hA : 0 ≤ A := ha0.trans ha
  have hB0 : 0 ≤ B := hm2.trans hB
  calc a * (m2 * e * p3) ≤ A * (B * Q⁻¹ * 1) := by gcongr
    _ ≤ M * Q⁻¹ := by rw [mul_one, ← mul_assoc]; gcongr
    _ ≤ M * (M * M ^ ε)⁻¹ := by gcongr
    _ = M ^ (-ε) := by rw [Real.rpow_neg hM.le]; field_simp
    _ ≤ (max m1 m2) ^ (-ε) := Real.rpow_le_rpow_of_nonpos (by linarith) hmaxM (by linarith)

theorem padicNorm_pow (p : ℕ) [Fact p.Prime] (q : ℚ) (n : ℕ) : padicNorm p (q ^ n) = padicNorm p q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

theorem norm_int_eq_one_of_odd {Y : ℤ} (h : Odd Y) : ‖(Y : ℤ_[2])‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h' => ?_)
  rw [PadicInt.norm_int_lt_one_iff_dvd] at h'
  exact (Int.not_even_iff_odd.2 h) (even_iff_two_dvd.2 (by exact_mod_cast h'))

theorem stammer_step (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (ε : ℝ) (hε : 0 < ε) (u v ℓ : ℕ) (hv : 0 < v)
    (hper : ∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k)
    (hineq : ((2 : ℝ) * 2 ^ (u + 2 * v) * 3 ^ (ones b 0 (u + v) + ones b u (u + v))) ^ (1 + ε)
      ≤ 2 ^ (u + ℓ)) :
    ∃ Y₁ Y₂ : ℤ, Y₁ ≠ 0 ∧ Odd Y₁ ∧ v ≤ ℓ ∧
      ‖o 0 * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) ∧
      |(Y₁ : ℝ)| * (padicNorm 2 Y₁ : ℝ) * (padicNorm 3 Y₁ : ℝ) *
          (|(Y₂ : ℝ)| * ‖o 0 * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2])‖ * (padicNorm 3 Y₂ : ℝ))
        ≤ (max |(Y₁ : ℝ)| |(Y₂ : ℝ)|) ^ (-ε) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set tU := ones b 0 u with htU
  set tV := ones b u (u + v) with htV
  have hsplit : ones b 0 (u + v) = tU + tV := (ones_add b (Nat.zero_le u) (by omega)).symm
  rw [hsplit] at hineq
  set M : ℝ := 2 * 2 ^ (u + 2 * v) * 3 ^ (tU + tV + tV) with hMdef
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ 2 ^ (u + 2 * v) := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ 3 ^ (tU + tV + tV) := one_le_pow₀ (by norm_num)
    rw [hMdef]; nlinarith
  -- v ≤ ℓ
  have hvl : v ≤ ℓ := by
    have h1 : M ≤ M ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one M]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have h2 : (2 : ℝ) ^ (u + 2 * v) < 2 ^ (u + ℓ) := by
      have : (1 : ℝ) ≤ 3 ^ (tU + tV + tV) := one_le_pow₀ (by norm_num)
      have : (0 : ℝ) < 2 ^ (u + 2 * v) := by positivity
      have : (2 : ℝ) * 2 ^ (u + 2 * v) ≤ M := by rw [hMdef]; nlinarith
      linarith
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    omega
  obtain ⟨cU, hcU, hU⟩ := affine_form o b horb 0 u
  obtain ⟨cV, hcV, hV⟩ := affine_form o b horb u v
  simp only [zero_add] at hU hcU
  rw [← htU] at hU hcU; rw [← htV] at hV hcV
  set D : ℤ := 2 ^ v - 3 ^ tV with hD
  have hDodd : Odd D := Even.sub_odd (Int.even_pow.2 ⟨even_two, hv.ne'⟩) (Odd.pow (by decide))
  have hY1 : Odd (3 ^ tU * D) := Odd.mul (Odd.pow (by decide)) hDodd
  refine ⟨3 ^ tU * D, 2 ^ u * cV - cU * D, fun h => by rw [h] at hY1; exact absurd hY1 (by decide),
    hY1, hvl, ?_⟩
  -- the approximation
  have hdiff : ‖o u - o (u + v)‖ ≤ (2 : ℝ)⁻¹ ^ (ℓ - v) := by
    have := norm_sub_le_of_itinerary_eq (fun k => o (u + k)) (fun k => o (u + v + k))
      (fun k => b (u + k)) (fun k => b (u + v + k))
      (fun k => by simpa [add_assoc] using horb (u + k))
      (fun k => by simpa [add_assoc] using horb (u + v + k)) (ℓ - v)
      (fun k hk => by
        have := hper (u + k) (by omega) (by omega)
        rw [← this]; congr 1; omega)
    simpa using this
  have hid : o 0 * ((3 ^ tU * D : ℤ) : ℤ_[2]) - ((2 ^ u * cV - cU * D : ℤ) : ℤ_[2])
      = 2 ^ u * 2 ^ v * (o u - o (u + v)) := by
    push_cast [hD]
    linear_combination (-(2 ^ v - 3 ^ tV : ℤ_[2])) * hU + 2 ^ u * hV
  have happrox : ‖o 0 * ((3 ^ tU * D : ℤ) : ℤ_[2]) - ((2 ^ u * cV - cU * D : ℤ) : ℤ_[2])‖
      ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) := by
    rw [hid, norm_mul, norm_mul]
    have h2 : ∀ n, ‖(2 : ℤ_[2]) ^ n‖ = (2 : ℝ)⁻¹ ^ n := by
      intro n; have := PadicInt.norm_p_pow (p := 2) n; simp at this ⊢; rw [this]
    rw [h2, h2, show u + ℓ = u + v + (ℓ - v) by omega, pow_add, pow_add]
    gcongr
  refine ⟨happrox, ?_⟩
  have hDR : ((D : ℤ) : ℝ) = 2 ^ v - 3 ^ tV := by rw [hD]; push_cast; ring
  have h2v : (1 : ℝ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
  have h3V : (1 : ℝ) ≤ 3 ^ tV := one_le_pow₀ (by norm_num)
  have h3U : (1 : ℝ) ≤ 3 ^ tU := one_le_pow₀ (by norm_num)
  have h2u : (1 : ℝ) ≤ 2 ^ u := one_le_pow₀ (by norm_num)
  have hDabs : |((D : ℤ) : ℝ)| ≤ 2 ^ v * 3 ^ tV := by
    rw [hDR, abs_le]; constructor <;> nlinarith
  have hcUR : (cU : ℝ) ≤ 2 ^ u * 3 ^ tU := by exact_mod_cast hcU.le
  have hcVR : (cV : ℝ) ≤ 2 ^ v * 3 ^ tV := by exact_mod_cast hcV.le
  have hp3 : padicNorm 3 (((3 ^ tU * D : ℤ)) : ℚ) ≤ (3 : ℚ)⁻¹ ^ tU := by
    have h3 := padicNorm.padicNorm_p_of_prime (p := 3)
    push_cast at h3 ⊢
    rw [padicNorm.mul, padicNorm_pow, h3]
    exact mul_le_of_le_one_right (by positivity) (padicNorm.of_int D)
  have hp3R : (padicNorm 3 (((3 ^ tU * D : ℤ)) : ℚ) : ℝ) ≤ (3 : ℝ)⁻¹ ^ tU := by
    have := (Rat.cast_le (K := ℝ)).2 hp3; rw [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] at this
    exact this
  have pn : ∀ (p : ℕ) (q : ℚ), (0 : ℝ) ≤ (padicNorm p q : ℝ) := fun p q => by
    exact_mod_cast padicNorm.nonneg q
  have hp2R : (padicNorm 2 (((3 ^ tU * D : ℤ)) : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast padicNorm.of_int _
  have hY1R : |(((3 ^ tU * D : ℤ)) : ℝ)| = 3 ^ tU * |((D : ℤ) : ℝ)| := by
    push_cast; rw [abs_mul, abs_of_pos (by positivity)]
  have hY2R : |(((2 ^ u * cV - cU * D : ℤ)) : ℝ)| ≤ 2 * 2 ^ (u + v) * 3 ^ (tU + tV) := by
    have : (((2 ^ u * cV - cU * D : ℤ)) : ℝ) = 2 ^ u * cV - cU * ((D : ℤ) : ℝ) := by push_cast; ring
    rw [this]
    have hc0 : (0 : ℝ) ≤ cU := Nat.cast_nonneg _
    have hc1 : (0 : ℝ) ≤ cV := Nat.cast_nonneg _
    calc |2 ^ u * (cV : ℝ) - cU * ((D : ℤ) : ℝ)| ≤ |2 ^ u * (cV : ℝ)| + |cU * ((D : ℤ) : ℝ)| :=
          abs_sub _ _
      _ = 2 ^ u * cV + cU * |((D : ℤ) : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ u),
            abs_of_nonneg hc1, abs_of_nonneg hc0]
      _ ≤ 2 ^ u * (2 ^ v * 3 ^ tV) + (2 ^ u * 3 ^ tU) * (2 ^ v * 3 ^ tV) := by
          gcongr
      _ ≤ 2 * 2 ^ (u + v) * 3 ^ (tU + tV) := by
          rw [pow_add, pow_add]; nlinarith [mul_pos (mul_pos (by positivity : (0:ℝ) < 2 ^ u)
            (by positivity : (0:ℝ) < 2 ^ v)) (by positivity : (0:ℝ) < 3 ^ tV)]
  have hMeq : 2 ^ v * 3 ^ tV * (2 * 2 ^ (u + v) * 3 ^ (tU + tV)) = M := by rw [hMdef]; ring
  have hA1 : (1 : ℝ) ≤ 2 ^ v * 3 ^ tV := by nlinarith
  have hB0 : (0 : ℝ) ≤ 2 * 2 ^ (u + v) * 3 ^ (tU + tV) := by positivity
  apply real_bound hε (mul_nonneg (mul_nonneg (abs_nonneg _) (pn _ _)) (pn _ _)) (A := 2 ^ v * 3 ^ tV) ?_ (abs_nonneg _) hY2R (norm_nonneg _)
    (Q := 2 ^ (u + ℓ)) (by rw [← inv_pow]; exact happrox) (pn _ _)
    (by exact_mod_cast padicNorm.of_int _) hMeq.le ?_ ?_ hineq
  · rw [hY1R]
    calc 3 ^ tU * |((D : ℤ) : ℝ)| * (padicNorm 2 (((3 ^ tU * D : ℤ)) : ℚ) : ℝ) *
          (padicNorm 3 (((3 ^ tU * D : ℤ)) : ℚ) : ℝ)
        ≤ 3 ^ tU * |((D : ℤ) : ℝ)| * 1 * (3 : ℝ)⁻¹ ^ tU := by gcongr; exact pn _ _
      _ = |((D : ℤ) : ℝ)| := by rw [inv_pow]; field_simp
      _ ≤ _ := hDabs
  · have : (1 : ℝ) ≤ |(((3 ^ tU * D : ℤ)) : ℝ)| := by
      have h : (3 ^ tU * D : ℤ) ≠ 0 := fun h => by rw [h] at hY1; exact absurd hY1 (by decide)
      exact_mod_cast Int.one_le_abs h
    exact this.trans (le_max_left _ _)
  · apply max_le
    · rw [hY1R]
      calc 3 ^ tU * |((D : ℤ) : ℝ)| ≤ 3 ^ tU * (2 ^ v * 3 ^ tV) := by gcongr
        _ ≤ M := by
          have e : M = 3 ^ tU * (2 ^ v * 3 ^ tV) * (2 * 2 ^ u * 2 ^ v * 3 ^ tV) := by
            rw [hMdef]; ring
          rw [e]; apply le_mul_of_one_le_right (by positivity)
          have : (1:ℝ) ≤ 2 ^ u * 2 ^ v := one_le_mul_of_one_le_of_one_le h2u h2v
          nlinarith
    · calc _ ≤ _ := hY2R
        _ ≤ M := by rw [← hMeq]; exact le_mul_of_one_le_left hB0 hA1

/-- **Stammering criterion for `3x + 1` expansions (Ridout strength).**  If the parity sequence
of an algebraic 2-adic integer stammers, the point is rational.

English proof.  Fix `ε`, get `R` from `RidoutTwoThree` for `x = o 0`.  For a
stammering triple `(u, v, ℓ)` put `t_U = ones b 0 u`, `t_V = ones b u (u + v)`,
`D = 2 ^ v - 3 ^ t_V` (odd, nonzero), and from `affine_form` at `(0, u)` and `(u, v)`:
`2 ^ u * o u = 3 ^ t_U * x + c_U`, `2 ^ v * o (u + v) = 3 ^ t_V * o u + c_V`.
The shifted orbits `k ↦ o (u + k)` and `k ↦ o (u + v + k)` have equal itineraries for `ℓ - v`
steps, so `‖o u - o (u + v)‖ ≤ 2 ^ (-(ℓ - v))` (`norm_sub_le_of_itinerary_eq`), hence
`‖D * o u - c_V‖ = ‖2 ^ v * (o u - o (u + v))‖ ≤ 2 ^ (-ℓ)`.
Let `Y₁ = 3 ^ t_U * D`, `Y₂ = 2 ^ u * c_V - c_U * D`.  Then
`x * Y₁ - Y₂ = 2 ^ u * (D * o u - c_V)`, so `‖x * Y₁ - Y₂‖ ≤ 2 ^ (-(u + ℓ))`.
Sizes, with `M = 2 * 2 ^ (u + 2 v) * 3 ^ (t_U + 2 t_V)`:
`|Y₁| * |Y₁|₂ * |Y₁|₃ ≤ |D| ≤ 2 ^ v * 3 ^ t_V`, `|Y₂| ≤ 2 * 2 ^ (u + v) * 3 ^ (t_U + t_V)`,
`|Y₂|₃ ≤ 1`, and `max |Y₁| |Y₂| ≤ M`.  So the Ridout product is at most
`M * 2 ^ (-(u + ℓ)) ≤ M ^ (-ε) ≤ (max |Y₁| |Y₂|) ^ (-ε)`, and `Y₂ / Y₁ ∈ R`.
Also `ℓ ≥ v` (the inequality forces `2 ^ (u + ℓ) > 2 ^ (u + 2 v)`), so `u + ℓ ≥ N`.
Since `Y₁` is odd, `‖x - Y₂ / Y₁‖ ≤ 2 ^ (-N)` in `ℚ_[2]`.  If `x` were different from every
element of the finite set `R`, the minimum distance would be positive, contradicting large `N`.
So `x` equals some `ρ ∈ R` in `ℚ_[2]`; clear the denominator. -/
theorem rational_of_stammers (hR : RidoutTwoThree) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) (ε : ℝ) (hε : 0 < ε)
    (hst : Stammers b ε) : ∃ D c : ℤ, D ≠ 0 ∧ (D : ℤ_[2]) * o 0 = (c : ℤ_[2]) := by
  obtain ⟨R, hRR⟩ := hR (o 0) halg ε hε
  set x : ℚ_[2] := (o 0 : ℚ_[2])
  have hclaim : ∀ N : ℕ, ∃ ρ ∈ R, ‖x - (ρ : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ N := by
    intro N
    obtain ⟨u, v, ℓ, hN, hv, hper, hineq⟩ := hst N
    obtain ⟨Y₁, Y₂, h0, hodd, hvl, happ, hprod⟩ := stammer_step o b horb ε hε u v ℓ hv hper hineq
    refine ⟨(Y₂ : ℚ) / Y₁, hRR Y₁ Y₂ h0 hprod, ?_⟩
    have hY : (Y₁ : ℚ_[2]) ≠ 0 := by exact_mod_cast h0
    have hn1 : ‖(Y₁ : ℚ_[2])‖ = 1 := by
      have := norm_int_eq_one_of_odd hodd; rwa [PadicInt.norm_def, PadicInt.coe_intCast] at this
    have heq : x - (((Y₂ : ℚ) / Y₁ : ℚ) : ℚ_[2]) =
        ((o 0 * (Y₁ : ℤ_[2]) - (Y₂ : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) / (Y₁ : ℚ_[2]) := by
      rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_intCast]
      push_cast; field_simp; simp only [x]; ring
    rw [heq, norm_div, hn1, div_one, ← PadicInt.norm_def]
    exact happ.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hx : ∃ ρ ∈ R, x = (ρ : ℚ_[2]) := by
    by_contra hne
    push_neg at hne
    obtain ⟨ρ0, hρ0, -⟩ := hclaim 0
    obtain ⟨ρm, hρm, hmin⟩ := R.exists_min_image (fun ρ => ‖x - (ρ : ℚ_[2])‖) ⟨ρ0, hρ0⟩
    have hpos : 0 < ‖x - (ρm : ℚ_[2])‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne ρm hρm))
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨ρ, hρ, hle⟩ := hclaim N
    exact absurd (lt_of_le_of_lt hle hN) (not_lt.2 (hmin ρ hρ))
  obtain ⟨ρ, -, hρ⟩ := hx
  refine ⟨ρ.den, ρ.num, by exact_mod_cast ρ.den_nz, ?_⟩
  apply Subtype.val_injective
  change (((ρ.den : ℤ) : ℤ_[2]) : ℚ_[2]) * x = (((ρ.num : ℤ) : ℤ_[2]) : ℚ_[2])
  rw [PadicInt.coe_intCast, PadicInt.coe_intCast, hρ]
  have hd : ((ρ.den : ℤ) : ℚ_[2]) ≠ 0 := by exact_mod_cast ρ.den_nz
  rw [Rat.cast_def]
  push_cast; field_simp

/-- **Corollary: the `3x + 1` expansion of `√17` does not stammer** (under Ridout).

English proof: `o 0` is algebraic (root of `X ^ 2 - 17`); by
`rational_of_stammers`, `D * o 0 = c` with `D ≠ 0`; squaring gives `17 * D ^ 2 = c ^ 2` in `ℤ`
(the cast `ℤ → ℤ_[2]` is injective), impossible since `17` is not a rational square. -/
theorem sqrt17_not_stammers (hR : RidoutTwoThree) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (h17 : o 0 ^ 2 = 17) (ε : ℝ) (hε : 0 < ε) :
    ¬ Stammers b ε := by
  intro hst
  have halg : IsAlgebraic ℤ (o 0) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 17, Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, h17]; simp
  obtain ⟨D, c, hD, hc⟩ := rational_of_stammers hR o b horb halg ε hε hst
  have hsq : ((17 * D ^ 2 : ℤ) : ℤ_[2]) = ((c ^ 2 : ℤ) : ℤ_[2]) := by
    push_cast; rw [← hc, ← h17]; ring
  have hZ : 17 * D ^ 2 = c ^ 2 := Int.cast_injective hsq
  have hirr : Irrational (Real.sqrt 17) := by
    have := Nat.Prime.irrational_sqrt (p := 17) (by norm_num)
    simpa using this
  set r : ℚ := c / D
  have hr : ((r : ℝ)) ^ 2 = 17 := by
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    have hZ' : (17 : ℝ) * D ^ 2 = c ^ 2 := by exact_mod_cast hZ
    simp only [r]; push_cast
    field_simp
    linarith
  apply hirr
  refine ⟨|r|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hr]

/-- **The sharp criterion** (open node when written; now proved conditionally).  The threshold
with both parts of the denominator treated as `S`-units: period `v` on `[u, u + ℓ)` with
`(2 · 2^{u + v} · 3^{t_U + t_V})^{1 + ε} ≤ 2^{u + ℓ}` for arbitrarily long prefixes forces a
rational point.

Proved from the three-variable Subspace Theorem and Ridout's theorem as hypotheses:
`CollatzSubspace.sharpStammering_of_subspace : SubspaceTwoThree → RidoutTwoThree →
SharpStammering` (2026-12-05).  The sketch below is the proof that was formalized.

Paper sketch (superseded by the Lean proof): Schlickewei's Subspace Theorem for
`X = (3^{t_U} 2ᵛ, 3^{t_U + t_V}, P)` with forms `X₁, X₂, X₃` at `∞` and `3`, and
`X₁, X₂, x X₁ - x X₂ - X₃` at `2`; the product is at most `|P| · 2^{-(u + ℓ)}`.  Infinitely many
triples lie on one plane `a X₁ + b X₂ + c X₃ = 0`.  If `c ≠ 0`:
`‖(c x + a) 2ᵛ + (b - c x) 3^{t_V}‖₂ ≤ 2^{-(u + ℓ)}`, so either `v` is bounded and the fixed
left side vanishes (`x` rational), or `v → ∞` and `‖b - c x‖₂` is arbitrarily small (`x = b/c`).
If `c = 0`: `a 2ᵛ = -b 3^{t_V}` bounds `v`, and `rational_of_stammers`'s two-variable argument
applies with `D` bounded. -/
def SharpStammering : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b → IsAlgebraic ℤ (o 0) →
    ∀ ε : ℝ, 0 < ε →
      (∀ N : ℕ, ∃ u v ℓ : ℕ, N ≤ u + v ∧ 0 < v ∧
        (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧
        ((2 : ℝ) * 2 ^ (u + v) * 3 ^ ones b 0 (u + v)) ^ (1 + ε) ≤ 2 ^ (u + ℓ)) →
      ∃ D c : ℤ, D ≠ 0 ∧ (D : ℤ_[2]) * o 0 = (c : ℤ_[2])

end NormalNumbers.ConjugateDrift.CollatzStammer
