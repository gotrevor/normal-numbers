/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.GoodBatch

/-!
# A bad position: rational structure and a doubling run (four-run design, piece 6)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

* `reduce`: any `1 ≤ q`, `j` give an odd `h`, a 2-power `2^v` with `2^v h ≤ q`, a `p` coprime
  to `h` and an integer `n` with `h 2^v x = p + h n + e`, `|e| ≤ |q x - j|` (reduce `j/q`, split
  off the 2-power).
* `norm_lower`: at `1/√2`, `|X/√2 - J| < 1/2` forces `|X/√2 - J| ≥ 1/(4X)` (quadratic norm).
* `NormLower σ`: the statement of `norm_lower` at a general phase denominator `σ`, the one
  arithmetic input of the four-run assembly; `normLower_sqrt2`.
* `run_phase` (any `σ`): if `P 2^u' / σ = (p + e)/h + n`, then at the refined denominator `P h`
  the single
  bit at raw position `u' + W + 1 + i` has normalized phase `z + 2^i r`, `r = 2^(W+1) e`.
* `run_end`: with `X = h P 2^u' ≤ 2^(8L + u')` and `|e| < 1/2`, the predetermined endpoint
  `T = 2u' + W + 8L + 3` has `2^(T - (u'+W+1)) |r| ≥ 1`.

**POSITIVE (kernel), elementary.**  Scope: one bad event in isolation; transport to the final
denominator and the schedule are the assembly's.
-/

namespace NormalNumbers.SqrtTwoRoutes.BadEvent

open Finset

/-- **Reduction of a near-rational multiple.** -/
theorem reduce (x : ℝ) (q : ℕ) (hq : 0 < q) (j : ℤ) :
    ∃ v h p : ℕ, ∃ n : ℤ, Odd h ∧ Nat.Coprime p h ∧ 2 ^ v * h ≤ q ∧
      |(h : ℝ) * (2 ^ v * x) - (p + h * n)| ≤ |q * x - j| := by
  set g : ℕ := Int.gcd j q
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hq.ne')
  have hgq : (g : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right j q
  have hgj : (g : ℤ) ∣ j := Int.gcd_dvd_left j q
  obtain ⟨q1, hq1⟩ := hgq
  obtain ⟨j1, hj1⟩ := hgj
  have hq1pos : 0 < q1 := by
    have : (0 : ℤ) < q := by exact_mod_cast hq
    rw [hq1] at this
    exact pos_of_mul_pos_right this (by exact_mod_cast hg.le)
  have hcop : Int.gcd j1 q1 = 1 := by
    have := Int.gcd_div_gcd_div_gcd (i := j) (j := q) (by exact_mod_cast hg)
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    have e1 : j / (Int.gcd j q : ℤ) = j1 := Int.ediv_eq_of_eq_mul_right hg0 hj1
    have e2 : (q : ℤ) / (Int.gcd j q : ℤ) = q1 := Int.ediv_eq_of_eq_mul_right hg0 hq1
    rwa [e1, e2] at this
  lift q1 to ℕ using hq1pos.le
  have hq1ne : q1 ≠ 0 := by exact_mod_cast hq1pos.ne'
  obtain ⟨v, h, hodd, hvh⟩ := Nat.exists_eq_two_pow_mul_odd hq1ne
  have hh0 : 0 < h := hodd.pos
  -- coprimality with the odd part
  have hcop' : IsCoprime j1 (h : ℤ) := by
    have : IsCoprime j1 ((2 ^ v : ℕ) * h : ℕ) := by
      rw [← hvh]; exact Int.isCoprime_iff_gcd_eq_one.mpr hcop
    push_cast at this
    exact this.of_mul_right_right
  set p : ℕ := (j1 % h).toNat
  have hp : (p : ℤ) = j1 % h := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hh0.ne'))
  have hpc : Nat.Coprime p h := by
    have h1 : Int.gcd j1 h = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop'
    have h2 : Int.gcd (j1 % h) h = 1 := by rw [Int.gcd_emod]; exact h1
    rw [← hp] at h2
    exact_mod_cast h2
  refine ⟨v, h, p, j1 / h, hodd, hpc, ?_, ?_⟩
  · have : (q : ℤ) = g * (2 ^ v * h : ℕ) := by rw [hq1, hvh]
    have hq' : q = g * (2 ^ v * h) := by exact_mod_cast this
    rw [hq']; exact Nat.le_mul_of_pos_left _ hg
  · have hdec : j1 = p + h * (j1 / h) := by rw [hp]; exact (Int.emod_add_mul_ediv j1 h).symm
    have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have key : (q : ℝ) * x - j = g * ((h : ℝ) * (2 ^ v * x) - (p + h * ((j1 / h : ℤ) : ℝ))) := by
      have hqr : (q : ℝ) = g * (2 ^ v * h) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hq1; push_cast at this; rw [this, hvh]; push_cast
        ring
      have hjr : (j : ℝ) = g * (p + h * ((j1 / h : ℤ) : ℝ)) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hj1
        have h2 := congrArg (fun z : ℤ => (z : ℝ)) hdec
        push_cast at this h2; rw [this, h2]
      rw [hqr, hjr]; ring
    rw [key, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < g)]
    have := abs_nonneg ((h : ℝ) * (2 ^ v * x) - (p + h * ((j1 / h : ℤ) : ℝ)))
    nlinarith

/-- **Quadratic norm at `1/√2`.** -/
theorem norm_lower (X : ℕ) (hX : 0 < X) (J : ℤ) (h : |(X : ℝ) / √2 - J| < 1 / 2) :
    1 / (4 * X) ≤ |(X : ℝ) / √2 - J| := by
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hspos : 0 < √2 := by positivity
  have hslo : 4 / 3 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  set y : ℝ := (X : ℝ) / √2 with hy
  have hy2 : y * √2 = X := by rw [hy]; field_simp
  have hyhi : y < 3 / 4 * X := by nlinarith
  set r : ℝ := y - J
  have hJlo : y - 1 / 2 < J := by have := (abs_lt.mp h).2; linarith
  have hJhi : (J : ℝ) < y + 1 / 2 := by have := (abs_lt.mp h).1; linarith
  have hnorm : (((X : ℤ) ^ 2 - 2 * J ^ 2 : ℤ) : ℝ) = 2 * r * (y + J) := by
    have h' : y * y = (X : ℝ) ^ 2 / 2 := by
      have : y * y * (√2 * √2) = X ^ 2 := by rw [← hy2]; ring
      rw [hs2] at this; linarith
    push_cast; simp only [r]; linear_combination (-2) * h'
  have hsum_pos : 0 < y + J := by nlinarith
  have hsum_le : y + J ≤ 2 * X := by linarith
  have hN : (X : ℤ) ^ 2 - 2 * J ^ 2 ≠ 0 := by
    intro h0
    have hirr : Irrational ((X : ℝ) / √2) := by
      have := (irrational_sqrt_two.inv).natCast_mul (m := X) hX.ne'
      rwa [div_eq_mul_inv]
    have : (X : ℝ) ^ 2 = 2 * J ^ 2 := by exact_mod_cast (by linarith : (X : ℤ) ^ 2 = 2 * J ^ 2)
    have hr0 : r = 0 ∨ y + J = 0 := by
      have := hnorm; rw [h0] at this; simp at this
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hr0 with h1 | h1
    · exact hirr.ne_int J (by simp only [r] at h1; rw [← hy]; linarith)
    · linarith
  have h1 : (1 : ℝ) ≤ |(((X : ℤ) ^ 2 - 2 * J ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN
  rw [hnorm, abs_mul, abs_mul, abs_of_pos hsum_pos] at h1
  have : |(2 : ℝ)| = 2 := by norm_num
  rw [this] at h1
  have hX4 : (0 : ℝ) < 4 * X := by positivity
  rw [div_le_iff₀ hX4]
  nlinarith [abs_nonneg r]

/-- **The quadratic-norm hypothesis at phase denominator `σ`**: every near-integer `X / σ` is
at distance at least `1/(4X)` from the integer.  `normLower_sqrt2` is the `1/√2` instance. -/
def NormLower (σ : ℝ) : Prop :=
  ∀ X : ℕ, 0 < X → ∀ J : ℤ, |(X : ℝ) / σ - J| < 1 / 2 → 1 / (4 * X) ≤ |(X : ℝ) / σ - J|

theorem normLower_sqrt2 : NormLower √2 := fun X hX J h => norm_lower X hX J h

/-- **The run at the refined denominator** (any phase denominator `σ`). -/
theorem run_phase {σ : ℝ} {P h p u' W : ℕ} {e : ℝ} (n : ℤ)
    (hrat : (P : ℝ) * (2 ^ u' / σ) = (p + e) / h + n) (hh : 0 < h) (i : ℕ) :
    ∃ z : ℤ, ((P * h : ℕ) : ℝ) * (2 ^ (u' + W + 1 + i) / σ) = z + 2 ^ i * (2 ^ (W + 1) * e) := by
  refine ⟨(p + h * n) * 2 ^ (W + 1 + i), ?_⟩
  have hhr : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have : ((P * h : ℕ) : ℝ) * (2 ^ (u' + W + 1 + i) / σ) =
      h * ((P : ℝ) * (2 ^ u' / σ)) * 2 ^ (W + 1 + i) := by
    push_cast; rw [show u' + W + 1 + i = u' + (W + 1 + i) by ring, pow_add]; ring
  rw [this, hrat]
  push_cast
  field_simp
  ring

/-- **The predetermined endpoint is past the end of the run.** -/
theorem run_end {X u' W L : ℕ} (hX : 0 < X) (hXb : X ≤ 2 ^ (8 * L + u')) {e : ℝ}
    (he : 1 / (4 * X) ≤ |e|) :
    1 ≤ 2 ^ (2 * u' + W + 8 * L + 3 - (u' + W + 1)) * |2 ^ (W + 1) * e| := by
  have hT : 2 * u' + W + 8 * L + 3 - (u' + W + 1) = u' + 8 * L + 2 := by omega
  rw [hT, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (W + 1))]
  have hXr : (X : ℝ) ≤ 2 ^ (8 * L + u') := by exact_mod_cast hXb
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : (1 : ℝ) ≤ 4 * X * |e| := by
    rw [div_le_iff₀ (by positivity)] at he; linarith
  have h2 : (4 : ℝ) * X ≤ 2 ^ (u' + 8 * L + 2) := by
    rw [show u' + 8 * L + 2 = 8 * L + u' + 2 by ring, pow_add]; nlinarith
  have h3 : (1 : ℝ) ≤ 2 ^ (W + 1) := one_le_pow₀ (by norm_num)
  have he0 := abs_nonneg e
  have h4 : (1 : ℝ) ≤ 2 ^ (u' + 8 * L + 2) * |e| :=
    le_trans h1 (mul_le_mul_of_nonneg_right h2 he0)
  have h5 : |e| ≤ 2 ^ (W + 1) * |e| := le_mul_of_one_le_left he0 h3
  calc (1 : ℝ) ≤ 2 ^ (u' + 8 * L + 2) * |e| := h4
    _ ≤ 2 ^ (u' + 8 * L + 2) * (2 ^ (W + 1) * |e|) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)

/-- **The general norm hypothesis** at phase denominator `σ`: near-integers `X / σ` are at
distance at least `2^-a X^-b` (`b = 1`, `a = 2` is `NormLower`; `b = 2` covers e.g. `e`). -/
def NormLowerAB (σ : ℝ) (a b : ℕ) : Prop :=
  ∀ X : ℕ, 0 < X → ∀ J : ℤ, |(X : ℝ) / σ - J| < 1 / 2 →
    1 / (2 ^ a * (X : ℝ) ^ b) ≤ |(X : ℝ) / σ - J|

theorem normLowerAB_of_normLower {σ : ℝ} (h : NormLower σ) : NormLowerAB σ 2 1 :=
  fun X hX J hJ => by
    have := h X hX J hJ; norm_num at this ⊢; exact this

/-- **The predetermined endpoint under `NormLowerAB`**: `T = (b+1) u' + W + 8 b L + a + 1`. -/
theorem run_end_ab {X u' W L a b : ℕ} (hX : 0 < X) (hXb : X ≤ 2 ^ (8 * L + u')) {e : ℝ}
    (he : 1 / (2 ^ a * (X : ℝ) ^ b) ≤ |e|) :
    1 ≤ 2 ^ ((b + 1) * u' + W + 8 * b * L + a + 1 - (u' + W + 1)) * |2 ^ (W + 1) * e| := by
  have hT : (b + 1) * u' + W + 8 * b * L + a + 1 - (u' + W + 1) = b * (8 * L + u') + a := by
    rw [show (b + 1) * u' + W + 8 * b * L + a + 1 = (u' + W + 1) + (b * (8 * L + u') + a) by ring,
      Nat.add_sub_cancel_left]
  rw [hT, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (W + 1))]
  have hXr : (X : ℝ) ≤ 2 ^ (8 * L + u') := by exact_mod_cast hXb
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : (1 : ℝ) ≤ 2 ^ a * (X : ℝ) ^ b * |e| := by
    rw [div_le_iff₀ (by positivity)] at he; linarith
  have h2 : (2 : ℝ) ^ a * (X : ℝ) ^ b ≤ 2 ^ (b * (8 * L + u') + a) := by
    rw [pow_add, pow_mul', mul_comm ((2 : ℝ) ^ a)]
    gcongr
  have he0 := abs_nonneg e
  have h3 : (1 : ℝ) ≤ 2 ^ (W + 1) := one_le_pow₀ (by norm_num)
  calc (1 : ℝ) ≤ 2 ^ a * (X : ℝ) ^ b * |e| := h1
    _ ≤ 2 ^ (b * (8 * L + u') + a) * |e| := mul_le_mul_of_nonneg_right h2 he0
    _ ≤ 2 ^ (b * (8 * L + u') + a) * (2 ^ (W + 1) * |e|) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he0 h3) (by positivity)

/-- **The scale-dependent norm hypothesis**: for `X ≤ 2^N`, near-integers `X / σ` are at
distance at least `2^-(g N)`.  `normLowerG_of_AB`: `NormLowerAB σ a b` gives `g N = a + b N`. -/
def NormLowerG (σ : ℝ) (g : ℕ → ℕ) : Prop :=
  ∀ N X : ℕ, 0 < X → X ≤ 2 ^ N → ∀ J : ℤ, |(X : ℝ) / σ - J| < 1 / 2 →
    1 / 2 ^ (g N) ≤ |(X : ℝ) / σ - J|

theorem normLowerG_of_AB {σ : ℝ} {a b : ℕ} (h : NormLowerAB σ a b) :
    NormLowerG σ (fun N => a + b * N) := by
  intro N X hX hXN J hJ
  refine le_trans ?_ (h X hX J hJ)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  apply one_div_le_one_div_of_le (by positivity)
  have hXr : (X : ℝ) ≤ 2 ^ N := by exact_mod_cast hXN
  rw [pow_add, pow_mul']
  gcongr

theorem normLowerG_two {σ : ℝ} (h : NormLower σ) : NormLowerG σ (fun N => 2 + N) := by
  simpa using normLowerG_of_AB (normLowerAB_of_normLower h)

theorem NormLowerG.mono {σ : ℝ} {g g' : ℕ → ℕ} (h : NormLowerG σ g) (hg : ∀ N, g N ≤ g' N) :
    NormLowerG σ g' := fun N X hX hXN J hJ =>
  le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hg N)))
    (h N X hX hXN J hJ)

/-- **The predetermined endpoint under `NormLowerG`**: `T = u' + W + g (8L + u') + 1`. -/
theorem run_end_g {u' W L : ℕ} {g : ℕ → ℕ} {e : ℝ} (he : 1 / 2 ^ (g (8 * L + u')) ≤ |e|) :
    1 ≤ 2 ^ (u' + W + g (8 * L + u') + 1 - (u' + W + 1)) * |2 ^ (W + 1) * e| := by
  rw [show u' + W + g (8 * L + u') + 1 - (u' + W + 1) = g (8 * L + u') by omega, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (W + 1))]
  have h1 : (1 : ℝ) ≤ 2 ^ (g (8 * L + u')) * |e| := by
    rw [div_le_iff₀ (by positivity)] at he; linarith
  have h3 : (1 : ℝ) ≤ 2 ^ (W + 1) := one_le_pow₀ (by norm_num)
  have he0 := abs_nonneg e
  calc (1 : ℝ) ≤ 2 ^ (g (8 * L + u')) * |e| := h1
    _ ≤ 2 ^ (g (8 * L + u')) * (2 ^ (W + 1) * |e|) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he0 h3) (by positivity)

end NormalNumbers.SqrtTwoRoutes.BadEvent
