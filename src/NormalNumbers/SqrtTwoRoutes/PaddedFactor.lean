/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveBitEscape

/-!
# Universal forcing by a finite multiplier family needs the word inside a multiplier

Read `docs/sqrt-two-routes/windowed-blocks.md` ("Scaling").

**`forcing_needs_factor`**: let `F` be a finite set of natural multipliers and `W` a word.
Suppose every irrational `x` has some `m ∈ F` such that `W` occurs at least once, anywhere, in
the binary digits of `m x`.  Then `W` is a window of the zero-padded binary expansion of some
`m ∈ F`: there is a top exponent `e₀` with `W[j] = bit (e₀ − j)` of `m`, where bits at negative
exponents count as `0`.

`multiplier_ge`: if `W` starts with `1` and also has a `1` at index `ℓ`, some `m ∈ F` has
`m ≥ 2^ℓ`.

Proof: the escape `x = blockReal p (blk 0 1)` has a single `1` at the end of each block whose
index is a power of two, and is irrational.  With `p ≥ |W| + bitlength(max F) + 2`,
multiplication by `m ∈ F` has no carries (`mul_blockReal` with `k = 0`).  Any window of length
`|W|` then meets at most one copy of `bin m`.

Scope: arbitrary irrationals and finite families of natural multipliers.  It says nothing about
what can be proved for a specific `x` such as `√2`.  The binary, singleton-target, occur-once
case of the `sorry`-backed `MahlerProductBlock.IsWordBlock.liouville_cover` is proved here
independently.
-/

namespace NormalNumbers.SqrtTwoRoutes.PaddedFactor

open NormalNumbers TriplePin PeriodicSound FiveBitEscape

/-- Bit of `m` at an integer exponent; negative exponents read `0`. -/
def bitZ (m : ℕ) (e : ℤ) : ℕ := if e < 0 then 0 else m / 2 ^ e.toNat % 2

theorem bitZ_nat (m e : ℕ) : bitZ m e = m / 2 ^ e % 2 := by
  unfold bitZ; simp

theorem bitZ_neg (m : ℕ) {e : ℤ} (he : e < 0) : bitZ m e = 0 := by
  unfold bitZ; simp [he]

open Classical in
theorem blockReal_blk_irrational {p U U' : ℕ} (hp : 1 ≤ p) (hne : U ≠ U')
    (hU : U + 2 ≤ 2 ^ p) (hU' : U' + 2 ≤ 2 ^ p) : Irrational (blockReal p (blk U U')) := by
  have hB : ∀ k, blk U U' k + 2 ≤ 2 ^ p := fun k => by
    rcases blk_cases U U' k with h | h <;> rw [h] <;> omega
  by_contra hx
  obtain ⟨n₀, q, hq, hper⟩ := digit_period_of_rational hx
  obtain ⟨j, hj', hj1, hj2⟩ := pow2_not_periodic n₀ q hq
  have hblk : blk U U' (j + q) = blk U U' j := by
    apply word_eq_of_bits (p := p) (by have := hB (j + q); omega) (by have := hB j; omega)
    intro r hr
    rw [← dg_blockReal hp hB _ r hr, ← dg_blockReal hp hB _ r hr]
    have := digit_period_iter hper p (p * j + r - n₀)
    have hpj : n₀ ≤ p * j + r := by nlinarith
    rw [show p * j + r - n₀ + n₀ = p * j + r by omega,
      show p * j + r + q * p = p * (j + q) + r by ring] at this
    exact this
  simp only [blk, if_pos hj1, if_neg hj2] at hblk
  exact hne hblk

/-- **Fixed-point core**: for the sparse avoider `x = blockReal p (blk 0 1)` with block width
`p = |W| + 2 + c` and a multiplier `m < 2^c`, every occurrence of `W` in `m x` is a window of the
zero-padded binary expansion of `m`. -/
theorem factor_of_occurs_blk {m c p : ℕ} (W : List ℕ) (hmc : m < 2 ^ c)
    (hpdef : p = W.length + 2 + c) {n : ℕ}
    (hocc : OccursAt 2 ((m : ℝ) * blockReal p (blk 0 1)) W n) :
    ∃ e₀ : ℤ, ∀ j (hj : j < W.length), W[j] = bitZ m (e₀ - j) := by
  set L := W.length
  have hp : 1 ≤ p := by omega
  have hpc : 4 * 2 ^ c ≤ 2 ^ p := by
    have : 2 ^ c ≤ 2 ^ (L + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 * 2 ^ c ≤ 4 * 2 ^ (L + c) := by omega
      _ = 2 ^ p := by rw [hpdef]; ring
  set B := blk 0 1 with hBdef
  -- multiplication without carries
  set C : ℕ → ℕ := fun j => m * B j with hCdef
  have hB01 : ∀ j, B j = 0 ∨ B j = 1 := fun j => blk_cases 0 1 j
  have hC : ∀ j, C j + 2 ≤ 2 ^ p := fun j => by
    rcases hB01 j with h | h <;> simp only [hCdef, h] <;> omega
  have hmul := mul_blockReal (B := B) hp hC m 0 (fun j => by
    simp only [hCdef, zero_mul, zero_add])
  rw [Nat.cast_zero, zero_add] at hmul
  have hG : ∀ q r, r < p → dg (blockReal p C) (p * q + r) = C q / 2 ^ (p - 1 - r) % 2 :=
    fun q r hr => dg_blockReal hp hC q r hr
  have hW : ∀ j (hj : j < L), W[j] = dg (blockReal p C) (n + j) := by
    intro j hj
    have := hocc j hj
    rw [hmul] at this
    exact this.symm
  -- high bits of `m` vanish
  have hhigh : ∀ e, c ≤ e → m / 2 ^ e % 2 = 0 := by
    intro e he
    have : m < 2 ^ e := lt_of_lt_of_le hmc (Nat.pow_le_pow_right (by norm_num) he)
    rw [Nat.div_eq_of_lt this]
  have hCbit : ∀ q e, c ≤ e → C q / 2 ^ e % 2 = 0 := by
    intro q e he
    rcases hB01 q with h | h <;> simp only [hCdef, h, mul_zero, mul_one, Nat.zero_div,
      Nat.zero_mod]
    exact hhigh e he
  by_cases hz : ∀ j (hj : j < L), W[j] = 0
  · refine ⟨-1, fun j hj => ?_⟩
    rw [hz j hj, bitZ_neg]; omega
  · push Not at hz
    obtain ⟨j1, hj1, hne⟩ := hz
    set i1 := n + j1
    set q1 := i1 / p
    set r1 := i1 % p
    have hr1 : r1 < p := Nat.mod_lt _ (by omega)
    set A := p * q1 with hA
    have hi1 : i1 = A + r1 := (Nat.div_add_mod i1 p).symm
    have hA1 : p * (q1 + 1) = A + p := by rw [hA]; ring
    have hv : C q1 / 2 ^ (p - 1 - r1) % 2 ≠ 0 := by
      rw [← hG q1 r1 hr1, ← hA, ← hi1, ← hW j1 hj1]; exact hne
    have hrc : p - 1 - r1 < c := by
      by_contra h; push Not at h; exact hv (hCbit q1 _ h)
    have hCq : C q1 = m := by
      rcases hB01 q1 with h | h
      · exfalso; apply hv; simp [hCdef, h]
      · simp [hCdef, h]
    refine ⟨((p - 1 - r1 : ℕ) : ℤ) + j1, fun j hj => ?_⟩
    rw [hW j hj]
    rcases Nat.lt_or_ge (n + j) (A + p) with hin | hout
    · -- same block `q1`
      have hlo : A ≤ n + j := by omega
      have e1 : n + j = p * q1 + (n + j - A) := by omega
      rw [e1, hG q1 _ (by omega), hCq]
      have e2 : ((p - 1 - r1 : ℕ) : ℤ) + j1 - j = ((p - 1 - (n + j - A) : ℕ) : ℤ) := by omega
      rw [e2, bitZ_nat]
    · -- next block `q1 + 1`: zero in both readings
      have hup : n + j < A + 2 * p := by omega
      have e1 : n + j = p * (q1 + 1) + (n + j - (A + p)) := by omega
      rw [e1, hG (q1 + 1) _ (by omega), hCbit _ _ (by omega), bitZ_neg]
      omega


/-- **Forcing needs the word inside a multiplier.** -/
theorem forcing_needs_factor (F : Finset ℕ) (W : List ℕ)
    (hforce : ∀ x : ℝ, Irrational x → ∃ m ∈ F, ∃ n, OccursAt 2 ((m : ℝ) * x) W n) :
    ∃ m ∈ F, ∃ e₀ : ℤ, ∀ j (hj : j < W.length), W[j] = bitZ m (e₀ - j) := by
  set L := W.length
  set K := F.sup id
  set c := Nat.log 2 K + 1
  have hKc : K < 2 ^ c := Nat.lt_pow_succ_log_self (by norm_num) K
  set p := L + 2 + c with hpdef
  have hp : 1 ≤ p := by omega
  have hpc : 4 * 2 ^ c ≤ 2 ^ p := by
    have : 2 ^ c ≤ 2 ^ (L + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 * 2 ^ c ≤ 4 * 2 ^ (L + c) := by omega
      _ = 2 ^ p := by rw [hpdef]; ring
  have h4 : 4 ≤ 2 ^ p := le_trans (by have := Nat.one_le_two_pow (n := c); omega) hpc
  have hirr : Irrational (blockReal p (blk 0 1)) :=
    blockReal_blk_irrational hp (by norm_num) (by omega) (by omega)
  obtain ⟨m, hmF, n, hocc⟩ := hforce _ hirr
  have hmK : m ≤ K := Finset.le_sup (f := id) hmF
  exact ⟨m, hmF, factor_of_occurs_blk W (lt_of_le_of_lt hmK hKc) hpdef hocc⟩

/-- **Size of a forcing multiplier.**  If `W` starts with `1` and has a `1` at index `ℓ`, some
member of the family is at least `2^ℓ`. -/
theorem multiplier_ge (F : Finset ℕ) (W : List ℕ)
    (hforce : ∀ x : ℝ, Irrational x → ∃ m ∈ F, ∃ n, OccursAt 2 ((m : ℝ) * x) W n)
    {ℓ : ℕ} (hℓ : ℓ < W.length) (h0 : W[0]'(by omega) = 1) (hl : W[ℓ] = 1) :
    ∃ m ∈ F, 2 ^ ℓ ≤ m := by
  obtain ⟨m, hmF, e₀, he⟩ := forcing_needs_factor F W hforce
  refine ⟨m, hmF, ?_⟩
  have a0 := he 0 (by omega)
  have al := he ℓ hℓ
  rw [h0] at a0
  rw [hl] at al
  have hnn : 0 ≤ e₀ - (ℓ : ℤ) := by
    by_contra h; push Not at h; rw [bitZ_neg m h] at al; omega
  obtain ⟨e, he'⟩ : ∃ e : ℕ, e₀ - (0 : ℕ) = (e : ℤ) := ⟨e₀.toNat, by omega⟩
  rw [he', bitZ_nat] at a0
  have hpos : 0 < m / 2 ^ e := by
    rcases Nat.eq_zero_or_pos (m / 2 ^ e) with h | h
    · rw [h] at a0; simp at a0
    · exact h
  have hm : 2 ^ e ≤ m := by
    have := (Nat.le_div_iff_mul_le (by positivity)).mp hpos; omega
  have hle : ℓ ≤ e := by omega
  exact le_trans (Nat.pow_le_pow_right (by norm_num) hle) hm

end NormalNumbers.SqrtTwoRoutes.PaddedFactor
