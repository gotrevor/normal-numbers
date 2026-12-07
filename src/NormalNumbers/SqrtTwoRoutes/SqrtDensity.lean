/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.Disjunctive

/-!
# Every binary word occurs in `√n` for a density-one set of integers `n`

Read `../../../MAZE.md` (row "Density-one square roots").

The argument is in fixed-`t` form; elementary square-root sampling is classical, and this
is not claimed as new mathematics.  The first `m` fractional bits of `√n` are the low `m` bits of
`c = Nat.sqrt (n 4^m)` (`digit_sqrt`).  Cut them into `t` aligned blocks of length `ℓ = |w|`
(`m = t ℓ`).  If `w` misses every aligned start, each block avoids the code of `w`, which leaves at
most `(2^ℓ - 1)^t` residues of `c` modulo `2^m` (`card_bad`).  Each value of `c` is taken by at
most `(2C + 1)/4^m + 2` integers `n` (`fiber_card`).

**POSITIVE (finite, effective)** (`miss_count`): for every binary word `w ≠ []` and all `t`, `X`,
the number of `n < X` such that `w` occurs at no aligned start `< t |w|` of `√n` is at most
`(C / 2^m + 1) (2^ℓ - 1)^t ((2C + 1) / 4^m + 2)`, `m = t ℓ`, `C = Nat.sqrt (X 4^m)`: about
`2 X (1 - 2^-ℓ)^t + O(√X 2^(ℓ t))`.

**POSITIVE (density one)** (`density_one`): for every binary word `w` and `ε > 0`, all but `ε X`
of the `n < X` have `w` somewhere in the binary expansion of `frac √n`, for all large `X`.  This
is a finite occurrence in each root; it says nothing about `√2`, and an exceptional set of density
zero may still contain any given `n`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SqrtDensity

open Finset NormalNumbers

/-! ## Bits -/

/-- Big-endian code of a binary word. -/
def code : List ℕ → ℕ
  | [] => 0
  | d :: w => d * 2 ^ w.length + code w

theorem code_lt (w : List ℕ) (hw : ∀ d ∈ w, d < 2) : code w < 2 ^ w.length := by
  induction w with
  | nil => simp [code]
  | cons d w ih =>
    have hd : d < 2 := hw d (by simp)
    have h := ih fun x hx => hw x (by simp [hx])
    simp only [code, List.length_cons, pow_succ]
    have : d * 2 ^ w.length ≤ 1 * 2 ^ w.length := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Bit `ℓ - 1 - j` of the code is letter `j`. -/
theorem code_bit (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (j : ℕ) (hj : j < w.length) :
    code w / 2 ^ (w.length - 1 - j) % 2 = w[j] := by
  induction w generalizing j with
  | nil => simp at hj
  | cons d w ih =>
    have hd : d < 2 := hw d (by simp)
    have hw' : ∀ x ∈ w, x < 2 := fun x hx => hw x (by simp [hx])
    have hlt := code_lt w hw'
    simp only [code, List.length_cons]
    rcases j with _ | j
    · simp only [List.getElem_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]
      rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt hd
    · simp only [List.length_cons] at hj
      simp only [List.getElem_cons_succ]
      set e := w.length - 1 - j
      have he : e + 1 ≤ w.length := by omega
      have h2 : d * 2 ^ w.length = (d * 2 * 2 ^ (w.length - (e + 1))) * 2 ^ e := by
        rw [mul_assoc d 2, mul_assoc, ← pow_succ', ← pow_add]; congr 2; omega
      rw [show w.length + 1 - 1 - (j + 1) = e by omega, h2, add_comm,
        Nat.add_mul_div_right _ _ (by positivity),
        show d * 2 * 2 ^ (w.length - (e + 1)) = 2 * (d * 2 ^ (w.length - (e + 1))) by ring,
        Nat.add_mul_mod_self_left]
      exact ih hw' j (by omega)

/-- Bit `e < ℓ` of `x` only sees `x mod 2^ℓ`. -/
theorem bit_mod (x e ℓ : ℕ) (he : e < ℓ) : x % 2 ^ ℓ / 2 ^ e % 2 = x / 2 ^ e % 2 := by
  have h : 2 ^ ℓ = 2 ^ e * 2 ^ (ℓ - e) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 2 (by omega)

/-- Block `i < t` of `c` only sees `c mod 2^(t ℓ)`. -/
theorem block_mod (c i t ℓ : ℕ) (hi : i < t) :
    c % 2 ^ (t * ℓ) / 2 ^ (i * ℓ) % 2 ^ ℓ = c / 2 ^ (i * ℓ) % 2 ^ ℓ := by
  have h : 2 ^ (t * ℓ) = 2 ^ (i * ℓ) * 2 ^ ((t - i) * ℓ) := by
    rw [← pow_add]; congr 1
    rw [← add_mul]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (by
    have : 1 ≤ t - i := by omega
    calc ℓ = 1 * ℓ := (one_mul ℓ).symm
      _ ≤ (t - i) * ℓ := Nat.mul_le_mul_right _ this)

/-! ## The digits of `√n` -/

theorem sqrt_div_pow (N e : ℕ) : Nat.sqrt (N * 4 ^ e) / 2 ^ e = Nat.sqrt N := by
  refine Nat.eq_sqrt.2 ?_
  set B := 2 ^ e
  have h4 : (4 : ℕ) ^ e = B * B := by rw [← mul_pow]; norm_num
  rw [h4]
  set c := Nat.sqrt (N * (B * B))
  have hc1 : c * c ≤ N * (B * B) := Nat.sqrt_le (N * (B * B))
  have hc2 : N * (B * B) < (c + 1) * (c + 1) := Nat.lt_succ_sqrt (N * (B * B))
  have hB : 0 < B := by positivity
  set s := c / B
  have hs1 : s * B ≤ c := Nat.div_mul_le_self c _
  have hs2 : c + 1 ≤ (s + 1) * B := by
    have := Nat.lt_div_mul_add (a := c) hB
    rw [add_mul, one_mul]; exact this
  constructor
  · have h : s * s * (B * B) ≤ N * (B * B) := by
      calc s * s * (B * B) = (s * B) * (s * B) := by ring
        _ ≤ c * c := Nat.mul_le_mul hs1 hs1
        _ ≤ N * (B * B) := hc1
    exact Nat.le_of_mul_le_mul_right h (by positivity)
  · have h : N * (B * B) < (s + 1) * (s + 1) * (B * B) := by
      calc N * (B * B) < (c + 1) * (c + 1) := hc2
        _ ≤ ((s + 1) * B) * ((s + 1) * B) := Nat.mul_le_mul hs2 hs2
        _ = (s + 1) * (s + 1) * (B * B) := by ring
    exact Nat.lt_of_mul_lt_mul_right h

theorem floor_sqrt_mul (n q : ℕ) :
    ⌊Real.sqrt n * 2 ^ q⌋ = (Nat.sqrt (n * 4 ^ q) : ℤ) := by
  have h : Real.sqrt n * 2 ^ q = Real.sqrt ((n * 4 ^ q : ℕ) : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by positivity), show (4 : ℝ) ^ q = (2 ^ q) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  rw [h, Real.floor_real_sqrt_eq_nat_sqrt]

/-- **Digit `q` of `frac √n` is bit `q + 1` from the top of `Nat.sqrt (n 4^(q+1))`.** -/
theorem digit_sqrt' (n q : ℕ) :
    digitOf 2 (Int.fract (Real.sqrt n)) q = Nat.sqrt (n * 4 ^ (q + 1)) % 2 := by
  unfold digitOf
  simp only [Nat.cast_ofNat]
  have hf : Int.fract (Real.sqrt n) * 2 ^ (q + 1)
      = Real.sqrt n * 2 ^ (q + 1) - ((2 * (⌊Real.sqrt n⌋ * 2 ^ q) : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  have h0 : 0 ≤ ⌊Int.fract (Real.sqrt n) * 2 ^ (q + 1)⌋ :=
    Int.floor_nonneg.2 (mul_nonneg (Int.fract_nonneg _) (by positivity))
  have hm : 0 ≤ ⌊Real.sqrt n⌋ * 2 ^ q :=
    mul_nonneg (Int.floor_nonneg.2 (Real.sqrt_nonneg _)) (by positivity)
  rw [hf, Int.floor_sub_intCast, floor_sqrt_mul] at h0 ⊢
  generalize ⌊Real.sqrt n⌋ * 2 ^ q = k at h0 hm ⊢
  omega

/-- **Digit `q < m` of `frac √n` is bit `m - 1 - q` of `c = Nat.sqrt (n 4^m)`.** -/
theorem digit_sqrt (n m q : ℕ) (hq : q < m) :
    digitOf 2 (Int.fract (Real.sqrt n)) q = Nat.sqrt (n * 4 ^ m) / 2 ^ (m - 1 - q) % 2 := by
  rw [digit_sqrt']
  have : n * 4 ^ m = n * 4 ^ (q + 1) * 4 ^ (m - 1 - q) := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [this, sqrt_div_pow]

/-- **Aligned blocks.**  If block `i` of `c = Nat.sqrt (n 4^m)` is the code of `w`, then `w` occurs
in `√n` at `m - (i+1) ℓ`. -/
theorem occurs_of_block (n m i : ℕ) (w : List ℕ) (hw : ∀ d ∈ w, d < 2)
    (hi : (i + 1) * w.length ≤ m)
    (h : Nat.sqrt (n * 4 ^ m) / 2 ^ (i * w.length) % 2 ^ w.length = code w) :
    OccursAt 2 (Real.sqrt n) w (m - (i + 1) * w.length) := by
  intro j hj
  set ℓ := w.length
  rw [digit_sqrt n m _ (by
    have : (i + 1) * ℓ = i * ℓ + ℓ := by ring
    omega)]
  have he : m - 1 - (m - (i + 1) * ℓ + j) = i * ℓ + (ℓ - 1 - j) := by
    have : (i + 1) * ℓ = i * ℓ + ℓ := by ring
    omega
  rw [he, pow_add, ← Nat.div_div_eq_div_mul, ← bit_mod _ _ ℓ (by omega), h]
  exact code_bit w hw j hj

/-! ## Counting -/

/-- Residues modulo `2^(t ℓ)` whose `t` aligned `ℓ`-bit blocks all avoid `k`. -/
def badSet (ℓ k t : ℕ) : Finset ℕ :=
  (range (2 ^ (t * ℓ))).filter fun a => ∀ i < t, a / 2 ^ (i * ℓ) % 2 ^ ℓ ≠ k

/-- **Avoidance count.**  At most `(2^ℓ - 1)^t` residues avoid `k < 2^ℓ` in every block. -/
theorem card_bad (ℓ k t : ℕ) (hk : k < 2 ^ ℓ) : (badSet ℓ k t).card ≤ (2 ^ ℓ - 1) ^ t := by
  induction t with
  | zero =>
    calc (badSet ℓ k 0).card ≤ (range (2 ^ (0 * ℓ))).card := card_le_card (filter_subset _ _)
      _ = (2 ^ ℓ - 1) ^ 0 := by simp
  | succ t ih =>
    have hsub : badSet ℓ k (t + 1) ⊆ (((range (2 ^ ℓ)).erase k) ×ˢ badSet ℓ k t).image
        fun p => p.1 + 2 ^ ℓ * p.2 := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      have ha1 := mem_range.1 ha1
      refine mem_image.2 ⟨(a % 2 ^ ℓ, a / 2 ^ ℓ), mem_product.2 ⟨?_, ?_⟩, Nat.mod_add_div a _⟩
      · refine mem_erase.2 ⟨?_, mem_range.2 (Nat.mod_lt _ (by positivity))⟩
        have := ha2 0 (by omega)
        simpa using this
      · refine mem_filter.2 ⟨mem_range.2 ?_, fun i hi => ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          rw [show t * ℓ + ℓ = (t + 1) * ℓ by ring]; exact ha1
        · have := ha2 (i + 1) (by omega)
          rw [Nat.div_div_eq_div_mul, ← pow_add, show ℓ + i * ℓ = (i + 1) * ℓ by ring]
          exact this
    calc (badSet ℓ k (t + 1)).card
        ≤ ((((range (2 ^ ℓ)).erase k) ×ˢ badSet ℓ k t).image fun p => p.1 + 2 ^ ℓ * p.2).card :=
          card_le_card hsub
      _ ≤ (((range (2 ^ ℓ)).erase k) ×ˢ badSet ℓ k t).card := card_image_le
      _ = (2 ^ ℓ - 1) * (badSet ℓ k t).card := by
          rw [card_product, card_erase_of_mem (mem_range.2 hk), card_range]
      _ ≤ (2 ^ ℓ - 1) * (2 ^ ℓ - 1) ^ t := Nat.mul_le_mul_left _ ih
      _ = (2 ^ ℓ - 1) ^ (t + 1) := by rw [pow_succ']

/-- Integers `c ≤ C` whose low `t ℓ` bits avoid `k` blockwise. -/
def cvals (ℓ k t C : ℕ) : Finset ℕ :=
  (range (C + 1)).filter fun c => ∀ i < t, c / 2 ^ (i * ℓ) % 2 ^ ℓ ≠ k

theorem card_cvals (ℓ k t C : ℕ) (hk : k < 2 ^ ℓ) :
    (cvals ℓ k t C).card ≤ (C / 2 ^ (t * ℓ) + 1) * (2 ^ ℓ - 1) ^ t := by
  set B := 2 ^ (t * ℓ)
  have hB : 0 < B := by positivity
  calc (cvals ℓ k t C).card ≤ (range (C / B + 1) ×ˢ badSet ℓ k t).card := by
        refine card_le_card_of_injOn (fun c => (c / B, c % B)) (fun c hc => ?_) ?_
        · obtain ⟨hc1, hc2⟩ := mem_filter.1 (mem_coe.1 hc)
          refine mem_coe.2 (mem_product.2 ⟨mem_range.2 ?_, mem_filter.2 ⟨?_, fun i hi => ?_⟩⟩)
          · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.1 (mem_range.1 hc1)))
          · exact mem_range.2 (Nat.mod_lt _ hB)
          · simp only
            rw [block_mod c i t ℓ hi]; exact hc2 i hi
        · intro c _ c' _ h
          simp only [Prod.mk.injEq] at h
          rw [← Nat.div_add_mod c B, ← Nat.div_add_mod c' B, h.1, h.2]
    _ = (C / B + 1) * (badSet ℓ k t).card := by rw [card_product, card_range]
    _ ≤ (C / B + 1) * (2 ^ ℓ - 1) ^ t := Nat.mul_le_mul_left _ (card_bad ℓ k t hk)

theorem div_add_le (a b Q : ℕ) (hQ : 0 < Q) : (a + b) / Q ≤ a / Q + b / Q + 1 := by
  have h1 := Nat.lt_mul_div_succ a hQ
  have h2 := Nat.lt_mul_div_succ b hQ
  have : (a + b) / Q < a / Q + b / Q + 2 := by
    rw [Nat.div_lt_iff_lt_mul hQ]
    have e : (a / Q + b / Q + 2) * Q = Q * (a / Q + 1) + Q * (b / Q + 1) := by ring
    omega
  omega

/-- **Fibers.**  At most `(2c + 1)/Q + 2` integers `n` have `Nat.sqrt (n Q) = c`. -/
theorem fiber_card (S : Finset ℕ) (Q c : ℕ) (hQ : 0 < Q) :
    (S.filter fun n => Nat.sqrt (n * Q) = c).card ≤ (2 * c + 1) / Q + 2 := by
  have hsub : S.filter (fun n => Nat.sqrt (n * Q) = c) ⊆
      Icc (c * c / Q) ((c + 1) * (c + 1) / Q) := by
    intro n hn
    obtain ⟨-, hn⟩ := mem_filter.1 hn
    have h1 : c * c ≤ n * Q := hn ▸ Nat.sqrt_le (n * Q)
    have h2 : n * Q < (c + 1) * (c + 1) := hn ▸ Nat.lt_succ_sqrt (n * Q)
    refine mem_Icc.2 ⟨Nat.div_le_of_le_mul (by rw [mul_comm Q]; exact h1), ?_⟩
    exact (Nat.le_div_iff_mul_le hQ).2 h2.le
  have e : (c + 1) * (c + 1) = c * c + (2 * c + 1) := by ring
  have hc : (c + 1) * (c + 1) / Q ≤ c * c / Q + (2 * c + 1) / Q + 1 := by
    rw [e]; exact div_add_le _ _ _ hQ
  calc _ ≤ (Icc (c * c / Q) ((c + 1) * (c + 1) / Q)).card := card_le_card hsub
    _ = (c + 1) * (c + 1) / Q + 1 - c * c / Q := Nat.card_Icc _ _
    _ ≤ (2 * c + 1) / Q + 2 := Nat.sub_le_iff_le_add.2 (by linarith)

open Classical in
/-- **POSITIVE (finite, effective).**  The number of `n < X` such that the binary word `w` occurs
at no aligned start `m - (i+1)|w|`, `i < t`, of `frac √n` (`m = t |w|`) is at most
`(C / 2^m + 1) (2^|w| - 1)^t ((2C + 1)/4^m + 2)` with `C = Nat.sqrt (X 4^m)`. -/
theorem miss_count (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (t X : ℕ) :
    ((range X).filter fun n : ℕ => ∀ i < t,
        ¬ OccursAt 2 (Real.sqrt n) w (t * w.length - (i + 1) * w.length)).card
      ≤ (Nat.sqrt (X * 4 ^ (t * w.length)) / 2 ^ (t * w.length) + 1) * (2 ^ w.length - 1) ^ t *
        ((2 * Nat.sqrt (X * 4 ^ (t * w.length)) + 1) / 4 ^ (t * w.length) + 2) := by
  set ℓ := w.length
  set m := t * ℓ
  set C := Nat.sqrt (X * 4 ^ m)
  set Q := 4 ^ m
  have hQ : 0 < Q := by positivity
  set f := fun n => Nat.sqrt (n * Q)
  set M := (range X).filter fun n : ℕ => ∀ i < t, ¬ OccursAt 2 (Real.sqrt n) w (m - (i + 1) * ℓ)
  have himg : M.image f ⊆ cvals ℓ (code w) t C := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hc
    obtain ⟨hn1, hn2⟩ := mem_filter.1 hn
    refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.sqrt_le_sqrt
      (Nat.mul_le_mul_right _ (mem_range.1 hn1).le))), fun i hi hb => ?_⟩
    exact hn2 i hi (occurs_of_block n m i w hw (Nat.mul_le_mul_right _ hi) hb)
  have hfib : ∀ c ∈ M.image f, (M.filter fun n => f n = c).card ≤ (2 * C + 1) / Q + 2 := by
    intro c hc
    have hcC : c ≤ C := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 (himg hc)).1)
    exact le_trans (fiber_card M Q c hQ)
      (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2)
  calc M.card ≤ ((2 * C + 1) / Q + 2) * (M.image f).card := card_le_mul_card_image M _ hfib
    _ ≤ ((2 * C + 1) / Q + 2) * (cvals ℓ (code w) t C).card :=
        Nat.mul_le_mul_left _ (card_le_card himg)
    _ ≤ ((2 * C + 1) / Q + 2) * ((C / 2 ^ m + 1) * (2 ^ ℓ - 1) ^ t) :=
        Nat.mul_le_mul_left _ (card_cvals ℓ (code w) t C (code_lt w hw))
    _ = _ := by ring

/-! ## Density one -/

/-- The real arithmetic of the density step. -/
theorem dens_arith (s X R D qt ε : ℝ) (hs1 : 1 ≤ s) (hsX : s * s ≤ X) (hR0 : 0 ≤ R)
    (hRD : R ≤ D) (hD : 0 < D) (hqt : R / D = qt) (hq : qt ≤ ε / 16) (hK : 8 * D ≤ ε * s) :
    (s + 1) * R * (2 * (s + 1) / D + 2) ≤ ε * X := by
  have hqt0 : 0 ≤ qt := hqt ▸ div_nonneg hR0 hD.le
  have e : (s + 1) * R * (2 * (s + 1) / D + 2) = 2 * ((s + 1) * (s + 1)) * (R / D)
      + 2 * (s + 1) * R := by field_simp
  rw [e, hqt]
  have h1 : (s + 1) * (s + 1) ≤ 4 * X := by nlinarith
  have h2 : 2 * ((s + 1) * (s + 1)) * qt ≤ 8 * X * (ε / 16) := by
    have := mul_le_mul_of_nonneg_right h1 hqt0
    have h3 : 4 * X * qt ≤ 4 * X * (ε / 16) :=
      mul_le_mul_of_nonneg_left hq (by nlinarith)
    nlinarith
  have h4 : 2 * (s + 1) * R ≤ 4 * s * D := by
    have : 2 * (s + 1) ≤ 4 * s := by linarith
    calc 2 * (s + 1) * R ≤ 4 * s * R := mul_le_mul_of_nonneg_right this hR0
      _ ≤ 4 * s * D := mul_le_mul_of_nonneg_left hRD (by linarith)
  have h5 : 4 * s * D ≤ ε * X / 2 := by
    have := mul_le_mul_of_nonneg_left hK (show 0 ≤ s / 2 by linarith)
    have h6 : ε * (s * s) ≤ ε * X := by
      have hε : 0 ≤ ε := by
        by_contra h; push Not at h
        have : ε * s < 0 := mul_neg_of_neg_of_pos h (by linarith)
        linarith
      exact mul_le_mul_of_nonneg_left hsX hε
    nlinarith
  linarith

open Classical in
/-- **POSITIVE (density one).**  For every binary word `w` and every `ε > 0` there is `X₀` such
that for every `X ≥ X₀`, at most `ε X` of the integers `n < X` have `w` nowhere in the binary
expansion of `frac √n` (squares included).  A finite occurrence per root; nothing about `√2`. -/
theorem density_one (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (((range X).filter fun n : ℕ => ∀ p, ¬ OccursAt 2 (Real.sqrt n) w p).card : ℝ) ≤ ε * X := by
  set ℓ := w.length
  set q : ℝ := ((2 ^ ℓ - 1 : ℕ) : ℝ) / 2 ^ ℓ
  have h2l : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [div_lt_one (by positivity)]
    have : ((2 ^ ℓ - 1 : ℕ) : ℝ) = (2 : ℝ) ^ ℓ - 1 := by push_cast [Nat.cast_sub h2l]; ring
    rw [this]; linarith
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 16 by positivity) hq1
  set m := t * ℓ
  set D : ℝ := 2 ^ m
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (8 * D / ε)
  set K := max 1 K₁
  refine ⟨K * K, fun X hX => ?_⟩
  set s := Nat.sqrt X
  have hsK : K ≤ s := Nat.le_sqrt.2 hX
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hsK
  have hsX : s * s ≤ X := Nat.sqrt_le X
  set C := Nat.sqrt (X * 4 ^ m)
  have hCs : C / 2 ^ m = s := sqrt_div_pow X m
  have hC : 2 * C + 1 ≤ 2 * (s + 1) * 2 ^ m := by
    have := Nat.lt_div_mul_add (a := C) (show 0 < 2 ^ m by positivity)
    rw [hCs] at this
    have e : 2 * (s + 1) * 2 ^ m = 2 * (s * 2 ^ m + 2 ^ m) := by ring
    omega
  -- the exceptional set sits inside the aligned miss set
  have hsub : ((range X).filter fun n : ℕ => ∀ p, ¬ OccursAt 2 (Real.sqrt n) w p) ⊆
      ((range X).filter fun n : ℕ => ∀ i < t,
        ¬ OccursAt 2 (Real.sqrt n) w (t * w.length - (i + 1) * w.length)) :=
    fun n hn => mem_filter.2 ⟨(mem_filter.1 hn).1, fun i _ => (mem_filter.1 hn).2 _⟩
  have hcount := le_trans (card_le_card hsub) (miss_count w hw t X)
  rw [hCs] at hcount
  set R := (2 ^ ℓ - 1) ^ t
  -- cast to the reals
  have hcR : (((range X).filter fun n : ℕ => ∀ p, ¬ OccursAt 2 (Real.sqrt n) w p).card : ℝ)
      ≤ ((s : ℝ) + 1) * R * (((2 * C + 1) / 4 ^ m : ℕ) + 2) := by exact_mod_cast hcount
  have hdiv : (((2 * C + 1) / 4 ^ m : ℕ) : ℝ) ≤ 2 * ((s : ℝ) + 1) / D := by
    calc (((2 * C + 1) / 4 ^ m : ℕ) : ℝ) ≤ ((2 * C + 1 : ℕ) : ℝ) / ((4 ^ m : ℕ) : ℝ) :=
          Nat.cast_div_le
      _ ≤ ((2 * (s + 1) * 2 ^ m : ℕ) : ℝ) / ((4 ^ m : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity)
      _ = 2 * ((s : ℝ) + 1) / D := by
          simp only [D]; push_cast
          rw [show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
          field_simp
  have hR0 : (0 : ℝ) ≤ R := by positivity
  have hRD : (R : ℝ) ≤ D := by
    have : R ≤ 2 ^ m := by
      simp only [R, m]; rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.sub_le _ _) t
    simp only [D]; exact_mod_cast this
  have hDpos : (0 : ℝ) < D := by positivity
  have hqt : (R : ℝ) / D = q ^ t := by
    simp only [R, D, q, m]; push_cast
    rw [div_pow, mul_comm t ℓ, pow_mul]
  have hKs : 8 * D ≤ ε * s := by
    have h1 : (K₁ : ℝ) ≤ s := by exact_mod_cast le_trans (le_max_right _ _) hsK
    rw [div_lt_iff₀ hε] at hK₁
    nlinarith
  have hmain := dens_arith s X R D (q ^ t) ε (by exact_mod_cast hs1) (by exact_mod_cast hsX) hR0
    hRD hDpos hqt ht.le hKs
  calc _ ≤ ((s : ℝ) + 1) * R * (((2 * C + 1) / 4 ^ m : ℕ) + 2) := hcR
    _ ≤ ((s : ℝ) + 1) * R * (2 * ((s : ℝ) + 1) / D + 2) := by
        have : (0 : ℝ) ≤ ((s : ℝ) + 1) * R := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ ≤ ε * X := hmain

/-! ## Effective exceptional sets -/

open Classical in
/-- **POSITIVE (effective, power saving).**  Once `2^(t|w|) ≥ 2 (Nat.sqrt X + 1)`, at most
`3 (Nat.sqrt X + 1) (2^|w| - 1)^t` integers `n < X` miss `w` at every aligned start `< t |w|`.
With `2^(t|w|) ≈ 2 √X` this is `O(X^((1 + log_b (b - 1))/2))`, `b = 2^|w|`. -/
theorem miss_count_eff (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (t X : ℕ)
    (ht : 2 * (Nat.sqrt X + 1) ≤ 2 ^ (t * w.length)) :
    ((range X).filter fun n : ℕ => ∀ i < t,
        ¬ OccursAt 2 (Real.sqrt n) w (t * w.length - (i + 1) * w.length)).card
      ≤ 3 * (Nat.sqrt X + 1) * (2 ^ w.length - 1) ^ t := by
  have h := miss_count w hw t X
  set m := t * w.length
  set C := Nat.sqrt (X * 4 ^ m)
  have hCs : C / 2 ^ m = Nat.sqrt X := sqrt_div_pow X m
  have hC : 2 * C + 1 ≤ 2 * (Nat.sqrt X + 1) * 2 ^ m := by
    have := Nat.lt_div_mul_add (a := C) (show 0 < 2 ^ m by positivity)
    rw [hCs] at this
    have e : 2 * (Nat.sqrt X + 1) * 2 ^ m = 2 * (Nat.sqrt X * 2 ^ m + 2 ^ m) := by ring
    omega
  have h4 : 2 * C + 1 ≤ 4 ^ m := by
    calc 2 * C + 1 ≤ 2 * (Nat.sqrt X + 1) * 2 ^ m := hC
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ ht
      _ = 4 ^ m := by rw [← mul_pow]; norm_num
  have h1 : (2 * C + 1) / 4 ^ m ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]; omega
  rw [hCs] at h
  calc _ ≤ _ := h
    _ ≤ (Nat.sqrt X + 1) * (2 ^ w.length - 1) ^ t * 3 := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * (Nat.sqrt X + 1) * (2 ^ w.length - 1) ^ t := by ring

open Classical in
/-- **POSITIVE (geometric cutoffs).**  For `X = 4^(|w| r)` (so `√X = b^r`, `b = 2^|w|`), at most
`3 (b^r + 1) (b - 1)^(r+2)` integers `n < X` miss `w` at every aligned start among the first
`(r + 2) |w|` bits of `frac √n`; the exceptional fraction is `O(((b - 1)/b)^r)`. -/
theorem miss_geometric (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (hl : 1 ≤ w.length) (r : ℕ) :
    ((range (4 ^ (w.length * r))).filter fun n : ℕ => ∀ i < r + 2,
        ¬ OccursAt 2 (Real.sqrt n) w ((r + 2) * w.length - (i + 1) * w.length)).card
      ≤ 3 * (2 ^ (w.length * r) + 1) * (2 ^ w.length - 1) ^ (r + 2) := by
  have hs : Nat.sqrt (4 ^ (w.length * r)) = 2 ^ (w.length * r) := by
    rw [show (4 : ℕ) ^ (w.length * r) = (2 ^ (w.length * r)) ^ 2 by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]]
    exact Nat.sqrt_eq' _
  have ht : 2 * (Nat.sqrt (4 ^ (w.length * r)) + 1) ≤ 2 ^ ((r + 2) * w.length) := by
    rw [hs]
    have h1 : 1 ≤ 2 ^ (w.length * r) := Nat.one_le_two_pow
    have h2 : 4 ≤ 2 ^ (2 * w.length) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ 2 * w.length))
    calc 2 * (2 ^ (w.length * r) + 1) ≤ 4 * 2 ^ (w.length * r) := by omega
      _ ≤ 2 ^ (2 * w.length) * 2 ^ (w.length * r) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ ((r + 2) * w.length) := by rw [← pow_add]; congr 1; ring
  have := miss_count_eff w hw (r + 2) (4 ^ (w.length * r)) ht
  rwa [hs] at this

end NormalNumbers.SqrtTwoRoutes.SqrtDensity
