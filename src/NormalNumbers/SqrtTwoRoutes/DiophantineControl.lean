/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveBitEscape
import NormalNumbers.SqrtTwoRoutes.PairWindow

/-!
# Diophantine strength of the five-bit escape controls

Read `docs/sqrt-two-routes/windowed-blocks.md` ("Diophantine controls").

`FiveBitEscape.escape_00011` builds an irrational `x = (959 + t)/3360` whose four multiples
`x, 3x, 5x, 7x` never show `00011`.  Its block sequence puts `U' = blkBA` at the powers of two and
`U = blkAB` elsewhere.  That sequence has a run `U^(2^k − 1)` right after block `2^k`, a
period-13 stretch as long as the prefix.  A known theorem already separates `√2` from such an `x`:

* `xLac_not_algebraic`: under the literature hypothesis `PairWindow.RidoutDyadic` (Ridout's p-adic
  Roth theorem for dyadic denominators), the formal control is transcendental.  The approximations
  `8191 t ≈ P / 2^u` have error about `2^(−2u)`.

So passing the formal control does not show that a mechanism uses more than Ridout.

* `escape_of_sel` and `avoid_of_blocks`: any selector `S` that is not eventually periodic
  (`Aperiodic`) gives an irrational avoider, and any block sequence of the two return blocks
  avoids the word (generalizes `escape_of_walks`).  `BadEscape.lean` uses this interface for a
  badly approximable control.

A cautionary non-example (prose only): `U'` at the perfect squares makes `t` a rational affine
function of `θ₃(1/8192)`, which is transcendental by Duverney, Nishioka, Nishioka and
Shiokawa (1996); it is not formalized here.  Short periodic runs are therefore not a certificate of Diophantine genericity.

Scope.  Kernel: the interface, and the conditional transcendence of the lacunary control.
Nothing here is about the actual `√2` streams.
-/

namespace NormalNumbers.SqrtTwoRoutes.DiophantineControl

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape

/-- A selector that is not eventually periodic, in the form the irrationality proof consumes. -/
def Aperiodic (S : ℕ → Prop) : Prop := ∀ j₀ q, 0 < q → ∃ j, j₀ ≤ j ∧ S j ∧ ¬ S (j + q)

open Classical in
/-- Block sequence: `U'` where `S` holds, `U` elsewhere. -/
noncomputable def sel (S : ℕ → Prop) (U U' k : ℕ) : ℕ := if S k then U' else U

theorem sel_cases (S : ℕ → Prop) (U U' k : ℕ) : sel S U U' k = U ∨ sel S U U' k = U' := by
  unfold sel; split_ifs <;> simp

theorem blk_eq_sel (U U' : ℕ) : blk U U' = sel IsPow2 U U' := rfl

theorem pow2_aperiodic : Aperiodic IsPow2 := fun j₀ q hq => pow2_not_periodic j₀ q hq

/-- **Irrationality for any aperiodic selector.** -/
theorem sel_irrational {S : ℕ → Prop} (hS : Aperiodic S) {U U' : ℕ} (hne : U ≠ U')
    (hU : U + 2 ≤ 2 ^ 13) (hU' : U' + 2 ≤ 2 ^ 13) : Irrational (blockReal 13 (sel S U U')) := by
  set B : ℕ → ℕ := sel S U U' with hBdef
  have hB : ∀ k, B k + 2 ≤ 2 ^ 13 := fun k => by
    rcases sel_cases S U U' k with h | h <;> rw [hBdef, h] <;> omega
  by_contra hx
  obtain ⟨n₀, q, hq, hper⟩ := digit_period_of_rational hx
  obtain ⟨j, hj', hj1, hj2⟩ := hS n₀ q hq
  have hblk : B (j + q) = B j := by
    apply word_eq_of_bits (p := 13) (by have := hB (j + q); omega) (by have := hB j; omega)
    intro r hr
    rw [← dg_blockReal (by norm_num) hB _ r hr, ← dg_blockReal (by norm_num) hB _ r hr]
    have := digit_period_iter hper 13 (13 * j + r - n₀)
    have hpj : n₀ ≤ 13 * j + r := by nlinarith
    rw [show 13 * j + r - n₀ + n₀ = 13 * j + r by omega,
      show 13 * j + r + q * 13 = 13 * (j + q) + r by ring] at this
    exact this
  simp only [hBdef, sel, if_pos hj1, if_neg hj2] at hblk
  exact hne hblk

/-- **Avoidance for any block sequence of return blocks.** -/
theorem avoid_of_blocks {j₀ : ℕ} (hj : j₀ < 3360) {B : ℕ → ℕ} (hB : ∀ k, B k + 2 ≤ 2 ^ 13)
    {b0 b1 b2 b3 b4 : ℕ}
    (hcB : ∀ k, walkOK j₀ (B k) (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true) :
    ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n,
      ¬ OccursAt 2 ((m : ℝ) * ((j₀ + blockReal 13 B) / 3360)) [b0, b1, b2, b3, b4] n := by
  set w := 16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4
  set t := blockReal 13 B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one (by norm_num) hB
  have hdig : ∀ k r, r < 13 → dg t (13 * k + r) = bitW (B k) r := by
    intro k r hr
    rw [dg_blockReal (by norm_num) hB k r hr]; rfl
  have hwalk : ∀ k, (∀ r, r ≤ 13 → path j₀ t (13 * k + r) = walk j₀ (B k) r) ∧
      path j₀ t (13 * k) = j₀ := by
    intro k
    induction k with
    | zero =>
      have h0 : path j₀ t 0 = j₀ := rfl
      refine ⟨fun r hr => ?_, h0⟩
      induction r with
      | zero => show path j₀ t (13 * 0 + 0) = j₀; simpa using h0
      | succ r ihr =>
        show stepC (path j₀ t (13 * 0 + r)) (dg t (13 * 0 + r)) = stepC (walk j₀ (B 0) r) _
        rw [ihr (by omega), hdig 0 r (by omega)]
    | succ k ih =>
      have hstart : path j₀ t (13 * (k + 1)) = j₀ := by
        have := ih.1 13 le_rfl
        rw [show 13 * k + 13 = 13 * (k + 1) by ring] at this
        rw [this]
        exact (walkOK_spec (hcB k)).1
      refine ⟨fun r hr => ?_, hstart⟩
      induction r with
      | zero => show path j₀ t (13 * (k + 1) + 0) = j₀; simpa using hstart
      | succ r ihr =>
        show stepC (path j₀ t (13 * (k + 1) + r)) (dg t (13 * (k + 1) + r))
          = stepC (walk j₀ (B (k + 1)) r) _
        rw [ihr (by omega), hdig (k + 1) r (by omega)]
  have hcode : ∀ n m, (m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) → code5 m (path j₀ t n) ≠ w := by
    intro n m hm
    have hn : n = 13 * (n / 13) + n % 13 := (Nat.div_add_mod n 13).symm
    rw [hn, (hwalk (n / 13)).1 (n % 13) (by omega)]
    exact (walkOK_spec (hcB (n / 13))).2 (n % 13) (Nat.mod_lt _ (by norm_num)) m (by
      rcases hm with rfl | rfl | rfl | rfl <;> simp)
  intro m hmM n hocc
  have hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by simpa using hmM
  have hv := value_of_occurs hocc
  rw [bits5_path hj ht0 ht1 n m hm] at hv
  exact hcode n m hm hv

/-- **Escape from two return blocks and any aperiodic selector.** -/
theorem escape_of_sel {S : ℕ → Prop} (hS : Aperiodic S) {j₀ U U' : ℕ} (hj : j₀ < 3360)
    (hne : U ≠ U') (hU : U + 2 ≤ 2 ^ 13) (hU' : U' + 2 ≤ 2 ^ 13) {b0 b1 b2 b3 b4 : ℕ}
    (cU : walkOK j₀ U (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true)
    (cU' : walkOK j₀ U' (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true) :
    Irrational ((j₀ + blockReal 13 (sel S U U')) / 3360) ∧
      ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n,
        ¬ OccursAt 2 ((m : ℝ) * ((j₀ + blockReal 13 (sel S U U')) / 3360))
          [b0, b1, b2, b3, b4] n := by
  refine ⟨?_, avoid_of_blocks hj (fun k => ?_) (fun k => ?_)⟩
  · have h1 : Irrational ((j₀ : ℝ) + blockReal 13 (sel S U U')) := by
      simpa [add_comm] using (sel_irrational hS hne hU hU').add_natCast j₀
    simpa using h1.div_natCast (m := 3360) (by norm_num)
  · rcases sel_cases S U U' k with h | h <;> rw [h] <;> omega
  · rcases sel_cases S U U' k with h | h <;> rw [h] <;> assumption

/-! ## The formal (lacunary) control is Ridout-transcendental -/

/-- The formal control of `escape_00011`: `U'` at the powers of two. -/
noncomputable def xLac : ℝ := (959 + blockReal 13 (blk blkAB blkBA)) / 3360

/-- Between `2^k` and `2^(k+1)` the lacunary selector reads `U`. -/
theorem blk_between {U U' k j : ℕ} (h1 : 2 ^ k < j) (h2 : j < 2 ^ (k + 1)) : blk U U' j = U := by
  unfold blk
  rw [if_neg]
  rintro ⟨l, rfl⟩
  have a := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1
  have b := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
  omega

/-- A block real whose first `M` blocks are `U` is within `8192^(−M)` of `U / 8191`. -/
theorem close_of_prefix {U : ℕ} (hU : U + 2 ≤ 2 ^ 13) :
    ∀ M (C : ℕ → ℕ), (∀ j, C j + 2 ≤ 2 ^ 13) → (∀ i, i < M → C i = U) →
      |blockReal 13 C - U / 8191| ≤ 1 / 8192 ^ M := by
  intro M
  induction M with
  | zero =>
    intro C hC _
    have h0 : 0 ≤ blockReal 13 C := blockReal_nonneg
    have h1 : blockReal 13 C < 1 := blockReal_lt_one (by norm_num) hC
    have hU' : (U : ℝ) + 2 ≤ 8192 := by exact_mod_cast hU
    rw [abs_le]; constructor
    · have : (U : ℝ) / 8191 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
      simp; linarith
    · have : (0 : ℝ) ≤ U / 8191 := by positivity
      simp; linarith
  | succ M ih =>
    intro C hC hpre
    have hs := blockReal_shift (B := C) (by norm_num) hC
    have h0 : C 0 = U := hpre 0 (by omega)
    have hrec := ih (fun j => C (j + 1)) (fun j => hC _) (fun i hi => hpre (i + 1) (by omega))
    rw [h0] at hs
    have hs' : (8192 : ℝ) * blockReal 13 C = U + blockReal 13 (fun j => C (j + 1)) := by
      rw [show (2 : ℝ) ^ 13 = 8192 by norm_num] at hs; exact hs
    have key : blockReal 13 C - U / 8191
        = (blockReal 13 (fun j => C (j + 1)) - U / 8191) / 8192 := by
      field_simp
      linarith
    rw [key, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8192), pow_succ]
    rw [div_le_iff₀ (by norm_num)]
    calc |blockReal 13 (fun j => C (j + 1)) - U / 8191| ≤ 1 / 8192 ^ M := hrec
      _ = 1 / (8192 ^ M * 8192) * 8192 := by field_simp

/-- **Under `RidoutDyadic`, the formal five-bit control is transcendental.**  So Ridout already
separates `√2` from it. -/
theorem xLac_not_algebraic (hR : PairWindow.RidoutDyadic) : ¬ IsAlgebraic ℚ xLac := by
  intro halg
  set B : ℕ → ℕ := blk blkAB blkBA with hBdef
  set t := blockReal 13 B with htdef
  have hB : ∀ k, B k + 2 ≤ 2 ^ 13 := fun k => by
    rcases blk_cases blkAB blkBA k with h | h <;> rw [hBdef, h] <;> decide
  have ht_irr : Irrational t := by
    rw [htdef, hBdef, blk_eq_sel]
    exact sel_irrational pow2_aperiodic (by decide) (by decide) (by decide)
  -- `y = 8191 t` is algebraic and irrational
  have ht_eq : t = 3360 * xLac - 959 := by unfold xLac; ring
  have halg_t : IsAlgebraic ℚ t := by
    rw [ht_eq]
    exact ((isAlgebraic_natCast (R := ℚ) 3360).mul halg).sub (isAlgebraic_natCast 959)
  have halg_y : IsAlgebraic ℚ ((8191 : ℝ) * t) := (isAlgebraic_natCast (R := ℚ) 8191).mul halg_t
  have hy_irr : Irrational ((8191 : ℝ) * t) := by
    simpa using ht_irr.natCast_mul (m := 8191) (by norm_num)
  obtain ⟨c, hc, hRc⟩ := hR _ halg_y hy_irr (1 / 13) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (8191 * 2 ^ 26 / c)
  -- the block window `[N, N + M)` with `N = 2^K + 1`, `M = 2^K - 1` is all `U`
  set N := 2 ^ K + 1 with hN
  set M := 2 ^ K - 1 with hM
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  obtain ⟨F, hF⟩ := blockReal_tail (p := 13) (B := B) (by norm_num) hB N
  have hclose := close_of_prefix (U := blkAB) (by decide) M (fun j => B (j + N))
    (fun j => hB _) (fun i hi => by
      show blk blkAB blkBA (i + N) = blkAB
      apply blk_between (k := K)
      · omega
      · rw [pow_succ]; omega)
  have hFr : (2 ^ 13 : ℝ) ^ N * t = F + blockReal 13 (fun j => B (j + N)) := hF
  set s := blockReal 13 (fun j => B (j + N))
  set P : ℤ := 8191 * F + blkAB
  have hpos : (0 : ℝ) < 8192 ^ N := by positivity
  have h2u : (2 : ℝ) ^ (13 * N) = 8192 ^ N := by rw [pow_mul]; norm_num
  have hdiff : (8191 : ℝ) * t - (P : ℝ) / 2 ^ (13 * N) = 8191 * (s - blkAB / 8191) / 8192 ^ N := by
    rw [h2u]
    have : (8192 : ℝ) ^ N * t = F + s := by rw [show (2 : ℝ) ^ 13 = 8192 by norm_num] at hFr; exact hFr
    field_simp
    simp only [P]; push_cast
    linear_combination 8191 * this
  have hup : |(8191 : ℝ) * t - (P : ℝ) / 2 ^ (13 * N)| ≤ 8191 / (8192 ^ M * 8192 ^ N) := by
    rw [hdiff, abs_div, abs_mul, abs_of_pos hpos, abs_of_pos (by norm_num : (0 : ℝ) < 8191)]
    rw [div_le_div_iff₀ hpos (by positivity)]
    have := mul_le_mul_of_nonneg_left hclose (by norm_num : (0 : ℝ) ≤ 8191)
    calc 8191 * |s - blkAB / 8191| * (8192 ^ M * 8192 ^ N)
        ≤ 8191 * (1 / 8192 ^ M) * (8192 ^ M * 8192 ^ N) := by gcongr
      _ = 8191 * 8192 ^ N := by field_simp
  have hlow := hRc P (13 * N)
  -- exponents: `(1 + 1/13) * 13 N = 14 N` and `8192^M 8192^N 2^26 = 2^(26 N)`
  have hexp : (2 : ℝ) ^ ((1 + 1 / 13 : ℝ) * ((13 * N : ℕ) : ℝ)) = 2 ^ (14 * N) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [hexp] at hlow
  have hMN : (8192 : ℝ) ^ M * 8192 ^ N * 2 ^ 26 = 2 ^ (26 * N) := by
    rw [show (8192 : ℝ) = 2 ^ 13 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have hchain := hlow.trans hup
  -- `c 2^(12 N) ≤ 8191 2^26`, impossible for large `N`
  have hbig : (K : ℝ) < 2 ^ (12 * N) := by
    have h1 : K < 2 ^ K := Nat.lt_two_pow_self
    have h2 : 2 ^ K ≤ 2 ^ (12 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1.trans_le h2
  have hcK : 8191 * 2 ^ 26 < c * 2 ^ (12 * N) := by
    have := (div_lt_iff₀ hc).1 (hK.trans hbig)
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hchain
  have e1 : (2 : ℝ) ^ (26 * N) = 2 ^ (12 * N) * 2 ^ (14 * N) := by rw [← pow_add]; congr 1; omega
  have h14 : (0 : ℝ) < 2 ^ (14 * N) := by positivity
  nlinarith [hMN, e1, hchain, hcK, h14]

end NormalNumbers.SqrtTwoRoutes.DiophantineControl
