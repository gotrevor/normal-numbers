/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EffectiveWitness

/-!
# Ridout-sharpened escape blocks, uniform in the multiplier `h` and the core `P`

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").
`EscapeBlocks.escape_block` finds `‖h 4^j/(P√2)‖ ≥ 1/8` for some `j ∈ [a, 2a + C]`: a run of
small norms from `a` can last as long as `a` itself, because the quadratic floor `dn_lower` only
gives `‖h 4^a/(P√2)‖ ≥ 4^(-a)/(4P(h + P))`.  The blocks then double (`blk`), and the witness
height of `EffectiveWitness.witness_explicit` is `log₄ F < (B + m + 2L + 5) 2^(22m + 22L + 121)`.

The fix is Ridout's theorem in its **cofactor** form (Ridout 1957, Theorem and (7)), applied
once, to the single number `1/√2`:
`h 4^a/(P√2) - N = (q/P)(1/√2 - PN/q)` with `q = h·2^(2a)`, and `q` is a power of `2` times the
cofactor `q* = h`.  Ridout bounds `|1/√2 - p/q| ≥ c q^(-1-2ν)` for all such `q` with
`q* ≤ q^ν`, so `‖h 4^a/(P√2)‖ ≥ c/(P q^(2ν))`, with ONE constant for every `h` and `P`.

* `RidoutCofactorTwo` (literature `Prop`): the specialisation of Ridout's Theorem to one
  denominator prime `Q₁ = 2`, no numerator primes, `μ = 1`, `c = 1` (so `p* = p` and `q* = h`).
  Ridout states (7) for `p* ≠ 0`; allowing `p = 0` costs nothing (shrink the constant below
  `|y|`).
* `dn_run`: a run of norms below `1/8` multiplies the norm by `4` per step.
* `dn_floor_cofactor`: `c ≤ P q^(2ν) ‖h 4^a/(P√2)‖` whenever `h ≤ q^ν`.
* `escape_cofactor`: one `D = D(ν)` such that for all `P ≤ 4^f`, `h ≤ 4^e` and `a ≥ e/ν`, some
  `j ≤ a + ⌈2ν(a + e)⌉ + f + D` escapes.  Compare `escape_block`'s `j ≤ 2a + C`.
* `blkR`, `coef_bound_cof`: blocks `a_(i+1) = a_i + ⌈2ν(a_i + e)⌉ + f + D + 1`, and the Fourier
  product `≤ 2^(a_t - B) (15/16)^t` for every `h ≤ 4^e`, `P ≤ 4^f`, once `e ≤ ν B`.
* `blkR_growth`: `a_t + e + K ≤ (1 + 2ν)^t (B + e + K)`, `K = (f + D + 2)/(2ν)` (rate `1 + 2ν`,
  versus `blk`'s rate `2`).
* `witness_cof`, `witness_cof_explicit`: the `EffectiveWitness` conclusion with
  `log₄ F < (1 + 2ν)^(11(11 + 2m + 2L)) (B + e + (L + D + 2)/(2ν))`, `L = log₂ P + 1`,
  `e = m + 4 + L`, any `B ≥ e/ν`: BIT LENGTH `(2^m P)^(O(ν)) · O_ν(m + log P)`, uniform in `P`.
* `cofactor_needed` (control): without the cofactor restriction the uniform floor fails for
  every real `y`, by Dirichlet.

Scope.  `F` itself is still exponential in its bit length; `D(ν)` is ineffective; for the rough
primorial `P(t)` of `LongShell`, `log P ~ 4^t` enters the exponent, so this is NOT subexponential
in `m` at `t ~ m`.  Witness heights only: nothing here reaches an all-cut endpoint.

**Conditional on `RidoutCofactorTwo`** (Ridout 1957, a published theorem, entering as a
hypothesis `Prop`; its constant is ineffective).  `PairWindow.RidoutDyadic` is the `q* = 1`
case and cannot give uniformity in `h`: its constant depends on `y = h/(P√2)`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RidoutEscape

open Finset EscapeBlocks

/-- **Ridout's theorem, cofactor form, denominator prime `2`** (Ridout, *Rational approximations
to algebraic numbers*, Mathematika 4 (1957) 125-131, Theorem and (7), with `t = 1`, `Q₁ = 2`,
`s = 0`, `μ = 1`, `c = 1`).  A literature input, not proved here. -/
def RidoutCofactorTwo : Prop :=
  ∀ y : ℝ, IsAlgebraic ℚ y → Irrational y → ∀ ν κ : ℝ, 0 ≤ ν → ν ≤ 1 → 1 + ν < κ →
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (h u : ℕ), 0 < h → (h : ℝ) ≤ ((h * 2 ^ u : ℕ) : ℝ) ^ ν →
      c / ((h * 2 ^ u : ℕ) : ℝ) ^ κ ≤ |y - p / (h * 2 ^ u : ℕ)|

/-- A run of norms below `1/8` multiplies the norm by `4` per step. -/
theorem dn_run (x : ℝ) (k : ℕ) (hrun : ∀ i < k, dn (4 ^ i * x) < 1 / 8) :
    dn (4 ^ k * x) = 4 ^ k * dn x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := hrun k (by omega)
    rw [pow_succ, mul_comm ((4 : ℝ) ^ k) 4, mul_assoc, dn_mul_four _ hk,
      ih fun i hi => hrun i (by omega)]
    ring

theorem isAlgebraic_inv_sqrt_two : IsAlgebraic ℚ (√2)⁻¹ :=
  IsAlgebraic.inv (show IsAlgebraic ℚ (√2) from ⟨Polynomial.X ^ 2 - Polynomial.C 2,
    Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, by simp⟩)

/-- **Cofactor floor**: one constant `c` with `c ≤ P q^(2ν) ‖h 4^a/(P√2)‖`, `q = h 2^(2a)`,
for every `P, h ≥ 1` and `a` with `h ≤ q^ν`. -/
theorem dn_floor_cofactor (hR : RidoutCofactorTwo) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ P h a : ℕ, 0 < P → 0 < h →
      (h : ℝ) ≤ ((h * 2 ^ (2 * a) : ℕ) : ℝ) ^ ν →
      c ≤ P * ((h * 2 ^ (2 * a) : ℕ) : ℝ) ^ (2 * ν) * dn ((h * 4 ^ a : ℕ) / (P * √2)) := by
  obtain ⟨c, hc, hRc⟩ := hR _ isAlgebraic_inv_sqrt_two irrational_sqrt_two.inv ν (1 + 2 * ν)
    hν.le hν1 (by linarith)
  refine ⟨c, hc, fun P h a hP hh hcof => ?_⟩
  set q : ℕ := h * 2 ^ (2 * a) with hq
  have hq4 : (q : ℝ) = h * 4 ^ a := by
    rw [hq]; push_cast; rw [pow_mul]; norm_num
  have hqpos : (0 : ℝ) < q := by rw [hq4]; positivity
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  set θ : ℝ := ((h * 4 ^ a : ℕ) : ℝ) / (P * √2) with hθ
  set N : ℤ := round θ
  have h1 := hRc (P * N) h (2 * a) hh hcof
  have hs : (0 : ℝ) < √2 := by positivity
  have hid : θ - N = (q / P) * ((√2)⁻¹ - ((P * N : ℤ) : ℝ) / q) := by
    rw [hθ, hq4]; push_cast; field_simp
  have hdn : dn θ = (q / P) * |(√2)⁻¹ - ((P * N : ℤ) : ℝ) / q| := by
    unfold dn; rw [hid, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q / P)]
  have hsplit : (q : ℝ) ^ (1 + 2 * ν) = q * q ^ (2 * ν) := by
    rw [Real.rpow_add hqpos, Real.rpow_one]
  rw [hsplit] at h1
  have hq2 : (0 : ℝ) < (q : ℝ) ^ (2 * ν) := by positivity
  rw [hdn]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ P * q ^ (2 * ν) * (q / P))
  have he : P * (q : ℝ) ^ (2 * ν) * (q / P) * (c / (q * q ^ (2 * ν))) = c := by
    field_simp
  linarith

/-- **Ridout escape, uniform in `h` and `P`**: one `D = D(ν)` such that whenever `P ≤ 4^f`,
`h ≤ 4^e` and `e ≤ ν a`, some `j ∈ [a, a + ⌈2ν(a + e)⌉ + f + D]` has `‖h 4^j/(P√2)‖ ≥ 1/8`. -/
theorem escape_cofactor (hR : RidoutCofactorTwo) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ D : ℕ, ∀ P h a e f : ℕ, 0 < P → 0 < h → h ≤ 4 ^ e → P ≤ 4 ^ f → (e : ℝ) ≤ ν * a →
      ∃ j, a ≤ j ∧ j ≤ a + ⌈2 * ν * (a + e)⌉₊ + f + D ∧
        1 / 8 ≤ dn ((h * 4 ^ j : ℕ) / (P * √2)) := by
  obtain ⟨c, hc, hfl⟩ := dn_floor_cofactor hR hν hν1
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (1 / (8 * c)) (by norm_num : (1 : ℝ) < 4)
  have hD' : 1 < 8 * c * (4 : ℝ) ^ D := by
    rw [div_lt_iff₀ (by positivity)] at hD; linarith
  refine ⟨D, fun P h a e f hP hh he hf hea => ?_⟩
  by_contra hcon
  push Not at hcon
  set w : ℕ := ⌈2 * ν * (a + e)⌉₊ with hw
  set k : ℕ := w + f + D with hk
  set θ : ℝ := ((h * 4 ^ a : ℕ) : ℝ) / (P * √2) with hθ
  have hshift : ∀ i, ((h * 4 ^ (a + i) : ℕ) : ℝ) / (P * √2) = 4 ^ i * θ := fun i => by
    rw [hθ]; push_cast; rw [pow_add]; ring
  have hrun : ∀ i < k, dn (4 ^ i * θ) < 1 / 8 := fun i hi => by
    rw [← hshift]; exact hcon (a + i) (by omega) (by omega)
  have hend : dn (4 ^ k * θ) < 1 / 8 := by
    rw [← hshift]; exact hcon (a + k) (by omega) (by omega)
  rw [dn_run θ k hrun] at hend
  -- the cofactor condition `h ≤ q^ν`
  set q : ℕ := h * 2 ^ (2 * a) with hq
  have hq4 : (q : ℝ) = h * 4 ^ a := by
    rw [hq]; push_cast; rw [pow_mul]; norm_num
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h4a : (4 : ℝ) ^ a ≤ q := by rw [hq4]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) a]
  have hcof : (h : ℝ) ≤ (q : ℝ) ^ ν := by
    have e1 : (h : ℝ) ≤ (4 : ℝ) ^ ((e : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast he
    have e2 : (4 : ℝ) ^ ((e : ℕ) : ℝ) ≤ (4 : ℝ) ^ ((a : ℝ) * ν) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have e3 : (4 : ℝ) ^ ((a : ℝ) * ν) = ((4 : ℝ) ^ a) ^ ν := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have e4 : ((4 : ℝ) ^ a) ^ ν ≤ (q : ℝ) ^ ν :=
      Real.rpow_le_rpow (by positivity) h4a hν.le
    linarith
  have hfloor := hfl P h a hP hh hcof
  -- `q^(2ν) ≤ 4^w`
  have hqae : (q : ℝ) ≤ (4 : ℝ) ^ (a + e) := by
    rw [hq4, pow_add, mul_comm ((4 : ℝ) ^ a)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)
  have hqw : (q : ℝ) ^ (2 * ν) ≤ (4 : ℝ) ^ w := by
    have hq0 : (0 : ℝ) ≤ q := by positivity
    calc (q : ℝ) ^ (2 * ν) ≤ ((4 : ℝ) ^ (a + e)) ^ (2 * ν) :=
          Real.rpow_le_rpow hq0 hqae (by positivity)
      _ = (4 : ℝ) ^ ((((a + e : ℕ) : ℝ)) * (2 * ν)) := by
          rw [← Real.rpow_natCast 4 (a + e), ← Real.rpow_mul (by norm_num)]
      _ ≤ (4 : ℝ) ^ (w : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [hw]; push_cast
          calc ((a : ℝ) + e) * (2 * ν) = 2 * ν * (a + e) := by ring
            _ ≤ _ := Nat.le_ceil _
      _ = (4 : ℝ) ^ w := Real.rpow_natCast _ _
  have hPf : (P : ℝ) ≤ (4 : ℝ) ^ f := by exact_mod_cast hf
  have h4k : (4 : ℝ) ^ k = 4 ^ w * 4 ^ f * 4 ^ D := by rw [hk, pow_add, pow_add]
  have hdn0 : 0 ≤ dn θ := abs_nonneg _
  have hq2 : (0 : ℝ) ≤ (q : ℝ) ^ (2 * ν) := by positivity
  -- `c 4^k ≤ P q^(2ν) 4^k dn θ < P q^(2ν) / 8 ≤ 4^f 4^w / 8`
  have s1 : c * 4 ^ k ≤ P * (q : ℝ) ^ (2 * ν) * (4 ^ k * dn θ) := by
    have := mul_le_mul_of_nonneg_right hfloor (by positivity : (0 : ℝ) ≤ 4 ^ k)
    nlinarith
  have s2 : P * (q : ℝ) ^ (2 * ν) * (4 ^ k * dn θ) ≤ P * (q : ℝ) ^ (2 * ν) * (1 / 8) :=
    mul_le_mul_of_nonneg_left hend.le (by positivity)
  have s3 : P * (q : ℝ) ^ (2 * ν) ≤ 4 ^ f * 4 ^ w :=
    mul_le_mul hPf hqw hq2 (by positivity)
  rw [h4k] at s1
  have hwf : (0 : ℝ) < 4 ^ w * 4 ^ f := by positivity
  nlinarith

/-- One block width: `⌈2ν(a + e)⌉ + f + D`. -/
noncomputable def wR (ν : ℝ) (e f D a : ℕ) : ℕ := ⌈2 * ν * ((a : ℝ) + e)⌉₊ + f + D

/-- Ridout blocks: `a₀ = B`, `a_(i+1) = a_i + wR a_i + 1` (versus `blk`'s `2 a_i + C + 1`). -/
noncomputable def blkR (ν : ℝ) (e f D B : ℕ) : ℕ → ℕ
  | 0 => B
  | i + 1 => blkR ν e f D B i + wR ν e f D (blkR ν e f D B i) + 1

theorem blkR_mono (ν : ℝ) (e f D B i : ℕ) : blkR ν e f D B i ≤ blkR ν e f D B (i + 1) := by
  show _ ≤ blkR ν e f D B i + _ + 1; omega

theorem le_blkR (ν : ℝ) (e f D B i : ℕ) : B ≤ blkR ν e f D B i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (blkR_mono ν e f D B i)

/-- Any block `[a, b)` containing an escape carries a factor `15/16`. -/
theorem block_of_escape (P h a b : ℕ)
    (hj : ∃ j, a ≤ j ∧ j < b ∧ 1 / 8 ≤ dn ((h * 4 ^ j : ℕ) / (P * √2))) :
    ∏ j ∈ Ico a b, ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖ ≤ 2 ^ (b - a) * (15 / 16) := by
  obtain ⟨j, hj1, hj2, hesc⟩ := hj
  have hmem : j ∈ Ico a b := mem_Ico.2 ⟨hj1, hj2⟩
  rw [← mul_prod_erase _ _ hmem]
  have hcard : ((Ico a b).erase j).card = b - a - 1 := by
    rw [card_erase_of_mem hmem, Nat.card_Ico]
  have hrest : ∏ i ∈ (Ico a b).erase j, ‖1 + ee ((h * 4 ^ i : ℕ) / (P * √2))‖ ≤
      2 ^ (b - a - 1) := by
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_one_add_le_two _).trans
      (le_of_eq ?_)
    rw [prod_const, hcard]
  have hn : b - a = (b - a - 1) + 1 := by omega
  rw [hn, pow_succ]
  have h1 := one_add_bound _ hesc
  calc ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖ *
        ∏ i ∈ (Ico a b).erase j, ‖1 + ee ((h * 4 ^ i : ℕ) / (P * √2))‖
      ≤ 15 / 8 * 2 ^ (b - a - 1) :=
        mul_le_mul h1 hrest (prod_nonneg fun _ _ => norm_nonneg _) (by norm_num)
    _ = 2 ^ (b - a - 1) * 2 * (15 / 16) := by ring

/-- **Ridout Fourier product bound, uniform in `h ≤ 4^e` and `P ≤ 4^f`.** -/
theorem coef_bound_cof (hR : RidoutCofactorTwo) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ D : ℕ, ∀ P h B e f t : ℕ, 0 < P → 0 < h → h ≤ 4 ^ e → P ≤ 4 ^ f → (e : ℝ) ≤ ν * B →
      ‖∑ S ∈ (Ico B (blkR ν e f D B t)).powerset,
          ee (h * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
        2 ^ (Ico B (blkR ν e f D B t)).card * (15 / 16) ^ t := by
  obtain ⟨D, hD⟩ := escape_cofactor hR hν hν1
  refine ⟨D, fun P h B e f t hP hh he hf heB => ?_⟩
  have e0 : ∀ S : Finset ℕ, (h : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) =
      ∑ j ∈ S, ((h * 4 ^ j : ℕ) : ℝ) / (P * √2) := fun S => by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; ring
  simp only [e0]
  rw [prod_formula, norm_prod, Nat.card_Ico]
  induction t with
  | zero => simp [blkR]
  | succ t ih =>
    set a := blkR ν e f D B t with ha
    have hBt : B ≤ a := le_blkR ν e f D B t
    rw [← prod_Ico_consecutive _ hBt (blkR_mono ν e f D B t)]
    have hst : blkR ν e f D B (t + 1) = a + wR ν e f D a + 1 := rfl
    have hea : (e : ℝ) ≤ ν * a := by
      have : (B : ℝ) ≤ a := by exact_mod_cast hBt
      nlinarith
    have hb := block_of_escape P h a (a + wR ν e f D a + 1) (by
      obtain ⟨j, hj1, hj2, hj3⟩ := hD P h a e f hP hh he hf hea
      exact ⟨j, hj1, by unfold wR; omega, hj3⟩)
    rw [hst]
    calc (∏ j ∈ Ico B a, ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖) *
          ∏ j ∈ Ico a (a + wR ν e f D a + 1), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖
        ≤ (2 ^ (a - B) * (15 / 16) ^ t) * (2 ^ (a + wR ν e f D a + 1 - a) * (15 / 16)) :=
          mul_le_mul ih hb (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = 2 ^ (a + wR ν e f D a + 1 - B) * (15 / 16) ^ (t + 1) := by
          rw [show a + wR ν e f D a + 1 - B = (a - B) + (a + wR ν e f D a + 1 - a) by omega,
            pow_add, pow_succ]
          ring

/-- **Ridout witness from admissible parameters**: the conclusion of
`EffectiveWitness.witness_params`, with `blkR` in place of `blk`. -/
theorem witness_cof (hR : RidoutCofactorTwo) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ D : ℕ, ∀ P m B e f H t : ℕ, 0 < P → 0 < H → H ≤ 4 ^ e → P ≤ 4 ^ f → (e : ℝ) ≤ ν * B →
      2 * H * (15 / 16 : ℝ) ^ t + 1 / (4 * H * (1 / (8 * √2 * 2 ^ m * P)) ^ 2) < 1 →
      ∃ F y : ℕ, F &&& (F >>> 1) = 0 ∧ 4 ^ B ≤ F ∧ F < 4 ^ blkR ν e f D B t ∧ 0 < y ∧
        (∃ k : ℕ, y = 1 + P * k) ∧ (F : ℝ) < y * √2 ∧ (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4 := by
  obtain ⟨D, hD⟩ := coef_bound_cof hR hν hν1
  refine ⟨D, fun P m B e f H t hP hH hHe hf heB hbal => ?_⟩
  obtain ⟨S, hS, hdn⟩ := fejerTransfer (Ico B (blkR ν e f D B t))
    (fun j => ((4 ^ j : ℕ) : ℝ) / (P * √2)) H ((15 / 16 : ℝ) ^ t)
    (1 / (8 * √2 * 2 ^ m * P)) ((1 - 1 / (4 * 2 ^ m * √2) / 2) / P) hH (by positivity)
    (by positivity) (fun h h1 hlt => hD P h B e f t hP (by omega) (by omega) hf heB) hbal
  exact EffectiveWitness.witness_of_hit P m B _ hP S hS hdn

/-- **Geometric growth at rate `1 + 2ν`**: with `K = (f + D + 2)/(2ν)`,
`a_t + e + K ≤ (1 + 2ν)^t (B + e + K)`. -/
theorem blkR_growth {ν : ℝ} (hν : 0 < ν) (e f D B t : ℕ) :
    (blkR ν e f D B t : ℝ) + e + (f + D + 2) / (2 * ν) ≤
      (1 + 2 * ν) ^ t * (B + e + (f + D + 2) / (2 * ν)) := by
  induction t with
  | zero => simp [blkR]
  | succ t ih =>
    set a := blkR ν e f D B t
    have hst : blkR ν e f D B (t + 1) = a + wR ν e f D a + 1 := rfl
    have hc : (⌈2 * ν * ((a : ℝ) + e)⌉₊ : ℝ) < 2 * ν * (a + e) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hK : 2 * ν * ((f + D + 2) / (2 * ν)) = (f + D + 2 : ℝ) := by field_simp
    rw [hst]; unfold wR; push_cast
    rw [pow_succ]
    have h12 : (0 : ℝ) ≤ 1 + 2 * ν := by linarith
    have := mul_le_mul_of_nonneg_left ih h12
    nlinarith

/-- The balance of `EffectiveWitness.witness_explicit` (`H = 128·4^m P²`,
`t = 11(11 + 2m + 2L)`), restated for reuse. -/
theorem hbal_explicit (P m : ℕ) (hP : 0 < P) :
    2 * (128 * 4 ^ m * P ^ 2 : ℕ) * (15 / 16 : ℝ) ^ (11 * (11 + 2 * m + 2 * (Nat.log 2 P + 1))) +
      1 / (4 * (128 * 4 ^ m * P ^ 2 : ℕ) * (1 / (8 * √2 * 2 ^ m * P)) ^ 2) < 1 := by
  set L := Nat.log 2 P + 1 with hL
  set H := 128 * 4 ^ m * P ^ 2 with hHdef
  set s := 11 + 2 * m + 2 * L with hs
  have hH : 0 < H := by positivity
  have hHR : (H : ℝ) = 128 * 4 ^ m * P ^ 2 := by rw [hHdef]; push_cast; ring
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : 1 / (4 * H * (1 / (8 * √2 * 2 ^ m * P)) ^ 2) = (1 : ℝ) / 4 := by
    rw [hHR]
    have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    field_simp
    rw [h2]; ring
  have h11 : (15 / 16 : ℝ) ^ 11 < 1 / 2 := by norm_num
  have hts : (15 / 16 : ℝ) ^ (11 * s) < (1 / 2) ^ s := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ h11 (by positivity) (by omega)
  have hsH : (8 : ℝ) * H < 2 ^ s := by
    have hP2 := EffectiveWitness.sq_le_four_pow P
    have hP2' : ((P : ℝ)) ^ 2 ≤ 2 ^ (2 * L) := by exact_mod_cast hP2
    rw [hHR, hs, pow_add, pow_add, show (4 : ℝ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
    have h0 : (0 : ℝ) < 2 ^ (2 * m) := by positivity
    have := mul_le_mul_of_nonneg_left hP2' h0.le
    have h2P : (0 : ℝ) < 2 ^ (2 * L) := by positivity
    nlinarith
  rw [hq]
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have : 2 * (H : ℝ) * (1 / 2) ^ s < 1 / 4 := by
    rw [one_div_pow, mul_one_div, div_lt_iff₀ h2s]; linarith
  nlinarith

/-- **Ridout witness, closed form** (conditional on `RidoutCofactorTwo`).  With
`L = log₂ P + 1`, `e = m + 4 + L` and any `B ≥ e/ν`, there is a fibbinary `F ≥ 4^B` with the
witness property and `F < 4^n`, where
`n ≤ (1 + 2ν)^(11(11 + 2m + 2L)) (B + e + (L + D + 2)/(2ν))`, `D = D(ν)` ineffective and
independent of `P, m, B`.  So the BIT LENGTH of `F` is `(2^m P)^(O(ν))` times a factor linear in
`B + m + log P`, against `EffectiveWitness.witness_explicit`'s `(2^m P)^22`.  `F` itself remains
exponential in that bit length. -/
theorem witness_cof_explicit (hR : RidoutCofactorTwo) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ D : ℕ, ∀ P m B : ℕ, 0 < P → ((m + 4 + (Nat.log 2 P + 1) : ℕ) : ℝ) ≤ ν * B →
      ∃ F y n : ℕ, F &&& (F >>> 1) = 0 ∧ 4 ^ B ≤ F ∧ F < 4 ^ n ∧
        (n : ℝ) ≤ (1 + 2 * ν) ^ (11 * (11 + 2 * m + 2 * (Nat.log 2 P + 1))) *
          (B + (m + 4 + (Nat.log 2 P + 1) : ℕ) + ((Nat.log 2 P + 1 : ℕ) + D + 2) / (2 * ν)) ∧
        0 < y ∧ (∃ k : ℕ, y = 1 + P * k) ∧ (F : ℝ) < y * √2 ∧
        (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4 := by
  obtain ⟨D, hD⟩ := witness_cof hR hν hν1
  refine ⟨D, fun P m B hP heB => ?_⟩
  set L := Nat.log 2 P + 1 with hL
  set e := m + 4 + L with he
  set t := 11 * (11 + 2 * m + 2 * L) with ht
  have hPL : P ≤ 4 ^ L := by
    calc P ≤ 2 ^ L := (EffectiveWitness.lt_two_pow_logL P).le
      _ ≤ 4 ^ L := Nat.pow_le_pow_left (by norm_num) L
  have hHe : 128 * 4 ^ m * P ^ 2 ≤ 4 ^ e := by
    have hP2 : P ^ 2 ≤ 4 ^ L := by
      have := EffectiveWitness.sq_le_four_pow P
      rwa [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at this
    rw [he, pow_add, pow_add]
    have : 128 * 4 ^ m * P ^ 2 ≤ 128 * 4 ^ m * 4 ^ L := Nat.mul_le_mul_left _ hP2
    have h44 : (4 : ℕ) ^ 4 = 256 := by norm_num
    rw [h44]; nlinarith [Nat.zero_le (4 ^ m * 4 ^ L)]
  obtain ⟨F, y, hfib, hB, hF, hy, hk, hlo, hhi⟩ :=
    hD P m B e L (128 * 4 ^ m * P ^ 2) t hP (by positivity) hHe hPL heB (hbal_explicit P m hP)
  refine ⟨F, y, blkR ν e L D B t, hfib, hB, hF, ?_, hy, hk, hlo, hhi⟩
  have hg := blkR_growth hν e L D B t
  have hK : (0 : ℝ) ≤ (L + D + 2) / (2 * ν) := by positivity
  linarith

/-- **Control: the cofactor restriction is load-bearing.**  Without `q* ≤ q^ν` (take `u = 0`,
`q = q* = h`), no `c > 0` and `κ ≤ 3/2` give `c/h^κ ≤ |y - p/h|` for all `p, h`, for ANY real
`y` (Dirichlet, `Real.exists_nat_abs_mul_sub_round_le`).  So a uniform-in-`h` floor needs the
cofactor form, and the dyadic-only `PairWindow.RidoutDyadic` (`h = 1`) cannot be upgraded to it
for free. -/
theorem cofactor_needed (y κ c : ℝ) (hκ : κ ≤ 3 / 2) (hc : 0 < c) :
    ∃ (p : ℤ) (h : ℕ), 0 < h ∧ |y - p / h| < c / (h : ℝ) ^ κ := by
  set n : ℕ := ⌈1 / c ^ 2⌉₊ + 1 with hn
  obtain ⟨k, hk0, hkn, hk⟩ := Real.exists_nat_abs_mul_sub_round_le y (n := n) (by omega)
  refine ⟨round ((k : ℝ) * y), k, hk0, ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkpos : (0 : ℝ) < k := by linarith
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hid : |y - (round ((k : ℝ) * y) : ℝ) / k| = |(k : ℝ) * y - round ((k : ℝ) * y)| / k := by
    rw [show y - (round ((k : ℝ) * y) : ℝ) / k = ((k : ℝ) * y - round ((k : ℝ) * y)) / k by
      field_simp, abs_div, abs_of_pos hkpos]
  rw [hid]
  -- `k^κ ≤ k √k`
  have hpow : (k : ℝ) ^ κ ≤ k * √k := by
    calc (k : ℝ) ^ κ ≤ (k : ℝ) ^ ((1 : ℝ) + 1 / 2) :=
          Real.rpow_le_rpow_of_exponent_le hk' (by linarith)
      _ = k * √k := by rw [Real.rpow_add hkpos, Real.rpow_one, Real.sqrt_eq_rpow]
  -- `√k < c (n + 1)`
  have hnc : 1 / c ^ 2 < n := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (1 / c ^ 2)]
  have hsq : √k < c * (n + 1) := by
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hnc
    have h1 : √k ≤ √n := Real.sqrt_le_sqrt hkn'
    have h2 : 1 < c ^ 2 * n := by
      rw [div_lt_iff₀ (by positivity)] at hnc; linarith
    have h3 : √n < c * n := by
      have hsn := Real.sq_sqrt hn0.le
      have hs0 : 0 < √n := Real.sqrt_pos.2 hn0
      nlinarith [sq_nonneg (c * √n - 1)]
    nlinarith
  have hks : (0 : ℝ) < k * √k := by positivity
  have hkk : (0 : ℝ) < (k : ℝ) ^ κ := by positivity
  rw [div_lt_div_iff₀ hkpos hkk]
  calc |(k : ℝ) * y - round ((k : ℝ) * y)| * (k : ℝ) ^ κ ≤ 1 / (n + 1) * (k * √k) :=
        mul_le_mul hk hpow hkk.le (by positivity)
    _ < c * k := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
        nlinarith

end NormalNumbers.SqrtTwoRoutes.RidoutEscape
