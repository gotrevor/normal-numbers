/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SpliceAutomaton13133
import NormalNumbers.SqrtTwoRoutes.WalkExponent888
import NormalNumbers.SqrtTwoRoutes.WalkBand

/-!
# The {1, 31, 33} walk: height exponent at most 5 above `2^(I/2)`

Read `WalkExponent444.lean` (generated) and `SpliceWalk13133.lean`
(2026-11-27).  The `WalkExponent*` closure for the `{1, 31, 33}` four-cycle walk at
`I = 20 p`, `X₀ = 2^(5 p)`.  Levels `μ:T` (least `T` with `μ(T) = μ`, `FFCertificate13133`):
`3:11, 4:12, 5:21, 6:22, 7:23`, each with `T + 4 ≤ 5 μ` (`band_check.py` passes through `μ = 12`).

* **Band** (`WalkBand.band`): heights `X₀^2 ≤ H < K X₀^7`.
* **Rational cap** (`RationalCap.exponent_five`): the walk is `(K + 2/3) / 2^n`
  (`SpliceAutomaton13133.scaled`, `n = 60 p + 16`), so `walk · q ∈ ℤ` with `q = 3 · 2^n`, and every
  height `H ≥ √q` has exponent `≤ 5`.  `√q < 2^9 X₀^6` closes the band.

**`exponent_five_walk`**: for every `B ≥ 0` there are `C > 0`, `p₀` such that at every scale
`I = 20 p`, `p ≥ p₀`, every root `α` (`|α| ≤ B`) of an integer quadratic with nonsquare
discriminant and height `H ≥ 2^(I/2)` has `|walk p − α| ≥ C / H^5`.  With `Sharp13133.sharp_walk`
the walk's quadratic height exponent is exactly `5`; `SpliceAutomaton13133.no11` makes it a real
whose `1, 31, 33` multiples avoid `11` over its length.
-/

namespace NormalNumbers.SqrtTwoRoutes.WalkExponent13133

open NormalNumbers.SqrtTwoRoutes.FFCertificate
open NormalNumbers.SqrtTwoRoutes.SpliceWalk888 (bval bval_append rep length_rep)
open NormalNumbers.SqrtTwoRoutes.SpliceWalk13133

/-- The level used for first minimum `μ`: the smallest `T` with `μ(T) = μ`. -/
def lvl : ℕ → Cert
  | 3 => Cert.c13133_11
  | 4 => Cert.c13133_12
  | 5 => Cert.c13133_21
  | 6 => Cert.c13133_22
  | 7 => Cert.c13133_23
  | _ => Cert.c13133_23

theorem lvl_valid : ∀ μ, 3 ≤ μ → μ ≤ 7 → (lvl μ).Valid := by
  intro μ h3 h7
  interval_cases μ
  exacts [Cert.c13133_valid11, Cert.c13133_valid12, Cert.c13133_valid21, Cert.c13133_valid22,
    Cert.c13133_valid23]

theorem lvl_facts : ∀ μ, 3 ≤ μ → μ ≤ 7 → (lvl μ).μ = μ ∧ (lvl μ).T + 4 ≤ 5 * μ ∧
    (lvl μ).Y = Cert.c13133_Y ∧ (lvl μ).N = Cert.c13133_N ∧ (lvl μ).J = 12 := by
  intro μ h3 h7
  interval_cases μ <;> exact ⟨rfl, by decide, rfl, rfl, rfl⟩

/-- The per-level certificate statement at the walk, with constant `κ` from scale `p₀` on. -/
def LevelOK (μ : ℕ) (κ : ℝ) (p₀ : ℕ) : Prop :=
  ∀ p ≥ p₀, ∀ v : Fin 3 → ℤ, v ≠ 0 → ∀ H : ℝ, (∀ k, |(v k : ℝ)| ≤ H) →
    H < κ * ((2 : ℝ) ^ (5 * p)) ^ μ →
    κ * ((2 : ℝ) ^ (5 * p)) ^ μ ≤
      ((Cert.c13133_N : ℝ) ^ 2 * |v 0 * walk p ^ 2 + v 1 * walk p + v 2|) *
        ((2 : ℝ) ^ (5 * p)) ^ (lvl μ).T

theorem levelOK_mono {μ : ℕ} {κ κ' : ℝ} {p₀ p₀' : ℕ} (hκ' : κ' ≤ κ) (hp : p₀ ≤ p₀')
    (h : LevelOK μ κ p₀) : LevelOK μ κ' p₀' := by
  intro p hpp v hv H hH hlt
  have hX : (0 : ℝ) ≤ ((2 : ℝ) ^ (5 * p)) ^ μ := by positivity
  have := h p (hp.trans hpp) v hv H hH (hlt.trans_le (mul_le_mul_of_nonneg_right hκ' hX))
  exact (mul_le_mul_of_nonneg_right hκ' hX).trans this

theorem levelOK_exists (μ : ℕ) (h3 : 3 ≤ μ) (h7 : μ ≤ 7) :
    ∃ κ > 0, ∃ p₀, LevelOK μ κ p₀ := by
  obtain ⟨hm, -, hY, hN, hJ⟩ := lvl_facts μ h3 h7
  obtain ⟨κ, κ0, p₀, hp⟩ := walk_cert (lvl μ) (lvl_valid μ h3 h7) hY hN hJ
  refine ⟨κ, κ0, p₀, fun p hp' v hv H hH hlt => ?_⟩
  have := hp p hp' v hv H hH (by rwa [hm])
  rw [hN, hm] at this
  exact this.trans_eq (mul_right_comm _ _ _)

/-- One constant for all levels. -/
theorem uniform : ∃ K > 0, K ≤ 1 ∧ ∃ p₀, ∀ μ, 3 ≤ μ → μ ≤ 7 → LevelOK μ K p₀ :=
  WalkBand.uniform_of 7 LevelOK (fun _ _ _ _ _ h1 h2 h => levelOK_mono h1 h2 h) levelOK_exists

theorem length_word (p : ℕ) : (word p).length = 60 * p + 16 := by
  simp only [word, List.length_append, length_rep, u1, u2, u3, c0, c1, c2,
    List.length_cons, List.length_nil]
  ring

/-- The walk times `q = 3 · 2^n` is an integer. -/
theorem walk_rational (p : ℕ) : ∃ k : ℤ,
    walk p * (((3 * 2 ^ (60 * p + 16) : ℤ)) : ℝ) = (k : ℝ) := by
  refine ⟨3 * (SpliceAutomaton.natLSB (word p).reverse : ℤ) + 2, ?_⟩
  have h := SpliceAutomaton13133.scaled p
  rw [length_word] at h
  push_cast
  linear_combination 3 * h

/-- **The `{1, 31, 33}` walk: exponent at most `5`, uniformly above `2^(I/2)`.** -/
theorem exponent_five_walk (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ a b c : ℤ, ¬ IsSquare (b ^ 2 - 4 * a * c) → ∀ α H : ℝ,
      (a : ℝ) * α ^ 2 + b * α + c = 0 → |(a : ℝ)| ≤ H → |(b : ℝ)| ≤ H → |(c : ℝ)| ≤ H →
      |walk p| ≤ B → |α| ≤ B → (2 : ℝ) ^ (10 * p) ≤ H → C / H ^ 5 ≤ |walk p - α| := by
  obtain ⟨K, K0, K1, p₁, hK⟩ := uniform
  obtain ⟨p₂, hp₂⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ 9 / K) (by norm_num : (1 : ℝ) < 2)
  have N2 : (0 : ℝ) < (Cert.c13133_N : ℝ) ^ 2 := by norm_num [Cert.c13133_N]
  generalize hM : (Cert.c13133_N : ℝ) ^ 2 = M at N2
  have B1 : (0 : ℝ) < 2 * B + 1 := by linarith
  obtain ⟨C, C0, hC1, hC2⟩ : ∃ C : ℝ, 0 < C ∧ C * (2 * B + 1) ≤ 1 ∧ C * (M * (2 * B + 1)) ≤ K ^ 5 :=
    ⟨min (K ^ 5 / (M * (2 * B + 1))) (1 / (2 * B + 1)), lt_min (by positivity) (by positivity),
      by
        calc _ ≤ 1 / (2 * B + 1) * (2 * B + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) B1.le
          _ = 1 := by field_simp,
      by
        calc _ ≤ K ^ 5 / (M * (2 * B + 1)) * (M * (2 * B + 1)) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = K ^ 5 := by field_simp⟩
  refine ⟨C, C0, max p₁ p₂, fun p hp a b c hd α H hα ha hb hc hy hαB hH => ?_⟩
  have hp1 : p₁ ≤ p := (le_max_left _ _).trans hp
  have hp2 : p₂ ≤ p := (le_max_right _ _).trans hp
  set X : ℝ := (2 : ℝ) ^ (5 * p) with hXdef
  have X1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hX2 : X ^ 2 = (2 : ℝ) ^ (10 * p) := by rw [hXdef, ← pow_mul]; ring_nf
  have H1 : 1 ≤ H := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hH
  have H0 : 0 < H := by linarith
  set n : ℕ := 60 * p + 16
  by_cases hcap : (3 : ℝ) * 2 ^ n ≤ H ^ 2
  · -- the rational cap
    obtain ⟨k, hk⟩ := walk_rational p
    have hq : (0 : ℤ) < 3 * 2 ^ n := by positivity
    have h5 := RationalCap.exponent_five hq hk hd hα ha hb hy hαB H1 (by push_cast; exact hcap)
    refine le_trans ?_ h5
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C * ((2 * B + 1) * H ^ 5) = (C * (2 * B + 1)) * H ^ 5 := by ring
      _ ≤ 1 * H ^ 5 := mul_le_mul_of_nonneg_right hC1 (by positivity)
  · -- the certificate band
    rw [not_le] at hcap
    have hhi : H < K * X ^ 7 := by
      have h9 : (2 : ℝ) ^ 9 ≤ K * (2 : ℝ) ^ (5 * p) := by
        have : (2 : ℝ) ^ 9 / K < 2 ^ (5 * p) :=
          hp₂.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
        rw [div_lt_iff₀ K0] at this; linarith
      have hsq : H ^ 2 < ((2 : ℝ) ^ (30 * p + 9)) ^ 2 := by
        calc H ^ 2 < 3 * 2 ^ n := hcap
          _ ≤ 2 ^ 2 * 2 ^ n := by gcongr; norm_num
          _ = 2 ^ (n + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ (2 * (30 * p + 9)) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = _ := by rw [mul_comm 2, pow_mul]
      have hlt : H < (2 : ℝ) ^ (30 * p + 9) :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      calc H < 2 ^ (30 * p + 9) := hlt
        _ = 2 ^ 9 * 2 ^ (30 * p) := by rw [pow_add]; ring
        _ ≤ K * 2 ^ (5 * p) * 2 ^ (30 * p) := by gcongr
        _ = K * X ^ 7 := by rw [hXdef, mul_assoc, ← pow_add, ← pow_mul]; ring_nf
    set v : Fin 3 → ℤ := ![a, b, c]
    have hv : v ≠ 0 := by
      intro h
      have h0 : a = 0 := congrFun h 0
      have h1 : b = 0 := congrFun h 1
      have h2 : c = 0 := congrFun h 2
      apply hd; rw [h0, h1, h2]; exact ⟨0, by ring⟩
    have hvH : ∀ k, |(v k : ℝ)| ≤ H := by
      intro k; fin_cases k
      · exact ha
      · exact hb
      · exact hc
    set G : ℝ := M * |v 0 * walk p ^ 2 + v 1 * walk p + v 2|
    have hband : K ^ 5 ≤ G * H ^ 4 :=
      WalkBand.band (fun μ => (lvl μ).T) X1 K0 K1 7 (by norm_num)
        (fun μ h3 h7 => (lvl_facts μ h3 h7).2.1)
        (fun μ h3 h7 hlt => by
          have := hK μ h3 h7 p hp1 v hv H hvH hlt
          rw [hM] at this; exact this) (hX2 ▸ hH) hhi
    have hval := TwoAnchorDet.value_le hα ha hb hy hαB
    have hG : G ≤ M * ((2 * B + 1) * H * |walk p - α|) :=
      mul_le_mul_of_nonneg_left hval N2.le
    have key : K ^ 5 ≤ (M * (2 * B + 1)) * (H ^ 5 * |walk p - α|) := by
      calc K ^ 5 ≤ G * H ^ 4 := hband
        _ ≤ M * ((2 * B + 1) * H * |walk p - α|) * H ^ 4 :=
          mul_le_mul_of_nonneg_right hG (by positivity)
        _ = _ := by ring
    have hMB : 0 < M * (2 * B + 1) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have : C * (M * (2 * B + 1)) ≤ (M * (2 * B + 1)) * (H ^ 5 * |walk p - α|) := hC2.trans key
    have := le_of_mul_le_mul_left (by linarith [this] : (M * (2 * B + 1)) * C ≤
      (M * (2 * B + 1)) * (H ^ 5 * |walk p - α|)) hMB
    linarith

end NormalNumbers.SqrtTwoRoutes.WalkExponent13133
