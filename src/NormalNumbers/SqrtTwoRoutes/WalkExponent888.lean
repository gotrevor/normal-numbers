/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SpliceWalk888
import NormalNumbers.SqrtTwoRoutes.TwoAnchorDet

/-!
# The (8,8,8) walk: height exponent at most 5 above `2^(I/2)`

Read `SpliceWalk888.lean`, `FFCertificate.lean`, `RationalCap.lean`.  The height-exponent target of
2026-11-27, now closed for this shape.

* **`band`**: band chaining.  If each level `μ ∈ [3, 16]` turns `H < K X^μ` into
  `K X^μ ≤ G X^(T μ)` with `T μ ≤ 5 μ − 4`, then `K^5 ≤ G H^4` for every `H ∈ [X², K X^16)`.
  Take the least level with `H < K X^μ`.  The level below fails, so `H ≥ K X^(μ−1)` (for
  `μ = 3` this is `H ≥ X²`), and `T μ − μ ≤ 4 (μ − 1)` converts the certificate into `H^4`.
* `lvl`, `lvl_valid`, `lvl_facts`: the fourteen levels `T = 11, 12, 21, …, 48` (the least `T`
  with `μ(T) = μ`).  The tight ones are `μ = 3` (`T = 11`, `8 = 4·2`) and `μ = 5` (`T = 21`,
  `16 = 4·4`).
* `LevelOK`, `levelOK_exists` (from `walk_cert`), **`uniform`**: one `K ∈ (0, 1]` and one `p₀`
  for all fourteen levels (finite choice by `Finset` induction).
* `bval_dyadic`, `length_word`: the walk is `k / 2^(364 p + 71)`.
* **`exponent_five_walk`**: for every `B ≥ 0` there are `C > 0` and `p₀` such that, at every
  scale `I = 52 p` with `p ≥ p₀`, every root `α` (`|α| ≤ B`) of an integer quadratic with nonsquare
  discriminant and height `H ≥ 2^(I/2)` has `|walk p − α| ≥ C / H^5`.  Below `K 2^(4I)` this is
  `band` plus `TwoAnchorDet.value_le`.  Above `2^(182 p + 36)` it is the dyadic cap
  `RationalCap.exponent_five`.  The two ranges overlap once `K 2^(26 p) ≥ 2^36`.

**Weight.**  This is exponent exactly `5`, with a constant uniform in the scale, on the whole band
`H ≥ 2^(I/2)`: stronger than the `5 + O(1/I)` that was asked for.

**Dependencies.**
* That `walk p` is the automaton walk is the Python automaton (see `SpliceWalk888`).
* `C` is not explicit, because the per-level `κ` are not.
* Below `2^(I/2)` the certificates give worse exponents (`9` for `H ∈ [X, X²)`), so the band
  edge is real.
* Sharpness of `5` (the exponent-5 family as `ξ → 1⁺`) is numerics in `ff_firstmin.py`, not in
  Lean.
-/

namespace NormalNumbers.SqrtTwoRoutes.WalkExponent888

open NormalNumbers.SqrtTwoRoutes.FFCertificate NormalNumbers.SqrtTwoRoutes.SpliceWalk888

/-- **Band chaining.**  If every level `μ ∈ [3, 16]` turns `H < K X^μ` into `K X^μ ≤ G X^(T μ)`
with `T μ ≤ 5 μ − 4`, then every `H ∈ [X², K X^16)` has `K^5 ≤ G H^4`. -/
theorem band {X H G K : ℝ} (T : ℕ → ℕ) (hX : 1 ≤ X) (hK0 : 0 < K) (hK1 : K ≤ 1)
    (hT : ∀ μ, 3 ≤ μ → μ ≤ 16 → T μ + 4 ≤ 5 * μ)
    (hlev : ∀ μ, 3 ≤ μ → μ ≤ 16 → H < K * X ^ μ → K * X ^ μ ≤ G * X ^ T μ)
    (hlo : X ^ 2 ≤ H) (hhi : H < K * X ^ 16) : K ^ 5 ≤ G * H ^ 4 := by
  have hex : ∃ μ, 3 ≤ μ ∧ H < K * X ^ μ := ⟨16, by norm_num, hhi⟩
  classical
  set μ := Nat.find hex with hμdef
  obtain ⟨h3, hlt⟩ := Nat.find_spec hex
  rw [← hμdef] at h3 hlt
  have hle16 : μ ≤ 16 := Nat.find_min' hex ⟨by norm_num, hhi⟩
  have X0 : 0 < X := by linarith
  -- the band below: K X^(μ-1) ≤ H
  have hbelow : K * X ^ (μ - 1) ≤ H := by
    by_cases hm : μ = 3
    · rw [hm]
      have : K * X ^ 2 ≤ X ^ 2 := mul_le_of_le_one_left (by positivity) hK1
      simpa using this.trans hlo
    · have := Nat.find_min hex (show μ - 1 < μ by omega)
      exact not_lt.mp fun h => this ⟨by omega, h⟩
  have hc := hlev μ h3 hle16 hlt
  have hTμ := hT μ h3 hle16
  have hG : 0 ≤ G := by
    by_contra hneg; rw [not_le] at hneg
    have : G * X ^ T μ < 0 := mul_neg_of_neg_of_pos hneg (pow_pos X0 _)
    have : 0 < K * X ^ μ := by positivity
    linarith
  -- K X^μ ≤ G X^(T μ) ≤ G X^(5μ - 4) = G X^μ (X^(μ-1))^4
  have h1 : K * X ^ μ ≤ G * (X ^ μ * (X ^ (μ - 1)) ^ 4) := by
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ hG)
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX (by omega)
  have h2 : K ≤ G * (X ^ (μ - 1)) ^ 4 := by
    have hxm : 0 < X ^ μ := pow_pos X0 _
    have : K * X ^ μ ≤ (G * (X ^ (μ - 1)) ^ 4) * X ^ μ := by linarith [h1]
    exact le_of_mul_le_mul_right this hxm
  have h4 : (K * X ^ (μ - 1)) ^ 4 ≤ H ^ 4 :=
    pow_le_pow_left₀ (by positivity) hbelow 4
  calc K ^ 5 = K * K ^ 4 := by ring
    _ ≤ G * (X ^ (μ - 1)) ^ 4 * K ^ 4 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = G * (K * X ^ (μ - 1)) ^ 4 := by ring
    _ ≤ G * H ^ 4 := mul_le_mul_of_nonneg_left h4 hG

/-- The level used for first minimum `μ`: the smallest `T` with `μ(T) = μ` (period 12, step 4). -/
def lvl : ℕ → Cert
  | 3 => Cert.c888_11
  | 4 => Cert.c888_12
  | 5 => Cert.c888_21
  | 6 => Cert.c888_22
  | 7 => Cert.c888_23
  | 8 => Cert.c888_24
  | 9 => Cert.c888_33
  | 10 => Cert.c888_34
  | 11 => Cert.c888_35
  | 12 => Cert.c888_36
  | 13 => Cert.c888_45
  | 14 => Cert.c888_46
  | 15 => Cert.c888_47
  | 16 => Cert.c888_48
  | _ => Cert.c888_48

theorem lvl_valid : ∀ μ, 3 ≤ μ → μ ≤ 16 → (lvl μ).Valid := by
  intro μ h3 h16
  interval_cases μ
  exacts [Cert.c888_valid11, Cert.c888_valid12, Cert.c888_valid21, Cert.c888_valid22,
    Cert.c888_valid23,
    Cert.c888_valid24, Cert.c888_valid33, Cert.c888_valid34, Cert.c888_valid35, Cert.c888_valid36,
    Cert.c888_valid45, Cert.c888_valid46, Cert.c888_valid47, Cert.c888_valid48]

theorem lvl_facts : ∀ μ, 3 ≤ μ → μ ≤ 16 → (lvl μ).μ = μ ∧ (lvl μ).T + 4 ≤ 5 * μ ∧
    (lvl μ).Y = Cert.c888_Y ∧ (lvl μ).N = Cert.c888_N ∧ (lvl μ).J = 28 := by
  intro μ h3 h16
  interval_cases μ <;> exact ⟨rfl, by decide, rfl, rfl, rfl⟩

/-- The per-level certificate statement at the walk, with constant `κ` from scale `p₀` on. -/
def LevelOK (μ : ℕ) (κ : ℝ) (p₀ : ℕ) : Prop :=
  ∀ p ≥ p₀, ∀ v : Fin 3 → ℤ, v ≠ 0 → ∀ H : ℝ, (∀ k, |(v k : ℝ)| ≤ H) →
    H < κ * ((2 : ℝ) ^ (13 * p)) ^ μ →
    κ * ((2 : ℝ) ^ (13 * p)) ^ μ ≤
      ((Cert.c888_N : ℝ) ^ 2 * |v 0 * walk p ^ 2 + v 1 * walk p + v 2|) *
        ((2 : ℝ) ^ (13 * p)) ^ (lvl μ).T

theorem levelOK_mono {μ : ℕ} {κ κ' : ℝ} {p₀ p₀' : ℕ} (hκ' : κ' ≤ κ) (hp : p₀ ≤ p₀')
    (h : LevelOK μ κ p₀) : LevelOK μ κ' p₀' := by
  intro p hpp v hv H hH hlt
  have hX : (0 : ℝ) ≤ ((2 : ℝ) ^ (13 * p)) ^ μ := by positivity
  have := h p (hp.trans hpp) v hv H hH (hlt.trans_le (mul_le_mul_of_nonneg_right hκ' hX))
  exact (mul_le_mul_of_nonneg_right hκ' hX).trans this

theorem levelOK_exists (μ : ℕ) (h3 : 3 ≤ μ) (h16 : μ ≤ 16) :
    ∃ κ > 0, ∃ p₀, LevelOK μ κ p₀ := by
  obtain ⟨hm, -, hY, hN, hJ⟩ := lvl_facts μ h3 h16
  obtain ⟨κ, κ0, p₀, hp⟩ := walk_cert (lvl μ) (lvl_valid μ h3 h16) hY hN hJ
  refine ⟨κ, κ0, p₀, fun p hp' v hv H hH hlt => ?_⟩
  have := hp p hp' v hv H hH (by rwa [hm])
  rw [hN, hm] at this
  exact this.trans_eq (mul_right_comm _ _ _)

/-- One constant for all fourteen levels. -/
theorem uniform : ∃ K > 0, K ≤ 1 ∧ ∃ p₀, ∀ μ, 3 ≤ μ → μ ≤ 16 → LevelOK μ K p₀ := by
  have key : ∀ S : Finset ℕ, (∀ μ ∈ S, 3 ≤ μ ∧ μ ≤ 16) →
      ∃ K > 0, K ≤ 1 ∧ ∃ p₀, ∀ μ ∈ S, LevelOK μ K p₀ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_pos, le_rfl, 0, by simp⟩
    | insert a S ha ih =>
      intro hS
      obtain ⟨K, K0, K1, p₀, hK⟩ := ih fun μ hμ => hS μ (Finset.mem_insert_of_mem hμ)
      obtain ⟨h3, h16⟩ := hS a (Finset.mem_insert_self a S)
      obtain ⟨κ, κ0, pa, hpa⟩ := levelOK_exists a h3 h16
      refine ⟨min K κ, lt_min K0 κ0, (min_le_left _ _).trans K1, max p₀ pa, fun μ hμ => ?_⟩
      rcases Finset.mem_insert.mp hμ with rfl | hμ
      · exact levelOK_mono (min_le_right _ _) (le_max_right _ _) hpa
      · exact levelOK_mono (min_le_left _ _) (le_max_left _ _) (hK μ hμ)
  obtain ⟨K, K0, K1, p₀, h⟩ := key (Finset.Icc 3 16) fun μ hμ => Finset.mem_Icc.mp hμ
  exact ⟨K, K0, K1, p₀, fun μ h3 h16 => h μ (Finset.mem_Icc.mpr ⟨h3, h16⟩)⟩

/-- The walk is dyadic: `bval w · 2^|w|` is a natural number. -/
theorem bval_dyadic (w : List ℕ) : ∃ k : ℕ, bval w * 2 ^ w.length = k := by
  induction w with
  | nil => exact ⟨0, by simp [bval]⟩
  | cons b w ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨b * 2 ^ w.length + k, ?_⟩
    simp only [bval, List.length_cons, pow_succ]; push_cast; rw [← hk]; field_simp

theorem length_word (p : ℕ) : (word p).length = 364 * p + 71 := by
  simp only [word, List.length_append, length_rep, u1, u2, u3, u4, c0, c1, c2, c3,
    List.length_cons, List.length_nil]
  ring

-- v4.36 port: `Real` arithmetic is no longer irreducible here; the numeral powers recurse deeper.
set_option maxRecDepth 4000 in
/-- **The `(8,8,8)` walk: height exponent at most `5`, uniformly.**  For every
bound `B ≥ 0` there are `C > 0` and `p₀` such that at every scale `I = 52 p ≥ 52 p₀`, every root
`α` (with `|α| ≤ B`) of an integer quadratic with nonsquare discriminant and height `H ≥ 2^(I/2)`
satisfies `|walk p − α| ≥ C / H^5`.  Heights in `[2^(I/2), K 2^(4I))` go through the fourteen
first-minimum certificates (`band`); heights with `H² ≥ 2^(7I + 71)` through the dyadic
denominator of the walk (`RationalCap.exponent_five`); the two ranges overlap for large `p`. -/
theorem exponent_five_walk (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ a b c : ℤ, ¬ IsSquare (b ^ 2 - 4 * a * c) → ∀ α H : ℝ,
      (a : ℝ) * α ^ 2 + b * α + c = 0 → |(a : ℝ)| ≤ H → |(b : ℝ)| ≤ H → |(c : ℝ)| ≤ H →
      |walk p| ≤ B → |α| ≤ B → (2 : ℝ) ^ (26 * p) ≤ H → C / H ^ 5 ≤ |walk p - α| := by
  obtain ⟨K, K0, K1, p₁, hK⟩ := uniform
  obtain ⟨p₂, hp₂⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ 36 / K) (by norm_num : (1 : ℝ) < 2)
  have N2 : (0 : ℝ) < (Cert.c888_N : ℝ) ^ 2 := by norm_num [Cert.c888_N]
  generalize hM : (Cert.c888_N : ℝ) ^ 2 = M at N2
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
  set X : ℝ := (2 : ℝ) ^ (13 * p) with hXdef
  have X1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hX2 : X ^ 2 = (2 : ℝ) ^ (26 * p) := by rw [hXdef, ← pow_mul]; ring_nf
  have H1 : 1 ≤ H := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hH
  have H0 : 0 < H := by linarith
  set n : ℕ := 364 * p + 71
  by_cases hcap : (2 : ℝ) ^ n ≤ H ^ 2
  · -- the dyadic cap
    obtain ⟨k, hk⟩ := bval_dyadic (word p)
    rw [length_word] at hk
    have hq : (0 : ℤ) < 2 ^ n := pow_pos (by norm_num) n
    have hy' : walk p * (((2 : ℤ) ^ n : ℤ) : ℝ) = ((k : ℤ) : ℝ) := by
      push_cast; exact hk
    have h5 := RationalCap.exponent_five hq hy' hd hα ha hb hy hαB H1 (by push_cast; exact hcap)
    refine le_trans ?_ h5
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C * ((2 * B + 1) * H ^ 5) = (C * (2 * B + 1)) * H ^ 5 := by ring
      _ ≤ 1 * H ^ 5 := mul_le_mul_of_nonneg_right hC1 (by positivity)
  · -- the certificate band
    rw [not_le] at hcap
    have hhi : H < K * X ^ 16 := by
      have h36 : (2 : ℝ) ^ 36 ≤ K * (2 : ℝ) ^ (26 * p) := by
        have : (2 : ℝ) ^ 36 / K < 2 ^ (26 * p) :=
          hp₂.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
        rw [div_lt_iff₀ K0] at this; linarith
      have hsq : H ^ 2 < ((2 : ℝ) ^ (182 * p + 36)) ^ 2 := by
        calc H ^ 2 < 2 ^ n := hcap
          _ ≤ 2 ^ (2 * (182 * p + 36)) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = _ := by rw [mul_comm 2, pow_mul]
      have hlt : H < (2 : ℝ) ^ (182 * p + 36) :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      calc H < 2 ^ (182 * p + 36) := hlt
        _ = 2 ^ 36 * 2 ^ (182 * p) := by rw [pow_add]; ring
        _ ≤ K * 2 ^ (26 * p) * 2 ^ (182 * p) := by gcongr
        _ = K * X ^ 16 := by rw [hXdef, mul_assoc, ← pow_add, ← pow_mul]; ring_nf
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
      band (fun μ => (lvl μ).T) X1 K0 K1 (fun μ h3 h16 => (lvl_facts μ h3 h16).2.1)
        (fun μ h3 h16 hlt => by
          have := hK μ h3 h16 p hp1 v hv H hvH hlt; rw [hM] at this; exact this) (hX2 ▸ hH) hhi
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

end NormalNumbers.SqrtTwoRoutes.WalkExponent888
