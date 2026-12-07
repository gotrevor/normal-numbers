/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AlgebraicSupport
import Architect
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import NormalNumbers.PadicValNatBridge

/-!
# Unfreezing the transcendental wall

`AlgebraicSupport.AlgebraicClosureBoundedRuns` (frozen, paper argument in the docstring of
`AlgebraicSupport.lean`): uncountably many transcendental `t` such that every transcendental real
algebraic over `ℚ(t)` has bounded zero runs.  This file proves it.  It is the wall every
proposed route was screened against: identities among algebraic function branches that also
hold at transcendental parameters cannot give support.

## Structure

1. **Digits.**  `digitOf_eq_one`: `fract (2^n y) ≥ 1/2` makes digit `n` a one;
   `boundedZeroRuns_of_window`: a one in every window bounds the zero runs.
2. **Abstract Cantor lemma** (`cantor`), free of algebra: for countably many functions that are
   bi-Lipschitz with constants `m i, 2 m i`, uncountably many `t` give every `f i t` bounded zero
   runs.  Stage `s` keeps two children of length `256^(-(s+1))` inside a cell of length
   `256^(-s)`, on which digit `8 s + b_i` of `f_i` is a one, `i = ν₂(s+1)`.
3. **Algebra** (`exists_good_poly`): for `t, y` transcendental with `y` algebraic over `ℚ(t)`,
   a polynomial `P ∈ ℚ[X][Y]` with `P(t,y) = 0` and both partial derivatives nonzero at `(t,y)`.
   Take `P` of minimal `Y`-degree; `∂_X P ≠ 0` uses the Wronskian lemma `eq_C_mul_of_wronskian`.
4. **Quantitative implicit function theorem** (`quant_ift`): a rational box around `(t,y)` in
   which the zero set of `P` is the graph of a signed bi-Lipschitz branch.
5. **The listed branches** (`Branch`, `fam`), countably many, extended affinely; `coverage`.
6. Assembly.
-/

namespace NormalNumbers.SqrtTwoRoutes.AlgClosureRuns

open NormalNumbers NormalNumbers.SqrtTwoRoutes.AlgebraicSupport Polynomial Set

/-! ## 1. Digits -/

/-- If `fract (2^n y) ≥ 1/2`, digit `n` (0-indexed) of `fract y` is a one. -/
theorem digitOf_eq_one {y : ℝ} {n : ℕ} (h : 1 / 2 ≤ Int.fract ((2 : ℝ) ^ n * y)) :
    digitOf 2 (Int.fract y) n = 1 := by
  unfold digitOf
  have hA : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.fract_lt_one ((2 : ℝ) ^ n * y)
  have e1 : Int.fract y = y - ⌊y⌋ := rfl
  have e2 : Int.fract ((2 : ℝ) ^ n * y) = (2 : ℝ) ^ n * y - ⌊(2 : ℝ) ^ n * y⌋ := rfl
  have key : ⌊Int.fract y * ((2 : ℕ) : ℝ) ^ (n + 1)⌋ =
      2 * (⌊(2 : ℝ) ^ n * y⌋ - 2 ^ n * ⌊y⌋) + 1 := by
    rw [Int.floor_eq_iff, e1]
    rw [e2] at h h1
    push_cast
    rw [pow_succ]
    constructor <;> nlinarith
  have hnn : 0 ≤ ⌊Int.fract y * ((2 : ℕ) : ℝ) ^ (n + 1)⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg y) (by positivity))
  rw [key] at hnn ⊢
  omega

/-- A one in every window of length `L` bounds the zero runs. -/
theorem boundedZeroRuns_of_window {y : ℝ} (L : ℕ)
    (h : ∀ n, ∃ k, n ≤ k ∧ k < n + L ∧ digitOf 2 (Int.fract y) k = 1) : BoundedZeroRuns y := by
  refine ⟨L, fun n hocc => ?_⟩
  obtain ⟨k, hk1, hk2, hk3⟩ := h n
  have := hocc (k - n) (by simp; omega)
  rw [show n + (k - n) = k by omega] at this
  simp at this
  omega

/-! ## 2. The abstract Cantor lemma -/

/-- The ruler schedule: stage `s` serves index `ν₂(s+1)`. -/
def sched (s : ℕ) : ℕ := padicValNat 2 (s + 1)

/-- Every index is served in every window of `2^(i+2)` stages. -/
theorem sched_window (i S : ℕ) : ∃ s, S ≤ s ∧ s < S + 2 ^ (i + 2) ∧ sched s = i := by
  have hP1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hS := Nat.div_add_mod S (2 * 2 ^ i)
  have hr := Nat.mod_lt S (show 2 * 2 ^ i > 0 by omega)
  have h4 : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
  refine ⟨2 ^ i * (2 * (S / (2 * 2 ^ i) + 1) + 1) - 1, ?_, ?_, ?_⟩
  · have : 2 ^ i * (2 * (S / (2 * 2 ^ i) + 1) + 1) = 2 * 2 ^ i * (S / (2 * 2 ^ i)) +
        2 * 2 ^ i + 2 ^ i := by ring
    omega
  · have : 2 ^ i * (2 * (S / (2 * 2 ^ i) + 1) + 1) = 2 * 2 ^ i * (S / (2 * 2 ^ i)) +
        2 * 2 ^ i + 2 ^ i := by ring
    omega
  · unfold sched
    have hpos : 0 < 2 ^ i * (2 * (S / (2 * 2 ^ i) + 1) + 1) := by positivity
    rw [Nat.sub_add_cancel hpos, padicValNat.mul (by positivity) (by omega),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

/-- Stage lengths `256^(-s)`. -/
noncomputable def len (s : ℕ) : ℝ := (1 / 256 : ℝ) ^ s

theorem len_pos (s : ℕ) : 0 < len s := by unfold len; positivity

theorem len_succ (s : ℕ) : len (s + 1) = len s / 256 := by unfold len; rw [pow_succ]; ring

/-- The tested digit position at stage `s`. -/
def pos (b : ℕ → ℤ) (s : ℕ) : ℤ := 8 * s + b (sched s)

/-- The left end `v` of a kept subcell of length `len s / 64` inside `[u, u + len s]`. -/
def Kept (f : ℕ → ℝ → ℝ) (b : ℕ → ℤ) (s : ℕ) (u v : ℝ) : Prop :=
  u ≤ v ∧ v + len s / 64 ≤ u + len s ∧ (0 ≤ pos b s →
    ∀ x ∈ Icc v (v + len s / 64), 1 / 2 ≤ Int.fract ((2 : ℝ) ^ (pos b s).toNat * f (sched s) x))

open Classical in
/-- The chosen kept subcell. -/
noncomputable def keep (f : ℕ → ℝ → ℝ) (b : ℕ → ℤ) (s : ℕ) (u : ℝ) : ℝ :=
  if h : ∃ v, Kept f b s u v then h.choose else u

/-- Left ends of the nested cells along the branch `ω`. -/
noncomputable def left (f : ℕ → ℝ → ℝ) (b : ℕ → ℤ) (ω : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | s + 1 => keep f b s (left f b ω s) + if ω s then 3 * len (s + 1) else 0

/-- The limit point of the branch `ω`. -/
noncomputable def point (f : ℕ → ℝ → ℝ) (b : ℕ → ℤ) (ω : ℕ → Bool) : ℝ := ⨆ s, left f b ω s

/-- Lipschitz functions are continuous. -/
theorem continuous_of_lip {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x x', |g x - g x'| ≤ K * |x - x'|) : Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (K + 1), by positivity, fun x' hx' => ?_⟩
  rw [Real.dist_eq] at hx' ⊢
  calc |g x' - g x| ≤ K * |x' - x| := h x' x
    _ ≤ K * (ε / (K + 1)) := by gcongr
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- **The analytic step.**  A function bi-Lipschitz with constants `L, 2L`, `2 ≤ L ℓ ≤ 4`, has
fractional part at least `1/2` on a subinterval of length `ℓ/64` of any interval of length `ℓ`. -/
theorem step_exists {g : ℝ → ℝ} {L ℓ u : ℝ} (hℓ : 0 < ℓ) (hL2 : 2 ≤ L * ℓ) (hL4 : L * ℓ ≤ 4)
    (hlow : ∀ x x', L * |x - x'| ≤ |g x - g x'|)
    (hup : ∀ x x', |g x - g x'| ≤ 2 * L * |x - x'|) :
    ∃ v, u ≤ v ∧ v + ℓ / 64 ≤ u + ℓ ∧ ∀ x ∈ Icc v (v + ℓ / 64), 1 / 2 ≤ Int.fract (g x) := by
  have hL : 0 < L := by
    by_contra hL; push Not at hL; nlinarith
  have hc : Continuous g := continuous_of_lip (by linarith) hup
  have hspan : 2 ≤ |g (u + ℓ) - g u| := by
    have := hlow (u + ℓ) u
    rw [show u + ℓ - u = ℓ by ring, abs_of_pos hℓ] at this
    linarith
  -- a point `t0` of the cell where `g` hits `k + 5/8`
  obtain ⟨t0, ht0, k, hk⟩ : ∃ t0 ∈ Icc u (u + ℓ), ∃ k : ℤ, g t0 = k + 5 / 8 := by
    have hsub := intermediate_value_uIcc (a := u) (b := u + ℓ) hc.continuousOn
    have hI : uIcc u (u + ℓ) = Icc u (u + ℓ) := uIcc_of_le (by linarith)
    rcases le_total (g u) (g (u + ℓ)) with hle | hle
    · rw [abs_of_nonneg (show 0 ≤ g (u + ℓ) - g u by linarith)] at hspan
      have hc1 := Int.le_ceil (g u)
      have hc2 := Int.ceil_lt_add_one (g u)
      have hw : (⌈g u⌉ : ℝ) + 5 / 8 ∈ uIcc (g u) (g (u + ℓ)) := by
        rw [uIcc_of_le hle]; constructor <;> linarith
      obtain ⟨t0, ht0, e⟩ := hsub hw
      rw [hI] at ht0
      exact ⟨t0, ht0, ⌈g u⌉, e⟩
    · rw [abs_of_nonpos (show g (u + ℓ) - g u ≤ 0 by linarith)] at hspan
      have hc1 := Int.le_ceil (g (u + ℓ))
      have hc2 := Int.ceil_lt_add_one (g (u + ℓ))
      have hw : (⌈g (u + ℓ)⌉ : ℝ) + 5 / 8 ∈ uIcc (g u) (g (u + ℓ)) := by
        rw [uIcc_of_ge hle]; constructor <;> linarith
      obtain ⟨t0, ht0, e⟩ := hsub hw
      rw [hI] at ht0
      exact ⟨t0, ht0, ⌈g (u + ℓ)⌉, e⟩
  obtain ⟨h0a, h0b⟩ := ht0
  -- near `t0`, the fractional part stays in `[1/2, 3/4]`
  have near : ∀ x, |x - t0| ≤ ℓ / 64 → 1 / 2 ≤ Int.fract (g x) := by
    intro x hx
    have h1 := hup x t0
    have h2 : 2 * L * |x - t0| ≤ 1 / 8 := by
      calc 2 * L * |x - t0| ≤ 2 * L * (ℓ / 64) := by gcongr
        _ ≤ 1 / 8 := by nlinarith
    have hfl : ⌊g x⌋ = k := by
      rw [Int.floor_eq_iff]
      rw [hk] at h1
      constructor <;> cases abs_le.mp (h1.trans h2) <;> linarith
    rw [← Int.self_sub_floor, hfl]
    rw [hk] at h1
    cases abs_le.mp (h1.trans h2)
    linarith
  by_cases hfit : t0 + ℓ / 64 ≤ u + ℓ
  · refine ⟨t0, h0a, hfit, fun x hx => near x ?_⟩
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  · push Not at hfit
    refine ⟨t0 - ℓ / 64, by linarith, by linarith, fun x hx => near x ?_⟩
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

/-- An exponent offset `b` with `2 ≤ 2^b m ≤ 4`. -/
theorem exists_offset {m : ℝ} (hm : 0 < m) :
    ∃ b : ℤ, 2 ≤ (2 : ℝ) ^ b * m ∧ (2 : ℝ) ^ b * m ≤ 4 := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow (inv_pos.mpr hm) (by norm_num : (1 : ℝ) < 2)
  have e2 : (2 : ℝ) ^ (n + 2) = 4 * 2 ^ n := by rw [zpow_add₀ two_ne_zero]; norm_num; ring
  have e1 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [zpow_add₀ two_ne_zero]; norm_num; ring
  have a1 := mul_le_mul_of_nonneg_right h1 hm.le
  have a2 := mul_lt_mul_of_pos_right h2 hm
  rw [inv_mul_cancel₀ hm.ne'] at a1 a2
  rw [e1] at a2
  exact ⟨n + 2, by rw [e2]; linarith, by rw [e2]; linarith⟩

section Scheme

variable {f : ℕ → ℝ → ℝ} {b : ℕ → ℤ}

theorem keep_spec (hk : ∀ s u, ∃ v, Kept f b s u v) (s : ℕ) (u : ℝ) :
    Kept f b s u (keep f b s u) := by
  unfold keep
  rw [dif_pos (hk s u)]
  exact (hk s u).choose_spec

theorem left_succ_ge (_hk : ∀ s u, ∃ v, Kept f b s u v) (ω : ℕ → Bool) (s : ℕ) :
    keep f b s (left f b ω s) ≤ left f b ω (s + 1) ∧
      left f b ω (s + 1) + len (s + 1) ≤ keep f b s (left f b ω s) + len s / 64 := by
  have hl := len_pos (s + 1)
  have e := len_succ s
  simp only [left]
  split_ifs <;> constructor <;> linarith

theorem left_step (hk : ∀ s u, ∃ v, Kept f b s u v) (ω : ℕ → Bool) (s : ℕ) :
    left f b ω s ≤ left f b ω (s + 1) ∧
      left f b ω (s + 1) + len (s + 1) ≤ left f b ω s + len s := by
  obtain ⟨k1, k2, -⟩ := keep_spec hk s (left f b ω s)
  obtain ⟨l1, l2⟩ := left_succ_ge hk ω s
  constructor <;> linarith

theorem left_mono (hk : ∀ s u, ∃ v, Kept f b s u v) (ω : ℕ → Bool) {s s' : ℕ} (h : s ≤ s') :
    left f b ω s ≤ left f b ω s' ∧ left f b ω s' + len s' ≤ left f b ω s + len s := by
  induction s', h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ n hn ih =>
    obtain ⟨a1, a2⟩ := left_step hk ω n
    constructor <;> linarith [ih.1, ih.2]

theorem point_mem (hk : ∀ s u, ∃ v, Kept f b s u v) (ω : ℕ → Bool) (s : ℕ) :
    left f b ω s ≤ point f b ω ∧ point f b ω ≤ left f b ω s + len s := by
  have hbdd : BddAbove (range (left f b ω)) := by
    refine ⟨left f b ω 0 + len 0, ?_⟩
    rintro _ ⟨j, rfl⟩
    have := (left_mono hk ω (Nat.zero_le j)).2
    linarith [len_pos j]
  refine ⟨le_ciSup hbdd s, ciSup_le fun j => ?_⟩
  rcases le_total j s with hj | hj
  · linarith [(left_mono hk ω hj).1, len_pos s]
  · linarith [(left_mono hk ω hj).2, len_pos j]

theorem point_digit (hk : ∀ s u, ∃ v, Kept f b s u v) (ω : ℕ → Bool) (s : ℕ)
    (hs : 0 ≤ pos b s) :
    1 / 2 ≤ Int.fract ((2 : ℝ) ^ (pos b s).toNat * f (sched s) (point f b ω)) := by
  obtain ⟨-, -, k3⟩ := keep_spec hk s (left f b ω s)
  obtain ⟨l1, l2⟩ := left_succ_ge hk ω s
  obtain ⟨p1, p2⟩ := point_mem hk ω (s + 1)
  exact k3 hs _ ⟨by linarith, by linarith⟩

theorem left_agree (ω ω' : ℕ → Bool) {s : ℕ} (h : ∀ j < s, ω j = ω' j) :
    ∀ j ≤ s, left f b ω j = left f b ω' j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [left]
    rw [ih (by omega), h j (by omega)]

theorem point_injective (hk : ∀ s u, ∃ v, Kept f b s u v) : Function.Injective (point f b) := by
  intro ω ω' heq
  by_contra hne
  have hex : ∃ s, ω s ≠ ω' s := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  classical
  let s := Nat.find hex
  have hs : ω s ≠ ω' s := Nat.find_spec hex
  have hmin : ∀ j < s, ω j = ω' j := fun j hj => by
    have := Nat.find_min hex hj; push Not at this; exact this
  have hagree := left_agree (f := f) (b := b) ω ω' hmin s le_rfl
  have p := point_mem hk ω (s + 1)
  have p' := point_mem hk ω' (s + 1)
  have hl := len_pos (s + 1)
  simp only [left] at p p'
  rw [hagree] at p
  rw [heq] at p
  cases hω : ω s <;> cases hω' : ω' s <;> simp_all <;> linarith

end Scheme

/-- Cantor's diagonal argument. -/
theorem not_countable_nat_bool (h : Countable (ℕ → Bool)) : False := by
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun n => !(g n n)
  have := congrFun hn n
  cases h' : g n n <;> simp [h'] at this

/-- **The abstract Cantor lemma.**  For countably many functions, each bi-Lipschitz with
constants `m i` and `2 m i`, uncountably many `t` give every `f i t` bounded zero runs. -/
@[blueprint (title := "Bi-Lipschitz families: uncountably many common bounded-run points")]
theorem cantor (f : ℕ → ℝ → ℝ) (m : ℕ → ℝ) (hm : ∀ i, 0 < m i)
    (hf : ∀ i x x', m i * |x - x'| ≤ |f i x - f i x'| ∧ |f i x - f i x'| ≤ 2 * m i * |x - x'|) :
    ¬ {t | ∀ i, BoundedZeroRuns (f i t)}.Countable := by
  choose b hb using fun i => exists_offset (hm i)
  have hk : ∀ s u, ∃ v, Kept f b s u v := by
    intro s u
    by_cases hs : 0 ≤ pos b s
    · set i := sched s
      set n := (pos b s).toNat
      have hpow : (2 : ℝ) ^ n * len s = (2 : ℝ) ^ b i := by
        have : ((n : ℕ) : ℤ) = 8 * s + b i := Int.toNat_of_nonneg hs
        rw [← zpow_natCast, this, zpow_add₀ two_ne_zero, len, zpow_mul]
        norm_num
        rw [show (256 : ℝ) ^ s * 2 ^ b i * (1 / 256) ^ s = (256 * (1 / 256)) ^ s * 2 ^ b i by
          rw [mul_pow]; ring]
        norm_num
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      obtain ⟨v, v1, v2, v3⟩ := step_exists (g := fun x => (2 : ℝ) ^ n * f i x)
        (L := (2 : ℝ) ^ n * m i) (u := u) (len_pos s)
        (by rw [mul_right_comm, hpow]; exact (hb i).1)
        (by rw [mul_right_comm, hpow]; exact (hb i).2)
        (fun x x' => by
          rw [← mul_sub, abs_mul, abs_of_pos h2n, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hf i x x').1 h2n.le)
        (fun x x' => by
          rw [← mul_sub, abs_mul, abs_of_pos h2n]
          calc (2 : ℝ) ^ n * |f i x - f i x'| ≤ 2 ^ n * (2 * m i * |x - x'|) :=
                mul_le_mul_of_nonneg_left (hf i x x').2 h2n.le
            _ = 2 * (2 ^ n * m i) * |x - x'| := by ring)
      exact ⟨v, v1, v2, fun _ => v3⟩
    · exact ⟨u, le_rfl, by linarith [len_pos s], fun h => absurd h hs⟩
  intro hcount
  have hmem : ∀ ω, point f b ω ∈ {t | ∀ i, BoundedZeroRuns (f i t)} := by
    intro ω i
    set S0 := (b i).natAbs
    refine boundedZeroRuns_of_window (8 * S0 + 8 * 2 ^ (i + 2) + 8 + S0) fun n => ?_
    obtain ⟨s, hs1, hs2, hs3⟩ := sched_window i (S0 + n / 8 + 1)
    have hpos : pos b s = 8 * s + b i := by rw [pos, hs3]
    have hnn : 0 ≤ pos b s := by rw [hpos]; omega
    refine ⟨(pos b s).toNat, ?_, ?_, ?_⟩
    · rw [hpos]; omega
    · rw [hpos]; omega
    · have := point_digit hk ω s hnn
      rw [hs3] at this
      exact digitOf_eq_one this
  have hinj := point_injective hk (f := f) (b := b)
  have : Countable (ℕ → Bool) := by
    have := hcount.to_subtype
    exact Function.Injective.countable (f := fun ω => (⟨point f b ω, hmem ω⟩ :
      {t | ∀ i, BoundedZeroRuns (f i t)})) (fun ω ω' h => hinj (congrArg Subtype.val h))
  exact not_countable_nat_bool this

/-! ## 3. Algebra -/

/-- `F_P(x, z) = Σ_j c_j(x) z^j` for `P = Σ_j c_j Y^j ∈ ℚ[X][Y]`. -/
noncomputable def ev (P : ℚ[X][X]) (x z : ℝ) : ℝ := eval₂ (aeval x).toRingHom z P

/-- The partial derivative in the inner variable `X`. -/
noncomputable def PX (P : ℚ[X][X]) : ℚ[X][X] :=
  ∑ j ∈ Finset.range (P.natDegree + 1), monomial j (derivative (P.coeff j))

theorem coeff_PX (P : ℚ[X][X]) (j : ℕ) : (PX P).coeff j = derivative (P.coeff j) := by
  unfold PX
  rw [finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simp at h; omega), derivative_zero]

theorem natDegree_PX_le (P : ℚ[X][X]) : (PX P).natDegree ≤ P.natDegree := by
  unfold PX
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (natDegree_monomial_le _).trans (by simp at hj; omega)

theorem ev_eq_sum (P : ℚ[X][X]) (x z : ℝ) {n : ℕ} (hn : P.natDegree < n) :
    ev P x z = ∑ j ∈ Finset.range n, aeval x (P.coeff j) * z ^ j := by
  unfold ev
  rw [eval₂_eq_sum_range' _ hn]
  rfl

theorem ev_C_mul (a : ℚ[X]) (P : ℚ[X][X]) (x z : ℝ) : ev (C a * P) x z = aeval x a * ev P x z := by
  unfold ev; rw [eval₂_mul, eval₂_C]; rfl

theorem ev_sub (P Q : ℚ[X][X]) (x z : ℝ) : ev (P - Q) x z = ev P x z - ev Q x z := by
  unfold ev; rw [eval₂_sub]

theorem hasDerivAt_ev_z (P : ℚ[X][X]) (x z : ℝ) :
    HasDerivAt (ev P x) (ev (derivative P) x z) z := by
  have := (P.map (aeval x).toRingHom).hasDerivAt z
  simp only [eval_map, derivative_map] at this
  exact this

theorem hasDerivAt_ev_x (P : ℚ[X][X]) (x z : ℝ) :
    HasDerivAt (fun x => ev P x z) (ev (PX P) x z) x := by
  have hn : P.natDegree < P.natDegree + 1 := by omega
  have hn' : (PX P).natDegree < P.natDegree + 1 := by have := natDegree_PX_le P; omega
  simp only [ev_eq_sum P _ z hn]
  rw [ev_eq_sum (PX P) x z hn']
  simp only [coeff_PX]
  apply HasDerivAt.fun_sum
  intro j _
  exact ((P.coeff j).hasDerivAt_aeval x).mul_const _

theorem continuous_ev (P : ℚ[X][X]) : Continuous (Function.uncurry (ev P)) := by
  have hn : P.natDegree < P.natDegree + 1 := by omega
  have : Function.uncurry (ev P) =
      fun p : ℝ × ℝ => ∑ j ∈ Finset.range (P.natDegree + 1), aeval p.1 (P.coeff j) * p.2 ^ j := by
    funext p; exact ev_eq_sum P p.1 p.2 hn
  rw [this]
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((P.coeff j).continuous_aeval.comp continuous_fst).mul (continuous_snd.pow j)

/-- Degree comparison behind the Wronskian lemma. -/
theorem natDegree_eq_of_wronskian {p q : ℚ[X]} (hq : q ≠ 0) (hp : p ≠ 0)
    (hn : 1 ≤ q.natDegree) (h : q * derivative p = derivative q * p) :
    p.natDegree = q.natDegree := by
  set a := p.natDegree with ha_def
  set n := q.natDegree with hn_def
  by_cases ha : a = 0
  · exfalso
    have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero ha
    have hd : derivative p = 0 := by rw [hpC, derivative_C]
    rw [hd, mul_zero] at h
    have hq' : derivative q = 0 := by
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact h1
      · exact absurd h1 hp
    rw [derivative_eq_zero] at hq'
    omega
  · have hc := congrArg (fun r => r.coeff (n - 1 + a)) h
    rw [coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le q) le_rfl] at hc
    rw [show n - 1 + a = n + (a - 1) by omega,
      coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_derivative_le p)] at hc
    rw [coeff_derivative, coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ a),
      Nat.sub_add_cancel hn] at hc
    have ca : ((a - 1 : ℕ) : ℚ) + 1 = (a : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ a)
    have cn : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast Nat.sub_add_cancel hn
    rw [ca, cn] at hc
    have hqa : q.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hq
    have hpa : p.coeff a ≠ 0 := leadingCoeff_ne_zero.mpr hp
    have h' : q.coeff n * p.coeff a * ((a : ℚ) - n) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact absurd h1 (mul_ne_zero hqa hpa)
    · have : (a : ℚ) = n := by linarith
      exact_mod_cast this

/-- **Wronskian lemma.**  If `q p' = q' p` with `q ≠ 0`, then `p` is a rational multiple of `q`. -/
theorem eq_C_mul_of_wronskian {p q : ℚ[X]} (hq : q ≠ 0) (h : q * derivative p = derivative q * p) :
    ∃ c : ℚ, p = C c * q := by
  by_cases hn : q.natDegree = 0
  · have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hn
    have hβ : q.coeff 0 ≠ 0 := by
      intro h0; apply hq; rw [hqC, h0, C_0]
    have hd : derivative q = 0 := by rw [hqC, derivative_C]
    rw [hd, zero_mul] at h
    have hp' : derivative p = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 hq
      · exact h1
    refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
    calc p = C (p.coeff 0) := eq_C_of_derivative_eq_zero hp'
      _ = C (p.coeff 0 / q.coeff 0) * C (q.coeff 0) := by rw [← C_mul, div_mul_cancel₀ _ hβ]
      _ = C (p.coeff 0 / q.coeff 0) * q := by rw [← hqC]
  · by_cases hp : p = 0
    · exact ⟨0, by simp [hp]⟩
    · have hdeg := natDegree_eq_of_wronskian hq hp (by omega) h
      refine ⟨p.leadingCoeff / q.leadingCoeff, ?_⟩
      by_contra hne
      have hp1 : p - C (p.leadingCoeff / q.leadingCoeff) * q ≠ 0 := sub_ne_zero.mpr hne
      have h1 : q * derivative (p - C (p.leadingCoeff / q.leadingCoeff) * q) =
          derivative q * (p - C (p.leadingCoeff / q.leadingCoeff) * q) := by
        rw [derivative_sub, derivative_C_mul]
        linear_combination h
      have hdeg1 := natDegree_eq_of_wronskian hq hp1 (by omega) h1
      have hcoef : (p - C (p.leadingCoeff / q.leadingCoeff) * q).coeff q.natDegree = 0 := by
        rw [coeff_sub, coeff_C_mul]
        have e : p.coeff q.natDegree = p.leadingCoeff := by rw [leadingCoeff, hdeg]
        rw [e]
        show p.leadingCoeff - p.leadingCoeff / q.leadingCoeff * q.leadingCoeff = 0
        rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq), sub_self]
      apply hp1
      rw [← leadingCoeff_eq_zero, leadingCoeff, hdeg1, hcoef]

/-- Common denominators in `ℚ(t)`. -/
theorem exists_common_denom (t : ℝ) (S : Finset (IntermediateField.adjoin ℚ ({t} : Set ℝ))) :
    ∃ D : ℚ[X], aeval t D ≠ 0 ∧ ∀ κ ∈ S, ∃ r : ℚ[X], aeval t D * (κ : ℝ) = aeval t r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun κ h => by simp at h⟩
  | insert a S _ ih =>
    obtain ⟨D, hD, hS⟩ := ih
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ (a : ℝ)).mp a.2
    by_cases hs : aeval t s = 0
    · refine ⟨D, hD, fun κ hκ => ?_⟩
      rcases Finset.mem_insert.mp hκ with rfl | hκ
      · exact ⟨0, by rw [hrs, hs, div_zero, mul_zero, map_zero]⟩
      · exact hS κ hκ
    · refine ⟨s * D, by rw [map_mul]; exact mul_ne_zero hs hD, fun κ hκ => ?_⟩
      rcases Finset.mem_insert.mp hκ with rfl | hκ
      · refine ⟨r * D, ?_⟩
        rw [hrs, map_mul, map_mul]
        field_simp
      · obtain ⟨r', hr'⟩ := hS κ hκ
        refine ⟨s * r', ?_⟩
        rw [map_mul, map_mul, mul_assoc, hr']

/-- Clearing denominators: a nonzero `P ∈ ℚ[X][Y]` with `P(t, y) = 0`. -/
theorem exists_poly {t y : ℝ}
    (halg : IsAlgebraic (IntermediateField.adjoin ℚ ({t} : Set ℝ)) y) :
    ∃ P : ℚ[X][X], P ≠ 0 ∧ ev P t y = 0 := by
  classical
  obtain ⟨Q, hQ, hQy⟩ := halg
  set N := Q.natDegree
  obtain ⟨D, hD, hS⟩ := exists_common_denom t ((Finset.range (N + 1)).image Q.coeff)
  have hr : ∀ j, ∃ r : ℚ[X], aeval t D * (Q.coeff j : ℝ) = aeval t r := by
    intro j
    by_cases hj : j < N + 1
    · exact hS _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  choose r hr using hr
  refine ⟨∑ j ∈ Finset.range (N + 1), monomial j (r j), ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun P => P.coeff N) h0
    simp only [finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq',
      Finset.mem_range, coeff_zero] at hc
    rw [if_pos (by omega)] at hc
    have := hr N
    rw [hc, map_zero] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hD h1
    · apply hQ
      rw [← leadingCoeff_eq_zero]
      show Q.coeff N = 0
      exact_mod_cast h1
  · unfold ev
    rw [eval₂_finsetSum]
    simp only [eval₂_monomial]
    have e : aeval y Q = ∑ j ∈ Finset.range (N + 1), (Q.coeff j : ℝ) * y ^ j := by
      rw [aeval_eq_sum_range]; rfl
    calc ∑ j ∈ Finset.range (N + 1), (aeval t).toRingHom (r j) * y ^ j
        = ∑ j ∈ Finset.range (N + 1), aeval t D * ((Q.coeff j : ℝ) * y ^ j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, hr j]; rfl
      _ = aeval t D * aeval y Q := by rw [e, Finset.mul_sum]
      _ = 0 := by rw [hQy, mul_zero]

/-- **Algebra.**  For transcendental `t, y` with `y` algebraic over `ℚ(t)`, a polynomial vanishing
at `(t, y)` with both partial derivatives nonzero there. -/
theorem exists_good_poly {t y : ℝ} (ht : Transcendental ℚ t) (hy : Transcendental ℚ y)
    (halg : IsAlgebraic (IntermediateField.adjoin ℚ ({t} : Set ℝ)) y) :
    ∃ P : ℚ[X][X], ev P t y = 0 ∧ ev (derivative P) t y ≠ 0 ∧ ev (PX P) t y ≠ 0 := by
  classical
  have hex : ∃ d, ∃ P : ℚ[X][X], P ≠ 0 ∧ ev P t y = 0 ∧ P.natDegree = d := by
    obtain ⟨P, hP, hPy⟩ := exists_poly halg
    exact ⟨_, P, hP, hPy, rfl⟩
  obtain ⟨P, hP, hPy, hdeg⟩ := Nat.find_spec hex
  set d := Nat.find hex with hd
  have hmin : ∀ R : ℚ[X][X], R ≠ 0 → ev R t y = 0 → d ≤ R.natDegree := by
    intro R hR hRy
    exact Nat.find_min' hex ⟨R, hR, hRy, rfl⟩
  have htr : ∀ c : ℚ[X], c ≠ 0 → aeval t c ≠ 0 := fun c hc h0 => ht ⟨c, hc, h0⟩
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hd1 : 1 ≤ d := by
    by_contra h1
    have h0 : P.natDegree = 0 := by omega
    have hPy' := hPy
    rw [eq_C_of_natDegree_eq_zero h0] at hPy'
    unfold ev at hPy'
    rw [eval₂_C] at hPy'
    exact htr _ (by rwa [leadingCoeff, h0] at hlc) hPy'
  refine ⟨P, hPy, ?_, ?_⟩
  · intro h0
    have hne : derivative P ≠ 0 := by rw [Ne, derivative_eq_zero]; omega
    have h1 := hmin _ hne h0
    have h2 := natDegree_derivative_lt (p := P) (by omega)
    omega
  · intro h0
    have hRy : ev (C P.leadingCoeff * PX P - C (derivative P.leadingCoeff) * P) t y = 0 := by
      rw [ev_sub, ev_C_mul, ev_C_mul, h0, hPy]; ring
    have hRdeg : (C P.leadingCoeff * PX P - C (derivative P.leadingCoeff) * P).natDegree ≤ d := by
      rw [← hdeg]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (natDegree_PX_le P)
      · exact natDegree_C_mul_le _ _
    have hRd : (C P.leadingCoeff * PX P - C (derivative P.leadingCoeff) * P).coeff d = 0 := by
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_PX, ← hdeg]
      show P.leadingCoeff * derivative P.leadingCoeff -
        derivative P.leadingCoeff * P.leadingCoeff = 0
      ring
    have hR0 : C P.leadingCoeff * PX P - C (derivative P.leadingCoeff) * P = 0 := by
      by_contra hne
      have h1 := hmin _ hne hRy
      have h2 := le_antisymm hRdeg h1
      apply hne
      rw [← leadingCoeff_eq_zero, leadingCoeff, h2, hRd]
    have hw : ∀ j, ∃ c : ℚ, P.coeff j = C c * P.leadingCoeff := by
      intro j
      apply eq_C_mul_of_wronskian hlc
      have := congrArg (fun R => R.coeff j) hR0
      simp only [coeff_sub, coeff_C_mul, coeff_PX, coeff_zero] at this
      linear_combination this
    choose c hc using hw
    have hval : ev P t y =
        aeval t P.leadingCoeff * aeval y (∑ j ∈ Finset.range (d + 1), monomial j (c j)) := by
      rw [ev_eq_sum P t y (n := d + 1) (by omega), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc j, aeval_monomial, map_mul, aeval_C]
      ring
    rw [hPy] at hval
    have hΛ : aeval y (∑ j ∈ Finset.range (d + 1), monomial j (c j)) = 0 := by
      rcases mul_eq_zero.mp hval.symm with h1 | h1
      · exact absurd h1 (htr _ hlc)
      · exact h1
    apply hy
    refine ⟨_, ?_, hΛ⟩
    intro hz
    have hcd : c d = 1 := by
      have h1 := hc d
      have h2 : P.coeff d = P.leadingCoeff := by rw [leadingCoeff, hdeg]
      rw [h2] at h1
      have h3 : (C (c d) - 1) * P.leadingCoeff = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · have h5 : C (c d) = C 1 := by rw [C_1]; linear_combination h4
        exact C_injective h5
      · exact absurd h4 hlc
    have := congrArg (fun Q => Q.coeff d) hz
    simp only [finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq',
      Finset.mem_range, coeff_zero] at this
    rw [if_pos (by omega), hcd] at this
    exact one_ne_zero this

/-! ## 4. A quantitative implicit function theorem -/

/-- `±1`. -/
noncomputable def sgn (σ : Bool) : ℝ := if σ then 1 else -1

/-- Mean value theorem in either order. -/
theorem mvt {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (x x' : ℝ) :
    ∃ ξ ∈ uIcc x x', g x' - g x = g' ξ * (x' - x) := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  rcases lt_trichotomy x x' with h | rfl | h
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope g g' h hc.continuousOn (fun ξ _ => hg ξ)
    refine ⟨ξ, by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
    rw [e, div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  · exact ⟨x, by simp, by ring⟩
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope g g' h hc.continuousOn (fun ξ _ => hg ξ)
    refine ⟨ξ, by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
    rw [e, show x' - x = -(x - x') by ring, mul_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]
    ring

/-- The implicit function theorem when `∂_Y F > 0`. -/
theorem quant_ift_pos {F Fx Fy : ℝ → ℝ → ℝ} {t y : ℝ}
    (hx : ∀ x z, HasDerivAt (fun x => F x z) (Fx x z) x)
    (hz : ∀ x z, HasDerivAt (F x) (Fy x z) z)
    (cx : ContinuousAt (Function.uncurry Fx) (t, y))
    (cy : ContinuousAt (Function.uncurry Fy) (t, y))
    (h0 : F t y = 0) (hα : Fx t y ≠ 0) (hβ : 0 < Fy t y) :
    ∃ a b c d m : ℚ, ∃ σ : Bool, (a : ℝ) < t ∧ t < b ∧ (c : ℝ) ≤ y ∧ y ≤ d ∧ 0 < m ∧
      (∀ x ∈ Icc (a : ℝ) b, ∃! z, z ∈ Icc (c : ℝ) d ∧ F x z = 0) ∧
      ∀ x z x' z', x ∈ Icc (a : ℝ) b → x' ∈ Icc (a : ℝ) b → z ∈ Icc (c : ℝ) d →
        z' ∈ Icc (c : ℝ) d → F x z = 0 → F x' z' = 0 → x ≤ x' →
        (m : ℝ) * (x' - x) ≤ sgn σ * (z' - z) ∧ sgn σ * (z' - z) ≤ 2 * m * (x' - x) := by
  set α := Fx t y with hα_def
  set β := Fy t y with hβ_def
  have hαp : 0 < |α| := abs_pos.mpr hα
  obtain ⟨δ1, hδ1, H1⟩ := Metric.continuousAt_iff.mp cx (|α| / 10) (by positivity)
  obtain ⟨δ2, hδ2, H2⟩ := Metric.continuousAt_iff.mp cy (β / 10) (by positivity)
  set δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have box : ∀ x z, |x - t| < δ → |z - y| < δ →
      |Fx x z - α| < |α| / 10 ∧ |Fy x z - β| < β / 10 := by
    intro x z h1 h2
    have hd : dist (x, z) (t, y) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2
    constructor
    · have := H1 (hd.trans_le (min_le_left _ _)); rwa [Real.dist_eq] at this
    · have := H2 (hd.trans_le (min_le_right _ _)); rwa [Real.dist_eq] at this
  -- the `z`-box
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show y - δ / 2 < y by linarith)
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show y < y + δ / 2 by linarith)
  have zbox : ∀ z ∈ Icc (c : ℝ) d, |z - y| < δ := fun z hz => by
    rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]
  -- `F` increases in `z` across the box
  have Fy_lb : ∀ x z, |x - t| < δ → z ∈ Icc (c : ℝ) d → 9 / 10 * β < Fy x z := by
    intro x z h1 h2
    have := (abs_lt.mp (box x z h1 (zbox z h2)).2).1
    linarith
  have Fx_abs : ∀ x z, |x - t| < δ → z ∈ Icc (c : ℝ) d → |Fx x z| ≤ 2 * |α| := by
    intro x z h1 h2
    have hb := box x z h1 (zbox z h2)
    have h3 := abs_sub_abs_le_abs_sub (Fx x z) α
    linarith [hb.1]
  have uIcc_sub : ∀ {p q r s : ℝ}, p ∈ Icc r s → q ∈ Icc r s → uIcc p q ⊆ Icc r s :=
    fun hp hq => uIcc_subset_Icc hp hq
  have hcd : (c : ℝ) ≤ d := by linarith
  have hcmem : (c : ℝ) ∈ Icc (c : ℝ) d := ⟨le_rfl, hcd⟩
  have hdmem : (d : ℝ) ∈ Icc (c : ℝ) d := ⟨hcd, le_rfl⟩
  have hymem : y ∈ Icc (c : ℝ) d := ⟨by linarith, by linarith⟩
  have ht0 : |t - t| < δ := by simp [hδ]
  set γ := 9 / 10 * β * min ((d : ℝ) - y) (y - c) with hγ
  have hγp : 0 < γ := by
    have : 0 < min ((d : ℝ) - y) (y - c) := lt_min (by linarith) (by linarith)
    positivity
  have Ftd : γ ≤ F t d := by
    obtain ⟨η, hη, e⟩ := mvt (hz t) y d
    have hl := Fy_lb t η ht0 (uIcc_sub hymem hdmem hη)
    rw [h0, sub_zero] at e
    rw [e, hγ]
    have : min ((d : ℝ) - y) (y - c) ≤ d - y := min_le_left _ _
    nlinarith
  have Ftc : F t c ≤ -γ := by
    obtain ⟨η, hη, e⟩ := mvt (hz t) y c
    have hl := Fy_lb t η ht0 (uIcc_sub hymem hcmem hη)
    rw [h0, sub_zero] at e
    rw [e, hγ]
    have : min ((d : ℝ) - y) (y - c) ≤ y - c := min_le_right _ _
    nlinarith
  -- the `x`-box
  set η' := min (δ / 2) (γ / (4 * |α|)) with hη'
  have hη'p : 0 < η' := lt_min (by linarith) (by positivity)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show t - η' < t by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show t < t + η' by linarith)
  have xbox : ∀ x ∈ Icc (a : ℝ) b, |x - t| < η' := fun x hx => by
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have xboxδ : ∀ x ∈ Icc (a : ℝ) b, |x - t| < δ := fun x hx =>
    (xbox x hx).trans_le ((min_le_left _ _).trans (by linarith))
  have hη'γ : 2 * |α| * η' ≤ γ / 2 := by
    have : η' ≤ γ / (4 * |α|) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have uI : ∀ {p q ξ : ℝ}, ξ ∈ uIcc p q → |ξ - p| ≤ |q - p| := by
    intro p q ξ h
    rw [mem_uIcc] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith)]; linarith [le_abs_self (q - p)]
    · rw [abs_of_nonpos (by linarith)]; linarith [neg_le_abs (q - p)]
  have perturb : ∀ x ∈ Icc (a : ℝ) b, ∀ z ∈ Icc (c : ℝ) d, |F x z - F t z| ≤ γ / 2 := by
    intro x hxm z hz'
    obtain ⟨ξ, hξ, e⟩ := mvt (g := fun x => F x z) (g' := fun x => Fx x z) (fun x => hx x z) t x
    have hξt : |ξ - t| < δ := (uI hξ).trans_lt (xboxδ x hxm)
    rw [e, abs_mul]
    calc |Fx ξ z| * |x - t| ≤ 2 * |α| * η' :=
          mul_le_mul (Fx_abs ξ z hξt hz') (xbox x hxm).le (abs_nonneg _) (by positivity)
      _ ≤ γ / 2 := hη'γ
  have hFd : ∀ x ∈ Icc (a : ℝ) b, 0 < F x d := fun x hx => by
    have := (abs_le.mp (perturb x hx d hdmem)).1
    linarith
  have hFc : ∀ x ∈ Icc (a : ℝ) b, F x c < 0 := fun x hx => by
    have := (abs_le.mp (perturb x hx c hcmem)).2
    linarith
  have huniq : ∀ x ∈ Icc (a : ℝ) b, ∃! z, z ∈ Icc (c : ℝ) d ∧ F x z = 0 := by
    intro x hx
    have hcont : ContinuousOn (F x) (Icc (c : ℝ) d) :=
      fun z _ => (hz x z).continuousAt.continuousWithinAt
    obtain ⟨z, hzmem, hz0⟩ := intermediate_value_Icc hcd hcont ⟨(hFc x hx).le, (hFd x hx).le⟩
    refine ⟨z, ⟨hzmem, hz0⟩, fun w ⟨hwmem, hw0⟩ => ?_⟩
    obtain ⟨η, hη, e⟩ := mvt (hz x) z w
    have hpos := Fy_lb x η (xboxδ x hx) (uIcc_sub hzmem hwmem hη)
    rw [hw0, hz0, sub_zero] at e
    have : w - z = 0 := by
      rcases mul_eq_zero.mp e.symm with h | h
      · linarith
      · exact h
    linarith
  -- the sign and the constant
  obtain ⟨σ, hσ⟩ : ∃ σ : Bool, ∀ A, |A - α| < |α| / 10 →
      9 / 10 * |α| < sgn σ * (-A) ∧ sgn σ * (-A) < 11 / 10 * |α| := by
    rcases lt_or_gt_of_ne hα with hn | hp
    · refine ⟨true, fun A hA => ?_⟩
      have e : sgn true = 1 := by simp [sgn]
      rw [e, one_mul]
      rw [abs_of_neg hn] at hA ⊢
      have := abs_lt.mp hA
      constructor <;> linarith [this.1, this.2]
    · refine ⟨false, fun A hA => ?_⟩
      have e : sgn false = -1 := by simp [sgn]
      rw [e, neg_one_mul, neg_neg]
      rw [abs_of_pos hp] at hA ⊢
      have := abs_lt.mp hA
      constructor <;> linarith [this.1, this.2]
  set ρ := |α| / β with hρ
  have hρp : 0 < ρ := by positivity
  have hρβ : ρ * β = |α| := by rw [hρ]; field_simp
  obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn (show 11 / 18 * ρ < 9 / 11 * ρ by linarith)
  have hmp : (0 : ℝ) < m := by linarith
  have hmβ1 : (m : ℝ) * β < 9 / 11 * |α| := by
    have k := mul_lt_mul_of_pos_right hm2 hβ
    have e : 9 / 11 * ρ * β = 9 / 11 * |α| := by rw [mul_assoc, hρβ]
    linarith
  have hmβ2 : 11 / 18 * |α| < (m : ℝ) * β := by
    have k := mul_lt_mul_of_pos_right hm1 hβ
    have e : 11 / 18 * ρ * β = 11 / 18 * |α| := by rw [mul_assoc, hρβ]
    linarith
  refine ⟨a, b, c, d, m, σ, ha2, hb1, by linarith, by linarith, by exact_mod_cast hmp, huniq, ?_⟩
  intro x z x' z' hx1 hx2 hz1 hz2 e1 e2 hle
  obtain ⟨ξ, hξ, eξ⟩ :=
    mvt (g := fun x => F x z') (g' := fun x => Fx x z') (fun x => hx x z') x x'
  obtain ⟨η, hη, eη⟩ := mvt (hz x) z z'
  have hξmem : ξ ∈ Icc (a : ℝ) b := uIcc_sub hx1 hx2 hξ
  have hηmem : η ∈ Icc (c : ℝ) d := uIcc_sub hz1 hz2 hη
  have hA := hσ (Fx ξ z') (box ξ z' (xboxδ ξ hξmem) (zbox z' hz2)).1
  have hB := abs_lt.mp (box x η (xboxδ x hx1) (zbox η hηmem)).2
  have hsum : Fx ξ z' * (x' - x) + Fy x η * (z' - z) = 0 := by
    linear_combination -eξ - eη + e2 - e1
  have hBp : 0 < Fy x η := by linarith [hB.1]
  have hΔ : 0 ≤ x' - x := by linarith
  have key : Fy x η * (sgn σ * (z' - z)) = sgn σ * (-Fx ξ z') * (x' - x) := by
    linear_combination (sgn σ) * hsum
  have hB2 : Fy x η < 11 / 10 * β := by linarith [hB.2]
  have hB1 : 9 / 10 * β < Fy x η := by linarith [hB.1]
  have hmB1 : (m : ℝ) * Fy x η < 9 / 10 * |α| := by
    have := mul_lt_mul_of_pos_left hB2 hmp
    linarith
  have hmB2 : 11 / 10 * |α| < 2 * m * Fy x η := by
    have := mul_lt_mul_of_pos_left hB1 hmp
    linarith
  constructor
  · have h1 : 0 ≤ (sgn σ * (-Fx ξ z') - m * Fy x η) * (x' - x) :=
      mul_nonneg (by linarith [hA.1]) hΔ
    have h2 : Fy x η * (sgn σ * (z' - z) - m * (x' - x)) =
        (sgn σ * (-Fx ξ z') - m * Fy x η) * (x' - x) := by
      linear_combination key
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_pos_of_neg hBp (sub_neg.mpr hcon)
    linarith
  · have h1 : 0 ≤ (2 * m * Fy x η - sgn σ * (-Fx ξ z')) * (x' - x) :=
      mul_nonneg (by linarith [hA.2]) hΔ
    have h2 : Fy x η * (2 * m * (x' - x) - sgn σ * (z' - z)) =
        (2 * m * Fy x η - sgn σ * (-Fx ξ z')) * (x' - x) := by
      linear_combination -key
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_pos_of_neg hBp (sub_neg.mpr hcon)
    linarith

/-- **Quantitative implicit function theorem.**  Near a zero `(t, y)` of `F` with both partial
derivatives nonzero, a rational box in which the zero set is the graph of a signed bi-Lipschitz
branch with constants `m, 2m`. -/
theorem quant_ift {F Fx Fy : ℝ → ℝ → ℝ} {t y : ℝ}
    (hx : ∀ x z, HasDerivAt (fun x => F x z) (Fx x z) x)
    (hz : ∀ x z, HasDerivAt (F x) (Fy x z) z)
    (cx : ContinuousAt (Function.uncurry Fx) (t, y))
    (cy : ContinuousAt (Function.uncurry Fy) (t, y))
    (h0 : F t y = 0) (hα : Fx t y ≠ 0) (hβ : Fy t y ≠ 0) :
    ∃ a b c d m : ℚ, ∃ σ : Bool, (a : ℝ) < t ∧ t < b ∧ (c : ℝ) ≤ y ∧ y ≤ d ∧ 0 < m ∧
      (∀ x ∈ Icc (a : ℝ) b, ∃! z, z ∈ Icc (c : ℝ) d ∧ F x z = 0) ∧
      ∀ x z x' z', x ∈ Icc (a : ℝ) b → x' ∈ Icc (a : ℝ) b → z ∈ Icc (c : ℝ) d →
        z' ∈ Icc (c : ℝ) d → F x z = 0 → F x' z' = 0 → x ≤ x' →
        (m : ℝ) * (x' - x) ≤ sgn σ * (z' - z) ∧ sgn σ * (z' - z) ≤ 2 * m * (x' - x) := by
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · obtain ⟨a, b, c, d, m, σ, h1, h2, h3, h4, h5, h6, h7⟩ :=
      quant_ift_pos (F := fun x z => -F x z) (Fx := fun x z => -Fx x z)
        (Fy := fun x z => -Fy x z) (fun x z => (hx x z).neg) (fun x z => (hz x z).neg)
        cx.neg cy.neg (by simp [h0]) (neg_ne_zero.mpr hα) (by simpa using hneg)
    refine ⟨a, b, c, d, m, σ, h1, h2, h3, h4, h5, fun x hx' => ?_,
      fun x z x' z' a1 a2 a3 a4 a5 a6 a7 => h7 x z x' z' a1 a2 a3 a4 (by simp [a5])
        (by simp [a6]) a7⟩
    simpa using h6 x hx'
  · exact quant_ift_pos hx hz cx cy h0 hα hpos

/-! ## 5. The listed branches -/

/-- Countable data of a listed branch: a polynomial, a rational box, a constant and a sign. -/
structure Branch where
  P : ℚ[X][X]
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  m : ℚ
  σ : Bool

/-- Polynomials over a countable semiring are countable (via coefficient lists). -/
theorem polynomial_countable (R : Type) [Semiring R] [Countable R] : Countable R[X] := by
  refine Function.Injective.countable
    (f := fun p : R[X] => (List.range (p.natDegree + 1)).map p.coeff) ?_
  intro p q h
  have hl := congrArg List.length h
  simp only [List.length_map, List.length_range, Nat.add_right_cancel_iff] at hl
  ext j
  by_cases hj : j < p.natDegree + 1
  · have := congrArg (fun l => l[j]?) h
    simp only [List.getElem?_map, List.getElem?_range, hj, ← hl] at this
    simpa using this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

instance : Countable ℚ[X][X] :=
  haveI := polynomial_countable ℚ
  polynomial_countable ℚ[X]

instance : Countable Branch := by
  have : Function.Injective (fun B : Branch => (B.P, B.a, B.b, B.c, B.d, B.m, B.σ)) := by
    rintro ⟨⟩ ⟨⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    subst h1 h2 h3 h4 h5 h6 h7
    rfl
  exact this.countable

instance : Nonempty Branch := ⟨⟨0, 0, 0, 0, 0, 0, true⟩⟩

/-- The listed branch is genuine: a unique-root box with signed bi-Lipschitz roots. -/
def Good (B : Branch) : Prop :=
  B.a < B.b ∧ 0 < B.m ∧
    (∀ x ∈ Icc (B.a : ℝ) B.b, ∃! z, z ∈ Icc (B.c : ℝ) B.d ∧ ev B.P x z = 0) ∧
    ∀ x z x' z', x ∈ Icc (B.a : ℝ) B.b → x' ∈ Icc (B.a : ℝ) B.b → z ∈ Icc (B.c : ℝ) B.d →
      z' ∈ Icc (B.c : ℝ) B.d → ev B.P x z = 0 → ev B.P x' z' = 0 → x ≤ x' →
      (B.m : ℝ) * (x' - x) ≤ sgn B.σ * (z' - z) ∧ sgn B.σ * (z' - z) ≤ 2 * B.m * (x' - x)

open Classical in
/-- The root in the box. -/
noncomputable def root (B : Branch) (x : ℝ) : ℝ :=
  if h : ∃ z, z ∈ Icc (B.c : ℝ) B.d ∧ ev B.P x z = 0 then h.choose else 0

/-- Clamp into `[a, b]`. -/
noncomputable def clamp (B : Branch) (x : ℝ) : ℝ := max (B.a : ℝ) (min (B.b : ℝ) x)

open Classical in
/-- The listed function: the branch, extended affinely (the identity if the data is bad). -/
noncomputable def fam (B : Branch) (x : ℝ) : ℝ :=
  if Good B then root B (clamp B x) + sgn B.σ * B.m * (x - clamp B x) else x

open Classical in
/-- Its lower Lipschitz constant. -/
noncomputable def mfam (B : Branch) : ℝ := if Good B then (B.m : ℝ) else 1

theorem mfam_pos (B : Branch) : 0 < mfam B := by
  unfold mfam; split_ifs with h
  · exact_mod_cast h.2.1
  · norm_num

theorem fam_lip (B : Branch) (x x' : ℝ) :
    mfam B * |x - x'| ≤ |fam B x - fam B x'| ∧ |fam B x - fam B x'| ≤ 2 * mfam B * |x - x'| := by
  unfold fam mfam
  split_ifs with hG
  · obtain ⟨hab, hm, huniq, hlip⟩ := hG
    have hab' : (B.a : ℝ) ≤ B.b := by exact_mod_cast hab.le
    have hm' : (0 : ℝ) < B.m := by exact_mod_cast hm
    have hcl : ∀ u, clamp B u ∈ Icc (B.a : ℝ) B.b :=
      fun u => ⟨le_max_left _ _, max_le hab' (min_le_left _ _)⟩
    have hroot : ∀ u ∈ Icc (B.a : ℝ) B.b,
        root B u ∈ Icc (B.c : ℝ) B.d ∧ ev B.P u (root B u) = 0 := by
      intro u hu
      have hex : ∃ z, z ∈ Icc (B.c : ℝ) B.d ∧ ev B.P u z = 0 := (huniq u hu).exists
      unfold root
      rw [dif_pos hex]
      exact hex.choose_spec
    have hclm : ∀ u u', u ≤ u' → clamp B u ≤ clamp B u' ∧ clamp B u' - clamp B u ≤ u' - u := by
      intro u u' h
      unfold clamp
      constructor
      · exact max_le_max le_rfl (min_le_min le_rfl h)
      · simp only [max_def, min_def]
        split_ifs <;> linarith
    have hs2 : sgn B.σ * sgn B.σ = 1 := by unfold sgn; split_ifs <;> norm_num
    have hs1 : |sgn B.σ| = 1 := by unfold sgn; split_ifs <;> norm_num
    have signed : ∀ u u', u ≤ u' →
        (B.m : ℝ) * (u' - u) ≤ sgn B.σ * ((root B (clamp B u') + sgn B.σ * B.m * (u' - clamp B u'))
          - (root B (clamp B u) + sgn B.σ * B.m * (u - clamp B u))) ∧
        sgn B.σ * ((root B (clamp B u') + sgn B.σ * B.m * (u' - clamp B u'))
          - (root B (clamp B u) + sgn B.σ * B.m * (u - clamp B u))) ≤ 2 * B.m * (u' - u) := by
      intro u u' h
      obtain ⟨c1, c2⟩ := hclm u u' h
      obtain ⟨r1, r2⟩ := hroot _ (hcl u)
      obtain ⟨r1', r2'⟩ := hroot _ (hcl u')
      obtain ⟨l1, l2⟩ := hlip _ _ _ _ (hcl u) (hcl u') r1 r1' r2 r2' c1
      have e : sgn B.σ * ((root B (clamp B u') + sgn B.σ * B.m * (u' - clamp B u'))
          - (root B (clamp B u) + sgn B.σ * B.m * (u - clamp B u))) =
          sgn B.σ * (root B (clamp B u') - root B (clamp B u)) +
            B.m * ((u' - u) - (clamp B u' - clamp B u)) := by
        linear_combination (B.m * ((u' - clamp B u') - (u - clamp B u))) * hs2
      rw [e]
      have := mul_le_mul_of_nonneg_left c2 hm'.le
      constructor <;> nlinarith
    have habs : ∀ u u', u ≤ u' →
        |(root B (clamp B u') + sgn B.σ * B.m * (u' - clamp B u'))
          - (root B (clamp B u) + sgn B.σ * B.m * (u - clamp B u))| =
        sgn B.σ * ((root B (clamp B u') + sgn B.σ * B.m * (u' - clamp B u'))
          - (root B (clamp B u) + sgn B.σ * B.m * (u - clamp B u))) := by
      intro u u' h
      obtain ⟨l1, -⟩ := signed u u' h
      rw [← abs_of_nonneg (show (0 : ℝ) ≤ sgn B.σ * _ from le_trans (by nlinarith) l1),
        abs_mul, hs1, one_mul]
    rcases le_total x x' with h | h
    · rw [abs_sub_comm (root B (clamp B x) + sgn B.σ * B.m * (x - clamp B x)), habs x x' h,
        abs_sub_comm x x', abs_of_nonneg (by linarith : 0 ≤ x' - x)]
      exact signed x x' h
    · rw [habs x' x h, abs_of_nonneg (by linarith : 0 ≤ x - x')]
      exact signed x' x h
  · constructor <;> linarith [abs_nonneg (x - x')]

/-- **Coverage.**  Every transcendental `y` algebraic over `ℚ(t)`, `t` transcendental, is the value
at `t` of a listed function. -/
theorem coverage {t : ℝ} (ht : Transcendental ℚ t) {y : ℝ}
    (halg : IsAlgebraic (IntermediateField.adjoin ℚ ({t} : Set ℝ)) y)
    (hy : Transcendental ℚ y) : ∃ B : Branch, fam B t = y := by
  obtain ⟨P, h0, hY, hX⟩ := exists_good_poly ht hy halg
  obtain ⟨a, b, c, d, m, σ, ha, hb, hc, hd, hm, huniq, hlip⟩ :=
    quant_ift (F := ev P) (Fx := ev (PX P)) (Fy := ev (derivative P))
      (fun x z => hasDerivAt_ev_x P x z) (fun x z => hasDerivAt_ev_z P x z)
      (continuous_ev _).continuousAt (continuous_ev _).continuousAt h0 hX hY
  let B : Branch := ⟨P, a, b, c, d, m, σ⟩
  have hG : Good B := by
    unfold Good
    exact ⟨by exact_mod_cast ha.trans hb, hm, huniq, hlip⟩
  refine ⟨B, ?_⟩
  have hct : clamp B t = t := by
    unfold clamp
    rw [min_eq_right hb.le, max_eq_right ha.le]
  have hmem : t ∈ Icc (a : ℝ) b := ⟨ha.le, hb.le⟩
  have hex : ∃ z, z ∈ Icc (B.c : ℝ) B.d ∧ ev B.P t z = 0 := ⟨y, ⟨hc, hd⟩, h0⟩
  have hr : root B t = y := by
    unfold root
    rw [dif_pos hex]
    exact (huniq t hmem).unique hex.choose_spec ⟨⟨hc, hd⟩, h0⟩
  unfold fam
  rw [if_pos hG, hct, hr]
  ring

/-! ## 6. Assembly -/

/-- **The transcendental wall, in the kernel.**  Uncountably many transcendental `t` have every
transcendental real algebraic over `ℚ(t)` with bounded runs of zeros. -/
@[blueprint (title := "Algebraic closure of Q(t) with bounded zero runs, uncountably many t")]
theorem algebraicClosureBoundedRuns : AlgebraicClosureBoundedRuns := by
  intro hcount
  obtain ⟨e, he⟩ := exists_surjective_nat Branch
  apply cantor (fun i => fam (e i)) (fun i => mfam (e i)) (fun i => mfam_pos _)
    (fun i => fam_lip (e i))
  refine (hcount.union (Algebraic.countable ℚ ℝ)).mono ?_
  intro t ht
  by_cases hta : IsAlgebraic ℚ t
  · exact Or.inr hta
  · refine Or.inl ⟨hta, fun y hy hyt => ?_⟩
    obtain ⟨B, hB⟩ := coverage hta hy hyt
    obtain ⟨i, rfl⟩ := he B
    rw [← hB]
    exact ht i

end NormalNumbers.SqrtTwoRoutes.AlgClosureRuns
