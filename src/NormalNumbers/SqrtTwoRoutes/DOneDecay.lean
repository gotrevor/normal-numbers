/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CantorOffResonant
import NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence

/-!
# Cantor-mean decay at the denominator-one frequencies `k / √2`

`CantorOffResonant.mean_uniform` covers `h / (d √2)` with odd `d ∤ h`, so it excludes `d = 1`.  This
file covers `d = 1`: `β = k / √2` with `k ≠ 0` an integer.

* `cnorm_lower`: `cnorm (4^j k/√2) ≥ 1/(8·4^j k)` (`TwoFrequencyDivergence.sep_sqrt_two` at
  `q = 4^j k`, `p = 2·round`).
* `cnorm_four`: `cnorm t ≤ 1/8 → 4 cnorm t ≤ cnorm (4 t)`.
* **`window_good`**: if `k ≤ 4^m`, every window `[j₀, 2 j₀ + m]` holds some `j` with
  `1/8 ≤ cnorm (4^j k/√2)`.  A run of bad indices from `j₀` multiplies the norm by `4` per step,
  from at least `1/(8·4^{j₀} k)`, and must stay below `1/8`.
* **`G_lower`**: `k ≤ 4^m`, `m + 1 ≤ 2^a`, `2^n (m+1) ≤ L` give `n ≤ G L (k/√2)` (disjoint windows
  `[2^i(m+1) - (m+1), 2^{i+1}(m+1) - (m+2)]`).
* **`mean_explicit`**: `k ≠ 0`, `|k| ≤ 4^m`, `m + 1 ≤ 2^a`, `a ≤ ℓ`, `L ≠ 0` give
  `‖cantorMean L (k/√2)‖ ≤ cos(π/8)^(ℓ - a)`, `ℓ = log₂ L`.
* **`d_one_decay`** (the target statement): there is `L₀` (here `L₀ = 1`) such that for every
  `L ≥ L₀` and nonzero `k : ℤ` with `|k| ≤ 2^(ℓ/64)`,
  `‖cantorMean L (k/√2)‖ ≤ (1/2)^(ℓ/24)`.

Scope.  This is an elementary consequence of the classical bound `|q√2 - p| ≥ 1/(4q)` (the
quadratic-irrational Liouville bound); nothing here is new.  The bound is only logarithmic in `L`,
while numerically `G L (k/√2)` is linear in `L` (`experiments/d_one_decay_check.py`: `752` of
`1024` factors contract at `k = 1`).  It says nothing about the digits of `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.DOneDecay

open NormalNumbers.SqrtTwoRoutes.CantorOffResonant Finset
open scoped Real

/-- `cnorm (4^j k/√2) ≥ 1/(8·4^j k)`. -/
lemma cnorm_lower {k : ℕ} (hk : 0 < k) (j : ℕ) :
    1 / (8 * ((4 : ℝ) ^ j * k)) ≤ cnorm ((4 : ℝ) ^ j * ((k : ℝ) / √2)) := by
  set q : ℕ := 4 ^ j * k
  have hq : 0 < q := by positivity
  have hqR : (q : ℝ) = (4 : ℝ) ^ j * k := by simp [q]
  set t := (4 : ℝ) ^ j * ((k : ℝ) / √2)
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have ht : t = (q : ℝ) * √2 / 2 := by
    rw [hqR]; simp only [t]; field_simp; rw [hs]
  have hsep := TwoFrequencyDivergence.sep_sqrt_two hq (2 * round t)
  unfold cnorm
  have hkey : t - round t = ((q : ℝ) * √2 - ((2 * round t : ℤ) : ℝ)) / 2 := by
    rw [ht]; push_cast; ring
  rw [hkey, abs_div, abs_two, ← hqR]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc 1 / (8 * (q : ℝ)) = 1 / (4 * q) / 2 := by field_simp; ring
    _ ≤ _ := by gcongr

/-- `cnorm t ≤ 1/8 → 4 cnorm t ≤ cnorm (4 t)`. -/
lemma cnorm_four {t : ℝ} (h : cnorm t ≤ 1 / 8) : 4 * cnorm t ≤ cnorm (4 * t) := by
  unfold cnorm at *
  set r := round t
  set n := round (4 * t)
  by_cases hn : n = 4 * r
  · rw [hn]; push_cast
    rw [show 4 * t - 4 * (r : ℝ) = 4 * (t - r) by ring, abs_mul]; norm_num
  · have h1 : (1 : ℝ) ≤ |(n : ℝ) - 4 * r| := by
      have : (1 : ℤ) ≤ |n - 4 * r| := Int.one_le_abs (sub_ne_zero.2 hn)
      exact_mod_cast this
    have h2 : |4 * t - n| ≥ |(n : ℝ) - 4 * r| - |4 * t - 4 * r| := by
      have := abs_sub_abs_le_abs_sub ((n : ℝ) - 4 * r) (4 * t - 4 * r)
      rw [show (n : ℝ) - 4 * r - (4 * t - 4 * r) = -(4 * t - n) by ring, abs_neg] at this
      linarith
    have h3 : |4 * t - 4 * (r : ℝ)| = 4 * |t - r| := by
      rw [show 4 * t - 4 * (r : ℝ) = 4 * (t - r) by ring, abs_mul]; norm_num
    linarith

/-- A bad run from `j₀` grows: `4^i cnorm(t_{j₀}) ≤ cnorm(t_{j₀+i})`. -/
lemma run_grow (β : ℝ) (j₀ : ℕ) :
    ∀ i : ℕ, (∀ l < i, cnorm ((4 : ℝ) ^ (j₀ + l) * β) < 1 / 8) →
      (4 : ℝ) ^ i * cnorm ((4 : ℝ) ^ j₀ * β) ≤ cnorm ((4 : ℝ) ^ (j₀ + i) * β)
  | 0, _ => by simp
  | i + 1, hb => by
    have ih := run_grow β j₀ i fun l hl => hb l (by omega)
    have hlast := hb i (by omega)
    have h4 := cnorm_four hlast.le
    rw [show (4 : ℝ) ^ (j₀ + (i + 1)) * β = 4 * ((4 : ℝ) ^ (j₀ + i) * β) by ring]
    calc (4 : ℝ) ^ (i + 1) * cnorm ((4 : ℝ) ^ j₀ * β)
        = 4 * ((4 : ℝ) ^ i * cnorm ((4 : ℝ) ^ j₀ * β)) := by ring
      _ ≤ 4 * cnorm ((4 : ℝ) ^ (j₀ + i) * β) := by linarith
      _ ≤ _ := h4

/-- **Every window `[j₀, 2 j₀ + m]` holds a good index**, when `k ≤ 4^m`. -/
theorem window_good {k m : ℕ} (hk : 0 < k) (hkm : k ≤ 4 ^ m) (j₀ : ℕ) :
    ∃ j, j₀ ≤ j ∧ j ≤ 2 * j₀ + m ∧ 1 / 8 ≤ cnorm ((4 : ℝ) ^ j * ((k : ℝ) / √2)) := by
  by_contra hno
  push Not at hno
  set β := (k : ℝ) / √2
  set r := j₀ + m
  have hb : ∀ l < r + 1, cnorm ((4 : ℝ) ^ (j₀ + l) * β) < 1 / 8 :=
    fun l hl => hno (j₀ + l) (by omega) (by omega)
  have hg := run_grow β j₀ r fun l hl => hb l (by omega)
  have hend := hb r (by omega)
  have hlow := cnorm_lower hk j₀
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 : (0 : ℝ) < 4 ^ j₀ := by positivity
  have hlt : (4 : ℝ) ^ r * (1 / (8 * ((4 : ℝ) ^ j₀ * k))) < 1 / 8 := by
    calc (4 : ℝ) ^ r * (1 / (8 * ((4 : ℝ) ^ j₀ * k))) ≤ (4 : ℝ) ^ r * cnorm ((4 : ℝ) ^ j₀ * β) :=
          by gcongr
      _ ≤ _ := hg
      _ < 1 / 8 := hend
  have hlt' : (4 : ℝ) ^ r < (4 : ℝ) ^ j₀ * k := by
    have hpos : (0 : ℝ) < 8 * ((4 : ℝ) ^ j₀ * k) := by positivity
    rw [mul_one_div, div_lt_div_iff₀ hpos (by norm_num)] at hlt
    nlinarith
  have hN : 4 ^ r < 4 ^ j₀ * k := by exact_mod_cast hlt'
  have hN' : 4 ^ j₀ * k ≤ 4 ^ r := by
    calc 4 ^ j₀ * k ≤ 4 ^ j₀ * 4 ^ m := Nat.mul_le_mul_left _ hkm
      _ = 4 ^ r := by rw [← pow_add]
  omega

/-- Window starts `a i = 2^i (m+1) - (m+1)`. -/
def wstart (m i : ℕ) : ℕ := 2 ^ i * (m + 1) - (m + 1)

lemma wstart_add (m i : ℕ) : wstart m i + (m + 1) = 2 ^ i * (m + 1) := by
  unfold wstart
  have : m + 1 ≤ 2 ^ i * (m + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
  omega

lemma wstart_succ (m i : ℕ) : 2 * wstart m i + m + 1 = wstart m (i + 1) := by
  have h1 := wstart_add m i
  have h2 := wstart_add m (i + 1)
  rw [pow_succ] at h2
  have : 2 ^ i * 2 * (m + 1) = 2 * (2 ^ i * (m + 1)) := by ring
  omega

lemma wstart_mono (m : ℕ) {i i' : ℕ} (h : i ≤ i') : wstart m i ≤ wstart m i' := by
  have h1 := wstart_add m i
  have h2 := wstart_add m i'
  have : 2 ^ i * (m + 1) ≤ 2 ^ i' * (m + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)
  omega

/-- **`n ≤ G L (k/√2)`** once `k ≤ 4^m` and `2^n (m+1) ≤ L`. -/
theorem G_lower {k m n L : ℕ} (hk : 0 < k) (hkm : k ≤ 4 ^ m) (hL : 2 ^ n * (m + 1) ≤ L) :
    n ≤ G L ((k : ℝ) / √2) := by
  choose f hf1 hf2 hf3 using fun i => window_good hk hkm (wstart m i)
  have hlt : ∀ i, f i < wstart m (i + 1) := fun i => by have := wstart_succ m i; have := hf2 i; omega
  have hinj : Set.InjOn f (range n : Finset ℕ) := by
    intro i _ i' _ he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hlt i; have := wstart_mono m (show i + 1 ≤ i' by omega); have := hf1 i'; omega
    · have := hlt i'; have := wstart_mono m (show i' + 1 ≤ i by omega); have := hf1 i; omega
  have hmaps : ∀ i ∈ range n, f i ∈ bigSet L ((k : ℝ) / √2) := by
    intro i hi
    rw [mem_range] at hi
    unfold bigSet; rw [mem_filter, mem_range]
    refine ⟨?_, hf3 i⟩
    have h1 := hlt i
    have h2 := wstart_add m (i + 1)
    have h3 : 2 ^ (i + 1) * (m + 1) ≤ 2 ^ n * (m + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi)
    omega
  have := Finset.card_le_card_of_injOn f hmaps hinj
  rw [card_range] at this
  exact this

/-- **Explicit decay**: `k ≠ 0`, `|k| ≤ 4^m`, `m + 1 ≤ 2^a`, `a ≤ log₂ L`, `L ≠ 0` give
`‖cantorMean L (k/√2)‖ ≤ cos(π/8)^(log₂ L - a)`. -/
theorem mean_explicit {k : ℤ} {m a L : ℕ} (hk : k ≠ 0) (hkm : k.natAbs ≤ 4 ^ m)
    (ha : m + 1 ≤ 2 ^ a) (haL : a ≤ Nat.log 2 L) (hL : L ≠ 0) :
    ‖cantorMean L ((k : ℝ) / √2)‖ ≤ Real.cos (π / 8) ^ (Nat.log 2 L - a) := by
  set k' := k.natAbs
  have hk' : 0 < k' := Int.natAbs_pos.2 hk
  have hred : ‖cantorMean L ((k : ℝ) / √2)‖ = ‖cantorMean L ((k' : ℝ) / √2)‖ := by
    rcases Int.natAbs_eq k with e | e
    · have hR : (k : ℝ) = ((k' : ℕ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) e
        simp only [Int.cast_natCast] at this; exact this
      rw [hR]
    · have hR : (k : ℝ) = -((k' : ℕ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) e
        simp only [Int.cast_neg, Int.cast_natCast] at this; exact this
      rw [hR, neg_div, mean_neg]
  rw [hred]
  have hG : Nat.log 2 L - a ≤ G L ((k' : ℝ) / √2) := by
    apply G_lower hk' hkm
    calc 2 ^ (Nat.log 2 L - a) * (m + 1) ≤ 2 ^ (Nat.log 2 L - a) * 2 ^ a := Nat.mul_le_mul_left _ ha
      _ = 2 ^ Nat.log 2 L := by rw [← pow_add, Nat.sub_add_cancel haL]
      _ ≤ L := Nat.pow_log_le_self 2 hL
  exact (mean_norm_le L _).trans
    (pow_le_pow_of_le_one cos_pi_div_eight_nonneg cos_pi_div_eight_le_one hG)

/-- **`DOneDecay`** (exact target form; `L₀ = 1`): for every `L ≥ 1` and nonzero `k : ℤ` with
`|k| ≤ 2^(ℓ/64)`, `ℓ = log₂ L`: `‖cantorMean L (k/√2)‖ ≤ (1/2)^(ℓ/24)`. -/
theorem d_one_decay : ∃ L0 : ℕ, ∀ L ≥ L0, ∀ k : ℤ, k ≠ 0 →
    k.natAbs ≤ 2 ^ (Nat.log 2 L / 64) →
    ‖cantorMean L ((k : ℝ) / √2)‖ ≤ (1 / 2) ^ (Nat.log 2 L / 24) := by
  refine ⟨1, fun L hL k hk hkb => ?_⟩
  set ℓ := Nat.log 2 L
  have hkm : k.natAbs ≤ 4 ^ (ℓ / 64) :=
    hkb.trans (Nat.pow_le_pow_left (by norm_num) _)
  have ha : ℓ / 64 + 1 ≤ 2 ^ (ℓ / 2) := by
    have := Nat.lt_two_pow_self (n := ℓ / 2); omega
  have h := mean_explicit hk hkm ha (Nat.div_le_self ℓ 2) (by omega)
  have hc0 := cos_pi_div_eight_nonneg
  calc ‖cantorMean L ((k : ℝ) / √2)‖ ≤ Real.cos (π / 8) ^ (ℓ - ℓ / 2) := h
    _ ≤ Real.cos (π / 8) ^ (12 * (ℓ / 24)) :=
        pow_le_pow_of_le_one hc0 cos_pi_div_eight_le_one (by omega)
    _ = (Real.cos (π / 8) ^ 12) ^ (ℓ / 24) := by rw [pow_mul]
    _ ≤ (1 / 2) ^ (ℓ / 24) := pow_le_pow_left₀ (by positivity) cos_pi_div_eight_pow _

end NormalNumbers.SqrtTwoRoutes.DOneDecay
