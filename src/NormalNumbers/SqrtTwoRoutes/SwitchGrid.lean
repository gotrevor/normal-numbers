/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.LegalPrefixDifferences
import NormalNumbers.SqrtTwoRoutes.FibWitness

/-!
# Reusable binary switches: an affine near-dyadic grid of fibbinary phases

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

For any irrational `ξ`, any targets `c t` and any `ε > 0`, there are `L` switches: legal pairs
`(a t, b t)` placed at disjoint bit positions `u t`, one zero separator apart, such that every
choice `S` of upper alternatives gives a fibbinary
`val S = Σ_{t < L} (if t ∈ S then a t else b t) 2^(u t) < 2^N`, and each switch moves the phase
by `c t` up to `ε` (mod 1).  The phase of `val S` is then affine in `S`.

* `concat`: a legal block above a zero separator stays legal.
* `approx`: an integer multiple of an irrational is within `ε` of any target mod 1 (Dirichlet
  plus rounding).
* `switches`: the switch family, by induction on `L` (each block is sized after its `d`).
* `phase_affine`: `val S ξ ≈ val ∅ ξ + Σ_{t ∈ S} c t` within `|S| ε`, mod 1.
* `grid`: with `c t = 2^t / 2^L`, all `2^L` addresses realize `val ∅ ξ + A / 2^L` within `L ε`.
* `grid_of`, `cover_of_grid`: the grid and arc-hitting steps, shared by both versions.
* `fibCover_irrational`: every arc of width `2^-(m+5)` is met by a fibbinary phase, any irrational
  `ξ`; `fibCoverAt_sqrt`: `∃ n, FibWitness.FibCoverAt n m` at `1/√2`.
* Explicit at `1/√2`: `approx_sqrt`, the quadratic norm bounds the multiplier,
  `|d| ≤ 4 Q^2 2^u`; `mask_bound`, block size `q0 + ⌈u/2⌉ + 2`; `switches_of`, the family under a
  block-size schedule with length budget `R`; `fibCoverAt_explicit`,
  `FibCoverAt ((4m + 31) 2^(m+6)) m`.

**POSITIVE (kernel), elementary, no literature input.**  The output is structured: `m + 6`
reusable switches form one affine approximate dyadic grid, so each target costs `O(m)` binary
decisions once the blocks are fixed.  The irrational version has NO length bound (block sizes
come from density).  At `1/√2` the explicit length is `(4m + 31) 2^(m+6)`.  Compare like
classes: `LinearCutoff.explicit_cover` is the stronger even-bit `CoverAt ((m+7) 2^(11(m+9))) m`,
giving `FibCoverAt` at length `2(m+7) 2^(11(m+9))` only through `fibCover_of_cover`; for
`FibCoverAt` the slope drops from `11` to `1`.  Still exponential in `m`.  OPEN: the ternary
alphabet (three legal labels in AP per block, slope `log_3 2`), and a subexponential length
(conditional via `CofactorCharge`).
-/

namespace NormalNumbers.SqrtTwoRoutes.SwitchGrid

open Finset FibCover LegalPrefixDifferences

/-- **A legal block above a zero separator stays legal.** -/
theorem concat {x y j : ℕ} (hx : x &&& (x >>> 1) = 0) (hy : y &&& (y >>> 1) = 0)
    (hxj : x < 2 ^ j) : (2 ^ (j + 1) * y + x) &&& ((2 ^ (j + 1) * y + x) >>> 1) = 0 := by
  have hx' : x < 2 ^ (j + 1) := lt_of_lt_of_le hxj (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [fib_iff] at hx hy ⊢
  intro i hi
  rw [Nat.testBit_two_pow_mul_add _ hx'] at hi ⊢
  by_cases h1 : i + 1 < j + 1
  · rw [if_pos (by omega)] at hi; rw [if_pos h1]; exact hx i hi
  · by_cases h2 : i < j + 1
    · rw [if_pos h2] at hi
      have : i = j := by omega
      subst this; rw [Nat.testBit_lt_two_pow hxj] at hi; exact absurd hi (by simp)
    · rw [if_neg h2] at hi; rw [if_neg h1]
      have := hy _ hi
      rwa [show i - (j + 1) + 1 = i + 1 - (j + 1) by omega] at this

/-- **Integer multiples of an irrational reach every target mod 1.** -/
theorem approx {ξ : ℝ} (hξ : Irrational ξ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d k : ℤ, |(d : ℝ) * ξ - c - k| ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  obtain ⟨j, q, hq, -, hr⟩ := Real.exists_int_int_abs_mul_sub_le ξ hn0
  set r : ℝ := (q : ℝ) * ξ - j with hrdef
  have hr0 : r ≠ 0 := by
    intro h0
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : ξ = ((j / q : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    exact hξ.ne_rat _ this
  have hrε : |r| ≤ ε := by
    refine hr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  set s : ℤ := round (c / r)
  refine ⟨s * q, s * j, ?_⟩
  have key : ((s * q : ℤ) : ℝ) * ξ - c - ((s * j : ℤ) : ℝ) = r * ((s : ℝ) - c / r) := by
    rw [mul_sub, mul_div_cancel₀ _ hr0, hrdef]; push_cast; ring
  rw [key, abs_mul]
  have h1 : |(s : ℝ) - c / r| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round (c / r)
  have : |r| * |(s : ℝ) - c / r| ≤ |r| * (1 / 2) := by gcongr
  linarith [abs_nonneg r]

private theorem le_mask (k : ℕ) : k ≤ mask k := by
  induction k with
  | zero => simp [mask]
  | succ k ih => rw [mask]; omega

/-- The value of a switch choice `S`. -/
def val (a b u : ℕ → ℕ) (L : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ t ∈ range L, (if t ∈ S then a t else b t) * 2 ^ (u t)

/-- **The switch family.**  Legal pairs `(a t, b t)` at positions `u t`: every choice is
fibbinary below `2^N`, and switch `t` moves the phase by `c t` within `ε`, mod 1. -/
theorem switches {ξ : ℝ} (hξ : Irrational ξ) (c : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ (a b u : ℕ → ℕ) (N : ℕ) (k : ℕ → ℤ),
      (∀ S, val a b u L S < 2 ^ N ∧ val a b u L S &&& (val a b u L S >>> 1) = 0) ∧
      ∀ t < L, |(((a t : ℤ) - b t : ℤ) : ℝ) * 2 ^ (u t) * ξ - c t - k t| ≤ ε := by
  induction L with
  | zero => exact ⟨0, 0, 0, 0, 0, fun S => by simp [val], fun t ht => absurd ht (by omega)⟩
  | succ L ih =>
    obtain ⟨a, b, u, N, k, hval, hph⟩ := ih
    have hξ' : Irrational ((2 ^ (N + 1) : ℕ) * ξ) := hξ.natCast_mul (by positivity)
    obtain ⟨d, kd, hd⟩ := approx hξ' (c L) hε
    obtain ⟨a', b', ha', hb', hfa, hfb, hab⟩ :=
      (difference_iff d.natAbs d).mpr (by
        have := le_mask d.natAbs
        rw [Int.abs_eq_natAbs]; omega)
    refine ⟨fun t => if t = L then a' else a t, fun t => if t = L then b' else b t,
      fun t => if t = L then N + 1 else u t, N + 1 + 2 * d.natAbs,
      fun t => if t = L then kd else k t, ?_, ?_⟩
    · intro S
      have hsplit : val (fun t => if t = L then a' else a t) (fun t => if t = L then b' else b t)
          (fun t => if t = L then N + 1 else u t) (L + 1) S =
          2 ^ (N + 1) * (if L ∈ S then a' else b') + val a b u L S := by
        rw [val, sum_range_succ, val]
        simp only [↓reduceIte]
        rw [add_comm, mul_comm]
        congr 1
        apply sum_congr rfl
        intro t ht
        have : t ≠ L := by have := mem_range.mp ht; omega
        simp [this]
      rw [hsplit]
      obtain ⟨hlt, hfib⟩ := hval S
      have h4 : (4 : ℕ) ^ d.natAbs = 2 ^ (2 * d.natAbs) := by rw [pow_mul]; norm_num
      have hz : (if L ∈ S then a' else b') < 2 ^ (2 * d.natAbs) := by
        split_ifs <;> omega
      have hzf : (if L ∈ S then a' else b') &&& ((if L ∈ S then a' else b') >>> 1) = 0 := by
        split_ifs <;> assumption
      refine ⟨?_, concat hfib hzf hlt⟩
      rw [pow_add 2 (N + 1)]
      have : 2 ^ (N + 1) * (if L ∈ S then a' else b') + 2 ^ (N + 1) ≤
          2 ^ (N + 1) * 2 ^ (2 * d.natAbs) := by
        rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hz
      have : val a b u L S < 2 ^ (N + 1) := lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    · intro t ht
      by_cases htL : t = L
      · subst htL
        simp only [↓reduceIte]
        have hcast : (((a' : ℤ) - b' : ℤ) : ℝ) = d := by exact_mod_cast hab
        rw [hcast]
        push_cast at hd
        convert hd using 2; ring
      · simp only [htL, if_false]
        exact hph t (by omega)

/-- `val S - val ∅` is the sum of the chosen switch differences. -/
theorem val_sub (a b u : ℕ → ℕ) (L : ℕ) (S : Finset ℕ) :
    (val a b u L S : ℤ) = val a b u L ∅ +
      ∑ t ∈ (range L).filter (· ∈ S), ((a t : ℤ) - b t) * 2 ^ (u t) := by
  rw [val, val, sum_filter]
  push_cast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [Finset.notMem_empty, ↓reduceIte]
  split_ifs <;> ring

/-- **The phase is affine in the switch choice**, within `|S| ε` mod 1. -/
theorem phase_affine {ξ : ℝ} (a b u : ℕ → ℕ) (L : ℕ) (c : ℕ → ℝ) {ε : ℝ} (k : ℕ → ℤ)
    (hph : ∀ t < L, |(((a t : ℤ) - b t : ℤ) : ℝ) * 2 ^ (u t) * ξ - c t - k t| ≤ ε)
    (S : Finset ℕ) :
    ∃ K : ℤ, |(val a b u L S : ℝ) * ξ - val a b u L ∅ * ξ -
      ∑ t ∈ (range L).filter (· ∈ S), c t - K| ≤ ((range L).filter (· ∈ S)).card * ε := by
  set T := (range L).filter (· ∈ S)
  refine ⟨∑ t ∈ T, k t, ?_⟩
  have hv : (val a b u L S : ℝ) = val a b u L ∅ +
      ∑ t ∈ T, (((a t : ℤ) - b t : ℤ) : ℝ) * 2 ^ (u t) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (val_sub a b u L S)
    push_cast at this ⊢; exact this
  have : (val a b u L S : ℝ) * ξ - val a b u L ∅ * ξ - ∑ t ∈ T, c t - ((∑ t ∈ T, k t : ℤ) : ℝ) =
      ∑ t ∈ T, ((((a t : ℤ) - b t : ℤ) : ℝ) * 2 ^ (u t) * ξ - c t - k t) := by
    rw [hv]; push_cast; rw [sum_sub_distrib, sum_sub_distrib, add_mul, sum_mul]; ring
  rw [this]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro t ht
  exact hph t (mem_range.mp (mem_filter.mp ht).1)

/-- Every address `A < 2^L` is a sum of distinct powers `2^t`, `t < L`. -/
theorem address (L A : ℕ) (hA : A < 2 ^ L) : ∃ S ⊆ range L, ∑ t ∈ S, 2 ^ t = A := by
  induction L generalizing A with
  | zero => exact ⟨∅, by simp, by simp at hA; simp [hA]⟩
  | succ L ih =>
    by_cases h : A < 2 ^ L
    · obtain ⟨S, hS, hs⟩ := ih A h
      exact ⟨S, hS.trans (range_subset_range.mpr (by omega)), hs⟩
    · rw [pow_succ] at hA
      obtain ⟨S, hS, hs⟩ := ih (A - 2 ^ L) (by omega)
      have hL : L ∉ S := fun h => by simpa using hS h
      refine ⟨insert L S, ?_, ?_⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · simp
        · exact mem_range.mpr (by have := mem_range.mp (hS ht); omega)
      · rw [sum_insert hL, hs]; omega

/-- **Grid from dyadic switches**: with `c t = 2^t / 2^L`, every address `A < 2^L` is
realized within `L ε` of `val ∅ ξ + A / 2^L`, mod 1. -/
theorem grid_of {ξ : ℝ} (a b u : ℕ → ℕ) (L : ℕ) {ε : ℝ} (k : ℕ → ℤ)
    (hph : ∀ t < L, |(((a t : ℤ) - b t : ℤ) : ℝ) * 2 ^ (u t) * ξ - 2 ^ t / 2 ^ L - k t| ≤ ε)
    (hε : 0 ≤ ε) (A : ℕ) (hA : A < 2 ^ L) : ∃ S ⊆ range L, ∃ K : ℤ,
      |(val a b u L S : ℝ) * ξ - val a b u L ∅ * ξ - A / 2 ^ L - K| ≤ L * ε := by
  obtain ⟨S, hS, hs⟩ := address L A hA
  obtain ⟨K, hK⟩ := phase_affine a b u L (fun t => 2 ^ t / 2 ^ L) k hph S
  have hT : (range L).filter (· ∈ S) = S := by
    ext t; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  rw [hT] at hK
  have hsum : ∑ t ∈ S, (2 : ℝ) ^ t / 2 ^ L = A / 2 ^ L := by
    rw [← sum_div]; congr 1; exact_mod_cast hs
  rw [hsum] at hK
  refine ⟨S, hS, K, hK.trans ?_⟩
  have : (S.card : ℝ) ≤ L := by
    have := card_le_card hS; rw [card_range] at this; exact_mod_cast this
  gcongr

/-- **The affine near-dyadic grid.**  `L` switches realize every address: for each `A < 2^L`
some choice has phase within `L ε` of `val ∅ ξ + A / 2^L`, mod 1. -/
theorem grid {ξ : ℝ} (hξ : Irrational ξ) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a b u : ℕ → ℕ) (N : ℕ),
      (∀ S, val a b u L S < 2 ^ N ∧ val a b u L S &&& (val a b u L S >>> 1) = 0) ∧
      ∀ A : ℕ, A < 2 ^ L → ∃ S ⊆ range L, ∃ K : ℤ,
        |(val a b u L S : ℝ) * ξ - val a b u L ∅ * ξ - A / 2 ^ L - K| ≤ L * ε := by
  obtain ⟨a, b, u, N, k, hval, hph⟩ := switches hξ (fun t => 2 ^ t / 2 ^ L) hε L
  exact ⟨a, b, u, N, hval, grid_of a b u L k hph hε.le⟩

/-- **Cover from a grid**: a near-uniform grid of `M ≥ 2^(m+6)` addresses `A / M` (shifted by
`P0`), each realized within `2^-(m+7)`, meets every arc of width `2^-(m+5)`. -/
theorem cover_of_grid {ξ : ℝ} {ι : Type*} (m N M : ℕ) (hM : 2 ^ (m + 6) ≤ M) (v : ι → ℕ)
    (P0 : ℝ) (hval : ∀ i, v i < 2 ^ N ∧ v i &&& (v i >>> 1) = 0)
    (hgrid : ∀ A : ℕ, A < M → ∃ i : ι, ∃ K : ℤ,
      |(v i : ℝ) * ξ - P0 - A / M - K| ≤ 1 / 2 ^ (m + 7)) (x : ℝ) :
    ∃ F : ℕ, F < 2 ^ N ∧ F &&& (F >>> 1) = 0 ∧ ∃ k : ℤ,
      x ≤ (F : ℝ) * ξ + k ∧ (F : ℝ) * ξ + k ≤ x + 1 / 2 ^ (m + 5) := by
  set w : ℝ := 1 / 2 ^ (m + 5) with hw
  have hw0 : 0 < w := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hp : (0 : ℝ) < M := by exact_mod_cast hM0
  have hg : (1 : ℝ) / M ≤ w / 2 := by
    have : (2 : ℝ) ^ (m + 6) ≤ M := by exact_mod_cast hM
    rw [hw, div_le_iff₀ hp]
    have e : (1 : ℝ) / 2 ^ (m + 5) / 2 * 2 ^ (m + 6) = 1 := by
      rw [show (2 : ℝ) ^ (m + 6) = 2 ^ (m + 5) * 2 from pow_succ _ _]; field_simp
    have : (1 : ℝ) / 2 ^ (m + 5) / 2 * 2 ^ (m + 6) ≤ 1 / 2 ^ (m + 5) / 2 * M := by gcongr
    linarith
  have hw4 : (1 : ℝ) / 2 ^ (m + 7) = w / 4 := by
    rw [hw, show m + 7 = m + 5 + 2 by omega, pow_add]; field_simp; norm_num
  set y : ℝ := x + w / 4 + w / 2 - P0 with hy
  set A' : ℤ := ⌊y * M⌋
  set A : ℤ := A' % M
  have h2L : (0 : ℤ) < M := by exact_mod_cast hM0
  have hA0 : 0 ≤ A := Int.emod_nonneg _ h2L.ne'
  have hAL : A < M := Int.emod_lt_of_pos _ h2L
  have hAdec : A' = A + M * (A' / M) := by
    have := Int.emod_add_mul_ediv A' M; linarith
  obtain ⟨i, K, hK⟩ := hgrid A.toNat (by omega)
  obtain ⟨hlt, hfib⟩ := hval i
  refine ⟨v i, hlt, hfib, -K + A' / M, ?_⟩
  have hAt : ((A.toNat : ℕ) : ℝ) = (A : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hA0
  rw [hAt] at hK
  rw [hw4, abs_le] at hK
  have hfl1 : (A' : ℝ) ≤ y * M := Int.floor_le _
  have hfl2 : y * M < A' + 1 := Int.lt_floor_add_one _
  have hAr : (A' : ℝ) = A + M * ((A' / M : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hAdec; push_cast at this ⊢; exact this
  have e1 : (A' : ℝ) / M ≤ y := by rw [div_le_iff₀ hp]; exact hfl1
  have e2 : y - w / 2 < (A' : ℝ) / M := by
    have h1 : y - 1 / M < (A' : ℝ) / M := by
      have : y < ((A' : ℝ) + 1) / M := by rw [lt_div_iff₀ hp]; linarith
      rw [add_div] at this; linarith
    linarith
  have hsplit : (A' : ℝ) / M = A / M + ((A' / M : ℤ) : ℝ) := by
    rw [hAr]; field_simp
  push_cast
  constructor <;> linarith

/-- **Fibbinary phases of any irrational meet every arc of width `2^-(m+5)`**, through the
grid of `m + 6` switches. -/
theorem fibCover_irrational {ξ : ℝ} (hξ : Irrational ξ) (m : ℕ) :
    ∃ N : ℕ, ∀ x : ℝ, ∃ F : ℕ, F < 2 ^ N ∧ F &&& (F >>> 1) = 0 ∧ ∃ k : ℤ,
      x ≤ (F : ℝ) * ξ + k ∧ (F : ℝ) * ξ + k ≤ x + 1 / 2 ^ (m + 5) := by
  have hL0 : (0 : ℝ) < ((m + 6 : ℕ) : ℝ) := by positivity
  obtain ⟨a, b, u, N, hval, hgrid⟩ :=
    grid hξ (m + 6) (ε := 1 / 2 ^ (m + 7) / ((m + 6 : ℕ) : ℝ)) (by positivity)
  refine ⟨N, cover_of_grid m N (2 ^ (m + 6)) le_rfl (val a b u (m + 6))
    ((val a b u (m + 6) ∅ : ℝ) * ξ) hval fun A hA => ?_⟩
  obtain ⟨S, -, K, hK⟩ := hgrid A hA
  refine ⟨S, K, ?_⟩
  push_cast
  refine hK.trans (le_of_eq ?_)
  field_simp

/-- **At `1/√2`: `FibCoverAt n m` holds for some `n`, through the switch grid.** -/
theorem fibCoverAt_sqrt (m : ℕ) : ∃ n, FibWitness.FibCoverAt n m := by
  obtain ⟨N, h⟩ := fibCover_irrational irrational_sqrt_two.inv m
  refine ⟨N, fun x => ?_⟩
  obtain ⟨F, hF, hfib, k, h1, h2⟩ := h x
  exact ⟨F, hF, hfib, k, by rw [div_eq_mul_inv]; exact h1, by rw [div_eq_mul_inv]; exact h2⟩

/-! ### Explicit length at `1/√2`: the quadratic norm bounds every multiplier -/

/-- **Bounded multiplier at `1/√2`.**  At any position `u` and any `Q > 0`, every target is met
within `1/(2(Q+1))` by a multiplier `|d| ≤ 4 Q^2 2^u`: Dirichlet gives `r = q x - j`, and the
norm `X^2 - 2 j^2 = 2 r (X/√2 + j) ≠ 0` (`X = q 2^u`) gives `4 X |r| ≥ 1`. -/
theorem approx_sqrt (u Q : ℕ) (hQ : 0 < Q) (c : ℝ) :
    ∃ d k : ℤ, |d| ≤ 4 * (Q : ℤ) ^ 2 * 2 ^ u ∧
      |(d : ℝ) * (2 ^ u * (√2)⁻¹) - c - k| ≤ 1 / (2 * (Q + 1)) := by
  set x : ℝ := 2 ^ u * (√2)⁻¹ with hxdef
  have hx : Irrational x := by
    have := irrational_sqrt_two.inv.natCast_mul (m := 2 ^ u) (by positivity)
    push_cast at this; exact this
  obtain ⟨j, q, hq, hqQ, hr⟩ := Real.exists_int_int_abs_mul_sub_le x hQ
  set r : ℝ := (q : ℝ) * x - j with hrdef
  have hr0 : r ≠ 0 := by
    intro h0
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : x = ((j / q : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    exact hx.ne_rat _ this
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hspos : 0 < √2 := by positivity
  have hslo : 4 / 3 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hshi : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set X : ℤ := q * 2 ^ u with hXdef
  have hX1 : (1 : ℝ) ≤ X := by
    have : (1 : ℤ) ≤ X := by
      rw [hXdef]; nlinarith [one_le_pow₀ (n := u) (show (1 : ℤ) ≤ 2 by norm_num)]
    exact_mod_cast this
  set y : ℝ := (X : ℝ) / √2 with hydef
  have hyq : (q : ℝ) * x = y := by
    rw [hxdef, hydef, hXdef]; push_cast; rw [div_eq_mul_inv]; ring
  have hy2 : y * √2 = X := by rw [hydef]; field_simp
  have hylo : (X : ℝ) / 2 < y := by nlinarith
  have hyhi : y < 3 / 4 * X := by nlinarith
  have hr2 : |r| ≤ 1 / 2 := by
    refine hr.trans ?_
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hrr : r = y - j := by rw [hrdef, hyq]
  have hjlo : y - 1 / 2 ≤ j := by have := (abs_le.mp hr2).2; linarith
  have hjhi : (j : ℝ) ≤ y + 1 / 2 := by have := (abs_le.mp hr2).1; linarith
  have hnorm : (((X ^ 2 - 2 * j ^ 2 : ℤ)) : ℝ) = 2 * r * (y + j) := by
    have h : y * y = (X : ℝ) ^ 2 / 2 := by
      have : y * y * (√2 * √2) = X ^ 2 := by rw [← hy2]; ring
      rw [hs2] at this; linarith
    push_cast; rw [hrr]; linear_combination (-2) * h
  have hsum_pos : 0 < y + j := by linarith
  have hsum_le : y + j ≤ 2 * X := by linarith
  have hN : X ^ 2 - 2 * j ^ 2 ≠ 0 := by
    intro h0
    have : (((X ^ 2 - 2 * j ^ 2 : ℤ)) : ℝ) = 0 := by rw [h0]; simp
    rw [hnorm] at this
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · exact hr0 h
    · linarith
  have h1 : (1 : ℝ) ≤ |(((X ^ 2 - 2 * j ^ 2 : ℤ)) : ℝ)| := by
    have := Int.one_le_abs hN
    rw [← Int.cast_abs]; exact_mod_cast this
  rw [hnorm, abs_mul, abs_mul, abs_of_pos hsum_pos] at h1
  have hrX : 1 ≤ 4 * X * |r| := by
    have : |(2 : ℝ)| = 2 := by norm_num
    rw [this] at h1; nlinarith [abs_nonneg r]
  have hrpos : 0 < |r| := abs_pos.mpr hr0
  set f : ℝ := Int.fract c with hfdef
  have hf0 : 0 ≤ f := Int.fract_nonneg c
  have hf1 : f < 1 := Int.fract_lt_one c
  set s : ℤ := round (f / r) with hsdef
  have hround : |(s : ℝ) - f / r| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round (f / r)
  have hfr : |f / r| ≤ 4 * X := by
    rw [abs_div, abs_of_nonneg hf0, div_le_iff₀ hrpos]; nlinarith
  have hsR : |(s : ℝ)| < 4 * X + 1 := by
    have : |(s : ℝ)| ≤ |f / r| + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (s : ℝ) (f / r); linarith
    linarith
  have hsZ : |s| ≤ 4 * X := by
    have : ((|s| : ℤ) : ℝ) < ((4 * X + 1 : ℤ) : ℝ) := by push_cast; exact hsR
    have := Int.cast_lt.mp this; omega
  refine ⟨s * q, s * j - ⌊c⌋, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hq]
    have h2u : (0 : ℤ) < 2 ^ u := by positivity
    have hq2 : q * X ≤ (Q : ℤ) * (Q * 2 ^ u) := by
      rw [hXdef]
      exact mul_le_mul hqQ (mul_le_mul_of_nonneg_right hqQ h2u.le) (by positivity)
        (by positivity)
    calc |s| * q ≤ 4 * X * q := mul_le_mul_of_nonneg_right hsZ hq.le
      _ = 4 * (q * X) := by ring
      _ ≤ 4 * ((Q : ℤ) * (Q * 2 ^ u)) := by linarith
      _ = 4 * (Q : ℤ) ^ 2 * 2 ^ u := by ring
  · have key : ((s * q : ℤ) : ℝ) * x - c - ((s * j - ⌊c⌋ : ℤ) : ℝ) = r * ((s : ℝ) - f / r) := by
      rw [mul_sub, mul_div_cancel₀ _ hr0, hfdef, ← Int.self_sub_floor, hrdef]; push_cast; ring
    rw [key, abs_mul]
    calc |r| * |(s : ℝ) - f / r| ≤ |r| * (1 / 2) := by gcongr
      _ ≤ 1 / (Q + 1) * (1 / 2) := by gcongr
      _ = 1 / (2 * (Q + 1)) := by field_simp

private theorem mask_geom (k : ℕ) : 3 * mask k + 1 = 4 ^ k := by
  induction k with
  | zero => simp [mask]
  | succ k ih => rw [mask, pow_succ, ← ih]; omega

/-- The block size `q0 + ⌈u/2⌉ + 2` holds every multiplier `4 · 4^q0 · 2^u`. -/
theorem mask_bound (q0 u : ℕ) : 4 * 4 ^ q0 * 2 ^ u ≤ 2 * mask (q0 + (u + 1) / 2 + 2) := by
  have g := mask_geom (q0 + (u + 1) / 2 + 2)
  have h2 : 2 ^ u ≤ 4 ^ ((u + 1) / 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add, pow_add] at g
  have : 4 ^ q0 * 2 ^ u ≤ 4 ^ q0 * 4 ^ ((u + 1) / 2) := Nat.mul_le_mul_left _ h2
  have hpos : 0 < 4 ^ q0 * 2 ^ u := by positivity
  norm_num at g
  rw [mul_assoc]
  omega

/-- **The switch family with a block-size schedule.**  If at every position `u` each target has
a multiplier fitting a block of `B u` pairs of bits, and `R` dominates the position recursion
`N ↦ N + 1 + 2 B (N + 1)`, then the family has total length at most `R L`. -/
theorem switches_of {ξ : ℝ} (c : ℕ → ℝ) {ε : ℝ} (B R : ℕ → ℕ)
    (H : ∀ u t, ∃ d k : ℤ, |d| ≤ 2 * (mask (B u) : ℤ) ∧ |(d : ℝ) * (2 ^ u * ξ) - c t - k| ≤ ε)
    (hR : ∀ t N, N ≤ R t → N + 1 + 2 * B (N + 1) ≤ R (t + 1)) (L : ℕ) :
    ∃ (a b u : ℕ → ℕ) (N : ℕ) (k : ℕ → ℤ), N ≤ R L ∧
      (∀ S, val a b u L S < 2 ^ N ∧ val a b u L S &&& (val a b u L S >>> 1) = 0) ∧
      ∀ t < L, |(((a t : ℤ) - b t : ℤ) : ℝ) * 2 ^ (u t) * ξ - c t - k t| ≤ ε := by
  induction L with
  | zero =>
    exact ⟨0, 0, 0, 0, 0, Nat.zero_le _, fun S => by simp [val],
      fun t ht => absurd ht (by omega)⟩
  | succ L ih =>
    obtain ⟨a, b, u, N, k, hNR, hval, hph⟩ := ih
    obtain ⟨d, kd, hdB, hd⟩ := H (N + 1) L
    set K := B (N + 1)
    obtain ⟨a', b', ha', hb', hfa, hfb, hab⟩ := (difference_iff K d).mpr hdB
    refine ⟨fun t => if t = L then a' else a t, fun t => if t = L then b' else b t,
      fun t => if t = L then N + 1 else u t, N + 1 + 2 * K,
      fun t => if t = L then kd else k t, hR L N hNR, ?_, ?_⟩
    · intro S
      have hsplit : val (fun t => if t = L then a' else a t) (fun t => if t = L then b' else b t)
          (fun t => if t = L then N + 1 else u t) (L + 1) S =
          2 ^ (N + 1) * (if L ∈ S then a' else b') + val a b u L S := by
        rw [val, sum_range_succ, val]
        simp only [↓reduceIte]
        rw [add_comm, mul_comm]
        congr 1
        apply sum_congr rfl
        intro t ht
        have : t ≠ L := by have := mem_range.mp ht; omega
        simp [this]
      rw [hsplit]
      obtain ⟨hlt, hfib⟩ := hval S
      have h4 : (4 : ℕ) ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
      have hz : (if L ∈ S then a' else b') < 2 ^ (2 * K) := by
        split_ifs <;> omega
      have hzf : (if L ∈ S then a' else b') &&& ((if L ∈ S then a' else b') >>> 1) = 0 := by
        split_ifs <;> assumption
      refine ⟨?_, concat hfib hzf hlt⟩
      rw [pow_add 2 (N + 1)]
      have : 2 ^ (N + 1) * (if L ∈ S then a' else b') + 2 ^ (N + 1) ≤
          2 ^ (N + 1) * 2 ^ (2 * K) := by
        rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hz
      have : val a b u L S < 2 ^ (N + 1) := lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    · intro t ht
      by_cases htL : t = L
      · subst htL
        simp only [↓reduceIte]
        have hcast : (((a' : ℤ) - b' : ℤ) : ℝ) = d := by exact_mod_cast hab
        rw [hcast]
        convert hd using 2; ring
      · simp only [htL, if_false]
        exact hph t (by omega)

/-- **Explicit fibbinary cover at `1/√2`**, elementary and unconditional:
`FibCoverAt ((4m + 31) 2^(m+6)) m`.  Switch `t` sits at `u_(t+1) ≤ 2 u_t + 4m + 31`, block
size `q0 + ⌈u/2⌉ + 2` with `Q = 2^q0`, `q0 = 2m + 12`.  Compare `LinearCutoff.explicit_cover`
(even-bit `CoverAt ((m+7) 2^(11(m+9))) m`, a stronger class). -/
theorem fibCoverAt_explicit (m : ℕ) : FibWitness.FibCoverAt ((4 * m + 31) * 2 ^ (m + 6)) m := by
  set L := m + 6
  set q0 := 2 * m + 12 with hq0
  set C := 2 * q0 + 7 with hC
  set Q : ℕ := 2 ^ q0
  have hQ : 0 < Q := by positivity
  set ε : ℝ := 1 / (2 * (Q + 1))
  have H : ∀ u t, ∃ d k : ℤ, |d| ≤ 2 * (mask (q0 + (u + 1) / 2 + 2) : ℤ) ∧
      |(d : ℝ) * (2 ^ u * (√2)⁻¹) - (fun t : ℕ => (2 : ℝ) ^ t / 2 ^ L) t - k| ≤ ε := by
    intro u t
    obtain ⟨d, k, hd, he⟩ := approx_sqrt u Q hQ ((2 : ℝ) ^ t / 2 ^ L)
    refine ⟨d, k, hd.trans ?_, he⟩
    have hb := mask_bound q0 u
    have hQ4 : (Q : ℤ) ^ 2 = 4 ^ q0 := by
      rw [show (Q : ℤ) = 2 ^ q0 by simp [Q], ← pow_mul, mul_comm, pow_mul]; norm_num
    have : (4 : ℤ) * (Q : ℤ) ^ 2 * 2 ^ u = ((4 * 4 ^ q0 * 2 ^ u : ℕ) : ℤ) := by
      push_cast; rw [hQ4]
    rw [this]; exact_mod_cast hb
  have hR : ∀ t N, N ≤ (2 ^ t - 1) * C →
      N + 1 + 2 * (q0 + (N + 1 + 1) / 2 + 2) ≤ (2 ^ (t + 1) - 1) * C := by
    intro t N hN
    have h2 : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by
      have := Nat.one_le_two_pow (n := t); rw [pow_succ]; omega
    rw [h2]
    obtain ⟨P, hP⟩ : ∃ P, P = (2 ^ t - 1) * C := ⟨_, rfl⟩
    have : (2 * (2 ^ t - 1) + 1) * C = 2 * P + C := by rw [hP]; ring
    rw [this]; rw [← hP] at hN; omega
  obtain ⟨a, b, u, N, k, hNR, hval, hph⟩ :=
    switches_of (ξ := (√2)⁻¹) (fun t => (2 : ℝ) ^ t / 2 ^ L) (ε := ε)
      (fun u => q0 + (u + 1) / 2 + 2) (fun t => (2 ^ t - 1) * C) H hR L
  have hε0 : 0 ≤ ε := by positivity
  have hLε : (L : ℝ) * ε ≤ 1 / 2 ^ (m + 7) := by
    have hnat : (m + 6) * 2 ^ (m + 7) ≤ 2 * (Q + 1) := by
      have h1 : m + 6 < 2 ^ (m + 6) := Nat.lt_two_pow_self
      have : Q = 2 ^ (m + 6) * 2 ^ (m + 6) := by
        rw [← pow_add]; show 2 ^ (2 * m + 12) = _; congr 1; omega
      rw [this, pow_succ]
      nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hnat
  have hcov := cover_of_grid (ξ := (√2)⁻¹) m N (2 ^ L) le_rfl (val a b u L)
    ((val a b u L ∅ : ℝ) * (√2)⁻¹) hval fun A hA => by
    obtain ⟨S, -, K, hK⟩ := grid_of a b u L k hph hε0 A hA
    exact ⟨S, K, by push_cast; exact hK.trans hLε⟩
  intro x
  obtain ⟨F, hF, hfib, kk, h1, h2⟩ := hcov x
  refine ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) ?_), hfib, kk,
    by rw [div_eq_mul_inv]; exact h1, by rw [div_eq_mul_inv]; exact h2⟩
  have hN' : N ≤ (2 ^ L - 1) * C := hNR
  have hb : (2 ^ L - 1) * C ≤ C * 2 ^ L := by
    rw [mul_comm C]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hC' : C = 4 * m + 31 := by omega
  rw [← hC']; exact hN'.trans hb

end NormalNumbers.SqrtTwoRoutes.SwitchGrid
