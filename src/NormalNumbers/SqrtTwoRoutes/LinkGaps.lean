/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.SqrtTwoRoutes.CofiniteLink

/-!
# Liouville bounds the linked runs of an algebraic number (edge E5)

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E5).

`CofiniteLink.eventually_linked_iff`: the `√2 − 1` link holds at every large position iff
`(x + 1)² ∈ 2 + ℤ[1/2]`.  Here is the quantitative version for algebraic `x` outside that family.
A run of linked positions `[u, v)` makes the binary tails of `fract (x²)` and
`1 − fract (2 fract x)` agree there, so `(x + 1)²` has a dyadic approximation with denominator
`2^u` and error below `2^(−v)`.  Liouville's inequality (`exists_pos_real_of_irrational_root`)
then gives `2^v < A · 2^(d u)` for `d` the degree (`linkedRun_bound`).  So an algebraic `x`
cannot carry the link on runs much longer than `(d − 1)` times their onset.  If `(x + 1)²` is a
non-dyadic rational `a / b`, the runs have bounded excess `2^(v − u) < b`
(`linkedRun_bound_rat`, a cross-product bound).  So any `IntermittentSibling F` witness
whose free set `F` has gaps with `v / u → ∞` is transcendental or in the dyadic family.  This is unconditional.  Ridout would improve `d` to
`1 + ε`.  It records a barrier for E5 constructions with sparse free sets; it says nothing about
`√2`, whose `(x + 1)² = 2` is rational.
-/

namespace NormalNumbers.SqrtTwoRoutes.LinkGaps

open NormalNumbers IntermittentLink CofiniteLink Polynomial

/-- One more binary digit: `⌊α 2^(j+1)⌋ = 2 ⌊α 2^j⌋ + digit j`. -/
theorem floor_two_pow_succ {α : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    ⌊α * 2 ^ (j + 1)⌋ = 2 * ⌊α * 2 ^ j⌋ + (digitOf 2 α j : ℤ) := by
  unfold digitOf
  simp only [Nat.cast_ofNat]
  set t := α * (2 : ℝ) ^ j with ht
  have e : α * (2 : ℝ) ^ (j + 1) = 2 * t := by rw [ht, pow_succ]; ring
  rw [e]
  have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have h2 : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
  have k1 : 2 * ⌊t⌋ ≤ ⌊2 * t⌋ := by
    rw [Int.le_floor]; push_cast; linarith
  have k2 : ⌊2 * t⌋ < 2 * ⌊t⌋ + 2 := by
    rw [Int.floor_lt]; push_cast; linarith
  have k0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 (by positivity)
  omega

/-- Equal first `L` binary digits give equal `⌊· 2^L⌋`. -/
theorem floor_eq_of_digits {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∀ L, (∀ j, j < L → digitOf 2 α j = digitOf 2 β j) → ⌊α * 2 ^ L⌋ = ⌊β * 2 ^ L⌋
  | 0, _ => by
    simp only [pow_zero, mul_one]
    rw [Int.floor_eq_zero_iff.2 ⟨hα0, hα1⟩, Int.floor_eq_zero_iff.2 ⟨hβ0, hβ1⟩]
  | L + 1, h => by
    rw [floor_two_pow_succ hα0, floor_two_pow_succ hβ0,
      floor_eq_of_digits hα0 hα1 hβ0 hβ1 L (fun j hj => h j (by omega)), h L (by omega)]

/-- **Agreement on `[u, v)` gives a dyadic approximation**: nonnegative reals whose digits agree at
positions `u ≤ i < v` differ from some `P / 2^u` by less than `2^(−v)`. -/
theorem dyadic_approx_of_run {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) {u v : ℕ} (huv : u ≤ v)
    (h : ∀ i, u ≤ i → i < v → digitOf 2 a i = digitOf 2 w i) :
    ∃ P : ℤ, |(a - w) - P / 2 ^ u| < 1 / 2 ^ v := by
  set α := Int.fract (a * 2 ^ u)
  set β := Int.fract (w * 2 ^ u)
  have hfl := floor_eq_of_digits (α := α) (β := β) (Int.fract_nonneg _) (Int.fract_lt_one _)
    (Int.fract_nonneg _) (Int.fract_lt_one _) (v - u) (fun j hj => by
      show digitOf 2 (Int.fract (a * 2 ^ u)) j = digitOf 2 (Int.fract (w * 2 ^ u)) j
      rw [digitOf_fract_shift ha u j, digitOf_fract_shift hw u j]
      exact h (u + j) (by omega) (by omega))
  refine ⟨⌊a * 2 ^ u⌋ - ⌊w * 2 ^ u⌋, ?_⟩
  set m := ⌊α * 2 ^ (v - u)⌋
  have hu : (0 : ℝ) < 2 ^ u := by positivity
  have hL : (0 : ℝ) < 2 ^ (v - u) := by positivity
  have a1 : (m : ℝ) ≤ α * 2 ^ (v - u) := Int.floor_le _
  have a2 : α * 2 ^ (v - u) < m + 1 := Int.lt_floor_add_one _
  have b1 : (m : ℝ) ≤ β * 2 ^ (v - u) := hfl ▸ Int.floor_le _
  have b2 : β * 2 ^ (v - u) < m + 1 := hfl ▸ Int.lt_floor_add_one _
  have hab : |α - β| < 1 / 2 ^ (v - u) := by
    refine abs_lt.2 ⟨?_, ?_⟩
    · rw [show -(1 / (2 : ℝ) ^ (v - u)) = (-1) / 2 ^ (v - u) by ring, div_lt_iff₀ hL]
      nlinarith
    · rw [lt_div_iff₀ hL]; nlinarith
  have ea : a * 2 ^ u = ⌊a * 2 ^ u⌋ + α := (Int.floor_add_fract _).symm
  have eb : w * 2 ^ u = ⌊w * 2 ^ u⌋ + β := (Int.floor_add_fract _).symm
  have key : (a - w) - ((⌊a * 2 ^ u⌋ - ⌊w * 2 ^ u⌋ : ℤ) : ℝ) / 2 ^ u = (α - β) / 2 ^ u := by
    rw [eq_div_iff hu.ne']
    push_cast
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hu.ne']
    linarith
  rw [key, abs_div, abs_of_pos hu, div_lt_iff₀ hu]
  calc |α - β| < 1 / 2 ^ (v - u) := hab
    _ = 1 / 2 ^ v * 2 ^ u := by
      have e : (2 : ℝ) ^ v = 2 ^ (v - u) * 2 ^ u := by rw [← pow_add, Nat.sub_add_cancel huv]
      rw [e]; field_simp

/-- **Liouville bounds the linked runs**: if `(x + 1)²` is an irrational root of a nonzero
integer polynomial of degree `d`, there is `A > 0` with `2^v < A · 2^(d u)` for every run
`[u, v)` of positions carrying the `√2 − 1` link. -/
theorem linkedRun_bound {x : ℝ} {f : ℤ[X]} (hirr : Irrational ((x + 1) ^ 2)) (f0 : f ≠ 0)
    (froot : eval ((x + 1) ^ 2) (map (algebraMap ℤ ℝ) f) = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ u v, u ≤ v → (∀ i, u ≤ i → i < v → LinkedAt x i) →
      (2 : ℝ) ^ v < A * 2 ^ (f.natDegree * u) := by
  have hx : Irrational x := by
    intro ⟨q, hq⟩; exact hirr ⟨(q + 1) ^ 2, by push_cast; rw [hq]⟩
  obtain ⟨A, hA, hL⟩ := Liouville.exists_pos_real_of_irrational_root hirr f0 froot
  refine ⟨A, hA, fun u v huv hrun => ?_⟩
  set a := Int.fract (x ^ 2)
  set w := 1 - Int.fract (2 * Int.fract x)
  have hw0 : 0 ≤ w := by have := Int.fract_lt_one (2 * Int.fract x); linarith
  obtain ⟨P, hP⟩ := dyadic_approx_of_run (Int.fract_nonneg (x ^ 2)) hw0 huv
    (fun i hi1 hi2 => (linkedAt_iff hx i).1 (hrun i hi1 hi2))
  -- `(x + 1)² = (a − w) + 2 + C`
  set C : ℤ := ⌊x ^ 2⌋ + 2 * ⌊x⌋ + ⌊2 * Int.fract x⌋
  have hdiff : (x + 1) ^ 2 = (a - w) + 2 + C := by
    simp only [a, w, C, Int.fract]; push_cast; ring
  have hu : (0 : ℝ) < 2 ^ u := by positivity
  have hb : ((2 ^ u - 1 : ℕ) : ℝ) + 1 = 2 ^ u := by
    have : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    push_cast [Nat.cast_sub this]; ring
  have h1 := hL (P + (2 + C) * 2 ^ u) (2 ^ u - 1)
  rw [hb] at h1
  have happ : |(x + 1) ^ 2 - ((P + (2 + C) * 2 ^ u : ℤ) : ℝ) / 2 ^ u| < 1 / 2 ^ v := by
    have : (x + 1) ^ 2 - ((P + (2 + C) * 2 ^ u : ℤ) : ℝ) / 2 ^ u = (a - w) - P / 2 ^ u := by
      rw [hdiff]; push_cast; field_simp; ring
    rw [this]; exact hP
  have hpow : ((2 : ℝ) ^ u) ^ f.natDegree = 2 ^ (f.natDegree * u) := by
    rw [← pow_mul, mul_comm]
  rw [hpow] at h1
  have hv : (0 : ℝ) < 2 ^ v := by positivity
  have hd : (0 : ℝ) < 2 ^ (f.natDegree * u) := by positivity
  rw [lt_div_iff₀ hv] at happ
  calc (2 : ℝ) ^ v ≤ 2 ^ (f.natDegree * u) * (|(x + 1) ^ 2 -
        ((P + (2 + C) * 2 ^ u : ℤ) : ℝ) / 2 ^ u| * A) * 2 ^ v := by nlinarith
    _ < A * 2 ^ (f.natDegree * u) := by nlinarith [abs_nonneg ((x + 1) ^ 2 -
        ((P + (2 + C) * 2 ^ u : ℤ) : ℝ) / 2 ^ u)]

/-- **The rational non-dyadic case** (a cross-product bound): if `(x + 1)² = a / b` is
not a dyadic rational, every linked run satisfies `2^v < b · 2^u`, so the runs have bounded
excess `v − u < log₂ b`. -/
theorem linkedRun_bound_rat {x : ℝ} (hx : Irrational x) {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hq : (x + 1) ^ 2 = a / b) (hnd : ∀ (P : ℤ) (u : ℕ), a * 2 ^ u ≠ P * b) :
    ∀ u v, u ≤ v → (∀ i, u ≤ i → i < v → LinkedAt x i) → (2 : ℝ) ^ v < b * 2 ^ u := by
  intro u v huv hrun
  set a' := Int.fract (x ^ 2)
  set w := 1 - Int.fract (2 * Int.fract x)
  have hw0 : 0 ≤ w := by have := Int.fract_lt_one (2 * Int.fract x); linarith
  obtain ⟨P, hP⟩ := dyadic_approx_of_run (Int.fract_nonneg (x ^ 2)) hw0 huv
    (fun i hi1 hi2 => (linkedAt_iff hx i).1 (hrun i hi1 hi2))
  set C : ℤ := ⌊x ^ 2⌋ + 2 * ⌊x⌋ + ⌊2 * Int.fract x⌋
  have hdiff : (x + 1) ^ 2 = (a' - w) + 2 + C := by
    simp only [a', w, C, Int.fract]; push_cast; ring
  have hu : (0 : ℝ) < 2 ^ u := by positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set Q : ℤ := P + (2 + C) * 2 ^ u
  have happ : |(a : ℝ) / b - Q / 2 ^ u| < 1 / 2 ^ v := by
    have : (a : ℝ) / b - Q / 2 ^ u = (a' - w) - P / 2 ^ u := by
      rw [← hq, hdiff]; simp only [Q]; push_cast; field_simp; ring
    rw [this]; exact hP
  have hne : a * 2 ^ u - Q * b ≠ 0 := sub_ne_zero.2 (hnd Q u)
  have hge : (1 : ℝ) ≤ |((a * 2 ^ u - Q * b : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have e : (a : ℝ) / b - Q / 2 ^ u = ((a * 2 ^ u - Q * b : ℤ) : ℝ) / (b * 2 ^ u) := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < b * 2 ^ u)] at happ
  have hv : (0 : ℝ) < 2 ^ v := by positivity
  rw [div_lt_div_iff₀ (by positivity) hv] at happ
  nlinarith

end NormalNumbers.SqrtTwoRoutes.LinkGaps
