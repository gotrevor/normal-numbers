/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SquareWindow
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Architect

/-!
# Small multiples of `11`-free numbers that land near a multiple of `2^n`

Lane E, lap 22; see `ExceptionCountTwo.lean`, which uses
this file to move the proved mark of the ruler from `2.7` to `2.4`.

Pure arithmetic, no reals.  Let `H ≤ 2^h`, `n = 2h + 8`, `N = 2^n`.  `Near R N k β` says that
`β k` is within `R` of a multiple of `N`.

* `near_card_le`: the pairs `(k, β)` with `k < N` free (no `11`), `1 ≤ β ≤ 2H` and
  `Near (5H) N k β` number at most `260 fib (2h + 7)`.  There are `fib (n + 2) · 2H` pairs in all
  and the window has relative width `10H / N`, so the bound says: on average over the free `k`,
  only a bounded number of multipliers `β ≤ 2H` bring `k` back near `0 (mod N)`.

**Mechanism.**  `β k ≈ p N` says `k / N ≈ p / β`.  Reduce the fraction: `β = s q`, `p = s p₀`,
`gcd (p₀, q) = 1`, so `s |q k - p₀ N| ≤ 5H`.  Sort by `i = ⌊log₂ q⌋` and `u = ⌊log₂ s⌋`
(`i + u ≤ h + 1`).
* `fiber_pair`: two reduced fractions with denominators below `2^(i+1)` differ by more than
  `2^-(2i+2)`, so a free cell of depth `2i + 3` is near at most one of them.  At most
  `fib (2i + 5)` fractions of level `i` are near the free numbers at all.
* `fiber_diam`: the `k` near one fraction with a given `u` lie within `2^(h+4-i-u)` of each
  other, and a window of that length holds at most `2 fib (h + 6 - i - u)` free numbers
  (`card_free_le_of_diam`).
* The sum over `u` is `sumS_le` (a geometric sum against Fibonacci, at most `26 · 2^(h+1-i)`),
  the sum over `i` is `sumT_le` (dominated by the largest denominators, `q ≈ 2H`).

**Weight.**  The gain over the trivial count comes from one fact about rationals and the Cantor
set: distinct fractions of height `≤ Q` are `Q^-2` apart, so only about `Q^(2 log₂ φ)` of them
are within `Q^-2` of the set.  Nothing here consumes a carry.
-/

namespace NormalNumbers.BorelClass.NearZeroCount

open NormalNumbers.BorelClass.SquareWindow

/-- `β k` is within `R` of a multiple of `N`. -/
def Near (R N k β : ℕ) : Prop := ∃ p : ℕ, β * k ≤ p * N + R ∧ p * N ≤ β * k + R

/-- A reduced representation `t = (p₀, q, s)` of a near-multiple: `β = s q`, `gcd (p₀, q) = 1`,
`s |q k - p₀ N| ≤ R`. -/
def IsRep (R N k β : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  β = t.2.2 * t.2.1 ∧ 1 ≤ t.2.2 ∧ 1 ≤ t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
    t.2.2 * (t.2.1 * k) ≤ t.2.2 * (t.1 * N) + R ∧ t.2.2 * (t.1 * N) ≤ t.2.2 * (t.2.1 * k) + R

theorem exists_rep {R N k β : ℕ} (hβ : 1 ≤ β) (h : Near R N k β) : ∃ t, IsRep R N k β t := by
  obtain ⟨p, h1, h2⟩ := h
  have hg : 0 < Nat.gcd β p := Nat.gcd_pos_of_pos_left _ hβ
  have hβe : Nat.gcd β p * (β / Nat.gcd β p) = β := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hpe : Nat.gcd β p * (p / Nat.gcd β p) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨(p / Nat.gcd β p, β / Nat.gcd β p, Nat.gcd β p), hβe.symm, hg, ?_, ?_, ?_, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd hβ (Nat.gcd_dvd_left _ _)) hg
  · exact (Nat.coprime_div_gcd_div_gcd hg).symm
  · show Nat.gcd β p * (β / Nat.gcd β p * k) ≤ Nat.gcd β p * (p / Nat.gcd β p * N) + R
    rw [← mul_assoc, ← mul_assoc, hβe, hpe]; exact h1
  · show Nat.gcd β p * (p / Nat.gcd β p * N) ≤ Nat.gcd β p * (β / Nat.gcd β p * k) + R
    rw [← mul_assoc, ← mul_assoc, hβe, hpe]; exact h2

/-- A bound `s |A - B| ≤ R` survives lowering `s`. -/
theorem scale_down {s t A B R : ℕ} (hts : t ≤ s) (h : s * A ≤ s * B + R) :
    t * A ≤ t * B + R := by
  rcases Nat.le_total A B with hAB | hAB
  · exact (Nat.mul_le_mul_left t hAB).trans (Nat.le_add_right _ _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
    have h2 : t * d ≤ s * d := Nat.mul_le_mul_right d hts
    rw [Nat.mul_add] at h ⊢
    omega

/-- One half of "two nearby fractions with small denominators are equal". -/
theorem cross_le {N R D q₁ q₂ p₁ p₂ k₁ k₂ B : ℕ}
    (hq₁ : q₁ ≤ B) (hq₂ : q₂ ≤ B) (hq₁0 : 1 ≤ q₁) (hq₂0 : 1 ≤ q₂)
    (h₁ : p₁ * N ≤ q₁ * k₁ + R) (h₂ : q₂ * k₂ ≤ p₂ * N + R)
    (hk : k₁ < k₂ + D) (hsize : B * (2 * R) + B * B * D ≤ N) :
    p₁ * q₂ ≤ p₂ * q₁ := by
  by_contra hcon
  push Not at hcon
  have hN : (p₂ * q₁ + 1) * N ≤ p₁ * q₂ * N := Nat.mul_le_mul_right N hcon
  have f1 : p₁ * q₂ * N ≤ q₁ * q₂ * k₁ + q₂ * R := by
    calc p₁ * q₂ * N = q₂ * (p₁ * N) := by ring
      _ ≤ q₂ * (q₁ * k₁ + R) := Nat.mul_le_mul_left _ h₁
      _ = q₁ * q₂ * k₁ + q₂ * R := by ring
  have f2 : q₁ * q₂ * k₂ ≤ p₂ * q₁ * N + q₁ * R := by
    calc q₁ * q₂ * k₂ = q₁ * (q₂ * k₂) := by ring
      _ ≤ q₁ * (p₂ * N + R) := Nat.mul_le_mul_left _ h₂
      _ = p₂ * q₁ * N + q₁ * R := by ring
  have hpos : 1 ≤ q₁ * q₂ := Nat.mul_pos hq₁0 hq₂0
  have f3 : q₁ * q₂ * (k₁ + 1) ≤ q₁ * q₂ * (k₂ + D) := Nat.mul_le_mul_left _ hk
  have f4 : q₂ * R ≤ B * R := Nat.mul_le_mul_right R hq₂
  have f5 : q₁ * R ≤ B * R := Nat.mul_le_mul_right R hq₁
  have f6 : q₁ * q₂ * D ≤ B * B * D := Nat.mul_le_mul_right D (Nat.mul_le_mul hq₁ hq₂)
  nlinarith

theorem eq_of_cross {p₁ q₁ p₂ q₂ : ℕ} (h : p₁ * q₂ = p₂ * q₁) (c₁ : Nat.Coprime p₁ q₁)
    (c₂ : Nat.Coprime p₂ q₂) (hq₁ : 1 ≤ q₁) : p₁ = p₂ ∧ q₁ = q₂ := by
  have d1 : q₁ ∣ q₂ := by
    have : q₁ ∣ p₁ * q₂ := ⟨p₂, by rw [h]; ring⟩
    exact (Nat.Coprime.symm c₁).dvd_of_dvd_mul_left this
  have d2 : q₂ ∣ q₁ := by
    have : q₂ ∣ p₂ * q₁ := ⟨p₁, by rw [← h]; ring⟩
    exact (Nat.Coprime.symm c₂).dvd_of_dvd_mul_left this
  have hq : q₁ = q₂ := Nat.dvd_antisymm d1 d2
  subst hq
  exact ⟨Nat.eq_of_mul_eq_mul_right hq₁ h, rfl⟩

theorem lt_add_of_div_eq {a b d : ℕ} (hd : 0 < d) (h : a / d = b / d) : a < b + d := by
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.mod_lt a hd
  have h3 := Nat.div_add_mod b d
  rw [h] at h1
  omega

/-- **A short window holds few free numbers.**  Free numbers within `2^j` of each other number at
most `2 fib (j + 2)`. -/
theorem card_free_le_of_diam (S : Finset ℕ) (j : ℕ) (hfree : ∀ x ∈ S, Free x)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x < y + 2 ^ j) : S.card ≤ 2 * Nat.fib (j + 2) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set a := S.min' hne with ha
  have haS : a ∈ S := Finset.min'_mem S hne
  have hp : 0 < 2 ^ j := by positivity
  have hmap : ∀ x ∈ S, (x / 2 ^ j - a / 2 ^ j, x % 2 ^ j) ∈ Finset.range 2 ×ˢ F j := by
    intro x hx
    have h1 : a ≤ x := Finset.min'_le S x hx
    have h2 : x < a + 2 ^ j := hd x hx a haS
    have h3 : x / 2 ^ j ≤ (a + 2 ^ j) / 2 ^ j := Nat.div_le_div_right h2.le
    rw [Nat.add_div_right _ hp] at h3
    rw [Finset.mem_product, Finset.mem_range, mem_F]
    exact ⟨by omega, Nat.mod_lt _ hp, (hfree x hx).mod j⟩
  have hinj : Set.InjOn (fun x => (x / 2 ^ j - a / 2 ^ j, x % 2 ^ j)) (S : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    have h1 : a / 2 ^ j ≤ x / 2 ^ j := Nat.div_le_div_right (Finset.min'_le S x hx)
    have h2 : a / 2 ^ j ≤ y / 2 ^ j := Nat.div_le_div_right (Finset.min'_le S y hy)
    have h3 : x / 2 ^ j = y / 2 ^ j := by omega
    have h4 := Nat.div_add_mod x (2 ^ j)
    have h5 := Nat.div_add_mod y (2 ^ j)
    rw [h3, hxy.2] at h4
    omega
  calc S.card ≤ (Finset.range 2 ×ˢ F j).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = 2 * (F j).card := by rw [Finset.card_product, Finset.card_range]
    _ ≤ 2 * Nat.fib (j + 2) := Nat.mul_le_mul_left 2 (card_F_le j)

/-! ## The two sums -/

/-- `∑_{u ≤ v} 2^u fib (v - u + 5) = 26 · 2^v - fib (v + 8)`. -/
theorem sumS (v : ℕ) :
    ∑ u ∈ Finset.range (v + 1), 2 ^ u * Nat.fib (v - u + 5) + Nat.fib (v + 8) = 26 * 2 ^ v := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [Finset.sum_range_succ']
    have e : ∑ u ∈ Finset.range (v + 1), 2 ^ (u + 1) * Nat.fib (v + 1 - (u + 1) + 5) =
        2 * ∑ u ∈ Finset.range (v + 1), 2 ^ u * Nat.fib (v - u + 5) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Nat.add_sub_add_right, pow_succ]; ring
    rw [e]
    have f9 : Nat.fib (v + 1 + 8) = Nat.fib (v + 7) + Nat.fib (v + 8) := Nat.fib_add_two
    have f8 : Nat.fib (v + 8) = Nat.fib (v + 6) + Nat.fib (v + 7) := Nat.fib_add_two
    have e0 : 2 ^ 0 * Nat.fib (v + 1 - 0 + 5) = Nat.fib (v + 6) := by simp
    rw [e0, f9, pow_succ]
    omega

theorem sumS_le (v : ℕ) :
    ∑ u ∈ Finset.range (v + 1), 2 ^ u * Nat.fib (v - u + 5) ≤ 26 * 2 ^ v := by
  have := sumS v; omega

/-- `∑_{i ≤ I} fib (2i + 5) 2^(I - i) ≤ 5 fib (2I + 5)`: the largest denominators dominate. -/
theorem sumT_le (I : ℕ) :
    ∑ i ∈ Finset.range (I + 1), Nat.fib (2 * i + 5) * 2 ^ (I - i) ≤ 5 * Nat.fib (2 * I + 5) := by
  induction I with
  | zero => decide
  | succ I ih =>
    rw [Finset.sum_range_succ]
    have e : ∑ i ∈ Finset.range (I + 1), Nat.fib (2 * i + 5) * 2 ^ (I + 1 - i) =
        2 * ∑ i ∈ Finset.range (I + 1), Nat.fib (2 * i + 5) * 2 ^ (I - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show I + 1 - i = (I - i) + 1 by omega, pow_succ]; ring
    rw [e]
    have f7 : Nat.fib (2 * (I + 1) + 5) = Nat.fib (2 * I + 5) + Nat.fib (2 * I + 6) :=
      Nat.fib_add_two
    have f6 : Nat.fib (2 * I + 6) = Nat.fib (2 * I + 4) + Nat.fib (2 * I + 5) := Nat.fib_add_two
    have f5 : Nat.fib (2 * I + 5) = Nat.fib (2 * I + 3) + Nat.fib (2 * I + 4) := Nat.fib_add_two
    have f4 : Nat.fib (2 * I + 3) ≤ Nat.fib (2 * I + 4) := Nat.fib_le_fib_succ
    have e0 : Nat.fib (2 * (I + 1) + 5) * 2 ^ (I + 1 - (I + 1)) = Nat.fib (2 * (I + 1) + 5) := by
      simp
    rw [e0, f7]
    omega

/-! ## The classification of a near-multiple -/

open Classical in
/-- A chosen reduced representation `(p₀, q, s)`. -/
noncomputable def rep (R N : ℕ) (kb : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if hx : ∃ t, IsRep R N kb.1 kb.2 t then Classical.choose hx else (0, 1, 1)

theorem rep_spec {R N : ℕ} {kb : ℕ × ℕ} (hx : ∃ t, IsRep R N kb.1 kb.2 t) :
    IsRep R N kb.1 kb.2 (rep R N kb) := by
  unfold rep
  split
  · exact Classical.choose_spec _
  · exact absurd hx ‹_›

/-- The pairs `(k, β)`: `k < 2^(2h+8)` free, `1 ≤ β ≤ 2H`, `β k` within `5H` of a multiple of
`2^(2h+8)`. -/
noncomputable def D (h H : ℕ) : Finset (ℕ × ℕ) :=
  letI : DecidablePred fun kb : ℕ × ℕ => Near (5 * H) (2 ^ (2 * h + 8)) kb.1 kb.2 :=
    Classical.decPred _
  ((F (2 * h + 8)) ×ˢ (Finset.Icc 1 (2 * H))).filter
    fun kb => Near (5 * H) (2 ^ (2 * h + 8)) kb.1 kb.2

theorem mem_D {h H : ℕ} {kb : ℕ × ℕ} : kb ∈ D h H ↔
    ((kb.1 < 2 ^ (2 * h + 8) ∧ Free kb.1) ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * H) ∧
      Near (5 * H) (2 ^ (2 * h + 8)) kb.1 kb.2 := by
  unfold D
  simp only [Finset.mem_filter, Finset.mem_product, mem_F, Finset.mem_Icc]

/-- `⌊log₂ q⌋` for the reduced denominator. -/
noncomputable def iOf (h H : ℕ) (kb : ℕ × ℕ) : ℕ :=
  Nat.log 2 (rep (5 * H) (2 ^ (2 * h + 8)) kb).2.1

/-- `⌊log₂ s⌋` for the common factor. -/
noncomputable def uOf (h H : ℕ) (kb : ℕ × ℕ) : ℕ :=
  Nat.log 2 (rep (5 * H) (2 ^ (2 * h + 8)) kb).2.2

/-- The cell of depth `2i + 3` holding `k`. -/
def cOf (h i : ℕ) (kb : ℕ × ℕ) : ℕ := kb.1 / 2 ^ (2 * h + 8 - (2 * i + 3))

theorem data_of_mem {h H : ℕ} (hH : H ≤ 2 ^ h) {kb : ℕ × ℕ} (hkb : kb ∈ D h H) :
    ∃ p q s : ℕ, rep (5 * H) (2 ^ (2 * h + 8)) kb = (p, q, s) ∧
      kb.1 < 2 ^ (2 * h + 8) ∧ Free kb.1 ∧ kb.2 = s * q ∧ 1 ≤ q ∧ Nat.Coprime p q ∧
      2 ^ iOf h H kb ≤ q ∧ q < 2 ^ (iOf h H kb + 1) ∧
      2 ^ uOf h H kb ≤ s ∧ s < 2 ^ (uOf h H kb + 1) ∧
      iOf h H kb + uOf h H kb ≤ h + 1 ∧
      s * (q * kb.1) ≤ s * (p * 2 ^ (2 * h + 8)) + 5 * H ∧
      s * (p * 2 ^ (2 * h + 8)) ≤ s * (q * kb.1) + 5 * H := by
  rw [mem_D] at hkb
  obtain ⟨⟨⟨hlt, hfree⟩, hβ1, hβ2⟩, hnear⟩ := hkb
  have hspec := rep_spec (exists_rep hβ1 hnear)
  have hi : iOf h H kb = Nat.log 2 (rep (5 * H) (2 ^ (2 * h + 8)) kb).2.1 := rfl
  have hu : uOf h H kb = Nat.log 2 (rep (5 * H) (2 ^ (2 * h + 8)) kb).2.2 := rfl
  generalize rep (5 * H) (2 ^ (2 * h + 8)) kb = t at hspec hi hu
  obtain ⟨p, q, s⟩ := t
  obtain ⟨hβ, hs, hq, hcop, ha, hb⟩ := hspec
  simp only at hβ hs hq hcop ha hb hi hu
  have hq1 : 2 ^ iOf h H kb ≤ q := by rw [hi]; exact Nat.pow_log_le_self 2 (by omega)
  have hq2 : q < 2 ^ (iOf h H kb + 1) := by rw [hi]; exact Nat.lt_pow_succ_log_self (by norm_num) q
  have hs1 : 2 ^ uOf h H kb ≤ s := by rw [hu]; exact Nat.pow_log_le_self 2 (by omega)
  have hs2 : s < 2 ^ (uOf h H kb + 1) := by rw [hu]; exact Nat.lt_pow_succ_log_self (by norm_num) s
  refine ⟨p, q, s, rfl, hlt, hfree, hβ, hq, hcop, hq1, hq2, hs1, hs2, ?_, ha, hb⟩
  have h1 : 2 ^ (iOf h H kb + uOf h H kb) ≤ 2 ^ (h + 1) := by
    calc 2 ^ (iOf h H kb + uOf h H kb) = 2 ^ iOf h H kb * 2 ^ uOf h H kb := pow_add _ _ _
      _ ≤ q * s := Nat.mul_le_mul hq1 hs1
      _ = kb.2 := by rw [hβ, mul_comm]
      _ ≤ 2 * H := hβ2
      _ ≤ 2 * 2 ^ h := Nat.mul_le_mul_left 2 hH
      _ = 2 ^ (h + 1) := by rw [pow_succ, mul_comm]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

/-- **One fraction per cell.**  Two near-multiples with the same level `i` and the same cell of
depth `2i + 3` have the same reduced fraction. -/
theorem fiber_pair {h H : ℕ} (hH : H ≤ 2 ^ h) {kb₁ kb₂ : ℕ × ℕ} (h₁ : kb₁ ∈ D h H)
    (h₂ : kb₂ ∈ D h H) (hi : iOf h H kb₁ = iOf h H kb₂)
    (hc : cOf h (iOf h H kb₁) kb₁ = cOf h (iOf h H kb₁) kb₂) :
    (rep (5 * H) (2 ^ (2 * h + 8)) kb₁).1 = (rep (5 * H) (2 ^ (2 * h + 8)) kb₂).1 ∧
      (rep (5 * H) (2 ^ (2 * h + 8)) kb₁).2.1 = (rep (5 * H) (2 ^ (2 * h + 8)) kb₂).2.1 := by
  obtain ⟨p₁, q₁, s₁, hr₁, -, -, hβ₁, hq₁, hcop₁, hq₁a, hq₁b, hs₁a, -, hiu₁, ha₁, hb₁⟩ :=
    data_of_mem hH h₁
  obtain ⟨p₂, q₂, s₂, hr₂, -, -, hβ₂, hq₂, hcop₂, hq₂a, hq₂b, hs₂a, -, hiu₂, ha₂, hb₂⟩ :=
    data_of_mem hH h₂
  rw [hr₁, hr₂]
  rw [← hi] at hq₂a hq₂b hiu₂
  set i := iOf h H kb₁ with hidef
  have hs₁ : 1 ≤ s₁ := le_trans (Nat.one_le_two_pow) hs₁a
  have hs₂ : 1 ≤ s₂ := le_trans (Nat.one_le_two_pow) hs₂a
  have a₁ := scale_down hs₁ ha₁
  have b₁ := scale_down hs₁ hb₁
  have a₂ := scale_down hs₂ ha₂
  have b₂ := scale_down hs₂ hb₂
  simp only [one_mul] at a₁ b₁ a₂ b₂
  have hile : i ≤ h + 1 := by omega
  have hDpos : 0 < 2 ^ (2 * h + 8 - (2 * i + 3)) := by positivity
  unfold cOf at hc
  have k12 := lt_add_of_div_eq hDpos hc
  have k21 := lt_add_of_div_eq hDpos hc.symm
  have hX : 2 ^ (i + 1) * H ≤ 2 ^ (2 * h + 2) := by
    calc 2 ^ (i + 1) * H ≤ 2 ^ (i + 1) * 2 ^ h := Nat.mul_le_mul_left _ hH
      _ = 2 ^ (i + 1 + h) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * h + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e7 : 2 ^ (i + 1) * 2 ^ (i + 1) * 2 ^ (2 * h + 8 - (2 * i + 3)) = 32 * 2 ^ (2 * h + 2) := by
    rw [← pow_add, ← pow_add, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]
    congr 1; omega
  have eN : 2 ^ (2 * h + 8) = 64 * 2 ^ (2 * h + 2) := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
  have hsize : 2 ^ (i + 1) * (2 * (5 * H)) + 2 ^ (i + 1) * 2 ^ (i + 1) *
      2 ^ (2 * h + 8 - (2 * i + 3)) ≤ 2 ^ (2 * h + 8) := by
    rw [e7, eN]
    have : 2 ^ (i + 1) * (2 * (5 * H)) = 10 * (2 ^ (i + 1) * H) := by ring
    omega
  have c1 := cross_le hq₁b.le hq₂b.le hq₁ hq₂ b₁ a₂ k12 hsize
  have c2 := cross_le hq₂b.le hq₁b.le hq₂ hq₁ b₂ a₁ k21 hsize
  exact eq_of_cross (le_antisymm c1 c2) hcop₁ hcop₂ hq₁

/-- **The cells near one fraction.**  With the level `u` of the common factor also fixed, the
free numbers of a fiber lie within `2^(h+4-i-u)` of each other. -/
theorem fiber_diam {h H : ℕ} (hH : H ≤ 2 ^ h) {kb₁ kb₂ : ℕ × ℕ} (h₁ : kb₁ ∈ D h H)
    (h₂ : kb₂ ∈ D h H) (hi : iOf h H kb₁ = iOf h H kb₂)
    (hc : cOf h (iOf h H kb₁) kb₁ = cOf h (iOf h H kb₁) kb₂)
    (hu : uOf h H kb₁ = uOf h H kb₂) :
    kb₁.1 < kb₂.1 + 2 ^ (h + 1 - iOf h H kb₁ - uOf h H kb₁ + 3) := by
  have hpair := fiber_pair hH h₁ h₂ hi hc
  obtain ⟨p₁, q₁, s₁, hr₁, -, -, -, hq₁, -, hq₁a, -, hs₁a, -, hiu₁, ha₁, -⟩ := data_of_mem hH h₁
  obtain ⟨p₂, q₂, s₂, hr₂, -, -, -, -, -, -, -, hs₂a, -, -, -, hb₂⟩ := data_of_mem hH h₂
  rw [hr₁, hr₂] at hpair
  obtain ⟨hp, hq⟩ := hpair
  simp only at hp hq
  subst hp hq
  rw [← hu] at hs₂a
  set i := iOf h H kb₁
  set u := uOf h H kb₁
  have a₁ := scale_down hs₁a ha₁
  have b₂ := scale_down hs₂a hb₂
  by_contra hcon
  push Not at hcon
  set j := h + 1 - i - u + 3 with hj
  have e : 2 ^ u * 2 ^ i * 2 ^ j = 16 * 2 ^ h := by
    rw [← pow_add, ← pow_add, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
    congr 1; omega
  have g1 : 2 ^ u * (q₁ * (kb₂.1 + 2 ^ j)) ≤ 2 ^ u * (q₁ * kb₁.1) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcon)
  have g2 : 2 ^ u * 2 ^ i * 2 ^ j ≤ 2 ^ u * q₁ * 2 ^ j :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq₁a)
  have hh : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  nlinarith

/-! ## The count -/

theorem cOf_mem {h H : ℕ} (hH : H ≤ 2 ^ h) {kb : ℕ × ℕ} (hkb : kb ∈ D h H) :
    cOf h (iOf h H kb) kb ∈ F (2 * iOf h H kb + 3) := by
  obtain ⟨p, q, s, -, hlt, hfree, -, -, -, -, -, -, -, hiu, -, -⟩ := data_of_mem hH hkb
  rw [mem_F]
  refine ⟨?_, hfree.div _⟩
  unfold cOf
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  have : 2 * iOf h H kb + 3 + (2 * h + 8 - (2 * iOf h H kb + 3)) = 2 * h + 8 := by omega
  rw [this]; exact hlt

/-- The fiber over a level `i`, a level `u` and a cell: at most `2^u · 2 fib (h + 6 - i - u)`
pairs. -/
theorem fiber_card_le {h H : ℕ} (hH : H ≤ 2 ^ h) (i u b : ℕ) :
    ((((D h H).filter fun kb => iOf h H kb = i).filter fun kb => uOf h H kb = u).filter
      fun kb => cOf h i kb = b).card ≤ 2 ^ u * (2 * Nat.fib (h + 1 - i - u + 5)) := by
  classical
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Finset (ℕ × ℕ), Φ = (((D h H).filter fun kb => iOf h H kb = i).filter
      fun kb => uOf h H kb = u).filter fun kb => cOf h i kb = b := ⟨_, rfl⟩
  rw [← hΦ]
  have hmem : ∀ kb ∈ Φ, kb ∈ D h H ∧ iOf h H kb = i ∧ uOf h H kb = u ∧ cOf h i kb = b := by
    intro kb hkb
    rw [hΦ, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hkb
    exact ⟨hkb.1.1.1, hkb.1.1.2, hkb.1.2, hkb.2⟩
  have hfst : (Φ.image Prod.fst).card ≤ 2 * Nat.fib (h + 1 - i - u + 5) := by
    refine card_free_le_of_diam _ (h + 1 - i - u + 3) ?_ ?_
    · intro x hx
      obtain ⟨kb, hkb, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨-, -, -, -, -, hfree, -⟩ := data_of_mem hH (hmem kb hkb).1
      exact hfree
    · intro x hx y hy
      obtain ⟨kb₁, hkb₁, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨kb₂, hkb₂, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨m₁, i₁, u₁, c₁⟩ := hmem kb₁ hkb₁
      obtain ⟨m₂, i₂, u₂, c₂⟩ := hmem kb₂ hkb₂
      have := fiber_diam hH m₁ m₂ (i₁.trans i₂.symm) (by rw [i₁, c₁, c₂]) (u₁.trans u₂.symm)
      rwa [i₁, u₁] at this
  have hsnd : (Φ.image Prod.snd).card ≤ 2 ^ u := by
    rcases Φ.eq_empty_or_nonempty with h0 | ⟨kb₀, hkb₀⟩
    · rw [h0]; simp
    obtain ⟨m₀, i₀, u₀, c₀⟩ := hmem kb₀ hkb₀
    obtain ⟨p₀, q₀, s₀, hr₀, -, -, -, hq₀, -⟩ := data_of_mem hH m₀
    have hkey : ∀ β ∈ Φ.image Prod.snd, ∃ s, β = s * q₀ ∧ 2 ^ u ≤ s ∧ s < 2 ^ (u + 1) := by
      intro β hβ
      obtain ⟨kb, hkb, rfl⟩ := Finset.mem_image.1 hβ
      obtain ⟨m₁, i₁, u₁, c₁⟩ := hmem kb hkb
      have hpair := fiber_pair hH m₁ m₀ (i₁.trans i₀.symm) (by rw [i₁, c₁, c₀])
      obtain ⟨p, q, s, hr, -, -, hβe, -, -, -, -, hs1, hs2, -⟩ := data_of_mem hH m₁
      rw [hr, hr₀] at hpair
      obtain ⟨-, hq⟩ := hpair
      simp only at hq
      subst hq
      rw [u₁] at hs1 hs2
      exact ⟨s, hβe, hs1, hs2⟩
    have hcard : (Finset.Ico (2 ^ u) (2 ^ (u + 1))).card = 2 ^ u := by
      rw [Nat.card_Ico, pow_succ]; omega
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun β => β / q₀) ?_ ?_
    · intro β hβ
      obtain ⟨s, rfl, hs1, hs2⟩ := hkey β hβ
      simp only [Finset.mem_coe, Finset.mem_Ico, Nat.mul_div_cancel _ hq₀]
      exact ⟨hs1, hs2⟩
    · intro β₁ hβ₁ β₂ hβ₂ he
      obtain ⟨s₁, rfl, -, -⟩ := hkey β₁ hβ₁
      obtain ⟨s₂, rfl, -, -⟩ := hkey β₂ hβ₂
      simp only [Nat.mul_div_cancel _ hq₀] at he
      rw [he]
  calc Φ.card ≤ (Φ.image Prod.fst ×ˢ Φ.image Prod.snd).card :=
        Finset.card_le_card Finset.subset_product
    _ = (Φ.image Prod.fst).card * (Φ.image Prod.snd).card := Finset.card_product _ _
    _ ≤ 2 * Nat.fib (h + 1 - i - u + 5) * 2 ^ u := Nat.mul_le_mul hfst hsnd
    _ = 2 ^ u * (2 * Nat.fib (h + 1 - i - u + 5)) := by ring

/-- **Small multiples of free numbers rarely come back near `0`.**  With `H ≤ 2^h` and
`N = 2^(2h+8)`: at most `260 fib (2h + 7)` pairs `(k, β)`, `k < N` free, `1 ≤ β ≤ 2H`, have `β k`
within `5H` of a multiple of `N`. -/
@[blueprint (title := "At most 260 fib(2h+7) pairs (k, beta): k < 2^(2h+8) free, beta <= 2H <= 2^(h+1), beta k within 5H of a multiple of 2^(2h+8)")]
theorem near_card_le (h H : ℕ) (hH : H ≤ 2 ^ h) : (D h H).card ≤ 260 * Nat.fib (2 * h + 7) := by
  classical
  -- level `i`
  have h1 : (D h H).card =
      ∑ i ∈ Finset.range (h + 2), ((D h H).filter fun kb => iOf h H kb = i).card := by
    refine Finset.card_eq_sum_card_fiberwise fun kb hkb => ?_
    obtain ⟨p, q, s, -, -, -, -, -, -, -, -, -, -, hiu, -, -⟩ := data_of_mem hH hkb
    rw [Finset.mem_coe, Finset.mem_range]; omega
  have h2 : ∀ i ∈ Finset.range (h + 2), ((D h H).filter fun kb => iOf h H kb = i).card ≤
      2 * Nat.fib (2 * i + 5) * (26 * 2 ^ (h + 1 - i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    set Di := (D h H).filter fun kb => iOf h H kb = i with hDi
    have hDi_mem : ∀ kb ∈ Di, kb ∈ D h H ∧ iOf h H kb = i := fun kb hkb => by
      rw [hDi, Finset.mem_filter] at hkb; exact hkb
    have h3 : Di.card =
        ∑ u ∈ Finset.range (h + 1 - i + 1), (Di.filter fun kb => uOf h H kb = u).card := by
      refine Finset.card_eq_sum_card_fiberwise fun kb hkb => ?_
      obtain ⟨hm, hie⟩ := hDi_mem kb hkb
      obtain ⟨p, q, s, -, -, -, -, -, -, -, -, -, -, hiu, -, -⟩ := data_of_mem hH hm
      rw [Finset.mem_coe, Finset.mem_range]; omega
    have h4 : ∀ u ∈ Finset.range (h + 1 - i + 1), (Di.filter fun kb => uOf h H kb = u).card ≤
        2 ^ u * (2 * Nat.fib (h + 1 - i - u + 5)) * Nat.fib (2 * i + 5) := by
      intro u _
      set Diu := Di.filter fun kb => uOf h H kb = u with hDiu
      have hle := Finset.card_le_mul_card_image (f := cOf h i) Diu
        (2 ^ u * (2 * Nat.fib (h + 1 - i - u + 5))) fun b _ => fiber_card_le hH i u b
      have himg : (Diu.image (cOf h i)).card ≤ Nat.fib (2 * i + 5) := by
        refine le_trans (Finset.card_le_card ?_) (card_F_le (2 * i + 3))
        intro b hb
        obtain ⟨kb, hkb, rfl⟩ := Finset.mem_image.1 hb
        rw [hDiu, Finset.mem_filter] at hkb
        obtain ⟨hm, hie⟩ := hDi_mem kb hkb.1
        have := cOf_mem hH hm
        rwa [hie] at this
      exact hle.trans (Nat.mul_le_mul_left _ himg)
    rw [h3]
    calc ∑ u ∈ Finset.range (h + 1 - i + 1), (Di.filter fun kb => uOf h H kb = u).card
        ≤ ∑ u ∈ Finset.range (h + 1 - i + 1),
            2 ^ u * (2 * Nat.fib (h + 1 - i - u + 5)) * Nat.fib (2 * i + 5) :=
          Finset.sum_le_sum h4
      _ = 2 * Nat.fib (2 * i + 5) *
            ∑ u ∈ Finset.range (h + 1 - i + 1), 2 ^ u * Nat.fib (h + 1 - i - u + 5) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
      _ ≤ 2 * Nat.fib (2 * i + 5) * (26 * 2 ^ (h + 1 - i)) :=
          Nat.mul_le_mul_left _ (sumS_le (h + 1 - i))
  rw [h1]
  calc ∑ i ∈ Finset.range (h + 2), ((D h H).filter fun kb => iOf h H kb = i).card
      ≤ ∑ i ∈ Finset.range (h + 2), 2 * Nat.fib (2 * i + 5) * (26 * 2 ^ (h + 1 - i)) :=
        Finset.sum_le_sum h2
    _ = 52 * ∑ i ∈ Finset.range (h + 1 + 1), Nat.fib (2 * i + 5) * 2 ^ (h + 1 - i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 52 * (5 * Nat.fib (2 * (h + 1) + 5)) := Nat.mul_le_mul_left _ (sumT_le (h + 1))
    _ = 260 * Nat.fib (2 * h + 7) := by
        rw [show 2 * (h + 1) + 5 = 2 * h + 7 by ring]; ring

end NormalNumbers.BorelClass.NearZeroCount
