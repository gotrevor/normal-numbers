/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.ExceptionCount
import NormalNumbers.BorelClass.TopSquarePencil
import NormalNumbers.BorelClass.NearZeroCount

/-!
# The ruler read from above, second mark: at most `H^2.4` exceptions of height `H`

Lane E, lap 22; see `ExceptionCount.lean` (the first mark,
`2.7`) and `NearZeroCount.lean` (the arithmetic core of this file).

`ExceptionCount.exceptions_ncard_le` reads `log₂ 3H` digits of a root: one `(a, b)` and one cell
of width `1/(3H)` fix the constant term.  This file reads `2 log₂ H + 8` digits, the scale at
which the roots of the polynomials with one fixed leading coefficient `a` are separated on
average.

* `near_of_pair`: two polynomials `a x² + b₁ x + c₁`, `a x² + b₂ x + c₂` of height `≤ H` with
  roots in one dyadic cell `k` of depth `n` have `(b₁ - b₂) k` within `5H` of a multiple of `2^n`
  (the difference of the polynomials is linear and small at the root, so the cell is near the
  rational `-(c₁ - c₂)/(b₁ - b₂)`).
* `exceptions_ncard_le_two`: for `1 ≤ H ≤ 2^h` there are at most
  `2 (2H + 1) (fib (2h + 10) + 260 fib (2h + 7))` exceptions of height `≤ H`.
* `exceptionExponent_12_5`: the exponent `2.4` holds (the argument gives
  `1 + 2 log₂ φ ≈ 2.389`).

**Mechanism.**  Fix `a` and a free cell `k`.  The polynomials with a root in the cell, other
than the one with the least `b`, are indexed by `β = b - b_min ∈ [1, 2H]` with `β k` near a
multiple of `2^n`.  `NearZeroCount.near_card_le` counts those pairs `(k, β)` over all free cells:
`O(fib (2h + 7))`, the same order as the number of free cells.  So for each `a` the occupied
cells carry a bounded number of polynomials on average.

**Weight.**  This is equidistribution of the roots at scale `H^-2`, proved by a lattice argument
(no exponential sums, no second moment); its only arithmetic input is that distinct fractions of
height `≤ Q` are `Q^-2` apart.  It uses no property of a root beyond its first `2 log₂ H + 8`
digits, consumes no carry, and runs in characteristic `2`, so it cannot pass the sibling
exponent `3/2` (`CharTwoCount`).  The target `1/3` (`allQuadHit_iff_exceptionExponent`) is far
below.  Every exponent between `1/3` and `2.4` is open.  Nothing here touches a single number.
-/

namespace NormalNumbers.BorelClass.ExceptionCountTwo

open NormalNumbers
open NormalNumbers.SqrtTwoRoutes
open NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.NearZeroCount
open NormalNumbers.BorelClass.ExceptionCount

/-! ## Cells of an exception -/

theorem cell_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) : ⌊(2 : ℝ) ^ n * x⌋₊ < 2 ^ n := by
  rw [Nat.floor_lt (by positivity)]
  push_cast
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

/-- The cell of depth `n` of an exception is a free number below `2^n`. -/
theorem cell_mem_F {H : ℕ} {x : ℝ} (hx : IsException H x) (n : ℕ) :
    ⌊(2 : ℝ) ^ n * x⌋₊ ∈ F n := by
  obtain ⟨-, hx0, hx1, hfree, -⟩ := hx
  rw [mem_F]
  exact ⟨cell_lt hx0 hx1 n,
    TopSquare.free_floor hx0.le hx1 (TopSquare.natFloor_mod_four_ne hx0.le hfree) n⟩

theorem code_eq_cell {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    MenuCount.code n x = (⌊(2 : ℝ) ^ n * x⌋₊ : ℤ) := by
  rw [code_eq_floor hx0 hx1, Int.natCast_floor_eq_floor (by positivity)]

/-! ## Two polynomials with one leading coefficient and one cell -/

/-- **The pair lemma.**  Two roots in one cell of depth `n`, of polynomials of height `≤ H` with
the same leading coefficient and `b₂ < b₁`: the cell index times `b₁ - b₂` is within `5H` of a
multiple of `2^n`. -/
theorem near_of_pair {H n : ℕ} (hN : 5 * H < 2 ^ n) {a b₁ b₂ c₁ c₂ : ℤ}
    (ha : |a| ≤ (H : ℤ)) (hb₁ : |b₁| ≤ (H : ℤ)) (hb₂ : |b₂| ≤ (H : ℤ)) (hlt : b₂ < b₁)
    {x₁ x₂ : ℝ} (h₁0 : 0 < x₁) (h₁1 : x₁ < 1) (h₂0 : 0 < x₂) (h₂1 : x₂ < 1)
    (hcell : ⌊(2 : ℝ) ^ n * x₁⌋₊ = ⌊(2 : ℝ) ^ n * x₂⌋₊)
    (hr₁ : (a : ℝ) * x₁ ^ 2 + b₁ * x₁ + c₁ = 0) (hr₂ : (a : ℝ) * x₂ ^ 2 + b₂ * x₂ + c₂ = 0) :
    1 ≤ (b₁ - b₂).toNat ∧ (b₁ - b₂).toNat ≤ 2 * H ∧
      Near (5 * H) (2 ^ n) ⌊(2 : ℝ) ^ n * x₁⌋₊ (b₁ - b₂).toNat := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(2 : ℝ) ^ n * x₁⌋₊ := ⟨_, rfl⟩
  rw [← hk]
  have hX : (0 : ℝ) < 2 ^ n := by positivity
  have k1 : (k : ℝ) ≤ 2 ^ n * x₁ := by rw [hk]; exact Nat.floor_le (by positivity)
  have k2 : 2 ^ n * x₁ < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  have k3 : (k : ℝ) ≤ 2 ^ n * x₂ := by rw [hk, hcell]; exact Nat.floor_le (by positivity)
  have k4 : 2 ^ n * x₂ < k + 1 := by rw [hk, hcell]; exact Nat.lt_floor_add_one _
  have haR : |(a : ℝ)| ≤ H := by exact_mod_cast ha
  have hbR : |(b₂ : ℝ)| ≤ H := by exact_mod_cast hb₂
  have hs0 : 0 ≤ x₁ + x₂ := by linarith
  have hs2 : x₁ + x₂ ≤ 2 := by linarith
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hs : |(a : ℝ) * (x₁ + x₂) + b₂| ≤ 3 * H := by
    rw [abs_le] at haR hbR ⊢
    have u1 := mul_nonneg (sub_nonneg.2 haR.2) hs0
    have u2 := mul_nonneg (show (0 : ℝ) ≤ a + H by linarith [haR.1]) hs0
    have u3 := mul_nonneg hH0 (sub_nonneg.2 hs2)
    constructor <;> nlinarith
  obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = b₁ - b₂ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, γ = c₁ - c₂ := ⟨_, rfl⟩
  rw [← hβ]
  have hβpos : 0 < β := by omega
  have hβle : β ≤ 2 * (H : ℤ) := by rw [abs_le] at hb₁ hb₂; omega
  have he : (β : ℝ) * x₁ + γ = (x₂ - x₁) * ((a : ℝ) * (x₁ + x₂) + b₂) := by
    rw [hβ, hγ]; push_cast; linear_combination hr₁ - hr₂
  have hXe : |(2 : ℝ) ^ n * ((β : ℝ) * x₁ + γ)| ≤ 3 * H := by
    rw [he, ← mul_assoc, abs_mul]
    have d : |(2 : ℝ) ^ n * (x₂ - x₁)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc |(2 : ℝ) ^ n * (x₂ - x₁)| * |(a : ℝ) * (x₁ + x₂) + b₂| ≤ 1 * (3 * H) :=
          mul_le_mul d hs (abs_nonneg _) (by norm_num)
      _ = 3 * H := one_mul _
  have hmain : |((β * k + γ * 2 ^ n : ℤ) : ℝ)| ≤ 5 * H := by
    have e2 : ((β * k + γ * 2 ^ n : ℤ) : ℝ) =
        (β : ℝ) * ((k : ℝ) - 2 ^ n * x₁) + 2 ^ n * ((β : ℝ) * x₁ + γ) := by
      push_cast; ring
    rw [e2]
    have t1 : |(β : ℝ) * ((k : ℝ) - 2 ^ n * x₁)| ≤ 2 * H := by
      rw [abs_mul]
      have b1 : |(β : ℝ)| ≤ 2 * H := by
        rw [abs_of_pos (by exact_mod_cast hβpos)]; exact_mod_cast hβle
      have b2 : |(k : ℝ) - 2 ^ n * x₁| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc |(β : ℝ)| * |(k : ℝ) - 2 ^ n * x₁| ≤ (2 * H) * 1 :=
            mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
        _ = 2 * H := mul_one _
    calc |(β : ℝ) * ((k : ℝ) - 2 ^ n * x₁) + 2 ^ n * ((β : ℝ) * x₁ + γ)|
        ≤ |(β : ℝ) * ((k : ℝ) - 2 ^ n * x₁)| + |2 ^ n * ((β : ℝ) * x₁ + γ)| := abs_add_le _ _
      _ ≤ 2 * H + 3 * H := add_le_add t1 hXe
      _ = 5 * H := by ring
  have hmainZ : |β * k + γ * 2 ^ n| ≤ 5 * (H : ℤ) := by exact_mod_cast hmain
  rw [abs_le] at hmainZ
  obtain ⟨lo, hi⟩ := hmainZ
  have hk0 : (0 : ℤ) ≤ β * k := mul_nonneg hβpos.le (Int.natCast_nonneg k)
  have hNZ : 5 * (H : ℤ) < 2 ^ n := by exact_mod_cast hN
  have hγ0 : γ ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have : (2 : ℤ) ^ n ≤ γ * 2 ^ n := le_mul_of_one_le_left (by positivity) hcon
    linarith
  have hβnat : ((β.toNat : ℕ) : ℤ) = β := Int.toNat_of_nonneg hβpos.le
  have hpnat : (((-γ).toNat : ℕ) : ℤ) = -γ := Int.toNat_of_nonneg (by omega)
  refine ⟨by omega, by omega, (-γ).toNat, ?_, ?_⟩
  · have : ((β.toNat : ℕ) : ℤ) * k ≤ ((-γ).toNat : ℕ) * 2 ^ n + 5 * (H : ℤ) := by
      rw [hβnat, hpnat]; linarith
    exact_mod_cast this
  · have : (((-γ).toNat : ℕ) : ℤ) * 2 ^ n ≤ ((β.toNat : ℕ) : ℤ) * k + 5 * (H : ℤ) := by
      rw [hβnat, hpnat]; linarith
    exact_mod_cast this

/-! ## The count -/

open Classical in
/-- **The ruler from above, second mark.**  For `1 ≤ H ≤ 2^h` at most
`2 (2H + 1) (fib (2h + 10) + 260 fib (2h + 7))` quadratic irrationals of height `≤ H` in `(0, 1)`
have no `11`. -/
@[blueprint (title := "At most 2 (2H+1) (fib(2h+10) + 260 fib(2h+7)) exceptions of height H <= 2^h")]
theorem exceptions_ncard_le_two (H h : ℕ) (hH : H ≤ 2 ^ h) :
    (exceptions H).ncard ≤
      2 * ((2 * H + 1) * (Nat.fib (2 * h + 10) + 260 * Nat.fib (2 * h + 7))) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * h + 8 := ⟨_, rfl⟩
  have hN5 : 5 * H < 2 ^ n := by
    have e : 2 ^ n = 256 * (2 ^ h * 2 ^ h) := by
      rw [hn, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
    have hp : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have : 2 ^ h ≤ 2 ^ h * 2 ^ h := Nat.le_mul_of_pos_left _ hp
    omega
  have h3 : 3 * H ≤ 2 ^ n := by omega
  obtain ⟨E, hE⟩ : ∃ E : Finset ℝ, E = (exceptions_finite H).toFinset := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ E ↔ IsException H x := fun x => by
    rw [hE, Set.Finite.mem_toFinset]; rfl
  obtain ⟨I, hI⟩ : ∃ I : Finset ℤ, I = Finset.Icc (-(H : ℤ)) H := ⟨_, rfl⟩
  have hImem : ∀ z : ℤ, z ∈ I ↔ |z| ≤ (H : ℤ) := fun z => by
    rw [hI, Finset.mem_Icc, abs_le]
  have hIcard : I.card = 2 * H + 1 := by
    rw [hI, Int.card_Icc]; omega
  -- the roots attached to a triple `(a, b, k)`
  let R : ℤ × ℤ × ℕ → Finset ℝ := fun t =>
    E.filter fun x => ⌊(2 : ℝ) ^ n * x⌋₊ = t.2.2 ∧
      ∃ c : ℤ, t.1 ≠ 0 ∧ (t.1 : ℝ) * x ^ 2 + t.2.1 * x + c = 0
  have hRmem : ∀ t x, x ∈ R t ↔ IsException H x ∧ ⌊(2 : ℝ) ^ n * x⌋₊ = t.2.2 ∧
      ∃ c : ℤ, t.1 ≠ 0 ∧ (t.1 : ℝ) * x ^ 2 + t.2.1 * x + c = 0 := fun t x => by
    simp only [R, Finset.mem_filter, hmem]
  obtain ⟨Occ, hOcc⟩ : ∃ Occ : Finset (ℤ × ℤ × ℕ),
      Occ = (I ×ˢ I ×ˢ F n).filter fun t => (R t).Nonempty := ⟨_, rfl⟩
  have hOccmem : ∀ t, t ∈ Occ ↔ (|t.1| ≤ (H : ℤ) ∧ |t.2.1| ≤ (H : ℤ) ∧ t.2.2 ∈ F n) ∧
      (R t).Nonempty := fun t => by
    rw [hOcc, Finset.mem_filter, Finset.mem_product, Finset.mem_product, hImem, hImem]
  -- every exception sits over an occupied triple
  have hsub : E ⊆ Occ.biUnion R := by
    intro x hx
    have hx' := (hmem x).1 hx
    obtain ⟨-, -, -, -, a, b, c, ha0, ha, hb, -, hroot⟩ := (hmem x).1 hx
    have hxR : x ∈ R (a, b, ⌊(2 : ℝ) ^ n * x⌋₊) := (hRmem _ x).2 ⟨hx', rfl, c, ha0, hroot⟩
    exact Finset.mem_biUnion.2 ⟨(a, b, ⌊(2 : ℝ) ^ n * x⌋₊),
      (hOccmem _).2 ⟨⟨ha, hb, cell_mem_F hx' n⟩, ⟨x, hxR⟩⟩, hxR⟩
  -- at most two roots over a triple
  have hfib : ∀ t ∈ Occ, (R t).card ≤ 2 := by
    rintro ⟨a, b, k⟩ ht
    obtain ⟨⟨ha', hb', -⟩, ⟨x₀, hx₀⟩⟩ := (hOccmem _).1 ht
    obtain ⟨hx₀E, hk₀, c₀, ha0, hr₀⟩ := (hRmem _ x₀).1 hx₀
    obtain ⟨-, h00, h01, -, -⟩ := hx₀E
    have hsubset : R (a, b, k) ⊆ {QuadTail.rootP a b c₀, QuadTail.rootM a b c₀} := by
      intro x hx
      obtain ⟨hxE, hk, c, -, hr⟩ := (hRmem _ x).1 hx
      obtain ⟨-, h0, h1, -, -⟩ := hxE
      have hcode : MenuCount.code n x = MenuCount.code n x₀ := by
        rw [code_eq_cell h0 h1, code_eq_cell h00 h01, hk, hk₀]
      have hc : c = c₀ := const_eq_of_same_cell h3 ha' hb' h0 h1 h00 h01 hcode hr hr₀
      subst hc
      rcases QuadTail.root_cases a b c ha0 x hr with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.card_le_card hsubset).trans Finset.card_le_two
  -- one leading coefficient, one cell: `1 +` the near-multiples of the cell
  have hcellcount : ∀ (a : ℤ) (k : ℕ),
      ((Occ.filter fun t => t.1 = a).filter fun t => t.2.2 = k).card ≤
        1 + ((D h H).filter fun kb => kb.1 = k).card := by
    intro a k
    obtain ⟨S, hS⟩ : ∃ S : Finset (ℤ × ℤ × ℕ),
        S = (Occ.filter fun t => t.1 = a).filter fun t => t.2.2 = k := ⟨_, rfl⟩
    rw [← hS]
    have hSmem : ∀ t, t ∈ S ↔ t ∈ Occ ∧ t.1 = a ∧ t.2.2 = k := fun t => by
      rw [hS, Finset.mem_filter, Finset.mem_filter, and_assoc]
    rcases S.eq_empty_or_nonempty with h0 | hne
    · rw [h0]; simp
    obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image S (fun t => t.2.1) hne
    obtain ⟨hOcc₀, ha₀, hk₀⟩ := (hSmem t₀).1 ht₀
    obtain ⟨⟨-, hb₀, hkF⟩, ⟨x₀, hx₀⟩⟩ := (hOccmem _).1 hOcc₀
    obtain ⟨hx₀E, hc₀, c₀, -, hr₀⟩ := (hRmem _ x₀).1 hx₀
    obtain ⟨-, h00, h01, -, -⟩ := hx₀E
    have hkey : ∀ t ∈ S.erase t₀, 1 ≤ (t.2.1 - t₀.2.1).toNat ∧
        (k, (t.2.1 - t₀.2.1).toNat) ∈ (D h H).filter fun kb => kb.1 = k := by
      intro t ht
      obtain ⟨hne', htS⟩ := Finset.mem_erase.1 ht
      obtain ⟨hOcc₁, ha₁, hk₁⟩ := (hSmem t).1 htS
      obtain ⟨⟨ha', hb₁, -⟩, ⟨x₁, hx₁⟩⟩ := (hOccmem _).1 hOcc₁
      obtain ⟨hx₁E, hc₁, c₁, -, hr₁⟩ := (hRmem _ x₁).1 hx₁
      obtain ⟨-, h10, h11, -, -⟩ := hx₁E
      have hle := hmin t htS
      have hlt : t₀.2.1 < t.2.1 := by
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso; apply hne'
          obtain ⟨ta, tb, tk⟩ := t
          obtain ⟨sa, sb, sk⟩ := t₀
          simp only at ha₁ hk₁ ha₀ hk₀ h
          rw [ha₁, hk₁, ha₀, hk₀, h]
      rw [ha₀, ← ha₁] at hr₀
      have hnear := near_of_pair hN5 ha' hb₁ hb₀ hlt h10 h11 h00 h01
        (hc₁.trans (hk₁.trans (hk₀.symm.trans hc₀.symm))) hr₁ hr₀
      obtain ⟨n1, n2, n3⟩ := hnear
      rw [hc₁, hk₁] at n3
      refine ⟨n1, Finset.mem_filter.2 ⟨mem_D.2 ⟨⟨?_, n1, n2⟩, ?_⟩, rfl⟩⟩
      · rw [hk₀, mem_F, hn] at hkF
        exact hkF
      · rw [← hn]; exact n3
    have hinj : Set.InjOn (fun t : ℤ × ℤ × ℕ => (k, (t.2.1 - t₀.2.1).toNat))
        (S.erase t₀ : Set (ℤ × ℤ × ℕ)) := by
      intro t ht t' ht' he
      rw [Finset.mem_coe] at ht ht'
      have p1 := (hkey t ht).1
      have p2 := (hkey t' ht').1
      obtain ⟨-, a1, k1⟩ := (hSmem t).1 (Finset.mem_erase.1 ht).2
      obtain ⟨-, a2, k2⟩ := (hSmem t').1 (Finset.mem_erase.1 ht').2
      simp only [Prod.mk.injEq, true_and] at he
      obtain ⟨ta, tb, tk⟩ := t
      obtain ⟨sa, sb, sk⟩ := t'
      simp only at a1 k1 a2 k2 he p1 p2
      have : tb = sb := by omega
      rw [a1, k1, a2, k2, this]
    have hcard := Finset.card_le_card_of_injOn _ (fun t ht => (hkey t ht).2) hinj
    have := Finset.card_erase_add_one ht₀
    omega
  -- one leading coefficient
  have hacount : ∀ a : ℤ, (Occ.filter fun t => t.1 = a).card ≤
      Nat.fib (2 * h + 10) + 260 * Nat.fib (2 * h + 7) := by
    intro a
    have e1 : (Occ.filter fun t => t.1 = a).card =
        ∑ k ∈ F n, ((Occ.filter fun t => t.1 = a).filter fun t => t.2.2 = k).card := by
      refine Finset.card_eq_sum_card_fiberwise fun t ht => ?_
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      exact ((hOccmem t).1 ht.1).1.2.2
    have e2 : (D h H).card = ∑ k ∈ F n, ((D h H).filter fun kb => kb.1 = k).card := by
      refine Finset.card_eq_sum_card_fiberwise fun kb hkb => ?_
      rw [Finset.mem_coe] at hkb
      rw [Finset.mem_coe, hn, mem_F]
      exact (mem_D.1 hkb).1.1
    have hF : (F n).card ≤ Nat.fib (2 * h + 10) := by
      have := card_F_le n; rw [hn] at this ⊢; exact this
    rw [e1]
    calc ∑ k ∈ F n, ((Occ.filter fun t => t.1 = a).filter fun t => t.2.2 = k).card
        ≤ ∑ k ∈ F n, (1 + ((D h H).filter fun kb => kb.1 = k).card) :=
          Finset.sum_le_sum fun k _ => hcellcount a k
      _ = (F n).card + (D h H).card := by
          rw [Finset.sum_add_distrib, ← e2]; simp
      _ ≤ Nat.fib (2 * h + 10) + 260 * Nat.fib (2 * h + 7) :=
          Nat.add_le_add hF (near_card_le h H hH)
  -- all leading coefficients
  have hOcccard : Occ.card ≤ (2 * H + 1) * (Nat.fib (2 * h + 10) + 260 * Nat.fib (2 * h + 7)) := by
    have e : Occ.card = ∑ a ∈ I, (Occ.filter fun t => t.1 = a).card := by
      refine Finset.card_eq_sum_card_fiberwise fun t ht => ?_
      rw [Finset.mem_coe] at ht
      rw [Finset.mem_coe, hImem]
      exact ((hOccmem t).1 ht).1.1
    rw [e, ← hIcard]
    calc ∑ a ∈ I, (Occ.filter fun t => t.1 = a).card
        ≤ ∑ _a ∈ I, (Nat.fib (2 * h + 10) + 260 * Nat.fib (2 * h + 7)) :=
          Finset.sum_le_sum fun a _ => hacount a
      _ = I.card * (Nat.fib (2 * h + 10) + 260 * Nat.fib (2 * h + 7)) := by simp
  calc (exceptions H).ncard = E.card := by rw [hE]; exact Set.ncard_eq_toFinset_card _ _
    _ ≤ (Occ.biUnion R).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Occ, (R t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Occ, 2 := Finset.sum_le_sum hfib
    _ = 2 * Occ.card := by simp [mul_comm]
    _ ≤ 2 * ((2 * H + 1) * (Nat.fib (2 * h + 10) + 260 * Nat.fib (2 * h + 7))) :=
        Nat.mul_le_mul_left 2 hOcccard

/-! ## The second mark on the ruler -/

/-- **Proved mark: exponent `2.4`.**  (The argument gives `1 + 2 log₂ φ ≈ 2.389`.) -/
@[blueprint (title := "The exception count of the ruler is O(H^2.4)")]
theorem exceptionExponent_12_5 : ExceptionExponent 12 5 := by
  refine ⟨1566 ^ 5 * 2 ^ 40, fun H => ?_⟩
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [exceptions_zero]; simp
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = Nat.log 2 H + 1 := ⟨_, rfl⟩
  have h1 : H ≤ 2 ^ h := by rw [hh]; exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have h2 : 2 ^ h ≤ 2 * H := by
    have := Nat.pow_log_le_self 2 (show H ≠ 0 by omega)
    rw [hh, pow_succ]; omega
  have hcount := exceptions_ncard_le_two H h h1
  have hmono : Nat.fib (2 * h + 7) ≤ Nat.fib (2 * h + 10) := Nat.fib_mono (by omega)
  have hA : (exceptions H).ncard ≤ 1566 * H * Nat.fib (2 * h + 10) := by
    calc (exceptions H).ncard
        ≤ 2 * ((2 * H + 1) * (Nat.fib (2 * h + 10) + 260 * Nat.fib (2 * h + 7))) := hcount
      _ ≤ 2 * ((3 * H) * (261 * Nat.fib (2 * h + 10))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
      _ = 1566 * H * Nat.fib (2 * h + 10) := by ring
  have hF := fib_pow_ten_le (2 * h + 8)
  have h128 : 128 ^ (2 * h + 8) ≤ 2 ^ 56 * (2 * H) ^ 14 := by
    have e : (128 : ℕ) ^ (2 * h + 8) = 2 ^ 56 * (2 ^ h) ^ 14 := by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 14)
  have hten : ((exceptions H).ncard ^ 5) ^ 2 ≤ (1566 ^ 5 * 2 ^ 40 * H ^ 12) ^ 2 := by
    calc ((exceptions H).ncard ^ 5) ^ 2 = (exceptions H).ncard ^ 10 := by rw [← pow_mul]
      _ ≤ (1566 * H * Nat.fib (2 * h + 10)) ^ 10 := Nat.pow_le_pow_left hA 10
      _ = 1566 ^ 10 * H ^ 10 * Nat.fib (2 * h + 8 + 2) ^ 10 := by ring
      _ ≤ 1566 ^ 10 * H ^ 10 * (1024 * 128 ^ (2 * h + 8)) := Nat.mul_le_mul_left _ hF
      _ ≤ 1566 ^ 10 * H ^ 10 * (1024 * (2 ^ 56 * (2 * H) ^ 14)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h128)
      _ = (1566 ^ 5 * 2 ^ 40 * H ^ 12) ^ 2 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp hten

end NormalNumbers.BorelClass.ExceptionCountTwo
