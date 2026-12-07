/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistZones
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Coeff
import Architect

/-!
# A known-false sibling of the crux: the carry-free triangle in characteristic 3

The even rows of the triangle of the powers of two are the rows of `4^m = (1 + 3)^m`, and
`four_pow_eq_sum` writes them as `∑ k, (m.choose k) * 3^k`: the ternary digits of `4^m` are what the
row `m` of Pascal's triangle becomes after carrying.  Dropping the carries (reducing the
coefficients modulo 3 instead) gives the row of `(1 + X)^m` in `(ZMod 3)[X]` (`coeff_row`).  This
file records what the lane's open statements say in that sibling system, where everything can be
computed (Lucas).

**In the sibling the unit twist `1` has the point mass at `0`.**  With sites `(n, j)`,
`1 ≤ j ≤ n ≤ N` (the digit positions below the top coefficient of row `n`) and a site *near* when
the `r` coefficients below position `j` vanish:

* `card_nonzero`: the first `3^s` rows hold exactly `6^s` nonzero coefficients (Fine's count).
* `card_csites_sdiff_cnear_le`: at most `r * 6^s + r * N` sites through row `N < 3^s` are not near.
* `cnear_share_ge`: for every scale `r` and every `ε > 0`, eventually `(1 - ε) #sites ≤ #near`.
* `not_cshare_lt_one`, `not_cHalfAtom`: the sibling forms of the left side of
  `TwistBlocks.powTwo_share_lt_one_iff` (the weakest open form of the crux) and of `HalfAtom` at
  the twist `1` are false.

**What the sibling shares with the integer triangle, and where it differs.**

* Shared: the rows are the powers of one unit and multiply (`row_mul`); a block of zeros keeps
  its top and loses one position at the bottom per row (`cdigit_succ_eq_zero`), the erosion of the
  lane's zones.
* Characteristic 0 for comparison: over `ℚ` the same rows have no zero coefficient
  (`coeff_row_rat_ne_zero`), so the carry-free triangle has near share `0` there.  (For a general
  base polynomial the bounded length of zero blocks is the Mason-Stothers theorem,
  `Polynomial.abc` in Mathlib; its integer analogue, the abc conjecture, would bound single long
  runs only, which the lane already has from the Subspace Theorem.  Context, not used.)
* Different: the exact reset.  Row `3^v` of the sibling is `1 + X^(3^v)` (`cdigit_three_pow`), a
  zero block as long as the row.  In the integers `4^(3^v) - 1` is divisible by `3^(v+1)` and not
  by `3^(v+2)` (`not_dvd_four_pow_sub_one`, from the lane's lifting-the-exponent lemma): the zero
  block above the unit digit has length `v`, logarithmic in the row.  That bound is Theorem R1's
  input, and it is a statement about carries.
* Different: stacked runs.  Column `3^s - 1` of the sibling vanishes in every row `n` with
  `3^s ∤ n + 1` (`cdigit_col_eq_zero`, `card_col_nonzero_le`): unboundedly many runs of the
  maximal length in one column, for a unit.  The integer bound on stacked long runs
  (`TwistStack.stack_le`, from the Subspace Theorem) has no analogue here.

## Role (difficulty check)

This is a control, not a result about the powers of two.  Lucas's theorem and the count `6^s` are
classical; what the file adds is their place in the lane: any argument for
`ZoneWeight (natDigits 1)`, or for a near share below `1`, that uses only the ring structure of the
orbit (multiplicative closure, the idempotent unit twist, erosion of blocks, one run per column
being at most half) proves the same statement in the sibling, where it is false.  A mechanism for
the crux has to use an input that fails in characteristic 3: the size of the multiplicative order
of 2 modulo `3^j` (the bottom strip), an archimedean or `p`-adic size bound (Theorems R1 and R2,
the Subspace Theorem), or the carries themselves.  The mechanism tested and discarded with this
control in lap 16 was "products of sparse rows": `2^(n+m) = 2^n * 2^m` with all three rows sparse.
In the sibling all rows are sparse on average (`card_nonzero`) and closed under products.

Not claimed: anything about the integer triangle beyond `four_pow_eq_sum` and
`not_dvd_four_pow_sub_one`.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistCharThree

open Finset Filter

/-! ### The common parent of the two triangles -/

/-- The coefficient of the carry-free row `n` at position `i`: `n.choose i` modulo 3. -/
def cdigit (n i : ℕ) : ℕ := n.choose i % 3

theorem cdigit_lt (n i : ℕ) : cdigit n i < 3 := Nat.mod_lt _ (by decide)

theorem cdigit_eq_zero_iff {n i : ℕ} : cdigit n i = 0 ↔ 3 ∣ n.choose i := by
  unfold cdigit; omega

/-- The integer rows: `4^m = (1 + 3)^m` is the row `m` of Pascal's triangle read in base 3, before
carrying. -/
theorem four_pow_eq_sum (m : ℕ) : 4 ^ m = ∑ k ∈ range (m + 1), m.choose k * 3 ^ k := by
  have h := add_pow (3 : ℕ) 1 m
  simp only [one_pow, mul_one] at h
  rw [show (4 : ℕ) = 3 + 1 from rfl, h]
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- The sibling rows: the coefficients of `(1 + X)^n` over `ZMod 3`. -/
theorem coeff_row (n k : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod 3)) ^ n).coeff k = (n.choose k : ZMod 3) :=
  Polynomial.coeff_one_add_X_pow _ n k

theorem coeff_row_eq_zero_iff (n k : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod 3)) ^ n).coeff k = 0 ↔ cdigit n k = 0 := by
  rw [coeff_row, ZMod.natCast_eq_zero_iff, cdigit_eq_zero_iff]

/-- The same rows in characteristic 0 have no vanishing coefficient below the top: the zeros of
the sibling are an effect of the characteristic, not of dropping the carries. -/
theorem coeff_row_rat_ne_zero {n k : ℕ} (hk : k ≤ n) :
    ((1 + Polynomial.X : Polynomial ℚ) ^ n).coeff k ≠ 0 := by
  rw [Polynomial.coeff_one_add_X_pow]
  exact_mod_cast (Nat.choose_pos hk).ne'

/-- Shared with the integers: the rows are the powers of one unit, and they multiply. -/
theorem row_mul (m n : ℕ) :
    (1 + Polynomial.X : Polynomial (ZMod 3)) ^ (m + n) =
      (1 + Polynomial.X) ^ m * (1 + Polynomial.X) ^ n := pow_add _ _ _

/-- Shared with the integers (erosion): if positions `k` and `k + 1` of row `n` vanish, position
`k + 1` of row `n + 1` vanishes.  So a zero block `[a, b)` of row `n` leaves the zero block
`[a + 1, b)` in row `n + 1`: the top stays, the bottom rises. -/
theorem cdigit_succ_eq_zero {n k : ℕ} (h0 : cdigit n k = 0) (h1 : cdigit n (k + 1) = 0) :
    cdigit (n + 1) (k + 1) = 0 := by
  rw [cdigit_eq_zero_iff] at *
  rw [Nat.choose_succ_succ]
  exact dvd_add h0 h1

/-- Lucas's theorem, one digit: a coefficient vanishes iff its lowest-digit factor or its
higher-digit factor does. -/
theorem cdigit_eq_zero_iff_step (n k : ℕ) :
    cdigit n k = 0 ↔ cdigit (n % 3) (k % 3) = 0 ∨ cdigit (n / 3) (k / 3) = 0 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 3)
  simp only [cdigit_eq_zero_iff]
  exact (h.dvd_iff (dvd_refl 3)).trans Nat.prime_three.dvd_mul

/-! ### The count of nonzero coefficients -/

/-- The nonzero coefficients of the first `3^s` rows. -/
def nonzero (s : ℕ) : Finset (ℕ × ℕ) :=
  (range (3 ^ s) ×ˢ range (3 ^ s)).filter fun p => cdigit p.1 p.2 ≠ 0

theorem mem_nonzero {s : ℕ} {p : ℕ × ℕ} :
    p ∈ nonzero s ↔ p.1 < 3 ^ s ∧ p.2 < 3 ^ s ∧ cdigit p.1 p.2 ≠ 0 := by
  simp [nonzero, and_assoc]

theorem card_nonzero_one : (nonzero 1).card = 6 := by decide

/-- **Fine's count.**  The first `3^s` rows of Pascal's triangle hold exactly `6^s` entries prime
to 3, out of about `9^s / 2`. -/
theorem card_nonzero (s : ℕ) : (nonzero s).card = 6 ^ s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ, ← ih, ← card_nonzero_one, ← card_product]
    refine card_nbij' (fun p => ((p.1 / 3, p.2 / 3), (p.1 % 3, p.2 % 3)))
      (fun q => (3 * q.1.1 + q.2.1, 3 * q.1.2 + q.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨n, k⟩ hp
      rw [mem_coe, mem_nonzero] at hp
      obtain ⟨hn, hk, hd⟩ := hp
      dsimp only at hn hk hd
      rw [Ne, cdigit_eq_zero_iff_step, not_or] at hd
      rw [pow_succ] at hn hk
      rw [mem_coe, mem_product, mem_nonzero, mem_nonzero, pow_one]
      dsimp only
      refine ⟨⟨by omega, by omega, hd.2⟩, by omega, by omega, hd.1⟩
    · rintro ⟨⟨n, k⟩, ⟨d, e⟩⟩ hq
      rw [mem_coe, mem_product, mem_nonzero, mem_nonzero] at hq
      obtain ⟨⟨hn, hk, hnk⟩, hd, he, hde⟩ := hq
      rw [pow_one] at hd he
      dsimp only at hn hk hnk hd he hde
      rw [mem_coe, mem_nonzero, pow_succ]
      dsimp only
      refine ⟨by omega, by omega, ?_⟩
      rw [Ne, cdigit_eq_zero_iff_step, not_or]
      have e1 : (3 * n + d) % 3 = d := by omega
      have e2 : (3 * k + e) % 3 = e := by omega
      have e3 : (3 * n + d) / 3 = n := by omega
      have e4 : (3 * k + e) / 3 = k := by omega
      simp only [e1, e2, e3, e4]
      exact ⟨hde, hnk⟩
    · rintro ⟨n, k⟩ -
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨⟨n, k⟩, ⟨d, e⟩⟩ hq
      rw [mem_coe, mem_product, mem_nonzero, mem_nonzero] at hq
      obtain ⟨-, hd, he, -⟩ := hq
      rw [pow_one] at hd he
      dsimp only at hd he
      simp only [Prod.mk.injEq]
      omega

/-! ### Sites and near sites of the sibling triangle -/

/-- The sites of the carry-free triangle through row `N`: `(n, j)` with `1 ≤ j ≤ n ≤ N`, the
positions below the top coefficient of row `n`.  (The integer triangle has `3^j ≤ 2^n`.) -/
def csites (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun p => p.2 ≤ p.1

/-- A site is near at scale `r` when the `r` coefficients below position `j` vanish.  (The sibling
of `TwistReset.nearZero`; the blocks of digits `2` of `TwistZones.nearOne` are not needed.) -/
noncomputable def cnear (N r : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (csites N).filter fun p => r ≤ p.2 ∧ ∀ i ∈ Icc 1 r, cdigit p.1 (p.2 - i) = 0

theorem mem_csites {N : ℕ} {p : ℕ × ℕ} :
    p ∈ csites N ↔ 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 := by
  simp only [csites, mem_filter, mem_product, mem_Icc]
  omega

theorem mem_cnear {N r : ℕ} {p : ℕ × ℕ} :
    p ∈ cnear N r ↔
      p ∈ csites N ∧ r ≤ p.2 ∧ ∀ i ∈ Icc 1 r, cdigit p.1 (p.2 - i) = 0 := by
  classical
  simp [cnear]

theorem cnear_subset (N r : ℕ) : cnear N r ⊆ csites N := fun _ hp => (mem_cnear.mp hp).1

theorem two_mul_card_csites (N : ℕ) : 2 * (csites N).card = N * (N + 1) := by
  induction N with
  | zero =>
    have : csites 0 = ∅ := by
      ext p
      rw [mem_csites]
      simp
      omega
    simp [this]
  | succ N ih =>
    have hsplit : csites (N + 1) = csites N ∪ (Icc 1 (N + 1)).image fun j => (N + 1, j) := by
      ext ⟨n, j⟩
      simp only [mem_union, mem_csites, mem_image, mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hn : n ≤ N
        · exact Or.inl ⟨h1, hn, h3, h4⟩
        · exact Or.inr ⟨j, ⟨h3, by omega⟩, by omega, rfl⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨j', ⟨h3, h4⟩, rfl, rfl⟩)
        · exact ⟨h1, by omega, h3, h4⟩
        · exact ⟨by omega, le_refl _, h3, h4⟩
    have hdisj : Disjoint (csites N) ((Icc 1 (N + 1)).image fun j => (N + 1, j)) := by
      rw [disjoint_left]
      rintro ⟨n, j⟩ h1 h2
      rw [mem_csites] at h1
      simp only [mem_image, mem_Icc, Prod.mk.injEq] at h2
      obtain ⟨j', -, rfl, -⟩ := h2
      omega
    have hinj : Function.Injective fun j : ℕ => (N + 1, j) := fun a b h => (Prod.mk.inj h).2
    rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injective _ hinj, Nat.card_Icc,
      mul_add, ih]
    have : N + 1 + 1 - 1 = N + 1 := by omega
    rw [this]
    ring

/-- A site that is not near lies in the first `r` columns, or sits at most `r` positions above a
nonzero coefficient. -/
theorem csites_sdiff_cnear_subset {N r s : ℕ} (hN : N < 3 ^ s) :
    csites N \ cnear N r ⊆
      (Icc 1 N ×ˢ range r) ∪
        (Icc 1 r).biUnion fun i => (nonzero s).image fun q => (q.1, q.2 + i) := by
  rintro ⟨n, j⟩ hp
  rw [Finset.mem_sdiff, mem_cnear, not_and] at hp
  obtain ⟨hs, hnot⟩ := hp
  have hs' := mem_csites.mp hs
  simp only at hs'
  have hnot' := hnot hs
  rw [not_and_or] at hnot'
  rw [mem_union]
  rcases hnot' with hj | hex
  · left
    simp only [mem_product, mem_Icc, mem_range]
    exact ⟨⟨hs'.1, hs'.2.1⟩, by simpa using hj⟩
  · by_cases hj : j < r
    · left
      simp only [mem_product, mem_Icc, mem_range]
      exact ⟨⟨hs'.1, hs'.2.1⟩, hj⟩
    · right
      push Not at hex
      obtain ⟨i, hi, hne⟩ := hex
      rw [mem_Icc] at hi
      rw [mem_biUnion]
      refine ⟨i, mem_Icc.mpr hi, mem_image.mpr ⟨(n, j - i), ?_, ?_⟩⟩
      · rw [mem_nonzero]
        exact ⟨by simp only; omega, by simp only; omega, hne⟩
      · simp only [Prod.mk.injEq, true_and]
        omega

/-- Through row `N < 3^s`, at most `r * 6^s + r * N` sites are not near at scale `r`. -/
theorem card_csites_sdiff_cnear_le {N r s : ℕ} (hN : N < 3 ^ s) :
    (csites N \ cnear N r).card ≤ r * 6 ^ s + r * N := by
  calc (csites N \ cnear N r).card
      ≤ ((Icc 1 N ×ˢ range r) ∪
          (Icc 1 r).biUnion fun i => (nonzero s).image fun q => (q.1, q.2 + i)).card :=
        card_le_card (csites_sdiff_cnear_subset hN)
    _ ≤ (Icc 1 N ×ˢ range r).card +
          ((Icc 1 r).biUnion fun i => (nonzero s).image fun q => (q.1, q.2 + i)).card :=
        card_union_le _ _
    _ ≤ N * r + ∑ _i ∈ Icc 1 r, 6 ^ s := by
        refine Nat.add_le_add ?_ (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
        · rw [card_product, Nat.card_Icc, card_range]
          simp
        · exact card_image_le.trans (card_nonzero s).le
    _ = r * 6 ^ s + r * N := by
        rw [sum_const, Nat.card_Icc, smul_eq_mul]
        have : r + 1 - 1 = r := by omega
        rw [this]
        ring

/-! ### The limit is the point mass at `0` -/

/-- For every scale and every `ε`, eventually at most `ε #sites` sites are not near. -/
theorem eventually_card_sdiff_le (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ((csites N \ cnear N r).card : ℝ) ≤ ε * (csites N).card := by
  have hpos : (0 : ℝ) < ε / (14 * r + 1) := by positivity
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) / 3) (by norm_num)
    (by norm_num)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos))
  filter_upwards [eventually_ge_atTop (3 ^ L₀), eventually_ge_atTop 1] with N hN hN1
  have hL : L₀ ≤ Nat.log 3 N := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hN
  have h3 : 3 ^ Nat.log 3 N ≤ N := Nat.pow_log_le_self 3 (by omega)
  have hlt : N < 3 ^ (Nat.log 3 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hcard := card_csites_sdiff_cnear_le (r := r) hlt
  have hsites := two_mul_card_csites N
  have hδ := hL₀ _ hL
  generalize Nat.log 3 N = L at *
  have h6 : (6 : ℝ) ^ (L + 1) = 6 * 2 ^ L * 3 ^ L := by
    rw [pow_succ, show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
    ring
  have h23 : (2 : ℝ) ^ L * (14 * r + 1) < ε * 3 ^ L := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hδ
    linarith
  have hcardR : ((csites N \ cnear N r).card : ℝ) ≤ r * 6 ^ (L + 1) + r * N := by
    exact_mod_cast hcard
  have hsitesR : (2 : ℝ) * (csites N).card = N * (N + 1) := by exact_mod_cast hsites
  have h3R : (3 : ℝ) ^ L ≤ N := by exact_mod_cast h3
  have h2L : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h2pos : (0 : ℝ) < 2 ^ L := by positivity
  have e1 : (r : ℝ) * (6 * 2 ^ L * 3 ^ L) ≤ r * (6 * 2 ^ L * N) := by gcongr
  have e2 : (r : ℝ) * N ≤ r * (2 ^ L * N) := by
    apply mul_le_mul_of_nonneg_left _ hR
    nlinarith
  have e3 : (2 : ℝ) ^ L * (14 * r + 1) * N ≤ ε * 3 ^ L * N :=
    mul_le_mul_of_nonneg_right h23.le (by linarith)
  have e4 : ε * 3 ^ L * N ≤ ε * N * N := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_left h3R hε.le
  have e5 : (0 : ℝ) ≤ 2 ^ L * N := by positivity
  have e6 : (0 : ℝ) ≤ ε * N := by positivity
  rw [h6] at hcardR
  have key : (2 : ℝ) * (csites N \ cnear N r).card ≤ ε * (2 * (csites N).card) := by
    rw [hsitesR]
    nlinarith
  linarith

/-- **In characteristic 3 the unit twist `1` has the point mass at `0`**: at every scale the near
share of the carry-free triangle tends to `1`. -/
@[blueprint (title := "Carry-free sibling (characteristic 3): the near share of the twist 1 tends to 1 at every scale")]
theorem cnear_share_ge (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (1 - ε) * ((csites N).card : ℝ) ≤ (cnear N r).card := by
  filter_upwards [eventually_card_sdiff_le r hε] with N hN
  have h := card_sdiff_add_card_eq_card (cnear_subset N r)
  have hR : ((csites N \ cnear N r).card : ℝ) + (cnear N r).card = (csites N).card := by
    exact_mod_cast h
  linarith

/-- The sibling of the weakest open form of the crux (the left side of
`TwistBlocks.powTwo_share_lt_one_iff`) is false. -/
@[blueprint (title := "Carry-free sibling: the weakest form of the crux (near share below 1) is false in characteristic 3")]
theorem not_cshare_lt_one :
    ¬ ∃ κ : ℝ, 0 < κ ∧ ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
      ((cnear N r).card : ℝ) ≤ (1 - κ) * (csites N).card := by
  rintro ⟨κ, hκ, r, -, hev⟩
  obtain ⟨N, ⟨h1, h2⟩, hN⟩ :=
    ((hev.and (cnear_share_ge r (half_pos hκ))).and (eventually_ge_atTop 1)).exists
  have hsites := two_mul_card_csites N
  have hpos : (0 : ℝ) < (csites N).card := by
    have : 0 < (csites N).card := by nlinarith
    exact_mod_cast this
  nlinarith

/-- The sibling of `HalfAtom` at the twist `1` is false. -/
theorem not_cHalfAtom :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
      ((cnear N r).card : ℝ) ≤ (1 / 2 + ε) * (csites N).card := by
  intro h
  obtain ⟨r, hr, hev⟩ := h (1 / 4) (by norm_num)
  refine not_cshare_lt_one ⟨1 / 4, by norm_num, r, hr, hev.mono fun N hN => ?_⟩
  have e : (1 / 2 + 1 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
  rwa [e] at hN

/-! ### Where the sibling differs: exact resets and stacked runs -/

/-- Row `3^v` of the sibling is `1 + X^(3^v)`: an exact reset whose zero block is the whole row. -/
theorem cdigit_three_pow {v k : ℕ} (hk : 0 < k) (hkv : k < 3 ^ v) : cdigit (3 ^ v) k = 0 := by
  rw [cdigit_eq_zero_iff]
  exact Nat.prime_three.dvd_choose_pow hk.ne' hkv.ne

/-- In the integers the same row resets to depth `v + 1` only: `3^(v+2) ∤ 4^(3^v) - 1`.  The zero
block above the unit digit of `4^(3^v)` has length `v`, against `3^v - 1` in the sibling. -/
theorem not_dvd_four_pow_sub_one (v : ℕ) : ¬ 3 ^ (v + 2) ∣ 4 ^ (3 ^ v) - 1 := by
  intro h
  have h' : 3 ^ (v + 2) ∣ 2 ^ (2 * 3 ^ v) - 1 := by
    rwa [pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  have hpos : 0 < 3 ^ v := by positivity
  have hle := TwistZones.three_pow_dvd_two_pow_sub_one_le (m := 2 * 3 ^ v) (by omega) h'
  have hlog : Nat.log 3 (2 * 3 ^ v) = v := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]
      omega
  omega

/-- Column `3^s - 1` of the sibling vanishes in every row `n` with `3^s ∤ n + 1`. -/
theorem cdigit_col_eq_zero {s n : ℕ} (h : ¬ 3 ^ s ∣ n + 1) : cdigit n (3 ^ s - 1) = 0 := by
  induction s generalizing n with
  | zero => simp at h
  | succ s ih =>
    have hpos : 0 < 3 ^ s := by positivity
    have hk3 : (3 ^ (s + 1) - 1) % 3 = 2 := by
      rw [pow_succ]
      omega
    have hkd : (3 ^ (s + 1) - 1) / 3 = 3 ^ s - 1 := by
      rw [pow_succ]
      omega
    rw [cdigit_eq_zero_iff_step, hk3, hkd]
    by_cases hn : n % 3 = 2
    · right
      apply ih
      intro hd
      apply h
      have e : n + 1 = 3 * (n / 3 + 1) := by omega
      rw [e, pow_succ, mul_comm]
      exact Nat.mul_dvd_mul_left 3 hd
    · left
      have h3 : n % 3 = 0 ∨ n % 3 = 1 := by omega
      rcases h3 with h3 | h3 <;> rw [h3] <;> decide

/-- **Stacked runs in one column.**  Among the first `M * 3^s` rows, at most `M` have a nonzero
coefficient in column `3^s - 1`: the column is a stack of `M` runs of `3^s - 1` vanishing rows.
In the integer triangle a column of height `P` carries stacked runs of total length at most
`(1 + ε) P` (`TwistStack.stack_le`, for a bounded number of runs, given the Subspace Theorem). -/
@[blueprint (title := "Carry-free sibling: one column holds unboundedly many maximal runs (no stack bound in characteristic 3)")]
theorem card_col_nonzero_le (s M : ℕ) :
    ((range (M * 3 ^ s)).filter fun n => cdigit n (3 ^ s - 1) ≠ 0).card ≤ M := by
  have hpos : 0 < 3 ^ s := by positivity
  have hsub : ((range (M * 3 ^ s)).filter fun n => cdigit n (3 ^ s - 1) ≠ 0) ⊆
      (range M).image fun m => (m + 1) * 3 ^ s - 1 := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    obtain ⟨hlt, hne⟩ := hn
    have hdvd : 3 ^ s ∣ n + 1 := by
      by_contra hnd
      exact hne (cdigit_col_eq_zero hnd)
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · simp at hq
      · exact hq0
    have hqM : q ≤ M := by
      by_contra hcon
      have : (M + 1) * 3 ^ s ≤ q * 3 ^ s := Nat.mul_le_mul_right _ (by omega)
      have e : q * 3 ^ s = n + 1 := by rw [hq, mul_comm]
      have e2 : (M + 1) * 3 ^ s = M * 3 ^ s + 3 ^ s := by ring
      omega
    rw [mem_image]
    refine ⟨q - 1, mem_range.mpr (by omega), ?_⟩
    have e : q - 1 + 1 = q := by omega
    rw [e, mul_comm, ← hq]
    omega
  exact (card_le_card hsub).trans (card_image_le.trans (card_range M).le)

end NormalNumbers.ConjecturePoolDigits.TwistCharThree
