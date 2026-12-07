/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjecturePoolOneDigit

/-!
# Rungs below the digit-1 density (word-decay lane, lap 9)

`OneDigitDensity` (`ConjecturePoolOneDigit`) is the weakest open rung of the lane: the ternary
digit `1` has positive lower density in the triangle of `2^n`.  One might seek a mechanism
for it "even restricted to a positive share of rows".  This file shows that
restriction buys nothing, and names the first rung that is genuinely weaker.

* `rowOnes n`: the positions `j` (site `(n, j)`, digit `j − 1` of `2^n`) where `2^n` has digit `1`.
  `card_oneSites_eq_sum`: the triangle count is the sum of the row counts.
* **`oneDigitDensity_iff_rowShare`**: `OneDigitDensity ↔ OneDigitRowShare`, where
  `OneDigitRowShare` asks for `c, η > 0` such that eventually at least `η·N` rows `n ≤ N` have at
  least `c·n` digits `1`.  So "positive density on a positive share of rows" is the same
  statement: a row carries at most `n` sites, and the triangle has `≍ N²` sites.
* **`OneDigitIO`** (open node): for some `c > 0`, infinitely many `n` have at least `c·n` ternary
  digits `1` in `2^n`; equivalently, the number of digits `1` of `2^n` is not `o(n)`.
  `oneDigitIO_of_oneDigitDensity`.  This is the weakest rung of the ladder that still asks for a
  linear count in the middle of the row.

**Status of `OneDigitIO`.**  Open.  Conjectural (random model: `Binomial(h, 1/3)` per row;
numerically the digit `1` has frequency near `1/3` up to `n = 10^6`, Roettger–Ren,
arXiv:2511.03861).  Best proved: Stewart's `≫ log n / log log n` nonzero digits per row (Senge–Straus
qualitatively); Theorem A (`card_word_sub_le`) gives `≍ log N` digits `1` per row on average, from
the lowest `(2 − ε) log₃ N` columns.  Prior-work check (2026-12-05, web search only): no linear
lower bound for the nonzero ternary digits of `2^n`, even for infinitely many `n`, was found;
Radcliffe (arXiv:1605.02839) gives `s₁₀(2^n) > log₄ n` by an elementary argument.

**Difficulty check.**  Freedom to choose `n` does not reach the middle of the row: residue classes
of `n` fix only the lowest `log₃ n` digits (the period of `2` mod `3^J` is `2·3^(J−1)`), and the
value of `n log₃ 2 mod 1` fixes only the top `≍ log₃ n` digits.  Diophantine inputs bound runs per
row: Ridout gives no zero/two runs of length `≥ δ·h` (lap 8), so `≥ 1/δ` atoms per row, and
S-unit counts (Evertse–Schlickewei–Schmidt, Amoroso–Viada) give `(log n)^(1/5)`-type atom counts
for most `n`.  Quantitative Ridout does not count rows: one approximation `2^a ≈ b·3^c` gives a
run that persists, shrinking by `log₃ 2` per row, through `≍ L` rows on the same projective line.
Mechanism for `OneDigitIO`: none known.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter

/-! ### Row counts -/

/-- The positions `j` of row `n` (sites `(n, j)`, `1 ≤ j`, `3^j ≤ 2^n`) at which digit `j − 1`
of `2^n` is `1`. -/
noncomputable def rowOnes (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun j =>
    3^j ≤ 2^n ∧ 3^j ≤ 3 * ((1 * 2^n) % 3^j) ∧ 3 * ((1 * 2^n) % 3^j) < 2 * 3^j

theorem mem_rowOnes {n j : ℕ} :
    j ∈ rowOnes n ↔ 1 ≤ j ∧ j ≤ n ∧
      (3^j ≤ 2^n ∧ 3^j ≤ 3 * ((1 * 2^n) % 3^j) ∧ 3 * ((1 * 2^n) % 3^j) < 2 * 3^j) := by
  classical
  unfold rowOnes
  rw [Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem card_rowOnes_le (n : ℕ) : (rowOnes n).card ≤ n := by
  classical
  have h : rowOnes n ⊆ Finset.Icc 1 n := fun j hj => by
    rw [Finset.mem_Icc]; exact ⟨(mem_rowOnes.1 hj).1, (mem_rowOnes.1 hj).2.1⟩
  simpa using Finset.card_le_card h

/-- The triangle count of digits `1` is the sum of the row counts. -/
theorem card_oneSites_eq_sum (N : ℕ) :
    (oneSites 1 N).card = ∑ n ∈ Finset.Icc 1 N, (rowOnes n).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.Icc 1 N)]
  · refine Finset.sum_congr rfl fun n hnI => ?_
    refine Finset.card_nbij' (fun p => p.2) (fun j => (n, j)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hp, hpn⟩ := hp
      obtain ⟨hs, hd⟩ := mem_oneSites.1 hp
      obtain ⟨h1, _, hj, hpow, _⟩ := (mem_sites (by norm_num : 2 ≤ 3)).1
        (show (p.1, p.2) ∈ sites 2 3 N Set.univ from hs)
      rw [Finset.mem_coe, mem_rowOnes]
      rw [hpn] at hpow hd
      exact ⟨hj, OneDigit.le_of_three_pow_le_two_pow hpow, hpow, hd⟩
    · intro j hj
      rw [Finset.mem_coe, mem_rowOnes] at hj
      obtain ⟨hj1, hjn, hpow, hd⟩ := hj
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, rfl⟩
      rw [mem_oneSites]
      refine ⟨?_, hd⟩
      have hn1 : 1 ≤ n := le_trans hj1 hjn
      exact (mem_sites (by norm_num : 2 ≤ 3)).2
        ⟨hn1, (Finset.mem_Icc.1 hnI).2, hj1, hpow, Set.mem_univ _⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨_, hpn⟩ := hp
      ext <;> simp [hpn]
    · intro j _
      rfl
  · intro p hp
    obtain ⟨h1, hN, _⟩ := (mem_sites (by norm_num : 2 ≤ 3)).1
      (show (p.1, p.2) ∈ sites 2 3 N Set.univ from (mem_oneSites.1 hp).1)
    exact Finset.mem_Icc.2 ⟨h1, hN⟩

theorem card_sites_le_sq (N : ℕ) : (sites 2 3 N Set.univ).card ≤ 2 * N^2 := by
  classical
  have h : sites 2 3 N Set.univ ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 (2*N) := by
    rintro ⟨n, j⟩ hp
    obtain ⟨h1, hN, hj, hpow, _⟩ := (mem_sites (by norm_num : 2 ≤ 3)).1 hp
    have := OneDigit.le_of_three_pow_le_two_pow hpow
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  calc (sites 2 3 N Set.univ).card ≤ (Finset.Icc 1 N ×ˢ Finset.Icc 1 (2*N)).card :=
        Finset.card_le_card h
    _ = 2 * N^2 := by rw [Finset.card_product]; simp; ring

/-! ### Why quantitative Ridout does not count rows -/

/-- **Zero runs persist under doubling.**  If the window of length `r` below position `j` of `x`
is all zeros (`3^r·(x mod 3^j) < 3^j`) and `3^r'·2^t ≤ 3^r`, then the window of length `r'` below
`j` of `2^t·x` is all zeros: the run is eaten from below at `log₃ 2` digits per row and nothing
enters from above.  So one approximation `2^a ≈ b·3^c` (one projective line of the 2-dimensional
Subspace/Ridout problem) carries a long run through `≍ r` consecutive rows; a bound on the number
of lines bounds births, not rows. -/
theorem zeroRun_persists {x j r r' t : ℕ} (hx : 3^r * (x % 3^j) < 3^j)
    (h : 3^r' * 2^t ≤ 3^r) : 3^r' * ((2^t * x) % 3^j) < 3^j := by
  set y := x % 3^j with hy
  have hstep : 3^r' * (2^t * y) ≤ 3^r * y := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right y h
  have hlt : 2^t * y < 3^j := by
    have h1 : 2^t * y ≤ 3^r' * (2^t * y) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hmod : (2^t * x) % 3^j = 2^t * y := by
    have hx' : 2^t * x = 2^t * y + 3^j * (2^t * (x / 3^j)) := by
      conv_lhs => rw [← Nat.mod_add_div x (3^j)]
      rw [← hy]; ring
    rw [hx', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod]; omega

/-! ### The rungs -/

/-- **Row form of `OneDigitDensity`** (equivalent, `oneDigitDensity_iff_rowShare`): for some
`c, η > 0`, eventually at least `η·N` rows `n ≤ N` have at least `c·n` ternary digits `1`. -/
def OneDigitRowShare : Prop :=
  ∃ c η : ℚ, 0 < c ∧ 0 < η ∧ ∀ᶠ N in atTop,
    η * N ≤ ((Finset.Icc 1 N).filter fun n => c * n ≤ (rowOnes n).card).card

/-- **Open node, the weakest linear rung.**  For some `c > 0`, infinitely many `n` have at least
`c·n` ternary digits `1` in `2^n`: the number of digits `1` of `2^n` is not `o(n)`.

Conjectural.  Mechanism: none known; best proved per-row counts are `≫ log n / log log n`
(Stewart).  See the module docstring for the difficulty check. -/
def OneDigitIO : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∃ᶠ n in atTop, c * n ≤ (rowOnes n).card

theorem rowShare_of_oneDigitDensity (h : OneDigitDensity) : OneDigitRowShare := by
  classical
  obtain ⟨η, hη, hN⟩ := h
  refine ⟨η / 128, η / 128, by positivity, by positivity, ?_⟩
  filter_upwards [hN, eventually_ge_atTop 4] with N hN h4
  set G := (Finset.Icc 1 N).filter fun n => (η / 128) * n ≤ ((rowOnes n).card : ℚ)
  set B := (Finset.Icc 1 N).filter fun n => ¬ (η / 128) * n ≤ ((rowOnes n).card : ℚ)
  have hsplit : ((oneSites 1 N).card : ℚ) =
      ∑ n ∈ G, ((rowOnes n).card : ℚ) + ∑ n ∈ B, ((rowOnes n).card : ℚ) := by
    rw [card_oneSites_eq_sum, Nat.cast_sum, Finset.sum_filter_add_sum_filter_not]
  have hNq : (0 : ℚ) ≤ N := by positivity
  have hG : ∑ n ∈ G, ((rowOnes n).card : ℚ) ≤ G.card * N := by
    calc ∑ n ∈ G, ((rowOnes n).card : ℚ) ≤ ∑ _n ∈ G, (N : ℚ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnN : n ≤ N := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).2
          exact_mod_cast (card_rowOnes_le n).trans hnN
      _ = G.card * N := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBc : (B.card : ℚ) ≤ N := by
    have : B.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
  have hB : ∑ n ∈ B, ((rowOnes n).card : ℚ) ≤ (η / 128) * N * N := by
    calc ∑ n ∈ B, ((rowOnes n).card : ℚ) ≤ ∑ _n ∈ B, (η / 128) * (N : ℚ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hn
          have hnN : (n : ℚ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hmem).2
          push Not at hlt
          nlinarith
      _ = B.card * ((η / 128) * N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * ((η / 128) * N) := by
          apply mul_le_mul_of_nonneg_right hBc; positivity
      _ = (η / 128) * N * N := by ring
  have hf : (N : ℚ)^2 ≤ 64 * (sites 2 3 N Set.univ).card := by
    exact_mod_cast ternary_sq_le_mass h4
  have hN0 : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have key : (η / 128) * N * N ≤ G.card * N := by nlinarith
  exact le_of_mul_le_mul_right key hN0

theorem oneDigitDensity_of_rowShare (h : OneDigitRowShare) : OneDigitDensity := by
  classical
  obtain ⟨c, η, hc, hη, hN⟩ := h
  refine ⟨c * η^2 / 8, by positivity, ?_⟩
  filter_upwards [hN] with N hN
  set G := (Finset.Icc 1 N).filter fun n => c * n ≤ ((rowOnes n).card : ℚ)
  set M : ℕ := ⌊η * N / 2⌋₊
  set G' := G.filter fun n => M < n
  have hηN : (0 : ℚ) ≤ η * N / 2 := by positivity
  have hM : (M : ℚ) ≤ η * N / 2 := Nat.floor_le hηN
  have hlow : (G.filter fun n => ¬ M < n).card ≤ M := by
    have hsub : (G.filter fun n => ¬ M < n) ⊆ Finset.Icc 1 M := by
      intro n hn
      obtain ⟨hnG, hnM⟩ := Finset.mem_filter.1 hn
      have h1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hnG).1).1
      exact Finset.mem_Icc.2 ⟨h1, by omega⟩
    simpa using Finset.card_le_card hsub
  have hG'c : η * N / 2 ≤ (G'.card : ℚ) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := G) (fun n => M < n)
    have : (G.card : ℚ) = G'.card + (G.filter fun n => ¬ M < n).card := by
      exact_mod_cast hsum.symm
    have hlowq : ((G.filter fun n => ¬ M < n).card : ℚ) ≤ M := by exact_mod_cast hlow
    linarith
  have hbig : ∀ n ∈ G', η * N / 2 ≤ (n : ℚ) := by
    intro n hn
    have hMn : M + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_filter.1 hn).2
    have hlt : η * N / 2 < (M : ℚ) + 1 := Nat.lt_floor_add_one _
    have : ((M + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast hMn
    push_cast at this
    linarith
  have hones : (G'.card : ℚ) * (c * (η * N / 2)) ≤ (oneSites 1 N).card := by
    rw [card_oneSites_eq_sum, Nat.cast_sum]
    calc (G'.card : ℚ) * (c * (η * N / 2)) = ∑ _n ∈ G', c * (η * N / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ G', ((rowOnes n).card : ℚ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnG := (Finset.mem_filter.1 hn).1
          have hcn := (Finset.mem_filter.1 hnG).2
          have := hbig n hn
          nlinarith
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((rowOnes n).card : ℚ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsites : ((sites 2 3 N Set.univ).card : ℚ) ≤ 2 * N^2 := by
    exact_mod_cast card_sites_le_sq N
  have h1 : (η * N / 2) * (c * (η * N / 2)) ≤ (G'.card : ℚ) * (c * (η * N / 2)) :=
    mul_le_mul_of_nonneg_right hG'c (by positivity)
  have h2 : c * η^2 / 8 * ((sites 2 3 N Set.univ).card : ℚ) ≤ c * η^2 / 8 * (2 * N^2) :=
    mul_le_mul_of_nonneg_left hsites (by positivity)
  nlinarith

/-- **Positive density on a positive share of rows is the same rung.**  `OneDigitDensity`
(positive lower density of the ternary digit `1` in the triangle of `2^n`) holds iff, for some
`c, η > 0`, eventually at least `η·N` rows `n ≤ N` carry at least `c·n` digits `1`. -/
@[blueprint (title := "Digit-1 density in the powers of 2 is equivalent to linear digit-1 counts on a positive share of rows")]
theorem oneDigitDensity_iff_rowShare : OneDigitDensity ↔ OneDigitRowShare :=
  ⟨rowShare_of_oneDigitDensity, oneDigitDensity_of_rowShare⟩

theorem oneDigitIO_of_rowShare (h : OneDigitRowShare) : OneDigitIO := by
  classical
  obtain ⟨c, η, hc, hη, hN⟩ := h
  refine ⟨c, hc, Filter.frequently_atTop.2 fun n₀ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((n₀ : ℚ) / η)
  obtain ⟨N, hNev, hNbig⟩ := (hN.and (eventually_ge_atTop N₁)).exists
  by_contra hcon
  push Not at hcon
  have hsub : ((Finset.Icc 1 N).filter fun n => c * n ≤ ((rowOnes n).card : ℚ)) ⊆
      Finset.range n₀ := by
    intro n hn
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    exact absurd (Finset.mem_filter.1 hn).2 (not_le.2 (hcon n hge))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hq : η * N ≤ (n₀ : ℚ) := hNev.trans (by exact_mod_cast hcard)
  have hN₁q : (N₁ : ℚ) ≤ N := by exact_mod_cast hNbig
  have : (n₀ : ℚ) / η < N := lt_of_lt_of_le hN₁ hN₁q
  rw [div_lt_iff₀ hη] at this
  linarith [mul_comm (N : ℚ) η]

/-- The digit-1 density implies the weakest linear rung. -/
@[blueprint (title := "Digit-1 density in the powers of 2 implies infinitely many rows with linearly many digits 1")]
theorem oneDigitIO_of_oneDigitDensity (h : OneDigitDensity) : OneDigitIO :=
  oneDigitIO_of_rowShare (rowShare_of_oneDigitDensity h)

end NormalNumbers.ConjecturePoolDigits
