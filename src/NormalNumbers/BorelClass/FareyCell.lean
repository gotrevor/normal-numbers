/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.FibbinaryGeom

/-!
# Cells of `√D` by Farey packing: depth `log₂ X`, exponent `7/10`

Lane D, lap 3.

Write `Q = 2^ℓ`, `F = freeWords ℓ` (the `11`-free `ℓ`-bit words, `|F| = fib (ℓ+2) ≈ Q^s`,
`s = log₂ φ ≈ 0.694`).  The `D < M²` whose first `ℓ` binary digits of `√D` are `11`-free map
injectively (for `2M ≤ Q`) to grid points `(k, m) ∈ F × [0, M)` whose residue
`(A_k - 2km) mod Q` lies below `2M` (`card_prefixFree_le_gridCount`).  A trapezoid majorant on
`ℤ/Q` bounds that count by `4 M² F / Q` plus a weighted sum, over steps `h`, of the geometric sums
`G_M(2hk) = ∑_{m<M} e(-2hkm/Q)` along `k ∈ F` (`gridCount_le`).  The weights are
`≈ min(M/Q, Q/(M h²))`: **flat** for `h ≤ Q/M`.  This is where the cell differs from its two edges
(`BlockDiscrepancy`, `FibbinaryGeom`), whose sawtooth weights `1/h` load the small steps `h = 1, 3`
with the fibbinary points near `0, 1/2, 1/3`, and cap that route at `0.7408`.

With flat weights, what matters is the **average over steps** of the near counts.  That is the
bilinear count `nearPairs ℓ T J = #{(u, k) : T ≤ u < 2T, k ∈ F, ‖u k / Q‖ ≤ 2^(-J)}`, and the
crux of this file is (`nearPairs_le`)

  `nearPairs ℓ (2^a) J ≤ C · F · (φ^(a-J) + 2^(a-J))`   for `a + J ≤ ℓ`,

i.e. `≈ F ((Tδ)^s + Tδ)` with `T = 2^a`, `δ = 2^(-J)`, against `card_near_le`'s per-step
`T · F δ^s`.  **Mechanism (Farey packing).**  A near pair `(u, k)` puts `k` within
`ρ = 2^(ℓ-J-a)` of `b Q / q` for the reduced fraction `b/q = v/u` (`nearPairs_le_shells`).
Group the fractions in dyadic shells `2^i ≤ q < 2^(i+1)`.  Two distinct fractions of a shell are
`≥ Q/4^(i+1)` apart, so the balls of radius `R_i = 2^(ℓ-2i-3)` about them are disjoint
(`nearFrac_disjoint`).  The fibbinary set is Ahlfors-regular of dimension `s`
(`card_free_window_le`, `fib_le_card_free_block`): a ball of radius `ρ` about a point holds at
most `≈ (ρ/R)^s` of what the concentric ball of radius `R` holds once it holds anything.  So a
shell carries at most `≈ F (ρ/R_i)^s` (`shell_sum_le_decay`), and for the large shells, where
`ρ > R_i`, each `k` is near few fractions (`shell_sum_le_overlap`).  Summing shells, each with
multiplicity `T/q`, gives the bound; it is elementary and uniform.

Numerics (`experiments/borel_class/farey_probe.py`, exact): `nearPairs / (F (φ^(a-J) + 2^(a-J)))`
is at most `2.2` over all `a + J ≤ ℓ ≤ 16`; the full majorant error stays `≈ 15 … 25 · F` for
`ℓ = 14`, `M²/Q = 4 … 1024`, while the per-step route grows like `F M^0.306`.

**Result.**  `#{D < M² : first ℓ digits of √D are 11-free} ≤ C F (M²/Q + ℓ + 1)` whenever
`4M ≤ Q` (`prefixFree_card_le_farey`): the random-model count, up to a constant, all the way to
`Q ≈ M²/ℓ`.  At depth `log₂ X` this is `X^(s + o(1))`:
`deepPrefix_one_seven_tenths : DeepPrefix 1 (7/10)` and
`deepPrefixNonsquare_log_seven_tenths : DeepPrefixNonsquare (log₂ X) (7/10)`.
Compare `FibbinaryGeom.deepPrefixNonsquare_five_sixths` (depth `⅚ log₂ X`, exponent `3/4`).

**Weight.**  A family statement about `√D`, `D < X`: the exponent `log₂ φ` is the random-model
value at depth `log₂ X`, so this depth is settled up to `X^o(1)`.  Going deeper (`A > 1`) needs
`Q > M²`, where each cell holds `< 1` expected point: a different regime (the cells must be
resolved one by one, `FibbinaryCellPoisson`).  Nothing here touches a single `D`.
-/

namespace NormalNumbers.BorelClass.FareyCell

open Finset NormalNumbers NormalNumbers.BorelClass.SqrtBlock NormalNumbers.BorelClass.CellSieve
  NormalNumbers.BorelClass.BlockDiscrepancy NormalNumbers.BorelClass.FibbinaryGeom

/-! ### Regularity of the fibbinary words -/

/-- **Upper regularity.**  A window of `2^c + 1` consecutive integers holds at most
`2 fib (c + 2)` words of `freeWords ℓ`. -/
lemma card_free_window_le (ℓ c x : ℕ) (hc : c ≤ ℓ) :
    ((freeWords ℓ).filter fun k => x ≤ k ∧ k ≤ x + 2 ^ c).card ≤ 2 * Nat.fib (c + 2) := by
  classical
  set S := (freeWords ℓ).filter fun k => x ≤ k ∧ k ≤ x + 2 ^ c
  have hc0 : 0 < 2 ^ c := by positivity
  have hmaps : ∀ k ∈ S, (k / 2 ^ c - x / 2 ^ c, k % 2 ^ c) ∈ range 2 ×ˢ freeWords c := by
    intro k hk
    obtain ⟨hkF, -, hkx⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, mod_mem_freeWords hc hkF⟩
    have h1 : k / 2 ^ c ≤ (x + 2 ^ c) / 2 ^ c := Nat.div_le_div_right hkx
    rw [Nat.add_div_right _ hc0] at h1
    omega
  have hinj : Set.InjOn (fun k => (k / 2 ^ c - x / 2 ^ c, k % 2 ^ c)) S := by
    intro k hk k' hk' h
    simp only [Prod.mk.injEq] at h
    have hxk : x / 2 ^ c ≤ k / 2 ^ c := Nat.div_le_div_right (Finset.mem_filter.mp hk).2.1
    have hxk' : x / 2 ^ c ≤ k' / 2 ^ c := Nat.div_le_div_right (Finset.mem_filter.mp hk').2.1
    have hd : k / 2 ^ c = k' / 2 ^ c := by omega
    rw [← Nat.div_add_mod k (2 ^ c), ← Nat.div_add_mod k' (2 ^ c), hd, h.2]
  calc S.card ≤ (range 2 ×ˢ freeWords c).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 * Nat.fib (c + 2) := by rw [Finset.card_product, card_range, card_freeWords]

/-- **Lower regularity.**  The words of `freeWords ℓ` that agree with `k₀` above digit `d`
number at least `fib (d + 1)`. -/
lemma fib_le_card_free_block (ℓ d k₀ : ℕ) (hk₀ : k₀ ∈ freeWords ℓ) (hdℓ : d ≤ ℓ) :
    Nat.fib (d + 1) ≤ ((freeWords ℓ).filter fun k => k / 2 ^ d = k₀ / 2 ^ d).card := by
  classical
  rcases d with _ | d
  · simp only [Nat.fib_one, pow_zero, Nat.div_one]
    exact Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, rfl⟩⟩
  · set B := k₀ / 2 ^ (d + 1) with hB
    have hk₀' := mem_freeWords.mp hk₀
    have hBlt : B < 2 ^ (ℓ - (d + 1)) := by
      rw [hB, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hdℓ]
      exact hk₀'.1
    have hmaps : ∀ w ∈ freeWords d, 2 ^ (d + 1) * B + w ∈
        (freeWords ℓ).filter fun k => k / 2 ^ (d + 1) = k₀ / 2 ^ (d + 1) := by
      intro w hw
      have hw' := mem_freeWords.mp hw
      have hwd : w < 2 ^ (d + 1) :=
        hw'.1.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
      refine Finset.mem_filter.mpr ⟨mem_freeWords.mpr ⟨?_, ?_⟩, ?_⟩
      · calc 2 ^ (d + 1) * B + w < 2 ^ (d + 1) * B + 2 ^ (d + 1) := by omega
          _ = 2 ^ (d + 1) * (B + 1) := by ring
          _ ≤ 2 ^ (d + 1) * 2 ^ (ℓ - (d + 1)) := Nat.mul_le_mul_left _ hBlt
          _ = 2 ^ ℓ := by rw [← pow_add, Nat.add_sub_cancel' hdℓ]
      · intro i hi hbits
        rw [Nat.testBit_two_pow_mul_add B hwd, Nat.testBit_two_pow_mul_add B hwd] at hbits
        have hwbit : ∀ j, d ≤ j → w.testBit j = false := fun j hj =>
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hw'.1 (Nat.pow_le_pow_right (by norm_num) hj))
        by_cases h1 : i + 1 < d + 1
        · rw [if_pos (by omega), if_pos h1] at hbits
          by_cases h2 : i + 1 < d
          · exact hw'.2 i h2 hbits
          · rw [hwbit (i + 1) (by omega)] at hbits
            simp at hbits
        · by_cases h0 : i < d + 1
          · rw [if_pos h0, if_neg h1, hwbit i (by omega)] at hbits
            simp at hbits
          · rw [if_neg h0, if_neg h1] at hbits
            obtain ⟨j, rfl⟩ : ∃ j, i = j + (d + 1) := ⟨i - (d + 1), by omega⟩
            rw [show j + (d + 1) - (d + 1) = j by omega,
              show j + (d + 1) + 1 - (d + 1) = j + 1 by omega, hB, Nat.testBit_div_two_pow,
              Nat.testBit_div_two_pow, show j + 1 + (d + 1) = j + (d + 1) + 1 by omega] at hbits
            exact hk₀'.2 (j + (d + 1)) hi hbits
      · rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hwd, add_zero]
    have hinj : Set.InjOn (fun w => 2 ^ (d + 1) * B + w) (freeWords d) := by
      intro w _ w' _ h; simpa using h
    calc Nat.fib (d + 1 + 1) = (freeWords d).card := by rw [card_freeWords]
      _ ≤ _ := Finset.card_le_card_of_injOn _ hmaps hinj

/-! ### Fractions and Farey shells -/

/-- The words within `r` of `b 2^ℓ / q`: `|q k - b 2^ℓ| ≤ q r`. -/
noncomputable def nearFrac (ℓ q b r : ℕ) : Finset ℕ :=
  (freeWords ℓ).filter fun k => Int.natAbs ((q : ℤ) * k - (b : ℤ) * 2 ^ ℓ) ≤ q * r

lemma natAbs_le_iff_bounds {x : ℤ} {n : ℕ} : x.natAbs ≤ n ↔ -(n : ℤ) ≤ x ∧ x ≤ n := by
  rw [← abs_le, Int.abs_eq_natAbs, Nat.cast_le]

lemma mem_nearFrac {ℓ q b r k : ℕ} :
    k ∈ nearFrac ℓ q b r ↔ k ∈ freeWords ℓ ∧
      -((q * r : ℕ) : ℤ) ≤ (q : ℤ) * k - (b : ℤ) * 2 ^ ℓ ∧
        (q : ℤ) * k - (b : ℤ) * 2 ^ ℓ ≤ ((q * r : ℕ) : ℤ) := by
  unfold nearFrac
  rw [Finset.mem_filter, natAbs_le_iff_bounds]

/-- Reduced fractions `b/q ∈ [0, 1]` with `2^i ≤ q < 2^(i+1)`, as pairs `(q, b)`. -/
def shell (i : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico (2 ^ i) (2 ^ (i + 1))) ×ˢ range (2 ^ (i + 1) + 1)).filter fun p =>
    p.2 ≤ p.1 ∧ Nat.Coprime p.1 p.2

lemma ne_of_mem_shell {i : ℕ} {p p' : ℕ × ℕ} (hp : p ∈ shell i) (hp' : p' ∈ shell i)
    (hne : p ≠ p') : p.1 * p'.2 ≠ p'.1 * p.2 := by
  intro h
  have hq := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
  have hc := (Finset.mem_filter.mp hp).2.2
  have hc' := (Finset.mem_filter.mp hp').2.2
  have hq0 : 0 < p.1 := lt_of_lt_of_le (by positivity) hq
  have h1 : p.1 ∣ p'.1 := hc.dvd_of_dvd_mul_right ⟨p'.2, h.symm⟩
  have h2 : p'.1 ∣ p.1 := hc'.dvd_of_dvd_mul_right ⟨p.2, h⟩
  have e1 : p.1 = p'.1 := Nat.dvd_antisymm h1 h2
  have e2 : p'.2 = p.2 := by
    rw [← e1] at h
    exact Nat.eq_of_mul_eq_mul_left hq0 h
  exact hne (Prod.ext e1 e2.symm)

/-- **Farey packing.**  Distinct fractions of one shell have disjoint balls of radius
`2^(ℓ-2i-3)`. -/
lemma nearFrac_disjoint (ℓ i q b q' b' : ℕ) (hq : q < 2 ^ (i + 1)) (hq' : q' < 2 ^ (i + 1))
    (hne : q * b' ≠ q' * b) (h2i : 2 * i + 3 ≤ ℓ) :
    Disjoint (nearFrac ℓ q b (2 ^ (ℓ - 2 * i - 3))) (nearFrac ℓ q' b' (2 ^ (ℓ - 2 * i - 3))) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  set R := 2 ^ (ℓ - 2 * i - 3) with hR
  have h1 := (Finset.mem_filter.mp hk).2
  have h2 := (Finset.mem_filter.mp hk').2
  set X : ℤ := (q : ℤ) * k - (b : ℤ) * 2 ^ ℓ
  set Y : ℤ := (q' : ℤ) * k - (b' : ℤ) * 2 ^ ℓ
  have hX : |X| ≤ (q : ℤ) * R := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  have hY : |Y| ≤ (q' : ℤ) * R := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  have e : ((q' : ℤ) * b - q * b') * 2 ^ ℓ = q * Y - q' * X := by
    simp only [X, Y]; ring
  have hZ : |(q : ℤ) * Y - q' * X| ≤ q * (q' * R) + q' * (q * R) := by
    calc |(q : ℤ) * Y - q' * X| ≤ |(q : ℤ) * Y| + |(q' : ℤ) * X| := abs_sub _ _
      _ = q * |Y| + q' * |X| := by
          rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      _ ≤ q * (q' * R) + q' * (q * R) := by gcongr
  have hne' : (q' : ℤ) * b - q * b' ≠ 0 := by
    intro h0
    apply hne
    have : ((q * b' : ℕ) : ℤ) = ((q' * b : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hW : (2 : ℤ) ^ ℓ ≤ |((q' : ℤ) * b - q * b') * 2 ^ ℓ| := by
    rw [abs_mul, abs_of_pos (show (0 : ℤ) < 2 ^ ℓ by positivity)]
    have := Int.one_le_abs hne'
    calc (2 : ℤ) ^ ℓ = 1 * 2 ^ ℓ := by ring
      _ ≤ |(q' : ℤ) * b - q * b'| * 2 ^ ℓ := by gcongr
  rw [e] at hW
  have hqq : (q : ℤ) * q' < 2 ^ (2 * i + 2) := by
    have : q * q' < 2 ^ (i + 1) * 2 ^ (i + 1) := Nat.mul_lt_mul'' hq hq'
    rw [← pow_add, show i + 1 + (i + 1) = 2 * i + 2 by ring] at this
    exact_mod_cast this
  have hQ : (2 : ℤ) ^ ℓ = 2 ^ (2 * i + 2) * (2 * R) := by
    rw [hR]; push_cast
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hR0 : (0 : ℤ) < R := by positivity
  nlinarith [mul_lt_mul_of_pos_right hqq hR0]

/-- **A shell, by decay.**  If the radius `2^e` is at most half the packing radius, the
shell holds at most `2 fib(e+3) F / fib(ℓ-2i-3)` near words. -/
lemma shell_sum_le_decay (ℓ i e : ℕ) (h : 2 * i + e + 4 ≤ ℓ) :
    Nat.fib (ℓ - 2 * i - 3) * ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 (2 ^ e)).card ≤
      2 * Nat.fib (e + 3) * Nat.fib (ℓ + 2) := by
  classical
  set R := 2 ^ (ℓ - 2 * i - 3) with hR
  set d := ℓ - 2 * i - 4 with hd
  have hdR : 2 * 2 ^ d = R := by rw [hR, hd, ← pow_succ']; congr 1; omega
  have hed : 2 ^ e ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hper : ∀ p ∈ shell i, Nat.fib (ℓ - 2 * i - 3) * (nearFrac ℓ p.1 p.2 (2 ^ e)).card ≤
      (nearFrac ℓ p.1 p.2 R).card * (2 * Nat.fib (e + 3)) := by
    intro p hp
    have hq0 : 0 < p.1 := lt_of_lt_of_le (by positivity)
      (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
    have hq0Z : (0 : ℤ) < p.1 := by exact_mod_cast hq0
    rcases (nearFrac ℓ p.1 p.2 (2 ^ e)).eq_empty_or_nonempty with h0 | ⟨k₀, hk₀⟩
    · rw [h0, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    · obtain ⟨hk₀F, hk₀1, hk₀2⟩ := mem_nearFrac.mp hk₀
      have hup : (nearFrac ℓ p.1 p.2 (2 ^ e)).card ≤ 2 * Nat.fib (e + 3) := by
        set m₀ := (nearFrac ℓ p.1 p.2 (2 ^ e)).min' ⟨k₀, hk₀⟩
        have hm₀ := Finset.min'_mem (nearFrac ℓ p.1 p.2 (2 ^ e)) ⟨k₀, hk₀⟩
        obtain ⟨-, hm1, hm2⟩ := mem_nearFrac.mp hm₀
        have hsub : nearFrac ℓ p.1 p.2 (2 ^ e) ⊆
            (freeWords ℓ).filter fun k => m₀ ≤ k ∧ k ≤ m₀ + 2 ^ (e + 1) := by
          intro k hk
          obtain ⟨hkF, hk1, hk2⟩ := mem_nearFrac.mp hk
          refine Finset.mem_filter.mpr ⟨hkF, Finset.min'_le _ _ hk, ?_⟩
          have hlin : (p.1 : ℤ) * ((k : ℤ) - m₀) ≤ p.1 * (2 ^ (e + 1) : ℕ) := by
            push_cast at hk2 hm1 ⊢
            rw [pow_succ]; nlinarith
          have := le_of_mul_le_mul_left hlin hq0Z
          omega
        exact (Finset.card_le_card hsub).trans (card_free_window_le ℓ (e + 1) m₀ (by omega))
      have hlow : Nat.fib (ℓ - 2 * i - 3) ≤ (nearFrac ℓ p.1 p.2 R).card := by
        have hb := fib_le_card_free_block ℓ d k₀ hk₀F (by omega)
        rw [show d + 1 = ℓ - 2 * i - 3 by omega] at hb
        refine hb.trans (Finset.card_le_card fun k hk => ?_)
        obtain ⟨hkF, hkd⟩ := Finset.mem_filter.mp hk
        refine mem_nearFrac.mpr ⟨hkF, ?_⟩
        have e1 := Nat.div_add_mod k (2 ^ d)
        have e2 := Nat.div_add_mod k₀ (2 ^ d)
        have m1 := Nat.mod_lt k (show 0 < 2 ^ d by positivity)
        have m2 := Nat.mod_lt k₀ (show 0 < 2 ^ d by positivity)
        have hkk' : k < k₀ + 2 ^ d ∧ k₀ < k + 2 ^ d := by
          rw [hkd] at e1
          omega
        have hkk1 : (k : ℤ) - k₀ < 2 ^ d := by
          have : ((k : ℕ) : ℤ) < ((k₀ + 2 ^ d : ℕ) : ℤ) := by exact_mod_cast hkk'.1
          push_cast at this; linarith
        have hkk2 : (k₀ : ℤ) - k < 2 ^ d := by
          have : ((k₀ : ℕ) : ℤ) < ((k + 2 ^ d : ℕ) : ℤ) := by exact_mod_cast hkk'.2
          push_cast at this; linarith
        have hedZ : ((2 : ℤ) ^ e) ≤ 2 ^ d := by exact_mod_cast hed
        have hRd : R = 2 * 2 ^ d := hdR.symm
        rw [hRd]
        push_cast at hk₀1 hk₀2 ⊢
        have a1 := mul_lt_mul_of_pos_left hkk1 hq0Z
        have a2 := mul_lt_mul_of_pos_left hkk2 hq0Z
        have a3 := mul_le_mul_of_nonneg_left hedZ hq0Z.le
        constructor <;> nlinarith
      exact Nat.mul_le_mul hlow hup
  have hdisj : ((shell i : Set (ℕ × ℕ))).PairwiseDisjoint (fun p => nearFrac ℓ p.1 p.2 R) := by
    intro p hp p' hp' hne
    have hp1 := (Finset.mem_Ico.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1).2
    have hp1' := (Finset.mem_Ico.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1).1).2
    exact nearFrac_disjoint ℓ i p.1 p.2 p'.1 p'.2 hp1 hp1'
      (ne_of_mem_shell (Finset.mem_coe.mp hp) (Finset.mem_coe.mp hp') hne) (by omega)
  have htot : ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 R).card ≤ Nat.fib (ℓ + 2) := by
    rw [← Finset.card_biUnion hdisj, ← card_freeWords]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun p _ => Finset.filter_subset _ _)
  calc Nat.fib (ℓ - 2 * i - 3) * ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 (2 ^ e)).card
      = ∑ p ∈ shell i, Nat.fib (ℓ - 2 * i - 3) * (nearFrac ℓ p.1 p.2 (2 ^ e)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 R).card * (2 * Nat.fib (e + 3)) :=
        Finset.sum_le_sum hper
    _ = (∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 R).card) * (2 * Nat.fib (e + 3)) := by
        rw [Finset.sum_mul]
    _ ≤ Nat.fib (ℓ + 2) * (2 * Nat.fib (e + 3)) := Nat.mul_le_mul_right _ htot
    _ = 2 * Nat.fib (e + 3) * Nat.fib (ℓ + 2) := by ring

/-- **A shell, by overlap.**  Each word is near at most `2^(2i+3+e)/2^ℓ + 2` fractions of the
shell. -/
lemma shell_sum_le_overlap (ℓ i e : ℕ) :
    ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 (2 ^ e)).card ≤
      Nat.fib (ℓ + 2) * (2 ^ (2 * i + 3 + e) / 2 ^ ℓ + 2) := by
  classical
  set N := 2 ^ (2 * i + 2) with hN
  set ρ := 2 ^ e with hρ
  set Q := 2 ^ ℓ with hQ
  have hQ0 : 0 < Q := by positivity
  have hswap : ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 ρ).card =
      ∑ k ∈ freeWords ℓ, ((shell i).filter fun p =>
        Int.natAbs ((p.1 : ℤ) * k - (p.2 : ℤ) * 2 ^ ℓ) ≤ p.1 * ρ).card := by
    unfold nearFrac
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, ← card_freeWords, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  set S := (shell i).filter fun p =>
    Int.natAbs ((p.1 : ℤ) * k - (p.2 : ℤ) * 2 ^ ℓ) ≤ p.1 * ρ
  set lo := N * (k - ρ) / Q
  set hi := N * (k + ρ) / Q
  have hmaps : ∀ p ∈ S, N * p.2 / p.1 ∈ Finset.Icc lo hi := by
    intro p hp
    obtain ⟨hps, hpn⟩ := Finset.mem_filter.mp hp
    have hq0 : 0 < p.1 := lt_of_lt_of_le (by positivity)
      (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hps).1).1).1
    obtain ⟨h1, h2⟩ := natAbs_le_iff_bounds.mp hpn
    push_cast at h1 h2
    have hb1 : p.2 * Q ≤ p.1 * (k + ρ) := by
      have : ((p.2 * Q : ℕ) : ℤ) ≤ ((p.1 * (k + ρ) : ℕ) : ℤ) := by
        push_cast; rw [hQ]; push_cast; linarith
      exact_mod_cast this
    have hb2 : p.1 * (k - ρ) ≤ p.2 * Q := by
      rcases le_or_gt ρ k with hk | hk
      · have : ((p.1 * (k - ρ) : ℕ) : ℤ) ≤ ((p.2 * Q : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hk]; rw [hQ]; push_cast; linarith
        exact_mod_cast this
      · rw [Nat.sub_eq_zero_of_le hk.le, mul_zero]; exact Nat.zero_le _
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le hq0]
      have a1 : lo * Q ≤ N * (k - ρ) := Nat.div_mul_le_self _ _
      have a2 : lo * Q * p.1 ≤ N * p.2 * Q := by
        calc lo * Q * p.1 ≤ N * (k - ρ) * p.1 := Nat.mul_le_mul_right _ a1
          _ = N * (p.1 * (k - ρ)) := by ring
          _ ≤ N * (p.2 * Q) := Nat.mul_le_mul_left _ hb2
          _ = N * p.2 * Q := by ring
      have a3 : lo * p.1 * Q ≤ N * p.2 * Q := by rw [mul_right_comm]; exact a2
      exact Nat.le_of_mul_le_mul_right a3 hQ0
    · rw [Nat.le_div_iff_mul_le hQ0]
      have a1 : N * p.2 / p.1 * p.1 ≤ N * p.2 := Nat.div_mul_le_self _ _
      have a2 : N * p.2 / p.1 * Q * p.1 ≤ N * (k + ρ) * p.1 := by
        calc N * p.2 / p.1 * Q * p.1 = N * p.2 / p.1 * p.1 * Q := by ring
          _ ≤ N * p.2 * Q := Nat.mul_le_mul_right _ a1
          _ = N * (p.2 * Q) := by ring
          _ ≤ N * (p.1 * (k + ρ)) := Nat.mul_le_mul_left _ hb1
          _ = N * (k + ρ) * p.1 := by ring
      exact Nat.le_of_mul_le_mul_right a2 hq0
  have hinj : Set.InjOn (fun p : ℕ × ℕ => N * p.2 / p.1) S := by
    intro p hp p' hp' hz
    by_contra hne
    have hps := (Finset.mem_filter.mp hp).1
    have hps' := (Finset.mem_filter.mp hp').1
    have hcross := ne_of_mem_shell hps hps' hne
    have hq := Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hps).1).1
    have hq' := Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hps').1).1
    have hq0 : 0 < p.1 := lt_of_lt_of_le (by positivity) hq.1
    have hq0' : 0 < p'.1 := lt_of_lt_of_le (by positivity) hq'.1
    set z := N * p.2 / p.1 with hzdef
    have hz' : N * p'.2 / p'.1 = z := hz.symm
    have u1 : z * p.1 ≤ N * p.2 := Nat.div_mul_le_self _ _
    have u2 : N * p.2 < (z + 1) * p.1 := by
      rw [hzdef, add_mul, one_mul]; exact Nat.lt_div_mul_add hq0
    have u3 : z * p'.1 ≤ N * p'.2 := by rw [← hz']; exact Nat.div_mul_le_self _ _
    have u4 : N * p'.2 < (z + 1) * p'.1 := by
      rw [← hz', add_mul, one_mul]; exact Nat.lt_div_mul_add hq0'
    have hqq : p.1 * p'.1 < N := by
      have := Nat.mul_lt_mul'' hq.2 hq'.2
      rwa [← pow_add, show i + 1 + (i + 1) = 2 * i + 2 by ring] at this
    have hcrossZ : (p.1 : ℤ) * p'.2 ≠ (p'.1 : ℤ) * p.2 := by exact_mod_cast hcross
    have v1 : (N : ℤ) * ((p.2 : ℤ) * p'.1 - (p'.2 : ℤ) * p.1) < (p.1 : ℤ) * p'.1 := by
      have w1 : ((N * p.2 : ℕ) : ℤ) < (((z + 1) * p.1 : ℕ) : ℤ) := by exact_mod_cast u2
      have w2 : ((z * p'.1 : ℕ) : ℤ) ≤ ((N * p'.2 : ℕ) : ℤ) := by exact_mod_cast u3
      push_cast at w1 w2
      nlinarith
    have v2 : (N : ℤ) * ((p'.2 : ℤ) * p.1 - (p.2 : ℤ) * p'.1) < (p.1 : ℤ) * p'.1 := by
      have w1 : ((N * p'.2 : ℕ) : ℤ) < (((z + 1) * p'.1 : ℕ) : ℤ) := by exact_mod_cast u4
      have w2 : ((z * p.1 : ℕ) : ℤ) ≤ ((N * p.2 : ℕ) : ℤ) := by exact_mod_cast u1
      push_cast at w1 w2
      nlinarith
    have hqqZ : (p.1 : ℤ) * p'.1 < N := by exact_mod_cast hqq
    have hd : (p.2 : ℤ) * p'.1 - (p'.2 : ℤ) * p.1 = 0 := by
      by_contra hd0
      rcases lt_or_gt_of_ne hd0 with hlt | hgt
      · have : (1 : ℤ) ≤ (p'.2 : ℤ) * p.1 - (p.2 : ℤ) * p'.1 := by linarith
        nlinarith
      · have : (1 : ℤ) ≤ (p.2 : ℤ) * p'.1 - (p'.2 : ℤ) * p.1 := by linarith
        nlinarith
    apply hcrossZ
    linarith
  calc S.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = hi + 1 - lo := Nat.card_Icc _ _
    _ ≤ 2 ^ (2 * i + 3 + e) / 2 ^ ℓ + 2 := by
        have h2N : 2 * N * ρ = 2 ^ (2 * i + 3 + e) := by
          rw [hN, hρ, ← pow_succ', ← pow_add]
        rw [← h2N]
        change N * (k + ρ) / Q + 1 - N * (k - ρ) / Q ≤ 2 * N * ρ / Q + 2
        rcases le_or_gt ρ k with hk | hk
        · have hle : N * (k + ρ) ≤ N * (k - ρ) + 2 * N * ρ := by
            have : k + ρ ≤ (k - ρ) + 2 * ρ := by omega
            calc N * (k + ρ) ≤ N * ((k - ρ) + 2 * ρ) := Nat.mul_le_mul_left _ this
              _ = N * (k - ρ) + 2 * N * ρ := by ring
          have key : N * (k + ρ) / Q ≤ N * (k - ρ) / Q + 2 * N * ρ / Q + 1 := by
            calc N * (k + ρ) / Q ≤ (N * (k - ρ) + 2 * N * ρ) / Q := Nat.div_le_div_right hle
              _ ≤ N * (k - ρ) / Q + 2 * N * ρ / Q + 1 := by
                  rw [Nat.add_div hQ0]; split_ifs <;> omega
          have z1 := Nat.zero_le (N * (k - ρ) / Q)
          have z2 := Nat.zero_le (2 * N * ρ / Q)
          have z3 := Nat.zero_le (N * (k + ρ) / Q)
          omega
        · have h0 : k - ρ = 0 := by omega
          have : N * (k + ρ) ≤ 2 * N * ρ := by
            calc N * (k + ρ) ≤ N * (2 * ρ) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 * N * ρ := by ring
          have := Nat.div_le_div_right (c := Q) this
          rw [h0, mul_zero, Nat.zero_div]
          have z2 := Nat.zero_le (2 * N * ρ / Q)
          have z3 := Nat.zero_le (N * (k + ρ) / Q)
          omega

/-! ### Near pairs -/

/-- `T ≤ u < 2T`, `k` an `11`-free `ℓ`-bit word, `u k` within `2^ℓ / 2^J` of `0` mod `2^ℓ`. -/
noncomputable def nearPairs (ℓ T J : ℕ) : ℕ :=
  ((Ico T (2 * T) ×ˢ freeWords ℓ).filter fun p =>
    dist0 (2 ^ ℓ) (p.1 * p.2) * 2 ^ J ≤ 2 ^ ℓ).card

lemma nearPairs_mono (ℓ T : ℕ) {J J' : ℕ} (h : J ≤ J') : nearPairs ℓ T J' ≤ nearPairs ℓ T J := by
  unfold nearPairs
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, le_trans ?_ hp.2⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)

/-- At most `T/q + 2` multiples of `q` in `[T, 2T)`. -/
lemma card_multiples_le (T q : ℕ) (hq : 0 < q) :
    ((Ico T (2 * T)).filter fun u => q ∣ u).card ≤ T / q + 2 := by
  classical
  have hmaps : ∀ u ∈ (Ico T (2 * T)).filter fun u => q ∣ u, u / q ∈ Ico (T / q) (2 * T / q + 1) := by
    intro u hu
    obtain ⟨hu1, -⟩ := Finset.mem_filter.mp hu
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hu1
    exact Finset.mem_Ico.mpr ⟨Nat.div_le_div_right h1,
      Nat.lt_succ_of_le (Nat.div_le_div_right h2.le)⟩
  have hinj : Set.InjOn (fun u => u / q) ((Ico T (2 * T)).filter fun u => q ∣ u) := by
    intro u hu u' hu' h
    have d1 := (Finset.mem_filter.mp hu).2
    have d2 := (Finset.mem_filter.mp hu').2
    simp only at h
    calc u = u / q * q := (Nat.div_mul_cancel d1).symm
      _ = u' / q * q := by rw [h]
      _ = u' := Nat.div_mul_cancel d2
  refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [Nat.card_Ico]
  have : 2 * T / q ≤ T / q + T / q + 1 := by
    rw [two_mul, Nat.add_div hq]; split_ifs <;> omega
  have h0 := Nat.zero_le (T / q)
  have h0' := Nat.zero_le (2 * T / q)
  omega

/-- **The fibre decomposition.**  A near pair `(u, k)` puts `k` within `2^(ℓ-J-a)` of `b Q/q`,
`b/q = v/u` reduced; each `(b/q, k)` comes from at most `2^(a-i) + 2` steps `u`. -/
lemma nearPairs_le_shells (ℓ a J : ℕ) (haJ : a + J ≤ ℓ) :
    nearPairs ℓ (2 ^ a) J ≤ ∑ i ∈ range (a + 1), (2 ^ (a - i) + 2) *
      ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 (2 ^ (ℓ - J - a))).card := by
  classical
  set T := 2 ^ a with hT
  set ρ := 2 ^ (ℓ - J - a) with hρ
  set Q := 2 ^ ℓ with hQ
  have hT0 : 0 < T := by positivity
  have hQ0 : 0 < Q := by positivity
  set W : ℕ → Finset ℕ := fun q => (Ico T (2 * T)).filter fun u => q ∣ u with hW
  set U := (range (a + 1)).biUnion fun i => (shell i).biUnion fun p =>
    (nearFrac ℓ p.1 p.2 ρ).biUnion fun k => W p.1 ×ˢ {k} with hU
  have hsub : ((Ico T (2 * T) ×ˢ freeWords ℓ).filter fun p =>
      dist0 Q (p.1 * p.2) * 2 ^ J ≤ Q) ⊆ U := by
    rintro ⟨u, k⟩ hp
    obtain ⟨hp1, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨huI, hkF⟩ := Finset.mem_product.mp hp1
    obtain ⟨hu1, hu2⟩ := Finset.mem_Ico.mp huI
    have hkQ : k < Q := (mem_freeWords.mp hkF).1
    have hu0 : 0 < u := lt_of_lt_of_le hT0 hu1
    -- the nearest multiple `v Q` of `Q` to `u k`
    set r := u * k % Q with hr
    have hrQ : r < Q := Nat.mod_lt _ hQ0
    have hdm := Nat.div_add_mod (u * k) Q
    set v := if r ≤ Q - r then u * k / Q else u * k / Q + 1 with hv
    have hdist : dist0 Q (u * k) ≤ 2 ^ (ℓ - J) := by
      have h2 : Q = 2 ^ (ℓ - J) * 2 ^ J := by rw [hQ, ← pow_add]; congr 1; omega
      have h3 : dist0 Q (u * k) * 2 ^ J ≤ 2 ^ (ℓ - J) * 2 ^ J := by rw [← h2]; exact hpd
      exact Nat.le_of_mul_le_mul_right h3 (by positivity)
    have hnear : -((2 ^ (ℓ - J) : ℕ) : ℤ) ≤ (u : ℤ) * k - (v : ℤ) * Q ∧
        (u : ℤ) * k - (v : ℤ) * Q ≤ ((2 ^ (ℓ - J) : ℕ) : ℤ) := by
      unfold dist0 at hdist
      rw [← hr] at hdist
      have hdmZ : ((Q * (u * k / Q) + r : ℕ) : ℤ) = ((u * k : ℕ) : ℤ) := by rw [hdm]
      push_cast at hdmZ
      by_cases hc : r ≤ Q - r
      · have hv' : v = u * k / Q := by rw [hv, if_pos hc]
        rw [hv']
        have : r ≤ 2 ^ (ℓ - J) := le_trans (le_min le_rfl hc) hdist
        constructor <;> push_cast <;> nlinarith
      · have hv' : v = u * k / Q + 1 := by rw [hv, if_neg hc]
        rw [hv']
        have : Q - r ≤ 2 ^ (ℓ - J) := le_trans (le_min (by omega) le_rfl) hdist
        have hQr : ((Q - r : ℕ) : ℤ) = (Q : ℤ) - r := by push_cast [Nat.cast_sub hrQ.le]; ring
        constructor <;> push_cast <;> nlinarith
    have hvu : v ≤ u := by
      have : u * k / Q < u := by
        rw [Nat.div_lt_iff_lt_mul hQ0]; exact Nat.mul_lt_mul_of_pos_left hkQ hu0
      rw [hv]; split_ifs <;> omega
    set g := Nat.gcd u v with hg
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hu0
    set q := u / g with hq
    set b := v / g with hb
    have hqg : q * g = u := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
    have hbg : b * g = v := Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h, zero_mul] at hqg; omega
      · exact h
    have hcop : Nat.Coprime q b := Nat.coprime_div_gcd_div_gcd hg0
    have hbq : b ≤ q := Nat.div_le_div_right hvu
    set i := Nat.log 2 q with hi
    have hi1 : 2 ^ i ≤ q := Nat.pow_log_le_self 2 hq0.ne'
    have hi2 : q < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hqu : q ≤ u := Nat.div_le_self _ _
    have hia : i < a + 1 := by
      have : 2 ^ i < 2 ^ (a + 1) := by
        calc 2 ^ i ≤ q := hi1
          _ ≤ u := hqu
          _ < 2 * T := hu2
          _ = 2 ^ (a + 1) := by rw [hT, pow_succ]; ring
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    have hshell : (q, b) ∈ shell i := by
      unfold shell
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨hi1, hi2⟩, Finset.mem_range.mpr (by omega)⟩, hbq, hcop⟩
    have hkn : k ∈ nearFrac ℓ q b ρ := by
      refine mem_nearFrac.mpr ⟨hkF, ?_⟩
      have hgZ : (0 : ℤ) < g := by exact_mod_cast hg0
      have e1 : (u : ℤ) * k - (v : ℤ) * Q = g * ((q : ℤ) * k - (b : ℤ) * 2 ^ ℓ) := by
        have a1 : (u : ℤ) = q * g := by exact_mod_cast hqg.symm
        have a2 : (v : ℤ) = b * g := by exact_mod_cast hbg.symm
        rw [a1, a2, hQ]; push_cast; ring
      rw [e1] at hnear
      have hTu : (2 : ℤ) ^ a ≤ (q : ℤ) * g := by
        have : ((2 ^ a : ℕ) : ℤ) ≤ ((q * g : ℕ) : ℤ) := by exact_mod_cast (hqg ▸ hu1)
        push_cast at this; exact this
      have hpow : ((2 ^ (ℓ - J) : ℕ) : ℤ) = 2 ^ a * ((2 ^ (ℓ - J - a) : ℕ) : ℤ) := by
        push_cast; rw [← pow_add]; congr 1; omega
      rw [hpow] at hnear
      obtain ⟨n1, n2⟩ := hnear
      have hρZ : (((q * ρ : ℕ)) : ℤ) = q * ((2 ^ (ℓ - J - a) : ℕ) : ℤ) := by
        rw [hρ]; push_cast; ring
      rw [hρZ]
      have hP0 : (0 : ℤ) ≤ ((2 ^ (ℓ - J - a) : ℕ) : ℤ) := by positivity
      generalize ((2 ^ (ℓ - J - a) : ℕ) : ℤ) = P at hP0 n1 n2 ⊢
      generalize (q : ℤ) * k - (b : ℤ) * 2 ^ ℓ = X at n1 n2 ⊢
      have hPa : (2 : ℤ) ^ a * P ≤ q * g * P := mul_le_mul_of_nonneg_right hTu hP0
      constructor
      · by_contra hc
        push_neg at hc
        have h1 : (g : ℤ) * X < g * -(q * P) := mul_lt_mul_of_pos_left hc hgZ
        have e : (g : ℤ) * -(q * P) = -(q * g * P) := by ring
        linarith
      · by_contra hc
        push_neg at hc
        have h1 : (g : ℤ) * (q * P) < g * X := mul_lt_mul_of_pos_left hc hgZ
        have e : (g : ℤ) * (q * P) = q * g * P := by ring
        linarith
    have hW' : u ∈ W q := Finset.mem_filter.mpr ⟨huI, ⟨g, hqg.symm⟩⟩
    simp only [hU, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_range.mpr hia, (q, b), hshell, k, hkn,
      Finset.mem_product.mpr ⟨hW', Finset.mem_singleton_self k⟩⟩
  have hcount : U.card ≤ ∑ i ∈ range (a + 1), (2 ^ (a - i) + 2) *
      ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 ρ).card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi => ?_)
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    refine Finset.card_biUnion_le.trans ?_
    have hq1 := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
    have hq0 : 0 < p.1 := lt_of_lt_of_le (by positivity) hq1
    have hWle : (W p.1).card ≤ 2 ^ (a - i) + 2 := by
      refine (card_multiples_le T p.1 hq0).trans ?_
      have : T / p.1 ≤ 2 ^ (a - i) := by
        calc T / p.1 ≤ T / 2 ^ i := Nat.div_le_div_left hq1 (by positivity)
          _ = 2 ^ (a - i) := by
              rw [hT, Nat.pow_div (by have := Finset.mem_range.mp hi; omega) (by norm_num)]
      omega
    calc ∑ k ∈ nearFrac ℓ p.1 p.2 ρ, (W p.1 ×ˢ {k}).card
        = ∑ k ∈ nearFrac ℓ p.1 p.2 ρ, (W p.1).card := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_product, Finset.card_singleton, mul_one]
      _ ≤ ∑ k ∈ nearFrac ℓ p.1 p.2 ρ, (2 ^ (a - i) + 2) := Finset.sum_le_sum fun k _ => hWle
      _ = (2 ^ (a - i) + 2) * (nearFrac ℓ p.1 p.2 ρ).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  unfold nearPairs
  exact (Finset.card_le_card hsub).trans hcount

open Real in
/-- **The crux: Farey packing of the fibbinary words.**
`nearPairs ℓ (2^a) J ≤ C F (φ^(a-J) + 2^(a-J))`, i.e. `F ((Tδ)^s + Tδ)` with `T = 2^a`,
`δ = 2^(-J)`, `s = log₂ φ`. -/
theorem nearPairs_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ a J : ℕ, a + J ≤ ℓ →
    (nearPairs ℓ (2 ^ a) J : ℝ) ≤
      C * Nat.fib (ℓ + 2) * (goldenRatio ^ a / goldenRatio ^ J + 2 ^ a / 2 ^ J) := by
  have hφ1 := one_lt_goldenRatio
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hφ2 : 2 < goldenRatio ^ 2 := by rw [goldenRatio_sq]; linarith
  set ω : ℝ := 2 / goldenRatio ^ 2 with hω
  have hω0 : 0 ≤ ω := by positivity
  have hω1 : ω < 1 := by rw [hω, div_lt_one (by positivity)]; exact hφ2
  set K : ℝ := 6 * goldenRatio ^ 7 + 120 with hK
  have hK0 : 0 ≤ K := by positivity
  have h1ω : 0 < 1 - ω := by linarith
  refine ⟨K * (1 / (1 - ω) + 2), by positivity, fun ℓ a J haJ => ?_⟩
  have hsh := nearPairs_le_shells ℓ a J haJ
  set e := ℓ - J - a with he
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  set A : ℝ := goldenRatio ^ a / goldenRatio ^ J with hA
  set B : ℝ := (2 : ℝ) ^ a / 2 ^ J with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ i ∈ range (a + 1),
      ((((2 ^ (a - i) + 2) * ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 (2 ^ e)).card : ℕ)) : ℝ) ≤
        K * F * (A * ω ^ (a - i) + B * (1 / 2) ^ (a - i)) := by
    intro i hi
    have hia : i ≤ a := by have := Finset.mem_range.mp hi; omega
    generalize hS : ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 (2 ^ e)).card = S
    have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    push_cast
    by_cases hdec : 2 * i + e + 4 ≤ ℓ
    · -- decay
      have hd := shell_sum_le_decay ℓ i e hdec
      rw [hS] at hd
      set m := ℓ - 2 * i - 3 with hm
      have hm1 : 1 ≤ m := by omega
      have hfibm : goldenRatio ^ m ≤ goldenRatio ^ 2 * Nat.fib m := by
        rcases Nat.lt_or_ge m 2 with hm2 | hm2
        · have : m = 1 := by omega
          rw [this, Nat.fib_one]; push_cast; nlinarith
        · obtain ⟨t, ht⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
          rw [ht, pow_add, mul_comm]
          have := goldenRatio_pow_le_fib t
          exact mul_le_mul_of_nonneg_left this (by positivity)
      have hfe : (Nat.fib (e + 3) : ℝ) ≤ goldenRatio ^ (e + 2) := fib_succ_le_goldenRatio_pow (e + 2)
      have hdR : (Nat.fib m : ℝ) * S ≤ 2 * goldenRatio ^ (e + 2) * F := by
        have : ((Nat.fib m * S : ℕ) : ℝ) ≤ ((2 * Nat.fib (e + 3) * Nat.fib (ℓ + 2) : ℕ) : ℝ) := by
          exact_mod_cast hd
        push_cast at this
        calc (Nat.fib m : ℝ) * S ≤ 2 * Nat.fib (e + 3) * F := this
          _ ≤ 2 * goldenRatio ^ (e + 2) * F := by gcongr
      have hSφ : goldenRatio ^ m * S ≤ 2 * goldenRatio ^ (e + 4) * F := by
        calc goldenRatio ^ m * S ≤ goldenRatio ^ 2 * Nat.fib m * S := by gcongr
          _ = goldenRatio ^ 2 * (Nat.fib m * S) := by ring
          _ ≤ goldenRatio ^ 2 * (2 * goldenRatio ^ (e + 2) * F) := by gcongr
          _ = 2 * goldenRatio ^ (e + 4) * F := by ring
      have hexp : goldenRatio ^ (e + 4) * goldenRatio ^ J * (goldenRatio ^ 2) ^ (a - i) =
          goldenRatio ^ 7 * goldenRatio ^ a * goldenRatio ^ m := by
        simp only [← pow_mul, ← pow_add]
        congr 1; omega
      have hωp : ω ^ (a - i) = 2 ^ (a - i) / (goldenRatio ^ 2) ^ (a - i) := by rw [hω, div_pow]
      have key : (2 : ℝ) ^ (a - i) * S ≤ 2 * goldenRatio ^ 7 * F * (A * ω ^ (a - i)) := by
        have hden : 0 < goldenRatio ^ J * (goldenRatio ^ 2) ^ (a - i) * goldenRatio ^ m := by
          positivity
        have eq1 : 2 * goldenRatio ^ 7 * F * (A * ω ^ (a - i)) =
            (2 * F * 2 ^ (a - i) * (goldenRatio ^ 7 * goldenRatio ^ a) * goldenRatio ^ m) /
              (goldenRatio ^ J * (goldenRatio ^ 2) ^ (a - i) * goldenRatio ^ m) := by
          rw [hA, hωp]; field_simp
        rw [eq1, le_div_iff₀ hden]
        calc (2 : ℝ) ^ (a - i) * S * (goldenRatio ^ J * (goldenRatio ^ 2) ^ (a - i) * goldenRatio ^ m)
            = (2 : ℝ) ^ (a - i) * (goldenRatio ^ m * S) *
                (goldenRatio ^ J * (goldenRatio ^ 2) ^ (a - i)) := by ring
          _ ≤ (2 : ℝ) ^ (a - i) * (2 * goldenRatio ^ (e + 4) * F) *
                (goldenRatio ^ J * (goldenRatio ^ 2) ^ (a - i)) := by gcongr
          _ = 2 * F * 2 ^ (a - i) *
                (goldenRatio ^ (e + 4) * goldenRatio ^ J * (goldenRatio ^ 2) ^ (a - i)) := by ring
          _ = 2 * F * 2 ^ (a - i) * (goldenRatio ^ 7 * goldenRatio ^ a) * goldenRatio ^ m := by
              rw [hexp]; ring
      calc ((2 : ℝ) ^ (a - i) + 2) * S ≤ 3 * 2 ^ (a - i) * S := by
            have : (2 : ℝ) ≤ 2 * 2 ^ (a - i) := by
              have : (1 : ℝ) ≤ 2 ^ (a - i) := one_le_pow₀ (by norm_num)
              linarith
            nlinarith
        _ = 3 * (2 ^ (a - i) * S) := by ring
        _ ≤ 3 * (2 * goldenRatio ^ 7 * F * (A * ω ^ (a - i))) := by gcongr
        _ ≤ K * F * (A * ω ^ (a - i) + B * (1 / 2) ^ (a - i)) := by
            rw [hK]
            have h1 : 0 ≤ F * (A * ω ^ (a - i)) := by positivity
            have h2 : 0 ≤ F * (B * (1 / 2) ^ (a - i)) := by positivity
            nlinarith
    · -- overlap
      have ho := shell_sum_le_overlap ℓ i e
      rw [hS] at ho
      have hfl : ((2 ^ (2 * i + 3 + e) / 2 ^ ℓ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * i + 3 + e) / 2 ^ ℓ := by
        rw [le_div_iff₀ (by positivity)]
        have := Nat.div_mul_le_self (2 ^ (2 * i + 3 + e)) (2 ^ ℓ)
        exact_mod_cast this
      have hoR : (S : ℝ) ≤ F * ((2 : ℝ) ^ (2 * i + 3 + e) / 2 ^ ℓ + 2) := by
        have : ((S : ℕ) : ℝ) ≤ ((Nat.fib (ℓ + 2) * (2 ^ (2 * i + 3 + e) / 2 ^ ℓ + 2) : ℕ) : ℝ) := by
          exact_mod_cast ho
        push_cast at this
        calc (S : ℝ) ≤ F * (((2 ^ (2 * i + 3 + e) / 2 ^ ℓ : ℕ) : ℝ) + 2) := by
              rw [hF]; exact_mod_cast this
          _ ≤ F * ((2 : ℝ) ^ (2 * i + 3 + e) / 2 ^ ℓ + 2) := by gcongr
      have he' : e + J + a = ℓ := by omega
      have hJa : a + J ≤ 2 * i + 3 := by omega
      have t1 : (2 : ℝ) ^ (a - i) * ((2 : ℝ) ^ (2 * i + 3 + e) / 2 ^ ℓ) =
          8 * (B * (1 / 2) ^ (a - i)) := by
        obtain ⟨t, ht⟩ : ∃ t, a = i + t := ⟨a - i, by omega⟩
        have hai : a - i = t := by omega
        have hℓ' : ℓ = e + J + i + t := by omega
        rw [hB, hai, hℓ', ht, show 2 * i + 3 + e = (i + 3) + (i + e) by ring]
        simp only [pow_add, one_div, inv_pow]
        field_simp
        ring
      have t2 : (2 : ℝ) ^ (a - i) * 2 ≤ 32 * (B * (1 / 2) ^ (a - i)) := by
        rw [hB, one_div, inv_pow]
        rw [show 32 * ((2 : ℝ) ^ a / 2 ^ J * (2 ^ (a - i))⁻¹) = 2 ^ 5 * 2 ^ a / (2 ^ J * 2 ^ (a - i)) by
          field_simp; norm_num]
        rw [le_div_iff₀ (by positivity), ← pow_succ, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((2 : ℝ) ^ (a - i) + 2) * S ≤ 3 * 2 ^ (a - i) * S := by
            have : (2 : ℝ) ≤ 2 * 2 ^ (a - i) := by
              have : (1 : ℝ) ≤ 2 ^ (a - i) := one_le_pow₀ (by norm_num)
              linarith
            nlinarith
        _ ≤ 3 * 2 ^ (a - i) * (F * ((2 : ℝ) ^ (2 * i + 3 + e) / 2 ^ ℓ + 2)) := by gcongr
        _ = 3 * F * (2 ^ (a - i) * ((2 : ℝ) ^ (2 * i + 3 + e) / 2 ^ ℓ) + 2 ^ (a - i) * 2) := by ring
        _ ≤ 3 * F * (8 * (B * (1 / 2) ^ (a - i)) + 32 * (B * (1 / 2) ^ (a - i))) := by
            rw [t1]; gcongr
        _ = 120 * F * (B * (1 / 2) ^ (a - i)) := by ring
        _ ≤ K * F * (A * ω ^ (a - i) + B * (1 / 2) ^ (a - i)) := by
            rw [hK]
            have h1 : 0 ≤ F * (A * ω ^ (a - i)) := by positivity
            have h2 : 0 ≤ F * (B * (1 / 2) ^ (a - i)) := by positivity
            have h3 : 0 ≤ goldenRatio ^ 7 := by positivity
            nlinarith
  have hgeo : ∀ x : ℝ, 0 ≤ x → x < 1 → ∑ i ∈ range (a + 1), x ^ (a - i) ≤ 1 / (1 - x) := by
    intro x hx0 hx1
    have h := Finset.sum_range_reflect (fun j => x ^ j) (a + 1)
    simp only [add_tsub_cancel_right] at h
    rw [h, Finset.range_eq_Ico]
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := a + 1) hx0 hx1
    simpa using this
  have hcast : (nearPairs ℓ (2 ^ a) J : ℝ) ≤ ∑ i ∈ range (a + 1),
      ((((2 ^ (a - i) + 2) * ∑ p ∈ shell i, (nearFrac ℓ p.1 p.2 (2 ^ e)).card : ℕ)) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hsh
  calc (nearPairs ℓ (2 ^ a) J : ℝ)
      ≤ ∑ i ∈ range (a + 1), K * F * (A * ω ^ (a - i) + B * (1 / 2) ^ (a - i)) :=
        hcast.trans (Finset.sum_le_sum hterm)
    _ = K * F * (A * ∑ i ∈ range (a + 1), ω ^ (a - i) +
          B * ∑ i ∈ range (a + 1), (1 / 2 : ℝ) ^ (a - i)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ K * F * (A * (1 / (1 - ω)) + B * (1 / (1 - 1 / 2))) := by
        gcongr
        · exact hgeo ω hω0 hω1
        · exact hgeo (1 / 2) (by norm_num) (by norm_num)
    _ ≤ K * (1 / (1 - ω) + 2) * F * (A + B) := by
        have h1 : 0 < 1 - ω := by linarith
        have h2 : (0 : ℝ) ≤ 1 / (1 - ω) := by positivity
        rw [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
        have : 0 ≤ K * F := by positivity
        nlinarith [mul_nonneg this hA0, mul_nonneg this hB0, mul_nonneg (mul_nonneg this hA0) h2,
          mul_nonneg (mul_nonneg this hB0) h2]

/-! ### From `√D` to grid points -/

/-- `A_k = ((-k²) mod Q²) / Q`, the offset of the progression of block `k`. -/
def gridA (Q k : ℕ) : ℤ := ((-((k : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) / Q

/-- Grid points `(k, m)`, `k ∈ freeWords ℓ`, `m < M`, with `(A_k - 2km) mod Q < L`. -/
noncomputable def gridCount (ℓ M L : ℕ) : ℕ :=
  ((freeWords ℓ ×ˢ range M).filter fun p =>
    (gridA (2 ^ ℓ) p.1 - 2 * p.1 * p.2) % (2 ^ ℓ : ℤ) < L).card

open Classical in
/-- **The reduction.**  For `2M ≤ 2^ℓ`, `D ↦ (n mod Q, n / Q)`, `n = ⌊Q √D⌋`, is injective and
lands on grid points below `2M`: `D Q² - n² = (-n²) mod Q² ≤ 2n < 2MQ`. -/
theorem card_prefixFree_le_gridCount (ℓ M : ℕ) (hM : 2 * M ≤ 2 ^ ℓ) :
    ((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card ≤
      gridCount ℓ M (2 * M) := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ ℓ := ⟨_, rfl⟩
  rw [← hQ] at hM
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hQZ' : ((Q : ℕ) : ℤ) = (2 : ℤ) ^ ℓ := by rw [hQ]; push_cast; ring
  have h4 : (4 : ℕ) ^ ℓ = Q ^ 2 := by rw [hQ, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hmaps : ∀ D ∈ (range (M ^ 2)).filter (fun D : ℕ => PrefixFree ℓ (Real.sqrt D)),
      (Nat.sqrt (D * Q ^ 2) % Q, Nat.sqrt (D * Q ^ 2) / Q) ∈
        (freeWords ℓ ×ˢ range M).filter fun p =>
          (gridA Q p.1 - 2 * p.1 * p.2) % (Q : ℤ) < 2 * M := by
    intro D hD
    obtain ⟨hDM, hP⟩ := Finset.mem_filter.mp hD
    have hDM' := Finset.mem_range.mp hDM
    obtain ⟨n, hn⟩ : ∃ n, n = Nat.sqrt (D * Q ^ 2) := ⟨_, rfl⟩
    rw [← hn]
    have hn1 : n ^ 2 ≤ D * Q ^ 2 := by rw [hn]; exact Nat.sqrt_le' _
    have hn2 : D * Q ^ 2 < (n + 1) ^ 2 := by rw [hn]; exact Nat.lt_succ_sqrt' _
    have hnMQ : n < M * Q := by
      rw [hn, Nat.sqrt_lt']
      calc D * Q ^ 2 < M ^ 2 * Q ^ 2 := Nat.mul_lt_mul_of_pos_right hDM' (by positivity)
        _ = (M * Q) ^ 2 := by ring
    have hk : n % Q ∈ freeWords ℓ := by
      rw [mem_freeWords]
      refine ⟨by rw [hQ] at hQ0 ⊢; exact Nat.mod_lt _ hQ0, ?_⟩
      have := (prefixFree_iff_word D ℓ).mp hP
      rwa [h4, ← hQ, ← hn] at this
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, Finset.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hQ0).mpr hnMQ)⟩, ?_⟩
    -- the residue: `Q y + B = D Q² - n² ≤ 2n < 2MQ`
    set k := n % Q with hkdef
    set m := n / Q with hmdef
    have hnkm : m * Q + k = n := Nat.div_add_mod' n Q
    have hrho := rho_block Q m k hQ0
    rw [hnkm] at hrho
    have ht : (-((n : ℤ) ^ 2)) % ((Q : ℤ) ^ 2) = (D : ℤ) * Q ^ 2 - n ^ 2 := by
      have a1 : ((n ^ 2 : ℕ) : ℤ) ≤ ((D * Q ^ 2 : ℕ) : ℤ) := by exact_mod_cast hn1
      have a2 : ((D * Q ^ 2 : ℕ) : ℤ) < (((n + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hn2
      have a3 : ((2 * n + 1 : ℕ) : ℤ) ≤ ((Q ^ 2 : ℕ) : ℤ) := by
        have : 2 * n + 1 ≤ Q ^ 2 := by nlinarith
        exact_mod_cast this
      push_cast at a1 a2 a3
      rw [show -((n : ℤ) ^ 2) = ((D : ℤ) * Q ^ 2 - n ^ 2) + (-(D : ℤ)) * Q ^ 2 by ring,
        Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by linarith) (by nlinarith)
    unfold rho at hrho
    rw [ht] at hrho
    set y : ℤ := (gridA Q k - 2 * k * m) % (Q : ℤ) with hydef
    have hy0 : 0 ≤ y := Int.emod_nonneg _ (by exact_mod_cast hQ0.ne')
    have hB0 : (0 : ℤ) ≤ ((-((k : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) % Q :=
      Int.emod_nonneg _ (by exact_mod_cast hQ0.ne')
    have hrhoZ : (D : ℤ) * Q ^ 2 - n ^ 2 =
        Q * ((((-((k : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) / Q - 2 * k * m) % Q) +
          ((-((k : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) % Q := by
      exact_mod_cast hrho
    have hyeq : y = (((-((k : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) / Q - 2 * k * m) % Q := by
      rw [hydef, gridA]
    rw [← hyeq] at hrhoZ
    have hlt : (D : ℤ) * Q ^ 2 - n ^ 2 < 2 * M * Q := by
      have a2 : ((D * Q ^ 2 : ℕ) : ℤ) < (((n + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hn2
      have a4 : ((n + 1 : ℕ) : ℤ) ≤ ((M * Q : ℕ) : ℤ) := by exact_mod_cast hnMQ
      push_cast at a2 a4
      nlinarith
    have hQZ : (0 : ℤ) < Q := by exact_mod_cast hQ0
    have : (Q : ℤ) * y < Q * (2 * M) := by nlinarith
    exact lt_of_mul_lt_mul_left this hQZ.le
  have hinj : Set.InjOn (fun D => (Nat.sqrt (D * Q ^ 2) % Q, Nat.sqrt (D * Q ^ 2) / Q))
      ((range (M ^ 2)).filter (fun D : ℕ => PrefixFree ℓ (Real.sqrt D))) := by
    intro D hD D' hD' h
    simp only [Prod.mk.injEq] at h
    have hn : Nat.sqrt (D * Q ^ 2) = Nat.sqrt (D' * Q ^ 2) := by
      rw [← Nat.div_add_mod' (Nat.sqrt (D * Q ^ 2)) Q, ← Nat.div_add_mod' (Nat.sqrt (D' * Q ^ 2)) Q,
        h.1, h.2]
    have hDM' := Finset.mem_range.mp (Finset.mem_filter.mp hD).1
    obtain ⟨n, hn0⟩ : ∃ n, n = Nat.sqrt (D * Q ^ 2) := ⟨_, rfl⟩
    have a1 : n ^ 2 ≤ D * Q ^ 2 := by rw [hn0]; exact Nat.sqrt_le' _
    have a2 : D * Q ^ 2 < (n + 1) ^ 2 := by rw [hn0]; exact Nat.lt_succ_sqrt' _
    have b1 : n ^ 2 ≤ D' * Q ^ 2 := by rw [hn0, hn]; exact Nat.sqrt_le' _
    have b2 : D' * Q ^ 2 < (n + 1) ^ 2 := by rw [hn0, hn]; exact Nat.lt_succ_sqrt' _
    have hnMQ : n < M * Q := by
      rw [hn0, Nat.sqrt_lt']
      calc D * Q ^ 2 < M ^ 2 * Q ^ 2 := Nat.mul_lt_mul_of_pos_right hDM' (by positivity)
        _ = (M * Q) ^ 2 := by ring
    have hgap : 2 * n + 1 < Q ^ 2 := by nlinarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (D + 1) * Q ^ 2 ≤ D' * Q ^ 2 := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (D' + 1) * Q ^ 2 ≤ D * Q ^ 2 := Nat.mul_le_mul_right _ hlt
      nlinarith
  unfold gridCount
  rw [← hQ, ← hQZ']
  exact Finset.card_le_card_of_injOn _ hmaps hinj

/-- The trapezoid weight of step `h` (`CellSieve.norm_coef_le` with `P = 2^p` ramps):
`min(2P/Q, Q/(4P d²))`, `d = min(h, Q - h)`.  Flat up to `d ≈ Q/P`. -/
noncomputable def wt (ℓ p h : ℕ) : ℝ :=
  min (2 * 2 ^ p / (2 : ℝ) ^ ℓ) ((2 : ℝ) ^ ℓ / (4 * 2 ^ p * ((min h (2 ^ ℓ - h) : ℕ) : ℝ) ^ 2))

/-- **The trapezoid majorant on `ℤ/Q`.** -/
theorem gridCount_le (ℓ M p : ℕ) (hp : 2 * M ≤ 2 ^ p) (hpℓ : p + 1 ≤ ℓ) :
    (gridCount ℓ M (2 * M) : ℝ) ≤ 2 * 2 ^ p * M * Nat.fib (ℓ + 2) / 2 ^ ℓ +
      ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ p h *
        ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ := by
  classical
  have hpℓ' : p ≤ ℓ := by omega
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ p := ⟨_, rfl⟩
  obtain ⟨Qc, hQc⟩ : ∃ Qc, Qc = 2 ^ (ℓ - p) := ⟨_, rfl⟩
  have hRQ : Qc * P = 2 ^ ℓ := by rw [hQc, hP, ← pow_add]; congr 1; omega
  have hP0 : 0 < P := by rw [hP]; positivity
  have hQc0 : 0 < Qc := by rw [hQc]; positivity
  have hR0 : 0 < Qc * P := Nat.mul_pos hQc0 hP0
  have hQZ : (0 : ℤ) < 2 ^ ℓ := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℕ × ℕ → ℕ,
      y = fun a => ((gridA (2 ^ ℓ) a.1 - 2 * a.1 * a.2) % (2 ^ ℓ : ℤ)).toNat := ⟨_, rfl⟩
  -- grid points below `2M` sit in cell `0` of width `P`
  have h1 : gridCount ℓ M (2 * M) ≤
      ((freeWords ℓ ×ˢ range M).filter fun a => y a / P = 0).card := by
    unfold gridCount
    refine Finset.card_le_card fun a ha => ?_
    obtain ⟨haA, hay⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haA, Nat.div_eq_of_lt ?_⟩
    have h0 := Int.emod_nonneg (gridA (2 ^ ℓ) a.1 - 2 * a.1 * a.2) hQZ.ne'
    rw [hy]
    dsimp only
    have : (2 * M : ℕ) ≤ P := by rw [hP]; exact hp
    omega
  have h2 := card_cell_le_smooth (freeWords ℓ ×ˢ range M) y (Qc * P) P P 0 hP0 hP0
  have h3 := smooth_fourier (freeWords ℓ ×ˢ range M) y Qc P P (P + P) hQc0 hP0 (P : ℤ) 0
  have h3' : ((smooth (freeWords ℓ ×ˢ range M) y (Qc * P) P P (P + P) P 0 : ℝ) : ℂ) =
      ∑ h ∈ range (Qc * P), coef (Qc * P) P (P + P) (P : ℤ) h *
        TT (freeWords ℓ ×ˢ range M) y (Qc * P) h := by
    rw [h3]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [coef, Nat.cast_zero, mul_zero, zero_div, neg_zero, ee_zero, mul_one]
  have hT0 : TT (freeWords ℓ ×ˢ range M) y (Qc * P) 0 = ((freeWords ℓ ×ˢ range M).card : ℂ) := by
    simp [TT, ee_zero]
  have hc0 : coef (Qc * P) P (P + P) (P : ℤ) 0 = ((P + P : ℕ) : ℂ) / (Qc * P : ℕ) :=
    coef_zero (Qc * P) P (P + P) hR0 hP0 _
  have hsplit := Finset.add_sum_erase (range (Qc * P))
    (fun h => coef (Qc * P) P (P + P) (P : ℤ) h * TT (freeWords ℓ ×ˢ range M) y (Qc * P) h)
    (Finset.mem_range.mpr hR0)
  have hre : (smooth (freeWords ℓ ×ˢ range M) y (Qc * P) P P (P + P) P 0 : ℝ) ≤
      ((P + P : ℕ) : ℝ) * (freeWords ℓ ×ˢ range M).card / (Qc * P : ℕ) +
        ∑ h ∈ (range (Qc * P)).erase 0, ‖coef (Qc * P) P (P + P) (P : ℤ) h‖ *
          ‖TT (freeWords ℓ ×ˢ range M) y (Qc * P) h‖ := by
    have e1 : (smooth (freeWords ℓ ×ˢ range M) y (Qc * P) P P (P + P) P 0 : ℝ) =
        (((P + P : ℕ) : ℂ) / (Qc * P : ℕ) * ((freeWords ℓ ×ˢ range M).card : ℂ) +
          ∑ h ∈ (range (Qc * P)).erase 0, coef (Qc * P) P (P + P) (P : ℤ) h *
            TT (freeWords ℓ ×ˢ range M) y (Qc * P) h).re := by
      rw [← hc0, ← hT0]
      rw [hsplit, ← h3', Complex.ofReal_re]
    rw [e1, Complex.add_re]
    have e2 : (((P + P : ℕ) : ℂ) / (Qc * P : ℕ) * ((freeWords ℓ ×ˢ range M).card : ℂ)).re =
        ((P + P : ℕ) : ℝ) * (freeWords ℓ ×ˢ range M).card / (Qc * P : ℕ) := by
      rw [show (((P + P : ℕ) : ℂ) / (Qc * P : ℕ) * ((freeWords ℓ ×ˢ range M).card : ℂ)) =
        ((((P + P : ℕ) : ℝ) * (freeWords ℓ ×ˢ range M).card / (Qc * P : ℕ) : ℝ) : ℂ) by
          push_cast; ring]
      exact Complex.ofReal_re _
    rw [e2]
    refine add_le_add le_rfl ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun h _ => le_of_eq (norm_mul _ _))))
  have hAcard : ((freeWords ℓ ×ˢ range M).card : ℝ) = Nat.fib (ℓ + 2) * M := by
    rw [Finset.card_product, card_freeWords, card_range]; push_cast; ring
  have hRR : ((Qc * P : ℕ) : ℝ) = 2 ^ ℓ := by rw [hRQ]; push_cast; ring
  -- the weights
  have hcw : ∀ h ∈ (range (Qc * P)).erase 0, ‖coef (Qc * P) P (P + P) (P : ℤ) h‖ ≤ wt ℓ p h := by
    intro h hh
    obtain ⟨hh0, hhR⟩ := Finset.mem_erase.mp hh
    have hb := norm_coef_le Qc P P (P + P) hQc0 hP0 hP0 (by omega) (P : ℤ) h
      (Nat.pos_of_ne_zero hh0) (Finset.mem_range.mp hhR)
    unfold wt
    have e1 : (2 : ℝ) / (Qc : ℝ) = 2 * 2 ^ p / (2 : ℝ) ^ ℓ := by
      rw [hQc, show (2 : ℝ) ^ ℓ = 2 ^ (ℓ - p) * 2 ^ p by rw [← pow_add]; congr 1; omega]
      push_cast
      field_simp
    have hmin : min h (Qc * P - h) = min h (2 ^ ℓ - h) := by rw [hRQ]
    have e2 : ((Qc * P : ℕ) : ℝ) / (4 * (P : ℝ) * ((min h (Qc * P - h) : ℕ) : ℝ) ^ 2) =
        (2 : ℝ) ^ ℓ / (4 * 2 ^ p * ((min h (2 ^ ℓ - h) : ℕ) : ℝ) ^ 2) := by
      rw [hmin, hRR, hP]; push_cast; ring
    exact le_min ((hb.1.trans (min_le_left _ _)).trans_eq e1) (hb.2.trans_eq e2)
  -- the exponential sums of the grid
  have hTw : ∀ h, ‖TT (freeWords ℓ ×ˢ range M) y (Qc * P) h‖ ≤
      ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ := by
    intro h
    unfold TT
    rw [Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
    have hterm : ∀ m ∈ range M, ee ((h : ℝ) * y (k, m) / (Qc * P : ℕ)) =
        ee ((h : ℝ) * gridA (2 ^ ℓ) k / (2 ^ ℓ : ℕ)) *
          ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ)) := by
      intro m _
      rw [← ee_add]
      obtain ⟨z, hz⟩ : ∃ z : ℤ, z = gridA (2 ^ ℓ) k - 2 * k * m := ⟨_, rfl⟩
      have hzmod := Int.emod_add_mul_ediv z (2 ^ ℓ)
      have hy' : ((y (k, m) : ℕ) : ℤ) = z % 2 ^ ℓ := by
        rw [hy, hz]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ.ne')
      have hyR : ((y (k, m) : ℕ) : ℝ) = (z : ℝ) - 2 ^ ℓ * ((z / 2 ^ ℓ : ℤ) : ℝ) := by
        have : ((y (k, m) : ℕ) : ℤ) = z - 2 ^ ℓ * (z / 2 ^ ℓ) := by rw [hy']; linarith
        exact_mod_cast this
      have hzR : (z : ℝ) = (gridA (2 ^ ℓ) k : ℝ) - 2 * k * m := by rw [hz]; push_cast; ring
      rw [hyR, hRR, hzR]
      have e : (h : ℝ) * (((gridA (2 ^ ℓ) k : ℝ) - 2 * k * m) - 2 ^ ℓ * ((z / 2 ^ ℓ : ℤ) : ℝ)) / 2 ^ ℓ =
          ((h : ℝ) * gridA (2 ^ ℓ) k / (2 ^ ℓ : ℕ) + -((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ)) +
            ((-((h : ℤ) * (z / 2 ^ ℓ))) : ℤ) := by
        push_cast; field_simp; ring
      rw [e, ee_add, ee_intCast, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, norm_mul, norm_ee, one_mul]
  have hfinal : ((P + P : ℕ) : ℝ) * (freeWords ℓ ×ˢ range M).card / (Qc * P : ℕ) =
      2 * 2 ^ p * M * Nat.fib (ℓ + 2) / 2 ^ ℓ := by
    rw [hAcard, hRR, hP]; push_cast; ring
  have hsum : ∑ h ∈ (range (Qc * P)).erase 0, ‖coef (Qc * P) P (P + P) (P : ℤ) h‖ *
        ‖TT (freeWords ℓ ×ˢ range M) y (Qc * P) h‖ ≤
      ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ p h *
        ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ := by
    have hrange : (range (Qc * P)).erase 0 = (range (2 ^ ℓ)).erase 0 := by rw [hRQ]
    rw [hrange]
    have hcw' : ∀ h ∈ (range (2 ^ ℓ)).erase 0,
        ‖coef (Qc * P) P (P + P) (P : ℤ) h‖ ≤ wt ℓ p h := fun h hh => hcw h (hrange ▸ hh)
    exact Finset.sum_le_sum fun h hh => mul_le_mul (hcw' h hh) (hTw h) (norm_nonneg _)
      (le_trans (norm_nonneg _) (hcw' h hh))
  calc (gridCount ℓ M (2 * M) : ℝ)
      ≤ ((freeWords ℓ ×ˢ range M).filter fun a => y a / P = 0).card := by exact_mod_cast h1
    _ ≤ smooth (freeWords ℓ ×ˢ range M) y (Qc * P) P P (P + P) P 0 := h2
    _ ≤ _ := hre
    _ ≤ _ := by rw [hfinal]; exact add_le_add le_rfl hsum

/-- The largest weight on the dyadic range `2^c ≤ min(h, Q - h) < 2^(c+1)`. -/
noncomputable def wtMax (ℓ p c : ℕ) : ℝ :=
  min (2 * 2 ^ p / (2 : ℝ) ^ ℓ) ((2 : ℝ) ^ ℓ / (4 * 2 ^ p * 4 ^ c))

lemma dist0_reflect (Q x y : ℕ) (hQ : 0 < Q) (hxy : (x + y) % Q = 0) :
    dist0 Q x = dist0 Q y := by
  unfold dist0
  have h1 := Nat.mod_lt x hQ
  have h2 := Nat.mod_lt y hQ
  rw [Nat.add_mod] at hxy
  have h3 : (x % Q + y % Q) % Q = 0 := hxy
  rcases Nat.lt_or_ge (x % Q + y % Q) Q with h | h
  · rw [Nat.mod_eq_of_lt h] at h3; omega
  · have : (x % Q + y % Q) % Q = x % Q + y % Q - Q := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [this] at h3
    omega

/-- The layer sum of step `h`. -/
noncomputable def layer (ℓ p h : ℕ) : ℝ :=
  ∑ J ∈ range (p + 1), (2 : ℝ) ^ J *
    ((freeWords ℓ).filter fun k => dist0 (2 ^ ℓ) (2 * h * k) * 2 ^ J ≤ 2 ^ ℓ).card

lemma sum_norm_le_layer (ℓ M p h : ℕ) (hp : M ≤ 2 ^ p) :
    ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ ≤
      layer ℓ p h := by
  classical
  have hQ : 0 < 2 ^ ℓ := by positivity
  calc ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖
      ≤ ∑ k ∈ freeWords ℓ, ∑ J ∈ range (p + 1),
          (if dist0 (2 ^ ℓ) (2 * h * k) * 2 ^ J ≤ 2 ^ ℓ then (2 : ℝ) ^ J else 0) :=
        Finset.sum_le_sum fun k _ => norm_geom_layer (2 ^ ℓ) M p (2 * h * k) hQ hp
    _ = layer ℓ p h := by
        rw [Finset.sum_comm]
        unfold layer
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma layer_nonneg (ℓ p h : ℕ) : 0 ≤ layer ℓ p h :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma layer_reflect (ℓ p h : ℕ) (hh : h ≤ 2 ^ ℓ) : layer ℓ p (2 ^ ℓ - h) = layer ℓ p h := by
  unfold layer
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 3
  refine Finset.filter_congr fun k _ => ?_
  rw [dist0_reflect (2 ^ ℓ) (2 * (2 ^ ℓ - h) * k) (2 * h * k) (by positivity) ?_]
  rw [show 2 * (2 ^ ℓ - h) * k + 2 * h * k = 2 ^ ℓ * (2 * k) by
    rw [← add_mul, ← mul_add, Nat.sub_add_cancel hh]; ring]
  exact Nat.mul_mod_right _ _

lemma wt_reflect (ℓ p h : ℕ) (hh : h ≤ 2 ^ ℓ) : wt ℓ p (2 ^ ℓ - h) = wt ℓ p h := by
  unfold wt
  rw [show min (2 ^ ℓ - h) (2 ^ ℓ - (2 ^ ℓ - h)) = min h (2 ^ ℓ - h) by
    rw [Nat.sub_sub_self hh, min_comm]]

lemma wt_nonneg (ℓ p h : ℕ) : 0 ≤ wt ℓ p h := by
  unfold wt; exact le_min (by positivity) (by positivity)

/-- **Layers and dyadic steps.**  The weighted sum, through the near pairs. -/
theorem gridErr_le_nearPairs (ℓ M p : ℕ) (hp : 2 * M ≤ 2 ^ p) (hpℓ : p + 1 ≤ ℓ) (hℓ : 1 ≤ ℓ) :
    ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ p h *
        ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ ≤
      2 * ∑ c ∈ range ℓ, wtMax ℓ p c *
        ∑ J ∈ range (p + 1), (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)) := by
  classical
  set Q := 2 ^ ℓ with hQ
  have hQ0 : 0 < Q := by positivity
  have hMp : M ≤ 2 ^ p := by omega
  set f : ℕ → ℝ := fun h => wt ℓ p h * layer ℓ p h with hf
  have hf0 : ∀ h, 0 ≤ f h := fun h => mul_nonneg (wt_nonneg _ _ _) (layer_nonneg _ _ _)
  -- the norms by layers
  have hstep1 : ∑ h ∈ (range Q).erase 0, wt ℓ p h *
      ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ ≤
      ∑ h ∈ (range Q).erase 0, f h :=
    Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (sum_norm_le_layer ℓ M p h hMp)
      (wt_nonneg _ _ _)
  -- reflection `h ↦ Q - h`
  set S := ((range Q).erase 0).filter fun h => h ≤ Q / 2 with hS
  have hstep2 : ∑ h ∈ (range Q).erase 0, f h ≤ 2 * ∑ h ∈ S, f h := by
    rw [← Finset.sum_filter_add_sum_filter_not ((range Q).erase 0) (fun h => h ≤ Q / 2)]
    have hinj : Set.InjOn (fun h => Q - h) (((range Q).erase 0).filter fun h => ¬ h ≤ Q / 2) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_erase, Finset.mem_range, Set.mem_setOf_eq] at ha hb
      simp only at hab; omega
    have himg : (((range Q).erase 0).filter fun h => ¬ h ≤ Q / 2).image (fun h => Q - h) ⊆ S := by
      intro x hx
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hh
      simp only [hS, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      omega
    have hrefl : ∑ h ∈ ((range Q).erase 0).filter (fun h => ¬ h ≤ Q / 2), f h =
        ∑ x ∈ (((range Q).erase 0).filter fun h => ¬ h ≤ Q / 2).image (fun h => Q - h), f x := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun h hh => ?_
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hh
      simp only [hf]
      rw [wt_reflect ℓ p h (by omega), layer_reflect ℓ p h (by omega)]
    rw [hrefl, two_mul]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg himg fun x _ _ => hf0 x]
  -- dyadic ranges
  have hstep3 : ∑ h ∈ S, f h ≤ ∑ c ∈ range ℓ, wtMax ℓ p c *
      ∑ J ∈ range (p + 1), (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)) := by
    have hmaps : ∀ h ∈ S, Nat.log 2 h ∈ range ℓ := by
      intro h hh
      simp only [hS, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hh
      refine Finset.mem_range.mpr ((Nat.log_lt_iff_lt_pow (by norm_num) hh.1.1).mpr ?_)
      have : Q / 2 < 2 ^ ℓ := Nat.div_lt_self hQ0 (by norm_num)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun c hc => ?_
    have hcℓ := Finset.mem_range.mp hc
    -- each step of the range: weight at most `wtMax`
    have hw : ∀ h ∈ S.filter (fun h => Nat.log 2 h = c), wt ℓ p h ≤ wtMax ℓ p c := by
      intro h hh
      obtain ⟨hhS, hlog⟩ := Finset.mem_filter.mp hh
      simp only [hS, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hhS
      have h2c : 2 ^ c ≤ h := by rw [← hlog]; exact Nat.pow_log_le_self 2 hhS.1.1
      have hQ2 : Q / 2 * 2 = Q := by
        rw [hQ]; exact Nat.div_mul_cancel (dvd_pow_self 2 (by omega))
      have hd : 2 ^ c ≤ min h (Q - h) := le_min h2c (by omega)
      unfold wt wtMax
      refine min_le_min le_rfl ?_
      have hd' : (4 : ℝ) ^ c ≤ ((min h (2 ^ ℓ - h) : ℕ) : ℝ) ^ 2 := by
        have e4 : (4 : ℝ) ^ c = ((2 ^ c : ℕ) : ℝ) ^ 2 := by
          push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [e4]
        have hdR : ((2 ^ c : ℕ) : ℝ) ≤ ((min h (2 ^ ℓ - h) : ℕ) : ℝ) := by exact_mod_cast hd
        gcongr
      gcongr
    calc ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), f h
        ≤ ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), wtMax ℓ p c * layer ℓ p h :=
          Finset.sum_le_sum fun h hh =>
            mul_le_mul_of_nonneg_right (hw h hh) (layer_nonneg _ _ _)
      _ = wtMax ℓ p c * ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), layer ℓ p h := by
          rw [Finset.mul_sum]
      _ ≤ wtMax ℓ p c *
          ∑ J ∈ range (p + 1), (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)) := by
          have hwm0 : 0 ≤ wtMax ℓ p c := by unfold wtMax; exact le_min (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hwm0
          unfold layer
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun J _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          -- the pairs `(h, k)` of the range inject into the near pairs via `u = 2h`
          have hinj : (∑ h ∈ S.filter (fun h => Nat.log 2 h = c),
              (((freeWords ℓ).filter fun k => dist0 (2 ^ ℓ) (2 * h * k) * 2 ^ J ≤ 2 ^ ℓ).card : ℝ))
              ≤ nearPairs ℓ (2 ^ (c + 1)) J := by
            rw [← Nat.cast_sum]
            norm_cast
            rw [← Finset.card_sigma]
            unfold nearPairs
            refine Finset.card_le_card_of_injOn (fun x => (2 * x.1, x.2)) ?_ ?_
            · intro x hx
              obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
              obtain ⟨hxS, hlog⟩ := Finset.mem_filter.mp hx1
              obtain ⟨hxF, hxd⟩ := Finset.mem_filter.mp hx2
              simp only [hS, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hxS
              have h2c : 2 ^ c ≤ x.1 := by rw [← hlog]; exact Nat.pow_log_le_self 2 hxS.1.1
              have h2c' : x.1 < 2 ^ (c + 1) := by
                rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
              have p1 : 2 ^ (c + 1) = 2 ^ c * 2 := pow_succ 2 c
              have p2 : 2 ^ (c + 1 + 1) = 2 ^ (c + 1) * 2 := pow_succ 2 (c + 1)
              show (2 * x.1, x.2) ∈ _
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr
                ⟨by omega, by omega⟩, hxF⟩, ?_⟩
              exact hxd
            · intro x _ x' _ h
              simp only [Prod.mk.injEq] at h
              exact Sigma.ext (by omega) (heq_of_eq h.2)
          refine hinj.trans ?_
          exact_mod_cast nearPairs_mono ℓ (2 ^ (c + 1)) (min_le_left J (ℓ - c - 1))
  calc _ ≤ ∑ h ∈ (range Q).erase 0, f h := hstep1
    _ ≤ 2 * ∑ h ∈ S, f h := hstep2
    _ ≤ _ := by gcongr

open Real in
/-- Trade a `φ` for a `2`: `φ^a 2^b ≤ φ^c 2^d` when `b ≤ d` and `a + b ≤ c + d`. -/
lemma phi_two_le {a b c d : ℕ} (hb : b ≤ d) (hab : a + b ≤ c + d) :
    goldenRatio ^ a * (2 : ℝ) ^ b ≤ goldenRatio ^ c * 2 ^ d := by
  rcases le_or_gt a c with h | h
  · exact mul_le_mul (pow_le_pow_right₀ one_lt_goldenRatio.le h)
      (pow_le_pow_right₀ (by norm_num) hb) (by positivity) (by positivity)
  · obtain ⟨t, rfl⟩ : ∃ t, a = c + t := ⟨a - c, by omega⟩
    rw [pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc goldenRatio ^ t * (2 : ℝ) ^ b ≤ 2 ^ t * 2 ^ b := by
          gcongr; exact goldenRatio_lt_two.le
      _ = 2 ^ (t + b) := by rw [pow_add]
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)

open Real in
/-- **The balance point.**  `4^p φ^ℓ ≤ φ^(2p) (4^p + 2^ℓ)`, i.e. `(2/φ)^(2p-ℓ) ≤ 4^p/2^ℓ + 1`. -/
lemma key_balance (p ℓ : ℕ) :
    (4 : ℝ) ^ p * goldenRatio ^ ℓ ≤ goldenRatio ^ (2 * p) * (4 ^ p + 2 ^ ℓ) := by
  have e : (4 : ℝ) ^ p = 2 ^ (2 * p) := by rw [pow_mul]; norm_num
  have h0 : (0 : ℝ) ≤ goldenRatio ^ (2 * p) * 2 ^ ℓ := by positivity
  have h1 : (0 : ℝ) ≤ 4 ^ p := by positivity
  rw [mul_add]
  rcases le_or_gt ℓ (2 * p) with h | h
  · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_lt_goldenRatio.le h) h1
    nlinarith
  · have := phi_two_le (a := ℓ) (b := 2 * p) (c := 2 * p) (d := ℓ) (by omega) (by omega)
    have h2 : (0 : ℝ) ≤ goldenRatio ^ (2 * p) * 4 ^ p := by positivity
    rw [e] at h2 ⊢
    nlinarith

open Real in
/-- The two parts of one dyadic term, in multiplied-out form. -/
lemma dyadic_core (ℓ p c J : ℕ) (W : ℝ) (hW0 : 0 ≤ W) (hW1 : W * 2 ^ ℓ ≤ 2 * 2 ^ p)
    (hW2 : W * 2 ^ (2 + p + 2 * c) ≤ 2 ^ ℓ) (hJp : J ≤ p) (hcℓ : c < ℓ) :
    W * 2 ^ J * 2 ^ (c + 1) ≤ 2 * 2 ^ (min J (ℓ - c - 1)) ∧
      W * 2 ^ J * goldenRatio ^ (c + 1) * (goldenRatio ^ (2 * p) * 2 ^ ℓ) ≤
        2 * 4 ^ p * goldenRatio ^ ℓ * goldenRatio ^ (min J (ℓ - c - 1)) := by
  have e4 : (4 : ℝ) ^ p = 2 ^ (2 * p) := by rw [pow_mul]; norm_num
  have hK : (0 : ℝ) < 2 ^ (2 + p + 2 * c) := by positivity
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  rw [e4]
  rcases le_or_gt J (ℓ - c - 1) with hJ | hJ
  · rw [min_eq_left hJ]
    rcases le_or_gt (c + 1 + p) ℓ with hc | hc
    · -- flat weight
      have hpow : (2 : ℝ) ^ p * 2 ^ (c + 1) ≤ 2 ^ ℓ := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hWc : W * 2 ^ (c + 1) ≤ 2 := by
        have : W * 2 ^ (c + 1) * 2 ^ p ≤ 2 * 2 ^ p := by
          calc W * 2 ^ (c + 1) * 2 ^ p = W * (2 ^ p * 2 ^ (c + 1)) := by ring
            _ ≤ W * 2 ^ ℓ := mul_le_mul_of_nonneg_left hpow hW0
            _ ≤ 2 * 2 ^ p := hW1
        exact le_of_mul_le_mul_right this (by positivity)
      refine ⟨?_, ?_⟩
      · calc W * 2 ^ J * 2 ^ (c + 1) = (W * 2 ^ (c + 1)) * 2 ^ J := by ring
          _ ≤ 2 * 2 ^ J := by gcongr
      · have hm := phi_two_le (a := c + 1 + 2 * p) (b := p + J) (c := ℓ + J) (d := 2 * p)
          (by omega) (by omega)
        calc W * 2 ^ J * goldenRatio ^ (c + 1) * (goldenRatio ^ (2 * p) * 2 ^ ℓ)
            = (W * 2 ^ ℓ) * (2 ^ J * goldenRatio ^ (c + 1 + 2 * p)) := by ring
          _ ≤ (2 * 2 ^ p) * (2 ^ J * goldenRatio ^ (c + 1 + 2 * p)) := by gcongr
          _ = 2 * (goldenRatio ^ (c + 1 + 2 * p) * 2 ^ (p + J)) := by ring
          _ ≤ 2 * (goldenRatio ^ (ℓ + J) * 2 ^ (2 * p)) := by gcongr
          _ = 2 * 2 ^ (2 * p) * goldenRatio ^ ℓ * goldenRatio ^ J := by ring
    · -- falling weight
      refine ⟨?_, ?_⟩
      · refine le_of_mul_le_mul_right ?_ hK
        calc W * 2 ^ J * 2 ^ (c + 1) * 2 ^ (2 + p + 2 * c)
            = (W * 2 ^ (2 + p + 2 * c)) * (2 ^ J * 2 ^ (c + 1)) := by ring
          _ ≤ 2 ^ ℓ * (2 ^ J * 2 ^ (c + 1)) := by gcongr
          _ = 2 ^ (ℓ + J + (c + 1)) := by rw [pow_add, pow_add]; ring
          _ ≤ 2 ^ (1 + J + (2 + p + 2 * c)) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 2 * 2 ^ J * 2 ^ (2 + p + 2 * c) := by rw [pow_add, pow_add]; ring
      · refine le_of_mul_le_mul_right ?_ hK
        have hm := phi_two_le (a := c + 1 + 2 * p) (b := 2 * ℓ + J) (c := ℓ + J)
          (d := 3 + 3 * p + 2 * c) (by omega) (by omega)
        calc W * 2 ^ J * goldenRatio ^ (c + 1) * (goldenRatio ^ (2 * p) * 2 ^ ℓ) *
              2 ^ (2 + p + 2 * c)
            = (W * 2 ^ (2 + p + 2 * c)) * (2 ^ J * goldenRatio ^ (c + 1 + 2 * p) * 2 ^ ℓ) := by
              ring
          _ ≤ 2 ^ ℓ * (2 ^ J * goldenRatio ^ (c + 1 + 2 * p) * 2 ^ ℓ) := by gcongr
          _ = goldenRatio ^ (c + 1 + 2 * p) * 2 ^ (2 * ℓ + J) := by
              rw [show 2 * ℓ + J = ℓ + J + ℓ by ring, pow_add, pow_add]; ring
          _ ≤ goldenRatio ^ (ℓ + J) * 2 ^ (3 + 3 * p + 2 * c) := hm
          _ = 2 * 2 ^ (2 * p) * goldenRatio ^ ℓ * goldenRatio ^ J * 2 ^ (2 + p + 2 * c) := by
              rw [show 3 + 3 * p + 2 * c = 1 + 2 * p + (2 + p + 2 * c) by ring,
                pow_add, pow_add, pow_add]; ring
  · rw [min_eq_right hJ.le]
    refine ⟨?_, ?_⟩
    · refine le_of_mul_le_mul_right ?_ hK
      calc W * 2 ^ J * 2 ^ (c + 1) * 2 ^ (2 + p + 2 * c)
          = (W * 2 ^ (2 + p + 2 * c)) * (2 ^ J * 2 ^ (c + 1)) := by ring
        _ ≤ 2 ^ ℓ * (2 ^ J * 2 ^ (c + 1)) := by gcongr
        _ = 2 ^ (ℓ + J + (c + 1)) := by rw [pow_add, pow_add]; ring
        _ ≤ 2 ^ (1 + (ℓ - c - 1) + (2 + p + 2 * c)) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 * 2 ^ (ℓ - c - 1) * 2 ^ (2 + p + 2 * c) := by rw [pow_add, pow_add]; ring
    · refine le_of_mul_le_mul_right ?_ hK
      have hm := phi_two_le (a := c + 1 + 2 * p) (b := 2 * ℓ + J) (c := ℓ + (ℓ - c - 1))
        (d := 3 + 3 * p + 2 * c) (by omega) (by omega)
      calc W * 2 ^ J * goldenRatio ^ (c + 1) * (goldenRatio ^ (2 * p) * 2 ^ ℓ) *
            2 ^ (2 + p + 2 * c)
          = (W * 2 ^ (2 + p + 2 * c)) * (2 ^ J * goldenRatio ^ (c + 1 + 2 * p) * 2 ^ ℓ) := by
            ring
        _ ≤ 2 ^ ℓ * (2 ^ J * goldenRatio ^ (c + 1 + 2 * p) * 2 ^ ℓ) := by gcongr
        _ = goldenRatio ^ (c + 1 + 2 * p) * 2 ^ (2 * ℓ + J) := by
            rw [show 2 * ℓ + J = ℓ + J + ℓ by ring, pow_add, pow_add]; ring
        _ ≤ goldenRatio ^ (ℓ + (ℓ - c - 1)) * 2 ^ (3 + 3 * p + 2 * c) := hm
        _ = 2 * 2 ^ (2 * p) * goldenRatio ^ ℓ * goldenRatio ^ (ℓ - c - 1) *
              2 ^ (2 + p + 2 * c) := by
            rw [show 3 + 3 * p + 2 * c = 1 + 2 * p + (2 + p + 2 * c) by ring,
              pow_add, pow_add, pow_add]; ring

open Real in
/-- **One dyadic term.**  With the crux bound, each `(c, J)` term costs at most
`C F (1 + 4^p/2^ℓ)`: the weight is flat (`2P/Q`) where the near pairs grow and falls like
`Q/(P 4^c)` beyond `c ≈ ℓ - p`; the balance point gives `(2/φ)^(2p-ℓ) ≤ 1 + 4^p/2^ℓ`. -/
theorem dyadic_term_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ p c J : ℕ, p + 1 ≤ ℓ → c < ℓ → J ≤ p →
    wtMax ℓ p c * ((2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1))) ≤
      C * Nat.fib (ℓ + 2) * ((4 : ℝ) ^ p / 2 ^ ℓ + 1) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := nearPairs_le
  refine ⟨4 * C₀, by positivity, fun ℓ p c J hpℓ hcℓ hJp => ?_⟩
  set J' := min J (ℓ - c - 1) with hJ'
  have hN := hC₀ ℓ (c + 1) J' (by omega)
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  set W := wtMax ℓ p c with hWdef
  have hW0 : 0 ≤ W := by unfold W wtMax; exact le_min (by positivity) (by positivity)
  have hW1 : W * 2 ^ ℓ ≤ 2 * 2 ^ p := by
    have := min_le_left (2 * 2 ^ p / (2 : ℝ) ^ ℓ) ((2 : ℝ) ^ ℓ / (4 * 2 ^ p * 4 ^ c))
    rw [← le_div_iff₀ (by positivity)]; exact this
  have hW2 : W * 2 ^ (2 + p + 2 * c) ≤ 2 ^ ℓ := by
    have h' : W ≤ (2 : ℝ) ^ ℓ / (4 * 2 ^ p * 4 ^ c) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h'
    have e : (4 : ℝ) * 2 ^ p * 4 ^ c = 2 ^ (2 + p + 2 * c) := by
      rw [pow_add, pow_add, pow_mul]; norm_num
    rwa [e] at h'
  obtain ⟨hX, hY⟩ := dyadic_core ℓ p c J W hW0 hW1 hW2 hJp hcℓ
  rw [← hJ'] at hX hY
  set V : ℝ := (4 : ℝ) ^ p / 2 ^ ℓ + 1 with hV
  have hV1 : 1 ≤ V := by
    have : (0 : ℝ) ≤ 4 ^ p / 2 ^ ℓ := by positivity
    rw [hV]; linarith
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hXd : W * (2 ^ J * (2 ^ (c + 1) / 2 ^ J')) ≤ 2 := by
    rw [show W * (2 ^ J * (2 ^ (c + 1) / 2 ^ J')) = W * 2 ^ J * 2 ^ (c + 1) / 2 ^ J' by ring,
      div_le_iff₀ (by positivity)]
    exact hX
  have hYd : W * (2 ^ J * (goldenRatio ^ (c + 1) / goldenRatio ^ J')) ≤ 2 * V := by
    have hbal := key_balance p ℓ
    have hden : 0 < goldenRatio ^ J' * (goldenRatio ^ (2 * p) * 2 ^ ℓ) := by positivity
    rw [show W * (2 ^ J * (goldenRatio ^ (c + 1) / goldenRatio ^ J')) =
        W * 2 ^ J * goldenRatio ^ (c + 1) * (goldenRatio ^ (2 * p) * 2 ^ ℓ) /
          (goldenRatio ^ J' * (goldenRatio ^ (2 * p) * 2 ^ ℓ)) by
        field_simp]
    rw [div_le_iff₀ hden]
    refine hY.trans ?_
    rw [hV]
    have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
    have e : 2 * ((4 : ℝ) ^ p / 2 ^ ℓ + 1) * (goldenRatio ^ J' * (goldenRatio ^ (2 * p) * 2 ^ ℓ)) =
        2 * goldenRatio ^ J' * (goldenRatio ^ (2 * p) * (4 ^ p + 2 ^ ℓ)) := by
      field_simp
    rw [e]
    have : (0 : ℝ) ≤ 2 * goldenRatio ^ J' := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hbal this]
  calc W * ((2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) J')
      ≤ W * (2 ^ J * (C₀ * F * (goldenRatio ^ (c + 1) / goldenRatio ^ J' +
          2 ^ (c + 1) / 2 ^ J'))) := by gcongr
    _ = C₀ * F * (W * (2 ^ J * (goldenRatio ^ (c + 1) / goldenRatio ^ J')) +
          W * (2 ^ J * (2 ^ (c + 1) / 2 ^ J'))) := by ring
    _ ≤ C₀ * F * (2 * V + 2) := by gcongr
    _ ≤ 4 * C₀ * F * V := by
        have : 0 ≤ C₀ * F := by positivity
        nlinarith

/-- **The dyadic sum**, crudely: `ℓ (p + 1)` terms. -/
theorem dyadic_sum_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ p : ℕ, p + 1 ≤ ℓ →
    2 * ∑ c ∈ range ℓ, wtMax ℓ p c *
        ∑ J ∈ range (p + 1), (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)) ≤
      C * Nat.fib (ℓ + 2) * (ℓ + 1) ^ 2 * ((4 : ℝ) ^ p / 2 ^ ℓ + 1) := by
  obtain ⟨C, hC0, hC⟩ := dyadic_term_le
  refine ⟨2 * C, by positivity, fun ℓ p hpℓ => ?_⟩
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ)
  set V : ℝ := (4 : ℝ) ^ p / 2 ^ ℓ + 1
  have hF0 : 0 ≤ F := by positivity
  have hV0 : 0 ≤ V := by positivity
  have hsum : ∑ c ∈ range ℓ, wtMax ℓ p c *
      ∑ J ∈ range (p + 1), (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)) ≤
      ∑ c ∈ range ℓ, ∑ J ∈ range (p + 1), C * F * V := by
    refine Finset.sum_le_sum fun c hc => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun J hJ =>
      hC ℓ p c J hpℓ (Finset.mem_range.mp hc) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ))
  have hcount : ∑ c ∈ range ℓ, ∑ J ∈ range (p + 1), C * F * V = ℓ * (p + 1) * (C * F * V) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hlp : (ℓ : ℝ) * (p + 1) ≤ (ℓ + 1) ^ 2 := by
    have : (p : ℝ) + 1 ≤ ℓ := by exact_mod_cast hpℓ
    nlinarith
  have hCFV : 0 ≤ C * F * V := by positivity
  calc 2 * ∑ c ∈ range ℓ, wtMax ℓ p c *
        ∑ J ∈ range (p + 1), (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1))
      ≤ 2 * (ℓ * (p + 1) * (C * F * V)) := by rw [← hcount]; gcongr
    _ ≤ 2 * ((ℓ + 1) ^ 2 * (C * F * V)) := by gcongr
    _ = 2 * C * F * (ℓ + 1) ^ 2 * V := by ring

open Classical in
/-- **The `11`-free count, to depth `≈ log₂ M²`.**  For `8M ≤ 2^ℓ`,
`#{D < M² : PrefixFree ℓ √D} ≤ C F (ℓ+1)² (M²/2^ℓ + 1)`. -/
theorem prefixFree_card_le_farey : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ M : ℕ, 1 ≤ M → 8 * M ≤ 2 ^ ℓ →
    (((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
      C * Nat.fib (ℓ + 2) * (ℓ + 1) ^ 2 * ((M : ℝ) ^ 2 / 2 ^ ℓ + 1) := by
  obtain ⟨Cd, hCd0, hCd⟩ := dyadic_sum_le
  refine ⟨8 + 16 * Cd, by positivity, fun ℓ M hM h8 => ?_⟩
  set p := Nat.log 2 M + 2 with hp
  have hl1 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hl2 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hpM : 2 * M ≤ 2 ^ p := by rw [hp, pow_succ]; omega
  have hpM' : 2 ^ p ≤ 4 * M := by rw [hp, pow_succ, pow_succ]; omega
  have hpℓ : p + 1 ≤ ℓ := by
    have : 2 ^ (p + 1) ≤ 2 ^ ℓ := by rw [pow_succ]; omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hℓ1 : 1 ≤ ℓ := by omega
  have hred := card_prefixFree_le_gridCount ℓ M (by omega)
  have hgrid := gridCount_le ℓ M p hpM hpℓ
  have herr := gridErr_le_nearPairs ℓ M p hpM hpℓ hℓ1
  have hdy := hCd ℓ p hpℓ
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  have hpR : (2 : ℝ) ^ p ≤ 4 * M := by exact_mod_cast hpM'
  have h4p : (4 : ℝ) ^ p ≤ 16 * (M : ℝ) ^ 2 := by
    rw [show (4 : ℝ) ^ p = (2 ^ p) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    nlinarith [show (0 : ℝ) ≤ 2 ^ p by positivity]
  have hQ : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hL1 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ ℓ by positivity]
  set Y : ℝ := (M : ℝ) ^ 2 / 2 ^ ℓ with hY
  have hY0 : 0 ≤ Y := by positivity
  have hmain : 2 * 2 ^ p * (M : ℝ) * F / 2 ^ ℓ ≤ 8 * F * Y := by
    rw [hY, div_le_iff₀ hQ]
    rw [show 8 * F * ((M : ℝ) ^ 2 / 2 ^ ℓ) * 2 ^ ℓ = 8 * F * (M : ℝ) ^ 2 by field_simp]
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) * F by positivity]
  have hdy' : (4 : ℝ) ^ p / 2 ^ ℓ + 1 ≤ 16 * Y + 1 := by
    rw [hY]; gcongr
    calc (4 : ℝ) ^ p / 2 ^ ℓ ≤ 16 * (M : ℝ) ^ 2 / 2 ^ ℓ := by gcongr
      _ = 16 * ((M : ℝ) ^ 2 / 2 ^ ℓ) := by ring
  calc (((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ)
      ≤ gridCount ℓ M (2 * M) := by exact_mod_cast hred
    _ ≤ 2 * 2 ^ p * M * F / 2 ^ ℓ + Cd * F * (ℓ + 1) ^ 2 * ((4 : ℝ) ^ p / 2 ^ ℓ + 1) :=
        hgrid.trans (add_le_add le_rfl (herr.trans hdy))
    _ ≤ 8 * F * Y + Cd * F * (ℓ + 1) ^ 2 * (16 * Y + 1) := by gcongr
    _ ≤ (8 + 16 * Cd) * F * (ℓ + 1) ^ 2 * (Y + 1) := by
        have a1 : 0 ≤ F * Y := by positivity
        have a2 : 0 ≤ Cd * F * ((ℓ : ℝ) + 1) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hL1 a1]

/-! ### The headline -/

set_option maxHeartbeats 1000000 in
open Real in
/-- **All but `O(X^(7/10))` of the `D < X` have `11` in the first `log₂ X` binary digits of
`√D`** (squares included; they number `√X`).  The random model gives `X^(log₂ φ) = X^0.694`. -/
theorem deepPrefix_one_seven_tenths : DeepPrefix 1 (7 / 10) := by
  classical
  obtain ⟨Cf, hCf0, hCf⟩ := prefixFree_card_le_farey
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 106 / 100 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := sq_le_const_mul_pow r (by rw [hr]; norm_num)
  have hK0 : 0 ≤ K := by have := hK 0; simp at this; linarith
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  have hcert : 2 * goldenRatio ^ 99 * r ≤ 2 ^ 70 := by
    have h1 : goldenRatio ^ 99 ≤ (1.62 : ℝ) ^ 99 := pow_le_pow_left₀ hφ0.le goldenRatio_le_162 99
    have h2 : 2 * (1.62 : ℝ) ^ 99 * (106 / 100) ≤ 2 ^ 70 := by norm_num
    rw [hr]; nlinarith
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ,
      C₁ = Cf * (10000 * K) * (6 * goldenRatio * 2 ^ 100 + goldenRatio ^ 100) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 2 ^ 300 := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; positivity
  refine ⟨C₁ + B₀, fun X => ?_⟩
  by_cases hX0 : X = 0
  · subst hX0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hX0
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  rw [one_mul, ← hL]
  obtain ⟨n, hn⟩ : ∃ n, n = L / 100 := ⟨_, rfl⟩
  have hpl : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hpu : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  have hXlow : 2 ^ (100 * n) ≤ X :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 100 * n ≤ L)).trans hpl
  have hXhigh : X < 2 ^ (100 * n + 100) :=
    hpu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : L + 1 ≤ 100 * n + 100))
  have hXR : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX0
  have hscale : (2 : ℝ) ^ (70 * n) ≤ (X : ℝ) ^ (7 / 10 : ℝ) := by
    have h1 : (2 : ℝ) ^ (70 * n) = ((2 : ℝ) ^ (100 * n)) ^ (7 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [h1]
    have : ((2 ^ (100 * n) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXlow
    push_cast at this
    exact Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hX7 : (1 : ℝ) ≤ (X : ℝ) ^ (7 / 10 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
  have hXhR : (X : ℝ) ≤ 2 ^ 100 * 2 ^ (100 * n) := by
    have : ((X : ℕ) : ℝ) ≤ ((2 ^ (100 * n + 100) : ℕ) : ℝ) := by exact_mod_cast hXhigh.le
    push_cast at this
    calc (X : ℝ) ≤ 2 ^ (100 * n + 100) := this
      _ = 2 ^ 100 * 2 ^ (100 * n) := by rw [pow_add]; ring
  by_cases hn2 : n < 2
  · -- small `X`: the trivial bound
    have hcard : (((range X).filter fun D : ℕ => PrefixFree L (Real.sqrt D)).card : ℝ) ≤ X := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range X).le
    have hXs : (X : ℝ) ≤ B₀ := by
      rw [hB₀]
      calc (X : ℝ) ≤ 2 ^ 100 * 2 ^ (100 * n) := hXhR
        _ = 2 ^ (100 + 100 * n) := by rw [pow_add]
        _ ≤ 2 ^ 300 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hm := mul_le_mul_of_nonneg_left hX7 (show (0 : ℝ) ≤ C₁ + B₀ by positivity)
    calc _ ≤ (X : ℝ) := hcard
      _ ≤ B₀ := hXs
      _ ≤ (C₁ + B₀) * (X : ℝ) ^ (7 / 10 : ℝ) := by linarith
  · push_neg at hn2
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L * 99 / 100 := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = Nat.sqrt X + 1 := ⟨_, rfl⟩
    have hℓ1 : 99 * n ≤ ℓ := by omega
    have hℓ2 : ℓ ≤ 99 * n + 99 := by omega
    have hℓL : ℓ ≤ L := by omega
    obtain ⟨hXM, hMM⟩ := sqrt_succ_facts X hX1
    rw [← hM] at hXM hMM
    have hM1 : 1 ≤ M := by omega
    have hs : Nat.sqrt X < 2 ^ (50 * n + 50) := by
      rw [Nat.sqrt_lt']
      have e : (2 ^ (50 * n + 50)) ^ 2 = 2 ^ (100 * n + 100) := by
        rw [← pow_mul, show (50 * n + 50) * 2 = 100 * n + 100 by ring]
      rw [e]; exact hXhigh
    have h8 : 8 * M ≤ 2 ^ ℓ := by
      have h1 : 2 ^ (50 * n + 54) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e : 2 ^ (50 * n + 54) = 16 * 2 ^ (50 * n + 50) := by
        rw [show 50 * n + 54 = 50 * n + 50 + 4 by ring, pow_add]; ring
      omega
    have hsub : ((range X).filter fun D : ℕ => PrefixFree L (Real.sqrt D)) ⊆
        (range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D) := by
      intro D hD
      obtain ⟨hDX, hP⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((Finset.mem_range.mp hDX).trans_le hXM), prefixFree_mono hℓL hP⟩
    have hcount := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans (hCf ℓ M hM1 h8)
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (Nat.fib (ℓ + 2) : ℝ) := ⟨_, rfl⟩
    rw [← hF] at hcount
    have hFφ : F ≤ goldenRatio ^ (ℓ + 1) := by rw [hF]; exact fib_succ_le_goldenRatio_pow (ℓ + 1)
    have hF0 : 0 ≤ F := by rw [hF]; positivity
    have hM2 : (M : ℝ) ^ 2 ≤ 6 * X := by
      have hsq : M ^ 2 ≤ M * (M + 1) := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
      have : M ^ 2 ≤ 6 * X := hsq.trans hMM
      exact_mod_cast this
    have hpoly : ((ℓ : ℝ) + 1) ^ 2 ≤ 10000 * (K * r ^ n) := by
      have h1 : (ℓ : ℝ) + 1 ≤ 100 * ((n : ℝ) + 1) := by
        have : ℓ + 1 ≤ 100 * (n + 1) := by omega
        exact_mod_cast this
      calc ((ℓ : ℝ) + 1) ^ 2 ≤ (100 * ((n : ℝ) + 1)) ^ 2 := by gcongr
        _ = 10000 * ((n : ℝ) + 1) ^ 2 := by ring
        _ ≤ 10000 * (K * r ^ n) := by gcongr; exact hK n
    have hq : goldenRatio ^ ℓ / 2 ^ ℓ ≤ goldenRatio ^ (99 * n) / 2 ^ (99 * n) := by
      rw [← div_pow, ← div_pow]
      exact pow_le_pow_of_le_one (by positivity)
        ((div_le_one (by norm_num)).mpr goldenRatio_lt_two.le) hℓ1
    have hA : goldenRatio ^ (ℓ + 1) * (6 * X / 2 ^ ℓ) ≤
        6 * goldenRatio * 2 ^ 100 * (2 * goldenRatio ^ 99) ^ n := by
      have e1 : goldenRatio ^ (ℓ + 1) * (6 * (X : ℝ) / 2 ^ ℓ) =
          6 * goldenRatio * X * (goldenRatio ^ ℓ / 2 ^ ℓ) := by rw [pow_succ]; ring
      have e2 : (2 : ℝ) ^ 100 * 2 ^ (100 * n) * (goldenRatio ^ (99 * n) / 2 ^ (99 * n)) =
          2 ^ 100 * (2 * goldenRatio ^ 99) ^ n := by
        rw [mul_pow, ← pow_mul, show 100 * n = n + 99 * n by ring, pow_add, mul_comm 99 n,
          pow_mul, pow_mul]
        field_simp
      rw [e1]
      calc 6 * goldenRatio * X * (goldenRatio ^ ℓ / 2 ^ ℓ)
          ≤ 6 * goldenRatio * (2 ^ 100 * 2 ^ (100 * n)) *
              (goldenRatio ^ (99 * n) / 2 ^ (99 * n)) := by gcongr
        _ = 6 * goldenRatio * (2 ^ 100 * 2 ^ (100 * n) *
              (goldenRatio ^ (99 * n) / 2 ^ (99 * n))) := by ring
        _ = 6 * goldenRatio * 2 ^ 100 * (2 * goldenRatio ^ 99) ^ n := by rw [e2]; ring
    have hB : goldenRatio ^ (ℓ + 1) ≤ goldenRatio ^ 100 * (goldenRatio ^ 99) ^ n := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ hφ1.le (by omega)
    have hφ99 : goldenRatio ^ 99 ≤ 2 * goldenRatio ^ 99 :=
      le_mul_of_one_le_left (by positivity) (by norm_num)
    have hgrowth : (2 * goldenRatio ^ 99) ^ n * r ^ n ≤ (2 : ℝ) ^ (70 * n) := by
      have h0 : 0 ≤ 2 * goldenRatio ^ 99 * r := by rw [hr]; positivity
      calc (2 * goldenRatio ^ 99) ^ n * r ^ n = (2 * goldenRatio ^ 99 * r) ^ n :=
            (mul_pow _ _ _).symm
        _ ≤ ((2 : ℝ) ^ 70) ^ n := pow_le_pow_left₀ h0 hcert n
        _ = (2 : ℝ) ^ (70 * n) := (pow_mul _ _ _).symm
    have hr0 : 0 ≤ r := by rw [hr]; norm_num
    calc (((range X).filter fun D : ℕ => PrefixFree L (Real.sqrt D)).card : ℝ)
        ≤ Cf * F * ((ℓ : ℝ) + 1) ^ 2 * ((M : ℝ) ^ 2 / 2 ^ ℓ + 1) := hcount
      _ ≤ Cf * goldenRatio ^ (ℓ + 1) * (10000 * (K * r ^ n)) * (6 * X / 2 ^ ℓ + 1) := by
          gcongr
      _ = Cf * (10000 * K) * r ^ n *
            (goldenRatio ^ (ℓ + 1) * (6 * X / 2 ^ ℓ) + goldenRatio ^ (ℓ + 1)) := by ring
      _ ≤ Cf * (10000 * K) * r ^ n *
            (6 * goldenRatio * 2 ^ 100 * (2 * goldenRatio ^ 99) ^ n +
              goldenRatio ^ 100 * (2 * goldenRatio ^ 99) ^ n) := by
          gcongr
          exact hB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hφ99 n)
            (by positivity))
      _ = C₁ * ((2 * goldenRatio ^ 99) ^ n * r ^ n) := by
          rw [hC₁]
          generalize (2 * goldenRatio ^ 99) ^ n = G
          generalize r ^ n = R
          generalize 6 * goldenRatio * 2 ^ 100 = U
          generalize goldenRatio ^ 100 = V
          ring
      _ ≤ C₁ * (2 : ℝ) ^ (70 * n) := mul_le_mul_of_nonneg_left hgrowth hC₁0
      _ ≤ C₁ * (X : ℝ) ^ (7 / 10 : ℝ) := mul_le_mul_of_nonneg_left hscale hC₁0
      _ ≤ (C₁ + B₀) * (X : ℝ) ^ (7 / 10 : ℝ) := by
          have : (0 : ℝ) ≤ B₀ * (X : ℝ) ^ (7 / 10 : ℝ) :=
            mul_nonneg hB₀0 (Real.rpow_nonneg (Nat.cast_nonneg X) _)
          rw [add_mul]
          exact le_add_of_nonneg_right this

/-- The non-square form, comparable with `FibbinaryGeom.deepPrefixNonsquare_five_sixths`. -/
theorem deepPrefixNonsquare_log_seven_tenths :
    DeepPrefixNonsquare (fun X => Nat.log 2 X) (7 / 10) := by
  have := deepPrefixNonsquare_of_deepPrefix deepPrefix_one_seven_tenths
  simpa using this

end NormalNumbers.BorelClass.FareyCell
