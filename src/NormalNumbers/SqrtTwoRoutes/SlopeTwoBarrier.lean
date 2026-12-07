/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DyadicLevels
import NormalNumbers.SqrtTwoRoutes.RidoutFewCycle

/-!
# Slope two is the barrier for block-rate-two input

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").

Every few-run window theorem in this lane (`FewCycleWindow.bound`, `RidoutFewCycle.bound_rate`,
`RunMenuDeadlineW.deadline_of_rate`) consumes its arithmetic only through a **per-block rate**: a
`p`-periodic block of digits starting at `s` ends by `κ s + p + L`.  Liouville gives `√2` the rate
`κ = 2` (`PeriodicBlocks.block_bound`), and a one-run certificate then gives slope `2`.

This file shows that slope `2` is the best any such argument can do with rate-two input, for every
finite menu.  The Kempner number `K = Σ 2^-(2^j)` (`DyadicLevels.K`) has
* **`block_rate`**: the rate-two block bound, `s' ≤ 2 s + p + (2 P + 6)`, by a direct digit
  argument (its ones sit exactly at the powers of two);
* **`zero_window`**: for every finite menu there is `B` such that, arbitrarily late, some
  `N` has `qk (m K) 3 i = 0` for every menu member `m` and every start `N ≤ i < 2 N - B`.

**`rate_two_barrier`**: hence no theorem of the shape *rate two ⇒ windows `[N, κ N + C)` for this
menu* holds with `κ < 2`, for any menu and any additive constant `L ≥ 2 P + 6`.  Scope: this is a
barrier for the INPUT CLASS, not a statement about `√2`.  Its actual windows are NOT expected to be
bounded: if `√2` is disjunctive, every zero word recurs, and a
zero word of length `H + 3 + b` (every member `< 2^b`) gives `H` consecutive `000` starts in every
member at once, so the waits are unbounded, though plausibly sublinear or logarithmic.  Beating
slope two for `√2` needs input that `K` lacks, i.e. algebraic structure (Ridout, Bauer–Bennett;
`FourteenDiophantine`).  `RunBudgetFloor.not_paths_zero` is the companion floor for the
certificate formula.

**Badly approximable inputs** (`bad_barrier`, conditional): van der Poorten and Shallit (Folded
continued fractions, Theorem 2, all signs positive) show that `2 K` has partial quotients `1` or
`2` only, so `2 K` is badly approximable.  That is the literature hypothesis `FoldedBad`, not
formalized here.  Given it, the same zero windows (menu `2 m`) show that even the full `Sep x C 1`
input of `FewCycleWindow.bound` cannot give slope below two for any menu.
-/

namespace NormalNumbers.SqrtTwoRoutes.SlopeTwoBarrier

open DyadicLevels PeriodicBlocks RecurrentComplexity TwoFrequency

/-- `digitOf` of the fractional part is the integer digit one place later. -/
theorem digitOf_fract (x : ℝ) (j : ℕ) :
    (digitOf 2 (Int.fract x) j : ℤ) = digit x (j + 1) := by
  unfold digitOf digit
  have hnn : 0 ≤ ⌊Int.fract x * ((2 : ℕ) : ℝ) ^ (j + 1)⌋ :=
    Int.floor_nonneg.2 (mul_nonneg (Int.fract_nonneg x) (by positivity))
  have hid : Int.fract x * ((2 : ℕ) : ℝ) ^ (j + 1) =
      2 ^ (j + 1) * x - ((2 * (⌊x⌋ * 2 ^ j) : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  have hfl := hid ▸ Int.floor_sub_intCast (2 ^ (j + 1) * x) (2 * (⌊x⌋ * 2 ^ j))
  rw [Int.natCast_mod, Int.toNat_of_nonneg hnn, hfl]
  push_cast
  omega

/-- The digit at a power of two is one. -/
theorem digit_pow (a : ℕ) (ha : 2 ≤ a) : digit K (2 ^ a) = 1 := by
  have h := digit_block levels_kt 1 1 1 (a - 1) (2 ^ a) (by norm_num) (by simp [kt])
    (by omega) (by simp only [kt]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    (by simp only [kt, show a - 1 + 1 = a by omega]; exact le_refl _)
  rw [Nat.cast_one, one_mul, show kt (a - 1 + 1) = 2 ^ a by simp [kt, show a - 1 + 1 = a by omega]]
    at h
  simpa [K] using h

/-- Strictly between consecutive powers of two the digit is zero. -/
theorem digit_between (a n : ℕ) (ha : 1 ≤ a) (h1 : 2 ^ a < n) (h2 : n < 2 ^ (a + 1)) :
    digit K n = 0 := by
  have h := digit_block levels_kt 1 1 1 a n (by norm_num) (by simp [kt]) ha
    (by simpa [kt] using h1) (by simp only [kt]; omega)
  rw [Nat.cast_one, one_mul] at h
  have hk : kt (a + 1) - n ≠ 0 := by simp only [kt]; omega
  obtain ⟨k', hk'⟩ : ∃ k', kt (a + 1) - n = k' + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hk).symm⟩
  rw [hk', Nat.testBit_succ] at h
  simpa [K] using h

/-- **Rate two for `K`**: a `p`-periodic block (`1 ≤ p ≤ P`) starting at `s` ends by
`2 s + p + (2 P + 6)`. -/
theorem block_rate {P p s s' : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ P) (hb : PerBlock K p s s') :
    s' ≤ 2 * s + p + (2 * P + 6) := by
  by_contra hc
  push Not at hc
  set s1 := max s (P + 3) with hs1
  have hs1s : s ≤ s1 := le_max_left _ _
  have hs1P : P + 3 ≤ s1 := le_max_right _ _
  set k := Nat.log 2 s1 with hk
  set a := k + 1 with ha
  have hlt : s1 < 2 ^ a := Nat.lt_pow_succ_log_self (by norm_num) s1
  have hle : 2 ^ k ≤ s1 := Nat.pow_log_le_self 2 (by omega)
  have h2a : 2 ^ a = 2 * 2 ^ k := by rw [ha, pow_succ]; ring
  have hs1le : s1 ≤ s + P + 3 := by omega
  have ha2 : 2 ≤ a := by
    by_contra h
    have : a ≤ 1 := by omega
    have : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hj := hb (2 ^ a - 1) (by omega) (by omega)
  have e1 := digitOf_fract K (2 ^ a - 1)
  have e2 := digitOf_fract K (2 ^ a - 1 + p)
  rw [show 2 ^ a - 1 + 1 = 2 ^ a by omega, digit_pow a ha2] at e1
  rw [show 2 ^ a - 1 + p + 1 = 2 ^ a + p by omega,
    digit_between a (2 ^ a + p) (by omega) (by omega)
      (by rw [pow_succ]; omega)] at e2
  rw [hj] at e1
  omega

/-- The rate in the real form consumed by `RidoutFewCycle.bound_rate`. -/
theorem block_rate_real {P L : ℕ} (hL : 2 * P + 6 ≤ L) :
    ∀ p, 1 ≤ p → p ≤ P → ∀ s s' : ℕ, PerBlock K p s s' → (s' : ℝ) ≤ 2 * s + p + L := by
  intro p hp1 hp s s' hb
  have := block_rate hp1 hp hb
  exact_mod_cast (show s' ≤ 2 * s + p + L by omega)

/-- In the zero gap of level `a`, every multiple `F < 2^b` reads the triple `000`. -/
theorem qk_zero (F b a n : ℕ) (hF : F < 2 ^ b) (hlo : 2 ^ a ≤ n) (hhi : n + b + 4 ≤ 2 ^ (a + 1)) :
    qk ((F : ℝ) * K) 3 n = 0 := by
  have hd := decomp levels_kt F a n (by simpa [kt] using hlo) (by simp only [kt]; omega)
  set r := kt (a + 1) - n with hr
  have hr4 : b + 4 ≤ r := by simp only [hr, kt]; omega
  set σ := ∑' k, term kt (k + (a + 1 + 1)) with hσ
  have hσ0 : 0 ≤ σ := tail_nonneg (t := kt) (a + 1)
  have hσ1 : σ ≤ 2 * (1 / 2 : ℝ) ^ kt (a + 1 + 1) := tail_le levels_kt (a + 1)
  set y : ℝ := ((F % 2 ^ r : ℕ) : ℝ) / 2 ^ r + 2 ^ n * F * σ with hy
  have hmod : ((F % 2 ^ r : ℕ) : ℝ) < 2 ^ b := by
    exact_mod_cast lt_of_le_of_lt (Nat.mod_le _ _) hF
  have h2r : (2 : ℝ) ^ b * 16 ≤ 2 ^ r := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hr4
  have hy1 : ((F % 2 ^ r : ℕ) : ℝ) / 2 ^ r < 1 / 16 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hM : n + b + 5 ≤ kt (a + 1 + 1) := by simp only [kt, pow_succ] at hhi ⊢; omega
  have hy2 : 2 ^ n * (F : ℝ) * σ ≤ 1 / 16 := by
    have hFr : (F : ℝ) ≤ 2 ^ b := by exact_mod_cast hF.le
    have hpow : (2 : ℝ) ^ (n + b + 1) * 16 ≤ 2 ^ kt (a + 1 + 1) := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hhalf : (1 / 2 : ℝ) ^ kt (a + 1 + 1) = 1 / 2 ^ kt (a + 1 + 1) := by
      rw [one_div_pow]
    calc 2 ^ n * (F : ℝ) * σ ≤ 2 ^ n * 2 ^ b * (2 * (1 / 2 : ℝ) ^ kt (a + 1 + 1)) := by
          gcongr
      _ = 2 ^ (n + b + 1) / 2 ^ kt (a + 1 + 1) := by
          rw [hhalf, pow_add, pow_add]; ring
      _ ≤ 1 / 16 := by
          rw [div_le_iff₀ (by positivity)]; linarith
  have hy0 : 0 ≤ y := by positivity
  have hylt : y < 1 := by linarith
  have horb : orb ((F : ℝ) * K) n = y := by
    unfold orb
    rw [K, hd, Int.fract_natCast_add, Int.fract_eq_self.2 ⟨hy0, hylt⟩]
  unfold qk
  rw [horb]
  have : ⌊(2 : ℝ) ^ 3 * y⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by positivity, by norm_num; linarith⟩
  rw [this]; rfl

/-- **Zero windows**: for every finite menu there is `B` such that arbitrarily late `N` have
every member reading `000` at every start in `[N, 2 N - B)`. -/
theorem zero_window (menu : List ℕ) : ∃ B : ℕ, ∀ M0 : ℕ, ∃ N, M0 ≤ N ∧
    ∀ m ∈ menu, ∀ i, N ≤ i → i + B < 2 * N → qk ((m : ℝ) * K) 3 i = 0 := by
  refine ⟨menu.sum + 4, fun M0 => ⟨2 ^ M0, (Nat.lt_two_pow_self).le, ?_⟩⟩
  intro m hm i hi hiB
  have hmb : m < 2 ^ menu.sum :=
    lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (List.le_sum_of_mem hm))
  exact qk_zero m menu.sum M0 i hmb hi (by rw [pow_succ]; omega)

/-- **No sub-two window for `K`**: for every menu, slope `κ < 2` and constant `C`, some `N` has
no member reading `001` at any start in `[N, κ N + C)`. -/
theorem no_subtwo_window (menu : List ℕ) {κ : ℝ} (hκ : κ < 2) (C : ℝ) :
    ∃ N : ℕ, ∀ m ∈ menu, ∀ i : ℕ, N ≤ i → (i : ℝ) < κ * N + C → qk ((m : ℝ) * K) 3 i ≠ 1 := by
  obtain ⟨B, hB⟩ := zero_window menu
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((C + B + 1) / (2 - κ))
  obtain ⟨N, hN, hz⟩ := hB M0
  refine ⟨N, fun m hm i hi hiC => ?_⟩
  have h2k : 0 < 2 - κ := by linarith
  have hNM : (M0 : ℝ) ≤ N := by exact_mod_cast hN
  have hbig : C + B + 1 < (2 - κ) * N := by
    have := (div_lt_iff₀ h2k).1 hM0
    nlinarith
  have hiB : i + B < 2 * N := by
    have : (i : ℝ) + B < 2 * N := by nlinarith
    exact_mod_cast this
  rw [hz m hm i hi hiB]; norm_num

/-- **Rate-two barrier**: for every finite menu, every period cap `P`, every additive constant
`L ≥ 2 P + 6` and every slope `κ < 2`, the rate-two block bound does NOT imply all-triples
windows `[N, κ N + C)` for that menu.  The witness is `K`. -/
theorem rate_two_barrier (menu : List ℕ) (P L : ℕ) (hL : 2 * P + 6 ≤ L) {κ : ℝ} (hκ : κ < 2) :
    ¬ ∀ x : ℝ, (∀ p, 1 ≤ p → p ≤ P → ∀ s s' : ℕ, PerBlock x p s s' →
        (s' : ℝ) ≤ 2 * s + p + L) →
      ∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ menu, ∀ w < 8, ∃ i : ℕ, N ≤ i ∧ (i : ℝ) < κ * N + C ∧
        qk ((m : ℝ) * x) 3 i = w := by
  intro h
  obtain ⟨C, hC⟩ := h K (block_rate_real hL)
  obtain ⟨N, hN⟩ := no_subtwo_window menu hκ C
  obtain ⟨m, hm, hw⟩ := hC N
  obtain ⟨i, hi, hiC, h1⟩ := hw 1 (by norm_num)
  exact hN m hm i hi hiC h1

/-- **Literature hypothesis** (van der Poorten–Shallit, Folded continued fractions, Theorem 2):
`2 K` has partial quotients only `1` and `2`, hence is badly approximable.  Not formalized. -/
def FoldedBad : Prop := ∃ C : ℝ, 0 < C ∧ TwoFrequencyDivergence.Sep (2 * K) C 1

/-- **Bad-input barrier**, conditional on `FoldedBad`: badly approximable input
(`Sep x C 1`, exactly what `FewCycleWindow.bound` consumes) does not imply all-triples windows
`[N, κ N + C)` with `κ < 2` for any finite menu.  The witness is `2 K`. -/
theorem bad_barrier (lit : FoldedBad) (menu : List ℕ) {κ : ℝ} (hκ : κ < 2) :
    ¬ ∀ x : ℝ, (∃ C : ℝ, 0 < C ∧ TwoFrequencyDivergence.Sep x C 1) →
      ∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ menu, ∀ w < 8, ∃ i : ℕ, N ≤ i ∧ (i : ℝ) < κ * N + C ∧
        qk ((m : ℝ) * x) 3 i = w := by
  intro h
  obtain ⟨C, hC⟩ := h (2 * K) lit
  obtain ⟨N, hN⟩ := no_subtwo_window (menu.map (2 * ·)) hκ C
  obtain ⟨m, hm, hw⟩ := hC N
  obtain ⟨i, hi, hiC, h1⟩ := hw 1 (by norm_num)
  have hcast : ((2 * m : ℕ) : ℝ) * K = (m : ℝ) * (2 * K) := by push_cast; ring
  exact hN (2 * m) (List.mem_map.2 ⟨m, hm, rfl⟩) i hi hiC (by rw [hcast]; exact h1)

end NormalNumbers.SqrtTwoRoutes.SlopeTwoBarrier
