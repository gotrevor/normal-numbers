/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PeriodicBlocks
import NormalNumbers.SqrtTwoRoutes.PairWindow
import NormalNumbers.SqrtTwoRoutes.FewCycleWindow

/-!
# Few periodic segments under Ridout: slope `(1 + ε) ^ r`

`FewCycleWindow.bound` turns `Sep x C e` (Liouville, `e = 1` for `√2`) into
`b ≤ (e + 1) ^ r a + overhead`: each periodic segment may last about as long as its start.  Here
the Diophantine input is Ridout's theorem (`PairWindow.RidoutDyadic`, a literature hypothesis
`Prop`, never an axiom).

* **`block_ridout`**: for an algebraic irrational `x`, `ε > 0` and a period `p ≥ 1` there is
  `L` with `s' ≤ (1 + ε) s + p + L` for every block `[s, s')` on which the binary digits of `x`
  are `p`-periodic.  Mechanism: such a block puts `(2 ^ p - 1) x` within `2 ^ -(s' - p)` of a
  dyadic `Z / 2 ^ s` (`Z = ⌊2^(s+p) x⌋ - ⌊2^s x⌋`), and Ridout for the algebraic irrational
  `(2 ^ p - 1) x` with denominator `2 ^ s` bounds that below by `c 2 ^ -((1 + ε) s)`.
* **`bound_rate`**: any per-block bound `s' ≤ κ s + p + L` (`κ ≥ 1`) gives
  `b ≤ κ ^ r a + ovh κ P G L r` for every `Segments (dig x) P G r a b`.
* **`rate_of_ridout`**: the two combined, one `L` for all periods `p ≤ P`.

Scope.  The constant `L` comes from Ridout's constant and is ineffective.  Nothing here is
unconditional.  `RunBudgetFloor`'s slope-two floor is the floor of the Liouville input, and this
file is the record that a stronger Diophantine input moves it.
-/

namespace NormalNumbers.SqrtTwoRoutes.RidoutFewCycle
open DictionaryWindow PeriodicBlocks FewCycleWindow TwoFrequencyDivergence

/-- **A periodic block shadows a dyadic approximation**: if the digits of `x` are `p`-periodic on
`[s, s + p + k)`, then `(2 ^ p - 1) x` is within `2 ^ -(s + k)` of some `Z / 2 ^ s`. -/
theorem block_close {x : ℝ} {p s k : ℕ} (hb : PerBlock x p s (s + p + k)) :
    ∃ Z : ℤ, 2 ^ s * |((2 ^ p - 1 : ℕ) : ℝ) * x - Z / 2 ^ s| < (1 / 2) ^ k := by
  have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hcast : ((2 ^ p - 1 : ℕ) : ℝ) = 2 ^ p - 1 := by
    rw [Nat.cast_sub h2p, Nat.cast_pow]; norm_num
  have hclose := same_half_close x k s (s + p) fun t ht => by
    have := (digit_eq_iff x (s + t) (s + t + p)).1 (hb (s + t) (by omega) (by omega))
    rwa [show s + p + t = s + t + p by ring]
  set Z : ℤ := ⌊(2 : ℝ) ^ (s + p) * x⌋ - ⌊(2 : ℝ) ^ s * x⌋
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hid : orb x (s + p) - orb x s =
      2 ^ s * (((2 ^ p - 1 : ℕ) : ℝ) * x - Z / 2 ^ s) := by
    rw [mul_sub, mul_div_cancel₀ _ h2s.ne', hcast]
    unfold orb
    simp only [Int.fract, Z]
    push_cast
    ring
  rw [abs_sub_comm, hid, abs_mul, abs_of_pos h2s] at hclose
  exact ⟨Z, hclose⟩

/-- **A periodic block under Ridout**: `s' ≤ (1 + ε) s + p + L`. -/
theorem block_ridout (hR : PairWindow.RidoutDyadic) {x : ℝ} (halg : IsAlgebraic ℚ x)
    (hirr : Irrational x) {ε : ℝ} (hε : 0 < ε) (p : ℕ) :
    ∃ L : ℕ, 1 ≤ p → ∀ s s' : ℕ, PerBlock x p s s' → (s' : ℝ) ≤ (1 + ε) * s + p + L := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨0, fun h => absurd h (by norm_num)⟩
  have h2p : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have hy_alg : IsAlgebraic ℚ (((2 ^ p - 1 : ℕ) : ℝ) * x) :=
    (isAlgebraic_natCast (R := ℚ) _).mul halg
  have hy_irr : Irrational (((2 ^ p - 1 : ℕ) : ℝ) * x) := hirr.natCast_mul (by omega)
  obtain ⟨c, hc, hRc⟩ := hR _ hy_alg hy_irr ε hε
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / c) (by norm_num : (1 : ℝ) < 2)
  have hL' : 1 < (2 : ℝ) ^ L * c := by
    rw [div_lt_iff₀ hc] at hL; linarith
  refine ⟨L, fun _ s s' hb => ?_⟩
  by_contra hcon
  push Not at hcon
  have hεs : 0 ≤ ε * s := by positivity
  have hsp : s + p ≤ s' := by
    have : ((s + p : ℕ) : ℝ) ≤ s' := by
      push_cast
      have : (0 : ℝ) ≤ L := by positivity
      nlinarith
    exact_mod_cast this
  obtain ⟨k, rfl⟩ : ∃ k, s' = s + p + k := ⟨s' - (s + p), by omega⟩
  obtain ⟨Z, hclose⟩ := block_close hb
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have h1 := hRc Z s
  -- `c 2^s / 2^((1+ε)s) < 2^-k`, so `c 2^k < 2^(ε s)`
  have hsplit : (2 : ℝ) ^ ((1 + ε) * (s : ℝ)) = 2 ^ s * (2 : ℝ) ^ (ε * s) := by
    rw [add_mul, one_mul, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hA : (0 : ℝ) < (2 : ℝ) ^ (ε * s) := by positivity
  rw [hsplit] at h1
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have key : c * 2 ^ k < (2 : ℝ) ^ (ε * s) := by
    have e1 : 2 ^ s * (c / (2 ^ s * (2 : ℝ) ^ (ε * s))) = c / (2 : ℝ) ^ (ε * s) := by
      field_simp
    have hlt : c / (2 : ℝ) ^ (ε * s) < (1 / 2) ^ k := by
      rw [← e1]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 h2s.le) hclose
    rw [div_lt_iff₀ hA, one_div_pow, div_mul_eq_mul_div, one_mul, lt_div_iff₀ h2k] at hlt
    linarith
  -- but `k > ε s + L`, so `2^k ≥ 2^L 2^(ε s)`
  have hk : ε * s + L ≤ (k : ℝ) := by
    push_cast at hcon
    linarith
  have hmono : (2 : ℝ) ^ (ε * s + L) ≤ (2 : ℝ) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast] at hmono
  nlinarith

/-- The additive allowance for slope `κ` and at most `r` periodic segments. -/
noncomputable def ovh (κ : ℝ) (P G L : ℕ) : ℕ → ℝ
  | 0 => G
  | r + 1 => κ ^ r * (κ * G + P + L) + ovh κ P G L r

theorem ovh_ge {κ : ℝ} (hκ : 0 ≤ κ) (P G L r : ℕ) : (G : ℝ) ≤ ovh κ P G L r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    simp only [ovh]
    have : 0 ≤ κ ^ r * (κ * G + P + L) := by positivity
    linarith

/-- **Few periodic segments at slope `κ`**: from a per-block bound `s' ≤ κ s + p + L`. -/
theorem bound_rate {x κ : ℝ} (hκ : 1 ≤ κ) {P G L : ℕ}
    (blk : ∀ p, 1 ≤ p → p ≤ P → ∀ s s' : ℕ, PerBlock x p s s' → (s' : ℝ) ≤ κ * s + p + L)
    {r a b : ℕ} (h : Segments (dig x) P G r a b) :
    (b : ℝ) ≤ κ ^ r * a + ovh κ P G L r := by
  induction h with
  | @short r a b hb =>
    have h1 : (1 : ℝ) ≤ κ ^ r := one_le_pow₀ hκ
    have ha : (a : ℝ) ≤ κ ^ r * a := by
      have : (0 : ℝ) ≤ a := by positivity
      nlinarith
    have hG := ovh_ge (by linarith) P G L r (κ := κ)
    have hb' : (b : ℝ) ≤ a + G := by exact_mod_cast hb
    linarith
  | @run r a c t b p gap hp hP periodic rest ih =>
    have ht := blk p hp hP c t periodic
    have hc : (c : ℝ) ≤ a + G := by exact_mod_cast gap
    have hpP : (p : ℝ) ≤ P := by exact_mod_cast hP
    have ht' : (t : ℝ) ≤ κ * a + (κ * G + P + L) := by nlinarith
    have hκr : (0 : ℝ) ≤ κ ^ r := by positivity
    calc (b : ℝ) ≤ κ ^ r * t + ovh κ P G L r := ih
      _ ≤ κ ^ r * (κ * a + (κ * G + P + L)) + ovh κ P G L r := by gcongr
      _ = κ ^ (r + 1) * a + ovh κ P G L (r + 1) := by simp only [ovh, pow_succ]; ring

/-- **Ridout slope for an algebraic irrational**: one `L` serves every period `p ≤ P`. -/
theorem rate_of_ridout (hR : PairWindow.RidoutDyadic) {x : ℝ} (halg : IsAlgebraic ℚ x)
    (hirr : Irrational x) {ε : ℝ} (hε : 0 < ε) (P G : ℕ) :
    ∃ L : ℕ, ∀ {r a b : ℕ}, Segments (dig x) P G r a b →
      (b : ℝ) ≤ (1 + ε) ^ r * a + ovh (1 + ε) P G L r := by
  choose Lf hLf using block_ridout hR halg hirr hε
  refine ⟨(Finset.range (P + 1)).sup Lf, fun h => bound_rate (by linarith) ?_ h⟩
  intro p hp hpP s s' hb
  have hle : Lf p ≤ (Finset.range (P + 1)).sup Lf :=
    Finset.le_sup (Finset.mem_range.2 (by omega))
  have hle' : (Lf p : ℝ) ≤ ((Finset.range (P + 1)).sup Lf : ℕ) := by exact_mod_cast hle
  linarith [hLf p hp s s' hb]

/-- `(1 + δ) ^ r ≤ 1 + δ (2 ^ r - 1)` for `0 ≤ δ ≤ 1`. -/
theorem pow_le_linear {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (r : ℕ) :
    (1 + δ) ^ r ≤ 1 + δ * (2 ^ r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have hδ : δ * δ ≤ δ := by nlinarith
    calc (1 + δ) ^ (r + 1) = (1 + δ) * (1 + δ) ^ r := by ring
      _ ≤ (1 + δ) * (1 + δ * (2 ^ r - 1)) := by gcongr
      _ = 1 + δ * 2 ^ r + δ * δ * (2 ^ r - 1) := by ring
      _ ≤ 1 + δ * 2 ^ r + δ * (2 ^ r - 1) := by gcongr
      _ = 1 + δ * (2 ^ (r + 1) - 1) := by ring

/-- **Splitting `ε` over `r` runs**: some `δ > 0` has `(1 + δ) ^ r ≤ 1 + ε`. -/
theorem exists_split {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ (1 + δ) ^ r ≤ 1 + ε := by
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  refine ⟨min ε 1 / 2 ^ r, by positivity, ?_⟩
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have hme : min ε 1 ≤ ε := min_le_left _ _
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hle1 : min ε 1 / 2 ^ r ≤ 1 :=
    (div_le_one h2).2 (hm1.trans (one_le_pow₀ (by norm_num)))
  refine (pow_le_linear (by positivity) hle1 r).trans ?_
  have : min ε 1 / 2 ^ r * (2 ^ r - 1) ≤ min ε 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2]
    nlinarith
  linarith

/-- `√2` is algebraic. -/
theorem sqrt_two_algebraic : IsAlgebraic ℚ (Real.sqrt 2) :=
  ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, by simp⟩

/-- Teeth: the per-block conclusion fails for the rational `0`, whose digits are `1`-periodic
on every block: no `L` bounds `s'` by `(1 + ε) s + 1 + L` at `s = 0`. -/
theorem not_block_zero (ε : ℝ) (L : ℕ) :
    ¬ ∀ s s' : ℕ, PerBlock 0 1 s s' → (s' : ℝ) ≤ (1 + ε) * s + 1 + L := by
  intro h
  have := h 0 (L + 2) (fun j _ _ => by simp [digitOf])
  push_cast at this
  linarith

end NormalNumbers.SqrtTwoRoutes.RidoutFewCycle
