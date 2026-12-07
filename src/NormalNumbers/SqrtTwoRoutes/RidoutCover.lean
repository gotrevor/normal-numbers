/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RidoutLevels
import NormalNumbers.SqrtTwoRoutes.GapSieve

/-!
# An all-arc covering rate `log r = O(m^(2/3) (log m)^(1/3))` at `1/√2`

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts") and `RidoutLevels`.
The design: take `RidoutLevels`' unstated optimisation to `GapSieve.CoverAt r m`
at `θ = 1/√2` (`P = 1`), uniformly over target arcs.

* `cover_levels`: given line counts `N l` at every level `2^l ε`, `l ≤ M`, and Fejer parameters
  `H, C, t` with `2H (15/16)^t + 1/(4H δ²) < 1`, `δ = 2^-(m+6)`, any `U` past the multiscale
  growth bound gives `CoverAt U m`.  `fejerTransfer` hits EVERY target `z = x + δ`; the
  coefficient bound `RidoutLevels.coef_levels` is per frequency `1 ≤ h < H` with one shared `U`.
* `prod_le_exp`: `(1 + ε)^t Π f(k)^beCount ≤ exp(t/2^s + (4/3) 2^41 (s + 1) 4^s)` at
  `ε = (1/2)^s` (the bound inside `levels_explicit`, exposed).
* `cover_explicit` (conditional on `BugeaudEvertseLines`): for every `m, s`, with
  `H = 4^(m+6)`, `C = m + 6`, `t = 11 (2m + 15)`, `B = m + 8 + 2^(s+1)`,
  `CoverAt U m` where `U = ⌈exp(t/2^s + (4/3) 2^41 (s + 1) 4^s) (B + C + 1 + 2^s)⌉₊`.
* `sOpt t`: the least `j` with `t ≤ (j + 1) 8^j`; `sOpt_cube`: `((s+1) 4^s)^3 ≤ 256 (s+1) t²`,
  `sOpt_le_log`: `s ≤ log₈ t + 1`.
* **`cover_rate`**: for every `m` there is `r` with `CoverAt r m` and
  `log(r + 1) ≤ 2^42 E + log(2m + 17 + 3·2^s)`, where `E = (s + 1) 4^s` satisfies
  `E³ ≤ 256 (s + 1) t²`, `s ≤ log₈ t + 1`, `t = 11(2m + 15)`.  So
  `log(r + 1) = O(m^(2/3) (log m)^(1/3))`, bit length `≤ 2r`.

**CONDITIONAL on `BugeaudEvertseLines`** (literature `Prop`, Bugeaud-Evertse Cor. 5.2; its height
cutoff is on denominators, the threshold `4(h + P) < 4^B`, not on digit indices).  The constants
(`2^42`) make it vacuous below astronomically large `m`.  A subexponential all-arc rate, far from
linear; nothing about the digits of `√2` alone.
-/

namespace NormalNumbers.SqrtTwoRoutes.RidoutCover

open Finset EscapeBlocks RidoutLines RidoutLevels

/-- **All-arc cover from level counts.** -/
theorem cover_levels {ε : ℝ} (hε : 0 < ε) (M : ℕ) (N : ℕ → ℕ)
    (hLN : ∀ l ≤ M, LinesAt (2 ^ l * ε) (N l)) (m B C H t U : ℕ) (hH : 0 < H)
    (hC : 1 * (H + 1) ≤ 2 * 4 ^ C) (hB : 0 < B) (hT1 : 4 * ((H : ℝ) + 1) ≤ 4 ^ B)
    (hT2 : (2 : ℝ) ^ (4 / ε) < 4 ^ B)
    (hU : (1 + ε) ^ t * (∏ k ∈ Ico 1 (M + 2), fac ε M k ^ N (k - 1)) * (B + (C + 1 + 1 / ε)) ≤
      U + (C + 1 + 1 / ε))
    (hbal : 2 * H * (15 / 16 : ℝ) ^ t + 1 / (4 * H * (1 / 2 ^ (m + 6) : ℝ) ^ 2) < 1) :
    GapSieve.CoverAt U m := by
  intro x
  have hcoef := coef_levels hε M N hLN
  set δ : ℝ := 1 / 2 ^ (m + 6) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨S, hS, hdn⟩ := fejerTransfer (Ico B U)
    (fun j => ((4 ^ j : ℕ) : ℝ) / ((1 : ℕ) * √2)) H ((15 / 16 : ℝ) ^ t) δ (x + δ) hH hδ0
    (by positivity) (fun h h1 hlt => by
      have hC' : 1 * (h + 1) ≤ 2 * 4 ^ C := le_trans (by omega) hC
      have hhH : (h : ℝ) < H := by exact_mod_cast hlt
      exact hcoef 1 h C B t U one_pos (by omega) hC' hB (by push_cast; linarith) hT2 hU) hbal
  have hFv : (PrimeAvgDecay.Fv S : ℝ) / √2 = ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / ((1 : ℕ) * √2) := by
    unfold PrimeAvgDecay.Fv; push_cast; rw [one_mul, Finset.sum_div]
  unfold dn at hdn
  have hab := abs_lt.1 hdn
  have h2 : (1 : ℝ) / 2 ^ (m + 5) = 2 * δ := by
    have e : (2 : ℝ) ^ (m + 6) = 2 ^ (m + 5) * 2 := by rw [← pow_succ]
    rw [hδ, e]; field_simp
  refine ⟨S, Finset.mem_powerset.2 ((Finset.mem_powerset.1 hS).trans
    (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)), -round (∑ j ∈ S,
      ((4 ^ j : ℕ) : ℝ) / ((1 : ℕ) * √2) - (x + δ)), ?_, ?_⟩
  · rw [hFv, Int.cast_neg]; linarith [hab.1, hab.2]
  · rw [hFv, h2, Int.cast_neg]; linarith [hab.1, hab.2]

/-- The multiscale product bound at `ε = (1/2)^s` (from the proof of `levels_explicit`). -/
theorem prod_le_exp (s t : ℕ) :
    (1 + (1 / 2 : ℝ) ^ s) ^ t * ∏ k ∈ Ico 1 (s + 2),
      fac ((1 / 2 : ℝ) ^ s) s k ^ beCount (2 ^ (k - 1) * (1 / 2 : ℝ) ^ s) ≤
      Real.exp (t / 2 ^ s + 4 / 3 * 2 ^ 41 * (s + 1) * 4 ^ s) := by
  set ε : ℝ := (1 / 2 : ℝ) ^ s with hεdef
  have hε : 0 < ε := by positivity
  have h1 : (1 + ε) ^ t ≤ Real.exp (t / 2 ^ s) := by
    have e : (t : ℝ) / 2 ^ s = t * ε := by rw [hεdef, one_div_pow]; ring
    rw [e, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) t
  have hfac : ∀ k ∈ Ico 1 (s + 2), fac ε s k ≤ Real.exp (2 ^ k * ε) := by
    intro k hk
    have hk' := mem_Ico.1 hk
    unfold fac
    split_ifs with hks
    · linarith [Real.add_one_le_exp (2 ^ k * ε)]
    · have hk1 : k = s + 1 := by omega
      have e : (2 : ℝ) ^ k * ε = 2 := by
        rw [hk1, hεdef, pow_succ, one_div_pow]; field_simp
      rw [e]; linarith [Real.add_one_le_exp (2 : ℝ)]
  have hprod : ∏ k ∈ Ico 1 (s + 2), fac ε s k ^ beCount (2 ^ (k - 1) * ε) ≤
      Real.exp (∑ k ∈ Ico 1 (s + 2), (beCount (2 ^ (k - 1) * ε) : ℝ) * (2 ^ k * ε)) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun k _ => pow_nonneg (by linarith [one_le_fac hε s k]) _) ?_
    intro k hk
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith [one_le_fac hε s k]) (hfac k hk) _
  have hsum := level_sum_le s
  rw [Real.exp_add]
  have hpe : 0 ≤ ∏ k ∈ Ico 1 (s + 2), fac ε s k ^ beCount (2 ^ (k - 1) * ε) :=
    prod_nonneg fun k _ => pow_nonneg (by linarith [one_le_fac hε s k]) _
  calc (1 + ε) ^ t * ∏ k ∈ Ico 1 (s + 2), fac ε s k ^ beCount (2 ^ (k - 1) * ε)
      ≤ Real.exp (t / 2 ^ s) *
          Real.exp (∑ k ∈ Ico 1 (s + 2), (beCount (2 ^ (k - 1) * ε) : ℝ) * (2 ^ k * ε)) :=
        mul_le_mul h1 hprod hpe (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsum) (Real.exp_pos _).le

/-- The exponent at scale parameter `s`. -/
noncomputable def lam (m s : ℕ) : ℝ :=
  ((11 * (2 * m + 15) : ℕ) : ℝ) / 2 ^ s + 4 / 3 * 2 ^ 41 * (s + 1) * 4 ^ s

/-- The starting cutoff. -/
def Bof (m s : ℕ) : ℕ := m + 8 + 2 ^ (s + 1)

/-- The covering length at scale parameter `s`. -/
noncomputable def Uof (m s : ℕ) : ℕ :=
  ⌈Real.exp (lam m s) * ((Bof m s : ℝ) + ((m + 6 : ℕ) + 1 + 2 ^ s))⌉₊

-- v4.36 port: the `constructorNameAsVariable` linter recurses through the `Real` powers.
set_option linter.constructorNameAsVariable false in
/-- **Explicit all-arc cover at every precision and scale parameter.** -/
theorem cover_explicit (hBE : BugeaudEvertseLines) (m s : ℕ) :
    GapSieve.CoverAt (Uof m s) m := by
  set ε : ℝ := (1 / 2 : ℝ) ^ s with hεdef
  have hε : 0 < ε := by positivity
  have hinv : 1 / ε = 2 ^ s := by rw [hεdef, one_div_pow, one_div_one_div]
  set H := 4 ^ (m + 6) with hHdef
  set t := 11 * (2 * m + 15) with ht
  have hH : 0 < H := by positivity
  have hC : 1 * (H + 1) ≤ 2 * 4 ^ (m + 6) := by
    have : 1 ≤ H := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hB : 0 < Bof m s := by unfold Bof; positivity
  have hT1 : 4 * ((H : ℝ) + 1) ≤ 4 ^ Bof m s := by
    have hn : 4 * (H + 1) ≤ 4 ^ Bof m s := by
      have h1 : 1 ≤ 4 ^ (m + 6) := Nat.one_le_pow _ _ (by norm_num)
      calc 4 * (H + 1) ≤ 4 * 4 ^ (m + 6) * 4 := by rw [hHdef]; omega
        _ = 4 ^ (m + 8) := by rw [show m + 8 = (m + 6) + 1 + 1 by ring, pow_succ, pow_succ]; ring
        _ ≤ 4 ^ Bof m s :=
          Nat.pow_le_pow_right (by norm_num) (by unfold Bof; exact Nat.le_add_right _ _)
    exact_mod_cast hn
  have hT2 : (2 : ℝ) ^ (4 / ε) < 4 ^ Bof m s := by
    rw [div_eq_mul_one_div, hinv]
    have e4 : (4 : ℝ) ^ Bof m s = (2 : ℝ) ^ ((2 * Bof m s : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_mul]; norm_num
    rw [e4]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have : 4 * 2 ^ s < 2 * Bof m s := by
      unfold Bof; rw [pow_succ]; omega
    exact_mod_cast this
  have hbal : 2 * H * (15 / 16 : ℝ) ^ t + 1 / (4 * H * (1 / 2 ^ (m + 6) : ℝ) ^ 2) < 1 := by
    have hHR : (H : ℝ) = 4 ^ (m + 6) := by rw [hHdef]; push_cast; ring
    have hq : 1 / (4 * (H : ℝ) * (1 / 2 ^ (m + 6) : ℝ) ^ 2) = 1 / 4 := by
      rw [hHR, show (4 : ℝ) ^ (m + 6) = (2 ^ (m + 6)) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
    rw [hq]
    have h11 : (15 / 16 : ℝ) ^ 11 < 1 / 2 := by norm_num
    have hts : (15 / 16 : ℝ) ^ t < (1 / 2) ^ (2 * m + 15) := by
      rw [ht, pow_mul]
      exact pow_lt_pow_left₀ h11 (by positivity) (by omega)
    have h8 : 8 * (H : ℝ) = 2 ^ (2 * m + 15) := by
      rw [hHR, show (4 : ℝ) ^ (m + 6) = 2 ^ (2 * m + 12) by
        rw [show 2 * m + 12 = 2 * (m + 6) by ring, pow_mul]; norm_num]
      rw [show 2 * m + 15 = (2 * m + 12) + 3 by ring, pow_add]; ring
    have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
    have hhalf : 2 * (H : ℝ) * (1 / 2) ^ (2 * m + 15) = 1 / 4 := by
      rw [one_div_pow, ← h8]; field_simp; ring
    -- v4.36 port: `hts`/`hbal` checked at reducible transparency, and the closing `linarith`
    -- replaced by its one-step chain; at default transparency the `<` unfolds to `Real.lt` and
    -- the check recurses (`Real` arithmetic is no longer irreducible here).
    have hlt := mul_lt_mul_of_pos_left (by with_reducible_and_instances exact hts)
      (by positivity : (0 : ℝ) < 2 * H)
    with_reducible_and_instances
      refine (add_lt_add_of_lt_of_le (hlt.trans_eq hhalf) le_rfl).trans_le ?_
    norm_num
  have hU : (1 + ε) ^ t * (∏ k ∈ Ico 1 (s + 2), fac ε s k ^ beCount (2 ^ (k - 1) * ε)) *
      (Bof m s + ((m + 6 : ℕ) + 1 + 1 / ε)) ≤ Uof m s + ((m + 6 : ℕ) + 1 + 1 / ε) := by
    have hp := prod_le_exp s t
    have hK : (0 : ℝ) ≤ Bof m s + ((m + 6 : ℕ) + 1 + 1 / ε) := by positivity
    have hlam : Real.exp ((t : ℝ) / 2 ^ s + 4 / 3 * 2 ^ 41 * (s + 1) * 4 ^ s) =
        Real.exp (lam m s) := by
      unfold lam; rw [ht]
    have hc := Nat.le_ceil (Real.exp (lam m s) * ((Bof m s : ℝ) + ((m + 6 : ℕ) + 1 + 2 ^ s)))
    rw [hinv]
    rw [hinv] at hK
    have := mul_le_mul_of_nonneg_right hp hK
    rw [hlam] at this
    unfold Uof
    have hpos : (0 : ℝ) ≤ ((m + 6 : ℕ) : ℝ) + 1 + 2 ^ s := by positivity
    linarith
  exact cover_levels hε s (fun l => beCount (2 ^ l * ε)) (linesAt_levels hBE hε s) m
    (Bof m s) (m + 6) H t (Uof m s) hH hC hB hT1 hT2 hU
    (by with_reducible_and_instances exact hbal)

/-- The least `j` with `t ≤ (j + 1) 8^j`. -/
noncomputable def sOpt (t : ℕ) : ℕ :=
  Nat.find (⟨t, by
    have : t < 8 ^ t := Nat.lt_pow_self (by norm_num)
    nlinarith⟩ : ∃ j, t ≤ (j + 1) * 8 ^ j)

theorem sOpt_spec (t : ℕ) : t ≤ (sOpt t + 1) * 8 ^ sOpt t :=
  Nat.find_spec (⟨t, by
    have : t < 8 ^ t := Nat.lt_pow_self (by norm_num)
    nlinarith⟩ : ∃ j, t ≤ (j + 1) * 8 ^ j)

theorem sOpt_min (t : ℕ) (hs : 1 ≤ sOpt t) : sOpt t * 8 ^ (sOpt t - 1) < t := by
  have hex : ∃ j, t ≤ (j + 1) * 8 ^ j := ⟨t, by
    have : t < 8 ^ t := Nat.lt_pow_self (by norm_num)
    nlinarith⟩
  have := Nat.find_min hex (show sOpt t - 1 < sOpt t by omega)
  rw [show sOpt t - 1 + 1 = sOpt t by omega] at this
  unfold sOpt at *
  omega

/-- **The 2/3 exponent, in cube form**: `((s+1) 4^s)^3 ≤ 256 (s+1) t²` at `s = sOpt t`, `t ≥ 1`. -/
theorem cube_aux (u t : ℕ) (hlt : (u + 1) * 8 ^ u < t) :
    ((u + 1 + 1) * 4 ^ (u + 1)) ^ 3 ≤ 256 * (u + 1 + 1) * t ^ 2 := by
  have h4 : ((4 : ℕ) ^ (u + 1)) ^ 3 = 64 * (8 ^ u) ^ 2 := by
    rw [← pow_mul, ← pow_mul, show (u + 1) * 3 = 3 * u + 3 by ring, show u * 2 = 2 * u by ring,
      pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul,
      ← pow_mul, ← pow_mul]
    ring_nf
  have hsq : ((u + 1) * 8 ^ u) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hlt.le 2
  have hk : (u + 2) ^ 2 ≤ 4 * (u + 1) ^ 2 := by nlinarith
  rw [mul_pow, h4]
  calc (u + 1 + 1) ^ 3 * (64 * (8 ^ u) ^ 2) = 64 * (u + 2) * ((u + 2) ^ 2 * (8 ^ u) ^ 2) := by
        ring
    _ ≤ 64 * (u + 2) * (4 * (u + 1) ^ 2 * (8 ^ u) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    _ = 256 * (u + 2) * ((u + 1) * 8 ^ u) ^ 2 := by ring
    _ ≤ 256 * (u + 2) * t ^ 2 := Nat.mul_le_mul_left _ hsq
    _ = 256 * (u + 1 + 1) * t ^ 2 := by ring

/-- **The 2/3 exponent, in cube form**: `((s+1) 4^s)^3 ≤ 256 (s+1) t²` at `s = sOpt t`, `t ≥ 1`. -/
theorem sOpt_cube (t : ℕ) (ht : 1 ≤ t) :
    ((sOpt t + 1) * 4 ^ sOpt t) ^ 3 ≤ 256 * (sOpt t + 1) * t ^ 2 := by
  rcases Nat.eq_zero_or_pos (sOpt t) with h0 | hpos
  · rw [h0]; simp; nlinarith
  · have hmin := sOpt_min t hpos
    have e : sOpt t = (sOpt t - 1) + 1 := by omega
    rw [e]
    rw [e] at hmin
    simp only [Nat.add_sub_cancel] at hmin
    exact cube_aux _ t hmin

/-- `s = sOpt t ≤ log₈ t + 1`. -/
theorem sOpt_le_log (t : ℕ) : sOpt t ≤ Nat.log 8 t + 1 := by
  rcases Nat.eq_zero_or_pos (sOpt t) with h0 | hpos
  · omega
  · have hmin := sOpt_min t hpos
    have : 8 ^ (sOpt t - 1) ≤ t := by
      calc 8 ^ (sOpt t - 1) ≤ sOpt t * 8 ^ (sOpt t - 1) := Nat.le_mul_of_pos_left _ hpos
        _ ≤ t := hmin.le
    have := Nat.le_log_of_pow_le (by norm_num) this
    omega

theorem lam_le (m s : ℕ) (hs : 11 * (2 * m + 15) ≤ (s + 1) * 8 ^ s) :
    lam m s ≤ 2 ^ 42 * ((s + 1) * 4 ^ s : ℕ) := by
  unfold lam
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  have hcast : ((11 * (2 * m + 15) : ℕ) : ℝ) ≤ ((s + 1) * 8 ^ s : ℕ) := by exact_mod_cast hs
  have e8 : (((s + 1) * 8 ^ s : ℕ) : ℝ) / 2 ^ s = ((s + 1) * 4 ^ s : ℕ) := by
    push_cast
    rw [show (8 : ℝ) ^ s = 4 ^ s * 2 ^ s by rw [← mul_pow]; norm_num]
    field_simp
  have h1 : ((11 * (2 * m + 15) : ℕ) : ℝ) / 2 ^ s ≤ ((s + 1) * 4 ^ s : ℕ) := by
    rw [← e8]; exact div_le_div_of_nonneg_right hcast h2.le
  have e : (4 / 3 * 2 ^ 41 * ((s : ℝ) + 1) * 4 ^ s) = 4 / 3 * 2 ^ 41 * ((s + 1) * 4 ^ s : ℕ) := by
    push_cast; ring
  rw [e]
  have hE : (0 : ℝ) ≤ ((s + 1) * 4 ^ s : ℕ) := by positivity
  nlinarith

/-- **All-arc covering rate at `1/√2`** (conditional on `BugeaudEvertseLines`): for every `m`,
`CoverAt r m` with `log(r + 1) ≤ 2^42 E + log(2m + 17 + 3·2^s)`, `E = (s + 1) 4^s`,
`E³ ≤ 256 (s + 1) t²`, `s ≤ log₈ t + 1`, `t = 11 (2m + 15)`. -/
theorem cover_rate (hBE : BugeaudEvertseLines) (m : ℕ) :
    ∃ r s : ℕ, GapSieve.CoverAt r m ∧
      Real.log (r + 1) ≤ 2 ^ 42 * ((s + 1) * 4 ^ s : ℕ) + Real.log (2 * m + 17 + 3 * 2 ^ s) ∧
      ((s + 1) * 4 ^ s) ^ 3 ≤ 256 * (s + 1) * (11 * (2 * m + 15)) ^ 2 ∧
      s ≤ Nat.log 8 (11 * (2 * m + 15)) + 1 := by
  set t := 11 * (2 * m + 15) with ht
  have ht1 : 1 ≤ t := by omega
  set s := sOpt t
  refine ⟨Uof m s, s, cover_explicit hBE m s, ?_, sOpt_cube t ht1, sOpt_le_log t⟩
  have hlam := lam_le m s (sOpt_spec t)
  set Y : ℝ := (Bof m s : ℝ) + ((m + 6 : ℕ) + 1 + 2 ^ s)
  have hY : Y + 2 ≤ 2 * m + 17 + 3 * 2 ^ s := by
    simp only [Y, Bof]; push_cast; rw [pow_succ]; linarith
  have hY0 : 0 < Y := by positivity
  have hex := Real.one_le_exp (show 0 ≤ lam m s by unfold lam; positivity)
  have hU : ((Uof m s : ℕ) : ℝ) + 1 ≤ Real.exp (lam m s) * (Y + 2) := by
    show ((⌈Real.exp (lam m s) * Y⌉₊ : ℕ) : ℝ) + 1 ≤ _
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.exp (lam m s) * Y by positivity)
    have e : Real.exp (lam m s) * (Y + 2) = Real.exp (lam m s) * Y + 2 * Real.exp (lam m s) := by
      ring
    rw [e]; linarith
  have hpos : (0 : ℝ) < (Uof m s : ℝ) + 1 := by positivity
  calc Real.log ((Uof m s : ℝ) + 1) ≤ Real.log (Real.exp (lam m s) * (Y + 2)) :=
        Real.log_le_log hpos hU
    _ = lam m s + Real.log (Y + 2) := by
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    _ ≤ 2 ^ 42 * ((s + 1) * 4 ^ s : ℕ) + Real.log (2 * m + 17 + 3 * 2 ^ s) := by
        have := Real.log_le_log (by positivity) hY
        push_cast at this hlam ⊢
        linarith

end NormalNumbers.SqrtTwoRoutes.RidoutCover
