/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CoverNecessary
import NormalNumbers.SqrtTwoRoutes.FourRun
import NormalNumbers.SqrtTwoRoutes.RoughProduct

/-!
# Dyadic lacunary phases: fibbinary covers from two parity blocks

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

`α t = Σ_j 2^-t_j` for a level function with `1 ≤ t_0` and `2 t_j ≤ t_(j+1)` (`Levels`).
This generalizes the sharp-degree argument (`SharpDegrees`) from the Liouville
levels `t_(j+1) = t_j^2` to any such `t`.

* `bit_phase`: `2^(t_(i+1) - r) α = z + 2^-r + e`, `0 ≤ e ≤ 2^-(gap_(i+1) - 1)`, for
  `r ≤ gap_i`, `gap_i = t_(i+1) - t_i`.
* `cover_of_gaps` (POSITIVE): if `gap_j ≥ m + 6` and `gap_(j+1) ≥ 2m + 14`, labels below
  `2^(t_(j+1))` cover `α` at scale `m` (all target bits just below level `t_(j+1)`).
* `fibCover_of_gaps` (POSITIVE): under the same gaps, FIBBINARY labels below `2^(t_(j+2))`
  cover: odd-depth bits below `t_(j+1)`, even-depth bits below `t_(j+2)`, one parity per block.
* `level`: the first `j` with `t_(j+1) ≥ 2 (m+7)` has both gaps.
* `fib_floor` (NEGATIVE): fibbinary covers at `m = t_j ≥ 2` need `n > t_(j+2) - t_j - 5`
  bits (the low-bit fraction of a fibbinary label is below `2/3`).
* `sep_floor` (NEGATIVE): any labels covering at `m = t_j ≥ 3` need
  `B ≥ 2^(t_(j+1) - t_j - 3)`.
* `fract_lt`, `no_eleven` (NEGATIVE for recurrence): for a FIXED fibbinary `F < 2^b`, `b ≥ 2`,
  and `t_j ≥ b + 1`, `fract (2^s F α) < 3/4` for all `s ≥ t_j`, so the binary digits of `F α`
  after position `t_j` never show `11` (`fract_of_eleven`: digits `s+1, s+2` both `1` force
  `fract (2^s x) ≥ 3/4`).
* `template`, `no_run` (NEGATIVE for recurrence, any word of ones): for `F < 2^b` and
  `t_j ≥ b + 1`, digit `n ∈ (t_(i0), t_(i0+1)]` of `F α` is bit `t_(i0+1) - n` of `F`
  (`decomp`), so the tail reads the bits of `F` then a zero gap; if `F` has no run of `w`
  ones (`NoRun`), neither has the tail after `t_j`.
* `recurs_iff` (both directions): the `k`-bit words recurring in `F α` are
  exactly the length-`k` factors of `0^k ++ bits_MSB(F) ++ 0^k` (`Factor`, via `bitZ`).
  `least_multiplier`: if `W` vanishes outside letters `[a, z]` and `W z = 1`, then `W` recurs
  in `core W a z · α` and every `F` with `W` recurring has `F ≥ core` (`core_le`; with `a`, `z`
  the first and last `1`, `core` is `W` stripped of leading and trailing zeros).
  `fib_recurs_iff`: some fibbinary `F` works iff `W` is `11`-free (`ElevenFree`).
* Kempner `K = Σ_j 2^-(2^j)` (`kt j = 2^j`): `fibCover_kempner` (`PhaseCoverAt (1/K)
  (8 (m+7)) m`, a LINEAR fibbinary budget), `cover_kempner` (`Cover K (2^(4 (m+7))) m`), floors
  `fib_floor_kempner` (`n > 3 · 2^j - 5` at `m = 2^j`) and `sep_floor_kempner`
  (`B ≥ 2^(2^j - 3)`), `no_eleven_kempner`, `no_run_kempner`, and `no_111_kempner`: after
  position `4` the digits of `K`, `3K`, `5K` never show `111` (templates `1`, `11`, `101`).
  `recurs_iff_kempner`, `least_multiplier_kempner`, `fib_recurs_iff_kempner`.
* `dictionary_bound`: if all `2^k - 1` nonzero `k`-words (`k ≥ 1`) recur in one `F α` with
  `F < 2^b`, then `2^k ≤ b + k` (`factor_offset`: a nonzero factor sits at one of `b + k - 1`
  offsets, and the offset determines the word).  De Bruijn multipliers attain it for
  `k = 2..5` (numerics only).

**Calibration (kernel), elementary.**  At `K`, every scale is covered by fibbinary labels with
a linear bit budget, yet no single fibbinary multiple `F K` has a recurring `11`: efficient
placement across the family does not force recurrence in any member.  The input is exact dyadic
structure, which `1/√2` does not have; nothing here is about `1/√2`, and no transcendence or
literature-priority claim is made.
-/

namespace NormalNumbers.SqrtTwoRoutes.DyadicLevels

open Finset

/-- Admissible level functions. -/
structure Levels (t : ℕ → ℕ) : Prop where
  pos : 1 ≤ t 0
  dbl : ∀ j, 2 * t j ≤ t (j + 1)

/-- The digits of a target, rounded up. -/
theorem digits (L : ℕ) (x : ℝ) : ∃ B : Finset ℕ, (∀ b ∈ B, b < L) ∧ ∃ q : ℤ,
    x ≤ q + (FourRun.pw B : ℝ) / 2 ^ L ∧ q + (FourRun.pw B : ℝ) / 2 ^ L ≤ x + 1 / 2 ^ L := by
  set a : ℤ := ⌈x * 2 ^ L⌉
  have hpos : (0 : ℤ) < 2 ^ L := by positivity
  set c : ℕ := (a % 2 ^ L).toNat
  have hc0 : (0 : ℤ) ≤ a % 2 ^ L := Int.emod_nonneg _ hpos.ne'
  have hcl : a % 2 ^ L < 2 ^ L := Int.emod_lt_of_pos _ hpos
  have hcc : ((c : ℤ)) = a % 2 ^ L := Int.toNat_of_nonneg hc0
  have hcL : c < 2 ^ L := by
    have : ((c : ℤ)) < 2 ^ L := hcc ▸ hcl
    exact_mod_cast this
  refine ⟨c.bitIndices.toFinset, fun b hb => ?_, a / 2 ^ L, ?_⟩
  · have : 2 ^ b ≤ FourRun.pw c.bitIndices.toFinset :=
      single_le_sum (f := fun p => 2 ^ p) (fun _ _ => Nat.zero_le _) hb
    rw [FourRun.pw_bits] at this
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt this hcL)
  rw [FourRun.pw_bits]
  have hdec : (a : ℝ) = 2 ^ L * ((a / 2 ^ L : ℤ) : ℝ) + c := by
    have := Int.emod_add_ediv_mul a (2 ^ L)
    have h' : ((a : ℤ) : ℝ) = ((a % 2 ^ L + a / 2 ^ L * 2 ^ L : ℤ) : ℝ) := by rw [this]
    rw [h']; push_cast; rw [← hcc]; push_cast; ring
  have h2L : (0 : ℝ) < 2 ^ L := by positivity
  have eq : ((a / 2 ^ L : ℤ) : ℝ) + (c : ℝ) / 2 ^ L = a / 2 ^ L := by
    rw [hdec]; field_simp
  rw [eq]
  constructor
  · rw [le_div_iff₀ h2L]; exact Int.le_ceil _
  · rw [div_le_iff₀ h2L, add_mul, div_mul_cancel₀ _ h2L.ne']
    exact (Int.ceil_lt_add_one _).le

/-- `n 2^-(G-1) ≤ 2^-L` once `2L + 1 ≤ G` and `n ≤ L`. -/
theorem err_small (L G n : ℕ) (hG : 2 * L + 1 ≤ G) (hn : n ≤ L) :
    (n : ℝ) / 2 ^ (G - 1) ≤ 1 / 2 ^ L := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : n * 2 ^ L < 2 ^ (G - 1) := by
    calc n * 2 ^ L ≤ L * 2 ^ L := Nat.mul_le_mul_right _ hn
      _ < 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ = 2 ^ (L + L) := (pow_add 2 L L).symm
      _ ≤ 2 ^ (G - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast h1.le

noncomputable def term (t : ℕ → ℕ) (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ t j

/-- The phase. -/
noncomputable def α (t : ℕ → ℕ) : ℝ := ∑' j, term t j

/-- Numerator of the `j`-th truncation. -/
def P (t : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range (j + 1), 2 ^ (t j - t i)

section

variable {t : ℕ → ℕ} (ht : Levels t)
include ht

theorem mono : Monotone t := monotone_nat_of_le_succ fun j => by have := ht.dbl j; omega

theorem one_le_t (j : ℕ) : 1 ≤ t j := le_trans ht.pos (mono ht (Nat.zero_le j))

theorem succ_ge (j : ℕ) : t j + 1 ≤ t (j + 1) := by
  have := ht.dbl j; have := one_le_t ht j; omega

theorem add_le (j : ℕ) : ∀ i, t j + i ≤ t (j + i)
  | 0 => by simp
  | i + 1 => by
    rw [show j + (i + 1) = j + i + 1 by ring]
    have := add_le j i; have := succ_ge ht (j + i); omega


/-- The level gaps `t (i+1) - t i` increase. -/
theorem gap_mono : Monotone fun i => t (i + 1) - t i := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h2 := ht.dbl (i + 1)
  have := mono ht (Nat.le_succ i)
  show t (i + 1) - t i ≤ t (i + 1 + 1) - t (i + 1)
  omega

theorem term_le (j : ℕ) : term t j ≤ (1 / 2 : ℝ) ^ j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := add_le ht 0 j; simp at this; omega)

theorem summable_term : Summable (term t) :=
  Summable.of_nonneg_of_le (fun j => by unfold term; positivity) (term_le ht)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem trunc_eq (j : ℕ) : ∑ i ∈ range (j + 1), term t i = (P t j : ℝ) / 2 ^ t j := by
  rw [P, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hij : t i ≤ t j := mono ht (by simp at hi; omega)
  unfold term
  push_cast
  rw [eq_div_iff (by positivity), pow_sub₀ (2 : ℝ) (by norm_num) hij, one_div_pow]
  field_simp

theorem tail_le (j : ℕ) : ∑' i, term t (i + (j + 1)) ≤ 2 * (1 / 2 : ℝ) ^ t (j + 1) := by
  have hg : Summable fun i : ℕ => (1 / 2 : ℝ) ^ t (j + 1) * (1 / 2 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hf : Summable fun i => term t (i + (j + 1)) :=
    (summable_nat_add_iff (j + 1)).mpr (summable_term ht)
  calc ∑' i, term t (i + (j + 1)) ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ t (j + 1) * (1 / 2 : ℝ) ^ i :=
        Summable.tsum_le_tsum (fun i => by
          unfold term; rw [← pow_add]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by have := add_le ht (j + 1) i; rw [add_comm i]; omega)) hf hg
    _ = 2 * (1 / 2 : ℝ) ^ t (j + 1) := by rw [tsum_mul_left, tsum_geometric_two]; ring

omit ht in
theorem tail_nonneg (j : ℕ) : 0 ≤ ∑' i, term t (i + (j + 1)) :=
  tsum_nonneg fun i => by unfold term; positivity

theorem α_split (j : ℕ) : α t = (P t j : ℝ) / 2 ^ t j + ∑' i, term t (i + (j + 1)) := by
  rw [α, ← Summable.sum_add_tsum_nat_add (j + 1) (summable_term ht), trunc_eq ht]

theorem P_succ (j : ℕ) : P t (j + 1) = 2 ^ (t (j + 1) - t j) * P t j + 1 := by
  have hj : t j ≤ t (j + 1) := mono ht (Nat.le_succ j)
  unfold P
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' : t i ≤ t j := mono ht (by simp at hi; omega)
  rw [← pow_add]; congr 1; omega

/-- **One bit.** -/
theorem bit_phase (i r : ℕ) (hr : r ≤ t (i + 1) - t i) : ∃ z : ℤ, ∃ e : ℝ, 0 ≤ e ∧
    e ≤ 1 / 2 ^ (t (i + 2) - t (i + 1) - 1) ∧
    (2 : ℝ) ^ (t (i + 1) - r) * α t = z + 1 / 2 ^ r + e := by
  have hi := succ_ge ht i
  have hG : t (i + 1) + 2 ≤ t (i + 2) := by
    have := ht.dbl (i + 1); have := ht.dbl i; have := one_le_t ht i
    show t (i + 1) + 2 ≤ t (i + 1 + 1); omega
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑' k, term t (k + (i + 1 + 1)) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact tail_nonneg (i + 1)
  have hσ1 : σ ≤ 2 * (1 / 2 : ℝ) ^ t (i + 1 + 1) := by rw [hσ]; exact tail_le ht (i + 1)
  set u := t (i + 1) - r
  set s := t (i + 1) - t i
  refine ⟨(2 ^ (s - r) * P t i : ℕ), 2 ^ u * σ, by positivity, ?_, ?_⟩
  · set G := t (i + 2) - t (i + 1)
    have hU : t (i + 1 + 1) = u + r + 1 + (G - 1) := by
      show t (i + 2) = _; omega
    rw [hU] at hσ1
    have e1 : (2 : ℝ) ^ u * (2 * (1 / 2 : ℝ) ^ (u + r + 1 + (G - 1))) =
        1 / 2 ^ (G - 1) * (1 / 2 ^ r) := by
      rw [one_div_pow, pow_add, pow_add, pow_add]; field_simp
    have h2r : 1 / (2 : ℝ) ^ r ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    calc (2 : ℝ) ^ u * σ ≤ 2 ^ u * (2 * (1 / 2 : ℝ) ^ (u + r + 1 + (G - 1))) := by gcongr
      _ = 1 / 2 ^ (G - 1) * (1 / 2 ^ r) := e1
      _ ≤ 1 / 2 ^ (G - 1) * 1 := by gcongr
      _ = 1 / 2 ^ (G - 1) := mul_one _
  · rw [α_split ht (i + 1), ← hσ, P_succ ht i]
    have ht' : t (i + 1) = u + r := by omega
    rw [ht', show u + r - t i = (s - r) + r by omega]
    push_cast
    rw [pow_add, pow_add]
    field_simp

/-- **A block of bits.** -/
theorem sum_phase (L j : ℕ) (f blk : ℕ → ℕ) (B : Finset ℕ)
    (hB : ∀ b ∈ B, b < L ∧ j ≤ blk b ∧ L ≤ t (blk b + 1) - t (blk b) ∧
      f b = t (blk b + 1) - (L - b)) :
    ∃ Z : ℤ, ∃ E : ℝ, 0 ≤ E ∧ E ≤ B.card / 2 ^ (t (j + 2) - t (j + 1) - 1) ∧
      (∑ b ∈ B, (2 : ℝ) ^ f b) * α t = Z + (FourRun.pw B : ℝ) / 2 ^ L + E := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, by simp, by simp [FourRun.pw]⟩
  | insert a s ha ih =>
    obtain ⟨Z, E, hE0, hE1, hE⟩ := ih fun b hb => hB b (mem_insert_of_mem hb)
    obtain ⟨haL, hja, hgap, hfa⟩ := hB a (mem_insert_self a s)
    obtain ⟨z, e, he0, he1, he⟩ := bit_phase ht (blk a) (L - a) (by omega)
    have hmono : t (j + 1 + 1) - t (j + 1) ≤ t (blk a + 1 + 1) - t (blk a + 1) :=
      gap_mono ht (Nat.succ_le_succ hja)
    have he2 : e ≤ 1 / 2 ^ (t (j + 2) - t (j + 1) - 1) := by
      refine le_trans he1 (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) ?_))
      show t (blk a + 1 + 1) - t (blk a + 1) - 1 ≥ t (j + 1 + 1) - t (j + 1) - 1
      omega
    refine ⟨z + Z, e + E, by positivity, ?_, ?_⟩
    · rw [card_insert_of_notMem ha]; push_cast; rw [add_div, add_comm (e : ℝ), one_div] at *
      linarith
    · rw [sum_insert ha, add_mul, hfa, he, hE]
      have hpw : (FourRun.pw (insert a s) : ℝ) = 2 ^ a + FourRun.pw s := by
        unfold FourRun.pw; rw [sum_insert ha]; push_cast; ring
      rw [hpw]
      have h1 : 1 / (2 : ℝ) ^ (L - a) = 2 ^ a / 2 ^ L := by
        rw [show L = (L - a) + a by omega, pow_add]; field_simp
        rw [show (L - a) + a - a = L - a by omega]
      rw [h1]; push_cast; ring

/-- **Unrestricted cover from two gaps.** -/
theorem cover_of_gaps (m j : ℕ) (h1 : m + 6 ≤ t (j + 1) - t j)
    (h2 : 2 * (m + 6) + 2 ≤ t (j + 2) - t (j + 1)) :
    CoverNecessary.Cover (α t) (2 ^ t (j + 1)) m := by
  classical
  intro y
  set L := m + 6
  set T := t (j + 1)
  obtain ⟨B, hBL, q, hq1, hq2⟩ := digits L y
  set f : ℕ → ℕ := fun b => T - (L - b)
  obtain ⟨Z, E, hE0, hE1, hE⟩ := sum_phase ht L j f (fun _ => j) B fun b hb =>
    ⟨hBL b hb, le_rfl, h1, rfl⟩
  have hinj : ∀ b ∈ B, ∀ b' ∈ B, f b = f b' → b = b' := fun b hb b' hb' h => by
    have := hBL b hb; have := hBL b' hb'; simp only [f] at h; omega
  have hFe : (FourRun.pw (B.image f) : ℝ) = ∑ b ∈ B, (2 : ℝ) ^ f b := by
    rw [FourRun.pw, sum_image hinj]; push_cast; rfl
  refine ⟨FourRun.pw (B.image f), FourRun.pw_lt fun p hp => ?_, q - Z, ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    have := hBL b hb; simp only [f]; omega
  · rw [hFe, hE]; push_cast; linarith
  · have hcard : B.card ≤ L := by
      simpa using card_le_card (show B ⊆ range L from fun b hb => mem_range.mpr (hBL b hb))
    have hs := err_small L (t (j + 2) - t (j + 1)) B.card (by omega) hcard
    have h2' : (1 : ℝ) / 2 ^ (m + 5) = 1 / 2 ^ L + 1 / 2 ^ L := by
      rw [show L = m + 5 + 1 by omega, pow_succ]; ring
    rw [hFe, hE, h2']; push_cast; linarith

/-- **Fibbinary cover from two gaps.** -/
theorem fibCover_of_gaps (m j : ℕ) (h1 : m + 6 ≤ t (j + 1) - t j)
    (h2 : 2 * (m + 6) + 2 ≤ t (j + 2) - t (j + 1)) :
    FourRun.PhaseCoverAt (1 / α t) (t (j + 2)) m := by
  classical
  intro y
  set L := m + 6
  set T := t (j + 1)
  set U := t (j + 2)
  obtain ⟨B, hBL, q, hq1, hq2⟩ := digits L y
  set blk : ℕ → ℕ := fun b => if (L - b) % 2 = 1 then j else j + 1
  set f : ℕ → ℕ := fun b => if (L - b) % 2 = 1 then T - (L - b) else U - (L - b)
  have hTU : t (j + 1) - t j ≤ t (j + 1 + 1) - t (j + 1) := gap_mono ht (Nat.le_succ j)
  obtain ⟨Z, E, hE0, hE1, hE⟩ := sum_phase ht L j f blk B fun b hb => by
    refine ⟨hBL b hb, ?_, ?_, ?_⟩ <;> simp only [blk, f] <;> split_ifs <;> first
      | omega | rfl
  have hLT : L ≤ T := by omega
  have hTU2 : T + 2 * L + 2 ≤ U := by omega
  have hinj : ∀ b ∈ B, ∀ b' ∈ B, f b = f b' → b = b' := fun b hb b' hb' h => by
    have := hBL b hb; have := hBL b' hb'; simp only [f] at h; split_ifs at h <;> omega
  have hFe : (FourRun.pw (B.image f) : ℝ) = ∑ b ∈ B, (2 : ℝ) ^ f b := by
    rw [FourRun.pw, sum_image hinj]; push_cast; rfl
  have hsep : FourRun.Sep (B.image f) := by
    intro p hp hp1
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    obtain ⟨b', hb', h⟩ := mem_image.mp hp1
    have := hBL b hb; have := hBL b' hb'
    simp only [f] at h; split_ifs at h <;> omega
  refine ⟨FourRun.pw (B.image f), FourRun.pw_lt fun p hp => ?_, FourRun.fib_pw hsep, q - Z, ?_,
    ?_⟩
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    have := hBL b hb; simp only [f]; split_ifs <;> omega
  · rw [div_div_eq_mul_div, div_one, hFe, hE]; push_cast; linarith
  · have hcard : B.card ≤ L := by
      simpa using card_le_card (show B ⊆ range L from fun b hb => mem_range.mpr (hBL b hb))
    have hs := err_small L (t (j + 2) - t (j + 1)) B.card (by omega) hcard
    have h2' : (1 : ℝ) / 2 ^ (m + 5) = 1 / 2 ^ L + 1 / 2 ^ L := by
      rw [show L = m + 5 + 1 by omega, pow_succ]; ring
    rw [div_div_eq_mul_div, div_one, hFe, hE, h2']; push_cast; linarith

/-- **Choosing the level**: the first `j` with `t_(j+1) ≥ 2 (m+7)` has both gaps. -/
theorem level (m : ℕ) : ∃ j, m + 6 ≤ t (j + 1) - t j ∧
    2 * (m + 6) + 2 ≤ t (j + 2) - t (j + 1) ∧ 2 * (m + 7) ≤ t (j + 1) ∧
    (j = 0 ∨ t j < 2 * (m + 7)) := by
  classical
  have hex : ∃ j, 2 * (m + 7) ≤ t (j + 1) :=
    ⟨2 * m + 13, by
      have := add_le ht 0 (2 * m + 14); rw [zero_add] at this
      rw [show 2 * m + 13 + 1 = 2 * m + 14 by ring]; omega⟩
  set j := Nat.find hex
  have hj : 2 * (m + 7) ≤ t (j + 1) := Nat.find_spec hex
  have hp : j = 0 ∨ t j < 2 * (m + 7) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · exact Or.inl h0
    · obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := Nat.find_min hex (show j' < j by omega)
      right; rw [hj']; omega
  clear_value j
  have hd := ht.dbl j
  have hd' : 2 * t (j + 1) ≤ t (j + 2) := ht.dbl (j + 1)
  refine ⟨j, by omega, by omega, hj, hp⟩

/-- The scaled phase. -/
theorem scaled (j F : ℕ) : ∃ z : ℤ, (2 : ℝ) ^ t j * (F * α t) =
    z + ((F % 2 ^ (t (j + 1) - t j) : ℕ) : ℝ) / 2 ^ (t (j + 1) - t j) +
      2 ^ t j * F * ∑' i, term t (i + (j + 1 + 1)) := by
  set s := t (j + 1) - t j with hsdef
  have hs : t (j + 1) = t j + s := by have := succ_ge ht j; omega
  obtain ⟨q, hq⟩ : ∃ q, q = F / 2 ^ s := ⟨_, rfl⟩
  refine ⟨(F * P t j + q : ℕ), ?_⟩
  rw [α_split ht (j + 1), P_succ ht j, ← hsdef, hs]
  have hF : (F : ℝ) = 2 ^ s * (q : ℝ) + ((F % 2 ^ s : ℕ) : ℝ) := by
    rw [hq]; exact_mod_cast (Nat.div_add_mod F (2 ^ s)).symm
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have h2t : (0 : ℝ) < 2 ^ t j := by positivity
  have e2 : (F : ℝ) / 2 ^ s = (q : ℝ) + ((F % 2 ^ s : ℕ) : ℝ) / 2 ^ s := by
    conv_lhs => rw [hF]
    field_simp
  have e : (2 : ℝ) ^ t j * (F * ((2 ^ s * P t j + 1) / (2 ^ t j * 2 ^ s))) =
      F * P t j + (q : ℝ) + ((F % 2 ^ s : ℕ) : ℝ) / 2 ^ s := by
    rw [add_assoc, ← e2]; field_simp
  push_cast
  rw [pow_add]
  linear_combination e

/-- **Fibbinary floor along `m = t_j`.** -/
theorem fib_floor (j n : ℕ) (h2 : 2 ≤ t j) (h : FourRun.PhaseCoverAt (1 / α t) n (t j)) :
    t (j + 2) - t j - 5 < n := by
  by_contra hn
  push Not at hn
  set T := t j
  obtain ⟨F, hF, hFf, k, h1, h2⟩ := h (3 / 2 ^ (T + 2))
  rw [div_div_eq_mul_div, div_one] at h1 h2
  have hFlt : F < 2 ^ (t (j + 2) - T - 5) :=
    lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) hn)
  obtain ⟨z, hz⟩ := scaled ht j F
  set s := t (j + 1) - t j
  set r := F % 2 ^ s
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ∑' i, term t (i + (j + 1 + 1)) := ⟨_, rfl⟩
  rw [← hτ] at hz
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact tail_nonneg (j + 1)
  have hτ1 : τ ≤ 2 * (1 / 2 : ℝ) ^ t (j + 2) := by rw [hτ]; exact tail_le ht (j + 1)
  have hr : 3 * r < 2 ^ (s + 1) :=
    FibCover.fib_lt s r (RoughProduct.fib_mod_two_pow F s hFf) (Nat.mod_lt _ (by positivity))
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hrr : (r : ℝ) / 2 ^ s < 2 / 3 := by
    rw [div_lt_iff₀ h2s]
    have : (3 * r : ℝ) < 2 ^ s * 2 := by rw [← pow_succ]; exact_mod_cast hr
    linarith
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / 2 ^ s := by positivity
  have hsmall : (2 : ℝ) ^ T * F * τ < 1 / 16 := by
    have hsplit : t (j + 2) = (t (j + 2) - T - 5) + T + 5 := by
      have := ht.dbl j; have : 2 * t (j + 1) ≤ t (j + 2) := ht.dbl (j + 1); omega
    have hFr : (F : ℝ) < 2 ^ (t (j + 2) - T - 5) := by exact_mod_cast hFlt
    have e : (1 / 2 : ℝ) ^ t (j + 2) = 1 / (2 ^ (t (j + 2) - T - 5) * 2 ^ T * 2 ^ 5) := by
      rw [one_div_pow]; congr 1; conv_lhs => rw [hsplit]
      rw [pow_add, pow_add]
    rw [e] at hτ1
    have hA : (0 : ℝ) < 2 ^ (t (j + 2) - T - 5) := by positivity
    have hB : (0 : ℝ) < 2 ^ T := by positivity
    calc (2 : ℝ) ^ T * F * τ
        ≤ 2 ^ T * F * (2 * (1 / (2 ^ (t (j + 2) - T - 5) * 2 ^ T * 2 ^ 5))) := by gcongr
      _ = (F / 2 ^ (t (j + 2) - T - 5)) / 16 := by field_simp; norm_num
      _ < 1 / 16 := by
          have : (F : ℝ) / 2 ^ (t (j + 2) - T - 5) < 1 := (div_lt_one hA).mpr hFr
          linarith
  have hsm0 : (0 : ℝ) ≤ 2 ^ T * F * τ := by positivity
  have hT : (0 : ℝ) < 2 ^ T := by positivity
  have hw1 : 3 / 4 ≤ (2 : ℝ) ^ T * (F * α t + k) := by
    have : (2 : ℝ) ^ T * (3 / 2 ^ (T + 2)) = 3 / 4 := by rw [pow_add]; field_simp; norm_num
    nlinarith
  have hw2 : (2 : ℝ) ^ T * (F * α t + k) ≤ 3 / 4 + 1 / 32 := by
    have : (2 : ℝ) ^ T * (3 / 2 ^ (T + 2) + 1 / 2 ^ (T + 5)) = 3 / 4 + 1 / 32 := by
      rw [pow_add, pow_add]; field_simp; norm_num
    nlinarith
  have hsum : (2 : ℝ) ^ T * (F * α t + k) =
      ((z + 2 ^ T * k : ℤ) : ℝ) + (r / 2 ^ s + 2 ^ T * F * τ) := by
    rw [mul_add, hz]; push_cast; ring
  rw [hsum] at hw1 hw2
  set N0 : ℤ := z + 2 ^ T * k
  rcases lt_trichotomy N0 0 with hn0 | hn0 | hn0
  · have : (N0 : ℝ) ≤ -1 := by exact_mod_cast (show N0 ≤ -1 by omega)
    linarith
  · rw [hn0] at hw1; push_cast at hw1; linarith
  · have : (1 : ℝ) ≤ N0 := by exact_mod_cast (show 1 ≤ N0 by omega)
    linarith

/-- **Separation floor, any labels**: covering at `m = t_j` needs `B ≥ 2^(t_(j+1) - t_j - 3)`. -/
theorem sep_floor (j B : ℕ) (h3 : 3 ≤ t j) (hC : CoverNecessary.Cover (α t) B (t j)) :
    2 ^ (t (j + 1) - t j - 3) ≤ B := by
  have hs := CoverNecessary.separation hC (2 ^ t j) le_rfl
    (Nat.pow_lt_pow_right (by norm_num) (by omega)) (P t j)
  have hval : ((2 ^ t j : ℕ) : ℝ) * α t - (P t j : ℤ) =
      2 ^ t j * ∑' i, term t (i + (j + 1)) := by
    rw [α_split ht j]; push_cast; field_simp; ring
  rw [hval, abs_of_nonneg (mul_nonneg (by positivity) (tail_nonneg j))] at hs
  have h1 := tail_le ht j
  have hB : (0 : ℝ) < B := by
    obtain ⟨F, hF, -⟩ := hC 0
    exact_mod_cast (show 0 < B by omega)
  set U := t (j + 1)
  have key : (2 : ℝ) ^ U ≤ 2 ^ (t j + 3) * B := by
    rw [one_div_pow] at h1
    have hT : (0 : ℝ) < 2 ^ U := by positivity
    have h2 : 1 / (4 * (B : ℝ)) ≤ 2 ^ t j * (2 * (1 / 2 ^ U)) :=
      hs.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [div_le_iff₀ (by positivity)] at h2
    rw [pow_add]
    have : (2 : ℝ) ^ t j * (2 * (1 / 2 ^ U)) * (4 * B) * 2 ^ U = 2 ^ t j * 2 ^ 3 * B := by
      field_simp; ring
    nlinarith
  have hsplit : U = (U - t j - 3) + (t j + 3) := by
    have := ht.dbl j; omega
  rw [hsplit, pow_add] at key
  have hpos : (0 : ℝ) < 2 ^ (t j + 3) := by positivity
  have : (2 : ℝ) ^ (U - t j - 3) ≤ B := by nlinarith
  exact_mod_cast this

end

/-! ## No `11` in the tail of a fixed fibbinary multiple -/

/-- The `n`-th binary digit of `x`. -/
noncomputable def digit (x : ℝ) (n : ℕ) : ℤ := ⌊(2 : ℝ) ^ n * x⌋ % 2

/-- Digits `s+1`, `s+2` both `1` force `fract (2^s x) ≥ 3/4`. -/
theorem fract_of_eleven (x : ℝ) (s : ℕ) (h : digit x (s + 1) = 1 ∧ digit x (s + 2) = 1) :
    3 / 4 ≤ Int.fract ((2 : ℝ) ^ s * x) := by
  set N := ⌊(2 : ℝ) ^ s * x⌋
  set y := Int.fract ((2 : ℝ) ^ s * x)
  have hy0 : 0 ≤ y := Int.fract_nonneg _
  have hy1 : y < 1 := Int.fract_lt_one _
  have hx : (2 : ℝ) ^ s * x = N + y := (Int.floor_add_fract _).symm
  have e1 : (2 : ℝ) ^ (s + 1) * x = ((2 * N : ℤ) : ℝ) + 2 * y := by
    rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc, hx]; push_cast; ring
  have e2 : (2 : ℝ) ^ (s + 2) * x = ((4 * N : ℤ) : ℝ) + 4 * y := by
    rw [pow_add, mul_comm _ ((2 : ℝ) ^ 2), mul_assoc, hx]; push_cast; ring
  obtain ⟨h1, h2⟩ := h
  unfold digit at h1 h2
  rw [e1, Int.floor_intCast_add] at h1
  rw [e2, Int.floor_intCast_add] at h2
  set a := ⌊2 * y⌋
  set c := ⌊4 * y⌋
  have ha0 : 0 ≤ a := Int.floor_nonneg.mpr (by linarith)
  have ha1 : a < 2 := Int.floor_lt.mpr (by push_cast; linarith)
  have ha : a = 1 := by omega
  have hy2 : (1 : ℝ) ≤ 2 * y := by
    have := Int.floor_le (2 * y); rw [← show a = ⌊2 * y⌋ from rfl, ha] at this
    exact_mod_cast this
  have hc2 : 2 ≤ c := Int.le_floor.mpr (by push_cast; linarith)
  have hc4 : c < 4 := Int.floor_lt.mpr (by push_cast; linarith)
  have hc : c = 3 := by omega
  have := Int.floor_le (4 * y); rw [← show c = ⌊4 * y⌋ from rfl, hc] at this
  push_cast at this
  linarith

section

variable {t : ℕ → ℕ} (ht : Levels t)
include ht

/-- **Fibbinary tails stay below `3/4`.**  For fibbinary `F < 2^b`, `b ≥ 2`, and every
`s ≥ t_j ≥ b + 1`: `fract (2^s F α) < 3/4`. -/
theorem fract_lt (F b j : ℕ) (hb : 2 ≤ b) (hF : F < 2 ^ b) (hFf : FibWitness.Fib F)
    (hj : b + 1 ≤ t j) (s : ℕ) (hs : t j ≤ s) : Int.fract ((2 : ℝ) ^ s * (F * α t)) < 3 / 4 := by
  classical
  -- `i0` = last level `≤ s`; it is at least `j`
  have hex : ∃ i, s < t (i + 1) :=
    ⟨s, by have := add_le ht 0 (s + 1); rw [zero_add] at this; omega⟩
  set i0 := Nat.find hex
  have hi0 : s < t (i0 + 1) := Nat.find_spec hex
  have hji : j ≤ i0 := by
    by_contra hlt
    push Not at hlt
    have := mono ht (show i0 + 1 ≤ j by omega)
    omega
  have hle : t i0 ≤ s := by
    rcases Nat.eq_zero_or_pos i0 with h0 | hpos
    · have := mono ht (show i0 ≤ j by omega); omega
    · obtain ⟨i1, hi1⟩ : ∃ i1, i0 = i1 + 1 := ⟨i0 - 1, by omega⟩
      have := Nat.find_min hex (show i1 < i0 by omega)
      rw [hi1]; omega
  -- decomposition
  set r := t (i0 + 1) - s
  have hr1 : 1 ≤ r := by omega
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑' k, term t (k + (i0 + 1 + 1)) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact tail_nonneg (i0 + 1)
  have hσ1 : σ ≤ 2 * (1 / 2 : ℝ) ^ t (i0 + 1 + 1) := by rw [hσ]; exact tail_le ht (i0 + 1)
  set g := t (i0 + 1) - t i0
  have hg : s - t i0 + r = g := by omega
  obtain ⟨q, hq⟩ : ∃ q, q = F / 2 ^ r := ⟨_, rfl⟩
  set w := F % 2 ^ r
  have hdec : (2 : ℝ) ^ s * (F * α t) =
      ((F * 2 ^ (s - t i0) * P t i0 + q : ℕ) : ℝ) + ((w : ℝ) / 2 ^ r + 2 ^ s * F * σ) := by
    have hF' : (F : ℝ) = 2 ^ r * q + w := by
      rw [hq]; exact_mod_cast (Nat.div_add_mod F (2 ^ r)).symm
    obtain ⟨a, ha⟩ : ∃ a, a = t i0 := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = s - a := ⟨_, rfl⟩
    have e1 : t (i0 + 1) - t i0 = d + r := by omega
    have e2 : t (i0 + 1) = a + d + r := by omega
    have e3 : s = a + d := by omega
    rw [α_split ht (i0 + 1), ← hσ, P_succ ht i0, e1, e2, ← ha, show s - a = d by omega, e3]
    push_cast
    rw [hF']
    field_simp
    ring
  -- the fibbinary fraction
  have hw : 3 * w < 2 ^ (r + 1) :=
    FibCover.fib_lt r w (RoughProduct.fib_mod_two_pow F r hFf) (Nat.mod_lt _ (by positivity))
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hww : (w : ℝ) / 2 ^ r < 2 / 3 := by
    rw [div_lt_iff₀ h2r]
    have : (3 * w : ℝ) < 2 ^ r * 2 := by rw [← pow_succ]; exact_mod_cast hw
    linarith
  have hw0 : (0 : ℝ) ≤ (w : ℝ) / 2 ^ r := by positivity
  -- the tail
  have hti : 2 * b + 2 ≤ t (i0 + 1) := by
    have := ht.dbl j; have := mono ht (show j + 1 ≤ i0 + 1 by omega); omega
  have hgap : s + b + 5 ≤ t (i0 + 1 + 1) := by have := ht.dbl (i0 + 1); omega
  have hsmall : (2 : ℝ) ^ s * F * σ < 1 / 16 := by
    set V := t (i0 + 1 + 1)
    have hsplit : V = (V - s - b - 5) + s + b + 5 := by omega
    have hFr : (F : ℝ) < 2 ^ b := by exact_mod_cast hF
    rw [one_div_pow, hsplit, pow_add, pow_add, pow_add] at hσ1
    have hA : (1 : ℝ) ≤ 2 ^ (V - s - b - 5) := one_le_pow₀ (by norm_num)
    have hB : (0 : ℝ) < 2 ^ s := by positivity
    have hC : (0 : ℝ) < 2 ^ b := by positivity
    calc (2 : ℝ) ^ s * F * σ
        ≤ 2 ^ s * F * (2 * (1 / (2 ^ (V - s - b - 5) * 2 ^ s * 2 ^ b * 2 ^ 5))) := by
          gcongr
      _ = (F / 2 ^ b) / (16 * 2 ^ (V - s - b - 5)) := by field_simp; norm_num
      _ ≤ (F / 2 ^ b) / 16 := by
          gcongr
          linarith
      _ < 1 / 16 := by
          have : (F : ℝ) / 2 ^ b < 1 := (div_lt_one hC).mpr hFr
          linarith
  have hsm0 : (0 : ℝ) ≤ 2 ^ s * F * σ := by positivity
  rw [hdec, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by positivity, by linarith⟩]
  linarith

/-- **No `11` after digit `t_j`.**  For fibbinary `F < 2^b`, `b ≥ 2`, `t_j ≥ b + 1`, the
binary expansion of `F α` has no two adjacent `1`s at positions `n, n+1` with `n > t_j`. -/
theorem no_eleven (F b j : ℕ) (hb : 2 ≤ b) (hF : F < 2 ^ b) (hFf : FibWitness.Fib F)
    (hj : b + 1 ≤ t j) (n : ℕ) (hn : t j + 1 ≤ n) :
    ¬ (digit (F * α t) n = 1 ∧ digit (F * α t) (n + 1) = 1) := by
  intro h
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  have := fract_of_eleven (F * α t) s h
  have := fract_lt ht F b j hb hF hFf hj s (by omega)
  linarith

end

/-! ## The digit template: tails read the bits of `F` -/

/-- No run of `w` ones in the binary expansion of `F`. -/
def NoRun (F w : ℕ) : Prop := ∀ p, ∃ k < w, F.testBit (p + k) = false

theorem noRun_two_of_fib {F : ℕ} (h : FibWitness.Fib F) : NoRun F 2 := by
  intro p
  by_cases hp : F.testBit p = true
  · exact ⟨1, by norm_num, (FibCover.fib_iff F).mp h p hp⟩
  · exact ⟨0, by norm_num, by simpa using hp⟩

section

variable {t : ℕ → ℕ} (ht : Levels t)
include ht

/-- The phase decomposition at `t_(i0) ≤ s ≤ t_(i0+1)`. -/
theorem decomp (F i0 s : ℕ) (h1 : t i0 ≤ s) (h2 : s ≤ t (i0 + 1)) :
    (2 : ℝ) ^ s * (F * α t) = ((F * 2 ^ (s - t i0) * P t i0 + F / 2 ^ (t (i0 + 1) - s) : ℕ) : ℝ)
      + (((F % 2 ^ (t (i0 + 1) - s) : ℕ) : ℝ) / 2 ^ (t (i0 + 1) - s) +
        2 ^ s * F * ∑' k, term t (k + (i0 + 1 + 1))) := by
  set r := t (i0 + 1) - s
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑' k, term t (k + (i0 + 1 + 1)) := ⟨_, rfl⟩
  rw [← hσ]
  obtain ⟨q, hq⟩ : ∃ q, q = F / 2 ^ r := ⟨_, rfl⟩
  rw [← hq]
  set w := F % 2 ^ r
  have hF' : (F : ℝ) = 2 ^ r * q + w := by
    rw [hq]; exact_mod_cast (Nat.div_add_mod F (2 ^ r)).symm
  obtain ⟨a, ha⟩ : ∃ a, a = t i0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = s - a := ⟨_, rfl⟩
  have e1 : t (i0 + 1) - t i0 = d + r := by omega
  have e2 : t (i0 + 1) = a + d + r := by omega
  have e3 : s = a + d := by omega
  rw [α_split ht (i0 + 1), ← hσ, P_succ ht i0, e1, e2, ← ha, show s - a = d by omega, e3]
  push_cast
  rw [hF']
  field_simp
  ring

/-- **Digit template.**  For `F < 2^b`, `t_j ≥ b + 1`, `j ≤ i0` and `t_(i0) < n ≤ t_(i0+1)`,
digit `n` of `F α` is bit `t_(i0+1) - n` of `F`. -/
theorem template (F b j i0 n : ℕ) (hF : F < 2 ^ b) (hj : b + 1 ≤ t j) (hji : j ≤ i0)
    (hlo : t i0 < n) (hhi : n ≤ t (i0 + 1)) :
    digit (F * α t) n = ((F / 2 ^ (t (i0 + 1) - n) % 2 : ℕ) : ℤ) := by
  have hd := decomp ht F i0 n hlo.le hhi
  set r := t (i0 + 1) - n
  set A := F * 2 ^ (n - t i0) * P t i0
  set q := F / 2 ^ r
  set w := F % 2 ^ r
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑' k, term t (k + (i0 + 1 + 1)) := ⟨_, rfl⟩
  rw [← hσ] at hd
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact tail_nonneg (i0 + 1)
  have hσ1 : σ ≤ 2 * (1 / 2 : ℝ) ^ t (i0 + 1 + 1) := by rw [hσ]; exact tail_le ht (i0 + 1)
  have hA : A % 2 = 0 := by
    have : 2 ^ (n - t i0) = 2 * 2 ^ (n - t i0 - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [show A = 2 * (F * 2 ^ (n - t i0 - 1) * P t i0) by simp only [A, this]; ring]
    simp
  -- the remainder is in `[0, 1)`
  have hti : 2 * b + 2 ≤ t (i0 + 1) := by
    have := ht.dbl j; have := mono ht (show j + 1 ≤ i0 + 1 by omega); omega
  have hV : t (i0 + 1) + b + 1 ≤ t (i0 + 1 + 1) := by have := ht.dbl (i0 + 1); omega
  set V := t (i0 + 1 + 1)
  obtain ⟨c, hc⟩ : ∃ c, V = c + n + r + b + 1 := ⟨V - t (i0 + 1) - b - 1, by omega⟩
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hE : (2 : ℝ) ^ n * F * σ < 1 / 2 ^ r := by
    rw [one_div_pow, hc, pow_add, pow_add, pow_add, pow_add] at hσ1
    have hFr : (F : ℝ) < 2 ^ b := by exact_mod_cast hF
    have hc1 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    calc (2 : ℝ) ^ n * F * σ ≤ 2 ^ n * F * (2 * (1 / (2 ^ c * 2 ^ n * 2 ^ r * 2 ^ b * 2 ^ 1))) := by
          gcongr
      _ = (F / 2 ^ b) / (2 ^ c * 2 ^ r) := by field_simp
      _ < 1 / (2 ^ c * 2 ^ r) := by
          gcongr
          exact (div_lt_one (by positivity)).mpr hFr
      _ ≤ 1 / 2 ^ r := by
          gcongr
          nlinarith
  have hw1 : (w : ℝ) + 1 ≤ 2 ^ r := by
    have : w + 1 ≤ 2 ^ r := Nat.mod_lt _ (by positivity)
    exact_mod_cast this
  have hR0 : (0 : ℝ) ≤ (w : ℝ) / 2 ^ r + 2 ^ n * F * σ := by positivity
  have hR1 : (w : ℝ) / 2 ^ r + 2 ^ n * F * σ < 1 := by
    have : (w : ℝ) / 2 ^ r + 1 / 2 ^ r ≤ 1 := by
      rw [← add_div, div_le_one h2r]; exact hw1
    linarith
  have hfl : ⌊(2 : ℝ) ^ n * (F * α t)⌋ = ((A + q : ℕ) : ℤ) := by
    rw [hd, Int.floor_eq_iff]; push_cast; constructor <;> linarith
  unfold digit
  rw [hfl]
  omega

/-- **No run of `w` ones after `t_j`**: if `F < 2^b` has no run of `w` ones and `t_j ≥ b + 1`,
then neither do the binary digits of `F α` after position `t_j`. -/
theorem no_run (F b j w : ℕ) (hF : F < 2 ^ b) (hj : b + 1 ≤ t j) (hw : NoRun F w) (n : ℕ)
    (hn : t j < n) : ¬ ∀ k < w, digit (F * α t) (n + k) = 1 := by
  classical
  intro hall
  have hex : ∃ i, n ≤ t (i + 1) :=
    ⟨n, by have := add_le ht 0 (n + 1); rw [zero_add] at this; omega⟩
  set i0 := Nat.find hex
  have hhi : n ≤ t (i0 + 1) := Nat.find_spec hex
  have hji : j ≤ i0 := by
    by_contra hlt
    push Not at hlt
    have := mono ht (show i0 + 1 ≤ j by omega)
    omega
  have hlo : t i0 < n := by
    rcases Nat.eq_zero_or_pos i0 with h0 | hpos
    · have := mono ht (show i0 ≤ j by omega); omega
    · obtain ⟨i1, hi1⟩ : ∃ i1, i0 = i1 + 1 := ⟨i0 - 1, by omega⟩
      have := Nat.find_min hex (show i1 < i0 by omega)
      rw [hi1]; omega
  clear_value i0
  by_cases hcase : t (i0 + 1) + 1 < n + w
  · -- the window reaches the zero gap after block `i0 + 1`
    set k := t (i0 + 1) + 1 - n
    have hk := hall k (by omega)
    have hn' : n + k = t (i0 + 1) + 1 := by omega
    rw [hn'] at hk
    have hti : 2 * b + 2 ≤ t (i0 + 1) := by
      have := ht.dbl j; have := mono ht (show j + 1 ≤ i0 + 1 by omega); omega
    have hV : t (i0 + 1) + b + 1 ≤ t (i0 + 1 + 1) := by have := ht.dbl (i0 + 1); omega
    rw [template ht F b j (i0 + 1) _ hF hj (by omega) (by omega) (by omega)] at hk
    have hz : F / 2 ^ (t (i0 + 1 + 1) - (t (i0 + 1) + 1)) = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hz] at hk
    simp at hk
  · -- the window stays inside block `i0`
    push Not at hcase
    obtain ⟨k', hk', hbit⟩ := hw (t (i0 + 1) - n - (w - 1))
    have hk := hall (w - 1 - k') (by omega)
    rw [template ht F b j i0 _ hF hj hji (by omega) (by omega)] at hk
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
    have e : t (i0 + 1) - (n + (w - 1 - k')) = t (i0 + 1) - n - (w - 1) + k' := by omega
    rw [e] at hk
    have : F / 2 ^ (t (i0 + 1) - n - (w - 1) + k') % 2 = 1 := by exact_mod_cast hk
    simp [this] at hbit

end

/-! ## Recurring words: exactly the padded factors of `F` -/

/-- Bit `e` of `F`, zero at negative positions. -/
def bitZ (F : ℕ) (e : ℤ) : Bool := if 0 ≤ e then F.testBit e.toNat else false

/-- The `k`-bit word `W` (read left to right) sits at digits `n, …, n+k-1` of `x`. -/
def Occurs (x : ℝ) (W : ℕ → Bool) (k n : ℕ) : Prop :=
  ∀ ℓ < k, digit x (n + ℓ) = if W ℓ then 1 else 0

/-- `W` occurs at arbitrarily late positions. -/
def Recurs (x : ℝ) (W : ℕ → Bool) (k : ℕ) : Prop := ∀ N, ∃ n ≥ N, Occurs x W k n

/-- `W` is a length-`k` factor of `0^k ++ bits_MSB(F) ++ 0^k` (bit `e - ℓ` under letter `ℓ`;
an offset outside the padded range reads only zeros, which is also such a factor). -/
def Factor (F : ℕ) (W : ℕ → Bool) (k : ℕ) : Prop := ∃ e : ℤ, ∀ ℓ < k, W ℓ = bitZ F (e - ℓ)

theorem bitZ_false_of_le {F b : ℕ} (hF : F < 2 ^ b) {e : ℤ} (he : (b : ℤ) ≤ e) :
    bitZ F e = false := by
  unfold bitZ
  rw [if_pos (by omega)]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem digit_eq_of_div (x : ℝ) (n F m : ℕ) (h : digit x n = ((F / 2 ^ m % 2 : ℕ) : ℤ)) :
    digit x n = if F.testBit m then 1 else 0 := by
  rw [h, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (F / 2 ^ m) with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

section

variable {t : ℕ → ℕ} (ht : Levels t)
include ht

/-- Digits inside block `i0 + 1`: bit `t_(i0+1) - n` of `F`. -/
theorem digit_block (F b j i0 n : ℕ) (hF : F < 2 ^ b) (hj : b + 1 ≤ t j) (hji : j ≤ i0)
    (hlo : t i0 < n) (hhi : n ≤ t (i0 + 1)) :
    digit (F * α t) n = if F.testBit (t (i0 + 1) - n) then 1 else 0 :=
  digit_eq_of_div _ _ _ _ (template ht F b j i0 n hF hj hji hlo hhi)

/-- Digits in the zero gap after block `i0 + 1`. -/
theorem digit_gap (F b j i0 n : ℕ) (hF : F < 2 ^ b) (hj : b + 1 ≤ t j) (hji : j ≤ i0)
    (hlo : t (i0 + 1) < n) (hhi : n + b ≤ t (i0 + 1 + 1)) : digit (F * α t) n = 0 := by
  rw [template ht F b j (i0 + 1) n hF hj (by omega) hlo (by omega),
    Nat.div_eq_of_lt (lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  simp

theorem exists_level (X : ℕ) : ∃ j, X ≤ t j :=
  ⟨X, by have := add_le ht 0 X; rw [zero_add] at this; omega⟩

/-- **Padded factors recur.** -/
theorem recurs_of_factor (F k : ℕ) (W : ℕ → Bool) (hW : Factor F W k) :
    Recurs (F * α t) W k := by
  obtain ⟨e, he⟩ := hW
  intro N
  set b := F
  have hF : F < 2 ^ b := Nat.lt_two_pow_self
  obtain ⟨j, hj⟩ := exists_level ht (b + 1)
  obtain ⟨i0, hi0⟩ := exists_level ht (N + b + k + 1 + t j)
  have hji : j ≤ i0 := by
    by_contra h; push Not at h
    have := mono ht h.le; omega
  have hd := ht.dbl i0
  have hd' : 2 * t (i0 + 1) ≤ t (i0 + 1 + 1) := ht.dbl (i0 + 1)
  by_cases hin : 0 ≤ e ∧ e < b + k
  · obtain ⟨E, rfl⟩ : ∃ E : ℕ, e = E := ⟨e.toNat, by omega⟩
    obtain ⟨n0, hn0⟩ : ∃ n0, n0 + E = t (i0 + 1) := ⟨t (i0 + 1) - E, by omega⟩
    refine ⟨n0, by omega, fun ℓ hℓ => ?_⟩
    rw [he ℓ hℓ]
    by_cases hle : ℓ ≤ E
    · rw [digit_block ht F b j i0 (n0 + ℓ) hF hj hji (by omega) (by omega)]
      have e1 : t (i0 + 1) - (n0 + ℓ) = ((E : ℤ) - ℓ).toNat := by omega
      rw [e1]; unfold bitZ; rw [if_pos (show (0 : ℤ) ≤ (E : ℤ) - ℓ by omega)]
    · rw [digit_gap ht F b j i0 (n0 + ℓ) hF hj hji (by omega) (by omega)]
      unfold bitZ; rw [if_neg (show ¬ (0 : ℤ) ≤ (E : ℤ) - ℓ by omega)]; rfl
  · have hz : ∀ ℓ < k, W ℓ = false := fun ℓ hℓ => by
      rw [he ℓ hℓ]
      by_cases h0 : 0 ≤ e - ℓ
      · exact bitZ_false_of_le hF (by omega)
      · unfold bitZ; rw [if_neg h0]
    refine ⟨t (i0 + 1) + 1, by omega, fun ℓ hℓ => ?_⟩
    rw [hz ℓ hℓ, digit_gap ht F b j i0 (t (i0 + 1) + 1 + ℓ) hF hj hji (by omega) (by omega)]
    rfl

/-- **Recurring words are padded factors.** -/
theorem factor_of_recurs (F k : ℕ) (W : ℕ → Bool) (hW : Recurs (F * α t) W k) :
    Factor F W k := by
  classical
  set b := F
  have hF : F < 2 ^ b := Nat.lt_two_pow_self
  obtain ⟨j, hj⟩ := exists_level ht (b + k + 1)
  obtain ⟨n, hnN, hocc⟩ := hW (t j + 1)
  have hex : ∃ i, n ≤ t (i + 1) := exists_level ht n |>.imp fun i hi => le_trans hi
    (mono ht (Nat.le_succ i))
  set i0 := Nat.find hex
  have hhi : n ≤ t (i0 + 1) := Nat.find_spec hex
  have hji : j ≤ i0 := by
    by_contra hlt
    push Not at hlt
    have := mono ht (show i0 + 1 ≤ j by omega)
    omega
  have hlo : t i0 < n := by
    rcases Nat.eq_zero_or_pos i0 with h0 | hpos
    · have := mono ht (show i0 ≤ j by omega); omega
    · obtain ⟨i1, hi1⟩ : ∃ i1, i0 = i1 + 1 := ⟨i0 - 1, by omega⟩
      have := Nat.find_min hex (show i1 < i0 by omega)
      rw [hi1]; omega
  clear_value i0
  have hj1 : 2 * t j ≤ t (i0 + 1) := le_trans (ht.dbl j) (mono ht (by omega))
  have hd' : 2 * t (i0 + 1) ≤ t (i0 + 1 + 1) := ht.dbl (i0 + 1)
  refine ⟨((t (i0 + 1) - n : ℕ) : ℤ), fun ℓ hℓ => ?_⟩
  have h := hocc ℓ hℓ
  by_cases hle : n + ℓ ≤ t (i0 + 1)
  · rw [digit_block ht F b j i0 (n + ℓ) hF (by omega) hji (by omega) hle] at h
    unfold bitZ
    rw [if_pos (by omega), show (((t (i0 + 1) - n : ℕ) : ℤ) - ℓ).toNat = t (i0 + 1) - (n + ℓ) by
      omega]
    cases hw : W ℓ <;> cases hb : F.testBit (t (i0 + 1) - (n + ℓ)) <;> simp_all
  · rw [digit_gap ht F b j i0 (n + ℓ) hF (by omega) hji (by omega) (by omega)] at h
    unfold bitZ
    rw [if_neg (by omega)]
    cases hw : W ℓ <;> simp_all

/-- **The recurring `k`-words of `F α` are exactly the length-`k` factors of
`0^k ++ bits_MSB(F) ++ 0^k`.** -/
theorem recurs_iff (F k : ℕ) (W : ℕ → Bool) : Recurs (F * α t) W k ↔ Factor F W k :=
  ⟨factor_of_recurs ht F k W, recurs_of_factor ht F k W⟩

end

/-- The core of `W` between letters `a ≤ z`, as an integer (letter `ℓ` at bit `z - ℓ`). -/
def core (W : ℕ → Bool) (a z : ℕ) : ℕ :=
  FourRun.pw (((Finset.Icc a z).filter fun ℓ => W ℓ = true).image fun ℓ => z - ℓ)

theorem testBit_core (W : ℕ → Bool) (a z p : ℕ) :
    (core W a z).testBit p = true ↔ ∃ ℓ, a ≤ ℓ ∧ ℓ ≤ z ∧ W ℓ = true ∧ z - ℓ = p := by
  unfold core
  rw [FourRun.testBit_pw_iff]
  simp [and_assoc]

/-- `W` is a padded factor of its core when `W` vanishes outside `[a, z]`. -/
theorem factor_core (W : ℕ → Bool) (k a z : ℕ)
    (hlo : ∀ ℓ < a, W ℓ = false) (hhi : ∀ ℓ, z < ℓ → ℓ < k → W ℓ = false) :
    Factor (core W a z) W k := by
  refine ⟨z, fun ℓ hℓk => ?_⟩
  unfold bitZ
  by_cases hℓ : ℓ ≤ z
  · rw [if_pos (by omega), show ((z : ℤ) - ℓ).toNat = z - ℓ by omega]
    by_cases ha : a ≤ ℓ
    · cases hw : W ℓ
      · symm; rw [Bool.eq_false_iff]; intro hc
        obtain ⟨ℓ', h1, h2, h3, h4⟩ := (testBit_core W a z _).mp hc
        have : ℓ' = ℓ := by omega
        rw [this] at h3; rw [hw] at h3; exact Bool.false_ne_true h3
      · symm; exact (testBit_core W a z _).mpr ⟨ℓ, ha, hℓ, hw, rfl⟩
    · rw [hlo ℓ (by omega)]
      symm; rw [Bool.eq_false_iff]; intro hc
      obtain ⟨ℓ', h1, h2, h3, h4⟩ := (testBit_core W a z _).mp hc
      omega
  · rw [if_neg (by omega), hhi ℓ (by omega) hℓk]

theorem pw_mono {S T : Finset ℕ} (h : S ⊆ T) : FourRun.pw S ≤ FourRun.pw T :=
  Finset.sum_le_sum_of_subset h

theorem pw_le_shift (S : Finset ℕ) (s : ℕ) : FourRun.pw S ≤ FourRun.pw (S.image (· + s)) := by
  unfold FourRun.pw
  rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
  exact Finset.sum_le_sum fun p _ => Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **A padded factor with a `1` at letter `z` forces `core ≤ F`.** -/
theorem core_le (F k : ℕ) (W : ℕ → Bool) (a z : ℕ) (hzk : z < k) (hWz : W z = true)
    (hW : Factor F W k) : core W a z ≤ F := by
  obtain ⟨e, he⟩ := hW
  have hez : (z : ℤ) ≤ e := by
    have := he z hzk; rw [hWz] at this; unfold bitZ at this
    by_contra h; rw [if_neg (by omega)] at this; exact Bool.false_ne_true this.symm
  obtain ⟨s, hs⟩ : ∃ s : ℕ, e = z + s := ⟨(e - z).toNat, by omega⟩
  calc core W a z ≤ FourRun.pw ((((Finset.Icc a z).filter fun ℓ => W ℓ = true).image
        fun ℓ => z - ℓ).image (· + s)) := pw_le_shift _ _
    _ ≤ FourRun.pw F.bitIndices.toFinset := by
        apply pw_mono
        intro p hp
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hp
        obtain ⟨_, ⟨ℓ, ⟨⟨h1, h2⟩, h3⟩, rfl⟩, rfl⟩ := hp
        have := he ℓ (by omega)
        rw [h3] at this
        unfold bitZ at this
        rw [if_pos (by omega)] at this
        rw [List.mem_toFinset, Nat.mem_bitIndices,
          show z - ℓ + s = ((e : ℤ) - ℓ).toNat by omega]
        exact this.symm
    _ = F := FourRun.pw_bits F

/-- `W` has no two adjacent `1`s among its `k` letters. -/
def ElevenFree (W : ℕ → Bool) (k : ℕ) : Prop := ∀ ℓ, ℓ + 1 < k → ¬ (W ℓ = true ∧ W (ℓ + 1) = true)

section

variable {t : ℕ → ℕ} (ht : Levels t)
include ht

/-- **Least multiplier.**  If `W` vanishes outside letters `[a, z]` and `W z = 1` (take `a`, `z`
the first and last `1`, so `core W a z` is `W` stripped of its leading and trailing zeros),
then `W` recurs in `core · α`, and every `F` with `W` recurring in `F α` has `F ≥ core`. -/
theorem least_multiplier (W : ℕ → Bool) (k a z : ℕ) (hzk : z < k)
    (hWz : W z = true) (hlo : ∀ ℓ < a, W ℓ = false)
    (hhi : ∀ ℓ, z < ℓ → ℓ < k → W ℓ = false) :
    Recurs (core W a z * α t) W k ∧ ∀ F : ℕ, Recurs (F * α t) W k → core W a z ≤ F :=
  ⟨recurs_of_factor ht _ k W (factor_core W k a z hlo hhi),
    fun F hF => core_le F k W a z hzk hWz (factor_of_recurs ht F k W hF)⟩

/-- **Fibbinary multipliers**: some fibbinary `F` makes `W` recur in `F α` iff `W` is
`11`-free. -/
theorem fib_recurs_iff (W : ℕ → Bool) (k : ℕ) :
    (∃ F, FibWitness.Fib F ∧ Recurs (F * α t) W k) ↔ ElevenFree W k := by
  constructor
  · rintro ⟨F, hFf, hR⟩ ℓ hℓ ⟨h1, h2⟩
    obtain ⟨e, he⟩ := factor_of_recurs ht F k W hR
    have e1 := he ℓ (by omega); have e2 := he (ℓ + 1) hℓ
    rw [h1] at e1; rw [h2] at e2
    unfold bitZ at e1 e2
    have hpos : 0 ≤ e - (ℓ + 1 : ℕ) := by
      by_contra h; rw [if_neg h] at e2; exact Bool.false_ne_true e2.symm
    rw [if_pos (by omega)] at e1; rw [if_pos hpos] at e2
    have := (FibCover.fib_iff F).mp hFf ((e - (ℓ + 1 : ℕ)).toNat) e2.symm
    rw [show (e - (ℓ + 1 : ℕ)).toNat + 1 = (e - ℓ).toNat by omega] at this
    rw [← e1] at this
    exact Bool.false_ne_true this.symm
  · intro hW
    -- the untrimmed value of the window
    refine ⟨core W 0 (k - 1), ?_, ?_⟩
    · unfold core
      refine FourRun.fib_pw fun p hp hp1 => ?_
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hp hp1
      obtain ⟨ℓ, ⟨⟨-, h2⟩, h3⟩, rfl⟩ := hp
      obtain ⟨ℓ', ⟨⟨-, h2'⟩, h3'⟩, h4⟩ := hp1
      have hl : ℓ = ℓ' + 1 := by omega
      exact hW ℓ' (by omega) ⟨h3', hl ▸ h3⟩
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · intro N; exact ⟨N, le_rfl, fun ℓ hℓ => by omega⟩
      · exact recurs_of_factor ht _ k W (factor_core W k 0 (k - 1)
          (fun ℓ h => by omega) (fun ℓ h1 h2 => by omega))

end

/-! ## The dictionary bound: one multiplier holds few words -/

/-- A `k`-letter word, extended by `false`. -/
def ext {k : ℕ} (W : Fin k → Bool) : ℕ → Bool := fun ℓ => if h : ℓ < k then W ⟨ℓ, h⟩ else false

/-- A nonzero padded factor of `F < 2^b` sits at an offset in `[0, b + k - 2]`, and the offset
determines the word. -/
theorem factor_offset (F b k : ℕ) (hF : F < 2 ^ b) (W : Fin k → Bool) (hW : ∃ i, W i = true)
    (hfac : Factor F (ext W) k) :
    ∃ e : ℕ, e + 1 < b + k ∧ ∀ ℓ < k, ext W ℓ = bitZ F ((e : ℤ) - ℓ) := by
  obtain ⟨e, he⟩ := hfac
  obtain ⟨i, hi⟩ := hW
  have h := he i i.2
  have hext : ext W i = true := by unfold ext; rw [dif_pos i.2]; exact hi
  rw [hext] at h
  have h0 : 0 ≤ e - i := by
    by_contra hneg; unfold bitZ at h; rw [if_neg hneg] at h; exact Bool.false_ne_true h.symm
  have hb : e - i < b := by
    by_contra hge; push Not at hge
    rw [bitZ_false_of_le hF hge] at h; exact Bool.false_ne_true h.symm
  refine ⟨e.toNat, by omega, fun ℓ hℓ => ?_⟩
  rw [he ℓ hℓ, show ((e.toNat : ℕ) : ℤ) = e by omega]

/-- **Dictionary bound.**  If every nonzero `k`-letter word (`k ≥ 1`) recurs in `F α` with
`F < 2^b`, then `2^k ≤ b + k`. -/
theorem dictionary_bound {t : ℕ → ℕ} (ht : Levels t) (F b k : ℕ) (hk : 1 ≤ k) (hF : F < 2 ^ b)
    (hall : ∀ W : Fin k → Bool, (∃ i, W i = true) → Recurs (F * α t) (ext W) k) :
    2 ^ k ≤ b + k := by
  classical
  set S := (Finset.univ : Finset (Fin k → Bool)).filter fun W => ∃ i, W i = true
  have hoff : ∀ W ∈ S, ∃ e : ℕ, e + 1 < b + k ∧ ∀ ℓ < k, ext W ℓ = bitZ F ((e : ℤ) - ℓ) :=
    fun W hW => by
      have hW' : ∃ i, W i = true := (Finset.mem_filter.mp hW).2
      exact factor_offset F b k hF W hW' (factor_of_recurs ht F k _ (hall W hW'))
  choose! off hoff1 hoff2 using hoff
  have hinj : Set.InjOn off S := by
    intro W hW V hV h
    funext i
    have h1 := hoff2 W hW i i.2
    have h2 := hoff2 V hV i i.2
    rw [h] at h1
    unfold ext at h1 h2
    rw [dif_pos i.2] at h1 h2
    rw [h1, ← h2]
  have hmap : ∀ W ∈ S, off W ∈ Finset.range (b + k - 1) := fun W hW =>
    Finset.mem_range.mpr (by have := hoff1 W hW; omega)
  have hcard := Finset.card_le_card_of_injOn off hmap hinj
  rw [Finset.card_range] at hcard
  have hS : S.card + 1 = 2 ^ k := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k → Bool))) (fun W => ∃ i, W i = true)
    have hzero : ((Finset.univ : Finset (Fin k → Bool)).filter
        fun W => ¬ ∃ i, W i = true) = {fun _ => false} := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_exists,
        Bool.not_eq_true]
      exact ⟨fun h => funext h, fun h i => by rw [h]⟩
    rw [hzero, Finset.card_singleton, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hsplit
    exact hsplit
  omega

/-! ## The Kempner number `K = Σ_j 2^-(2^j)` -/

/-- Kempner levels `t_j = 2^j`. -/
def kt (j : ℕ) : ℕ := 2 ^ j

theorem levels_kt : Levels kt := ⟨by simp [kt], fun j => by unfold kt; rw [pow_succ]; omega⟩

/-- The Kempner number. -/
noncomputable def K : ℝ := α kt

/-- **Linear fibbinary cover of the Kempner phase**: fibbinary labels below `2^(8 (m+7))`. -/
theorem fibCover_kempner (m : ℕ) : FourRun.PhaseCoverAt (1 / K) (8 * (m + 7)) m := by
  obtain ⟨j, h1, h2, -, hp⟩ := level levels_kt m
  have h := fibCover_of_gaps levels_kt m j h1 h2
  intro y
  obtain ⟨F, hF, hFf, k, hk⟩ := h y
  refine ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) ?_), hFf, k, hk⟩
  have e : kt (j + 2) = 4 * kt j := by unfold kt; rw [pow_add]; ring
  rw [e]
  rcases hp with h0 | hlt
  · subst h0; simp [kt]; omega
  · omega

/-- **Linear unrestricted cover of the Kempner phase**: labels below `2^(4 (m+7))`. -/
theorem cover_kempner (m : ℕ) : CoverNecessary.Cover K (2 ^ (4 * (m + 7))) m := by
  obtain ⟨j, h1, h2, -, hp⟩ := level levels_kt m
  have h := cover_of_gaps levels_kt m j h1 h2
  intro y
  obtain ⟨F, hF, k, hk⟩ := h y
  refine ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) ?_), k, hk⟩
  have e : kt (j + 1) = 2 * kt j := by unfold kt; rw [pow_succ]; ring
  rw [e]
  rcases hp with h0 | hlt
  · subst h0; simp [kt]; omega
  · omega

/-- Fibbinary floor at `m = 2^j`, `j ≥ 1`: `n > 3 · 2^j - 5`. -/
theorem fib_floor_kempner (j n : ℕ) (hj : 1 ≤ j) (h : FourRun.PhaseCoverAt (1 / K) n (kt j)) :
    3 * kt j - 5 < n := by
  have h2 : 2 ≤ kt j := by
    unfold kt; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have := fib_floor levels_kt j n h2 h
  have e : kt (j + 2) = 4 * kt j := by unfold kt; rw [pow_add]; ring
  rw [e] at this
  omega

/-- Separation floor at `m = 2^j`, `j ≥ 2`: `B ≥ 2^(2^j - 3)`. -/
theorem sep_floor_kempner (j B : ℕ) (hj : 2 ≤ j) (h : CoverNecessary.Cover K B (kt j)) :
    2 ^ (kt j - 3) ≤ B := by
  have h3 : 3 ≤ kt j := by
    unfold kt; calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have := sep_floor levels_kt j B h3 h
  have e : kt (j + 1) = 2 * kt j := by unfold kt; rw [pow_succ]; ring
  rw [e] at this
  rwa [show 2 * kt j - kt j - 3 = kt j - 3 by omega] at this

/-- **No recurrence of `11` in any fixed fibbinary multiple of `K`**: for fibbinary `F < 2^b`,
`b ≥ 2`, and `2^j ≥ b + 1`, the digits of `F K` after position `2^j` never show `11`. -/
theorem no_eleven_kempner (F b j : ℕ) (hb : 2 ≤ b) (hF : F < 2 ^ b) (hFf : FibWitness.Fib F)
    (hj : b + 1 ≤ 2 ^ j) (n : ℕ) (hn : 2 ^ j + 1 ≤ n) :
    ¬ (digit (F * K) n = 1 ∧ digit (F * K) (n + 1) = 1) :=
  no_eleven levels_kt F b j hb hF hFf hj n hn

/-- **Runs in Kempner multiples**: if `F < 2^b` has no run of `w` ones and `2^j ≥ b + 1`, the
digits of `F K` after position `2^j` have no run of `w` ones. -/
theorem no_run_kempner (F b j w : ℕ) (hF : F < 2 ^ b) (hj : b + 1 ≤ 2 ^ j) (hw : NoRun F w)
    (n : ℕ) (hn : 2 ^ j < n) : ¬ ∀ k < w, digit (F * K) (n + k) = 1 :=
  no_run levels_kt F b j w hF hj hw n hn

theorem noRun_three_of_lt (F : ℕ) (hF : F ∈ ({1, 3, 5} : Finset ℕ)) : NoRun F 3 := by
  intro p
  rcases lt_or_ge p 3 with hp | hp
  · simp at hF
    rcases hF with rfl | rfl | rfl <;> interval_cases p <;> decide
  · refine ⟨0, by norm_num, Nat.testBit_lt_two_pow (lt_of_lt_of_le (b := 2 ^ 3) ?_ ?_)⟩
    · show F < 2 ^ 3
      simp at hF; rcases hF with rfl | rfl | rfl <;> norm_num
    · exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Multipliers `1, 3, 5`**: after position `4`, the binary digits of `K`, `3K` and `5K`
never show `111`. -/
theorem no_111_kempner (F : ℕ) (hF : F ∈ ({1, 3, 5} : Finset ℕ)) (n : ℕ) (hn : 4 < n) :
    ¬ ∀ k < 3, digit (F * K) (n + k) = 1 := by
  refine no_run_kempner F 3 2 3 ?_ (by norm_num) (noRun_three_of_lt F hF) n (by norm_num; omega)
  simp at hF; rcases hF with rfl | rfl | rfl <;> norm_num

/-- **Recurring words of `F K`**: exactly the length-`k` factors of `0^k ++ bits_MSB(F) ++ 0^k`.
-/
theorem recurs_iff_kempner (F k : ℕ) (W : ℕ → Bool) : Recurs (F * K) W k ↔ Factor F W k :=
  recurs_iff levels_kt F k W

/-- **Least multiplier at `K`**: the least `F` with `W` recurring in `F K` is the core of `W`. -/
theorem least_multiplier_kempner (W : ℕ → Bool) (k a z : ℕ) (hzk : z < k) (hWz : W z = true)
    (hlo : ∀ ℓ < a, W ℓ = false) (hhi : ∀ ℓ, z < ℓ → ℓ < k → W ℓ = false) :
    Recurs (core W a z * K) W k ∧ ∀ F : ℕ, Recurs (F * K) W k → core W a z ≤ F :=
  least_multiplier levels_kt W k a z hzk hWz hlo hhi

/-- **Fibbinary multipliers at `K`**: some fibbinary `F` makes `W` recur in `F K` iff `W` is
`11`-free. -/
theorem fib_recurs_iff_kempner (W : ℕ → Bool) (k : ℕ) :
    (∃ F, FibWitness.Fib F ∧ Recurs (F * K) W k) ↔ ElevenFree W k :=
  fib_recurs_iff levels_kt W k

/-- **Dictionary bound at `K`.** -/
theorem dictionary_bound_kempner (F b k : ℕ) (hk : 1 ≤ k) (hF : F < 2 ^ b)
    (hall : ∀ W : Fin k → Bool, (∃ i, W i = true) → Recurs (F * K) (ext W) k) :
    2 ^ k ≤ b + k :=
  dictionary_bound levels_kt F b k hk hF hall

end NormalNumbers.SqrtTwoRoutes.DyadicLevels
