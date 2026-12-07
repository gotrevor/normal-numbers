/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CubeBlock
import NormalNumbers.PadicValNatBridge

/-!
# The cubic family: prefix frequencies in `z_L = 1 - (1 - 2^-L)^(1/3)` for every `L`

Read `../../../MAZE.md` (row "Cubic family").

Every block `j ≥ 1` has a `3`-adic unit numerator (`Pn_coprime`), so a block is good as soon as
its grid is fine enough, `a_j ≥ n₀ + 1`, which holds for every `j ≥ n₀ + 1` since `a_j ≥ j`.
The bad blocks are the first `n₀ + 1`, whatever `L` is: no parity condition, no prime cover and
no CRT count.

**POSITIVE (prefix frequency, family statement, every `L`, uniform in the word)**
(`cube_prefix_freq`): for every `ε > 0` there is `J₀` such that for every `J ≥ J₀` there is
`L₀` with: for every binary word `w` and every `L ≥ L₀`, the frequency of `w` among the first
`J L` starting positions of `z_L` is within `ε` of `2^-|w|`.  Not normality of any fixed
number: the prefix length `J L` is tied to `L`.
-/

namespace NormalNumbers.SqrtTwoRoutes.CubeRoot

open Finset

open Classical in
/-- The prefix count from the block bounds, for any `J` and `L` with few bad blocks and small
boundary losses. -/
theorem cube_prefix_core (ε : ℝ) (hε : 0 < ε) (n₀ : ℕ) (hε' : (4 : ℝ) / 3 ^ n₀ ≤ ε / 4)
    (J : ℕ) (hJ : 0 < J) (hB₀ : ((n₀ + 1 : ℕ) : ℝ) ≤ J * (ε / 4)) (L : ℕ) (hL1 : 1 ≤ L)
    (hCtot : ((∑ j ∈ range J, cubeC j : ℕ) : ℝ) ≤ L * (ε / 4))
    (w : List ℕ) (hw : ∀ d ∈ w, d < 2) :
    (1 / 2 ^ w.length - ε) * (J * L : ℕ) ≤ (((range (J * L)).filter fun n =>
        OccursAt 2 (z L) w n).card : ℝ) ∧
    (((range (J * L)).filter fun n => OccursAt 2 (z L) w n).card : ℝ)
      ≤ (1 / 2 ^ w.length + ε) * (J * L : ℕ) := by
  set B₀ := n₀ + 1
  set Ctot := ∑ j ∈ range J, cubeC j
  set p := 2 ^ w.length
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 0 < p by positivity)
  have hp' : (2 : ℝ) ^ w.length = p := by simp [p]
  set cnt := fun j => ((range L).filter fun v => OccursAt 2 (z L) w (j * L + v)).card
  have htot : ((range (J * L)).filter fun n => OccursAt 2 (z L) w n).card
      = ∑ j ∈ range J, cnt j := by
    rw [card_filter, ExpDyadic.sum_range_mul_blocks]
    refine sum_congr rfl fun j _ => ?_
    simp only [cnt, card_filter]
  set good := (range J).filter fun j => 1 ≤ j ∧ n₀ + 1 ≤ a3 j
  set bad := (range J).filter fun j => ¬ (1 ≤ j ∧ n₀ + 1 ≤ a3 j)
  have hbad : bad.card ≤ B₀ := by
    have : bad ⊆ range B₀ := fun j hj => by
      obtain ⟨-, hj⟩ := mem_filter.1 hj
      have := le_a3 j
      exact mem_range.2 (by simp only [B₀]; omega)
    simpa using card_le_card this
  have hgb : good.card + bad.card = J := by
    have := card_filter_add_card_filter_not (s := range J) (fun j => 1 ≤ j ∧ n₀ + 1 ≤ a3 j)
    rw [card_range] at this; exact this
  have hsplit : (∑ j ∈ range J, (cnt j : ℝ)) = ∑ j ∈ good, (cnt j : ℝ) + ∑ j ∈ bad, (cnt j : ℝ) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hblk : ∀ j ∈ good, (L : ℝ) / p - cubeC j - L * (4 / 3 ^ n₀) ≤ cnt j ∧
      (cnt j : ℝ) ≤ L / p + L * (4 / 3 ^ n₀) + cubeC j := by
    intro j hj
    obtain ⟨-, hj1, hg⟩ := mem_filter.1 hj
    have := block_freq_cube w hw j L n₀ hj1 hL1 hg
    rw [hp'] at this
    exact this
  have hbad1 : ∀ j ∈ bad, (0 : ℝ) ≤ cnt j ∧ (cnt j : ℝ) ≤ L := by
    intro j _
    refine ⟨by positivity, ?_⟩
    have : cnt j ≤ L := by
      have := card_filter_le (range L) (fun v => OccursAt 2 (z L) w (j * L + v))
      rwa [card_range] at this
    exact_mod_cast this
  have hCgood : (∑ j ∈ good, (cubeC j : ℝ)) ≤ Ctot := by
    have : ∑ j ∈ good, cubeC j ≤ Ctot :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    exact_mod_cast this
  have hgbR : (good.card : ℝ) + bad.card = J := by exact_mod_cast hgb
  have hbadR : (bad.card : ℝ) ≤ B₀ := by exact_mod_cast hbad
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  obtain ⟨r1, r2⟩ := ExpPrefix.avg_arith good bad (fun j => (cnt j : ℝ))
    (fun j => (cubeC j : ℝ)) J L p B₀ Ctot (4 / 3 ^ n₀) ε (fun j hj => (hblk j hj).1)
    (fun j hj => (hblk j hj).2) hbad1 hCgood hCtot hgbR hbadR hB₀ hε' (by positivity)
    (by positivity) hp1 hJ1 hε
  rw [htot, hp']
  push_cast
  rw [hsplit]
  have e1 : (1 / (p : ℝ) - ε) * (J * L) = J * (L / p) - J * L * ε := by ring
  have e2 : (1 / (p : ℝ) + ε) * (J * L) = J * (L / p) + J * L * ε := by ring
  rw [e1, e2]
  exact ⟨r1, r2⟩


/-- `ε`-accuracy of a good block: some `n₀` with `4 / 3^n₀ ≤ ε / 4`. -/
theorem exists_n0 (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, (4 : ℝ) / 3 ^ n₀ ≤ ε / 4 := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (16 / ε)
  have h3n : (n₀ : ℝ) < 3 ^ n₀ := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
  refine ⟨n₀, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hn₀
  nlinarith

open Classical in
/-- **POSITIVE (prefix frequencies in the cubic family, every `L`, family statement, uniform in
the word).**  For every `ε > 0` there is `J₀ ≥ 1` such that for every `J ≥ J₀` there is `L₀` with:
for every binary word `w` and every `L ≥ L₀`, the number of starts `n < J L` at which `w` occurs
in `z_L = 1 - (1 - 2^-L)^(1/3)` is within `ε J L` of `J L / 2^|w|`.  The prefix length is tied to
`L`; nothing for a single fixed number. -/
theorem cube_prefix_freq (ε : ℝ) (hε : 0 < ε) :
    ∃ J₀ : ℕ, 0 < J₀ ∧ ∀ J : ℕ, J₀ ≤ J → ∃ L₀ : ℕ, ∀ w : List ℕ, (∀ d ∈ w, d < 2) →
      ∀ L : ℕ, L₀ ≤ L →
      (1 / 2 ^ w.length - ε) * (J * L : ℕ) ≤ (((range (J * L)).filter fun n =>
          OccursAt 2 (z L) w n).card : ℝ) ∧
      (((range (J * L)).filter fun n => OccursAt 2 (z L) w n).card : ℝ)
        ≤ (1 / 2 ^ w.length + ε) * (J * L : ℕ) := by
  obtain ⟨n₀, hε'⟩ := exists_n0 ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 * (n₀ + 1 : ℕ) / ε)
  refine ⟨max 1 N₁, by omega, fun J hJ0 => ?_⟩
  have hB₀ : ((n₀ + 1 : ℕ) : ℝ) ≤ J * (ε / 4) := by
    have h1 : (N₁ : ℝ) ≤ J := by exact_mod_cast le_trans (le_max_right _ _) hJ0
    rw [div_lt_iff₀ hε] at hN₁
    nlinarith
  obtain ⟨L₁, hL₁⟩ := exists_nat_gt (4 * ((∑ j ∈ range J, cubeC j : ℕ) : ℝ) / ε)
  refine ⟨max 1 L₁, fun w hw L hL => ?_⟩
  refine cube_prefix_core ε hε n₀ hε' J (by omega) hB₀ L (le_trans (le_max_left _ _) hL) ?_ w hw
  have : 4 * ((∑ j ∈ range J, cubeC j : ℕ) : ℝ) / ε < L :=
    lt_of_lt_of_le hL₁ (by exact_mod_cast le_trans (le_max_right _ _) hL)
  rw [div_lt_iff₀ hε] at this; linarith

/-! ## The exponential corridor -/

theorem four_mul_add_one_le (j : ℕ) : 4 * j + 1 ≤ 2 * 9 ^ j := by
  induction j with
  | zero => norm_num
  | succ n ih =>
    have : 9 ^ n ≥ 1 := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega

/-- `a_j ≤ 2 j` (Legendre), so the boundary loss is at most `4 · 9^j`. -/
theorem cubeC_le (j : ℕ) : cubeC j ≤ 4 * 9 ^ j := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ha : a3 j ≤ 2 * j := by
    have := padicValNat_factorial_le (p := 3) j
    rw [← factorization_def_padic _ Nat.prime_three] at this
    unfold a3; omega
  have h3 : 3 ^ (a3 j - 1) ≤ 9 ^ j :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : a3 j - 1 ≤ 2 * j))
      (by rw [pow_mul]; norm_num)
  have h4 := four_mul_add_one_le j
  unfold cubeC; omega

theorem sum_cubeC_le (J : ℕ) : ∑ j ∈ range J, cubeC j ≤ 9 ^ J := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have := cubeC_le n
    omega

open Classical in
/-- **POSITIVE (the exponential corridor for the cubic family, uniform in the word).**  For every
`ε > 0` there are `J₀ ≥ 1` and `K` such that for every `J ≥ J₀` and every `L ≥ K · 9^J`, every
binary word `w` has frequency within `ε` of `2^-|w|` among the first `J L` starting positions of
`z_L`.  So the prefix length reaches `≈ L log₉ L`. -/
theorem cube_prefix_corridor (ε : ℝ) (hε : 0 < ε) :
    ∃ J₀ K : ℕ, 0 < J₀ ∧ 0 < K ∧ ∀ J : ℕ, J₀ ≤ J → ∀ L : ℕ, K * 9 ^ J ≤ L →
      ∀ w : List ℕ, (∀ d ∈ w, d < 2) →
      (1 / 2 ^ w.length - ε) * (J * L : ℕ) ≤ (((range (J * L)).filter fun n =>
          OccursAt 2 (z L) w n).card : ℝ) ∧
      (((range (J * L)).filter fun n => OccursAt 2 (z L) w n).card : ℝ)
        ≤ (1 / 2 ^ w.length + ε) * (J * L : ℕ) := by
  obtain ⟨n₀, hε'⟩ := exists_n0 ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 * (n₀ + 1 : ℕ) / ε)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (4 / ε)
  refine ⟨max 1 N₁, max 1 K₁, by omega, by omega, fun J hJ0 L hL w hw => ?_⟩
  have hB₀ : ((n₀ + 1 : ℕ) : ℝ) ≤ J * (ε / 4) := by
    have h1 : (N₁ : ℝ) ≤ J := by exact_mod_cast le_trans (le_max_right _ _) hJ0
    rw [div_lt_iff₀ hε] at hN₁
    nlinarith
  have h9 : 1 ≤ 9 ^ J := Nat.one_le_pow _ _ (by norm_num)
  have hL1 : 1 ≤ L := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hL
  refine cube_prefix_core ε hε n₀ hε' J (by omega) hB₀ L hL1 ?_ w hw
  have hS : ((∑ j ∈ range J, cubeC j : ℕ) : ℝ) ≤ 9 ^ J := by exact_mod_cast sum_cubeC_le J
  have hKL : (K₁ : ℝ) * 9 ^ J ≤ L := by
    have : K₁ * 9 ^ J ≤ L := le_trans (Nat.mul_le_mul_right _ (le_max_right _ _)) hL
    exact_mod_cast this
  rw [div_lt_iff₀ hε] at hK₁
  have h90 : (0 : ℝ) ≤ 9 ^ J := by positivity
  have : (4 : ℝ) * 9 ^ J ≤ K₁ * ε * 9 ^ J := mul_le_mul_of_nonneg_right hK₁.le h90
  nlinarith

open Classical in
/-- **POSITIVE (every prefix length in the cubic corridor).**  For every `ε > 0` there are
`J₀ ≥ 1` and `K ≥ 1` such that for all `L`, `N` with `J₀ L ≤ N` and `K · 9^(N / L) ≤ L`, and every binary word
`w`, the number of starts `n < N` at which `w` occurs in `z_L` is within `ε N` of
`N / 2^|w|`.  The incomplete last block costs at most `L ≤ N / J₀`. -/
theorem cube_prefix_corridor_N (ε : ℝ) (hε : 0 < ε) :
    ∃ J₀ K : ℕ, 0 < J₀ ∧ 0 < K ∧ ∀ L N : ℕ, J₀ * L ≤ N → K * 9 ^ (N / L) ≤ L →
      ∀ w : List ℕ, (∀ d ∈ w, d < 2) →
      (1 / 2 ^ w.length - ε) * N ≤ (((range N).filter fun n =>
          OccursAt 2 (z L) w n).card : ℝ) ∧
      (((range N).filter fun n => OccursAt 2 (z L) w n).card : ℝ)
        ≤ (1 / 2 ^ w.length + ε) * N := by
  obtain ⟨J₁, K₁, hJ₁, -, H⟩ := cube_prefix_corridor (ε / 2) (by positivity)
  obtain ⟨T, hT⟩ := exists_nat_gt (2 / ε)
  refine ⟨max J₁ T, max K₁ 1, lt_of_lt_of_le hJ₁ (le_max_left _ _), by positivity,
    fun L N hN hK w hw => ?_⟩
  have hL : 0 < L := by
    have := Nat.one_le_pow (N / L) 9 (by norm_num)
    have : 1 ≤ max K₁ 1 * 9 ^ (N / L) :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  set J := N / L
  have hJ : max J₁ T ≤ J := (Nat.le_div_iff_mul_le hL).2 hN
  have hKJ : K₁ * 9 ^ J ≤ L :=
    le_trans (Nat.mul_le_mul_right _ (le_max_left _ _)) hK
  obtain ⟨b1, b2⟩ := H J (le_trans (le_max_left _ _) hJ) L hKJ w hw
  -- the incomplete last block
  set R := N - J * L
  have hJL : J * L ≤ N := Nat.div_mul_le_self N L
  have hR : R < L := by
    have := Nat.lt_div_mul_add (a := N) hL
    simp only [R, J]; omega
  set occ := fun n => OccursAt 2 (z L) w n
  have hsplit : ((range N).filter occ).card
      = ((range (J * L)).filter occ).card + ((range R).filter fun v => occ (J * L + v)).card := by
    have : range N = range (J * L + R) := by congr 1; omega
    rw [this, card_filter, card_filter, card_filter, sum_range_add]
  have hrest : ((range R).filter fun v => occ (J * L + v)).card ≤ R := by
    have := card_filter_le (range R) (fun v => occ (J * L + v)); rwa [card_range] at this
  set p := 2 ^ w.length
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 0 < p by positivity)
  have hp' : (2 : ℝ) ^ w.length = p := by simp [p]
  rw [hp'] at b1 b2
  rw [hp']
  set k := ((range (J * L)).filter occ).card
  set kr := ((range R).filter fun v => occ (J * L + v)).card
  have hsplitR : (((range N).filter occ).card : ℝ) = k + kr := by exact_mod_cast hsplit
  have hkr : (kr : ℝ) ≤ L := by exact_mod_cast (le_trans hrest hR.le)
  have hkr0 : (0 : ℝ) ≤ kr := by positivity
  have hJLR : ((J * L : ℕ) : ℝ) ≤ N := by exact_mod_cast hJL
  have hNJL : (N : ℝ) ≤ (J * L : ℕ) + L := by
    have : N ≤ J * L + L := by omega
    exact_mod_cast this
  -- `L ≤ ε N / 2`
  have hLN : (L : ℝ) ≤ ε / 2 * N := by
    have h1 : (T : ℝ) * L ≤ N := by
      have : T * L ≤ N := le_trans (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) hJ))
        (by simpa [J] using Nat.div_mul_le_self N L)
      exact_mod_cast this
    rw [div_lt_iff₀ hε] at hT
    have hL0 : (0 : ℝ) ≤ L := by positivity
    nlinarith
  have hpos : (0 : ℝ) ≤ ((J * L : ℕ) : ℝ) := by positivity
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hinv : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1
  have hinv0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have m1 : 1 / (p : ℝ) * ((J * L : ℕ) : ℝ) ≥ 1 / p * N - 1 / p * L := by nlinarith
  have m2 : ε / 2 * ((J * L : ℕ) : ℝ) ≤ ε / 2 * N := by nlinarith
  have m3 : 1 / (p : ℝ) * L ≤ L := by nlinarith
  have m4 : 1 / (p : ℝ) * ((J * L : ℕ) : ℝ) ≤ 1 / p * N := by nlinarith
  rw [hsplitR]
  constructor <;> nlinarith


end NormalNumbers.SqrtTwoRoutes.CubeRoot
