/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.LiouvilleBenchmark
import NormalNumbers.SqrtTwoRoutes.RoughProduct

/-!
# Sharp degrees on the Liouville benchmark: fibbinary FOUR, unrestricted TWO

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

Arguments audited and formalized here, for
`α = Σ_j 2^-t_j`, `t_(j+1) = t_j^2` (`LiouvilleBenchmark`).

* `P_succ`: `P (j+1) = 2^(t(j+1) - t j) P j + 1`.
* `scaled`: `2^(t_j) F α = z + (F mod 2^s)/2^s + 2^(t_j) F τ`, `s = t_(j+1) - t_j`, `τ` the
  tail after `j + 1`.
* `fib_floor` (LOWER, fibbinary): `PhaseCoverAt (1/α) n t_j → t_j^4 - t_j - 5 < n`.  For
  fibbinary `F < 2^(t^4 - t - 5)` the low-bit fraction is `< 2/3` (`FibCover.fib_lt`) and the
  rest `< 1/16`, so `2^t F α mod 1 < 3/4`, missing the window `[3/2^(t+2), 3/2^(t+2) + 2^-(t+5)]`.

**NEGATIVE (kernel), elementary.**  Scope: lower bound along the scales `m = t_j` only.
-/

namespace NormalNumbers.SqrtTwoRoutes.SharpDegrees

open Finset LiouvilleBenchmark

theorem P_succ (j : ℕ) : P (j + 1) = 2 ^ (t (j + 1) - t j) * P j + 1 := by
  have hj : t j ≤ t (j + 1) := t_mono (Nat.le_succ j)
  unfold P
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' : t i ≤ t j := t_mono (by simp at hi; omega)
  rw [← pow_add]; congr 1; omega

theorem t_two (j : ℕ) : t (j + 1 + 1) = t j ^ 4 := by
  rw [t_succ, t_succ]; ring

/-- **The scaled phase.** -/
theorem scaled (j F : ℕ) : ∃ z : ℤ, (2 : ℝ) ^ t j * (F * α) =
    z + ((F % 2 ^ (t (j + 1) - t j) : ℕ) : ℝ) / 2 ^ (t (j + 1) - t j) +
      2 ^ t j * F * ∑' i, term (i + (j + 1 + 1)) := by
  set s := t (j + 1) - t j with hsdef
  have hs : t (j + 1) = t j + s := by have := t_succ_ge j; omega
  obtain ⟨q, hq⟩ : ∃ q, q = F / 2 ^ s := ⟨_, rfl⟩
  refine ⟨(F * P j + q : ℕ), ?_⟩
  rw [α_split (j + 1), P_succ j, ← hsdef, hs]
  have hF : (F : ℝ) = 2 ^ s * (q : ℝ) + ((F % 2 ^ s : ℕ) : ℝ) := by
    rw [hq]; exact_mod_cast (Nat.div_add_mod F (2 ^ s)).symm
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have h2t : (0 : ℝ) < 2 ^ t j := by positivity
  have e2 : (F : ℝ) / 2 ^ s = (q : ℝ) + ((F % 2 ^ s : ℕ) : ℝ) / 2 ^ s := by
    conv_lhs => rw [hF]
    field_simp
  have e : (2 : ℝ) ^ t j * (F * ((2 ^ s * P j + 1) / (2 ^ t j * 2 ^ s))) =
      F * P j + (q : ℝ) + ((F % 2 ^ s : ℕ) : ℝ) / 2 ^ s := by
    rw [add_assoc, ← e2]; field_simp
  push_cast
  rw [pow_add]
  linear_combination e

/-- **Fibbinary floor along `m = t_j`.** -/
theorem fib_floor (j n : ℕ) (h : FourRun.PhaseCoverAt (1 / α) n (t j)) :
    t j ^ 4 - t j - 5 < n := by
  by_contra hn
  push Not at hn
  set T := t j
  have h4 := four_le_t j
  obtain ⟨F, hF, hFf, k, h1, h2⟩ := h (3 / 2 ^ (T + 2))
  rw [div_div_eq_mul_div, div_one] at h1 h2
  have hFlt : F < 2 ^ (T ^ 4 - T - 5) := lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) hn)
  obtain ⟨z, hz⟩ := scaled j F
  set s := t (j + 1) - t j
  set r := F % 2 ^ s
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ∑' i, term (i + (j + 1 + 1)) := ⟨_, rfl⟩
  rw [← hτ] at hz
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact tail_nonneg (j + 1)
  have hτ1 : τ ≤ 2 * (1 / 2 : ℝ) ^ (T ^ 4) := by rw [hτ, ← t_two]; exact tail_le (j + 1)
  -- the low-bit fraction is below 2/3
  have hr : 3 * r < 2 ^ (s + 1) :=
    FibCover.fib_lt s r (RoughProduct.fib_mod_two_pow F s hFf) (Nat.mod_lt _ (by positivity))
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hrr : (r : ℝ) / 2 ^ s < 2 / 3 := by
    rw [div_lt_iff₀ h2s]
    have : (3 * r : ℝ) < 2 ^ s * 2 := by rw [← pow_succ]; exact_mod_cast hr
    linarith
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / 2 ^ s := by positivity
  -- the tail is below 1/16
  have hsmall : (2 : ℝ) ^ T * F * τ < 1 / 16 := by
    have hsplit : T ^ 4 = (T ^ 4 - T - 5) + T + 5 := by
      have h64 : 64 * T ≤ T ^ 4 := by
        have := Nat.pow_le_pow_left h4 3
        calc 64 * T = 4 ^ 3 * T := by norm_num
          _ ≤ T ^ 3 * T := Nat.mul_le_mul_right _ this
          _ = T ^ 4 := by ring
      omega
    have hFr : (F : ℝ) < 2 ^ (T ^ 4 - T - 5) := by exact_mod_cast hFlt
    have e : (1 / 2 : ℝ) ^ (T ^ 4) = 1 / (2 ^ (T ^ 4 - T - 5) * 2 ^ T * 2 ^ 5) := by
      rw [one_div_pow]; congr 1; conv_lhs => rw [hsplit]
      rw [pow_add, pow_add]
    rw [e] at hτ1
    have hA : (0 : ℝ) < 2 ^ (T ^ 4 - T - 5) := by positivity
    have hB : (0 : ℝ) < 2 ^ T := by positivity
    calc (2 : ℝ) ^ T * F * τ ≤ 2 ^ T * F * (2 * (1 / (2 ^ (T ^ 4 - T - 5) * 2 ^ T * 2 ^ 5))) := by
          gcongr
      _ = (F / 2 ^ (T ^ 4 - T - 5)) / 16 := by field_simp; norm_num
      _ < 1 / 16 := by
          have : (F : ℝ) / 2 ^ (T ^ 4 - T - 5) < 1 := (div_lt_one hA).mpr hFr
          linarith
  have hsm0 : (0 : ℝ) ≤ 2 ^ T * F * τ := by positivity
  -- the window, scaled by 2^T
  have hT : (0 : ℝ) < 2 ^ T := by positivity
  have hw1 : 3 / 4 ≤ (2 : ℝ) ^ T * (F * α + k) := by
    have : (2 : ℝ) ^ T * (3 / 2 ^ (T + 2)) = 3 / 4 := by rw [pow_add]; field_simp; norm_num
    nlinarith
  have hw2 : (2 : ℝ) ^ T * (F * α + k) ≤ 3 / 4 + 1 / 32 := by
    have : (2 : ℝ) ^ T * (3 / 2 ^ (T + 2) + 1 / 2 ^ (T + 5)) = 3 / 4 + 1 / 32 := by
      rw [pow_add, pow_add]; field_simp; norm_num
    nlinarith
  have hsum : (2 : ℝ) ^ T * (F * α + k) =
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

/-! ## Upper bounds -/

/-- The level gaps `t (i+1) - t i` increase. -/
theorem gap_mono : Monotone fun i => t (i + 1) - t i := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h4 := four_le_t (i + 1)
  have h2 : 2 * t (i + 1) ≤ t (i + 1 + 1) := by rw [t_succ (i + 1)]; nlinarith
  have := t_mono (Nat.le_succ i)
  show t (i + 1) - t i ≤ t (i + 1 + 1) - t (i + 1)
  omega

/-- **One bit.**  `2^(t_(i+1) - r) α = z + 2^-r + e`, `0 ≤ e ≤ 2^-(gap_(i+1) - 1)`. -/
theorem bit_phase (i r : ℕ) (hr : r ≤ t (i + 1) - t i) : ∃ z : ℤ, ∃ e : ℝ, 0 ≤ e ∧
    e ≤ 1 / 2 ^ (t (i + 2) - t (i + 1) - 1) ∧
    (2 : ℝ) ^ (t (i + 1) - r) * α = z + 1 / 2 ^ r + e := by
  have hi := t_succ_ge i
  have hG : t (i + 1) + 2 ≤ t (i + 2) := by
    have := four_le_t (i + 1); rw [show i + 2 = i + 1 + 1 by ring, t_succ (i + 1)]; nlinarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑' k, term (k + (i + 1 + 1)) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact tail_nonneg (i + 1)
  have hσ1 : σ ≤ 2 * (1 / 2 : ℝ) ^ t (i + 1 + 1) := by rw [hσ]; exact tail_le (i + 1)
  set u := t (i + 1) - r
  set s := t (i + 1) - t i
  refine ⟨(2 ^ (s - r) * P i : ℕ), 2 ^ u * σ, by positivity, ?_, ?_⟩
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
  · rw [α_split (i + 1), ← hσ, P_succ i]
    have ht : t (i + 1) = u + r := by omega
    have hs : s = (s - r) + r := by omega
    rw [ht, show u + r - t i = (s - r) + r by omega]
    push_cast
    rw [pow_add, pow_add]
    field_simp

/-- **A block of bits.** -/
theorem sum_phase (L j : ℕ) (f blk : ℕ → ℕ) (B : Finset ℕ)
    (hB : ∀ b ∈ B, b < L ∧ j ≤ blk b ∧ L ≤ t (blk b + 1) - t (blk b) ∧
      f b = t (blk b + 1) - (L - b)) :
    ∃ Z : ℤ, ∃ E : ℝ, 0 ≤ E ∧ E ≤ B.card / 2 ^ (t (j + 2) - t (j + 1) - 1) ∧
      (∑ b ∈ B, (2 : ℝ) ^ f b) * α = Z + (FourRun.pw B : ℝ) / 2 ^ L + E := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, by simp, by simp [FourRun.pw]⟩
  | insert a s ha ih =>
    obtain ⟨Z, E, hE0, hE1, hE⟩ := ih fun b hb => hB b (mem_insert_of_mem hb)
    obtain ⟨haL, hja, hgap, hfa⟩ := hB a (mem_insert_self a s)
    obtain ⟨z, e, he0, he1, he⟩ := bit_phase (blk a) (L - a) (by omega)
    have hmono : t (j + 1 + 1) - t (j + 1) ≤ t (blk a + 1 + 1) - t (blk a + 1) :=
      gap_mono (Nat.succ_le_succ hja)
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

/-- **Digits of a target.** -/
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

/-- **Choosing the level.**  For `L ≥ 6` there is `j` with gap `≥ L + 1` at `j`, gap
`≥ 2L + 2` at `j + 1`, and `t_(j+1) ≤ 4 (L+1)^2`. -/
theorem level (L : ℕ) (hL : 6 ≤ L) : ∃ j, L + 1 ≤ t (j + 1) - t j ∧
    2 * L + 2 ≤ t (j + 2) - t (j + 1) ∧ t (j + 1) ≤ 4 * (L + 1) ^ 2 := by
  classical
  have hex : ∃ j, 2 * (L + 1) ≤ t (j + 1) :=
    ⟨2 * L + 1, by
      have := add_le_t 0 (2 * L + 2); have h0 : t 0 = 4 := rfl
      rw [zero_add] at this; rw [show 2 * L + 1 + 1 = 2 * L + 2 by ring]; omega⟩
  set j := Nat.find hex
  have hj : 2 * (L + 1) ≤ t (j + 1) := Nat.find_spec hex
  have hp : t j < 2 * (L + 1) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; show 4 < _; omega
    · obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := Nat.find_min hex (show j' < j by omega)
      rw [hj']; omega
  have h4 := four_le_t j
  have hT : t (j + 1) = t j * t j := by rw [t_succ]; ring
  have hU : t (j + 2) = t (j + 1) * t (j + 1) := by
    rw [show j + 2 = j + 1 + 1 by ring, t_succ]; ring
  refine ⟨j, ?_, ?_, ?_⟩
  · have : 2 * t j ≤ t (j + 1) := by rw [hT]; nlinarith
    omega
  · have : 4 * t (j + 1) ≤ t (j + 2) := by
      rw [hU]; have := four_le_t (j + 1); nlinarith
    omega
  · rw [hT]; nlinarith

/-- **Unrestricted cover, degree two**: labels below `2^(4 (m+7)^2)` cover `α` at scale `m`. -/
theorem cover_quadratic (m : ℕ) : CoverNecessary.Cover α (2 ^ (4 * (m + 7) ^ 2)) m := by
  classical
  intro y
  set L := m + 6
  obtain ⟨j, hg1, hg2, hT⟩ := level L (by omega)
  set T := t (j + 1)
  obtain ⟨B, hBL, q, hq1, hq2⟩ := digits L y
  set f : ℕ → ℕ := fun b => T - (L - b)
  obtain ⟨Z, E, hE0, hE1, hE⟩ := sum_phase L j f (fun _ => j) B fun b hb =>
    ⟨hBL b hb, le_rfl, by omega, rfl⟩
  have hinj : ∀ b ∈ B, ∀ b' ∈ B, f b = f b' → b = b' := fun b hb b' hb' h => by
    have := hBL b hb; have := hBL b' hb'; simp only [f] at h; omega
  have hFe : (FourRun.pw (B.image f) : ℝ) = ∑ b ∈ B, (2 : ℝ) ^ f b := by
    rw [FourRun.pw, sum_image hinj]; push_cast; rfl
  refine ⟨FourRun.pw (B.image f), ?_, q - Z, ?_, ?_⟩
  · refine lt_of_lt_of_le (FourRun.pw_lt (m := T) fun p hp => ?_)
      (Nat.pow_le_pow_right (by norm_num) (by simpa [L] using hT))
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    have := hBL b hb; simp only [f]; omega
  · rw [hFe, hE]; push_cast; linarith
  · have hcard : B.card ≤ L := by
      simpa using card_le_card (show B ⊆ range L from fun b hb => mem_range.mpr (hBL b hb))
    have hs := err_small L (t (j + 2) - t (j + 1)) B.card (by omega) hcard
    have h2 : (1 : ℝ) / 2 ^ (m + 5) = 1 / 2 ^ L + 1 / 2 ^ L := by
      rw [show L = m + 5 + 1 by omega, pow_succ]; ring
    rw [hFe, hE, h2]; push_cast; linarith

/-- **Fibbinary cover, degree four**: fibbinary labels below `2^(16 (m+7)^4)` cover `1/α`
phases (`F α mod 1`) at scale `m`.  Odd-depth bits go to level `t_(j+1)`, even-depth bits
to `t_(j+2)`, so each block uses one parity of positions. -/
theorem fibCover_quartic (m : ℕ) : FourRun.PhaseCoverAt (1 / α) (16 * (m + 7) ^ 4) m := by
  classical
  intro y
  set L := m + 6
  obtain ⟨j, hg1, hg2, hT⟩ := level L (by omega)
  set T := t (j + 1)
  set U := t (j + 2)
  have hU : U = T * T := by
    show t (j + 2) = _; rw [show j + 2 = j + 1 + 1 by ring, t_succ]; ring
  obtain ⟨B, hBL, q, hq1, hq2⟩ := digits L y
  set blk : ℕ → ℕ := fun b => if (L - b) % 2 = 1 then j else j + 1
  set f : ℕ → ℕ := fun b => if (L - b) % 2 = 1 then T - (L - b) else U - (L - b)
  have hTU : t (j + 1) - t j ≤ t (j + 1 + 1) - t (j + 1) := gap_mono (Nat.le_succ j)
  obtain ⟨Z, E, hE0, hE1, hE⟩ := sum_phase L j f blk B fun b hb => by
    refine ⟨hBL b hb, ?_, ?_, ?_⟩ <;> simp only [blk, f] <;> split_ifs <;> first
      | omega | rfl
  have hLT : L + 1 ≤ T := by omega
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
  refine ⟨FourRun.pw (B.image f), ?_, FourRun.fib_pw hsep, q - Z, ?_, ?_⟩
  · have hUb : U ≤ 16 * (m + 7) ^ 4 := by
      rw [hU]; have : T ≤ 4 * (m + 7) ^ 2 := by simpa [L] using hT
      nlinarith
    refine lt_of_lt_of_le (FourRun.pw_lt (m := U) fun p hp => ?_)
      (Nat.pow_le_pow_right (by norm_num) hUb)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    have := hBL b hb; simp only [f]; split_ifs <;> omega
  · rw [div_div_eq_mul_div, div_one, hFe, hE]; push_cast; linarith
  · have hcard : B.card ≤ L := by
      simpa using card_le_card (show B ⊆ range L from fun b hb => mem_range.mpr (hBL b hb))
    have hs := err_small L (t (j + 2) - t (j + 1)) B.card (by omega) hcard
    have h2 : (1 : ℝ) / 2 ^ (m + 5) = 1 / 2 ^ L + 1 / 2 ^ L := by
      rw [show L = m + 5 + 1 by omega, pow_succ]; ring
    rw [div_div_eq_mul_div, div_one, hFe, hE, h2]; push_cast; linarith

end NormalNumbers.SqrtTwoRoutes.SharpDegrees
