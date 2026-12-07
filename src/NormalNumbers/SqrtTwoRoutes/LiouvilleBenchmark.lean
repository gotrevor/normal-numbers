/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PolyClass

/-!
# A Liouville benchmark for the polynomial class

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

`α = Σ_j 2^-t_j` with `t_0 = 4`, `t_(j+1) = t_j^2`.

* `trunc_eq`: the `j`-th truncation is `P_j / 2^(t_j)` with `P_j` odd (`P_odd`).
* `tail_le`: the tail after `j` is at most `2 · 2^-(t_(j+1))`.
* `polySep`: `|q α - p| ≥ 2^-(5 (log₂ q + 1)^2)` for every `q ≥ 1`.  Take the first `j` with
  `2^(t_j) > 2q`: `q P_j - p 2^(t_j) ≠ 0` (oddness), the tail costs at most half, and
  minimality gives `t_j ≤ (log₂ q + 1)^2`.
* `fibCover_poly`: hence (`PolyClass.poly_iff`) fibbinary `F` with `F α mod 1` in every window
  of width `2^-(m+5)` at a POLYNOMIAL bit budget.
* `quadratic_floor`: conversely ANY labels covering at `m = t_j` need `B ≥ 2^(t_j^2 - t_j - 3)`
  (`CoverNecessary.separation` at `q = 2^(t_j)`).
* `no_linear`: so no linear budget, even unrestricted.

**Calibration (kernel).**  A concrete phase in the polynomial class and outside the linear class,
so `poly_iff` is not `ExponentCover.linear_iff` in disguise.  Not a Shakespeare result.
-/

namespace NormalNumbers.SqrtTwoRoutes.LiouvilleBenchmark

open Finset PolyClass

/-- `t_0 = 4`, `t_(j+1) = t_j^2`. -/
def t : ℕ → ℕ
  | 0 => 4
  | j + 1 => t j ^ 2

theorem four_le_t : ∀ j, 4 ≤ t j
  | 0 => le_rfl
  | j + 1 => by have := four_le_t j; show 4 ≤ t j ^ 2; nlinarith

theorem t_succ (j : ℕ) : t (j + 1) = t j ^ 2 := rfl

theorem t_succ_ge (j : ℕ) : t j + 1 ≤ t (j + 1) := by
  have := four_le_t j; rw [t_succ]; nlinarith

theorem add_le_t (j : ℕ) : ∀ i, t j + i ≤ t (j + i)
  | 0 => by simp
  | i + 1 => by
    rw [show j + (i + 1) = j + i + 1 by ring]
    have := add_le_t j i; have := t_succ_ge (j + i); omega

theorem t_mono : Monotone t := monotone_nat_of_le_succ fun j => by have := t_succ_ge j; omega

noncomputable def term (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ t j

theorem term_le (j : ℕ) : term j ≤ (1 / 2 : ℝ) ^ j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := add_le_t 0 j; simp at this; omega)

theorem summable_term : Summable term :=
  Summable.of_nonneg_of_le (fun j => by unfold term; positivity) term_le
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- The benchmark phase. -/
noncomputable def α : ℝ := ∑' j, term j

/-- Numerator of the `j`-th truncation. -/
def P (j : ℕ) : ℕ := ∑ i ∈ range (j + 1), 2 ^ (t j - t i)

theorem trunc_eq (j : ℕ) : ∑ i ∈ range (j + 1), term i = (P j : ℝ) / 2 ^ t j := by
  rw [P, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hij : t i ≤ t j := t_mono (by simp at hi; omega)
  unfold term
  push_cast
  rw [eq_div_iff (by positivity), pow_sub₀ (2 : ℝ) (by norm_num) hij, one_div_pow]
  field_simp

theorem P_odd (j : ℕ) : Odd (P j) := by
  rw [P, sum_range_succ, Nat.sub_self, pow_zero]
  refine Even.add_one (even_sum _ fun i hi => ?_)
  have : t i < t j := by
    simp at hi
    exact lt_of_lt_of_le (by have := t_succ_ge i; omega) (t_mono (show i + 1 ≤ j by omega))
  exact (Nat.even_pow' (by omega)).mpr even_two

theorem tail_le (j : ℕ) : ∑' i, term (i + (j + 1)) ≤ 2 * (1 / 2 : ℝ) ^ t (j + 1) := by
  have hg : Summable fun i : ℕ => (1 / 2 : ℝ) ^ t (j + 1) * (1 / 2 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hf : Summable fun i => term (i + (j + 1)) :=
    (summable_nat_add_iff (j + 1)).mpr summable_term
  calc ∑' i, term (i + (j + 1)) ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ t (j + 1) * (1 / 2 : ℝ) ^ i :=
        Summable.tsum_le_tsum (fun i => by
          unfold term; rw [← pow_add]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by have := add_le_t (j + 1) i; rw [add_comm i]; omega)) hf hg
    _ = 2 * (1 / 2 : ℝ) ^ t (j + 1) := by rw [tsum_mul_left, tsum_geometric_two]; ring

theorem tail_nonneg (j : ℕ) : 0 ≤ ∑' i, term (i + (j + 1)) :=
  tsum_nonneg fun i => by unfold term; positivity

theorem α_split (j : ℕ) : α = (P j : ℝ) / 2 ^ t j + ∑' i, term (i + (j + 1)) := by
  rw [α, ← Summable.sum_add_tsum_nat_add (j + 1) summable_term, trunc_eq]

theorem α_pos : 0 < α := by
  rw [α_split 0]
  have : (0 : ℝ) < (P 0 : ℝ) / 2 ^ t 0 := by
    have := (P_odd 0).pos; positivity
  linarith [tail_nonneg 0]

/-- `2^(2t+1) ≤ 2^(t^2)` for `t ≥ 4`, as reals. -/
theorem sq_gap (j : ℕ) : 2 * ((2 : ℝ) ^ t j) ^ 2 ≤ 2 ^ t (j + 1) := by
  have h4 := four_le_t j
  rw [t_succ, ← pow_mul, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- **Polynomial-log separation**: `|q α - p| ≥ 2^-(5 (log₂ q + 1)^2)`. -/
theorem polySep : PolySep (1 / α) 5 2 := by
  classical
  intro q hq p
  rw [div_div_eq_mul_div, div_one]
  have hex : ∃ j, 2 * q < 2 ^ t j := ⟨2 * q, by
    have := add_le_t 0 (2 * q)
    exact lt_of_lt_of_le (Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by norm_num) (by simp at this; omega))⟩
  set j := Nat.find hex
  have hj : 2 * q < 2 ^ t j := Nat.find_spec hex
  set Q : ℕ := 2 ^ t j with hQ
  have hQr : (0 : ℝ) < Q := by positivity
  have hqQ : (2 * q : ℝ) < Q := by exact_mod_cast hj
  -- the integer `N = q P - p Q` is nonzero
  set N : ℤ := (q : ℤ) * P j - p * Q
  have hN : N ≠ 0 := by
    intro h0
    have hdvd : (Q : ℤ) ∣ ((q * P j : ℕ) : ℤ) := ⟨p, by push_cast; linarith⟩
    have hdvd' : Q ∣ q * P j := Int.natCast_dvd_natCast.mp hdvd
    have hcop : Nat.Coprime Q (P j) := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (P_odd j))
    have := Nat.le_of_dvd hq (hcop.dvd_of_dvd_mul_right hdvd')
    omega
  have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN
  have hQe : (Q : ℝ) = 2 ^ t j := by rw [hQ]; push_cast; ring
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ∑' i, term (i + (j + 1)) := ⟨_, rfl⟩
  have hα : α = (P j : ℝ) / 2 ^ t j + τ := by rw [hτ]; exact α_split j
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact tail_nonneg j
  have hτ1 : τ ≤ 2 * (1 / 2 : ℝ) ^ t (j + 1) := by rw [hτ]; exact tail_le j
  have hsplit : (q : ℝ) * α - p = N / Q + q * τ := by
    rw [hα, ← hQe]; simp only [N]; push_cast; field_simp; ring
  have htail : (q : ℝ) * τ ≤ 1 / (2 * Q) := by
    have h2 := sq_gap j
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hT : (0 : ℝ) < 2 ^ t (j + 1) := by positivity
    have e : (1 / 2 : ℝ) ^ t (j + 1) = 1 / 2 ^ t (j + 1) := by rw [one_div_pow]
    rw [e] at hτ1
    rw [le_div_iff₀ (by positivity)]
    calc (q : ℝ) * τ * (2 * Q) ≤ q * (2 * (1 / 2 ^ t (j + 1))) * (2 * Q) := by gcongr
      _ = 2 * (2 * q) * Q / 2 ^ t (j + 1) := by ring
      _ ≤ 2 * Q * Q / 2 ^ t (j + 1) := by gcongr
      _ ≤ 1 := by rw [div_le_one hT, hQe]; nlinarith
  have hfirst : 1 / (Q : ℝ) ≤ |(N : ℝ) / Q| := by
    rw [abs_div, abs_of_pos hQr]; exact div_le_div_of_nonneg_right hN1 hQr.le
  have hlow : 1 / (2 * (Q : ℝ)) ≤ |(q : ℝ) * α - p| := by
    rw [hsplit]
    have := abs_sub_abs_le_abs_sub ((N : ℝ) / Q) (-(q * τ))
    rw [sub_neg_eq_add, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg q) hτ0)] at this
    have e : 1 / (2 * (Q : ℝ)) = 1 / Q - 1 / (2 * Q) := by field_simp; ring
    linarith
  -- `t j + 1 ≤ 5 (log₂ q + 1)^2`
  have hexp : t j + 1 ≤ 5 * (Nat.log 2 q + 1) ^ 2 := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; show 5 ≤ _; nlinarith [Nat.zero_le (Nat.log 2 q)]
    · obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hmin : ¬ 2 * q < 2 ^ t j' := Nat.find_min hex (show j' < j by omega)
      have hle : 2 ^ t j' ≤ q * 2 := by omega
      have hlog : t j' ≤ Nat.log 2 q + 1 := by
        rw [← Nat.log_mul_base (by norm_num) (by omega)]
        exact Nat.le_log_of_pow_le (by norm_num) hle
      rw [hj', t_succ]
      have := Nat.pow_le_pow_left hlog 2
      nlinarith [Nat.zero_le ((Nat.log 2 q + 1) ^ 2)]
  refine le_trans ?_ hlow
  apply one_div_le_one_div_of_le (by positivity)
  have : (2 * (Q : ℝ)) = 2 ^ (t j + 1) := by rw [hQ, pow_succ]; push_cast; ring
  rw [this]
  exact pow_le_pow_right₀ (by norm_num) hexp

/-- **Fibbinary cover of `F α` at a polynomial budget.** -/
theorem fibCover_poly : ∃ C d : ℕ, ∀ m, FourRun.PhaseCoverAt (1 / α) (C * (m + 1) ^ d) m :=
  (poly_iff (one_div_pos.mpr α_pos)).mpr ⟨5, 2, polySep⟩

/-- **Quadratic floor, any labels**: covering at `m = t_j` needs `B ≥ 2^(t_j^2 - t_j - 3)`. -/
theorem quadratic_floor (j B : ℕ) (hC : CoverNecessary.Cover α B (t j)) :
    2 ^ (t j ^ 2 - t j - 3) ≤ B := by
  have hs := CoverNecessary.separation hC (2 ^ t j) le_rfl
    (Nat.pow_lt_pow_right (by norm_num) (by omega)) (P j)
  have hval : ((2 ^ t j : ℕ) : ℝ) * α - (P j : ℤ) = 2 ^ t j * ∑' i, term (i + (j + 1)) := by
    rw [α_split j]; push_cast; field_simp; ring
  rw [hval, abs_of_nonneg (mul_nonneg (by positivity) (tail_nonneg j))] at hs
  have h1 := tail_le j
  have hB : (0 : ℝ) < B := by
    obtain ⟨F, hF, -⟩ := hC 0
    exact_mod_cast (show 0 < B by omega)
  have h4 := four_le_t j
  -- `1/(4B) ≤ 2^t · 2 · 2^-(t^2)`, so `2^(t^2) ≤ 8 · 2^t · B`
  have key : (2 : ℝ) ^ (t j ^ 2) ≤ 2 ^ (t j + 3) * B := by
    have e : (1 / 2 : ℝ) ^ t (j + 1) = 1 / 2 ^ (t j ^ 2) := by rw [t_succ, one_div_pow]
    rw [e] at h1
    have hT : (0 : ℝ) < 2 ^ (t j ^ 2) := by positivity
    have h2 : 1 / (4 * (B : ℝ)) ≤ 2 ^ t j * (2 * (1 / 2 ^ (t j ^ 2))) :=
      hs.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [div_le_iff₀ (by positivity)] at h2
    rw [pow_add]
    have : (2 : ℝ) ^ t j * (2 * (1 / 2 ^ (t j ^ 2))) * (4 * B) * 2 ^ (t j ^ 2) =
        2 ^ t j * 2 ^ 3 * B := by field_simp; ring
    nlinarith
  have hsplit : t j ^ 2 = (t j ^ 2 - t j - 3) + (t j + 3) := by
    have : t j + 3 ≤ t j ^ 2 := by nlinarith
    omega
  rw [hsplit, pow_add] at key
  have hpos : (0 : ℝ) < 2 ^ (t j + 3) := by positivity
  have : (2 : ℝ) ^ (t j ^ 2 - t j - 3) ≤ B := by nlinarith
  exact_mod_cast this

/-- **No linear budget**, even with unrestricted labels. -/
theorem no_linear : ¬ ∃ C : ℕ, ∀ m, CoverNecessary.Cover α (2 ^ (C * (m + 1))) m := by
  rintro ⟨C, hC⟩
  set j := C + 1
  have ht : C + 5 ≤ t j := by
    have := add_le_t 0 j; rw [zero_add] at this; have : t 0 = 4 := rfl; omega
  have h := quadratic_floor j _ (hC (t j))
  have := (Nat.pow_le_pow_iff_right (by norm_num)).mp h
  have h5 : (C + 5) * t j ≤ t j ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ ht
  have e1 : C * (t j + 1) = C * t j + C := by ring
  have e2 : (C + 5) * t j = C * t j + 5 * t j := by ring
  omega

end NormalNumbers.SqrtTwoRoutes.LiouvilleBenchmark
