/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RidoutEscape

/-!
# Square-root escape counts from squaring

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").  The
mechanism: a BBCP-type squaring argument in escape form.  Write `‖v‖ = dn v` and
`M_T(v) = Σ_(j<T) ‖4^j v‖`.

* Toolkit: `dn_add_le` (subadditive), `dn_add_int`, `dn_le_abs`, `M_add_le`, `M_sum_le`.
* `M_dyadic`: `M_T(c/4^k) ≤ L₀/2 + 1/3` for an integer `|c| ≤ 4^L₀` (positions `j ≥ k` vanish, the
  last `L₀` below `k` cost at most `1/2`, the rest a geometric series).
* `M_lower`: if `‖4^j v‖ ≥ 1/b` for all `j` and `b ≤ 8·4^k₀`, then `M_T(v) ≥ ⌊T/(k₀+1)⌋/8`
  (a run of norms below `1/8` multiplies by `4`, `EscapeBlocks.dn_mul_four`).
* Signed digits `r_j = round(4^j x)`, `e_j = r_(j+1) - 4 r_j`: `|e_j| ≤ 2` (`ee4_abs_le`),
  `e_j = 0` unless `j` escapes (`ee4_eq_zero`), `r_n/4^n = r_0 + Σ e_j/4^(j+1)` (`rr_telescope`).
* `square_escape`: if `‖4^j x²‖ ≥ 1/b` for all `j`, `b ≤ 8·4^k₀`, `4|round x| ≤ 4^L₀`, and `E`
  counts escapes below `n`, then `⌊T/(k₀+1)⌋/8 ≤ E (L₀/2 + 1/3) + (5/6) E² + 4^T (|x|+1)/(3·4^n)`.
  Square `z = r_n/4^n`: `z² = r_0² + 2 r_0 w + w²` has `≤ E + E²` dyadic terms, each cheap
  (`M_dyadic`), while `x² ≈ z²` keeps `M_T(x²)` linear in `T`.
* `escape_window` (`θ = h/(P√2)`, `P` odd, `P ∤ h`, so `θ² = h²/(2P²)` has floor `1/(2P²)`), and
  `escapes_ge`: at least `t` escapes among `B + j`, `j < n`, once
  `n ≥ B + e + 2 + (L + 1)(8 (t (B + e + 3) + t²) + 1)` (`h ≤ 4^e`, `P < 2^L`).

**POSITIVE (kernel), unconditional, non-resonant modes only.**  A window of length polynomial in
`t, B, log h, log P` holds `t` escapes, against the exponential windows of the Ridout routes.
Resonant modes `P ∣ h` (`θ = k/√2`, `θ²` dyadic) get NOTHING here.  Escapes count binary digit
changes only up to a factor `2`; no claim about base-4 digit changes.
-/

namespace NormalNumbers.SqrtTwoRoutes.SquareEscape

open Finset EscapeBlocks RidoutEscape

theorem dn_le_abs_sub (x : ℝ) (k : ℤ) : dn x ≤ |x - k| := round_le x k

theorem dn_le_abs (x : ℝ) : dn x ≤ |x| := by simpa using dn_le_abs_sub x 0

theorem dn_nonneg (x : ℝ) : 0 ≤ dn x := abs_nonneg _

theorem dn_add_le (a b : ℝ) : dn (a + b) ≤ dn a + dn b := by
  calc dn (a + b) ≤ |a + b - ((round a + round b : ℤ) : ℝ)| := dn_le_abs_sub _ _
    _ = |(a - round a) + (b - round b)| := by push_cast; ring_nf
    _ ≤ dn a + dn b := abs_add_le _ _

theorem dn_add_int (a : ℝ) (k : ℤ) : dn (a + k) = dn a := by
  unfold dn; rw [round_add_intCast]; push_cast; ring_nf

theorem dn_zero : dn 0 = 0 := by simp [dn]

theorem dn_int (k : ℤ) : dn k = 0 := by
  have := dn_add_int 0 k; rwa [zero_add, dn_zero] at this

/-- `M_T(v) = Σ_(j<T) ‖4^j v‖`. -/
noncomputable def M (T : ℕ) (v : ℝ) : ℝ := ∑ j ∈ range T, dn (4 ^ j * v)

theorem M_nonneg (T : ℕ) (v : ℝ) : 0 ≤ M T v := sum_nonneg fun _ _ => dn_nonneg _

theorem M_add_le (T : ℕ) (a b : ℝ) : M T (a + b) ≤ M T a + M T b := by
  unfold M; rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by rw [mul_add]; exact dn_add_le _ _

theorem M_zero (T : ℕ) : M T 0 = 0 := by simp [M, dn_zero]

theorem M_sum_le {ι : Type*} (T : ℕ) (s : Finset ι) (f : ι → ℝ) :
    M T (∑ i ∈ s, f i) ≤ ∑ i ∈ s, M T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (M_add_le T _ _).trans (by linarith)

/-- Adding an integer does not change `M`. -/
theorem M_add_int (T : ℕ) (v : ℝ) (k : ℤ) : M T (k + v) = M T v := by
  unfold M
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add, add_comm]
  have : (4 : ℝ) ^ j * k = ((4 ^ j * k : ℤ) : ℝ) := by push_cast; ring
  rw [this, dn_add_int]

/-- **Dyadic terms are cheap**: `M_T(c/4^k) ≤ L₀/2 + 1/3` for `|c| ≤ 4^L₀`. -/
theorem M_dyadic (T : ℕ) (c : ℤ) (k L₀ : ℕ) (hc : |(c : ℝ)| ≤ 4 ^ L₀) :
    M T (c / 4 ^ k) ≤ L₀ / 2 + 1 / 3 := by
  unfold M
  -- pointwise bound
  set g : ℕ → ℝ := fun j => if k ≤ j then 0 else if k ≤ j + L₀ then 1 / 2 else
    4 ^ j / 4 ^ (k - L₀) with hg
  have hpt : ∀ j, dn (4 ^ j * (c / 4 ^ k)) ≤ g j := by
    intro j
    simp only [hg]
    split_ifs with h1 h2
    · obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
      have : (4 : ℝ) ^ (k + d) * (c / 4 ^ k) = ((4 ^ d * c : ℤ) : ℝ) := by
        push_cast; rw [pow_add]; field_simp
      rw [this, dn_int]
    · exact dn_le_half _
    · refine (dn_le_abs _).trans ?_
      have hk : L₀ ≤ k := by omega
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ j),
        abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k)]
      have e : (4 : ℝ) ^ k = 4 ^ (k - L₀) * 4 ^ L₀ := by rw [← pow_add]; congr 1; omega
      rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 4 ^ j * 4 ^ (k - L₀))
      nlinarith
  refine (sum_le_sum fun j _ => hpt j).trans ?_
  -- the bound sum
  have hg0 : ∀ j, 0 ≤ g j := fun j => by simp only [hg]; split_ifs <;> positivity
  calc ∑ j ∈ range T, g j ≤ ∑ j ∈ range k, g j := by
        rcases le_or_gt T k with hTk | hTk
        · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hTk) fun j _ _ => hg0 j
        · rw [← sum_range_add_sum_Ico _ hTk.le]
          have : ∑ j ∈ Ico k T, g j = 0 :=
            sum_eq_zero fun j hj => by simp [hg, (mem_Ico.1 hj).1]
          rw [this, add_zero]
    _ ≤ L₀ / 2 + 1 / 3 := by
        rcases le_or_gt L₀ k with hLk | hLk
        · rw [← sum_range_add_sum_Ico _ (Nat.sub_le k L₀)]
          have h1 : ∑ j ∈ range (k - L₀), g j = ∑ j ∈ range (k - L₀), (4 : ℝ) ^ j / 4 ^ (k - L₀) :=
            sum_congr rfl fun j hj => by
              have := mem_range.1 hj
              simp [hg, show ¬ k ≤ j by omega, show ¬ k ≤ j + L₀ by omega]
          have h2 : ∑ j ∈ Ico (k - L₀) k, g j ≤ ∑ j ∈ Ico (k - L₀) k, (1 / 2 : ℝ) :=
            sum_le_sum fun j hj => by
              have := mem_Ico.1 hj
              simp only [hg, show ¬ k ≤ j by omega, if_false, show k ≤ j + L₀ by omega,
                if_true, le_refl]
          rw [h1]
          have h3 : ∑ j ∈ range (k - L₀), (4 : ℝ) ^ j / 4 ^ (k - L₀) ≤ 1 / 3 := by
            rw [← sum_div, geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1), div_div,
              div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) (k - L₀)]
          have h4 : ∑ j ∈ Ico (k - L₀) k, (1 / 2 : ℝ) = L₀ / 2 := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
            rw [show k - (k - L₀) = L₀ by omega]; ring
          linarith
        · have h2 : ∑ j ∈ range k, g j ≤ ∑ j ∈ range k, (1 / 2 : ℝ) :=
            sum_le_sum fun j hj => by
              have := mem_range.1 hj
              simp only [hg, show ¬ k ≤ j by omega, if_false, show k ≤ j + L₀ by omega,
                if_true, le_refl]
          rw [sum_const, card_range, nsmul_eq_mul] at h2
          have : (k : ℝ) ≤ L₀ := by exact_mod_cast hLk.le
          linarith

/-- **Lower bound from a rational floor**: if `‖4^j v‖ ≥ 1/b` for all `j` and `b ≤ 8·4^k₀`, then
`M_T(v) ≥ ⌊T/(k₀+1)⌋/8`. -/
theorem M_lower (v : ℝ) (b : ℝ) (hb0 : 0 < b) (k₀ : ℕ) (hbk : b ≤ 8 * 4 ^ k₀)
    (hfloor : ∀ j, 1 / b ≤ dn (4 ^ j * v)) (T : ℕ) :
    ((T / (k₀ + 1) : ℕ) : ℝ) / 8 ≤ M T v := by
  set w := k₀ + 1 with hw
  -- every window of `w` consecutive indices holds a norm at least `1/8`
  have hwin : ∀ s, ∃ l < w, 1 / 8 ≤ dn (4 ^ (s + l) * v) := by
    intro s
    by_contra hcon
    push Not at hcon
    have hrun : ∀ i < k₀, dn (4 ^ i * (4 ^ s * v)) < 1 / 8 := fun i hi => by
      have := hcon i (by omega); rwa [pow_add, mul_comm ((4 : ℝ) ^ s), mul_assoc] at this
    have hend := hcon k₀ (by omega)
    rw [pow_add, mul_comm ((4 : ℝ) ^ s), mul_assoc, dn_run _ k₀ hrun] at hend
    have hf := hfloor s
    have h4 : (0 : ℝ) < 4 ^ k₀ := by positivity
    have : (4 : ℝ) ^ k₀ * (1 / b) ≤ 4 ^ k₀ * dn (4 ^ s * v) := mul_le_mul_of_nonneg_left hf h4.le
    have h5 : (1 : ℝ) / 8 ≤ 4 ^ k₀ * (1 / b) := by
      rw [mul_one_div, le_div_iff₀ hb0]; linarith
    linarith
  -- sum over full windows
  have hblocks : ∀ q : ℕ, (q : ℝ) / 8 ≤ M (q * w) v := by
    intro q
    induction q with
    | zero => simp [M]
    | succ q ih =>
      unfold M at ih ⊢
      rw [show (q + 1) * w = q * w + w by ring, sum_range_add]
      obtain ⟨l, hl, hesc⟩ := hwin (q * w)
      have hblk : (1 : ℝ) / 8 ≤ ∑ x ∈ range w, dn (4 ^ (q * w + x) * v) :=
        hesc.trans (single_le_sum (f := fun x => dn (4 ^ (q * w + x) * v))
          (fun _ _ => dn_nonneg _) (mem_range.2 hl))
      push_cast
      linarith
  have hq := hblocks (T / w)
  have hmono : M (T / w * w) v ≤ M T v := by
    unfold M
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.div_mul_le_self T w))
      fun _ _ _ => dn_nonneg _
  linarith

/-! ### The signed base-4 digits of the rounded orbit -/

/-- `r_j = round(4^j x)`. -/
noncomputable def rr (x : ℝ) (j : ℕ) : ℤ := round ((4 : ℝ) ^ j * x)

/-- `e_j = r_(j+1) - 4 r_j`. -/
noncomputable def ee4 (x : ℝ) (j : ℕ) : ℤ := rr x (j + 1) - 4 * rr x j

theorem ee4_abs_le (x : ℝ) (j : ℕ) : |ee4 x j| ≤ 2 := by
  set y : ℝ := (4 : ℝ) ^ j * x
  have h1 : |(4 : ℝ) * y - round (4 * y)| ≤ 1 / 2 := abs_sub_round _
  have h2 : |y - round y| ≤ 1 / 2 := abs_sub_round _
  have hr : rr x (j + 1) = round (4 * y) := by
    unfold rr; congr 1; rw [pow_succ]; ring
  have hR : |((ee4 x j : ℤ) : ℝ)| < 3 := by
    unfold ee4; rw [hr]; push_cast
    have : ((round (4 * y) : ℤ) : ℝ) - 4 * (rr x j : ℝ) =
        -((4 * y - round (4 * y))) + 4 * (y - round y) := by unfold rr; ring
    rw [this]
    calc |-((4 * y - round (4 * y))) + 4 * (y - round y)|
        ≤ |4 * y - round (4 * y)| + 4 * |y - round y| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_mul]; norm_num
      _ < 3 := by linarith
  have : |ee4 x j| < 3 := by exact_mod_cast hR
  omega

theorem ee4_eq_zero (x : ℝ) (j : ℕ) (h : dn ((4 : ℝ) ^ j * x) < 1 / 8) : ee4 x j = 0 := by
  set y : ℝ := (4 : ℝ) ^ j * x
  have hr : rr x (j + 1) = round (4 * y) := by
    unfold rr; congr 1; rw [pow_succ]; ring
  have h4 : round (4 * y) = 4 * round y := by
    rw [round_eq_iff]
    have := abs_lt.1 h
    push_cast
    constructor <;> linarith [this.1, this.2]
  unfold ee4; rw [hr, h4]; unfold rr; ring

/-- Telescoping: `r_n/4^n = r_0 + Σ_(j<n) e_j/4^(j+1)`. -/
theorem rr_telescope (x : ℝ) (n : ℕ) :
    (rr x n : ℝ) / 4 ^ n = rr x 0 + ∑ j ∈ range n, (ee4 x j : ℝ) / 4 ^ (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    have : (rr x (n + 1) : ℝ) = 4 * rr x n + ee4 x n := by unfold ee4; push_cast; ring
    rw [this, pow_succ]; field_simp

theorem rr_approx (x : ℝ) (n : ℕ) : |x - (rr x n : ℝ) / 4 ^ n| ≤ 1 / (2 * 4 ^ n) := by
  have h := abs_sub_round ((4 : ℝ) ^ n * x)
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  rw [show x - (rr x n : ℝ) / 4 ^ n = ((4 : ℝ) ^ n * x - round ((4 : ℝ) ^ n * x)) / 4 ^ n by
    unfold rr; field_simp, abs_div, abs_of_pos h4, div_le_div_iff₀ h4 (by positivity)]
  nlinarith

/-- `M_T(y) ≤ 4^T |y| / 3`. -/
theorem M_le_abs (T : ℕ) (y : ℝ) : M T y ≤ 4 ^ T * |y| / 3 := by
  unfold M
  calc ∑ j ∈ range T, dn ((4 : ℝ) ^ j * y) ≤ ∑ j ∈ range T, (4 : ℝ) ^ j * |y| :=
        sum_le_sum fun j _ => (dn_le_abs _).trans (by rw [abs_mul, abs_of_pos (by positivity)])
    _ = |y| * ((4 ^ T - 1) / (4 - 1)) := by rw [← sum_mul, geom_sum_eq (by norm_num)]; ring
    _ ≤ 4 ^ T * |y| / 3 := by
        have := abs_nonneg y
        rw [show (4 : ℝ) - 1 = 3 by norm_num]
        nlinarith

open Classical in
/-- **Square-root escape inequality**.  If `‖4^j x²‖ ≥ 1/b` for all `j`,
`b ≤ 8·4^k₀` and `4|round x| ≤ 4^L₀`, then with `E` the number of escapes `‖4^j x‖ ≥ 1/8`,
`j < n`: `⌊T/(k₀+1)⌋/8 ≤ E (L₀/2 + 1/3) + (5/6) E² + 4^T (|x| + 1)/(3·4^n)`. -/
theorem square_escape (x b : ℝ) (hb0 : 0 < b) (k₀ : ℕ) (hbk : b ≤ 8 * 4 ^ k₀)
    (hfloor : ∀ j, 1 / b ≤ dn (4 ^ j * x ^ 2)) (L₀ n T : ℕ)
    (hr0 : 4 * |(round x : ℝ)| ≤ 4 ^ L₀) :
    ((T / (k₀ + 1) : ℕ) : ℝ) / 8 ≤
      (((range n).filter fun j => 1 / 8 ≤ dn (4 ^ j * x)).card : ℝ) * (L₀ / 2 + 1 / 3) +
        5 / 6 * (((range n).filter fun j => 1 / 8 ≤ dn (4 ^ j * x)).card : ℝ) ^ 2 +
        4 ^ T * (|x| + 1) / (3 * 4 ^ n) := by
  set Esc := (range n).filter fun j => 1 / 8 ≤ dn (4 ^ j * x) with hEsc
  set S := (range n).filter fun j => ee4 x j ≠ 0 with hS
  have hSE : S ⊆ Esc := fun j hj => by
    obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
    refine mem_filter.2 ⟨hj1, ?_⟩
    by_contra hlt; push Not at hlt
    exact hj2 (ee4_eq_zero x j hlt)
  have hcard : (S.card : ℝ) ≤ Esc.card := by exact_mod_cast card_le_card hSE
  obtain ⟨r0, hr0def⟩ : ∃ r0, r0 = rr x 0 := ⟨_, rfl⟩
  have hr0x : round x = r0 := by rw [hr0def]; simp [rr]
  rw [hr0x] at hr0
  set w : ℝ := ∑ j ∈ S, (ee4 x j : ℝ) / 4 ^ (j + 1) with hw
  have hwS : ∑ j ∈ range n, (ee4 x j : ℝ) / 4 ^ (j + 1) = w := by
    rw [hw, hS, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  set z : ℝ := (rr x n : ℝ) / 4 ^ n with hz
  have hzw : z = r0 + w := by rw [hz, rr_telescope, hwS, hr0def]
  -- upper bound on `M_T(z²)`
  have hw2 : w ^ 2 = ∑ j ∈ S, ∑ j' ∈ S, ((ee4 x j * ee4 x j' : ℤ) : ℝ) / 4 ^ (j + j' + 2) := by
    rw [hw, sq, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
    rw [show j + j' + 2 = (j + 1) + (j' + 1) by ring, pow_add]; push_cast; field_simp; ring
  have hrw : 2 * (r0 : ℝ) * w = ∑ j ∈ S, ((2 * r0 * ee4 x j : ℤ) : ℝ) / 4 ^ (j + 1) := by
    rw [hw, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  have hz2 : z ^ 2 = ((r0 ^ 2 : ℤ) : ℝ) + (∑ j ∈ S, ((2 * r0 * ee4 x j : ℤ) : ℝ) / 4 ^ (j + 1) +
      ∑ j ∈ S, ∑ j' ∈ S, ((ee4 x j * ee4 x j' : ℤ) : ℝ) / 4 ^ (j + j' + 2)) := by
    rw [← hrw, ← hw2, hzw]; push_cast; ring
  have hM1 : M T (∑ j ∈ S, ((2 * r0 * ee4 x j : ℤ) : ℝ) / 4 ^ (j + 1)) ≤
      S.card * (L₀ / 2 + 1 / 3) := by
    refine (M_sum_le T S _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j _ => M_dyadic T _ (j + 1) L₀ ?_
    push_cast
    have he := ee4_abs_le x j
    have he' : |(ee4 x j : ℝ)| ≤ 2 := by exact_mod_cast he
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg (r0 : ℝ), abs_nonneg (ee4 x j : ℝ)]
  have hM2 : M T (∑ j ∈ S, ∑ j' ∈ S, ((ee4 x j * ee4 x j' : ℤ) : ℝ) / 4 ^ (j + j' + 2)) ≤
      S.card ^ 2 * (1 / 2 + 1 / 3) := by
    refine (M_sum_le T S _).trans ?_
    have : ∀ j ∈ S, M T (∑ j' ∈ S, ((ee4 x j * ee4 x j' : ℤ) : ℝ) / 4 ^ (j + j' + 2)) ≤
        S.card * (1 / 2 + 1 / 3) := fun j _ => by
      refine (M_sum_le T S _).trans ?_
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun j' _ => ?_
      have := M_dyadic T (ee4 x j * ee4 x j') (j + j' + 2) 1 (by
        push_cast
        have h1 : |(ee4 x j : ℝ)| ≤ 2 := by exact_mod_cast ee4_abs_le x j
        have h2 : |(ee4 x j' : ℝ)| ≤ 2 := by exact_mod_cast ee4_abs_le x j'
        rw [abs_mul]; nlinarith [abs_nonneg (ee4 x j : ℝ), abs_nonneg (ee4 x j' : ℝ)])
      simpa using this
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]; ring
  have hMz : M T (z ^ 2) ≤ S.card * (L₀ / 2 + 1 / 3) + S.card ^ 2 * (1 / 2 + 1 / 3) := by
    rw [hz2, M_add_int]
    exact (M_add_le T _ _).trans (add_le_add hM1 hM2)
  -- bridge `x² → z²`
  have happ := rr_approx x n
  have h4n : (0 : ℝ) < 4 ^ n := by positivity
  have hdiff : |x ^ 2 - z ^ 2| ≤ (|x| + 1) / 4 ^ n := by
    have e : x ^ 2 - z ^ 2 = (x - z) * (x + z) := by ring
    rw [e, abs_mul]
    have hxz : |x - z| ≤ 1 / (2 * 4 ^ n) := happ
    have hsum : |x + z| ≤ 2 * |x| + 1 / (2 * 4 ^ n) := by
      have : x + z = 2 * x - (x - z) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two]; linarith
    have hs1 : 1 / (2 * 4 ^ n) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n)]
    calc |x - z| * |x + z| ≤ 1 / (2 * 4 ^ n) * (2 * |x| + 1 / (2 * 4 ^ n)) :=
          mul_le_mul hxz hsum (abs_nonneg _) (by positivity)
      _ ≤ 1 / (2 * 4 ^ n) * (2 * |x| + 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = (|x| + 1) / 4 ^ n := by field_simp
  have hbridge : M T (x ^ 2) ≤ M T (z ^ 2) + 4 ^ T * (|x| + 1) / (3 * 4 ^ n) := by
    have := M_add_le T (z ^ 2) (x ^ 2 - z ^ 2)
    rw [show z ^ 2 + (x ^ 2 - z ^ 2) = x ^ 2 by ring] at this
    have h2 := M_le_abs T (x ^ 2 - z ^ 2)
    have h3 : 4 ^ T * |x ^ 2 - z ^ 2| / 3 ≤ 4 ^ T * (|x| + 1) / (3 * 4 ^ n) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 4 ^ T)
      rw [mul_div_assoc'] at this
      rw [le_div_iff₀ h4n] at this
      nlinarith
    linarith
  have hlow := M_lower (x ^ 2) b hb0 k₀ hbk hfloor T
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hcard2 : (S.card : ℝ) ^ 2 ≤ (Esc.card : ℝ) ^ 2 := pow_le_pow_left₀ hS0 hcard 2
  have hL : (0 : ℝ) ≤ L₀ / 2 + 1 / 3 := by positivity
  have := mul_le_mul_of_nonneg_right hcard hL
  nlinarith

/-- A rational floor: `‖m/D‖ ≥ 1/D` when `D ∤ m`. -/
theorem dn_rat_floor (m D : ℤ) (hD : 0 < D) (hnd : ¬ D ∣ m) : 1 / (D : ℝ) ≤ dn (m / D) := by
  unfold dn
  set k := round ((m : ℝ) / D)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hne : m - k * D ≠ 0 := fun h => hnd ⟨k, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((m - k * D : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne; exact_mod_cast this
  rw [show (m : ℝ) / D - k = ((m - k * D : ℤ) : ℝ) / D by push_cast; field_simp, abs_div,
    abs_of_pos hD']
  exact div_le_div_of_nonneg_right h1 hD'.le

/-- **Non-resonant window bound** for `θ = h/(P√2)`, `P` odd, `P ∤ h`, `h ≤ 4^e`, `P < 2^L`:
with `E` the number of escapes `‖4^(B+j) θ‖ ≥ 1/8`, `j < n`,
`⌊T/(L+1)⌋/8 ≤ E ((B + e + 2)/2 + 1/3) + (5/6) E² + 4^T (4^B h + 1)/(3·4^n)`. -/
theorem escape_window (P h B e L n T : ℕ) (hP : 0 < P) (hPodd : Odd P) (hPh : ¬ P ∣ h)
    (he : h ≤ 4 ^ e) (hL : P < 2 ^ L) :
    ((T / (L + 1) : ℕ) : ℝ) / 8 ≤
      (((range n).filter fun j =>
          1 / 8 ≤ dn (4 ^ j * (4 ^ B * ((h : ℝ) / (P * √2))))).card : ℝ) *
          (((B + e + 2 : ℕ) : ℝ) / 2 + 1 / 3) +
        5 / 6 * (((range n).filter fun j =>
          1 / 8 ≤ dn (4 ^ j * (4 ^ B * ((h : ℝ) / (P * √2))))).card : ℝ) ^ 2 +
        4 ^ T * (4 ^ B * h + 1) / (3 * 4 ^ n) := by
  set x : ℝ := 4 ^ B * ((h : ℝ) / (P * √2)) with hx
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hs : (0 : ℝ) < √2 := by positivity
  have hs1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ 4 ^ B * h := by
    rw [hx]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hPs : (1 : ℝ) ≤ P * √2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hPs hh0]
  -- the rational floor for `x²`
  have hfloor : ∀ j, 1 / ((2 * P ^ 2 : ℕ) : ℝ) ≤ dn (4 ^ j * x ^ 2) := by
    intro j
    have hm : (4 : ℝ) ^ j * x ^ 2 = ((4 ^ j * 16 ^ B * h ^ 2 : ℕ) : ℤ) / ((2 * P ^ 2 : ℕ) : ℤ) := by
      rw [hx]; push_cast
      rw [show (16 : ℝ) ^ B = (4 ^ B) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
      rw [h2]
    rw [hm]
    have := dn_rat_floor ((4 ^ j * 16 ^ B * h ^ 2 : ℕ) : ℤ) ((2 * P ^ 2 : ℕ) : ℤ)
      (by positivity) (by
        rw [Int.natCast_dvd_natCast]
        intro hd
        have hP2 : P ^ 2 ∣ 4 ^ j * 16 ^ B * h ^ 2 := (Dvd.intro_left 2 rfl).trans hd
        have hc2 : Nat.Coprime P 2 := Nat.coprime_two_right.2 hPodd
        have e24 : 4 ^ j * 16 ^ B = 2 ^ (2 * j + 4 * B) := by
          rw [pow_add, pow_mul, pow_mul]; norm_num
        have hcop : Nat.Coprime (P ^ 2) (4 ^ j * 16 ^ B) := by
          rw [e24]; exact (hc2.pow_right _).pow_left 2
        have := hcop.dvd_of_dvd_mul_left hP2
        exact hPh ((Nat.pow_dvd_pow_iff two_ne_zero).1 this))
    simpa using this
  have hbk : ((2 * P ^ 2 : ℕ) : ℝ) ≤ 8 * 4 ^ L := by
    have : 2 * P ^ 2 ≤ 8 * 4 ^ L := by
      have h1 : P ^ 2 < (2 ^ L) ^ 2 := Nat.pow_lt_pow_left hL two_ne_zero
      rw [← pow_mul, mul_comm L 2, pow_mul] at h1; norm_num at h1; omega
    exact_mod_cast this
  have hr0 : 4 * |(round x : ℝ)| ≤ 4 ^ (B + e + 2) := by
    have hr : |(round x : ℝ)| ≤ x + 1 / 2 := by
      have := abs_sub_round x
      have h0 : (0 : ℝ) ≤ round x := by
        have : (0 : ℤ) ≤ round x := by
          rw [round_eq]; exact Int.floor_nonneg.2 (by linarith)
        exact_mod_cast this
      rw [abs_of_nonneg h0]; rw [abs_le] at this; linarith [this.1]
    have he' : (h : ℝ) ≤ 4 ^ e := by exact_mod_cast he
    have e1 : (4 : ℝ) ^ (B + e + 2) = 16 * (4 ^ B * 4 ^ e) := by rw [pow_add, pow_add]; ring
    have h4B : (1 : ℝ) ≤ 4 ^ B * 4 ^ e := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    have : 4 ^ B * (h : ℝ) ≤ 4 ^ B * 4 ^ e := mul_le_mul_of_nonneg_left he' (by positivity)
    rw [e1]; nlinarith
  have := square_escape x _ (by positivity) L hbk hfloor (B + e + 2) n T hr0
  have htail : 4 ^ T * (|x| + 1) / (3 * 4 ^ n) ≤ 4 ^ T * (4 ^ B * h + 1) / (3 * 4 ^ n) := by
    rw [abs_of_nonneg hx0]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

open Classical in
/-- **Polynomial escape guarantee** (non-resonant `θ = h/(P√2)`): if
`n ≥ B + e + 2 + (L + 1)(8 (t (B + e + 3) + t²) + 1)` then at least `t` of the positions
`B + j`, `j < n`, escape. -/
theorem escapes_ge (P h B e L t n : ℕ) (hP : 0 < P) (hPodd : Odd P) (hPh : ¬ P ∣ h)
    (he : h ≤ 4 ^ e) (hL : P < 2 ^ L)
    (hn : B + e + 2 + (L + 1) * (8 * (t * (B + e + 3) + t ^ 2) + 1) ≤ n) :
    t ≤ ((range n).filter fun j => 1 / 8 ≤ dn (4 ^ j * (4 ^ B * ((h : ℝ) / (P * √2))))).card := by
  set E := ((range n).filter fun j => 1 / 8 ≤ dn (4 ^ j * (4 ^ B * ((h : ℝ) / (P * √2))))).card
  by_contra hlt
  push Not at hlt
  set T := n - (B + e + 2) with hT
  set Q := t * (B + e + 3) + t ^ 2 with hQ
  have hw := escape_window P h B e L n T hP hPodd hPh he hL
  -- the left side is at least `Q + 1/8`
  have hTq : 8 * Q + 1 ≤ T / (L + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : (L + 1) * (8 * Q + 1) ≤ T := by omega
    linarith [mul_comm (L + 1) (8 * Q + 1)]
  have hlhs : (Q : ℝ) + 1 / 8 ≤ ((T / (L + 1) : ℕ) : ℝ) / 8 := by
    have : ((8 * Q + 1 : ℕ) : ℝ) ≤ ((T / (L + 1) : ℕ) : ℝ) := by exact_mod_cast hTq
    push_cast at this; linarith
  -- the tail is at most `1/24`
  have he4 : (h : ℝ) ≤ 4 ^ e := by exact_mod_cast he
  have hTn : T + (B + e + 2) = n := by omega
  have htail : 4 ^ T * (4 ^ B * (h : ℝ) + 1) / (3 * 4 ^ n) ≤ 1 / 24 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), ← hTn, pow_add, pow_add, pow_add]
    have h1 : (1 : ℝ) ≤ 4 ^ B * 4 ^ e := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    have h2 : 4 ^ B * (h : ℝ) + 1 ≤ 2 * (4 ^ B * 4 ^ e) := by
      have := mul_le_mul_of_nonneg_left he4 (by positivity : (0 : ℝ) ≤ 4 ^ B); linarith
    have h3 : (0 : ℝ) ≤ 4 ^ T := by positivity
    have := mul_le_mul_of_nonneg_left h2 h3
    nlinarith
  -- the right side is below `Q + 1/8` when `E ≤ t - 1`
  have hE : (E : ℝ) + 1 ≤ t := by exact_mod_cast hlt
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hBe : (0 : ℝ) ≤ ((B + e + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hQr : (Q : ℝ) = t * ((B + e + 2 : ℕ) + 1) + (t : ℝ) ^ 2 := by
    rw [hQ]; push_cast; ring
  have hrhs : (E : ℝ) * (((B + e + 2 : ℕ) : ℝ) / 2 + 1 / 3) + 5 / 6 * (E : ℝ) ^ 2 ≤
      (t - 1) * (((B + e + 2 : ℕ) : ℝ) + 1) + ((t : ℝ) - 1) ^ 2 := by
    have hEt : (E : ℝ) ≤ t - 1 := by linarith
    nlinarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  nlinarith

end NormalNumbers.SqrtTwoRoutes.SquareEscape
