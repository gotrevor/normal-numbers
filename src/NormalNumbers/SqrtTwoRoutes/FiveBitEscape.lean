/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlockReal
import NormalNumbers.SqrtTwoRoutes.PeriodicSound

/-!
# Cell-coding escapes: irrationals whose four multiples `x, 3x, 5x, 7x` all avoid a 5-bit word

Read `docs/sqrt-two-routes/windowed-blocks.md` ("Scaling").  Cell `j = ⌊3360 · frac(2^n x)⌋`;
the five bits of `m x` at `n` are `⌊32mj/3360⌋ mod 32` for `m ∈ {1, 3, 5, 7}`.  Take a start cell
`j₀` and two distinct 13-bit return blocks `U ≠ U'` whose walks from `j₀` avoid a code `w` in all
four streams (checked by `decide`).  Then `x = (j₀ + t)/3360` is irrational, with
`t = blockReal 13 B` and `U'` placed at the powers of two.  Its cell sequence is the walk of `t`'s
bits (`cell_eq_path`), so no stream ever shows `w` (`escape_of_walks`).

Instances (witnesses checked independently by `experiments/five_bit_witnesses.py`):
* `escape_00011`: `j₀ = 959`, `U = AB`, `U' = BA` with `A = 0000111111`, `B = 111`.
* `escape_11100`: the complement, `j₀ = 3359 − 959 = 2400`, complemented blocks.

These are the two five-bit words not handled by the sparse family.  Weight: half of the
finite proof that `{1, 3, 5, 7}` forces no single 5-bit word on arbitrary irrationals.  It says
nothing about the actual `√2` streams.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveBitEscape

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock

/-- Five bits of `m x`, read from a 3360-cell. -/
def code5 (m j : ℕ) : ℕ := 32 * m * j / 3360 % 32

/-- One step of the cell walk. -/
def stepC (j d : ℕ) : ℕ := (2 * j + d) % 3360

/-- Bit `r` (from the top) of a 13-bit block. -/
def bitW (W r : ℕ) : ℕ := W / 2 ^ (12 - r) % 2

/-- The walk after `r` bits of `W`, from `j₀`. -/
def walk (j₀ W : ℕ) : ℕ → ℕ
  | 0 => j₀
  | r + 1 => stepC (walk j₀ W r) (bitW W r)

/-- The walk returns to `j₀` after 13 bits and no visited cell shows code `w` in any stream. -/
def walkOK (j₀ W w : ℕ) : Bool :=
  walk j₀ W 13 == j₀ && (List.range 13).all fun r =>
    [1, 3, 5, 7].all fun m => code5 m (walk j₀ W r) != w

theorem walkOK_spec {j₀ W w : ℕ} (h : walkOK j₀ W w = true) :
    walk j₀ W 13 = j₀ ∧ ∀ r < 13, ∀ m ∈ [1, 3, 5, 7], code5 m (walk j₀ W r) ≠ w := by
  unfold walkOK at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun r hr m hm => ?_⟩
  have := h.2 r (List.mem_range.mpr hr)
  rw [List.all_eq_true] at this
  exact bne_iff_ne.mp (this m hm)

/-- Five consecutive digits read `⌊32 u⌋`. -/
theorem five_bits (y : ℝ) (n : ℕ) :
    (16 * dg y n + 8 * dg y (n + 1) + 4 * dg y (n + 2) + 2 * dg y (n + 3) + dg y (n + 4) : ℤ)
      = ⌊32 * orb y n⌋ := by
  have step : ∀ (k : ℕ) (i : ℕ), ⌊(2 : ℝ) ^ (k + 1) * orb y i⌋
      = 2 ^ k * (dg y i : ℤ) + ⌊(2 : ℝ) ^ k * orb y (i + 1)⌋ := by
    intro k i
    have e : orb y (i + 1) = 2 * orb y i - ⌊2 * orb y i⌋ := by rw [orb_succ, Int.fract]
    rw [e, dg_int, show (2 : ℝ) ^ k * (2 * orb y i - ⌊2 * orb y i⌋) = (2 : ℝ) ^ (k + 1) * orb y i -
      ((2 ^ k * ⌊2 * orb y i⌋ : ℤ) : ℝ) by push_cast; ring, Int.floor_sub_intCast]
    ring
  have h4 := step 4 n
  have h3 := step 3 (n + 1)
  have h2 := step 2 (n + 2)
  have h1 := step 1 (n + 3)
  have h0 : ⌊(2 : ℝ) ^ 1 * orb y (n + 4)⌋ = (dg y (n + 4) : ℤ) := by rw [pow_one, dg_int]
  norm_num at h4 h3 h2 h1 h0
  simp only [Nat.add_assoc, Nat.reduceAdd] at h3 h2 h1
  rw [h4, h3, h2, h1, h0]
  ring

theorem floor_32_fract (a : ℝ) : ⌊32 * Int.fract a⌋ = ⌊32 * a⌋ % 32 := by
  have e : 32 * Int.fract a = 32 * a - ((32 * ⌊a⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
  have h0 : 0 ≤ ⌊32 * Int.fract a⌋ := Int.floor_nonneg.mpr (by
    have := Int.fract_nonneg a; positivity)
  have h8 : ⌊32 * Int.fract a⌋ < 32 := by
    rw [Int.floor_lt]; have := Int.fract_lt_one a; push_cast; linarith
  rw [e, Int.floor_sub_intCast] at h0 h8 ⊢
  omega

/-- The cell path driven by the digits of `t`. -/
noncomputable def path (j₀ : ℕ) (t : ℝ) : ℕ → ℕ
  | 0 => j₀
  | n + 1 => stepC (path j₀ t n) (dg t n)

theorem path_lt (j₀ : ℕ) (hj : j₀ < 3360) (t : ℝ) : ∀ n, path j₀ t n < 3360
  | 0 => hj
  | n + 1 => Nat.mod_lt _ (by norm_num)

/-- **The orbit of `(j₀ + t)/3360` follows the digit path of `t`.** -/
theorem orb_eq_path {j₀ : ℕ} (hj : j₀ < 3360) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ n, 3360 * orb ((j₀ + t) / 3360) n = path j₀ t n + orb t n := by
  intro n
  induction n with
  | zero =>
    have hj1 : j₀ + 1 ≤ 3360 := hj
    have hj' : (j₀ : ℝ) + 1 ≤ 3360 := by exact_mod_cast hj1
    have hx : orb ((j₀ + t) / 3360) 0 = (j₀ + t) / 3360 := by
      unfold orb; rw [pow_zero, one_mul, Int.fract_eq_self]
      constructor <;> [positivity; (rw [div_lt_one (by norm_num)]; linarith)]
    have ht : orb t 0 = t := by unfold orb; rw [pow_zero, one_mul, Int.fract_eq_self]; exact ⟨ht0, ht1⟩
    rw [hx, ht]; simp [path]; ring
  | succ n ih =>
    set P := path j₀ t n
    set τ := orb t n
    have hP := path_lt j₀ hj t n
    have hd := dg_le t n
    have hτ' : orb t (n + 1) = 2 * τ - (dg t n : ℝ) := by
      rw [orb_succ, Int.fract, ← dg_int]; push_cast; ring
    have hτ0 := orb_nonneg t (n + 1)
    have hτ1 := orb_lt_one t (n + 1)
    have hx : orb ((j₀ + t) / 3360) (n + 1) = Int.fract (2 * orb ((j₀ + t) / 3360) n) :=
      orb_succ _ n
    have h2 : 2 * orb ((j₀ + t) / 3360) n
        = ((2 * P + dg t n : ℕ) + orb t (n + 1)) / 3360 := by
      rw [hτ']; push_cast; linarith
    show 3360 * orb ((j₀ + t) / 3360) (n + 1) = (stepC P (dg t n) : ℝ) + orb t (n + 1)
    rw [hx, h2]
    unfold stepC
    rcases Nat.lt_or_ge (2 * P + dg t n) 3360 with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, Int.fract_eq_self.mpr]
      · ring
      · have hlt1 : 2 * P + dg t n + 1 ≤ 3360 := hlt
        have : ((2 * P + dg t n : ℕ) : ℝ) + 1 ≤ 3360 := by exact_mod_cast hlt1
        exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hτ0) (by norm_num),
          by rw [div_lt_one (by norm_num)]; linarith⟩
    · have hlt2 : 2 * P + dg t n - 3360 < 3360 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      have e : (((2 * P + dg t n : ℕ) : ℝ) + orb t (n + 1)) / 3360
          = (((2 * P + dg t n - 3360 : ℕ) : ℝ) + orb t (n + 1)) / 3360 + ((1 : ℤ) : ℝ) := by
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [e, Int.fract_add_intCast, Int.fract_eq_self.mpr]
      · ring
      · have hlt3 : 2 * P + dg t n - 3360 + 1 ≤ 3360 := hlt2
        have : ((2 * P + dg t n - 3360 : ℕ) : ℝ) + 1 ≤ 3360 := by exact_mod_cast hlt3
        exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hτ0) (by norm_num),
          by rw [div_lt_one (by norm_num)]; linarith⟩

/-- The five bits of `m x` at `n` are `code5 m (path n)`. -/
theorem bits5_path {j₀ : ℕ} (hj : j₀ < 3360) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n m : ℕ)
    (hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) :
    16 * dg ((m : ℝ) * ((j₀ + t) / 3360)) n + 8 * dg ((m : ℝ) * ((j₀ + t) / 3360)) (n + 1) +
      4 * dg ((m : ℝ) * ((j₀ + t) / 3360)) (n + 2) + 2 * dg ((m : ℝ) * ((j₀ + t) / 3360)) (n + 3) +
      dg ((m : ℝ) * ((j₀ + t) / 3360)) (n + 4) = code5 m (path j₀ t n) := by
  set x := (j₀ + t) / 3360
  have he := orb_eq_path hj ht0 ht1 n
  have hτ0 := orb_nonneg t n
  have hτ1 := orb_lt_one t n
  set c := path j₀ t n
  have key := five_bits ((m : ℝ) * x) n
  rw [orb_mul, floor_32_fract, ← mul_assoc] at key
  obtain ⟨q, hq, hmq⟩ : ∃ q, 0 < q ∧ 32 * m * q = 3360 := by
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨105, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num⟩
    · exact ⟨21, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num⟩
  have hfl : ⌊32 * (m : ℝ) * orb x n⌋ = ((c / q : ℕ) : ℤ) := by
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have e : (32 * m : ℝ) * orb x n = (c + orb t n) / q := by
      rw [eq_div_iff hqr.ne']
      have : (32 * m * q : ℝ) = 3360 := by exact_mod_cast hmq
      nlinarith
    obtain ⟨k, hk⟩ : ∃ k, k = c / q := ⟨_, rfl⟩
    rw [← hk]
    have k1 : q * k ≤ c := hk ▸ Nat.mul_div_le c q
    have k2 : c + 1 ≤ q * (k + 1) := by
      have := Nat.lt_mul_div_succ c hq; rw [← hk] at this; linarith
    have r1 : ((q * k : ℕ) : ℝ) ≤ c := by exact_mod_cast k1
    have r2 : ((c + 1 : ℕ) : ℝ) ≤ ((q * (k + 1) : ℕ) : ℝ) := by exact_mod_cast k2
    push_cast at r1 r2
    rw [e, Int.floor_eq_iff, le_div_iff₀ hqr, div_lt_iff₀ hqr]
    have : ((k : ℤ) : ℝ) = (k : ℝ) := by norm_cast
    rw [this]
    constructor <;> nlinarith
  rw [hfl] at key
  have hc : code5 m c = c / q % 32 := by
    unfold code5
    have : 32 * m * c / 3360 = c / q := by
      rw [← hmq, Nat.mul_comm (32 * m) q, Nat.mul_comm (32 * m) c,
        Nat.mul_div_mul_right _ _ (by omega)]
    rw [this]
  rw [hc]
  have : ((16 * dg ((m : ℝ) * x) n + 8 * dg ((m : ℝ) * x) (n + 1) + 4 * dg ((m : ℝ) * x) (n + 2) +
      2 * dg ((m : ℝ) * x) (n + 3) + dg ((m : ℝ) * x) (n + 4) : ℕ) : ℤ)
      = ((c / q % 32 : ℕ) : ℤ) := by push_cast; rw [key]; push_cast; rfl
  exact_mod_cast this

/-- An occurrence of a 5-bit word pins its value. -/
theorem value_of_occurs {y : ℝ} {n b0 b1 b2 b3 b4 : ℕ} (h : OccursAt 2 y [b0, b1, b2, b3, b4] n) :
    16 * dg y n + 8 * dg y (n + 1) + 4 * dg y (n + 2) + 2 * dg y (n + 3) + dg y (n + 4)
      = 16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4 := by
  have e0 := h 0 (by simp); have e1 := h 1 (by simp); have e2 := h 2 (by simp)
  have e3 := h 3 (by simp); have e4 := h 4 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero] at e0 e1 e2 e3 e4
  unfold dg
  rw [e0, e1, e2, e3, e4]

open Classical in
/-- The block sequence: `U'` at the powers of two, `U` elsewhere. -/
noncomputable def blk (U U' k : ℕ) : ℕ := if IsPow2 k then U' else U

theorem blk_cases (U U' k : ℕ) : blk U U' k = U ∨ blk U U' k = U' := by
  unfold blk; split_ifs <;> simp

/-- **Escape from two return blocks.** -/
theorem escape_of_walks {j₀ U U' : ℕ} (hj : j₀ < 3360) (hne : U ≠ U') (hU : U + 2 ≤ 2 ^ 13)
    (hU' : U' + 2 ≤ 2 ^ 13) {b0 b1 b2 b3 b4 : ℕ}
    (cU : walkOK j₀ U (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true)
    (cU' : walkOK j₀ U' (16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) = true) :
    ∃ x : ℝ, Irrational x ∧ ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n,
      ¬ OccursAt 2 ((m : ℝ) * x) [b0, b1, b2, b3, b4] n := by
  set w := 16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4
  set B : ℕ → ℕ := blk U U' with hBdef
  have hB : ∀ k, B k + 2 ≤ 2 ^ 13 := fun k => by
    rcases blk_cases U U' k with h | h <;> rw [hBdef, h] <;> omega
  have hcB : ∀ k, walkOK j₀ (B k) w = true := fun k => by
    rcases blk_cases U U' k with h | h <;> rw [hBdef, h] <;> assumption
  set t := blockReal 13 B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one (by norm_num) hB
  -- irrationality of `t`, as in `periodicCertSound`
  have hirr : Irrational t := by
    by_contra hx
    obtain ⟨n₀, q, hq, hper⟩ := digit_period_of_rational hx
    obtain ⟨j, hj', hj1, hj2⟩ := pow2_not_periodic n₀ q hq
    have hblk : B (j + q) = B j := by
      apply word_eq_of_bits (p := 13) (by have := hB (j + q); omega) (by have := hB j; omega)
      intro r hr
      rw [← dg_blockReal (by norm_num) hB _ r hr, ← dg_blockReal (by norm_num) hB _ r hr]
      have := digit_period_iter hper 13 (13 * j + r - n₀)
      have hpj : n₀ ≤ 13 * j + r := by nlinarith
      rw [show 13 * j + r - n₀ + n₀ = 13 * j + r by omega,
        show 13 * j + r + q * 13 = 13 * (j + q) + r by ring] at this
      exact this
    simp only [hBdef, blk, if_pos hj1, if_neg hj2] at hblk
    exact hne hblk
  -- the digit path is the block walk
  have hdig : ∀ k r, r < 13 → dg t (13 * k + r) = bitW (B k) r := by
    intro k r hr
    rw [dg_blockReal (by norm_num) hB k r hr]; rfl
  have hwalk : ∀ k, (∀ r, r ≤ 13 → path j₀ t (13 * k + r) = walk j₀ (B k) r) ∧
      path j₀ t (13 * k) = j₀ := by
    intro k
    induction k with
    | zero =>
      have h0 : path j₀ t 0 = j₀ := rfl
      refine ⟨fun r hr => ?_, h0⟩
      induction r with
      | zero => show path j₀ t (13 * 0 + 0) = j₀; simpa using h0
      | succ r ihr =>
        show stepC (path j₀ t (13 * 0 + r)) (dg t (13 * 0 + r)) = stepC (walk j₀ (B 0) r) _
        rw [ihr (by omega), hdig 0 r (by omega)]
    | succ k ih =>
      have hstart : path j₀ t (13 * (k + 1)) = j₀ := by
        have := ih.1 13 le_rfl
        rw [show 13 * k + 13 = 13 * (k + 1) by ring] at this
        rw [this]
        exact (walkOK_spec (hcB k)).1
      refine ⟨fun r hr => ?_, hstart⟩
      induction r with
      | zero => show path j₀ t (13 * (k + 1) + 0) = j₀; simpa using hstart
      | succ r ihr =>
        show stepC (path j₀ t (13 * (k + 1) + r)) (dg t (13 * (k + 1) + r))
          = stepC (walk j₀ (B (k + 1)) r) _
        rw [ihr (by omega), hdig (k + 1) r (by omega)]
  have hcode : ∀ n m, (m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) → code5 m (path j₀ t n) ≠ w := by
    intro n m hm
    have hn : n = 13 * (n / 13) + n % 13 := (Nat.div_add_mod n 13).symm
    rw [hn, (hwalk (n / 13)).1 (n % 13) (by omega)]
    exact (walkOK_spec (hcB (n / 13))).2 (n % 13) (Nat.mod_lt _ (by norm_num)) m (by
      rcases hm with rfl | rfl | rfl | rfl <;> simp)
  refine ⟨(j₀ + t) / 3360, ?_, ?_⟩
  · have h1 : Irrational ((j₀ : ℝ) + t) := by
      simpa [add_comm] using hirr.add_natCast j₀
    simpa using h1.div_natCast (m := 3360) (by norm_num)
  · intro m hmM n hocc
    have hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by simpa using hmM
    have hv := value_of_occurs hocc
    rw [bits5_path hj ht0 ht1 n m hm] at hv
    exact hcode n m hm hv

/-- `A B = 0000111111 111` and `B A = 111 0000111111` as 13-bit numbers. -/
def blkAB : ℕ := 0b0000111111111
def blkBA : ℕ := 0b1110000111111

theorem walks_00011 : walkOK 959 blkAB 3 = true ∧ walkOK 959 blkBA 3 = true := by decide

/-- **No stream of `x, 3x, 5x, 7x` ever contains `00011`, for an irrational `x`.** -/
theorem escape_00011 : ∃ x : ℝ, Irrational x ∧ ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n,
    ¬ OccursAt 2 ((m : ℝ) * x) [0, 0, 0, 1, 1] n :=
  escape_of_walks (j₀ := 959) (U := blkAB) (U' := blkBA) (by norm_num) (by decide) (by decide)
    (by decide) walks_00011.1 walks_00011.2

/-- Complemented blocks. -/
def blkAB' : ℕ := 0b1111000000000
def blkBA' : ℕ := 0b0001111000000

theorem walks_11100 : walkOK 2400 blkAB' 28 = true ∧ walkOK 2400 blkBA' 28 = true := by decide

/-- **No stream of `x, 3x, 5x, 7x` ever contains `11100`, for an irrational `x`.** -/
theorem escape_11100 : ∃ x : ℝ, Irrational x ∧ ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ n,
    ¬ OccursAt 2 ((m : ℝ) * x) [1, 1, 1, 0, 0] n :=
  escape_of_walks (j₀ := 2400) (U := blkAB') (U' := blkBA') (by norm_num) (by decide) (by decide)
    (by decide) walks_11100.1 walks_11100.2

end NormalNumbers.SqrtTwoRoutes.FiveBitEscape
