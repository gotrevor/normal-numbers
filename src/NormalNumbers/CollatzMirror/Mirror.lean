/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Stoneham
import NormalNumbers.WallRational
import NormalNumbers.PadicValNatBridge

/-!
# The Collatz mirror: Syracuse orbits as points of a real Cantor set

For an odd `N` write `3N + 1 = 2^a N'` (`sval`, `syr`) and let `a₀, a₁, …` be the valuations
along the orbit, `A_i = a₀ + … + a_{i-1}` (`psum`).  Bernstein's 2-adic formula is
`N = -∑ 2^(A_i) / 3^(i+1)`.  The **mirror** is the same series with `2` replaced by `1/2`:
`mirror a = ∑ 1 / (3^(i+1) 2^(A_i))`, a real number in `[1/3, 2/5]`.

* `mirror_shift`: the shift on valuation sequences becomes `x ↦ 2^a (3x - 1)`.  The Syracuse
  step "`3N + 1`, then divide by `2^a`" mirrors to "`3x - 1`, then multiply by `2^a`".
* `mirror_rational_iff`, `mirrorNat_rational_iff`: the mirror is rational exactly when the
  valuation sequence is eventually periodic, i.e. exactly when the orbit is bounded.
* `collatz_iff_mirror`: the Collatz conjecture says every mirror orbit reaches `4/11`.
* `isNormal_mirror_stonehamVals`: the valuation sequence `3, 6, 18, 54, …` has mirror
  `(1 + α₂,₃) / 3`, which is normal in base 2 (the Stoneham constant).
* `mirror_digits`: the base-2 shifts of the mirror at the times `A_n` are the residues mod
  `3^(n+1)` of the dual orbit `K ↦ 3 · 2^a · K + 1`.

**Weight.**  A dictionary plus one transported theorem.  It proves nothing about any positive
integer's orbit and no new normality.  Numerical checks with failing controls:
`experiments/collatz_mirror/mirror_check.py`.
-/

namespace NormalNumbers.CollatzMirror

open NormalNumbers

/-- `A_i = a₀ + … + a_{i-1}`. -/
def psum (a : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, a k

/-- The mirror of a valuation sequence. -/
noncomputable def mirror (a : ℕ → ℕ) : ℝ :=
  ∑' i : ℕ, 1 / ((3 : ℝ) ^ (i + 1) * 2 ^ psum a i)

/-- **FROZEN.** -/
theorem mirror_summable (a : ℕ → ℕ) :
    Summable fun i : ℕ => 1 / ((3 : ℝ) ^ (i + 1) * 2 ^ psum a i) := by
  refine Summable.of_nonneg_of_le (f := fun i : ℕ => 1 / (3 : ℝ) ^ (i + 1))
    (fun i => by positivity) (fun i => ?_) ?_
  · have hpow : (1 : ℝ) ≤ 2 ^ psum a i := one_le_pow₀ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 < (3 : ℝ) ^ (i + 1) by positivity]
  · have h := (summable_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (1 / 3 : ℝ)
    simpa [one_div_pow, pow_succ] using h

/-- **FROZEN.**  The shift mirrors to `x ↦ 2^a (3x - 1)`. -/
theorem mirror_shift (a : ℕ → ℕ) :
    mirror (fun i => a (i + 1)) = 2 ^ a 0 * (3 * mirror a - 1) := by
  have hpsum (i : ℕ) :
      psum a (i + 1) = a 0 + psum (fun j => a (j + 1)) i := by
    simp [psum, Finset.sum_range_succ', add_comm]
  have hterm (i : ℕ) :
      1 / ((3 : ℝ) ^ (i + 1) * 2 ^ psum (fun j => a (j + 1)) i) =
        (3 * 2 ^ a 0) * (1 / (3 ^ (i + 2) * 2 ^ psum a (i + 1))) := by
    rw [hpsum, pow_add, show i + 2 = (i + 1) + 1 by omega, pow_succ]
    field_simp
    ring
  unfold mirror
  rw [(mirror_summable a).tsum_eq_zero_add]
  have hhead : 1 / ((3 : ℝ) ^ (0 + 1) * 2 ^ psum a 0) = 1 / 3 := by
    norm_num [psum]
  rw [hhead]
  calc
    _ = ∑' i : ℕ, (3 * 2 ^ a 0) *
        (1 / (3 ^ (i + 2) * 2 ^ psum a (i + 1))) := tsum_congr hterm
    _ = (3 * 2 ^ a 0) * ∑' i : ℕ,
        1 / (3 ^ (i + 2) * 2 ^ psum a (i + 1)) := tsum_mul_left
    _ = _ := by ring

lemma mirror_ge_one_third (a : ℕ → ℕ) : 1 / 3 ≤ mirror a := by
  unfold mirror
  rw [(mirror_summable a).tsum_eq_zero_add]
  have hhead : 1 / ((3 : ℝ) ^ (0 + 1) * 2 ^ psum a 0) = 1 / 3 := by
    norm_num [psum]
  rw [hhead]
  exact le_add_of_nonneg_right (tsum_nonneg fun i => by positivity)

lemma mirror_le_two_fifths (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) : mirror a ≤ 2 / 5 := by
  have hpsum (i : ℕ) : i ≤ psum a i := by
    induction i with
    | zero => simp
    | succ i ih =>
        rw [show psum a (i + 1) = psum a i + a i by simp [psum, Finset.sum_range_succ]]
        exact (Nat.add_le_add_right ih 1).trans (Nat.add_le_add_left (ha i) (psum a i))
  have hterm (i : ℕ) :
      1 / ((3 : ℝ) ^ (i + 1) * 2 ^ psum a i) ≤ (1 / 3 : ℝ) * (1 / 6) ^ i := by
    calc
      1 / ((3 : ℝ) ^ (i + 1) * 2 ^ psum a i) ≤ 1 / (3 ^ (i + 1) * 2 ^ i) := by
        apply one_div_le_one_div_of_le (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (hpsum i)
      _ = (1 / 3 : ℝ) * (1 / 6) ^ i := by
        rw [one_div_pow, pow_succ, show (6 : ℝ) ^ i = 2 ^ i * 3 ^ i by
          rw [← mul_pow]; norm_num]
        field_simp
  have hgeom :=
    (summable_geometric_of_lt_one (r := (1 / 6 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 3 : ℝ)
  calc
    mirror a ≤ ∑' i : ℕ, (1 / 3 : ℝ) * (1 / 6) ^ i := by
      exact (mirror_summable a).tsum_le_tsum hterm hgeom
    _ = 2 / 5 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

/-- **FROZEN.**  The cell of the first valuation. -/
theorem mirror_mem_cell (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) :
    1 / 3 + 1 / (9 * 2 ^ a 0) ≤ mirror a ∧ mirror a ≤ 1 / 3 + 2 / (15 * 2 ^ a 0) := by
  have hpow : (0 : ℝ) < 2 ^ a 0 := by positivity
  have hid : mirror a = 1 / 3 + mirror (fun i => a (i + 1)) / (3 * 2 ^ a 0) := by
    have h := mirror_shift a
    field_simp at h ⊢
    nlinarith
  rw [hid]
  constructor
  · rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mirror_ge_one_third (fun i => a (i + 1))]
  · rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mirror_le_two_fifths (fun i => a (i + 1)) (fun i => ha (i + 1))]

/-- **FROZEN.** -/
theorem mirror_injective {a b : ℕ → ℕ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i)
    (h : mirror a = mirror b) : a = b := by
  have head_eq : ∀ (x y : ℕ → ℕ), (∀ i, 1 ≤ x i) → (∀ i, 1 ≤ y i) →
      mirror x = mirror y → x 0 = y 0 := by
    intro x y hx hy hxy
    have hxc := mirror_mem_cell x hx
    have hyc := mirror_mem_cell y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : (2 : ℝ) ^ (x 0 + 1) ≤ 2 ^ y 0 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hsep : 1 / 3 + 2 / (15 * (2 : ℝ) ^ y 0) <
          1 / 3 + 1 / (9 * 2 ^ x 0) := by
        rw [add_lt_add_iff_left, div_lt_div_iff₀ (by positivity) (by positivity)]
        rw [pow_succ] at hp
        nlinarith [show 0 < (2 : ℝ) ^ x 0 by positivity]
      linarith
    · have hp : (2 : ℝ) ^ (y 0 + 1) ≤ 2 ^ x 0 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hsep : 1 / 3 + 2 / (15 * (2 : ℝ) ^ x 0) <
          1 / 3 + 1 / (9 * 2 ^ y 0) := by
        rw [add_lt_add_iff_left, div_lt_div_iff₀ (by positivity) (by positivity)]
        rw [pow_succ] at hp
        nlinarith [show 0 < (2 : ℝ) ^ y 0 by positivity]
      linarith
  have hmir : ∀ n : ℕ, mirror (fun i => a (n + i)) = mirror (fun i => b (n + i)) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
        have hn : a n = b n :=
          head_eq (fun i => a (n + i)) (fun i => b (n + i))
            (fun i => ha (n + i)) (fun i => hb (n + i)) ih
        have hsa := mirror_shift (fun i => a (n + i))
        have hsb := mirror_shift (fun i => b (n + i))
        calc
          mirror (fun i => a (n + 1 + i)) = mirror (fun i => a (n + (i + 1))) := by
            congr 1
            funext i
            congr 1
            omega
          _ = 2 ^ a n * (3 * mirror (fun i => a (n + i)) - 1) := by simpa using hsa
          _ = 2 ^ b n * (3 * mirror (fun i => b (n + i)) - 1) := by rw [hn, ih]
          _ = mirror (fun i => b (n + (i + 1))) := by simpa using hsb.symm
          _ = mirror (fun i => b (n + 1 + i)) := by
            congr 1
            funext i
            congr 1
            omega
  funext n
  exact head_eq (fun i => a (n + i)) (fun i => b (n + i))
    (fun i => ha (n + i)) (fun i => hb (n + i)) (hmir n)

/-- **FROZEN.**  Agreement on the first `n` valuations pins the mirror to `3^-(n+1)`. -/
theorem mirror_close {a b : ℕ → ℕ} (n : ℕ) (h : ∀ i, i < n → a i = b i) :
    |mirror a - mirror b| ≤ 1 / 3 ^ (n + 1) := by
  let f : (ℕ → ℕ) → ℕ → ℝ := fun c i => 1 / (3 ^ (i + 1) * 2 ^ psum c i)
  have hhead : ∑ i ∈ Finset.range (n + 1), f a i = ∑ i ∈ Finset.range (n + 1), f b i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpsum : psum a i = psum b i := by
      unfold psum
      apply Finset.sum_congr rfl
      intro k hk
      exact h k ((Finset.mem_range.mp hk).trans_le hin)
    simp only [f, hpsum]
  have htail_bound (c : ℕ → ℕ) :
      0 ≤ ∑' i : ℕ, f c (i + (n + 1)) ∧
        ∑' i : ℕ, f c (i + (n + 1)) ≤ 1 / 3 ^ (n + 1) := by
    have hgeom :=
      (summable_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (2 * (1 / 3 : ℝ) ^ (n + 2))
    have hterm (i : ℕ) : f c (i + (n + 1)) ≤
        2 * (1 / 3 : ℝ) ^ (n + 2) * (1 / 3) ^ i := by
      have hp : (1 : ℝ) ≤ 2 ^ psum c (i + (n + 1)) := one_le_pow₀ (by norm_num)
      calc
        f c (i + (n + 1)) ≤ 1 / (3 : ℝ) ^ (i + n + 2) := by
          unfold f
          rw [show i + (n + 1) + 1 = i + n + 2 by omega]
          exact one_div_le_one_div_of_le (by positivity)
            (le_mul_of_one_le_right (by positivity) hp)
        _ ≤ 2 * (1 / 3 : ℝ) ^ (i + n + 2) := by
          rw [one_div_pow]
          nlinarith [show 0 ≤ 1 / (3 : ℝ) ^ (i + n + 2) by positivity]
        _ = 2 * (1 / 3 : ℝ) ^ (n + 2) * (1 / 3) ^ i := by
          rw [show i + n + 2 = (n + 2) + i by omega, pow_add]
          ring
    have htailSum : Summable (fun i : ℕ => f c (i + (n + 1))) := by
      exact (summable_nat_add_iff (n + 1)).2 (mirror_summable c)
    constructor
    · exact tsum_nonneg fun i => by unfold f; positivity
    · calc
        ∑' i : ℕ, f c (i + (n + 1)) ≤
            ∑' i : ℕ, 2 * (1 / 3 : ℝ) ^ (n + 2) * (1 / 3) ^ i :=
          htailSum.tsum_le_tsum hterm hgeom
        _ = 1 / 3 ^ (n + 1) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), one_div_pow]
          field_simp
          ring
  have hsplit (c : ℕ → ℕ) :
      mirror c = ∑ i ∈ Finset.range (n + 1), f c i + ∑' i : ℕ, f c (i + (n + 1)) := by
    unfold mirror
    exact ((mirror_summable c).sum_add_tsum_nat_add (n + 1)).symm
  rw [hsplit a, hsplit b, hhead]
  rw [add_sub_add_left_eq_sub]
  exact abs_sub_le_iff.2 ⟨by linarith [htail_bound a, htail_bound b],
    by linarith [htail_bound a, htail_bound b]⟩

lemma mirror_shift_affine (a : ℕ → ℕ) (n : ℕ) :
    ∃ C D : ℕ, 1 ≤ C ∧ mirror (fun i => a (n + i)) = C * mirror a - D ∧
      (0 < n → 1 < C) := by
  induction n with
  | zero =>
      exact ⟨1, 0, le_rfl, by simp, by omega⟩
  | succ n ih =>
      obtain ⟨C, D, hC, hCD, hCgt⟩ := ih
      have hnew : 3 ≤ 3 * 2 ^ a n * C := by
        simpa [mul_assoc] using
          (Nat.le_mul_of_pos_right 3 (show 0 < 2 ^ a n * C by positivity))
      refine ⟨3 * 2 ^ a n * C, 2 ^ a n * (3 * D + 1), by omega, ?_, by omega⟩
      have hs := mirror_shift (fun i => a (n + i))
      rw [show (fun i => a (n + 1 + i)) = (fun i => (fun j => a (n + j)) (i + 1)) by
        funext i; congr 1; omega]
      rw [hs, hCD]
      push_cast
      ring

lemma rational_mirror_of_rational_shift (a : ℕ → ℕ)
    (h : ∃ q : ℚ, mirror (fun i => a (i + 1)) = q) : ∃ q : ℚ, mirror a = q := by
  obtain ⟨q, hq⟩ := h
  refine ⟨(q / 2 ^ a 0 + 1) / 3, ?_⟩
  have hs := mirror_shift a
  rw [hq] at hs
  push_cast
  field_simp at ⊢
  nlinarith

lemma rational_mirror_of_rational_tail (a : ℕ → ℕ) : ∀ m,
    (∃ q : ℚ, mirror (fun i => a (m + i)) = q) → ∃ q : ℚ, mirror a = q := by
  intro m
  induction m with
  | zero => simpa
  | succ m ih =>
      intro h
      apply ih
      apply rational_mirror_of_rational_shift (fun i => a (m + i))
      have heq : (fun i => a (m + 1 + i)) = (fun i => a (m + (i + 1))) := by
        funext i
        congr 1
        omega
      rw [← heq]
      exact h

/-- **FROZEN.**  Rational mirror iff eventually periodic valuations. -/
theorem mirror_rational_iff (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (∃ q : ℚ, mirror a = q) ↔ ∃ m p : ℕ, 0 < p ∧ ∀ i, m ≤ i → a (i + p) = a i := by
  constructor
  · rintro ⟨q, hq⟩
    let D : ℕ := q.den
    let z : ℕ → ℤ := fun n =>
      Nat.rec q.num (fun n zn => 2 ^ a n * (3 * zn - D)) n
    have hzcast : ∀ n, (Int.cast (z n) : ℝ) = D * mirror (fun i => a (n + i)) := by
      intro n
      induction n with
      | zero =>
          dsimp [z, D]
          rw [show (fun i => a (0 + i)) = a by funext i; simp]
          rw [hq, Rat.cast_def]
          field_simp
      | succ n ih =>
          dsimp [z]
          push_cast
          rw [show (fun i => a (n + 1 + i)) = (fun i => (fun j => a (n + j)) (i + 1)) by
            funext i; congr 1; omega]
          have hs := mirror_shift (fun j => a (n + j))
          change (2 : ℝ) ^ a n * (3 * (Int.cast (z n) : ℝ) - D) =
            D * mirror (fun i => (fun j => a (n + j)) (i + 1))
          rw [hs, ih]
          dsimp [D]
          ring
    have hz0 (n : ℕ) : 0 ≤ z n := by
      have hm := mirror_ge_one_third (fun i => a (n + i))
      have hD : (0 : ℝ) ≤ D := by positivity
      have := hzcast n
      exact_mod_cast (show (0 : ℝ) ≤ (Int.cast (z n) : ℝ) by nlinarith)
    have hzD (n : ℕ) : z n ≤ D := by
      have hm := mirror_le_two_fifths (fun i => a (n + i)) (fun i => ha (n + i))
      have hD : (0 : ℝ) ≤ D := by positivity
      have hz := hzcast n
      have : (Int.cast (z n) : ℝ) ≤ D := by nlinarith
      exact_mod_cast this
    let state : ℕ → Fin (D + 1) := fun n =>
      ⟨(z n).toNat, Nat.lt_succ_of_le (by
        have hz := hzD n
        have heq := Int.toNat_of_nonneg (hz0 n)
        omega)⟩
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite state
    have hzij : z i = z j := by
      have hnat : (z i).toNat = (z j).toNat := by simpa [state, Fin.ext_iff] using heq
      have hnatZ := congrArg (fun x : ℕ => (x : ℤ)) hnat
      simpa [Int.toNat_of_nonneg (hz0 i), Int.toNat_of_nonneg (hz0 j)] using hnatZ
    have hmir : mirror (fun k => a (i + k)) = mirror (fun k => a (j + k)) := by
      have hDpos : (0 : ℝ) < D := by exact_mod_cast q.pos
      have hi := hzcast i
      have hj := hzcast j
      rw [hzij] at hi
      nlinarith
    have htail : (fun k => a (i + k)) = (fun k => a (j + k)) :=
      mirror_injective (fun k => ha (i + k)) (fun k => ha (j + k)) hmir
    rcases lt_or_gt_of_ne hij with hijlt | hjilt
    · refine ⟨i, j - i, by omega, ?_⟩
      intro k hk
      have hk' := congrFun htail (k - i)
      calc
        a (k + (j - i)) = a (j + (k - i)) := by congr 1; omega
        _ = a (i + (k - i)) := hk'.symm
        _ = a k := by congr 1; omega
    · refine ⟨j, i - j, by omega, ?_⟩
      intro k hk
      have hk' := congrFun htail (k - j)
      calc
        a (k + (i - j)) = a (i + (k - j)) := by congr 1; omega
        _ = a (j + (k - j)) := hk'
        _ = a k := by congr 1; omega
  · rintro ⟨m, p, hp, hper⟩
    let b : ℕ → ℕ := fun i => a (m + i)
    have hbper : (fun i => b (p + i)) = b := by
      funext i
      dsimp [b]
      simpa only [add_assoc, add_left_comm, add_comm] using hper (m + i) (by omega)
    obtain ⟨C, D, hC, haff, hCgt⟩ := mirror_shift_affine b p
    have hfix : mirror b = C * mirror b - D := by
      calc
        mirror b = mirror (fun i => b (p + i)) := by rw [hbper]
        _ = C * mirror b - D := haff
    have hCm1 : 0 < C - 1 := by omega
    have hratb : ∃ q : ℚ, mirror b = q := by
      refine ⟨(D : ℚ) / (C - 1), ?_⟩
      push_cast [Nat.cast_sub hC]
      have hden : (0 : ℝ) < C - 1 := by
        exact_mod_cast hCm1
      apply (eq_div_iff hden.ne').2
      nlinarith [hCgt hp]
    apply rational_mirror_of_rational_tail a m
    simpa [b] using hratb

/-! ### The Syracuse map -/

/-- The 2-adic valuation of `3N + 1`. -/
def sval (N : ℕ) : ℕ := padicValNat 2 (3 * N + 1)

/-- The Syracuse map `N ↦ (3N + 1) / 2^(sval N)`. -/
def syr (N : ℕ) : ℕ := (3 * N + 1) / 2 ^ sval N

/-- The valuation sequence of the orbit of `N`. -/
def vals (N : ℕ) (i : ℕ) : ℕ := sval (syr^[i] N)

lemma pow_sval_mul_syr (N : ℕ) : 2 ^ sval N * syr N = 3 * N + 1 := by
  unfold sval syr
  exact Nat.mul_div_cancel' pow_padicValNat_dvd

lemma syr_odd (N : ℕ) : Odd (syr N) := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have hdvd2 : 2 ∣ syr N := heven.two_dvd
  have hdvdSucc : 2 ^ (sval N + 1) ∣ 3 * N + 1 := by
    rw [pow_succ]
    rw [← pow_sval_mul_syr N]
    exact Nat.mul_dvd_mul_left (2 ^ sval N) hdvd2
  exact pow_succ_padicValNat_not_dvd (p := 2) (n := 3 * N + 1) (by omega) hdvdSucc

lemma odd_iterate_syr (N i : ℕ) (hN : Odd N) : Odd (syr^[i] N) := by
  induction i with
  | zero => simpa using hN
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact syr_odd _

lemma sval_pos_of_odd {N : ℕ} (hN : Odd N) : 1 ≤ sval N := by
  unfold sval
  apply one_le_padicValNat_of_dvd (by omega)
  obtain ⟨k, hk⟩ := hN
  use 3 * k + 2
  omega

lemma vals_pos (N : ℕ) (hN : Odd N) (i : ℕ) : 1 ≤ vals N i := by
  apply sval_pos_of_odd
  induction i with
  | zero => simpa using hN
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact syr_odd _

lemma vals_one : vals 1 = fun _ => 2 := by
  have hsyr : syr 1 = 1 := by decide +kernel
  have hsval : sval 1 = 2 := by decide +kernel
  funext i
  unfold vals
  have hiter : syr^[i] 1 = 1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, hsyr]
  rw [hiter, hsval]

/-- The mirror of the orbit of `N`. -/
noncomputable def mirrorNat (N : ℕ) : ℝ := mirror (vals N)

/-- **FROZEN.** -/
theorem mirrorNat_syr (N : ℕ) :
    mirrorNat (syr N) = 2 ^ sval N * (3 * mirrorNat N - 1) := by
  unfold mirrorNat
  rw [show sval N = vals N 0 by rfl]
  rw [← mirror_shift (vals N)]
  congr 1

/-- **FROZEN.** -/
theorem mirrorNat_one : mirrorNat 1 = 4 / 11 := by
  have hsyr : syr 1 = 1 := by decide +kernel
  have hsval : sval 1 = 2 := by decide +kernel
  have hiter (i : ℕ) : syr^[i] 1 = 1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, hsyr]
  have hvals : vals 1 = fun _ => 2 := by
    funext i
    rw [vals, hiter, hsval]
  have hshift := mirror_shift (fun _ : ℕ => 2)
  simp only at hshift
  norm_num at hshift
  unfold mirrorNat
  rw [hvals]
  linarith

lemma reaches_one_of_vals_two {N : ℕ} (hN : Odd N) (hvals : vals N = fun _ => 2) :
    ∃ i, syr^[i] N = 1 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      by_cases hN1 : N = 1
      · exact ⟨0, by simp [hN1]⟩
      · have hNgt : 1 < N := by
          obtain ⟨k, hk⟩ := hN
          omega
        have hsval : sval N = 2 := by
          have := congrFun hvals 0
          simpa [vals] using this
        have heq := pow_sval_mul_syr N
        rw [hsval] at heq
        norm_num at heq
        have hlt : syr N < N := by omega
        have htail : vals (syr N) = fun _ => 2 := by
          funext i
          have hi := congrFun hvals (i + 1)
          simpa [vals, Function.iterate_succ_apply] using hi
        obtain ⟨i, hi⟩ := ih (syr N) hlt (syr_odd N) htail
        refine ⟨i + 1, ?_⟩
        simpa [Function.iterate_succ_apply] using hi

def syrConst (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * syrConst a n + 2 ^ psum a n

lemma syr_iterate_identity (N n : ℕ) :
    2 ^ psum (vals N) n * syr^[n] N = 3 ^ n * N + syrConst (vals N) n := by
  induction n with
  | zero => simp [psum, syrConst]
  | succ n ih =>
      rw [show psum (vals N) (n + 1) = psum (vals N) n + vals N n by
        simp [psum, Finset.sum_range_succ]]
      rw [pow_add, Function.iterate_succ_apply']
      rw [show vals N n = sval (syr^[n] N) by rfl]
      rw [mul_assoc, pow_sval_mul_syr]
      rw [Nat.mul_add]
      calc
        2 ^ psum (vals N) n * (3 * syr^[n] N) + 2 ^ psum (vals N) n * 1 =
            3 * (2 ^ psum (vals N) n * syr^[n] N) + 2 ^ psum (vals N) n := by ring
        _ = 3 * (3 ^ n * N + syrConst (vals N) n) + 2 ^ psum (vals N) n := by rw [ih]
        _ = 3 ^ (n + 1) * N + syrConst (vals N) (n + 1) := by
          simp only [syrConst, pow_succ]
          ring

lemma vals_injective {N M : ℕ} (hN : Odd N) (_hM : Odd M) (hvals : vals N = vals M) :
    N = M := by
  let L := N + M + 1
  let A := psum (vals N) L
  have hAle : L ≤ A := by
    dsimp [A]
    induction L with
    | zero => simp
    | succ n ih =>
        rw [show psum (vals N) (n + 1) = psum (vals N) n + vals N n by
          simp [psum, Finset.sum_range_succ]]
        exact (Nat.add_le_add_right ih 1).trans
          (Nat.add_le_add_left (vals_pos N hN n) (psum (vals N) n))
  have hidN := syr_iterate_identity N L
  have hidM := syr_iterate_identity M L
  rw [← hvals] at hidM
  have hsums : 3 ^ L * N + syrConst (vals N) L ≡
      3 ^ L * M + syrConst (vals N) L [MOD 2 ^ A] := by
    show (3 ^ L * N + syrConst (vals N) L) % 2 ^ A =
      (3 ^ L * M + syrConst (vals N) L) % 2 ^ A
    rw [← hidN, ← hidM]
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _),
      Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)]
  have hmod : 3 ^ L * N ≡ 3 ^ L * M [MOD 2 ^ A] :=
    Nat.ModEq.add_right_cancel' _ hsums
  have hcop : Nat.gcd (2 ^ A) (3 ^ L) = 1 :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  have hNM : N ≡ M [MOD 2 ^ A] := Nat.ModEq.cancel_left_of_coprime hcop hmod
  apply hNM.eq_of_lt_of_lt
  · calc
      N < 2 ^ N := Nat.lt_two_pow_self
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by dsimp [L] at hAle; omega)
  · calc
      M < 2 ^ M := Nat.lt_two_pow_self
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by dsimp [L] at hAle; omega)

lemma orbit_eq_tail_vals (N m : ℕ) : vals (syr^[m] N) = fun i => vals N (m + i) := by
  funext i
  simp only [vals]
  rw [← Function.iterate_add_apply]
  congr 2
  omega

lemma orbit_eventually_periodic_of_eq (N m p : ℕ)
    (heq : syr^[m + p] N = syr^[m] N) :
    ∀ k, m ≤ k → syr^[k + p] N = syr^[k] N := by
  intro k hk
  have hk1 : k + p = (k - m) + (m + p) := by omega
  have hk2 : (k - m) + m = k := by omega
  calc
    syr^[k + p] N = syr^[(k - m) + (m + p)] N := by rw [hk1]
    _ = syr^[k - m] (syr^[m + p] N) := by rw [Function.iterate_add_apply]
    _ = syr^[k - m] (syr^[m] N) := by rw [heq]
    _ = syr^[(k - m) + m] N := by rw [Function.iterate_add_apply]
    _ = syr^[k] N := by rw [hk2]

/-- **FROZEN.**  Rational mirror iff bounded orbit. -/
theorem mirrorNat_rational_iff (N : ℕ) (hN : Odd N) :
    (∃ q : ℚ, mirrorNat N = q) ↔ ∃ B : ℕ, ∀ i, syr^[i] N ≤ B := by
  constructor
  · intro hrat
    have hper := (mirror_rational_iff (vals N) (fun i => vals_pos N hN i)).1 hrat
    obtain ⟨m, p, hp, hper⟩ := hper
    let x := syr^[m] N
    have hvalsEq : vals (syr^[p] x) = vals x := by
      rw [orbit_eq_tail_vals, orbit_eq_tail_vals]
      funext i
      dsimp [x]
      change vals N (m + (p + i)) = vals N (m + i)
      rw [show m + (p + i) = (m + i) + p by omega]
      exact hper (m + i) (by omega)
    have hxodd : Odd x := odd_iterate_syr N m hN
    have hxpodd : Odd (syr^[p] x) := odd_iterate_syr x p hxodd
    have hcycle : syr^[p] x = x := vals_injective hxpodd hxodd hvalsEq
    let B := (Finset.range (m + p)).sup (fun i => syr^[i] N)
    refine ⟨B, ?_⟩
    intro i
    by_cases hi : i < m
    · exact Finset.le_sup (f := fun i => syr^[i] N) (Finset.mem_range.2 (hi.trans (by omega)))
    · let k := i - m
      have hix : syr^[i] N = syr^[k] x := by
        dsimp [k, x]
        rw [← Function.iterate_add_apply]
        congr 2
        omega
      have hpt : Function.IsPeriodicPt syr p x := hcycle
      have hmod := hpt.iterate_mod_apply k
      rw [hix, ← hmod]
      have htailIndex : syr^[k % p] x = syr^[k % p + m] N := by
        dsimp [x]
        rw [Function.iterate_add_apply]
      rw [htailIndex]
      apply Finset.le_sup (f := fun i => syr^[i] N)
      rw [Finset.mem_range]
      have := Nat.mod_lt k hp
      omega
  · rintro ⟨B, hB⟩
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (⟨syr^[k] N, Nat.lt_succ_of_le (hB k)⟩ : Fin (B + 1)))
    have heq' : syr^[i] N = syr^[j] N := by simpa [Fin.ext_iff] using heq
    rcases lt_or_gt_of_ne hij with hijlt | hjilt
    · apply (mirror_rational_iff (vals N) (fun k => vals_pos N hN k)).2
      refine ⟨i, j - i, by omega, ?_⟩
      intro k hk
      unfold vals
      apply congrArg sval
      apply orbit_eventually_periodic_of_eq N i (j - i) _ k hk
      rw [show i + (j - i) = j by omega]
      exact heq'.symm
    · apply (mirror_rational_iff (vals N) (fun k => vals_pos N hN k)).2
      refine ⟨j, i - j, by omega, ?_⟩
      intro k hk
      unfold vals
      apply congrArg sval
      apply orbit_eventually_periodic_of_eq N j (i - j) _ k hk
      rw [show j + (i - j) = i by omega]
      exact heq'

/-- **FROZEN.**  The Collatz conjecture in mirror form. -/
theorem collatz_iff_mirror :
    (∀ N : ℕ, Odd N → ∃ i, syr^[i] N = 1) ↔
      ∀ N : ℕ, Odd N → ∃ i, mirrorNat (syr^[i] N) = 4 / 11 := by
  constructor
  · intro h N hN
    obtain ⟨i, hi⟩ := h N hN
    refine ⟨i, ?_⟩
    rw [hi, mirrorNat_one]
  · intro h N hN
    obtain ⟨i, hi⟩ := h N hN
    let M := syr^[i] N
    have hM : Odd M := odd_iterate_syr N i hN
    have hmir : mirror (vals M) = mirror (vals 1) := by
      change mirrorNat M = mirrorNat 1
      rw [hi, mirrorNat_one]
    have hvals : vals M = vals 1 := mirror_injective (fun j => vals_pos M hM j)
      (fun j => vals_pos 1 (by decide +kernel) j) hmir
    have hvals2 : vals M = fun _ => 2 := hvals.trans vals_one
    obtain ⟨j, hj⟩ := reaches_one_of_vals_two hM hvals2
    refine ⟨j + i, ?_⟩
    rw [Function.iterate_add_apply]
    exact hj

def shortcut (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def liftFactor (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => (if r % 2 = 1 then 3 else 1) * liftFactor (shortcut r) j

lemma shortcut_add_two_mul (r m : ℕ) :
    shortcut (r + 2 * m) = shortcut r + (if r % 2 = 1 then 3 else 1) * m := by
  unfold shortcut
  split_ifs <;> omega

lemma shortcut_iterate_lift (j : ℕ) : ∀ r c : ℕ,
    shortcut^[j] (r + c * 2 ^ j) = shortcut^[j] r + c * liftFactor r j := by
  induction j with
  | zero => intro r c; simp [liftFactor]
  | succ j ih =>
      intro r c
      have heq : r + c * 2 ^ (j + 1) = r + 2 * (c * 2 ^ j) := by ring
      rw [heq, Function.iterate_succ_apply, Function.iterate_succ_apply, shortcut_add_two_mul,
        ← mul_assoc, ih]
      simp only [liftFactor]
      split_ifs <;> ring

lemma liftFactor_odd (r j : ℕ) : Odd (liftFactor r j) := by
  induction j generalizing r with
  | zero => exact odd_one
  | succ j ih =>
      simp only [liftFactor]
      split_ifs <;> exact Odd.mul (by decide) (ih _)

def scWord (r j : ℕ) : Bool := decide (shortcut^[j] r % 2 = 1)

lemma scWord_add_two_pow (r j : ℕ) : scWord (r + 2 ^ j) j = !(scWord r j) := by
  have hlift := shortcut_iterate_lift j r 1
  simp only [one_mul] at hlift
  obtain ⟨k, hk⟩ := liftFactor_odd r j
  have hodd : liftFactor r j % 2 = 1 := by omega
  unfold scWord
  rw [hlift]
  rcases Nat.mod_two_eq_zero_or_one (shortcut^[j] r) with h | h
  · have hs : (shortcut^[j] r + liftFactor r j) % 2 = 1 := by omega
    simp [h, hs]
  · have hs : (shortcut^[j] r + liftFactor r j) % 2 = 0 := by omega
    simp [h, hs]

lemma scWord_add_mul_two_pow_succ (r c j : ℕ) :
    scWord (r + c * 2 ^ (j + 1)) j = scWord r j := by
  have heq : r + c * 2 ^ (j + 1) = r + (2 * c) * 2 ^ j := by ring
  unfold scWord
  rw [heq, shortcut_iterate_lift]
  have hmod : (shortcut^[j] r + 2 * c * liftFactor r j) % 2 = shortcut^[j] r % 2 := by
    rw [show 2 * c * liftFactor r j = 2 * (c * liftFactor r j) by ring,
      Nat.add_mul_mod_self_left]
  rw [hmod]

def prefixInt (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => prefixInt w j + (if w j != scWord (prefixInt w j) j then 2 ^ j else 0)

lemma prefixInt_lt (w : ℕ → Bool) (j : ℕ) : prefixInt w j < 2 ^ j := by
  induction j with
  | zero => simp [prefixInt]
  | succ j ih =>
      rw [prefixInt]
      split_ifs <;> rw [pow_succ] <;> omega

lemma prefixInt_current (w : ℕ → Bool) (j : ℕ) :
    scWord (prefixInt w (j + 1)) j = w j := by
  simp only [prefixInt]
  cases hw : w j <;> cases hs : scWord (prefixInt w j) j <;>
    simp [hw, hs, scWord_add_two_pow]

lemma prefixInt_add_mul (w : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    ∃ c, prefixInt w n = prefixInt w m + c * 2 ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
      obtain ⟨c, hc⟩ := ih (by omega)
      rw [Nat.add_succ, prefixInt, hc]
      split_ifs with h
      · refine ⟨c + 2 ^ d, ?_⟩
        rw [pow_add]
        ring
      · exact ⟨c, by simp⟩

lemma prefixInt_realizes (w : ℕ → Bool) {L j : ℕ} (hj : j < L) :
    scWord (prefixInt w L) j = w j := by
  obtain ⟨c, hc⟩ := prefixInt_add_mul w (show j + 1 ≤ L by omega)
  rw [hc, scWord_add_mul_two_pow_succ, prefixInt_current]

def valLen : List ℕ → ℕ
  | [] => 1
  | a :: w => a + valLen w

def valWord : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: w, i => if i < a then decide (i = 0) else valWord w (i - a)

lemma valLen_pos (w : List ℕ) : 0 < valLen w := by
  induction w with
  | nil => simp [valLen]
  | cons a w ih => simp [valLen]; omega

lemma valWord_zero (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) : valWord w 0 = true := by
  cases w with
  | nil => rfl
  | cons a w =>
      rw [valWord, if_pos (by have := hw a (by simp); omega)]
      simp

lemma shortcut_odd_eq {n : ℕ} (hn : Odd n) : 2 * shortcut n = 3 * n + 1 := by
  have hmod : n % 2 = 1 := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hdvd : 2 ∣ 3 * n + 1 := by
    use (3 * n + 1) / 2
    omega
  unfold shortcut
  rw [if_neg (by omega)]
  exact Nat.mul_div_cancel' hdvd

lemma shortcut_even_eq {n : ℕ} (hn : Even n) : 2 * shortcut n = n := by
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  unfold shortcut
  rw [if_pos hmod]
  exact Nat.mul_div_cancel' hn.two_dvd

lemma shortcut_block_identity {N a : ℕ} (ha : 1 ≤ a) (hN : Odd N)
    (heven : ∀ j, 0 < j → j < a → Even (shortcut^[j] N)) :
    2 ^ a * shortcut^[a] N = 3 * N + 1 := by
  induction a with
  | zero => omega
  | succ a ih =>
      by_cases ha0 : a = 0
      · subst a
        simpa using shortcut_odd_eq hN
      · have hprev : 2 ^ a * shortcut^[a] N = 3 * N + 1 :=
          ih (by omega) (fun j hj0 hjlt => heven j hj0 (by omega))
        have he : Even (shortcut^[a] N) := heven a (by omega) (by omega)
        rw [pow_succ, Function.iterate_succ_apply', mul_assoc, shortcut_even_eq he]
        exact hprev

lemma sval_eq_of_shortcut_block {N a : ℕ} (ha : 1 ≤ a) (hN : Odd N)
    (heven : ∀ j, 0 < j → j < a → Even (shortcut^[j] N))
    (hend : Odd (shortcut^[a] N)) : sval N = a ∧ syr N = shortcut^[a] N := by
  have hid := shortcut_block_identity ha hN heven
  have hend0 : shortcut^[a] N ≠ 0 := by
    obtain ⟨k, hk⟩ := hend
    omega
  have hend2 : ¬ 2 ∣ shortcut^[a] N := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨l, hl⟩ := hend
    omega
  have hval : sval N = a := by
    unfold sval
    rw [← hid, padicValNat.mul (by positivity) hend0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hend2, add_zero]
  refine ⟨hval, ?_⟩
  unfold syr
  rw [hval, ← hid]
  exact Nat.mul_div_cancel_left _ (by positivity)

lemma realize_valWord (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) :
    ∃ N : ℕ, Odd N ∧ ∀ j, j < valLen w → scWord N j = valWord w j := by
  let N := prefixInt (valWord w) (valLen w)
  refine ⟨N, ?_, fun j hj => prefixInt_realizes (valWord w) hj⟩
  have hzero := prefixInt_realizes (valWord w) (show 0 < valLen w from valLen_pos w)
  rw [valWord_zero w hw] at hzero
  unfold scWord at hzero
  simp at hzero
  change decide (N % 2 = 1) = true at hzero
  exact Nat.odd_iff.mpr (of_decide_eq_true hzero)

lemma vals_of_valWord : ∀ (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) (N : ℕ),
    Odd N → (∀ j, j < valLen w → scWord N j = valWord w j) →
      ∀ i (hi : i < w.length), vals N i = w[i] := by
  intro w
  induction w with
  | nil => intro hw N hN hreal i hi; simp at hi
  | cons a w ih =>
      intro hw N hN hreal i hi
      have ha : 1 ≤ a := hw a (by simp)
      have hw' : ∀ b ∈ w, 1 ≤ b := by
        intro b hb
        exact hw b (by simp [hb])
      have heven : ∀ j, 0 < j → j < a → Even (shortcut^[j] N) := by
        intro j hj0 hja
        have hj := hreal j (by simp [valLen]; omega)
        have hne : shortcut^[j] N % 2 ≠ 1 := by
          simpa [valWord, hja, hj0.ne', scWord] using hj
        rcases Nat.mod_two_eq_zero_or_one (shortcut^[j] N) with hzero | hone
        · exact Nat.even_iff.mpr hzero
        · exact absurd hone hne
      have hend : Odd (shortcut^[a] N) := by
        have hj := hreal a (by simp [valLen]; exact valLen_pos w)
        have hone : shortcut^[a] N % 2 = 1 := by
          simpa [valWord, valWord_zero w hw', scWord] using hj
        exact Nat.odd_iff.mpr hone
      obtain ⟨hsval, hsyr⟩ := sval_eq_of_shortcut_block ha hN heven hend
      cases i with
      | zero => simpa [vals, hsval]
      | succ i =>
          have hireal : ∀ j, j < valLen w →
              scWord (shortcut^[a] N) j = valWord w j := by
            intro j hj
            have h := hreal (a + j) (by simp [valLen]; omega)
            have hword : valWord (a :: w) (a + j) = valWord w j := by
              simp [valWord]
            rw [hword] at h
            unfold scWord at h ⊢
            rw [← Function.iterate_add_apply]
            rw [show j + a = a + j by omega]
            exact h
          have htail := ih hw' (shortcut^[a] N) hend hireal i (by simpa using hi)
          rw [show vals N (i + 1) = vals (syr N) i by
            simp [vals, Function.iterate_succ_apply]]
          rw [hsyr]
          simpa using htail

/-- **FROZEN.**  Every finite word of positive valuations is realised by an odd integer. -/
theorem exists_odd_with_vals (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) :
    ∃ N : ℕ, Odd N ∧ ∀ i (hi : i < w.length), vals N i = w[i] := by
  obtain ⟨N, hN, hreal⟩ := realize_valWord w hw
  exact ⟨N, hN, vals_of_valWord w hw N hN hreal⟩

/-! ### The Stoneham point -/

/-- The valuations `3, 6, 18, 54, …`, with partial sums `3^(i+1)`. -/
def stonehamVals (i : ℕ) : ℕ := if i = 0 then 3 else 2 * 3 ^ i

/-- **FROZEN.** -/
theorem psum_stonehamVals (i : ℕ) : psum stonehamVals (i + 1) = 3 ^ (i + 1) := by
  have hpsum_succ (a : ℕ → ℕ) (n : ℕ) : psum a (n + 1) = psum a n + a n := by
    simp [psum, Finset.sum_range_succ]
  induction i with
  | zero => norm_num [psum, stonehamVals]
  | succ i ih =>
      rw [hpsum_succ, ih]
      simp [stonehamVals, pow_succ]
      ring

/-- **FROZEN.** -/
theorem mirror_stonehamVals : mirror stonehamVals = (1 + stoneham23) / 3 := by
  have hterm (i : ℕ) :
      1 / ((3 : ℝ) ^ (i + 1 + 1) * 2 ^ psum stonehamVals (i + 1)) =
        (1 / ((3 : ℝ) ^ (i + 1) * 2 ^ (3 ^ (i + 1)))) / 3 := by
    rw [psum_stonehamVals, show i + 1 + 1 = (i + 1) + 1 by rfl, pow_succ]
    field_simp
  unfold mirror
  rw [(mirror_summable stonehamVals).tsum_eq_zero_add]
  have hhead : 1 / ((3 : ℝ) ^ (0 + 1) * 2 ^ psum stonehamVals 0) = 1 / 3 := by
    norm_num [psum]
  rw [hhead]
  unfold stoneham23
  rw [add_div, ← tsum_div_const]
  congr 1
  exact tsum_congr hterm

/-- **FROZEN (headline).**  A point of the Collatz mirror that is normal in base 2. -/
theorem isNormal_mirror_stonehamVals : IsNormal 2 (mirror stonehamVals) := by
  rw [mirror_stonehamVals]
  convert isNormal_rat_mul_add 2 (by norm_num) stoneham23 (1 / 3) (1 / 3) (by norm_num)
    isNormal_two_stoneham23 using 1 <;> norm_num <;> ring

/-- **FROZEN.**  Odd integers whose mirrors approach the normal point. -/
theorem exists_odd_mirror_near_stoneham (n : ℕ) :
    ∃ N : ℕ, Odd N ∧ |mirrorNat N - mirror stonehamVals| ≤ 1 / 3 ^ (n + 1) := by
  let w := List.ofFn fun i : Fin n => stonehamVals i
  have hstone (i : ℕ) : 1 ≤ stonehamVals i := by
    simp only [stonehamVals]
    split_ifs
    · norm_num
    · have : 0 < 3 ^ i := by positivity
      omega
  have hw : ∀ x ∈ w, 1 ≤ x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hstone i
  obtain ⟨N, hN, hvals⟩ := exists_odd_with_vals w hw
  refine ⟨N, hN, ?_⟩
  unfold mirrorNat
  apply mirror_close n
  intro i hi
  have hv := hvals i (by simpa [w] using hi)
  simpa [w] using hv

/-! ### Base-2 shifts of the mirror are dual Syracuse residues -/

/-- The dual orbit `K ↦ 3 · 2^a · K + 1` from `1`. -/
def dualOrbit (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 3 * 2 ^ a n * dualOrbit a n + 1

lemma mirror_dual_identity (a : ℕ → ℕ) (n : ℕ) :
    (3 : ℝ) ^ (n + 1) * 2 ^ psum a n * mirror a =
      dualOrbit a n + mirror (fun i => a (n + 1 + i)) / 2 ^ a n := by
  induction n with
  | zero =>
      have hs := mirror_shift a
      simp only [psum, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one,
        dualOrbit] at ⊢
      rw [show (fun i => a (0 + 1 + i)) = (fun i => a (i + 1)) by
        funext i; congr 1; omega]
      rw [hs]
      field_simp
      ring
  | succ n ih =>
      have hs := mirror_shift (fun i => a (n + 1 + i))
      have hpsum : psum a (n + 1) = psum a n + a n := by
        simp [psum, Finset.sum_range_succ]
      rw [show (fun i => a (n + 1 + 1 + i)) =
          (fun i => (fun j => a (n + 1 + j)) (i + 1)) by
        funext i; congr 1; omega]
      calc
        (3 : ℝ) ^ (n + 1 + 1) * 2 ^ psum a (n + 1) * mirror a =
            (3 * 2 ^ a n) * ((3 : ℝ) ^ (n + 1) * 2 ^ psum a n * mirror a) := by
          rw [hpsum, pow_add, pow_succ]
          ring
        _ = (3 * 2 ^ a n) *
            (dualOrbit a n + mirror (fun i => a (n + 1 + i)) / 2 ^ a n) := by rw [ih]
        _ = dualOrbit a (n + 1) +
            mirror (fun i => (fun j => a (n + 1 + j)) (i + 1)) / 2 ^ a (n + 1) := by
          rw [dualOrbit, hs]
          push_cast
          field_simp
          ring

/-- **FROZEN.**  At the time `A_n`, the base-2 orbit of the mirror sits in the cell of width
`3^-(n+1)` indexed by the dual orbit's residue. -/
theorem mirror_digits (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) :
    ⌊(3 : ℝ) ^ (n + 1) * Int.fract (2 ^ psum a n * mirror a)⌋
      = ((dualOrbit a n % 3 ^ (n + 1) : ℕ) : ℤ) := by
  let M : ℕ := 3 ^ (n + 1)
  let K : ℕ := dualOrbit a n
  let θ : ℝ := mirror (fun i => a (n + 1 + i)) / 2 ^ a n
  have hMpos : 0 < M := by simp [M]
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    apply div_nonneg _ (by positivity)
    linarith [mirror_ge_one_third (fun i => a (n + 1 + i))]
  have hθ1 : θ < 1 := by
    have htail := mirror_le_two_fifths (fun i => a (n + 1 + i)) (fun i => ha (n + 1 + i))
    have hpow : (2 : ℝ) ≤ 2 ^ a n := by
      simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (ha n))
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hident := mirror_dual_identity a n
  have hscaled : 2 ^ psum a n * mirror a = ((K : ℕ) : ℝ) / M + θ / M := by
    have hid : (M : ℝ) * (2 ^ psum a n * mirror a) = (K : ℝ) + θ := by
      simpa [M, K, θ, mul_assoc] using hident
    calc
      2 ^ psum a n * mirror a =
          ((M : ℝ) * (2 ^ psum a n * mirror a)) / M := by field_simp
      _ = ((K : ℝ) + θ) / M := by rw [hid]
      _ = (K : ℝ) / M + θ / M := by ring
  have hdecomp : K % M + M * (K / M) = K := Nat.mod_add_div K M
  have hx : 2 ^ psum a n * mirror a =
      ((K / M : ℕ) : ℝ) + (((K % M : ℕ) : ℝ) + θ) / M := by
    have hdecompR : (K : ℝ) = ((K % M : ℕ) : ℝ) +
        (M : ℝ) * ((K / M : ℕ) : ℝ) := by
      exact_mod_cast hdecomp.symm
    rw [hscaled]
    rw [hdecompR]
    field_simp
    ring
  have hsmall0 : 0 ≤ (((K % M : ℕ) : ℝ) + θ) / M := by positivity
  have hmodlt : K % M < M := Nat.mod_lt K hMpos
  have hsmall1 : (((K % M : ℕ) : ℝ) + θ) / M < 1 := by
    rw [div_lt_one (by positivity)]
    have hmodle : ((K % M : ℕ) : ℝ) + 1 ≤ M := by
      exact_mod_cast Nat.succ_le_iff.mpr hmodlt
    nlinarith
  rw [hx, Int.fract_natCast_add, Int.fract_eq_self.2 ⟨hsmall0, hsmall1⟩]
  have hfloorθ : ⌊θ⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hθ0, hθ1⟩
  rw [show (3 : ℝ) ^ (n + 1) = M by simp [M]]
  have hcancel : (M : ℝ) * ((((K % M : ℕ) : ℝ) + θ) / M) =
      (K % M : ℕ) + θ := by
    field_simp
  rw [hcancel]
  rw [Int.floor_natCast_add, hfloorθ, add_zero]

end NormalNumbers.CollatzMirror
