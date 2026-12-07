/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Quadratic sparse-series gaps: a non-dyadic quadratic forbids long gaps in `S ∪ (S + S)`

The argument is formalized here with a finite
truncation.  Generic: no `√2`, no key.

* `dsum s F = Σ_(t ∈ F) s t / 2^t`; `abs_dsum_le` (`≤ 2` for `|s| ≤ 1`), `pow_mul_dsum` (an integer
  after `2^n` when `F ⊆ [0, n]`), `dsum_sq` (the finite square).
* **`gap_bound`** (finite core): `F ⊆ [0, n]`, no `i + j ∈ (n, n + L]` for `i, j ∈ F`,
  `|B| ≤ 2 / 2^(n+L)`, and `b (A + B) + c (A + B)^2 = a / d` with `d ∤ a 2^m` for all `m`
  (`A = dsum s F`).  Then `2^L ≤ d (|c| (|F|^2 + 12) + 2 |b|)`.  `2^n (b A + c A_low^2)` is an
  integer, every other term is `O(2^-L)` after scaling, and a non-dyadic `2^n a / d` is at least
  `1/d` from the integers.
* **`gap_series`**: for `u = Σ' s t / 2^t` with `|s| ≤ 1`, the same relation, and the gap
  hypothesis that neither `S = supp s` nor `S + S` meets `(n, n + L]`:
  `2^L ≤ d (|c| ((n+1)^2 + 12) + 2 |b|)`.
* **`gap_meets`**: the contrapositive.  If `2^L > d (|c| ((n+1)^2 + 12) + 2 |b|)`, some `t ∈ S` or
  some `i + j` with `i, j ∈ S` lies in `(n, n + L]`; so every window of length about
  `2 log₂ n + O(1)` past `n` meets `S ∪ (S + S)`.  `gap_meets_three` is the `d = 3` form.
* **`gap_bound_sharp`**, **`gap_series_sharp`**, **`gap_meets_sharp`** (refinement):
  each `i ∈ F` has a geometric tail of high partners (`high_sharp`, via `tail_geom`), so `|F|^2`
  becomes `|F|` and the window is `log₂ (n + 1) + O(1)` (indeed `log₂ (|F| + 1) + O(1)` in the
  finite form).  `gap_core` is the shared argument; `gap_bound` keeps its signature.
* `supp_infinite`: the support never ends.
* **`quad_approx`** (elementary quadratic rational approximation) and **`consecutive_sharp`**
  (sharp form): if `supp s` misses `(p, q)`, then `2^q ≤ 2^(2p+1) d (|b| + 4 |c|)`, so
  consecutive support points obey `q ≤ 2p + O(1)`.  `consecutive_bound` is the weaker gap-lemma
  version.

**Weight.**  Elementary and generic.  At the key `(2, 3, 0)` it rules
out concentrations of the repeated-choice positions, not avoidance of the key.
-/

namespace NormalNumbers.SqrtTwoRoutes.SparseGap

open Finset

/-- A signed dyadic sum over a finite set. -/
noncomputable def dsum (s : ℕ → ℤ) (F : Finset ℕ) : ℝ := ∑ t ∈ F, (s t : ℝ) / 2 ^ t

theorem term_abs_le (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (t : ℕ) :
    |(s t : ℝ) / 2 ^ t| ≤ (1 / 2 : ℝ) ^ t := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ t), one_div_pow,
    div_le_div_iff_of_pos_right (by positivity)]
  have := hs t
  exact_mod_cast this

theorem abs_dsum_le (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (F : Finset ℕ) : |dsum s F| ≤ 2 := by
  unfold dsum
  calc |∑ t ∈ F, (s t : ℝ) / 2 ^ t| ≤ ∑ t ∈ F, |(s t : ℝ) / 2 ^ t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ F, (1 / 2 : ℝ) ^ t := sum_le_sum fun t _ => term_abs_le s hs t
    _ ≤ ∑ t ∈ range (F.sup id + 1), (1 / 2 : ℝ) ^ t :=
        sum_le_sum_of_subset_of_nonneg
          (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) ht)))
          (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_geometric_two_le _

theorem pow_mul_dsum (s : ℕ → ℤ) (F : Finset ℕ) (n : ℕ) (hF : ∀ t ∈ F, t ≤ n) :
    (2 : ℝ) ^ n * dsum s F = ((∑ t ∈ F, s t * 2 ^ (n - t) : ℤ) : ℝ) := by
  unfold dsum
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have := hF t ht
  rw [show (2 : ℝ) ^ n = 2 ^ (n - t) * 2 ^ t by rw [← pow_add]; congr 1; omega]
  field_simp

theorem dsum_sq (s : ℕ → ℤ) (F : Finset ℕ) :
    dsum s F ^ 2 = ∑ p ∈ F ×ˢ F, ((s p.1 * s p.2 : ℤ) : ℝ) / 2 ^ (p.1 + p.2) := by
  unfold dsum
  rw [sq, sum_mul_sum, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  push_cast
  rw [pow_add]
  field_simp

/-- **The shared core**: any bound `X / 2^L` on the scaled high part of the square gives
`2^L ≤ d (|c| (X + 12) + 2 |b|)`. -/
theorem gap_core (n L d : ℕ) (hd : 0 < d) (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (F : Finset ℕ)
    (hF : ∀ t ∈ F, t ≤ n) (X : ℝ)
    (hX : |(2 : ℝ) ^ n * ∑ p ∈ (F ×ˢ F).filter (fun p => ¬ (p.1 + p.2 ≤ n)),
      ((s p.1 * s p.2 : ℤ) : ℝ) / 2 ^ (p.1 + p.2)| ≤ X / 2 ^ L)
    (B : ℝ) (hB : |B| ≤ 2 / 2 ^ (n + L)) (b c a : ℤ) (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m)
    (hrel : (b : ℝ) * (dsum s F + B) + c * (dsum s F + B) ^ 2 = a / d) :
    (2 : ℝ) ^ L ≤ d * (|(c : ℝ)| * (X + 12) + 2 * |(b : ℝ)|) := by
  classical
  set A := dsum s F
  have hA := abs_dsum_le s hs F
  -- the square split into low and high exponents
  set lowP := (F ×ˢ F).filter fun p => p.1 + p.2 ≤ n
  set highP := (F ×ˢ F).filter fun p => ¬ (p.1 + p.2 ≤ n)
  set f : ℕ × ℕ → ℝ := fun p => ((s p.1 * s p.2 : ℤ) : ℝ) / 2 ^ (p.1 + p.2)
  have hsq : A ^ 2 = ∑ p ∈ lowP, f p + ∑ p ∈ highP, f p := by
    rw [dsum_sq, sum_filter_add_sum_filter_not]
  have hlow : (2 : ℝ) ^ n * ∑ p ∈ lowP, f p =
      ((∑ p ∈ lowP, s p.1 * s p.2 * 2 ^ (n - (p.1 + p.2)) : ℤ) : ℝ) := by
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have := (mem_filter.mp hp).2
    simp only [f]
    rw [show (2 : ℝ) ^ n = 2 ^ (n - (p.1 + p.2)) * 2 ^ (p.1 + p.2) by
      rw [← pow_add]; congr 1; omega]
    push_cast
    field_simp
  have hhigh : |(2 : ℝ) ^ n * ∑ p ∈ highP, f p| ≤ X / 2 ^ L := hX
  obtain ⟨IA, hIA⟩ : ∃ IA : ℤ, (2 : ℝ) ^ n * A = IA := ⟨_, pow_mul_dsum s F n hF⟩
  obtain ⟨IL, hIL⟩ : ∃ IL : ℤ, (2 : ℝ) ^ n * ∑ p ∈ lowP, f p = IL := ⟨_, hlow⟩
  set H := ∑ p ∈ highP, f p
  -- the error after scaling
  set E : ℝ := c * ((2 : ℝ) ^ n * H) + 2 ^ n * (c * (2 * A * B + B ^ 2) + b * B)
  have hscale : (2 : ℝ) ^ n * (a / d) = ((b * IA + c * IL : ℤ) : ℝ) + E := by
    rw [← hrel]
    have : (b : ℝ) * (A + B) + c * (A + B) ^ 2 =
        b * A + c * (∑ p ∈ lowP, f p + H) + (c * (2 * A * B + B ^ 2) + b * B) := by
      rw [← hsq]; ring
    rw [this]; push_cast; rw [← hIA, ← hIL]; simp only [E]; ring
  have h2L : (0 : ℝ) < 2 ^ L := by positivity
  have hnB : (2 : ℝ) ^ n * |B| ≤ 2 / 2 ^ L := by
    calc (2 : ℝ) ^ n * |B| ≤ 2 ^ n * (2 / 2 ^ (n + L)) := by gcongr
      _ = 2 / 2 ^ L := by rw [pow_add]; field_simp
  have hB1 : |B| ≤ 2 := by
    refine hB.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n + L)]
  have hE : |E| ≤ (|(c : ℝ)| * (X + 12) + 2 * |(b : ℝ)|) / 2 ^ L := by
    have t1 : |(c : ℝ) * ((2 : ℝ) ^ n * H)| ≤ |(c : ℝ)| * (X / 2 ^ L) := by
      rw [abs_mul]; gcongr
    have t2 : |(2 : ℝ) ^ n * (c * (2 * A * B + B ^ 2) + b * B)| ≤
        |(c : ℝ)| * (12 / 2 ^ L) + |(b : ℝ)| * (2 / 2 ^ L) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
      calc (2 : ℝ) ^ n * |c * (2 * A * B + B ^ 2) + b * B|
          ≤ 2 ^ n * (|(c : ℝ)| * (2 * |A| * |B| + |B| * |B|) + |(b : ℝ)| * |B|) := by
            gcongr
            calc |(c : ℝ) * (2 * A * B + B ^ 2) + b * B|
                ≤ |(c : ℝ) * (2 * A * B + B ^ 2)| + |(b : ℝ) * B| := abs_add_le _ _
              _ ≤ _ := by
                rw [abs_mul, abs_mul]
                gcongr
                calc |2 * A * B + B ^ 2| ≤ |2 * A * B| + |B ^ 2| := abs_add_le _ _
                  _ = 2 * |A| * |B| + |B| * |B| := by
                    rw [abs_mul, abs_mul, sq, abs_mul]; norm_num
        _ = |(c : ℝ)| * ((2 * |A| + |B|) * (2 ^ n * |B|)) + |(b : ℝ)| * (2 ^ n * |B|) := by ring
        _ ≤ |(c : ℝ)| * ((2 * 2 + 2) * (2 / 2 ^ L)) + |(b : ℝ)| * (2 / 2 ^ L) := by
            gcongr
        _ = |(c : ℝ)| * (12 / 2 ^ L) + |(b : ℝ)| * (2 / 2 ^ L) := by ring
    calc |E| ≤ |(c : ℝ) * ((2 : ℝ) ^ n * H)| +
          |(2 : ℝ) ^ n * (c * (2 * A * B + B ^ 2) + b * B)| := abs_add_le _ _
      _ ≤ |(c : ℝ)| * (X / 2 ^ L) +
          (|(c : ℝ)| * (12 / 2 ^ L) + |(b : ℝ)| * (2 / 2 ^ L)) := add_le_add t1 t2
      _ = _ := by ring
  -- the rational distance
  set Z : ℤ := b * IA + c * IL
  set N0 : ℤ := a * 2 ^ n - d * Z
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hN0 : (N0 : ℝ) = d * E := by
    simp only [N0]; push_cast
    have := hscale
    field_simp at this
    linear_combination this
  have hN0ne : N0 ≠ 0 := by
    intro h0
    apply hnd n
    exact ⟨Z, by simp only [N0] at h0; linarith⟩
  have h1 : (1 : ℝ) ≤ |(N0 : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0ne
  rw [hN0, abs_mul, abs_of_pos hdR] at h1
  have := mul_le_mul_of_nonneg_left hE hdR.le
  have h3 : (1 : ℝ) ≤ d * ((|(c : ℝ)| * (X + 12) + 2 * |(b : ℝ)|) / 2 ^ L) :=
    h1.trans this
  rw [mul_div_assoc', le_div_iff₀ h2L, one_mul] at h3
  exact h3

/-- The crude high part: at most `|F|^2` pairs, each at most `2^-(n+L)`. -/
theorem high_sq (n L : ℕ) (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (F : Finset ℕ)
    (hsum : ∀ i ∈ F, ∀ j ∈ F, ¬ (n < i + j ∧ i + j ≤ n + L)) :
    |(2 : ℝ) ^ n * ∑ p ∈ (F ×ˢ F).filter (fun p => ¬ (p.1 + p.2 ≤ n)),
      ((s p.1 * s p.2 : ℤ) : ℝ) / 2 ^ (p.1 + p.2)| ≤ (F.card ^ 2 : ℝ) / 2 ^ L := by
  classical
  set highP := (F ×ˢ F).filter fun p => ¬ (p.1 + p.2 ≤ n)
  set f : ℕ × ℕ → ℝ := fun p => ((s p.1 * s p.2 : ℤ) : ℝ) / 2 ^ (p.1 + p.2)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  have hterm : ∀ p ∈ highP, |f p| ≤ 1 / 2 ^ (n + L) := by
    intro p hp
    obtain ⟨hpF, hp2⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hpF
    have hbig : n + L < p.1 + p.2 := by
      by_contra hle; push Not at hle
      exact hsum p.1 h1 p.2 h2 ⟨by omega, hle⟩
    simp only [f]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (p.1 + p.2))]
    have hss : |((s p.1 * s p.2 : ℤ) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs, abs_mul]
      have := hs p.1; have := hs p.2
      have : |s p.1| * |s p.2| ≤ 1 := by nlinarith [abs_nonneg (s p.1), abs_nonneg (s p.2)]
      exact_mod_cast this
    calc |((s p.1 * s p.2 : ℤ) : ℝ)| / 2 ^ (p.1 + p.2) ≤ 1 / 2 ^ (p.1 + p.2) := by gcongr
      _ ≤ 1 / 2 ^ (n + L) := by gcongr; norm_num
  have hcard : (highP.card : ℝ) ≤ F.card ^ 2 := by
    have : highP.card ≤ F.card ^ 2 := by
      rw [sq, ← card_product]; exact card_filter_le _ _
    exact_mod_cast this
  calc (2 : ℝ) ^ n * |∑ p ∈ highP, f p| ≤ 2 ^ n * ∑ p ∈ highP, |f p| := by
        gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ 2 ^ n * ∑ p ∈ highP, 1 / (2 : ℝ) ^ (n + L) := by gcongr with p hp; exact hterm p hp
    _ = highP.card / 2 ^ L := by
        rw [sum_const, nsmul_eq_mul, pow_add]; field_simp
    _ ≤ (F.card ^ 2 : ℝ) / 2 ^ L := by gcongr

/-- A finite geometric tail: indices at least `K` sum to at most `2 (1/2)^K`. -/
theorem tail_geom (K : ℕ) (S : Finset ℕ) (hS : ∀ k ∈ S, K ≤ k) :
    ∑ k ∈ S, (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2) ^ K := by
  have hinj : Set.InjOn (fun k => k - K) (S : Set ℕ) := fun x hx y hy hxy => by
    have := hS x hx; have := hS y hy; simp only at hxy; omega
  calc ∑ k ∈ S, (1 / 2 : ℝ) ^ k = ∑ k ∈ S, (1 / 2 : ℝ) ^ K * (1 / 2) ^ (k - K) :=
        sum_congr rfl fun k hk => by rw [← pow_add]; congr 1; have := hS k hk; omega
    _ = (1 / 2 : ℝ) ^ K * ∑ m ∈ S.image (fun k => k - K), (1 / 2 : ℝ) ^ m := by
        rw [← mul_sum, sum_image hinj]
    _ ≤ (1 / 2 : ℝ) ^ K * 2 := by
        gcongr
        calc ∑ m ∈ S.image (fun k => k - K), (1 / 2 : ℝ) ^ m ≤ ∑' m, (1 / 2 : ℝ) ^ m :=
              summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)
          _ = 2 := tsum_geometric_two
    _ = 2 * (1 / 2) ^ K := by ring

/-- **The sharp high part**: with no `i + j ∈ (n, n + L]`, each `i ∈ F` contributes
a geometric tail at most `2^-(n+L)`, so the scaled high part is at most `|F| / 2^L`. -/
theorem high_sharp (n L : ℕ) (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (F : Finset ℕ)
    (hsum : ∀ i ∈ F, ∀ j ∈ F, ¬ (n < i + j ∧ i + j ≤ n + L)) :
    |(2 : ℝ) ^ n * ∑ p ∈ (F ×ˢ F).filter (fun p => ¬ (p.1 + p.2 ≤ n)),
      ((s p.1 * s p.2 : ℤ) : ℝ) / 2 ^ (p.1 + p.2)| ≤ (F.card : ℝ) / 2 ^ L := by
  classical
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  have hterm : ∀ p : ℕ × ℕ, |((s p.1 * s p.2 : ℤ) : ℝ) / 2 ^ (p.1 + p.2)| ≤
      (1 / 2 : ℝ) ^ (p.1 + p.2) := fun p => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (p.1 + p.2)), one_div_pow,
      div_le_div_iff_of_pos_right (by positivity), ← Int.cast_abs, abs_mul]
    have := hs p.1; have := hs p.2
    have : |s p.1| * |s p.2| ≤ 1 := by nlinarith [abs_nonneg (s p.1), abs_nonneg (s p.2)]
    exact_mod_cast this
  have hinner : ∀ i ∈ F, ∑ j ∈ F.filter (fun j => ¬ (i + j ≤ n)), (1 / 2 : ℝ) ^ (i + j) ≤
      (1 / 2 : ℝ) ^ (n + L) := by
    intro i hi
    rw [← sum_image (s := F.filter (fun j => ¬ (i + j ≤ n))) (g := fun j => i + j)
      (f := fun k => (1 / 2 : ℝ) ^ k) (fun x _ y _ h => by simpa using h)]
    refine (tail_geom (n + L + 1) _ fun k hk => ?_).trans (by rw [pow_succ]; ring_nf; rfl)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hjF, hj2⟩ := mem_filter.mp hj
    have := hsum i hi j hjF
    omega
  calc (2 : ℝ) ^ n * |∑ p ∈ (F ×ˢ F).filter (fun p => ¬ (p.1 + p.2 ≤ n)),
        ((s p.1 * s p.2 : ℤ) : ℝ) / 2 ^ (p.1 + p.2)|
      ≤ 2 ^ n * ∑ p ∈ (F ×ˢ F).filter (fun p => ¬ (p.1 + p.2 ≤ n)),
          (1 / 2 : ℝ) ^ (p.1 + p.2) := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => hterm p)
    _ = 2 ^ n * ∑ i ∈ F, ∑ j ∈ F.filter (fun j => ¬ (i + j ≤ n)), (1 / 2 : ℝ) ^ (i + j) := by
        rw [sum_filter, sum_product]
        congr 1
        exact sum_congr rfl fun i _ => (sum_filter _ _).symm
    _ ≤ 2 ^ n * ∑ i ∈ F, (1 / 2 : ℝ) ^ (n + L) := by gcongr with i hi; exact hinner i hi
    _ = (F.card : ℝ) / 2 ^ L := by
        rw [sum_const, nsmul_eq_mul, one_div_pow, pow_add]; field_simp

/-- **The finite core** (the first gap lemma, `|F|^2` form). -/
theorem gap_bound (n L d : ℕ) (hd : 0 < d) (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (F : Finset ℕ)
    (hF : ∀ t ∈ F, t ≤ n) (hsum : ∀ i ∈ F, ∀ j ∈ F, ¬ (n < i + j ∧ i + j ≤ n + L))
    (B : ℝ) (hB : |B| ≤ 2 / 2 ^ (n + L)) (b c a : ℤ) (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m)
    (hrel : (b : ℝ) * (dsum s F + B) + c * (dsum s F + B) ^ 2 = a / d) :
    (2 : ℝ) ^ L ≤ d * (|(c : ℝ)| * (F.card ^ 2 + 12) + 2 * |(b : ℝ)|) :=
  gap_core n L d hd s hs F hF _ (high_sq n L s hs F hsum) B hB b c a hnd hrel

/-- **The sharp finite core**: `|F|` in place of `|F|^2`. -/
theorem gap_bound_sharp (n L d : ℕ) (hd : 0 < d) (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1)
    (F : Finset ℕ) (hF : ∀ t ∈ F, t ≤ n)
    (hsum : ∀ i ∈ F, ∀ j ∈ F, ¬ (n < i + j ∧ i + j ≤ n + L))
    (B : ℝ) (hB : |B| ≤ 2 / 2 ^ (n + L)) (b c a : ℤ) (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m)
    (hrel : (b : ℝ) * (dsum s F + B) + c * (dsum s F + B) ^ 2 = a / d) :
    (2 : ℝ) ^ L ≤ d * (|(c : ℝ)| * (F.card + 12) + 2 * |(b : ℝ)|) :=
  gap_core n L d hd s hs F hF _ (high_sharp n L s hs F hsum) B hB b c a hnd hrel

/-- **The series form.**  `u = Σ' s t / 2^t`, `|s| ≤ 1`; if neither `supp s` nor its sumset
meets `(n, n + L]`, then `2^L ≤ d (|c| ((n+1)^2 + 12) + 2 |b|)`. -/
theorem gap_series (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (u : ℝ)
    (hu : u = ∑' t, (s t : ℝ) / 2 ^ t) (b c a : ℤ) (d : ℕ) (hd : 0 < d)
    (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m) (hrel : (b : ℝ) * u + c * u ^ 2 = a / d) (n L : ℕ)
    (hgap1 : ∀ t, n < t → t ≤ n + L → s t = 0)
    (hgap2 : ∀ i j, s i ≠ 0 → s j ≠ 0 → ¬ (n < i + j ∧ i + j ≤ n + L)) :
    (2 : ℝ) ^ L ≤ d * (|(c : ℝ)| * ((n + 1) ^ 2 + 12) + 2 * |(b : ℝ)|) := by
  classical
  set f : ℕ → ℝ := fun t => (s t : ℝ) / 2 ^ t
  have hf : Summable f := Summable.of_norm_bounded summable_geometric_two
    (fun t => by rw [Real.norm_eq_abs]; exact term_abs_le s hs t)
  set F := (range (n + 1)).filter fun t => s t ≠ 0
  have hF : ∀ t ∈ F, t ≤ n := fun t ht => by
    have := (mem_filter.mp ht).1; rw [mem_range] at this; omega
  set M := n + 1 + L
  set B := ∑' t, f (t + M)
  have hsplit : u = dsum s F + B := by
    rw [hu, ← Summable.sum_add_tsum_nat_add M hf, sum_range_add]
    have h0 : ∑ x ∈ range L, f (n + 1 + x) = 0 :=
      sum_eq_zero fun k hk => by
        rw [mem_range] at hk
        simp only [f, hgap1 (n + 1 + k) (by omega) (by omega), Int.cast_zero, zero_div]
    have hA : dsum s F = ∑ x ∈ range (n + 1), f x := by
      unfold dsum
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      split_ifs with h
      · rfl
      · push Not at h; simp only [f, h, Int.cast_zero, zero_div]
    rw [h0, add_zero, hA]
  have hB : |B| ≤ 2 / 2 ^ (n + L) := by
    have hg : Summable fun t : ℕ => (1 / 2 : ℝ) ^ (t + M) := by
      simp only [pow_add]; exact summable_geometric_two.mul_right _
    have hfa : Summable fun t => |f (t + M)| :=
      ((summable_nat_add_iff M).mpr hf).abs
    calc |B| ≤ ∑' t, |f (t + M)| := by
          have := norm_tsum_le_tsum_norm ((summable_nat_add_iff M).mpr hf).norm
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∑' t, (1 / 2 : ℝ) ^ (t + M) :=
          Summable.tsum_le_tsum (fun t => term_abs_le s hs (t + M)) hfa hg
      _ = 2 * (1 / 2) ^ M := by
          simp only [pow_add]; rw [tsum_mul_right, tsum_geometric_two]
      _ ≤ 2 / 2 ^ (n + L) := by
          rw [one_div_pow, mul_one_div]
          gcongr
          · norm_num
          · omega
  have hsum : ∀ i ∈ F, ∀ j ∈ F, ¬ (n < i + j ∧ i + j ≤ n + L) := fun i hi j hj =>
    hgap2 i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hcore := gap_bound n L d hd s hs F hF hsum B hB b c a hnd (by rw [← hsplit]; exact hrel)
  have hcard : (F.card : ℝ) ≤ n + 1 := by
    have : F.card ≤ n + 1 := (card_filter_le _ _).trans (card_range _).le
    exact_mod_cast this
  refine hcore.trans ?_
  have hd0 : (0 : ℝ) ≤ d := by positivity
  gcongr

/-- **Every long window past `n` meets `S ∪ (S + S)`**, `S = supp s`. -/
theorem gap_meets (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (u : ℝ)
    (hu : u = ∑' t, (s t : ℝ) / 2 ^ t) (b c a : ℤ) (d : ℕ) (hd : 0 < d)
    (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m) (hrel : (b : ℝ) * u + c * u ^ 2 = a / d) (n L : ℕ)
    (hL : d * (|(c : ℝ)| * ((n + 1) ^ 2 + 12) + 2 * |(b : ℝ)|) < 2 ^ L) :
    (∃ t, n < t ∧ t ≤ n + L ∧ s t ≠ 0) ∨
      ∃ i j, s i ≠ 0 ∧ s j ≠ 0 ∧ n < i + j ∧ i + j ≤ n + L := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  have := gap_series s hs u hu b c a d hd hnd hrel n L (fun t ht1 ht2 => h1 t ht1 ht2)
    (fun i j hi hj ⟨hlo, hhi⟩ => absurd hhi (not_le.mpr (h2 i j hi hj hlo)))
  linarith

/-- The `d = 3` form (inert three): `3 ∤ a`. -/
theorem gap_meets_three (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (u : ℝ)
    (hu : u = ∑' t, (s t : ℝ) / 2 ^ t) (b c a : ℤ) (ha : ¬ (3 : ℤ) ∣ a)
    (hrel : (b : ℝ) * u + c * u ^ 2 = a / 3) (n L : ℕ)
    (hL : 3 * (|(c : ℝ)| * ((n + 1) ^ 2 + 12) + 2 * |(b : ℝ)|) < 2 ^ L) :
    (∃ t, n < t ∧ t ≤ n + L ∧ s t ≠ 0) ∨
      ∃ i j, s i ≠ 0 ∧ s j ≠ 0 ∧ n < i + j ∧ i + j ≤ n + L := by
  have hnd : ∀ m : ℕ, ¬ ((3 : ℕ) : ℤ) ∣ a * 2 ^ m := by
    intro m hdvd
    rcases (Int.Prime.dvd_mul' Nat.prime_three hdvd) with h | h
    · exact ha (by exact_mod_cast h)
    · have : (3 : ℤ) ∣ 2 := Int.Prime.dvd_pow' Nat.prime_three h
      omega
  exact gap_meets s hs u hu b c a 3 (by norm_num) hnd (by exact_mod_cast hrel) n L
    (by exact_mod_cast hL)

/-- **The sharp series form** (`log₂ n + O(1)` windows).  `u = Σ' s t / 2^t`, `|s| ≤ 1`; if
neither `supp s` nor its sumset meets `(n, n + L]`, then `2^L ≤ d (|c| (n + 13) + 2 |b|)`. -/
theorem gap_series_sharp (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (u : ℝ)
    (hu : u = ∑' t, (s t : ℝ) / 2 ^ t) (b c a : ℤ) (d : ℕ) (hd : 0 < d)
    (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m) (hrel : (b : ℝ) * u + c * u ^ 2 = a / d) (n L : ℕ)
    (hgap1 : ∀ t, n < t → t ≤ n + L → s t = 0)
    (hgap2 : ∀ i j, s i ≠ 0 → s j ≠ 0 → ¬ (n < i + j ∧ i + j ≤ n + L)) :
    (2 : ℝ) ^ L ≤ d * (|(c : ℝ)| * ((n + 1) + 12) + 2 * |(b : ℝ)|) := by
  classical
  set f : ℕ → ℝ := fun t => (s t : ℝ) / 2 ^ t
  have hf : Summable f := Summable.of_norm_bounded summable_geometric_two
    (fun t => by rw [Real.norm_eq_abs]; exact term_abs_le s hs t)
  set F := (range (n + 1)).filter fun t => s t ≠ 0
  have hF : ∀ t ∈ F, t ≤ n := fun t ht => by
    have := (mem_filter.mp ht).1; rw [mem_range] at this; omega
  set M := n + 1 + L
  set B := ∑' t, f (t + M)
  have hsplit : u = dsum s F + B := by
    rw [hu, ← Summable.sum_add_tsum_nat_add M hf, sum_range_add]
    have h0 : ∑ x ∈ range L, f (n + 1 + x) = 0 :=
      sum_eq_zero fun k hk => by
        rw [mem_range] at hk
        simp only [f, hgap1 (n + 1 + k) (by omega) (by omega), Int.cast_zero, zero_div]
    have hA : dsum s F = ∑ x ∈ range (n + 1), f x := by
      unfold dsum
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      split_ifs with h
      · rfl
      · push Not at h; simp only [f, h, Int.cast_zero, zero_div]
    rw [h0, add_zero, hA]
  have hB : |B| ≤ 2 / 2 ^ (n + L) := by
    have hg : Summable fun t : ℕ => (1 / 2 : ℝ) ^ (t + M) := by
      simp only [pow_add]; exact summable_geometric_two.mul_right _
    have hfa : Summable fun t => |f (t + M)| :=
      ((summable_nat_add_iff M).mpr hf).abs
    calc |B| ≤ ∑' t, |f (t + M)| := by
          have := norm_tsum_le_tsum_norm ((summable_nat_add_iff M).mpr hf).norm
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∑' t, (1 / 2 : ℝ) ^ (t + M) :=
          Summable.tsum_le_tsum (fun t => term_abs_le s hs (t + M)) hfa hg
      _ = 2 * (1 / 2) ^ M := by
          simp only [pow_add]; rw [tsum_mul_right, tsum_geometric_two]
      _ ≤ 2 / 2 ^ (n + L) := by
          rw [one_div_pow, mul_one_div]
          gcongr
          · norm_num
          · omega
  have hsum : ∀ i ∈ F, ∀ j ∈ F, ¬ (n < i + j ∧ i + j ≤ n + L) := fun i hi j hj =>
    hgap2 i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hcore := gap_bound_sharp n L d hd s hs F hF hsum B hB b c a hnd
    (by rw [← hsplit]; exact hrel)
  have hcard : (F.card : ℝ) ≤ n + 1 := by
    have : F.card ≤ n + 1 := (card_filter_le _ _).trans (card_range _).le
    exact_mod_cast this
  refine hcore.trans ?_
  have hd0 : (0 : ℝ) ≤ d := by positivity
  gcongr

/-- **Every window of length `log₂ n + O(1)` past `n` meets `S ∪ (S + S)`.** -/
theorem gap_meets_sharp (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (u : ℝ)
    (hu : u = ∑' t, (s t : ℝ) / 2 ^ t) (b c a : ℤ) (d : ℕ) (hd : 0 < d)
    (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m) (hrel : (b : ℝ) * u + c * u ^ 2 = a / d) (n L : ℕ)
    (hL : d * (|(c : ℝ)| * ((n + 1) + 12) + 2 * |(b : ℝ)|) < 2 ^ L) :
    (∃ t, n < t ∧ t ≤ n + L ∧ s t ≠ 0) ∨
      ∃ i j, s i ≠ 0 ∧ s j ≠ 0 ∧ n < i + j ∧ i + j ≤ n + L := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  have := gap_series_sharp s hs u hu b c a d hd hnd hrel n L (fun t ht1 ht2 => h1 t ht1 ht2)
    (fun i j hi hj ⟨hlo, hhi⟩ => absurd hhi (not_le.mpr (h2 i j hi hj hlo)))
  linarith

/-- The sharp `d = 3` form. -/
theorem gap_meets_three_sharp (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (u : ℝ)
    (hu : u = ∑' t, (s t : ℝ) / 2 ^ t) (b c a : ℤ) (ha : ¬ (3 : ℤ) ∣ a)
    (hrel : (b : ℝ) * u + c * u ^ 2 = a / 3) (n L : ℕ)
    (hL : 3 * (|(c : ℝ)| * ((n + 1) + 12) + 2 * |(b : ℝ)|) < 2 ^ L) :
    (∃ t, n < t ∧ t ≤ n + L ∧ s t ≠ 0) ∨
      ∃ i j, s i ≠ 0 ∧ s j ≠ 0 ∧ n < i + j ∧ i + j ≤ n + L := by
  have hnd : ∀ m : ℕ, ¬ ((3 : ℕ) : ℤ) ∣ a * 2 ^ m := by
    intro m hdvd
    rcases (Int.Prime.dvd_mul' Nat.prime_three hdvd) with h | h
    · exact ha (by exact_mod_cast h)
    · have : (3 : ℤ) ∣ 2 := Int.Prime.dvd_pow' Nat.prime_three h
      omega
  exact gap_meets_sharp s hs u hu b c a 3 (by norm_num) hnd (by exact_mod_cast hrel) n L
    (by exact_mod_cast hL)

/-- **No super-doubling, via the gap lemma.**  If `supp s` misses `(t₁, t₂)` and `2 t₁ < t₂`, then
`2^(t₂ - 1 - 2 t₁) ≤ d (|c| ((2 t₁ + 1)^2 + 12) + 2 |b|)`.  Superseded by `consecutive_sharp`
(no log term). -/
theorem consecutive_bound (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (u : ℝ)
    (hu : u = ∑' t, (s t : ℝ) / 2 ^ t) (b c a : ℤ) (d : ℕ) (hd : 0 < d)
    (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m) (hrel : (b : ℝ) * u + c * u ^ 2 = a / d)
    (t₁ t₂ : ℕ) (hbetween : ∀ t, t₁ < t → t < t₂ → s t = 0)
    (ht : 2 * t₁ < t₂) :
    (2 : ℝ) ^ (t₂ - 1 - 2 * t₁) ≤ d * (|(c : ℝ)| * ((2 * t₁ + 1) ^ 2 + 12) + 2 * |(b : ℝ)|) := by
  have key := gap_series s hs u hu b c a d hd hnd hrel (2 * t₁) (t₂ - 1 - 2 * t₁)
    (fun t h1 h2 => hbetween t (by omega) (by omega))
    (fun i j hi hj ⟨hlo, hhi⟩ => by
      by_cases hi1 : i ≤ t₁
      · by_cases hj1 : j ≤ t₁
        · omega
        · have : t₂ ≤ j := by
            by_contra h; push Not at h; exact hj (hbetween j (by omega) h)
          omega
      · have : t₂ ≤ i := by
          by_contra h; push Not at h; exact hi (hbetween i (by omega) h)
        omega)
  push_cast at key
  exact key

/-- **The support never ends**: a non-dyadic quadratic value has repeat positions arbitrarily
late. -/
theorem supp_infinite (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (u : ℝ)
    (hu : u = ∑' t, (s t : ℝ) / 2 ^ t) (b c a : ℤ) (d : ℕ) (hd : 0 < d)
    (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m) (hrel : (b : ℝ) * u + c * u ^ 2 = a / d) (N : ℕ) :
    ∃ t, N ≤ t ∧ s t ≠ 0 := by
  by_contra hno
  push Not at hno
  set K : ℝ := d * (|(c : ℝ)| * ((2 * N + 1) ^ 2 + 12) + 2 * |(b : ℝ)|)
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  have key := gap_series s hs u hu b c a d hd hnd hrel (2 * N) L
    (fun t h1 _ => hno t (by omega))
    (fun i j hi hj ⟨hlo, _⟩ => by
      have := hno i; have := hno j
      by_cases hiN : N ≤ i
      · exact hi (hno i hiN)
      · by_cases hjN : N ≤ j
        · exact hj (hno j hjN)
        · omega)
  push_cast at key
  linarith

/-- **Quadratic rational approximation** (elementary): if `2^p A` is an integer,
`|u - A| ≤ 2 / 2^q`, `|A|, |u| ≤ 2`, and `b u + c u^2 = a / d` is non-dyadic, then
`2^q ≤ 2^(2p+1) d (|b| + 4 |c|)`. -/
theorem quad_approx (u A : ℝ) (p q : ℕ) (IA : ℤ) (hIA : (2 : ℝ) ^ p * A = IA)
    (huA : |u - A| ≤ 2 / 2 ^ q) (hA : |A| ≤ 2) (hu : |u| ≤ 2) (b c a : ℤ) (d : ℕ) (hd : 0 < d)
    (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m) (hrel : (b : ℝ) * u + c * u ^ 2 = a / d) :
    (2 : ℝ) ^ q ≤ 2 ^ (2 * p + 1) * d * (|(b : ℝ)| + 4 * |(c : ℝ)|) := by
  set Z : ℤ := b * 2 ^ p * IA + c * IA ^ 2
  set E : ℝ := (2 : ℝ) ^ (2 * p) * ((u - A) * (b + c * (u + A)))
  have h2p : (2 : ℝ) ^ (2 * p) = 2 ^ p * 2 ^ p := by rw [two_mul, pow_add]
  have hscale : (2 : ℝ) ^ (2 * p) * (a / d) = (Z : ℝ) + E := by
    rw [← hrel]; simp only [Z, E]; push_cast; rw [← hIA, h2p]; ring
  have hE : |E| ≤ 2 ^ (2 * p) * (2 / 2 ^ q) * (|(b : ℝ)| + 4 * |(c : ℝ)|) := by
    simp only [E]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * p)), abs_mul, mul_assoc]
    gcongr
    calc |(b : ℝ) + c * (u + A)| ≤ |(b : ℝ)| + |(c : ℝ)| * (|u| + |A|) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]; gcongr; exact abs_add_le _ _
      _ ≤ |(b : ℝ)| + |(c : ℝ)| * (2 + 2) := by gcongr
      _ = _ := by ring
  set N0 : ℤ := a * 2 ^ (2 * p) - d * Z
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hN0 : (N0 : ℝ) = d * E := by
    simp only [N0]; push_cast
    have := hscale
    field_simp at this
    linear_combination this
  have hN0ne : N0 ≠ 0 := by
    intro h0; apply hnd (2 * p); exact ⟨Z, by simp only [N0] at h0; linarith⟩
  have h1 : (1 : ℝ) ≤ |(N0 : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0ne
  rw [hN0, abs_mul, abs_of_pos hdR] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_left hE hdR.le)
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  have e : (d : ℝ) * (2 ^ (2 * p) * (2 / 2 ^ q) * (|(b : ℝ)| + 4 * |(c : ℝ)|)) =
      (2 ^ (2 * p + 1) * d * (|(b : ℝ)| + 4 * |(c : ℝ)|)) / 2 ^ q := by
    rw [pow_succ]; field_simp
  rw [e, le_div_iff₀ h2q, one_mul] at h3
  exact h3

/-- **Consecutive support points: `q ≤ 2p + O(1)`.**  If `supp s` misses `(p, q)`, then
`2^q ≤ 2^(2p+1) d (|b| + 4 |c|)`. -/
theorem consecutive_sharp (s : ℕ → ℤ) (hs : ∀ t, |s t| ≤ 1) (u : ℝ)
    (hu : u = ∑' t, (s t : ℝ) / 2 ^ t) (b c a : ℤ) (d : ℕ) (hd : 0 < d)
    (hnd : ∀ m : ℕ, ¬ (d : ℤ) ∣ a * 2 ^ m) (hrel : (b : ℝ) * u + c * u ^ 2 = a / d)
    (p q : ℕ) (hpq : p < q) (hbetween : ∀ t, p < t → t < q → s t = 0) :
    (2 : ℝ) ^ q ≤ 2 ^ (2 * p + 1) * d * (|(b : ℝ)| + 4 * |(c : ℝ)|) := by
  set f : ℕ → ℝ := fun t => (s t : ℝ) / 2 ^ t
  have hf : Summable f := Summable.of_norm_bounded summable_geometric_two
    (fun t => by rw [Real.norm_eq_abs]; exact term_abs_le s hs t)
  set A := dsum s (range (p + 1))
  have hsplit : u = A + ∑' t, f (t + q) := by
    rw [hu, ← Summable.sum_add_tsum_nat_add q hf,
      show q = (p + 1) + (q - (p + 1)) by omega, sum_range_add]
    have h0 : ∑ x ∈ range (q - (p + 1)), f (p + 1 + x) = 0 :=
      sum_eq_zero fun k hk => by
        rw [mem_range] at hk
        simp only [f, hbetween (p + 1 + k) (by omega) (by omega), Int.cast_zero, zero_div]
    rw [h0, add_zero, show p + 1 + (q - (p + 1)) = q by omega]
    rfl
  have htail : |∑' t, f (t + q)| ≤ 2 / 2 ^ q := by
    have hg : Summable fun t : ℕ => (1 / 2 : ℝ) ^ (t + q) := by
      simp only [pow_add]; exact summable_geometric_two.mul_right _
    calc |∑' t, f (t + q)| ≤ ∑' t, |f (t + q)| := by
          have := norm_tsum_le_tsum_norm ((summable_nat_add_iff q).mpr hf).norm
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∑' t, (1 / 2 : ℝ) ^ (t + q) :=
          Summable.tsum_le_tsum (fun t => term_abs_le s hs (t + q))
            ((summable_nat_add_iff q).mpr hf).abs hg
      _ = 2 * (1 / 2) ^ q := by
          simp only [pow_add]; rw [tsum_mul_right, tsum_geometric_two]
      _ = 2 / 2 ^ q := by rw [one_div_pow, mul_one_div]
  have huabs : |u| ≤ 2 := by
    rw [hu]
    calc |∑' t, f t| ≤ ∑' t, |f t| := by
          have := norm_tsum_le_tsum_norm hf.norm
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∑' t, (1 / 2 : ℝ) ^ t :=
          Summable.tsum_le_tsum (fun t => term_abs_le s hs t) hf.abs summable_geometric_two
      _ = 2 := tsum_geometric_two
  exact quad_approx u A p q _ (pow_mul_dsum s _ p fun t ht => by rw [mem_range] at ht; omega)
    (by rw [hsplit, add_sub_cancel_left]; exact htail) (abs_dsum_le s hs _) huabs b c a d hd
    hnd hrel

end NormalNumbers.SqrtTwoRoutes.SparseGap
