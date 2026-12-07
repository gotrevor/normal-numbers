/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DirichletForcing

/-!
# A slope-two Dirichlet window for `√2`

**`sqrtTwo_dirichlet_window`**: for every binary word `W` of length `k` and every start `N`, one
odd `o ≤ 2 · 4^k` puts `W` in the binary expansion of `o √2` at some position
`n ∈ [N, 2N + 2k + 2]`.  The multiplier may change with `N`.

**`sqrtTwo_all_triples_window`**: through the de Bruijn word `deBruijn3` (length 10), one odd
`o ≤ 2 · 4^10` and one start `n ∈ [N, 2N + 22]` carry every three-bit word at an offset `i < 8`
from `n` in `o √2`.

**`sqrtTwo_all_quads_window`**: through the linear de Bruijn word
`deBruijn4 = 0000100110101111000` (length 19, every four-bit word a factor, `deBruijn4_factor`),
one odd `o ≤ 2 · 4^19` and one start `n ∈ [N, 2N + 40]` carry every four-bit word at an offset
`i < 16` from `n` in `o √2`.

Proof.  This is `DirichletForcing.dirichlet_hit` with one extra input.  Dirichlet at
`y = 2^N √2` gives `0 < d ≤ L = 2^k` and `e = d y - j` with `0 < |e| ≤ 1/(L+1)`; `scale_step`
gives `s` with `1/(2L) ≤ 2^s |e| < 1/L`; a walk step `t ≤ 2L` lands in the `W` cylinder; and
`t d = 2^v o` with `o` odd puts the hit at `N + s + v`.  For `√2` the quadratic bound
`FurstenbergWord.sqrtTwo_error_lower` (the norm `2 (d 2^N)^2 - P^2` is a nonzero integer) and
`round_le` give `|e| ≥ 1/(4 d 2^N) ≥ 1/(4 L 2^N)`.  If `s ≥ N + 2`, then
`2^s |e| ≥ 2^(N+2)/(4 L 2^N) = 1/L`, against the upper bound from `scale_step`; so `s ≤ N + 1`.
Also `2^v ≤ t d ≤ 2 L^2 = 2^(2k+1)`, so `v ≤ 2k + 1`, and `o ≤ t d ≤ 2 · 4^k`.  Hence
`n = N + s + v ≤ 2N + 2k + 2`.

Numeric check (exact integer `√2` digits, not part of the build): for `W = deBruijn3` and
`N = 0, …, 40`, with `d` the Dirichlet minimizer, the observed `n - 2N` is at most `3` (bound
`22`) and the observed `o` is at most `394723` (bound `2097152`).

**Weight.**  This is specific to `√2`: it uses the norm on `ℤ[√2]` through `sqrtTwo_error_lower`.
For every word length `k` it gives an explicit odd cap `2 · 4^k` and a slope-two deadline
`2N + 2k + 2`, simultaneously for every `N`.  The caps are astronomically larger than the
odd-menu floors (eight triples: `29`, from `TripleFloor.odd_triple_floor`; four-bit words:
`2479`, for one sparse irrational, not formalized
here) and than `EightWaitTime`'s odd cap `101` for all eight triples, which has a slope-`16`
deadline.  It is a uniform-in-`k` baseline, not an improvement of any fixed-`k`
result, and it says nothing about smaller caps.
-/

namespace NormalNumbers.SqrtTwoRoutes.DirichletWindow

open NormalNumbers Set Filter
open NormalNumbers.SqrtTwoRoutes.DirichletForcing

/-- **One hit in a slope-two window**: for every binary word `W` and every start `N`, an odd
multiplier `o ≤ 2 · 4^|W|` puts `W` in `o √2` at some position in `[N, 2N + 2|W| + 2]`. -/
theorem sqrtTwo_dirichlet_window (W : List ℕ) (hW : ∀ d ∈ W, d < 2) (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o ≤ 2 * 4 ^ W.length ∧
      ∃ n, N ≤ n ∧ n ≤ 2 * N + 2 * W.length + 2 ∧
        OccursAt 2 ((o : ℝ) * Real.sqrt 2) W n := by
  have hx : Irrational (Real.sqrt 2) := irrational_sqrt_two
  set k := W.length with hk
  set A : ℕ := blockNatVal 2 W with hA
  have hAlt : A < 2 ^ k := blockNatVal_lt 2 W hW
  set L : ℝ := (2 : ℝ) ^ k with hLdef
  have hL : 0 < L := by positivity
  have hAL : (A : ℝ) + 1 ≤ L := by
    have : A + 1 ≤ 2 ^ k := hAlt
    simp only [L]; exact_mod_cast this
  have hAL' : (A : ℝ) / L + 1 / L ≤ 1 := by
    rw [← add_div, div_le_one hL]; exact hAL
  have hA0 : 0 ≤ (A : ℝ) / L := by positivity
  -- Dirichlet at `y = 2^N √2`
  obtain ⟨j, d, hd0, hdL, happ⟩ :=
    Real.exists_int_int_abs_mul_sub_le ((2 : ℝ) ^ N * Real.sqrt 2) (n := 2 ^ k) (by positivity)
  set e : ℝ := (d : ℝ) * ((2 : ℝ) ^ N * Real.sqrt 2) - j with he
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have he0 : e ≠ 0 := by
    intro h
    apply hx
    refine ⟨(j : ℚ) / ((d : ℚ) * 2 ^ N), ?_⟩
    push_cast
    rw [div_eq_iff (by positivity)]
    linear_combination -h
  have hel : |e| < 1 / L := by
    have : (1 : ℝ) / (((2 ^ k : ℕ) : ℝ) + 1) < 1 / L := by
      push_cast; apply one_div_lt_one_div_of_lt hL; linarith
    linarith
  -- the `√2`-specific lower bound on the error
  have hdn : ((d.toNat : ℕ) : ℝ) = (d : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hd0.le
  have hdk : d.toNat ≤ 2 ^ k := by omega
  have hH : 0 < d.toNat := by omega
  have hdLR : (d : ℝ) ≤ L := by
    have : ((d.toNat : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hdk
    rw [hdn] at this; push_cast at this; exact this
  have helow : 1 / (4 * L * 2 ^ N) ≤ |e| := by
    have hlow := FurstenbergWord.sqrtTwo_error_lower (N := N) hH
    rw [hdn, show (d : ℝ) * 2 ^ N * Real.sqrt 2 = (d : ℝ) * ((2 : ℝ) ^ N * Real.sqrt 2) by ring]
      at hlow
    have hrl := round_le ((d : ℝ) * ((2 : ℝ) ^ N * Real.sqrt 2)) j
    have hmono : 1 / (4 * L * 2 ^ N) ≤ 1 / (4 * (d : ℝ) * 2 ^ N) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) < 2 ^ N := by positivity
      nlinarith
    simp only [e]
    linarith
  obtain ⟨s, hs1, hs2⟩ := scale_step e L hL (abs_pos.2 he0) hel
  have hsN : s ≤ N + 1 := by
    by_contra hcon
    have h1 : (2 : ℝ) ^ (N + 2) ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (N + 2) * (1 / (4 * L * 2 ^ N)) = 1 / L := by
      rw [pow_add]; field_simp; ring
    have h3 : (2 : ℝ) ^ (N + 2) * (1 / (4 * L * 2 ^ N)) ≤ 2 ^ s * |e| :=
      mul_le_mul h1 helow (by positivity) (by positivity)
    linarith
  set σ : ℝ := 2 ^ s * e with hσ
  have hσabs : |σ| = 2 ^ s * |e| := by
    simp only [σ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s)]
  have hσ0 : σ ≠ 0 := mul_ne_zero (pow_ne_zero s two_ne_zero) he0
  -- a multiple of `σ` lands in the cylinder modulo one
  obtain ⟨t, r, ht1, htL, hmem⟩ : ∃ t : ℕ, ∃ r : ℤ, 1 ≤ t ∧ t ≤ 2 * 2 ^ k ∧
      (t : ℝ) * σ - r ∈ Ico ((A : ℝ) / L) (((A : ℝ) + 1) / L) := by
    have hsplit : ((A : ℝ) + 1) / L = A / L + 1 / L := add_div _ _ _
    have h2L : ((2 * 2 ^ k : ℕ) : ℝ) = 2 * L := by push_cast; rfl
    rcases lt_or_gt_of_ne hσ0 with hneg | hpos
    · rw [abs_of_neg hneg] at hσabs
      obtain ⟨t, ht1, htc, hlo, hhi⟩ := window_step (1 - ((A : ℝ) + 1) / L) (-σ) L hL
        (by rw [hsplit]; linarith) (by linarith) (by linarith)
      refine ⟨t, -1, ht1, ?_, ?_⟩
      · have hc : 2 * L * (1 - ((A : ℝ) + 1) / L) + 1 = 2 * L - 2 * A - 1 := by
          field_simp; ring
        have : (t : ℝ) ≤ 2 * L := by
          rw [hc] at htc; have : (0 : ℝ) ≤ A := by positivity
          linarith
        rw [← h2L] at this; exact_mod_cast this
      · rw [hsplit] at hlo hhi ⊢
        push_cast
        constructor <;> nlinarith
    · rw [abs_of_pos hpos] at hσabs
      obtain ⟨t, ht1, htc, hlo, hhi⟩ := window_step ((A : ℝ) / L) σ L hL hA0
        (by linarith) (by linarith)
      refine ⟨t, 0, ht1, ?_, ?_⟩
      · have hc : 2 * L * ((A : ℝ) / L) + 1 = 2 * A + 1 := by field_simp
        have : (t : ℝ) ≤ 2 * L := by rw [hc] at htc; linarith
        rw [← h2L] at this; exact_mod_cast this
      · rw [hsplit]
        push_cast
        constructor <;> linarith
  -- odd part of `t d`
  have hn0 : t * d.toNat ≠ 0 := by
    apply Nat.mul_ne_zero (by omega); omega
  obtain ⟨v, o, hodd, hto⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hcast : (t : ℝ) * d = 2 ^ v * o := by
    have := congrArg (Nat.cast : ℕ → ℝ) hto
    push_cast at this; rwa [hdn] at this
  have h2 : t * d.toNat ≤ 2 * 2 ^ k * 2 ^ k := Nat.mul_le_mul htL hdk
  have h4 : 2 * 2 ^ k * 2 ^ k = 2 ^ (2 * k + 1) := by ring
  have hvk : v ≤ 2 * k + 1 := by
    have hv : 2 ^ v ≤ t * d.toNat := by
      rw [hto]; exact Nat.le_mul_of_pos_right _ hodd.pos
    have : 2 ^ v ≤ 2 ^ (2 * k + 1) := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  refine ⟨o, hodd, ?_, N + s + v, by omega, by omega, ?_⟩
  · have h1 : o ≤ t * d.toNat := by
      rw [hto]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have h3 : 2 * 2 ^ k * 2 ^ k = 2 * 4 ^ k := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
    omega
  · apply (occursAt_iff_orbit_mem 2 le_rfl _ W hW (N + s + v)).2
    simp only [orbit, Nat.cast_ofNat]
    rw [← hA, ← hk, ← hLdef]
    have hfr : Int.fract ((o : ℝ) * Real.sqrt 2 * 2 ^ (N + s + v)) = (t : ℝ) * σ - r := by
      rw [Int.fract_eq_iff]
      refine ⟨le_trans hA0 hmem.1, lt_of_lt_of_le hmem.2 (by rw [add_div]; linarith), ?_⟩
      refine ⟨t * 2 ^ s * j + r, ?_⟩
      push_cast
      simp only [σ, e, pow_add]
      linear_combination (Real.sqrt 2 * 2 ^ N * 2 ^ s) * hcast.symm
    rw [hfr]; exact hmem

/-- **All eight triples in one slope-two window**: one odd `o ≤ 2 · 4^10` and one start
`n ∈ [N, 2N + 22]` carry every three-bit word in `o √2` at an offset `i < 8` from `n`. -/
theorem sqrtTwo_all_triples_window (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o ≤ 2 * 4 ^ 10 ∧ ∃ n, N ≤ n ∧ n ≤ 2 * N + 22 ∧
      ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
        ∃ i < 8, OccursAt 2 ((o : ℝ) * Real.sqrt 2) T (n + i) := by
  obtain ⟨o, hodd, hoC, n, hn1, hn2, hocc⟩ :=
    sqrtTwo_dirichlet_window deBruijn3 (by decide) N
  have hlen : deBruijn3.length = 10 := rfl
  rw [hlen] at hoC hn2
  refine ⟨o, hodd, hoC, n, hn1, by omega, fun T hT hd => ?_⟩
  obtain ⟨i, hi, hf⟩ := deBruijn3_factor T hT hd
  rw [hlen] at hi
  exact ⟨i, by omega, occursAt_of_factor hocc hf⟩

/-- A linear binary de Bruijn word of order four: `0000100110101111000`. -/
def deBruijn4 : List ℕ := [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0]

/-- Every four-bit word is a factor of `deBruijn4` (a finite check). -/
theorem deBruijn4_factor : ∀ T : List ℕ, T.length = 4 → (∀ d ∈ T, d < 2) →
    ∃ i, i + 4 ≤ deBruijn4.length ∧ ∀ j (hj : j < T.length), deBruijn4[i + j]? = some T[j] := by
  intro T hT hd
  match T, hT with
  | [a, b, c, e], _ =>
    have ha : a < 2 := hd a (by simp)
    have hb : b < 2 := hd b (by simp)
    have hc : c < 2 := hd c (by simp)
    have he : e < 2 := hd e (by simp)
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases e <;>
      first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
      | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩
      | exact ⟨9, by decide⟩ | exact ⟨10, by decide⟩ | exact ⟨11, by decide⟩
      | exact ⟨12, by decide⟩ | exact ⟨13, by decide⟩ | exact ⟨14, by decide⟩
      | exact ⟨15, by decide⟩

/-- **All sixteen four-bit words in one slope-two window**: one odd `o ≤ 2 · 4^19` and one start
`n ∈ [N, 2N + 40]` carry every four-bit word in `o √2` at an offset `i < 16` from `n`. -/
theorem sqrtTwo_all_quads_window (N : ℕ) :
    ∃ o : ℕ, Odd o ∧ o ≤ 2 * 4 ^ 19 ∧ ∃ n, N ≤ n ∧ n ≤ 2 * N + 40 ∧
      ∀ T : List ℕ, T.length = 4 → (∀ d ∈ T, d < 2) →
        ∃ i < 16, OccursAt 2 ((o : ℝ) * Real.sqrt 2) T (n + i) := by
  obtain ⟨o, hodd, hoC, n, hn1, hn2, hocc⟩ :=
    sqrtTwo_dirichlet_window deBruijn4 (by decide) N
  have hlen : deBruijn4.length = 19 := rfl
  rw [hlen] at hoC hn2
  refine ⟨o, hodd, hoC, n, hn1, by omega, fun T hT hd => ?_⟩
  obtain ⟨i, hi, hf⟩ := deBruijn4_factor T hT hd
  rw [hlen] at hi
  exact ⟨i, by omega, occursAt_of_factor hocc hf⟩

end NormalNumbers.SqrtTwoRoutes.DirichletWindow
