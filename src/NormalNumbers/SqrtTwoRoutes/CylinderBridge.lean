/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.Converse700

/-!
# Cylinder bridge: a long cell path reading the digits of an irrational `x` starts at its cell

The design for the language-first route to the 18
finite-type converses.  No per-mask rational or ghost exception is needed for irrational `x`.

* `phase_expand`: `fract (2^n x) = Σ_{i<K} d_i / 2^(i+1) + fract (2^(n+K) x) / 2^K`, with
  `d_i = cell x (n + i) / 60` the binary digits.
* `path_bounds`: for any cell path `c₀ → … → c_K` (`c_(i+1) = 2 c_i + b_i mod 120`), the point
  `Y = Σ_{i<K} (c_i / 60) / 2^(i+1) + (c_K + 1/2) / (120 · 2^K)` has `c₀ ≤ 120 Y < c₀ + 1`
  (`Y` is the back-propagated point of the path's last half-cell).
* **`path_cell`** (irrational `x`): for each `n` there is `K` such that every cell path of length
  `K` whose digits are those of `x` at `n, …, n + K - 1` starts at `cell x n`.  The two expansions
  share their first `K` digits, so `|fract (2^n x) - Y| < 2^-K`, and the irrational phase sits
  strictly inside its cell.
* **`cell_mem_of_readable`** (irrational `x`): if the digit word of `x` at `n` of every length is
  readable inside `C` (`ForbiddenEscape.readable`), then `cell x n ∈ C`.
* Control: `path_cell_needs_irrational` (`x = 1/3`: the all-ones ghost path `39, 79, 39, …` reads
  exactly the digits `0, 1, 0, 1, …` of `1/3` at every length, yet starts at `39 ≠ 40 = cell`; the
  phase `1/3 = 40/120` sits on a cell endpoint).

**Weight.**  Generic plumbing for the irrational converse: it turns a language statement
("every word of the tail is readable in `C`") into an orbit statement ("the tail stays in `C`").
Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.CylinderBridge

open NormalNumbers TriplePin DepthOneKeys ForbiddenEscape

theorem fract_succ (x : ℝ) (m : ℕ) :
    Int.fract (2 ^ (m + 1) * x) = 2 * Int.fract (2 ^ m * x) - (cell x m / 60 : ℕ) := by
  have h1 := PairSqrtCount.dg_eq_floor x m
  rw [DepthOneKeys.dg_cell] at h1
  have hy : Int.fract (2 ^ (m + 1) * x) = Int.fract (2 * Int.fract (2 ^ m * x)) := by
    rw [MenuCoverEleven.fract_two_mul_fract, show (2 : ℝ) ^ (m + 1) * x = 2 * (2 ^ m * x) by ring]
  rw [hy, Int.fract]
  have : ((⌊2 * Int.fract (2 ^ m * x)⌋ : ℤ) : ℝ) = ((cell x m / 60 : ℕ) : ℝ) := by
    rw [← h1]; push_cast; rfl
  rw [this]

/-- **Binary expansion of the phase.** -/
theorem phase_expand (x : ℝ) (n K : ℕ) :
    Int.fract (2 ^ n * x) = ∑ i ∈ Finset.range K, ((cell x (n + i) / 60 : ℕ) : ℝ) / 2 ^ (i + 1) +
      Int.fract (2 ^ (n + K) * x) / 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, Finset.sum_range_succ, show n + (K + 1) = n + K + 1 by ring, fract_succ, pow_succ]
    field_simp
    ring

/-- The back-propagated point of a cell path. -/
noncomputable def Y (c : ℕ → ℕ) (K : ℕ) : ℝ :=
  ∑ i ∈ Finset.range K, ((c i / 60 : ℕ) : ℝ) / 2 ^ (i + 1) + ((c K : ℝ) + 1 / 2) / 120 / 2 ^ K

/-- A cell path of length `K` from `c 0`. -/
def IsPath (c : ℕ → ℕ) (K : ℕ) : Prop :=
  c 0 < 120 ∧ ∀ i < K, ∃ b < 2, c (i + 1) = (2 * c i + b) % 120

theorem Y_succ (c : ℕ → ℕ) (K : ℕ) :
    Y c (K + 1) = ((c 0 / 60 : ℕ) : ℝ) / 2 + Y (fun i => c (i + 1)) K / 2 := by
  simp only [Y]
  rw [Finset.sum_range_succ', pow_succ]
  have hs : ∑ i ∈ Finset.range K, ((c (i + 1) / 60 : ℕ) : ℝ) / 2 ^ (i + 1 + 1) =
      (∑ i ∈ Finset.range K, ((c (i + 1) / 60 : ℕ) : ℝ) / 2 ^ (i + 1)) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
  rw [hs]
  ring

/-- **The path's point lies in its first cell.** -/
theorem path_bounds : ∀ (K : ℕ) (c : ℕ → ℕ), IsPath c K →
    (c 0 : ℝ) ≤ 120 * Y c K ∧ 120 * Y c K < c 0 + 1
  | 0, c, _ => by
    simp only [Y, Finset.range_zero, Finset.sum_empty, pow_zero]; constructor <;> linarith
  | K + 1, c, ⟨h0, hs⟩ => by
    obtain ⟨b, hb, e⟩ := hs 0 (by omega)
    have hc1 : c 1 < 120 := by rw [e]; exact Nat.mod_lt _ (by norm_num)
    have ih := path_bounds K (fun i => c (i + 1)) ⟨hc1, fun i hi => by
      obtain ⟨b', hb', e'⟩ := hs (i + 1) (by omega)
      exact ⟨b', hb', e'⟩⟩
    rw [Y_succ]
    have hrel : 2 * c 0 + b = 120 * (c 0 / 60) + c 1 := by rw [e]; omega
    have hrelR : (2 : ℝ) * c 0 + b = 120 * ((c 0 / 60 : ℕ) : ℝ) + c 1 := by exact_mod_cast hrel
    have hbR : (b : ℝ) < 2 := by exact_mod_cast hb
    have hb0 : (0 : ℝ) ≤ b := by positivity
    have hb1 : (b : ℝ) ≤ 1 := by
      have : b ≤ 1 := by omega
      exact_mod_cast this
    constructor <;> nlinarith [ih.1, ih.2]

/-- **A long path reading the digits of an irrational `x` at `n` starts at `cell x n`.** -/
theorem path_cell {x : ℝ} (hx : Irrational x) (n : ℕ) : ∃ K, ∀ c : ℕ → ℕ, IsPath c K →
    (∀ i < K, c i / 60 = cell x (n + i) / 60) → c 0 = cell x n := by
  set p := Int.fract (2 ^ n * x) with hp
  set C0 := cell x n
  obtain ⟨a1, a2, a3⟩ := cell_bounds x n
  have hirr : Irrational p := by
    have h2 : Irrational (((2 ^ n : ℚ) : ℝ) * x) := hx.ratCast_mul (by positivity)
    push_cast at h2
    exact h2.sub_intCast _
  have hlo : (C0 : ℝ) < 120 * p := by
    rcases lt_or_eq_of_le a1 with h | h
    · exact h
    · exfalso; apply hirr.ne_rat (C0 / 120 : ℚ); push_cast; rw [h]; ring
  set μ := min (120 * p - C0) (C0 + 1 - 120 * p) with hμ
  have hμpos : 0 < μ := lt_min (by linarith) (by linarith)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (120 / μ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨K, fun c hc hd => ?_⟩
  have hb := path_bounds K c hc
  have hcK : c K < 120 := by
    rcases Nat.eq_zero_or_pos K with rfl | hK0
    · exact hc.1
    · obtain ⟨b, -, e⟩ := hc.2 (K - 1) (by omega)
      rw [show K = K - 1 + 1 by omega, e]; exact Nat.mod_lt _ (by norm_num)
  have hexp := phase_expand x n K
  have hsum : ∑ i ∈ Finset.range K, ((c i / 60 : ℕ) : ℝ) / 2 ^ (i + 1) =
      ∑ i ∈ Finset.range K, ((cell x (n + i) / 60 : ℕ) : ℝ) / 2 ^ (i + 1) :=
    Finset.sum_congr rfl fun i hi => by rw [hd i (Finset.mem_range.1 hi)]
  have hdiff : 120 * p - 120 * Y c K =
      120 * (Int.fract (2 ^ (n + K) * x) - ((c K : ℝ) + 1 / 2) / 120) / 2 ^ K := by
    rw [hp, hexp]; simp only [Y]; rw [hsum]; ring
  have hpK0 := Int.fract_nonneg (2 ^ (n + K) * x)
  have hpK1 := Int.fract_lt_one (2 ^ (n + K) * x)
  have hcKR : (c K : ℝ) + 1 / 2 < 120 := by
    have : (c K : ℝ) ≤ 119 := by exact_mod_cast (show c K ≤ 119 by omega)
    linarith
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have habs : |120 * p - 120 * Y c K| < μ := by
    rw [hdiff, abs_div, abs_of_pos h2K, div_lt_iff₀ h2K]
    have hin : |Int.fract (2 ^ (n + K) * x) - ((c K : ℝ) + 1 / 2) / 120| < 1 := by
      rw [abs_lt]; constructor
      · have : (0 : ℝ) ≤ ((c K : ℝ) + 1 / 2) / 120 := by positivity
        linarith
      · have : (0 : ℝ) < ((c K : ℝ) + 1 / 2) / 120 := by positivity
        linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
    rw [div_lt_iff₀ hμpos] at hK
    nlinarith [abs_nonneg (Int.fract (2 ^ (n + K) * x) - ((c K : ℝ) + 1 / 2) / 120)]
  rw [abs_lt] at habs
  have hm1 : μ ≤ 120 * p - C0 := min_le_left _ _
  have hm2 : μ ≤ C0 + 1 - 120 * p := min_le_right _ _
  have h1 : (C0 : ℝ) < c 0 + 1 := by linarith [hb.2]
  have h2 : (c 0 : ℝ) < C0 + 1 := by linarith [hb.1]
  have h1' : C0 < c 0 + 1 := by exact_mod_cast h1
  have h2' : c 0 < C0 + 1 := by exact_mod_cast h2
  omega

/-- Extract a path from `readFrom`. -/
theorem path_of_readFrom {C : ℕ} : ∀ (u : List ℕ) (c : ℕ), readFrom C c u = true →
    ∃ p : ℕ → ℕ, p 0 = c ∧ (∀ i < u.length, C.testBit (p i) = true ∧ p i / 60 = u.getD i 0) ∧
      ∀ i, i + 1 < u.length → ∃ b < 2, p (i + 1) = (2 * p i + b) % 120
  | [], c, _ => ⟨fun _ => c, rfl, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
  | d :: rest, c, h => by
    simp only [readFrom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hC, hd⟩, hr⟩ := h
    rcases rest with _ | ⟨e, rest'⟩
    · refine ⟨fun _ => c, rfl, fun i hi => ?_, fun i hi => by simp at hi⟩
      simp only [List.length_cons, List.length_nil, zero_add, Nat.lt_one_iff] at hi
      subst hi; exact ⟨hC, by simpa using hd⟩
    · have hr' : ∃ b < 2, readFrom C ((2 * c + b) % 120) (e :: rest') = true := by
        rcases hr with (h | h) | h
        · simp at h
        · exact ⟨0, by norm_num, by simpa using h⟩
        · exact ⟨1, by norm_num, h⟩
      obtain ⟨b, hb, hrb⟩ := hr'
      obtain ⟨q, hq0, hq, hqs⟩ := path_of_readFrom (e :: rest') _ hrb
      refine ⟨fun i => if i = 0 then c else q (i - 1), by simp, fun i hi => ?_, fun i hi => ?_⟩
      · rcases i with _ | i
        · exact ⟨hC, by simpa using hd⟩
        · simp only [List.length_cons] at hi
          have := hq i (by simp only [List.length_cons]; omega)
          simpa using this
      · rcases i with _ | i
        · exact ⟨b, hb, by simp [hq0]⟩
        · simp only [List.length_cons] at hi
          obtain ⟨b', hb', e'⟩ := hqs i (by simp only [List.length_cons]; omega)
          exact ⟨b', hb', by simpa using e'⟩

/-- The digit word of `x` at `n` of length `L`. -/
noncomputable def word (x : ℝ) (n L : ℕ) : List ℕ := (List.range L).map fun i => dg x (n + i)

/-- **Readable words of an irrational `x` force its cell into `C`.** -/
theorem cell_mem_of_readable {x : ℝ} (hx : Irrational x) {C n : ℕ}
    (h : ∀ L, readable C (word x n L) = true) : C.testBit (cell x n) = true := by
  obtain ⟨K, hK⟩ := path_cell hx n
  obtain ⟨c, -, hc⟩ := List.any_eq_true.1 (h (K + 1))
  obtain ⟨p, hp0, hpd, hps⟩ := path_of_readFrom _ c hc
  have hlen : (word x n (K + 1)).length = K + 1 := by simp [word]
  have hdig : ∀ i < K + 1, p i / 60 = cell x (n + i) / 60 := by
    intro i hi
    have := (hpd i (by rw [hlen]; exact hi)).2
    rw [this, word, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp [DepthOneKeys.dg_cell]
  have h0 : p 0 < 120 := by have := hdig 0 (by omega); have := (cell_bounds x (n + 0)).2.2; omega
  have hpath : IsPath p K := ⟨h0, fun i hi => hps i (by rw [hlen]; omega)⟩
  have heq := hK p hpath fun i hi => hdig i (by omega)
  have := (hpd 0 (by rw [hlen]; omega)).1
  rwa [heq] at this

/-- **The language-to-orbit converse** (irrational `x`): if every word of the tail from `N` is
readable inside `C`, the orbit stays in `C` from `N` on. -/
theorem trapped_of_readable {x : ℝ} (hx : Irrational x) {C N : ℕ}
    (h : ∀ n, N ≤ n → ∀ L, readable C (word x n L) = true) :
    ∀ n, N ≤ n → C.testBit (cell x n) = true := fun n hn => cell_mem_of_readable hx (h n hn)

/-- **Control**: `path_cell` fails at the rational `1/3`.  The ghost path `39, 79, 39, …` reads the
digits of `1/3` at every length but does not start at `cell (1/3) 0 = 40`. -/
theorem path_cell_needs_irrational : ¬ ∃ K, ∀ c : ℕ → ℕ, IsPath c K →
    (∀ i < K, c i / 60 = cell (1 / 3 : ℝ) (0 + i) / 60) → c 0 = cell (1 / 3 : ℝ) 0 := by
  rintro ⟨K, hK⟩
  have h := hK (fun i => if i % 2 = 0 then 39 else 79)
    ⟨by simp, fun i _ => ⟨1, by norm_num, by simp only []; split_ifs <;> omega⟩⟩
    (fun i _ => by rw [zero_add, Converse700.third_cell]; split_ifs <;> omega)
  rw [Converse700.third_cell] at h
  simp at h

end NormalNumbers.SqrtTwoRoutes.CylinderBridge
