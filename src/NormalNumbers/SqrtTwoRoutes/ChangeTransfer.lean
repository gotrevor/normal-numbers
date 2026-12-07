/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.LinearCapWindow
import NormalNumbers.SqrtTwoRoutes.EightBridge

/-!
# Digit changes of `H x` transfer to counts of a full word in odd multiples of `x` 🔁

Fix a binary word `W` of length `k`, `L = 2^k`, `H = L!`
(`cH k`), the odd menu `o < 3L` (`menu k`) and the delay `C = 4H + 2k + 1` (`cC k`).

* `quarter_of_change`: if the binary digits of `z` at `n` and `n + 1` differ, then
  `fract (2^n z) ∈ [1/4, 3/4)`, so `|2^n z - P| ≥ 1/4` for every integer `P`.
* **`hit_of_change`**: for irrational `x`, a digit change of `H x` at `n` gives an odd `o < 3L` and
  a position `p ∈ [n, n + C]` with `W` at `p` in `o x`.  Proof: `LinearCapWindow.reduced_approx`
  at `y = 2^n x` gives `D ≤ L`, `e = D y - j`, `0 < |e| < 1/L`.  Since `D ∣ H`,
  `H y - (H/D) j = (H/D) e`, so `|e| ≥ 1/(4H)` by the quarter bound.  `reduced_hit` gives `s` with
  `2^s |e| < 1/L` (hence `2^s < 4H`, `s < 4H`) and `o`, `w ≤ 2k + 1` with `W` in `o x` at
  `n + s + w`.
* **`changes_le_occ`** (unconditional, every irrational `x`, every `T`):
  `changeCount (H x) T ≤ (C + 1) · Σ_{o ∈ menu} occCount (o x) W (T + C)`.  Double counting: each
  change picks a hit `(o, p)` with `p - C ≤ n ≤ p`, so a hit is picked at most `C + 1` times.
* `fixed_multiplier`: any eventual lower bound `g T ≤ changeCount (H x) T` passes to ONE fixed odd
  `o` along an unbounded set of `T`, with the factor `(C + 1) · |menu|`.

Application to `√2`, with the literature input as a named hypothesis.

* **`BugeaudEvertseChanges`**: for real irrational algebraic `ξ ∈ (0, 1)` there are `c > 0` and
  `n₀` with `c (log n)^(3/2) / √(log log n) ≤ changeCount ξ n` for all `n ≥ n₀`.  Source:
  Y. Bugeaud, J.-H. Evertse, *On two notions of complexity of algebraic numbers*, Acta Arith. 133
  (2008), 221-250, arXiv:0709.1560, Theorem 3.1: `nbdc(n, ξ, b) ≥ c₁ (log n)^(3/2) /
  ((log log n)^(1/2) (log 6d)^(1/2))` for every `n ≥ c₂(ξ, b)`, `ξ` real irrational algebraic of
  degree `d`, `0 < ξ < 1`, with `nbdc(n, ξ, b) = #{1 ≤ k ≤ n : a_k ≠ a_(k+1)}`, `ξ = Σ a_j b^(-j)`.
  Transcription: base `b = 2`; `dg ξ i = a_(i+1)` (`digitOf b x i = ⌊x b^(i+1)⌋ mod b`), so
  `changeCount ξ n = nbdc(n, ξ, 2)` exactly; the factor `c₁ (log 6d)^(-1/2)` is absorbed into a
  constant `c` depending on `ξ`, a weakening.  The statement was read from the arXiv HTML
  rendering (v1); the journal text was not checked.  `be_needs_irrational`: dropping irrationality
  makes the Prop false (`ξ = 1/2`), so the guard is load-bearing.
* **`sqrtTwo_word_count`** (under `BugeaudEvertseChanges`): for every binary word `W` there are
  `c > 0` and one fixed odd `o < 3 · 2^|W|` with
  `c (log T)^(3/2) / √(log log T) ≤ occCount (o √2) W (T + C)` for arbitrarily large `T`.  The
  winning `o` is not identified, and the bound holds along an unbounded set of `T`, not for all.
  The input is `ξ = fract (H √2)`, of degree `2`.

Scope.  The new formal content is the unconditional inequality `changes_le_occ`; it never uses
a positive density of changes.  The order `(log T)^(3/2)` is far below the `√N` order of the
sibling count for `11` in `√2` or `3√2` (`PairSqrtCount`), but
it holds for every word, with the linear menu `3 · 2^|W|`.  No literature novelty is claimed.
-/

namespace NormalNumbers.SqrtTwoRoutes.ChangeTransfer

open NormalNumbers TriplePin TwoFrequency EightBridge LinearCapWindow WindowedBlock
open scoped Classical

/-! ## Definitions -/

/-- `H = (2^k)!`: divisible by every `D ≤ 2^k`. -/
def cH (k : ℕ) : ℕ := (2 ^ k).factorial

/-- The delay `C = 4H + 2k + 1`. -/
def cC (k : ℕ) : ℕ := 4 * cH k + 2 * k + 1

/-- The odd menu `o < 3 · 2^k`. -/
def menu (k : ℕ) : Finset ℕ := (Finset.range (3 * 2 ^ k)).filter Odd

/-- Binary digit changes of `y` at the pairs `(n, n + 1)`, `n < T`. -/
noncomputable def changeCount (y : ℝ) (T : ℕ) : ℕ :=
  ((Finset.range T).filter fun n => dg y n ≠ dg y (n + 1)).card

/-- Starts `n < T` of the word `W` in the binary expansion of `y`. -/
noncomputable def occCount (y : ℝ) (W : List ℕ) (T : ℕ) : ℕ :=
  ((Finset.range T).filter fun n => OccursAt 2 y W n).card

lemma cH_pos (k : ℕ) : 0 < cH k := Nat.factorial_pos _

lemma one_mem_menu (k : ℕ) : 1 ∈ menu k := by
  simp only [menu, Finset.mem_filter, Finset.mem_range]
  exact ⟨by have : 0 < 2 ^ k := by positivity
            omega, odd_one⟩

/-! ## One change gives one hit with bounded delay -/

/-- A digit change at `n` keeps `2^n z` at least `1/4` from every integer. -/
theorem quarter_of_change {z : ℝ} {n : ℕ} (h : dg z n ≠ dg z (n + 1)) (P : ℤ) :
    1 / 4 ≤ |(2 : ℝ) ^ n * z - P| := by
  have hf := floor_pow_orb z n 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hf
  have d0 := dg_le z n
  have d1 := dg_le z (n + 1)
  have hv : ⌊(2 : ℝ) ^ 2 * orb z n⌋ = 1 ∨ ⌊(2 : ℝ) ^ 2 * orb z n⌋ = 2 := by
    rw [hf]; norm_num
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 d0 with a | a <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 d1 with b | b <;> simp_all
  have hlo : 1 / 4 ≤ orb z n ∧ orb z n < 3 / 4 := by
    rcases hv with hv | hv <;> rw [Int.floor_eq_iff] at hv <;> push_cast at hv <;>
      constructor <;> linarith [hv.1, hv.2]
  have e : (2 : ℝ) ^ n * z = ⌊(2 : ℝ) ^ n * z⌋ + orb z n := by
    unfold orb; rw [Int.floor_add_fract]
  rw [e]
  set m := ⌊(2 : ℝ) ^ n * z⌋
  rcases le_or_gt P m with hP | hP
  · have : (P : ℝ) ≤ m := by exact_mod_cast hP
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (m : ℝ) + 1 ≤ P := by exact_mod_cast hP
    rw [abs_of_neg (by linarith)]; linarith

/-- **One change, one hit.**  For irrational `x`, a binary digit change of `H x` at `n` gives an
odd `o < 3 · 2^|W|` and a start `p ∈ [n, n + C]` of `W` in `o x`. -/
theorem hit_of_change (W : List ℕ) (hW : ∀ d ∈ W, d < 2) {x : ℝ} (hx : Irrational x) {n : ℕ}
    (hn : dg ((cH W.length : ℝ) * x) n ≠ dg ((cH W.length : ℝ) * x) (n + 1)) :
    ∃ o ∈ menu W.length, ∃ p, n ≤ p ∧ p ≤ n + cC W.length ∧ OccursAt 2 ((o : ℝ) * x) W p := by
  set k := W.length
  have hy : Irrational ((2 : ℝ) ^ n * x) := by
    have := hx.natCast_mul (m := 2 ^ n) (by positivity)
    push_cast at this; exact this
  obtain ⟨D, j, hD0, hDL, hcop, he0, hel⟩ := reduced_approx hy k
  obtain ⟨s, hs, o, w, hodd, ho, hw, hocc⟩ :=
    reduced_hit modularWalk W hW x n D j hD0 hDL hcop he0 hel
  set e := (D : ℝ) * (2 ^ n * x) - j
  -- `D ∣ H`
  obtain ⟨Q, hQ⟩ : D ∣ cH k := Nat.dvd_factorial hD0 hDL
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · have := cH_pos k; rw [hQ, h, mul_zero] at this; omega
    · exact h
  have hQH : (Q : ℝ) ≤ cH k := by
    have : Q ≤ cH k := by rw [hQ]; exact Nat.le_mul_of_pos_left Q hD0
    exact_mod_cast this
  -- `|e| ≥ 1/(4H)`
  have hq := quarter_of_change hn ((Q : ℤ) * j)
  have hid : (2 : ℝ) ^ n * ((cH k : ℝ) * x) - (((Q : ℤ) * j : ℤ) : ℝ) = Q * e := by
    rw [hQ]; push_cast; simp only [e]; ring
  rw [hid, abs_mul, abs_of_pos (by exact_mod_cast hQ0 : (0 : ℝ) < Q)] at hq
  have hHe : 1 / 4 ≤ (cH k : ℝ) * |e| := le_trans hq (mul_le_mul_of_nonneg_right hQH (abs_nonneg _))
  -- `2^s < 4H`, so `s < 4H`
  have hL1 : (1 : ℝ) / 2 ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h2s : (2 : ℝ) ^ s < 4 * cH k := by
    have hH0 : (0 : ℝ) < cH k := by exact_mod_cast cH_pos k
    have h1 : (2 : ℝ) ^ s * (1 / 4) ≤ 2 ^ s * ((cH k : ℝ) * |e|) :=
      mul_le_mul_of_nonneg_left hHe (by positivity)
    have h2 : (2 : ℝ) ^ s * ((cH k : ℝ) * |e|) = cH k * (2 ^ s * |e|) := by ring
    have h3 : (cH k : ℝ) * (2 ^ s * |e|) < cH k * 1 :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hs hL1) hH0
    nlinarith
  have hsn : s < 4 * cH k := by
    have : 2 ^ s < 4 * cH k := by exact_mod_cast h2s
    exact lt_trans Nat.lt_two_pow_self this
  refine ⟨o, ?_, n + s + w, by omega, ?_, hocc⟩
  · simp only [menu, Finset.mem_filter, Finset.mem_range]; exact ⟨ho, hodd⟩
  · simp only [cC]; omega

/-! ## The count transfer -/

theorem card_pairs (x : ℝ) (W : List ℕ) (M : Finset ℕ) (T : ℕ) :
    ((M ×ˢ Finset.range T).filter fun q : ℕ × ℕ => OccursAt 2 ((q.1 : ℝ) * x) W q.2).card =
      ∑ o ∈ M, occCount ((o : ℝ) * x) W T := by
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro o _
  rw [occCount, Finset.card_filter]

/-- **Generic count transfer.**  If every `n` with `P n` has a start of `W` in some `o x`,
`o ∈ menu`, within delay `C`, then `#{n < T : P n} ≤ (C + 1) · Σ_{o ∈ menu} occCount (o x) W (T + C)`. -/
theorem count_transfer (W : List ℕ) (x : ℝ) (P : ℕ → Prop) [DecidablePred P]
    (hit : ∀ n, P n → ∃ o ∈ menu W.length, ∃ p, n ≤ p ∧ p ≤ n + cC W.length ∧
      OccursAt 2 ((o : ℝ) * x) W p) (T : ℕ) :
    ((Finset.range T).filter P).card ≤
      (cC W.length + 1) * ∑ o ∈ menu W.length, occCount ((o : ℝ) * x) W (T + cC W.length) := by
  set k := W.length
  set C := cC k
  have hex : ∀ n, P n → ∃ q : ℕ × ℕ,
      q.1 ∈ menu k ∧ n ≤ q.2 ∧ q.2 ≤ n + C ∧ OccursAt 2 ((q.1 : ℝ) * x) W q.2 := by
    intro n hn
    obtain ⟨o, ho, p, h1, h2, h3⟩ := hit n hn
    exact ⟨(o, p), ho, h1, h2, h3⟩
  choose! f hf using hex
  set S := (Finset.range T).filter P
  have hfib : ∀ b ∈ S.image f, (S.filter fun a => f a = b).card ≤ C + 1 := by
    intro b _
    have hsub : S.filter (fun a => f a = b) ⊆ Finset.Icc (b.2 - C) b.2 := by
      intro a ha
      simp only [Finset.mem_filter, S, Finset.mem_range] at ha
      obtain ⟨⟨-, hch⟩, hfa⟩ := ha
      obtain ⟨-, h1, h2, -⟩ := hf a hch
      rw [hfa] at h1 h2
      simp only [Finset.mem_Icc]; omega
    calc (S.filter fun a => f a = b).card ≤ (Finset.Icc (b.2 - C) b.2).card :=
          Finset.card_le_card hsub
      _ = b.2 + 1 - (b.2 - C) := Nat.card_Icc _ _
      _ ≤ C + 1 := by omega
  have hmain := Finset.card_le_mul_card_image S (C + 1) hfib
  have himg : S.image f ⊆ (menu k ×ˢ Finset.range (T + C)).filter
      fun q : ℕ × ℕ => OccursAt 2 ((q.1 : ℝ) * x) W q.2 := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
    simp only [Finset.mem_filter, S, Finset.mem_range] at ha
    obtain ⟨h0, h1, h2, h3⟩ := hf a ha.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h0, by omega⟩, h3⟩
  have hcard := Finset.card_le_card himg
  rw [card_pairs] at hcard
  calc S.card ≤ (C + 1) * (S.image f).card := hmain
    _ ≤ (C + 1) * ∑ o ∈ menu k, occCount ((o : ℝ) * x) W (T + C) :=
        Nat.mul_le_mul_left _ hcard

/-- **The transfer inequality** (unconditional): for irrational `x` and every `T`,
`changeCount (H x) T ≤ (C + 1) · Σ_{o ∈ menu} occCount (o x) W (T + C)`. -/
theorem changes_le_occ (W : List ℕ) (hW : ∀ d ∈ W, d < 2) {x : ℝ} (hx : Irrational x) (T : ℕ) :
    changeCount ((cH W.length : ℝ) * x) T ≤
      (cC W.length + 1) * ∑ o ∈ menu W.length, occCount ((o : ℝ) * x) W (T + cC W.length) :=
  count_transfer W x _ (fun _ hn => hit_of_change W hW hx hn) T

/-- **Generic fixed multiplier.**  Any count `F` bounded by the transfer sum passes an eventual
lower bound `g ≤ F` to ONE fixed odd `o`, along an unbounded set of `T`, with the factor
`(C + 1) · |menu|`. -/
theorem fixed_of_transfer (W : List ℕ) (x : ℝ) (F : ℕ → ℕ)
    (hF : ∀ T, F T ≤ (cC W.length + 1) *
      ∑ o ∈ menu W.length, occCount ((o : ℝ) * x) W (T + cC W.length))
    {g : ℕ → ℝ} (hg : ∃ n₀, ∀ T ≥ n₀, g T ≤ F T) :
    ∃ o ∈ menu W.length, ∀ T₀, ∃ T ≥ T₀,
      g T ≤ ((cC W.length + 1) * (menu W.length).card : ℕ) *
        (occCount ((o : ℝ) * x) W (T + cC W.length) : ℝ) := by
  set k := W.length
  set C := cC k
  set M := menu k
  obtain ⟨n₀, hn₀⟩ := hg
  by_contra hno
  push Not at hno
  choose! T₀ hT₀ using hno
  set T := n₀ + ∑ o ∈ M, T₀ o
  have hT : ∀ o ∈ M, T₀ o ≤ T := fun o ho => by
    have := Finset.single_le_sum (f := T₀) (fun _ _ => Nat.zero_le _) ho
    omega
  have hlt : ∀ o ∈ M, ((C + 1) * M.card : ℕ) * (occCount ((o : ℝ) * x) W (T + C) : ℝ) < g T :=
    fun o ho => hT₀ o ho T (hT o ho)
  have hM : 0 < M.card := Finset.card_pos.2 ⟨1, one_mem_menu k⟩
  have hsum := Finset.sum_lt_sum_of_nonempty ⟨1, one_mem_menu k⟩ hlt
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have htr : (F T : ℝ) ≤
      ((C + 1 : ℕ) : ℝ) * ∑ o ∈ M, (occCount ((o : ℝ) * x) W (T + C) : ℝ) := by
    have := hF T
    exact_mod_cast this
  have hgT := hn₀ T (by omega)
  have hMr : (0 : ℝ) < M.card := by exact_mod_cast hM
  push_cast at hsum htr
  nlinarith

/-- **One fixed multiplier inherits any eventual lower bound on the changes**, along an unbounded
set of `T`, with the factor `(C + 1) · |menu|`. -/
theorem fixed_multiplier (W : List ℕ) (hW : ∀ d ∈ W, d < 2) {x : ℝ} (hx : Irrational x)
    {g : ℕ → ℝ} (hg : ∃ n₀, ∀ T ≥ n₀, g T ≤ changeCount ((cH W.length : ℝ) * x) T) :
    ∃ o ∈ menu W.length, ∀ T₀, ∃ T ≥ T₀,
      g T ≤ ((cC W.length + 1) * (menu W.length).card : ℕ) *
        (occCount ((o : ℝ) * x) W (T + cC W.length) : ℝ) :=
  fixed_of_transfer W x _ (changes_le_occ W hW hx) hg

/-! ## The literature input and its guard -/

/-- **Bugeaud-Evertse, digit changes of algebraic numbers** (Acta Arith. 133 (2008), 221-250,
arXiv:0709.1560, Theorem 3.1, base `2`, the factor `c₁ (log 6d)^(-1/2)` absorbed into `c`): for
real irrational algebraic `ξ ∈ (0, 1)`, eventually `c (log n)^(3/2) / √(log log n) ≤ nbdc(n, ξ, 2)`,
where `nbdc(n, ξ, 2) = #{1 ≤ k ≤ n : a_k ≠ a_(k+1)} = changeCount ξ n`. -/
def BugeaudEvertseChanges : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ < 1 → Irrational ξ → IsAlgebraic ℚ ξ →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * Real.log n ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log (Real.log n)) ≤ changeCount ξ n

lemma dg_half (i : ℕ) : dg (1 / 2 : ℝ) (i + 1) = 0 := by
  unfold dg digitOf
  rw [Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩]
  have : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) ^ (i + 1 + 1) = ((2 ^ (i + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [this, Int.floor_intCast, Int.toNat_natCast, pow_succ, Nat.mul_mod_left]

lemma changeCount_half_le (n : ℕ) : changeCount (1 / 2 : ℝ) n ≤ 1 := by
  unfold changeCount
  calc _ ≤ ({0} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter] at hi
        rcases i with _ | i
        · simp
        · exact absurd (by rw [dg_half, dg_half]) hi.2
    _ = 1 := rfl

/-- `t ≤ t^(3/2) / √(log t)` for `t > 1`. -/
lemma le_bound {t : ℝ} (ht : 1 < t) : t ≤ t ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log t) := by
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < Real.log t := Real.log_pos ht
  have hlt : Real.log t ≤ t := by have := Real.log_le_sub_one_of_pos ht0; linarith
  have hs0 : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.2 hl0
  have hst : Real.sqrt (Real.log t) ≤ Real.sqrt t := Real.sqrt_le_sqrt hlt
  have e : t ^ ((3 : ℝ) / 2) = t * Real.sqrt t := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [e, le_div_iff₀ hs0]
  exact mul_le_mul_of_nonneg_left hst ht0.le

/-- **Guard check**: without irrationality the Prop is false (`ξ = 1/2` has at most one change). -/
theorem be_needs_irrational : ¬ ∀ ξ : ℝ, 0 < ξ → ξ < 1 → IsAlgebraic ℚ ξ →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * Real.log n ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log (Real.log n)) ≤ changeCount ξ n := by
  intro h
  have halg : IsAlgebraic ℚ (1 / 2 : ℝ) := by
    have := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 / 2 : ℚ)
    simpa using this
  obtain ⟨c, hc, n₀, H⟩ := h (1 / 2) (by norm_num) (by norm_num) halg
  set n := n₀ + ⌈Real.exp (2 / c + 2)⌉₊
  have hn := H n (by omega)
  have hnR : Real.exp (2 / c + 2) ≤ n := by
    have := Nat.le_ceil (Real.exp (2 / c + 2))
    have : (⌈Real.exp (2 / c + 2)⌉₊ : ℝ) ≤ n := by simp only [n]; push_cast; linarith
    linarith
  have hlog : 2 / c + 2 ≤ Real.log n := by
    have hp : 0 < Real.exp (2 / c + 2) := Real.exp_pos _
    rw [← Real.log_exp (2 / c + 2)]
    exact Real.log_le_log hp hnR
  have hc2 : 0 < 2 / c := by positivity
  have h1 : 1 < Real.log n := by linarith
  have hb := le_bound h1
  have hc1 := changeCount_half_le n
  have hcR : (changeCount (1 / 2 : ℝ) n : ℝ) ≤ 1 := by exact_mod_cast hc1
  have key : c * Real.log n ≤ c * Real.log n ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log (Real.log n)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hb hc.le
  have : c * (2 / c + 2) ≤ c * Real.log n := mul_le_mul_of_nonneg_left hlog hc.le
  have e2 : c * (2 / c + 2) = 2 + 2 * c := by field_simp
  linarith

/-! ## `√2` -/

lemma isAlgebraic_sqrt_two : IsAlgebraic ℚ (Real.sqrt 2) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, fun h => ?_, ?_⟩
  · have e : (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    rw [h] at e; simp at e
  · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
    rw [Real.sq_sqrt (by norm_num)]; norm_num

lemma changeCount_fract (z : ℝ) (T : ℕ) : changeCount (Int.fract z) T = changeCount z T := by
  unfold changeCount dg; simp only [Int.fract_fract]

/-- **A full word in one fixed odd multiple of `√2`, at `(log T)^(3/2)` order** (under the
literature input): for every binary word `W` there are `c > 0` and one odd `o < 3 · 2^|W|` such
that `c (log T)^(3/2) / √(log log T) ≤ occCount (o √2) W (T + C)` for arbitrarily large `T`. -/
theorem sqrtTwo_word_count (hBE : BugeaudEvertseChanges) (W : List ℕ) (hW : ∀ d ∈ W, d < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ o ∈ menu W.length, ∀ T₀ : ℕ, ∃ T ≥ T₀,
      c * Real.log (T : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log (Real.log (T : ℝ))) ≤
        occCount ((o : ℝ) * Real.sqrt 2) W (T + cC W.length) := by
  set k := W.length
  set z := (cH k : ℝ) * Real.sqrt 2
  have hz : Irrational z := irrational_sqrt_two.natCast_mul (by have := cH_pos k; omega)
  have hξ : Irrational (Int.fract z) := by
    rw [Int.fract]; exact hz.sub_intCast _
  have hξ0 : 0 < Int.fract z := by
    rcases (Int.fract_nonneg z).lt_or_eq with h | h
    · exact h
    · exfalso; apply hξ; exact ⟨0, by rw [← h]; simp⟩
  have halg : IsAlgebraic ℚ (Int.fract z) := by
    rw [Int.fract]
    exact ((isAlgebraic_natCast (cH k)).mul isAlgebraic_sqrt_two).sub (isAlgebraic_intCast _)
  obtain ⟨c, hc, n₀, H⟩ := hBE _ hξ0 (Int.fract_lt_one z) hξ halg
  set K : ℝ := (((cC k + 1) * (menu k).card : ℕ) : ℝ)
  have hK : 0 < K := by
    have : 0 < (menu k).card := Finset.card_pos.2 ⟨1, one_mem_menu k⟩
    simp only [K]; positivity
  obtain ⟨o, ho, hfreq⟩ := fixed_multiplier W hW (x := Real.sqrt 2) irrational_sqrt_two
    (g := fun T => c * Real.log T ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log (Real.log T)))
    ⟨n₀, fun T hT => by rw [← changeCount_fract]; exact H T hT⟩
  refine ⟨c / K, div_pos hc hK, o, ho, fun T₀ => ?_⟩
  obtain ⟨T, hT, hg⟩ := hfreq T₀
  refine ⟨T, hT, ?_⟩
  rw [div_mul_eq_mul_div, div_div, mul_comm K, ← div_div, div_le_iff₀ hK]
  simpa [K, mul_comm] using hg

end NormalNumbers.SqrtTwoRoutes.ChangeTransfer
