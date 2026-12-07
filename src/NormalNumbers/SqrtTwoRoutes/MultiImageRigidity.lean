/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CofiniteLink

/-!
# Multi-image sibling rigidity for the word `11` itself (E7)

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E7).

E6 reached negative sibling dimension by shrinking the forbidden word set to `{11, 000}`, so its
conditional payoff was "`11` or `000`".  E7 keeps the actual word `11` and adds constraints
instead.  For `T = √2 − 1` three squared affine images are digit-linked to `T`:

* `T² = 1 − 2T`: digit `i` of `T²` is the complement of digit `i + 1` of `T`;
* `T² + 4T = 1 + 2T`: digit `i` is digit `i + 1` of `T`;
* `T² − 2T = 1 − 4T`: digit `i` is the complement of digit `i + 2` of `T`.

So if `T` eventually avoids `11`, then `T²` and `T² − 2T` eventually avoid `00` and `T² + 4T`
eventually avoids `11`.  For a general real `x` these are three independent constraints on the
single number `x²`.  The heuristic sibling dimension is `(k+1)·h − k` with `k = 3` and
`h = log₂ φ ≈ 0.694`, i.e. `4h − 3 ≈ −0.22`.

* `sqrtTwo_three_links` (kernel): the three links for `√2 − 1`.
* `MultiImageRigid` (open node): no real `x` eventually avoids `11` while `x²` and `x² − 2x`
  eventually avoid `00` and `x² + 4x` eventually avoids `11`.
* `sqrtTwo_eleven_of_multiImageRigid` (kernel): `MultiImageRigid` implies that binary `√2`
  contains `11` at arbitrarily late positions.  This is the full target, not E6's weaker
  disjunction.

Evidence (`experiments/multi_image_sibling.py`; pruning reads only digits determined by the
prefix interval, so counts are upper bounds and death is sound): with all three images from
`M0`, the tree dies for every `M0 ∈ {6, 8, 10, 12, 14}`, at depths `43, 69, 73, 108, 119`.
Controls: one image (`x²`, the E4 setting) grows `1.29` per bit (`2^(2h−1) = 1.31`); two
images (`x², x² + 4x`) grow `1.09` per bit (`2^(3h−2) = 1.06`).  Same crux as E6: the death
depth grows with `M0`, so no finite computation settles the open node.
-/

namespace NormalNumbers.SqrtTwoRoutes.MultiImageRigidity

open NormalNumbers IntermittentLink PlasticRigidity CofiniteLink

/-- `x` eventually avoids `11`. -/
def Avoids11 (x : ℝ) : Prop := ∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 x [1, 1] n

/-- `y` eventually avoids `00`. -/
def Avoids00 (y : ℝ) : Prop := ∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 y [0, 0] n

/-- **Open node (E7, believed true): three-image rigidity for the word `11`.** -/
def MultiImageRigid : Prop :=
  ∀ x : ℝ, Avoids11 x → Avoids00 (x ^ 2) → Avoids11 (x ^ 2 + 4 * x) →
    ¬ Avoids00 (x ^ 2 - 2 * x)

/-- A complemented digit link with shift `s` turns eventual `11`-avoidance into `00`-avoidance. -/
theorem avoids00_of_compl_link {T y : ℝ} {s : ℕ}
    (hl : ∀ i, digitOf 2 (Int.fract y) i = 1 - digitOf 2 (Int.fract T) (i + s))
    (hT : Avoids11 T) : Avoids00 y := by
  obtain ⟨M, hM⟩ := hT
  refine ⟨M, fun n hn h => hM (n + s) (by omega) fun j hj => ?_⟩
  have hy := h j (by simpa using hj)
  have hd := hl (n + j)
  have hlt := digitOf_two_lt (Int.fract T) (n + j + s)
  rw [show n + s + j = n + j + s by ring]
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;>
    simp only [add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hy hd hlt ⊢ <;> omega

/-- A plain digit link with shift `s` preserves eventual `11`-avoidance. -/
theorem avoids11_of_link {T y : ℝ} {s : ℕ}
    (hl : ∀ i, digitOf 2 (Int.fract y) i = digitOf 2 (Int.fract T) (i + s))
    (hT : Avoids11 T) : Avoids11 y := by
  obtain ⟨M, hM⟩ := hT
  refine ⟨M, fun n hn h => hM (n + s) (by omega) fun j hj => ?_⟩
  have hy := h j (by simpa using hj)
  have hd := hl (n + j)
  rw [show n + s + j = n + j + s by ring, ← hd]
  exact hy

/-- **The three links for `T = √2 − 1`.** -/
theorem sqrtTwo_three_links :
    (∀ i, digitOf 2 (Int.fract ((Real.sqrt 2 - 1) ^ 2)) i =
        1 - digitOf 2 (Int.fract (Real.sqrt 2 - 1)) (i + 1)) ∧
    (∀ i, digitOf 2 (Int.fract ((Real.sqrt 2 - 1) ^ 2 + 4 * (Real.sqrt 2 - 1))) i =
        digitOf 2 (Int.fract (Real.sqrt 2 - 1)) (i + 1)) ∧
    (∀ i, digitOf 2 (Int.fract ((Real.sqrt 2 - 1) ^ 2 - 2 * (Real.sqrt 2 - 1))) i =
        1 - digitOf 2 (Int.fract (Real.sqrt 2 - 1)) (i + 2)) := by
  set T := Real.sqrt 2 - 1 with hT
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : (7 : ℝ) / 5 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hT0 : 0 < T := by rw [hT]; linarith
  have hT1 : T < 1 := by rw [hT]; linarith
  have hfT : Int.fract T = T := Int.fract_eq_self.2 ⟨hT0.le, hT1⟩
  have hsq : T ^ 2 = 1 - 2 * T := by rw [hT]; nlinarith
  have hirr : ∀ q : ℚ, ∀ c : ℤ, c ≠ 0 → (c : ℝ) * T ≠ q := by
    intro q c hc hq
    apply irrational_sqrt_two
    refine ⟨q / c + 1, ?_⟩
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    push_cast
    rw [← hq, hT]; field_simp; ring
  refine ⟨sqrtTwo_linkedAt, fun i => ?_, fun i => ?_⟩
  · -- T² + 4T = 1 + 2T, whose fractional part is 2T
    have e : T ^ 2 + 4 * T = 2 * T + (1 : ℤ) := by rw [hsq]; push_cast; ring
    rw [e, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, hfT,
      digitOf_two_mul]
  · -- T² − 2T = 1 − 4T, whose fractional part is 1 − (4T − 1), and 4T − 1 ∈ (0, 1)
    have h4a : 1 < 4 * T := by rw [hT]; linarith
    have h4b : 4 * T < 2 := by rw [hT]; linarith
    have e : T ^ 2 - 2 * T = (1 - (4 * T - 1)) + ((-1 : ℤ) : ℝ) := by
      rw [hsq]; push_cast; ring
    have hw : Irrational (4 * T - 1) := by
      rintro ⟨q, hq⟩
      exact hirr (q + 1) 4 (by norm_num) (by push_cast; linarith)
    rw [e, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩,
      digitOf_one_sub hw (by linarith) (by linarith), hfT]
    have hd := digitOf_add_dyadic (y := 4 * T) (m := -1) (k := 0) (i := i) (Nat.zero_le _)
      (by linarith) (by push_cast; linarith)
    have e2 : 4 * T + ((-1 : ℤ) : ℝ) / 2 ^ 0 = 4 * T - 1 := by push_cast; ring
    rw [e2] at hd
    rw [hd, show (4 : ℝ) * T = 2 * (2 * T) by ring, digitOf_two_mul, digitOf_two_mul]

/-- **Three-image rigidity would give the full target**: binary `√2` contains `11` at
arbitrarily late positions. -/
theorem sqrtTwo_eleven_of_multiImageRigid (h : MultiImageRigid) (M : ℕ) :
    ∃ n, M ≤ n ∧ OccursAt 2 (Real.sqrt 2) [1, 1] n := by
  by_contra hno
  push Not at hno
  have hfr : Int.fract (Real.sqrt 2) = Real.sqrt 2 - 1 := by
    have h1 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, 1, by push_cast; ring⟩
  have hocc : ∀ w n, OccursAt 2 (Real.sqrt 2) w n ↔ OccursAt 2 (Real.sqrt 2 - 1) w n := by
    intro w n
    unfold OccursAt
    have : Int.fract (Real.sqrt 2 - 1) = Real.sqrt 2 - 1 := by
      rw [← hfr, Int.fract_fract]
    rw [hfr, this]
  have hav : Avoids11 (Real.sqrt 2 - 1) :=
    ⟨M, fun n hn h1 => hno n hn ((hocc _ _).2 h1)⟩
  obtain ⟨l1, l2, l3⟩ := sqrtTwo_three_links
  exact h _ hav (avoids00_of_compl_link l1 hav) (avoids11_of_link l2 hav)
    (avoids00_of_compl_link l3 hav)

/-! ## The critical pair `{x², x² + 6x}`

A sweep over all pairs of the linked images `x² + c·x` (`c − 2 = ±2^k`, `k ≤ 3`) found most
pairs growing about `1.09` per bit (heuristic `2^(3h−2) = 1.06`), but the pair `{x², x² + 6x}`
(`T² + 6T = 1 + 4T`) is **critical**: its tree is flat for 200 bits at `M0 = 6, 8, 10, 12`
(late rate `1.000`–`1.006`; counts are upper bounds).  Survivors are not the √D family
(no digit link with a shifted `x`, no constant `fract(x² + c·x)` for `|c| ≤ 20`) and have the
full golden-mean factor complexity, so linear-complexity (Adamczewski–Bugeaud) arguments do not
apply.  The criticality is explained by correlation (`experiments/e7_lyapunov.py`): for `x` from the
Parry measure, the `u` that are `00`-free with `u + 6x` `11`-free grow at `log₂ λ = 0.2755` (the
addend `6x = 2x + 4x` has paired ones), against `0.394 ≈ 2h − 1` for `u + 4x`.  So the corrected
heuristic dimension is `h + log₂ λ − 1 = −0.030` (three seeds, ±0.0003): slightly rigid.  The
conservative tree inflates the `c = 4` rate by about `1.025`, which takes `0.979` to about `1.004`,
matching the measured flatness. -/

/-- **Open node (two images, heuristic dimension −0.030).** -/
def TwoImageRigid : Prop :=
  ∀ x : ℝ, Avoids11 x → Avoids00 (x ^ 2) → ¬ Avoids11 (x ^ 2 + 6 * x)

/-- The link for the critical image: digit `i` of `fract(T² + 6T)` is digit `i + 2` of `T`. -/
theorem sqrtTwo_link_six (i : ℕ) :
    digitOf 2 (Int.fract ((Real.sqrt 2 - 1) ^ 2 + 6 * (Real.sqrt 2 - 1))) i =
      digitOf 2 (Int.fract (Real.sqrt 2 - 1)) (i + 2) := by
  set T := Real.sqrt 2 - 1 with hT
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : (7 : ℝ) / 5 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hT0 : 0 < T := by rw [hT]; linarith
  have hT1 : T < 1 := by rw [hT]; linarith
  have hfT : Int.fract T = T := Int.fract_eq_self.2 ⟨hT0.le, hT1⟩
  have hsq : T ^ 2 = 1 - 2 * T := by rw [hT]; nlinarith
  have h4a : 1 < 4 * T := by rw [hT]; linarith
  have h4b : 4 * T < 2 := by rw [hT]; linarith
  have e : T ^ 2 + 6 * T = (4 * T - 1) + ((2 : ℤ) : ℝ) := by rw [hsq]; push_cast; ring
  rw [e, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, hfT]
  have hd := digitOf_add_dyadic (y := 4 * T) (m := -1) (k := 0) (i := i) (Nat.zero_le _)
    (by linarith) (by push_cast; linarith)
  have e2 : 4 * T + ((-1 : ℤ) : ℝ) / 2 ^ 0 = 4 * T - 1 := by push_cast; ring
  rw [e2] at hd
  rw [hd, show (4 : ℝ) * T = 2 * (2 * T) by ring, digitOf_two_mul, digitOf_two_mul]

/-- **The critical pair would also give the full target.** -/
theorem sqrtTwo_eleven_of_twoImageRigid (h : TwoImageRigid) (M : ℕ) :
    ∃ n, M ≤ n ∧ OccursAt 2 (Real.sqrt 2) [1, 1] n := by
  by_contra hno
  push Not at hno
  have hfr : Int.fract (Real.sqrt 2) = Real.sqrt 2 - 1 := by
    have h1 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, 1, by push_cast; ring⟩
  have hocc : ∀ w n, OccursAt 2 (Real.sqrt 2) w n ↔ OccursAt 2 (Real.sqrt 2 - 1) w n := by
    intro w n
    unfold OccursAt
    have : Int.fract (Real.sqrt 2 - 1) = Real.sqrt 2 - 1 := by
      rw [← hfr, Int.fract_fract]
    rw [hfr, this]
  have hav : Avoids11 (Real.sqrt 2 - 1) :=
    ⟨M, fun n hn h1 => hno n hn ((hocc _ _).2 h1)⟩
  exact h _ hav (avoids00_of_compl_link sqrtTwo_three_links.1 hav)
    (avoids11_of_link sqrtTwo_link_six hav)

/-! ## The optimal triple `{x² − 2x, x², x² + 6x}`

A correlation-aware search over all triples of linked images (`experiments/e7_kset_search.py`)
puts the minimum corrected dimension at `−0.306`, attained by `{x² − 2x, x², x² + 6x}` (among
others).  The original E7 triple `{x², x² + 4x, x² − 2x}` is only `−0.136` once correlation is
counted.  Trees confirm it: the optimal triple dies at depths `33, 42, 49, 58, 68` for
`M0 = 6, 8, …, 14` (slope about `4.4` per unit of `M0`), against `43 … 119` (slope about `9.5`)
for the original.  The slope ratio `2.16` matches the dimension ratio `2.25`.  The death depth
still grows with `M0`; same crux. -/

/-- **Open node (optimal triple, corrected dimension −0.306).** -/
def TripleRigid : Prop :=
  ∀ x : ℝ, Avoids11 x → Avoids00 (x ^ 2) → Avoids00 (x ^ 2 - 2 * x) →
    ¬ Avoids11 (x ^ 2 + 6 * x)

/-- **The optimal triple would give the full target.** -/
theorem sqrtTwo_eleven_of_tripleRigid (h : TripleRigid) (M : ℕ) :
    ∃ n, M ≤ n ∧ OccursAt 2 (Real.sqrt 2) [1, 1] n := by
  by_contra hno
  push Not at hno
  have hfr : Int.fract (Real.sqrt 2) = Real.sqrt 2 - 1 := by
    have h1 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, 1, by push_cast; ring⟩
  have hocc : ∀ w n, OccursAt 2 (Real.sqrt 2) w n ↔ OccursAt 2 (Real.sqrt 2 - 1) w n := by
    intro w n
    unfold OccursAt
    have : Int.fract (Real.sqrt 2 - 1) = Real.sqrt 2 - 1 := by
      rw [← hfr, Int.fract_fract]
    rw [hfr, this]
  have hav : Avoids11 (Real.sqrt 2 - 1) :=
    ⟨M, fun n hn h1 => hno n hn ((hocc _ _).2 h1)⟩
  obtain ⟨l1, -, l3⟩ := sqrtTwo_three_links
  exact h _ hav (avoids00_of_compl_link l1 hav) (avoids00_of_compl_link l3 hav)
    (avoids11_of_link sqrtTwo_link_six hav)

/-! ## Pinning: the optimal triple forces the √D link away from periodic runs

The corrected dimension saturates at `k = 3` at exactly `h − 1`: for given `x` the compatible
`u = x² − 2x` stop branching.  An exhaustive doubled-automaton check over all `11`-free `x`
(`experiments/e7_pin_certificate.py`) finds that two different `u` can coexist only along the
non-branching cycles `x = 0^∞` and `x = (10)^∞`.  Since the link value `u = fract(1 − 4x)` is
always valid, this says: away from long `0`-runs and `10`-runs of `x`, the triple's pattern
constraints force digit `k` of `x² − 2x` to be `1 − ` digit `k + 2` of `x`.  The optimal
relaxation is therefore the dyadic √ family plus a run loophole.  Kernel-checked in
`TriplePinCert`: `triplePinning_holds` proves the node below, and `triple_pin` gives the sharper
form (the forced run lies deeper than `k`, from `k + 3` on), so for irrational `x` the triple
forces `(x + 1)² ∈ 2 + ℤ[1/2]` (`triple_family`). -/

/-- `x` has a run `0^L` or `(10)^L` (length `2L`) covering position `k`. -/
def PeriodicRunNear (x : ℝ) (L k : ℕ) : Prop :=
  ∃ n, n ≤ k ∧ k < n + 2 * L ∧
    (OccursAt 2 x (List.replicate (2 * L) 0) n ∨
      OccursAt 2 x ((List.replicate L [1, 0]).flatten) n ∨
      OccursAt 2 x ((List.replicate L [0, 1]).flatten) n)

/-- **The optimal triple pins `x² − 2x` to the link** (stated here, proved as
`TriplePin.triplePinning_holds`). -/
def TriplePinning : Prop :=
  ∀ x : ℝ, Avoids11 x → Avoids00 (x ^ 2) → Avoids00 (x ^ 2 - 2 * x) →
    Avoids11 (x ^ 2 + 6 * x) → ∃ L M : ℕ, ∀ k, M ≤ k → ¬ PeriodicRunNear x L k →
      digitOf 2 (Int.fract (x ^ 2 - 2 * x)) k = 1 - digitOf 2 (Int.fract x) (k + 2)

end NormalNumbers.SqrtTwoRoutes.MultiImageRigidity
