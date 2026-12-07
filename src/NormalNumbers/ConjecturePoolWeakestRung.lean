/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjecturePoolFurstenberg

/-!
# The weakest open rung of the word-decay lane (strips.md E4)

`TwistZeroRuns 1` asks that, for every `ε > 0`, runs of some length `r` of equal ternary digits
`0` or `2` in `2^n` carry at most a share `ε` of the triangle of sites.  The weakest statement in
this direction that is still open asks only for one share `η > 0` of sites that are **not** in
such a run: `NoRunLimit`.  By strips.md E4 (prose, the measure-theoretic half is not formalized
here) it says exactly that no weak limit of the site measures of `C₃` is the point mass `δ₀`,
equivalently `M_1 < 1`; it gives no entropy and no word decay.

* `NoRunLimit`: the node (open; it follows from normality of `C₃`).
* `noRunLimit_of_twistZeroRuns`, `noRunLimit_of_normal`: the proved implications into it.
* `twistRunSites_succ_subset`, `noRunLimit_mono`: the node only gets easier as `r` grows.

**Difficulty check.**  Proved premises: none reach it.  The unconditional inputs of this lane
(Theorem A at the bottom, `card_word_sub_le`; R1/R2 and Matveev at the ends; Corvaja–Zannier
at linear run length) all leave a configuration whose only limit is `δ₀`: the sparse rows of
`docs/conjecture-pool/ternary-senary-check.md` F5 (runs `0^R 1` with `R → ∞` slowly, uniform
bottoms of height `2 log₃ N`, Benford tops) satisfy every one of them.  Those rows are not
`×2`-linked, so a proof must use the `×2` link between rows in the middle of the row.
No mechanism is known.  Stewart's `≫ log n / log log n` digit changes per row are a vanishing
share.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter

/-- **Open node, the weakest rung (strips.md E4).**  For some run length `r` and some `η > 0`,
eventually at least a share `η` of the sites of the triangle of `2^n`, `n ≤ N`, are not at a
run of `r` equal ternary digits `0` or `2`.

Believed true (it follows from normality of `C₃`, `noRunLimit_of_normal`, and holds
numerically with large margin: at `N = 3000` the `r = 3` run share is `0.99 ×` the random value
`2·3^-3`, `probes/middle_runs_probe.py`).  Mechanism: none known.  It would imply, through
strips.md E4, that no limit of the site measures is `δ₀`. -/
def NoRunLimit : Prop :=
  ∃ r : ℕ, ∃ η : ℚ, 0 < η ∧ ∀ᶠ N in atTop,
    ((twistRunSites 1 N r).card : ℚ) ≤ (1 - η) * (sites 2 3 N Set.univ).card

/-- The crux node of the lane implies the weakest rung. -/
@[blueprint (title := "The word-decay crux TwistZeroRuns 1 implies the weakest rung NoRunLimit")]
theorem noRunLimit_of_twistZeroRuns (h : TwistZeroRuns 1) : NoRunLimit := by
  obtain ⟨r, hr⟩ := h (1/2) (by norm_num)
  refine ⟨r, 1/2, by norm_num, hr.mono fun N hN => ?_⟩
  have : (1 : ℚ) - 1/2 = 1/2 := by norm_num
  rw [this]
  exact hN

/-- Normality of `C₃` implies the weakest rung. -/
theorem noRunLimit_of_normal (h : IsNormal 3 (concatenation 2 3)) : NoRunLimit :=
  noRunLimit_of_twistZeroRuns (twistZeroRuns_of_normal h 1 le_rfl)

/-- Longer runs are rarer: a run of `r+1` digits contains a run of `r`. -/
theorem twistRunSites_succ_subset (d N r : ℕ) :
    twistRunSites d N (r + 1) ⊆ twistRunSites d N r := by
  classical
  intro p hp
  simp only [twistRunSites, Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  have h3 : 3^r ≤ 3^(r+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hp.2 with h | h
  · left
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h3) h
  · right
    exact le_trans (Nat.mul_le_mul_right _ h3) h

theorem twistRunSites_subset_of_le (d N : ℕ) {r r' : ℕ} (h : r ≤ r') :
    twistRunSites d N r' ⊆ twistRunSites d N r := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (twistRunSites_succ_subset d N _).trans ih

/-- The weakest rung at run length `r` gives it at every `r' ≥ r`. -/
theorem noRunLimit_mono {r r' : ℕ} (hrr : r ≤ r') {η : ℚ}
    (h : ∀ᶠ N in atTop,
      ((twistRunSites 1 N r).card : ℚ) ≤ (1 - η) * (sites 2 3 N Set.univ).card) :
    ∀ᶠ N in atTop,
      ((twistRunSites 1 N r').card : ℚ) ≤ (1 - η) * (sites 2 3 N Set.univ).card :=
  h.mono fun N hN => le_trans (by
    exact_mod_cast Finset.card_le_card (twistRunSites_subset_of_le 1 N hrr)) hN

end NormalNumbers.ConjecturePoolDigits
