/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.SqrtTwoRoutes.SiblingBranch
import NormalNumbers.SqrtTwoRoutes.IntermittentLink

/-!
# The branching stitch with a digit link (edge E5 infrastructure)

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E5).

`SiblingBranch.Params.sibling_of_twoWay` turns a two-way certificate into an irrational
sibling.  Here the certificate's moves also satisfy a **word-level link** `LinkOK pairs a b`:
for each pair `(t, t')`, the `z`-digit at block offset `t` equals the `x`-digit at block offset
`t'`.  The link survives to the digits (`link_digits`), and `x² = 1 − z` turns it into a
link between the digits of `x²` and `x` (`sibling_of_twoWayL`).  With pairs `(t, t + 1)` this
is the `√2 − 1` relation `LinkedAt` on the matching residue classes mod `r`
(`intermittentSibling_of_twoWayL_list`).  The seed may contain `11`: the digit conditions are
eventual, from position `n0` on.
-/

namespace NormalNumbers.SqrtTwoRoutes.SiblingBranch

open NormalNumbers

/-- The low bits of an appended prefix are the bits of the appended word. -/
theorem bit_append_low {r P a m : ℕ} (ha : a < 2 ^ r) (hm : m < r) :
    bit (2 ^ r * P + a) m = bit a m := by
  apply bit_eq_of_testBit
  rw [Nat.testBit_two_pow_mul_add _ ha, if_pos hm]

namespace Params

variable (p : Params)

/-- The word-level link: `z`-digit at block offset `t` equals `x`-digit at block offset `t'`. -/
def LinkOK (pairs : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  ∀ tt ∈ pairs, bit b (p.r - 1 - tt.1) = bit a (p.r - 1 - tt.2)

/-- A two-way certificate whose moves all satisfy the link. -/
def TwoWayL (pairs : List (ℕ × ℕ)) : Prop :=
  ∀ i j, i ≤ 1 → j ≤ 1 → ∀ R, p.Inv i j R →
    ∃ a b c d : ℕ, a ≠ c ∧ (p.Fits i j a b R ∧ p.LinkOK pairs a b) ∧
      (p.Fits i j c d R ∧ p.LinkOK pairs c d)

theorem exists_chooserL {pairs : List (ℕ × ℕ)} (h : p.TwoWayL pairs) :
    ∃ g, p.Chooser g ∧ ∀ i j R, i ≤ 1 → j ≤ 1 → p.Inv i j R →
      ∀ β, p.LinkOK pairs (g i j R β).1 (g i j R β).2 := by
  classical
  have : ∀ i j R, ∃ q : (ℕ × ℕ) × (ℕ × ℕ), i ≤ 1 → j ≤ 1 → p.Inv i j R →
      q.1.1 ≠ q.2.1 ∧ (p.Fits i j q.1.1 q.1.2 R ∧ p.LinkOK pairs q.1.1 q.1.2) ∧
        (p.Fits i j q.2.1 q.2.2 R ∧ p.LinkOK pairs q.2.1 q.2.2) := by
    intro i j R
    by_cases hc : i ≤ 1 ∧ j ≤ 1 ∧ p.Inv i j R
    · obtain ⟨a, b, c, d, h1, h2, h3⟩ := h i j hc.1 hc.2.1 R hc.2.2
      exact ⟨((a, b), (c, d)), fun _ _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨((0, 0), (0, 0)), fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose q hq using this
  refine ⟨fun i j R β => if β then (q i j R).2 else (q i j R).1, ?_, ?_⟩
  · intro i j R hi hj hinv
    obtain ⟨h1, h2, h3⟩ := hq i j R hi hj hinv
    refine ⟨by simpa using h1, fun β => ?_⟩
    cases β
    · simpa using h2.1
    · simpa using h3.1
  · intro i j R hi hj hinv β
    obtain ⟨-, h2, h3⟩ := hq i j R hi hj hinv
    cases β
    · simpa using h2.2
    · simpa using h3.2

/-- The link holds on the digits of every branch. -/
theorem link_digits {g} {pairs : List (ℕ × ℕ)} (hp : p.Good) (hg : p.Chooser g)
    (hl : ∀ i j R, i ≤ 1 → j ≤ 1 → p.Inv i j R → ∀ β, p.LinkOK pairs (g i j R β).1 (g i j R β).2)
    (β : ℕ → Bool) (n : ℕ) {tt : ℕ × ℕ} (htt : tt ∈ pairs) (h1 : tt.1 < p.r) (h2 : tt.2 < p.r) :
    p.zs g β (p.len n + tt.1) = p.xs g β (p.len n + tt.2) := by
  have hI := (p.path_inv hp hg β n).inv
  obtain ⟨ha, hb, -, -⟩ := (hg _ _ _ (by omega) (by omega) hI).2 (β n)
  have hlk := hl _ _ _ (by omega) (by omega) hI (β n) tt htt
  have hlen : p.len (n + 1) = p.len n + p.r := by simp only [len]; ring
  have k1 : p.len n + tt.1 < p.len (n + 1) := by omega
  have k2 : p.len n + tt.2 < p.len (n + 1) := by omega
  rw [(p.digits_eq hp hg β k1).2, (p.digits_eq hp hg β k2).1]
  have e1 : p.len (n + 1) - 1 - (p.len n + tt.1) = p.r - 1 - tt.1 := by omega
  have e2 : p.len (n + 1) - 1 - (p.len n + tt.2) = p.r - 1 - tt.2 := by omega
  rw [e1, e2]
  show bit (2 ^ p.r * _ + _) _ = bit (2 ^ p.r * _ + _) _
  rw [bit_append_low hb.1 (by omega), bit_append_low ha.1 (by omega)]
  exact hlk

/-- **The stitch with a link**: a linked two-way certificate yields an irrational sibling whose
`x²`-digits are tied to its `x`-digits at the linked offsets of every block.  Any seed: the
digit conditions hold from position `n0` on. -/
theorem sibling_of_twoWayL {pairs : List (ℕ × ℕ)} (hp : p.Good)
    (hpairs : ∀ tt ∈ pairs, tt.1 < p.r ∧ tt.2 < p.r) (htw : p.TwoWayL pairs) :
    ∃ x : ℝ, Irrational x ∧ (∀ n, p.n0 ≤ n → ¬ OccursAt 2 x [1, 1] n) ∧
      (∀ n, p.n0 ≤ n → ¬ OccursAt 2 (x ^ 2) [0, 0] n) ∧
      ∀ n, ∀ tt ∈ pairs, digitOf 2 (Int.fract (x ^ 2)) (p.len n + tt.1) =
        1 - digitOf 2 (Int.fract x) (p.len n + tt.2) := by
  obtain ⟨g, hg, hl⟩ := p.exists_chooserL htw
  obtain ⟨β, hβ⟩ := p.exists_irrational_branch hp hg
  have hx : p.xr g β = realOfDigits 2 (p.xs g β) := rfl
  have hxP := p.xs_proper hp hg β
  have hx01 := realOfDigits_mem_Ico 2 le_rfl _ (p.xs_lt g β) hxP
  have hxd := digitOf_realOfDigits 2 le_rfl _ (p.xs_lt g β) hxP
  have hsq := p.sq_add hp hg β
  have hzP : ProperDigits 2 (fun i => 1 - p.zs g β i) := by
    intro N
    by_contra hN
    push Not at hN
    obtain ⟨q, hq⟩ := realOfDigits_rat_of_eventually_zero (p.zs g β) (p.zs_lt g β) N
      (fun i hi => by have := hN i hi; have := p.zs_lt g β i; omega)
    exact hβ (1 - q) (by push_cast; unfold zr at hsq; rw [← hq]; linarith)
  have hcomp := realOfDigits_add_compl (p.zs g β) (p.zs_lt g β)
  have hx2 : p.xr g β ^ 2 = realOfDigits 2 (fun i => 1 - p.zs g β i) := by
    unfold zr at hsq; linarith
  have hlt : ∀ i, 1 - p.zs g β i < 2 := fun i => by omega
  have hy01 := realOfDigits_mem_Ico 2 le_rfl _ hlt hzP
  have hyd := digitOf_realOfDigits 2 le_rfl _ hlt hzP
  refine ⟨p.xr g β, ?_, ?_, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    exact hβ (q ^ 2) (by rw [← hq]; push_cast; ring)
  · intro n hn hocc
    have h0 := hocc 0 (by simp)
    have h1 := hocc 1 (by simp)
    rw [hx, Int.fract_eq_self.2 hx01, hxd] at h0 h1
    exact (p.no11E hp hg β (k := n) (by omega)).1 ⟨by simpa using h0, by simpa using h1⟩
  · intro n hn hocc
    have h0 := hocc 0 (by simp)
    have h1 := hocc 1 (by simp)
    rw [hx2, Int.fract_eq_self.2 hy01, hyd] at h0 h1
    simp only [add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    have a0 := p.zs_lt g β n
    have a1 := p.zs_lt g β (n + 1)
    exact (p.no11E hp hg β (k := n) (by omega)).2 ⟨by omega, by omega⟩
  · intro n tt htt
    rw [hx2, Int.fract_eq_self.2 hy01, hyd, hx, Int.fract_eq_self.2 hx01, hxd]
    exact congrArg (fun t => 1 - t)
      (p.link_digits hp hg hl β n htt (hpairs tt htt).1 (hpairs tt htt).2)

/-- With pairs `(t, t + 1)` for `t ∈ ts`, the link is the `√2 − 1` relation `LinkedAt` on the
residue classes of `n0 + t` mod `r`, so the certificate proves an intermittent sibling. -/
theorem intermittentSibling_of_twoWayL_list {ts : List ℕ} (hp : p.Good)
    (hts : ∀ t ∈ ts, t + 1 < p.r) (htw : p.TwoWayL (ts.map fun t => (t, t + 1))) :
    IntermittentLink.IntermittentSibling
      (fun i => ∀ t ∈ ts, i % p.r ≠ (p.n0 + t) % p.r) := by
  obtain ⟨x, hx, h1, h2, hlink⟩ := p.sibling_of_twoWayL hp
    (by
      intro tt htt
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 htt
      have := hts t ht
      exact ⟨by simp only; omega, by simp only; omega⟩) htw
  refine ⟨x, hx, ⟨p.n0, h1⟩, ⟨p.n0, h2⟩, p.n0, fun i hi hF => ?_⟩
  push Not at hF
  obtain ⟨t, ht, hF⟩ := hF
  have htr := hts t ht
  -- `i = n0 + r·n + t` for `n = (i − n0) / r`
  have hmod : (i - p.n0) % p.r = t := by
    have h1 : p.n0 + (i - p.n0) ≡ p.n0 + t [MOD p.r] := by
      rw [Nat.add_sub_cancel' hi]; exact hF
    have h2 := Nat.ModEq.add_left_cancel' p.n0 h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt (show t < p.r by omega)] at h2
    exact h2
  have hi' : i = p.len ((i - p.n0) / p.r) + t := by
    simp only [len]
    have := Nat.div_add_mod (i - p.n0) p.r
    omega
  have := hlink ((i - p.n0) / p.r) (t, t + 1) (List.mem_map.2 ⟨t, ht, rfl⟩)
  simp only at this
  unfold IntermittentLink.LinkedAt
  rw [hi']
  rw [show p.len ((i - p.n0) / p.r) + t + 1 = p.len ((i - p.n0) / p.r) + (t + 1) by ring]
  exact this

/-- With the single pair `(t, t + 1)`: the link on the residue class of `n0 + t` mod `r`. -/
theorem intermittentSibling_of_twoWayL {t : ℕ} (hp : p.Good) (ht : t + 1 < p.r)
    (htw : p.TwoWayL [(t, t + 1)]) :
    IntermittentLink.IntermittentSibling (fun i => i % p.r ≠ (p.n0 + t) % p.r) := by
  have := p.intermittentSibling_of_twoWayL_list (ts := [t]) hp (by simpa using ht) (by simpa using htw)
  exact IntermittentLink.intermittentSibling_mono (fun i h => by simpa using h) this

end Params

end NormalNumbers.SqrtTwoRoutes.SiblingBranch
