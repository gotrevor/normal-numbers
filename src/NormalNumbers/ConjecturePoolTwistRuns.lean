/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistAmplify

/-!
# The run ceiling: one run per column carries at most half the triangle

Companion to `docs/conjecture-pool/strips.md`, E7.2-E7.4.  Fix a unit twist `c` and a column `j`.
Going down the column (increasing row `n`), the near sites form *runs*: while
`x_{n,j} ∈ [0, 3^(-r))` the residue doubles exactly, `c 2^(n+1) mod 3^j = 2 (c 2^n mod 3^j)`, so a
near-zero run starting at its anchor row `k` (residue `A` odd) has residues `2^t A` and ends once
`2^t A ≥ 3^(j-r)`.  The same holds near `1` with `3^j - residue`.  So every run in column `j` is
shorter than `rowMin j`, the first row of the column.

* `rowMin j`: the least `n` with `3^j ≤ 2^n`.
* `anchorRow c n j pos`: the anchor row `n - v₂(residue)` of the run through `(n, j)`.
* `mainSites c N r g`: the near sites whose (anchor row, sign) is the one chosen by `g` in their
  column, i.e. one run per column.
* `mainSites_card_le`: **the run ceiling**: for every unit twist and every choice `g` of one run per
  column, `2 #mainSites ≤ #sites + 2(N+1)`.  No arithmetic input; it contains Theorem R1 and,
  given the two-logarithm bound, Theorem R2 (`ConjecturePoolTwistOffset`) as the cases where the
  chosen run is the one of the deep anchor.
* `nearSites_card_le_runs`: `2 #near ≤ #sites + 2(N+1) + 2 #(near \ main)`.
* `two_anchors_coincidence`: two runs in one column with anchors `k < k'` give a nonzero integer
  `2^(k'-k) A ∓ A'` divisible by `3^j` (the overlap lemma E7.2.4): a near-zero block inside the
  ordinary integer `2^(k'-k) A`.
* `RunExcessVanishes` (named Prop) and `halfAtom_of_runExcessVanishes`: **Half-Atom holds unless a
  positive share of near sites sits outside one run per column**, i.e. on stacked runs, each of which
  is an integer coincidence.  **The Prop is false** (`TwistDualReset.not_runExcessVanishes`, lap 17):
  a designed unit twist has two stacked runs of positive share in a block of columns.  The
  implication stays as proved; its premise does not hold, and the dual reset is not a
  counterexample to `HalfAtom` (the two runs split the depth of one reset).
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistRuns

open TwistReset TwistZones TwistAmplify Filter

/-! ### The first row of a column -/

private theorem exists_row (j : ℕ) : ∃ n, 3^j ≤ 2^n :=
  ⟨2*j, by
    calc 3^j ≤ 4^j := Nat.pow_le_pow_left (by norm_num) j
      _ = 2^(2*j) := by rw [pow_mul]; norm_num⟩

/-- The first row of column `j`: the least `n` with `3^j ≤ 2^n`. -/
noncomputable def rowMin (j : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_row j)

theorem rowMin_spec (j : ℕ) : 3^j ≤ 2^(rowMin j) := by
  classical
  unfold rowMin
  exact Nat.find_spec (exists_row j)

theorem rowMin_le {j n : ℕ} (h : 3^j ≤ 2^n) : rowMin j ≤ n := by
  classical
  unfold rowMin
  exact Nat.find_min' (exists_row j) h

theorem lt_rowMin {j n : ℕ} (h : 2^n < 3^j) : n < rowMin j := by
  by_contra hle
  push_neg at hle
  have := le_trans (rowMin_spec j) (Nat.pow_le_pow_right (by norm_num) hle)
  omega

theorem pow_lt_of_lt_rowMin {j n : ℕ} (h : n < rowMin j) : 2^n < 3^j := by
  by_contra hle
  push_neg at hle
  have := rowMin_le hle
  omega

/-! ### Anchors of runs and one run per column -/

/-- The anchor row of the run through `(n, j)`: `n - v₂(w)`, where `w` is the residue
(`pos = true`, near `0`) or `3^j` minus the residue (`pos = false`, near `1`). -/
def anchorRow (c n j : ℕ) : Bool → ℕ
  | true => n - padicValNat 2 ((c*2^n) % 3^j)
  | false => n - padicValNat 2 (3^j - (c*2^n) % 3^j)

/-- One run per column: the near sites whose (anchor row, sign) is `g j`. -/
noncomputable def mainSites (c N r : ℕ) (g : ℕ → ℕ × Bool) : Finset (ℕ × ℕ) := by
  classical
  exact (nearZero c N r).filter (fun p => g p.2 = (anchorRow c p.1 p.2 true, true)) ∪
    (nearOne c N r).filter (fun p => g p.2 = (anchorRow c p.1 p.2 false, false))

private theorem res_ne_zero {c n j : ℕ} (hc : ¬ 3 ∣ c) (hj : 1 ≤ j) : (c * 2^n) % 3^j ≠ 0 := by
  intro h0
  have h1 : 3^j ∣ c * 2^n := Nat.dvd_of_mod_eq_zero h0
  have h3 : 3 ∣ c * 2^n := (dvd_pow_self 3 (by omega)).trans h1
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
  · exact hc h
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
    omega

/-- A run is shorter than the first row of its column: a site of the run with anchor row `k`
lies in a row `n` with `k ≤ n < k + rowMin j`. -/
private theorem main_facts {c N r : ℕ} (hc : ¬ 3 ∣ c) {g : ℕ → ℕ × Bool} {p : ℕ × ℕ}
    (hp : p ∈ mainSites c N r g) :
    (g p.2).1 ≤ p.1 ∧ p.1 - (g p.2).1 < rowMin p.2 ∧ rowMin p.2 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 := by
  classical
  obtain ⟨n, j⟩ := p
  have key : ∀ w : ℕ, 0 < w → w < 3^j → 3^j ≤ 2^n → n ≤ N → 1 ≤ j →
      (g j).1 = n - padicValNat 2 w →
      (g j).1 ≤ n ∧ n - (g j).1 < rowMin j ∧ rowMin j ≤ n ∧ n ≤ N ∧ 1 ≤ j := by
    intro w hw0 hw hpow hnN hj hg
    have h2e : 2^(padicValNat 2 w) ≤ w := Nat.le_of_dvd hw0 pow_padicValNat_dvd
    have he : 2^(padicValNat 2 w) < 3^j := lt_of_le_of_lt h2e hw
    have hen : padicValNat 2 w < n := by
      have : 2^(padicValNat 2 w) < 2^n := lt_of_lt_of_le he hpow
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    have hR := lt_rowMin he
    have hRn := rowMin_le hpow
    exact ⟨by omega, by omega, hRn, hnN, hj⟩
  simp only [mainSites, Finset.mem_union, Finset.mem_filter] at hp
  rcases hp with ⟨hz, hg⟩ | ⟨ho, hg⟩
  · simp only [nearZero, Finset.mem_filter] at hz
    obtain ⟨hs, -⟩ := hz
    obtain ⟨-, hnN, hj, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
    have hg' : g j = (anchorRow c n j true, true) := hg
    have hg1 : (g j).1 = n - padicValNat 2 ((c*2^n) % 3^j) := by rw [hg']; rfl
    exact key _ (Nat.pos_of_ne_zero (res_ne_zero hc hj)) (Nat.mod_lt _ (by positivity)) hpow hnN
      hj hg1
  · simp only [nearOne, Finset.mem_filter] at ho
    obtain ⟨hs, -⟩ := ho
    obtain ⟨-, hnN, hj, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
    have hg' : g j = (anchorRow c n j false, false) := hg
    have hg1 : (g j).1 = n - padicValNat 2 (3^j - (c*2^n) % 3^j) := by rw [hg']; rfl
    have hne := res_ne_zero (n := n) hc hj
    have hlt : (c*2^n) % 3^j < 3^j := Nat.mod_lt _ (by positivity)
    exact key _ (by omega) (by omega) hpow hnN hj hg1

private theorem height_add_le' (s t : ℕ) : height (s+t) ≤ height s + height t + 1 := by
  have h1 : 2^s < 3^(height s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^s)
  have h2 : 2^t < 3^(height t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^t)
  have h3 : 2^(s+t) < 3^(height s + height t + 2) := by
    calc 2^(s+t) = 2^s * 2^t := pow_add 2 s t
      _ ≤ 3^(height s + 1) * 2^t := Nat.mul_le_mul_right _ h1.le
      _ < 3^(height s + 1) * 3^(height t + 1) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 3^(height s + height t + 2) := by ring
  have h4 : height (s+t) < height s + height t + 2 := Nat.log_lt_of_lt_pow (by positivity) h3
  omega

/-- `height n ≤ 2 height (n/2) + 2`. -/
private theorem height_le_two_mul_half (n : ℕ) : height n ≤ 2 * height (n/2) + 2 := by
  have h1 := height_add_le' (n/2) (n - n/2)
  have e : n/2 + (n - n/2) = n := by omega
  rw [e] at h1
  have h10 : height 1 = 0 := by
    show Nat.log 3 (2^1) = 0
    exact Nat.log_of_lt (by norm_num)
  have h2 : height (n - n/2) ≤ height (n/2) + 1 := by
    have hle : n - n/2 ≤ n/2 + 1 := by omega
    have hmono : height (n - n/2) ≤ height (n/2 + 1) :=
      Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) hle)
    have := height_add_le' (n/2) 1
    omega
  omega

/-- **The run ceiling.**  For every unit twist `c` and every choice `g` of one run per column, the
chosen runs hold at most half the triangle: `2 #mainSites ≤ #sites + 2(N+1)`.  A run in column `j`
is shorter than `rowMin j`, so its sites can be moved up to the first `rowMin j` rows of the column,
and those rows (`n < 2 rowMin j`, i.e. `height (n/2) < j`) are half of each row of the triangle. -/
@[blueprint (title := "The run ceiling: one run per column holds at most half the triangle, for every unit twist")]
theorem mainSites_card_le (c N r : ℕ) (hc : ¬ 3 ∣ c) (g : ℕ → ℕ × Bool) :
    2 * (mainSites c N r g).card ≤ (sites 2 3 N Set.univ).card + 2 * (N+1) := by
  classical
  let T : Finset (ℕ × ℕ) := (Finset.range (N+1)).biUnion fun n =>
    (Finset.Ioc (height (n/2)) (height n)).image fun j => (n, j)
  have hinj : (mainSites c N r g).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn
      (fun p : ℕ × ℕ => (p.1 - ((g p.2).1 - rowMin p.2), p.2))
    · intro p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := main_facts hc hp
      have hRn' : rowMin p.2 ≤ p.1 - ((g p.2).1 - rowMin p.2) := by omega
      have hn'N : p.1 - ((g p.2).1 - rowMin p.2) ≤ N := by omega
      have hhalf : (p.1 - ((g p.2).1 - rowMin p.2)) / 2 < rowMin p.2 := by omega
      have hpow : 3^p.2 ≤ 2^(p.1 - ((g p.2).1 - rowMin p.2)) :=
        le_trans (rowMin_spec p.2) (Nat.pow_le_pow_right (by norm_num) hRn')
      have hup : p.2 ≤ height (p.1 - ((g p.2).1 - rowMin p.2)) :=
        Nat.le_log_of_pow_le (by decide) hpow
      have hlow : height ((p.1 - ((g p.2).1 - rowMin p.2)) / 2) < p.2 :=
        Nat.log_lt_of_lt_pow (by positivity) (pow_lt_of_lt_rowMin hhalf)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p.1 - ((g p.2).1 - rowMin p.2),
        Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨p.2, Finset.mem_Ioc.mpr ⟨hlow, hup⟩, rfl⟩⟩)
    · intro p hp q hq he
      obtain ⟨h1, -, -, -, -⟩ := main_facts hc hp
      obtain ⟨h1', -, -, -, -⟩ := main_facts hc hq
      simp only [Prod.mk.injEq] at he
      obtain ⟨ha, hb⟩ := he
      have hg : (g p.2).1 = (g q.2).1 := by rw [hb]
      have hR : rowMin p.2 = rowMin q.2 := by rw [hb]
      exact Prod.ext (by omega) hb
  have hT : T.card ≤ ∑ n ∈ Finset.range (N+1), (height n - height (n/2)) := by
    calc T.card ≤ ∑ n ∈ Finset.range (N+1),
          ((Finset.Ioc (height (n/2)) (height n)).image fun j => (n, j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ n ∈ Finset.range (N+1), (height n - height (n/2)) := by
          apply Finset.sum_le_sum
          intro n _
          exact Finset.card_image_le.trans (le_of_eq (Nat.card_Ioc _ _))
  have hsum : 2 * ∑ n ∈ Finset.range (N+1), (height n - height (n/2)) ≤
      (sites 2 3 N Set.univ).card + 2 * (N+1) := by
    rw [card_sites, Finset.mul_sum]
    calc ∑ n ∈ Finset.range (N+1), 2 * (height n - height (n/2))
        ≤ ∑ n ∈ Finset.range (N+1), (height n + 2) := by
          apply Finset.sum_le_sum
          intro n _
          have := height_le_two_mul_half n
          omega
      _ = ∑ n ∈ Finset.range (N+1), height n + 2 * (N+1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring
  omega

/-- Every near site outside the chosen runs is charged to the excess. -/
theorem nearSites_card_le_runs (c N r : ℕ) (hc : ¬ 3 ∣ c) (g : ℕ → ℕ × Bool) :
    2 * (nearSites c N r).card ≤ (sites 2 3 N Set.univ).card + 2 * (N+1) +
      2 * (nearSites c N r \ mainSites c N r g).card := by
  have h1 : (nearSites c N r).card ≤ (nearSites c N r \ mainSites c N r g).card +
      (mainSites c N r g).card := Finset.card_le_card_sdiff_add_card
  have h2 := mainSites_card_le c N r hc g
  omega

/-! ### Stacked runs are integer coincidences -/

/-- The overlap lemma (E7.2.4) in its column form: two anchors `k < k'` of depth `≥ j` give a
nonzero multiple of `3^j` of the form `2^(k'-k) A ∓ A'`.  With `A, A' < 3^(j-r)` this is a block of
`r` zero (or two) digits ending at position `j` inside the ordinary integer `2^(k'-k) A`. -/
theorem two_anchors_coincidence {c k k' j A A' : ℕ} {ε ε' : ℤ} (hkk : k < k')
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) (hA' : Odd A')
    (h : (c : ℤ) * 2^k ≡ ε * A [ZMOD 3^j]) (h' : (c : ℤ) * 2^k' ≡ ε' * A' [ZMOD 3^j]) :
    (3:ℤ)^j ∣ 2^(k'-k) * A - (ε * ε') * A' ∧ (2:ℤ)^(k'-k) * A - (ε * ε') * A' ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k' = k + m := ⟨k' - k, by omega⟩
  have hm : m ≠ 0 := by omega
  rw [show k + m - k = m by omega]
  have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : ε * A * 2^m ≡ ε' * A' [ZMOD 3^j] := by
    have e : (c:ℤ) * 2^(k+m) = (c:ℤ) * 2^k * 2^m := by rw [pow_add, mul_assoc]
    rw [e] at h'
    exact (h.mul_right (2^m)).symm.trans h'
  have h2 : (2:ℤ)^m * A ≡ (ε * ε') * A' [ZMOD 3^j] := by
    have h4 := h1.mul_left ε
    have e1 : ε * (ε * A * 2^m) = (2:ℤ)^m * A := by
      calc ε * (ε * A * 2^m) = (ε * ε) * (2^m * A) := by ring
        _ = 2^m * A := by rw [hsq, one_mul]
    have e2 : ε * (ε' * A') = (ε * ε') * A' := by ring
    rw [e1, e2] at h4
    exact h4
  refine ⟨h2.symm.dvd, ?_⟩
  intro h0
  have hev : Even ((2:ℤ)^m * A) := (even_two.pow_of_ne_zero hm).mul_right _
  have hA'' : Odd (A' : ℤ) := (Int.odd_natCast A').mpr hA'
  have hodd : Odd ((ε * ε') * (A' : ℤ)) := by
    have hs : ε * ε' = 1 ∨ ε * ε' = -1 := by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
    rcases hs with hs | hs <;> rw [hs]
    · simpa using hA''
    · simpa using hA''
  have he : (2:ℤ)^m * A = (ε * ε') * A' := by linarith
  rw [he] at hev
  exact (Int.not_even_iff_odd.mpr hodd) hev

/-! ### The excess Prop and Half-Atom -/

/-- **Run excess vanishes** (named Prop, not asserted): for every unit twist, at a fine enough scale,
some choice of one run per column leaves a vanishing share of the near sites outside it.  By
`two_anchors_coincidence` the sites outside are runs stacked on another run of their column, each
pair an integer coincidence.  Stronger than `HalfAtom` (`halfAtom_of_runExcessVanishes`); for
the exact resets the excess is the background below the reset row, of share `O(3^(-r))`.

**REFUTED** (lap 17, 2026-12-06): `TwistDualReset.not_runExcessVanishes`.  The dual reset
(`c 2^k ≡ A` with `A 2^t = 3^J + ρ`, `ρ` small) has two runs stacked in each column of a block,
anchored at rows `k` and `k + t`, and for every choice of one run per column more than
`#sites / 400` near sites lie outside it, at every scale along cutoffs.  The statement is kept
(frozen) as the record of the refuted route; the surviving forms are the budget statements
`TwistStack.stack_le`, `TwistLongRuns.longSites_share_le` and `TwistLongRuns.ShortRunsVanish`. -/
def RunExcessVanishes : Prop :=
  ∀ d : ℕ → Fin 3, d 0 ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
    ∃ g : ℕ → ℕ × Bool,
      ((nearSites (digitsVal d (height N)) N r \ mainSites (digitsVal d (height N)) N r g).card
        : ℝ) ≤ ε * (sites 2 3 N Set.univ).card

/-- The twist with first digit `d 0 ≠ 0` is a unit. -/
private theorem digitsVal_mod_three (d : ℕ → Fin 3) {B : ℕ} (hB : 1 ≤ B) :
    digitsVal d B % 3 = d 0 := by
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  unfold digitsVal
  rw [Finset.sum_range_succ']
  have h : ∑ i ∈ Finset.range B, (d (i+1) : ℕ) * 3^(i+1) =
      3 * ∑ i ∈ Finset.range B, (d (i+1) : ℕ) * 3^i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, pow_zero, mul_one, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (d 0).isLt

/-- `(N+1)(N-3) ≤ 4 #sites`. -/
private theorem card_sites_lower (N : ℕ) :
    ((N:ℝ) + 1) * ((N:ℝ) - 3) ≤ 4 * ((sites 2 3 N Set.univ).card : ℝ) := by
  have h1 := le_two_mul_card_sites N
  have h2 := half_le_height N
  have h2' : N ≤ 2 * height N + 1 := by omega
  have h1r : ((N:ℝ) + 1) * (height N : ℝ) ≤
      2 * ((sites 2 3 N Set.univ).card : ℝ) + ((N:ℝ) + 1) := by
    exact_mod_cast h1
  have h2r : (N:ℝ) ≤ 2 * (height N : ℝ) + 1 := by exact_mod_cast h2'
  nlinarith [mul_le_mul_of_nonneg_left h2r (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]

/-- **Half-Atom fails only through stacked runs**: if one run per column carries all but a
vanishing share of the near sites, every limit of every unit twist has mass at most `1/2` at `0`.
The premise is false (`TwistDualReset.not_runExcessVanishes`), so this edge proves nothing about
`HalfAtom`; the run ceiling `mainSites_card_le` it rests on is unconditional. -/
@[blueprint (title := "Half-Atom follows if one run per column carries all but a vanishing share")]
theorem halfAtom_of_runExcessVanishes (h : RunExcessVanishes) : HalfAtom := by
  intro d hd ε hε
  obtain ⟨r, hr, hev⟩ := h d hd (ε/2) (by positivity)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (⌈8/ε⌉₊ + 3)] with N hN hNe
  obtain ⟨g, hg⟩ := hN
  have hN2 : 2 ≤ N := by omega
  have hH : 1 ≤ height N := by
    apply Nat.le_log_of_pow_le (by decide)
    calc 3^1 ≤ 2^2 := by norm_num
      _ ≤ 2^N := Nat.pow_le_pow_right (by norm_num) hN2
  have hd' : (d 0 : ℕ) ≠ 0 := fun h0 => hd (Fin.ext (by simp [h0]))
  have hc : ¬ 3 ∣ digitsVal d (height N) := by
    rw [Nat.dvd_iff_mod_eq_zero, digitsVal_mod_three d hH]
    exact hd'
  have h1 := nearSites_card_le_runs _ N r hc g
  have h1r : 2 * ((nearSites (digitsVal d (height N)) N r).card : ℝ) ≤
      ((sites 2 3 N Set.univ).card : ℝ) + 2 * ((N:ℝ) + 1) +
        2 * ((nearSites (digitsVal d (height N)) N r \
          mainSites (digitsVal d (height N)) N r g).card : ℝ) := by
    exact_mod_cast h1
  have hS := card_sites_lower N
  have hNe' : 8/ε + 3 ≤ (N:ℝ) := by
    have h5 := Nat.le_ceil (8/ε)
    have h6 : ((⌈8/ε⌉₊ + 3 : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hNe
    push_cast at h6
    linarith
  -- `2(N+1) ≤ ε #sites`, from `#sites ≥ (N+1)(N-3)/4` and `N - 3 ≥ 8/ε`
  have hsmall : 2 * ((N:ℝ) + 1) ≤ ε * ((sites 2 3 N Set.univ).card : ℝ) := by
    have h7 : 8 ≤ ε * ((N:ℝ) - 3) := by
      have := mul_le_mul_of_nonneg_left (by linarith : 8/ε ≤ (N:ℝ) - 3) hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]
  nlinarith

end NormalNumbers.ConjecturePoolDigits.TwistRuns
