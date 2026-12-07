/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveWindowData0
import NormalNumbers.SqrtTwoRoutes.FiveWindowData1
import NormalNumbers.SqrtTwoRoutes.FiveWindowData2
import NormalNumbers.SqrtTwoRoutes.FiveWindowData3

/-!
# Five local counts on one finite window: the `11` count of `3x` is not needed

Sharpens
`LocalWindow.window_member` by dropping the pair statistic of `3x`.  Certificates:
`experiments/trio_components/chain_certs.py` (per key: one global potential on 416 keys; on the
other 96 keys one potential per maximal chain of cyclic strongly-connected components, the mask
being the chain's components plus all transient cells), emitted by `five_window_emit.py`, which
re-checks them exactly.

* **`five_window`** (every real `x`, every `N`, every `T ≥ 43`): if over the starts `[N, N + T)`
  the one-counts of `x, 3x, 5x` are within `T / 200` of `T / 2` and the overlapping `11` counts of
  `x` and `5x` are within `T / 200` of `T / 4`, then one fixed member of `x, 3x, 5x` has all eight
  triples starting in the CLOSED interval `[N, N + T]`.  `five_window_100`: tolerance `1 / 100`,
  `T ≥ 75`.  `five_window_core`: any tolerance `1 / D` and length `L` meeting
  `D span < L (D slope - cost)` for every certificate of the key.
* **Covering** (`cover`): every path of allowed cells of length `T + 1`, the terminal cell
  included, lies inside one mask of its key: for multi-mask keys a closed automaton over states
  (cell, set of masks containing the path so far) whose states are never empty.
* Controls: `all_ok_teeth` (raising the first slope of key `0` by one breaks its check);
  `p1_needed` (a genuine cell path of `T = 331` steps for key `(0, 2, 1)`, every cell allowed, with
  the three one-counts and the pair counts of `3x` and `5x` within `T / 200`, while the pair count
  of `x` is `65` against `T / 4 ≈ 82.75`: the theorem fails with the `11` count of `x` replaced by
  that of `3x`).

**Weight.**  A finite-window sufficient condition, one statistic fewer than `LocalWindow`, with a
shorter window (`43` against `81` at `1 / 200`).  The numerics in `window_observables.py` put the
sharp tolerance of the six-count theorem at `1 / 62`; this file proves only the stated tolerances.
Not known for `√2`: none of the five window frequencies is established for `√2` (OPEN).
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveWindow

open NormalNumbers TriplePin TrioMaximalComponents UniversalEscapeWord
open DepthOneKeys hiding allowed
open BalanceDrift (centered dm nx step_bit)
open LocalWindow (pairM allowed winOnes winPairs pdm)

/-! ## Lookup and the kernel checks -/

/-- The 32 blocks. -/
def blocks : List (List KeyData) :=
  [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10,
   block11, block12, block13, block14, block15, block16, block17, block18, block19, block20,
   block21, block22, block23, block24, block25, block26, block27, block28, block29, block30,
   block31]

/-- The data of key `i`. -/
def keyData (i : ℕ) : KeyData := (blocks.getD (i / 16) []).getD (i % 16) default

theorem all_ok : ∀ i < 512, (keyData i).ok i = true := by
  intro i hi
  have hk : ∀ k < 32, blockOK (blocks.getD k []) k = true := fun k hk =>
    match k, hk with
    | 0, _ => ok0
    | 1, _ => ok1
    | 2, _ => ok2
    | 3, _ => ok3
    | 4, _ => ok4
    | 5, _ => ok5
    | 6, _ => ok6
    | 7, _ => ok7
    | 8, _ => ok8
    | 9, _ => ok9
    | 10, _ => ok10
    | 11, _ => ok11
    | 12, _ => ok12
    | 13, _ => ok13
    | 14, _ => ok14
    | 15, _ => ok15
    | 16, _ => ok16
    | 17, _ => ok17
    | 18, _ => ok18
    | 19, _ => ok19
    | 20, _ => ok20
    | 21, _ => ok21
    | 22, _ => ok22
    | 23, _ => ok23
    | 24, _ => ok24
    | 25, _ => ok25
    | 26, _ => ok26
    | 27, _ => ok27
    | 28, _ => ok28
    | 29, _ => ok29
    | 30, _ => ok30
    | 31, _ => ok31
    | k + 32, h => absurd h (by omega)
  have h := hk (i / 16) (by omega)
  simp only [blockOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h2 := h.2 (i % 16) (by omega)
  rwa [show 16 * (i / 16) + i % 16 = i by omega] at h2

/-- **Teeth**: raising the first slope of key `0` by one breaks its check. -/
theorem all_ok_teeth :
    (let c := (keyData 0).certs.getD 0 default; ({ c with slope := c.slope + 1 } : FCert).check 0)
      = false := by
  decide +kernel

/-! ## Certificate lemmas -/

theorem FCert.check_head {i : ℕ} {c : FCert} (h : c.check i = true) :
    0 < c.slope ∧ 200 * (c.span : ℤ) < 43 * (200 * c.slope - c.cost) ∧
      100 * (c.span : ℤ) < 75 * (100 * c.slope - c.cost) := by
  simp only [FCert.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem FCert.check_span {i : ℕ} {c : FCert} (h : c.check i = true) {v : ℕ} (hv : v < 120)
    (hA : allowed i v = true) (hM : c.inM v = true) : c.pot v ≤ c.span := by
  simp only [FCert.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 v hv
  simp only [hA, hM, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at this
  exact this.1

theorem FCert.check_edge {i : ℕ} {c : FCert} (h : c.check i = true) {v b : ℕ} (hv : v < 120)
    (hb : b < 2) (hA : allowed i v = true) (hM : c.inM v = true)
    (hA' : allowed i (nx v b) = true) (hM' : c.inM (nx v b) = true) :
    c.pot (nx v b) - c.pot v ≤ c.score v - c.slope := by
  simp only [FCert.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 v hv
  simp only [hA, hM, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true, List.mem_range] at this
  have := this.2 b hb
  simpa [hA', hM'] using this

theorem FCert.pot_nonneg (c : FCert) (v : ℕ) : 0 ≤ c.pot v := by unfold FCert.pot; positivity

/-! ## The covering automaton -/

theorem memMask_lt (cs : List FCert) (v : ℕ) : memMask cs v < 2 ^ cs.length := by
  induction cs with
  | nil => simp [memMask]
  | cons c cs ih =>
    simp only [memMask, List.length_cons, pow_succ]
    split_ifs <;> omega

theorem memMask_bit {cs : List FCert} {v j : ℕ} (h : (memMask cs v).testBit j = true) :
    ∃ c, cs[j]? = some c ∧ c.inM v = true := by
  induction cs generalizing j with
  | nil => simp [memMask] at h
  | cons c cs ih =>
    cases j with
    | zero =>
      refine ⟨c, rfl, ?_⟩
      simp only [memMask, Nat.testBit_zero, decide_eq_true_eq] at h
      by_contra hc
      simp [hc] at h
    | succ j =>
      rw [memMask, Nat.testBit_add_one] at h
      have : ((if c.inM v = true then 1 else 0) + 2 * memMask cs v) / 2 = memMask cs v := by
        split_ifs <;> omega
      rw [this] at h
      obtain ⟨c', h1, h2⟩ := ih h
      exact ⟨c', by simpa using h1, h2⟩

/-- **Covering.**  Every path of allowed cells `f 0, ..., f T` (`nx` steps) lies inside one mask
of its key. -/
theorem cover {i : ℕ} (hok : (keyData i).ok i = true) {f : ℕ → ℕ} {T : ℕ}
    (hlt : ∀ k, f k < 120) (hstep : ∀ k < T, ∃ b < 2, f (k + 1) = nx (f k) b)
    (hA : ∀ k ≤ T, allowed i (f k) = true) :
    ∃ c ∈ (keyData i).certs, ∀ k ≤ T, c.inM (f k) = true := by
  set d := keyData i
  simp only [KeyData.ok, Bool.and_eq_true] at hok
  have hc := hok.2
  unfold KeyData.coverOK at hc
  split_ifs at hc with hE
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
    obtain ⟨hlen, hall⟩ := hc
    refine ⟨d.certs.getD 0 default, ?_, fun k hk => ?_⟩
    · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    · have := hall (f k) (hlt k)
      simpa [hA k hk] using this
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
    obtain ⟨⟨hlen, hstart⟩, hclose⟩ := hc
    let S : ℕ → ℕ := fun k => Nat.rec (memMask d.certs (f 0))
      (fun k s => s &&& memMask d.certs (f (k + 1))) k
    have hS0 : S 0 = memMask d.certs (f 0) := rfl
    have hSs : ∀ k, S (k + 1) = S k &&& memMask d.certs (f (k + 1)) := fun _ => rfl
    have hS16 : ∀ k, S k < 16 := by
      intro k
      induction k with
      | zero =>
        rw [hS0]
        exact lt_of_lt_of_le (memMask_lt _ _) (by
          calc 2 ^ d.certs.length ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hlen
            _ = 16 := by norm_num)
      | succ k ih => rw [hSs]; exact lt_of_le_of_lt Nat.and_le_left ih
    have inv : ∀ k ≤ T, d.has (16 * f k + S k) = true ∧ ∀ j, (S k).testBit j = true →
        ∃ c, d.certs[j]? = some c ∧ ∀ k' ≤ k, c.inM (f k') = true := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨?_, fun j hj => ?_⟩
        · have := hstart (f 0) (hlt 0)
          simpa [hA 0 (by omega), hS0] using this
        · obtain ⟨c, h1, h2⟩ := memMask_bit (hS0 ▸ hj)
          exact ⟨c, h1, fun k' hk' => by rwa [show k' = 0 by omega]⟩
      | succ k ih =>
        obtain ⟨hh, hb⟩ := ih (by omega)
        refine ⟨?_, fun j hj => ?_⟩
        · obtain ⟨b, hb2, e⟩ := hstep k (by omega)
          have hs := hclose (16 * f k + S k) (by have := hlt k; have := hS16 k; omega)
          simp only [hh, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
            List.all_eq_true, List.mem_range] at hs
          have q1 : (16 * f k + S k) / 16 = f k := by have := hS16 k; omega
          have q2 : (16 * f k + S k) % 16 = S k := by have := hS16 k; omega
          rw [q1, q2] at hs
          have := hs.2 b hb2
          rw [← e] at this
          simpa [hA (k + 1) hk, hSs] using this
        · rw [hSs, Nat.testBit_and, Bool.and_eq_true] at hj
          obtain ⟨c, h1, h2⟩ := hb j hj.1
          obtain ⟨c', h1', h2'⟩ := memMask_bit hj.2
          rw [h1] at h1'
          cases h1'
          refine ⟨c, h1, fun k' hk' => ?_⟩
          rcases Nat.lt_or_ge k' (k + 1) with h | h
          · exact h2 k' (by omega)
          · rwa [show k' = k + 1 by omega]
    obtain ⟨hh, hb⟩ := inv T le_rfl
    have hs := hclose (16 * f T + S T) (by have := hlt T; have := hS16 T; omega)
    simp only [hh, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    have q2 : (16 * f T + S T) % 16 = S T := by have := hS16 T; omega
    rw [q2] at hs
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hs.1
    obtain ⟨c, h1, h2⟩ := hb j hj
    exact ⟨c, List.mem_of_getElem? h1, h2⟩

/-! ## The window theorem -/

/-- The window score is the weighted centered five local counts. -/
theorem sum_score (c : FCert) (x : ℝ) (N T : ℕ) :
    ∑ t ∈ Finset.range T, c.score (cell x (N + t)) =
      c.w1 * (2 * (winOnes ((1 : ℕ) * x) N T : ℤ) - T) +
        c.w3 * (2 * (winOnes ((3 : ℕ) * x) N T : ℤ) - T) +
        c.w5 * (2 * (winOnes ((5 : ℕ) * x) N T : ℤ) - T) +
        c.p1 * (4 * (winPairs ((1 : ℕ) * x) N T : ℤ) - T) +
        c.p5 * (4 * (winPairs ((5 : ℕ) * x) N T : ℤ) - T) := by
  have hp : ∀ m, (m = 1 ∨ m = 3 ∨ m = 5) → ∑ t ∈ Finset.range T, pairM m (cell x (N + t)) =
      4 * (winPairs ((m : ℕ) * x) N T : ℤ) - T := fun m hm => by
    simp only [LocalWindow.pairM_cell hm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      LocalWindow.winPairs_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  simp only [FCert.score, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [BalanceDrift.sum_centered (by norm_num), BalanceDrift.sum_centered (by norm_num),
    BalanceDrift.sum_centered (by norm_num), hp 1 (by norm_num), hp 5 (by norm_num),
    LocalWindow.winOnes_eq (by norm_num), LocalWindow.winOnes_eq (by norm_num),
    LocalWindow.winOnes_eq (by norm_num)]

/-- **The window contradiction** for one certificate whose mask holds the whole window, at
tolerance `1 / D` with `D span < L (D slope - cost)` and `T ≥ L`. -/
theorem cert_core {i : ℕ} {c : FCert} (hc : c.check i = true) {x : ℝ} {N T : ℕ} {D L : ℝ}
    (hD : 0 < D) (hL0 : 0 < L) (hL : (L : ℝ) ≤ T)
    (hcon : D * (c.span : ℝ) < L * (D * c.slope - c.cost))
    (hA : ∀ n, N ≤ n → n ≤ N + T → allowed i (cell x n) = true)
    (hM : ∀ n, N ≤ n → n ≤ N + T → c.inM (cell x n) = true)
    (hf : ∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) → |(winOnes ((m : ℕ) * x) N T : ℝ) - T / 2| ≤ T / D)
    (hp : ∀ m : ℕ, (m = 1 ∨ m = 5) → |(winPairs ((m : ℕ) * x) N T : ℝ) - T / 4| ≤ T / D) :
    False := by
  have hstep : ∀ j < T, c.pot (cell x (N + (j + 1))) - c.pot (cell x (N + j)) ≤
      c.score (cell x (N + j)) - c.slope := by
    intro j hj
    obtain ⟨b, hb, e⟩ := step_bit x (N + j)
    rw [show N + (j + 1) = N + j + 1 by ring, e]
    exact c.check_edge hc (cell_bounds x _).2.2 hb (hA _ (by omega) (by omega))
      (hM _ (by omega) (by omega)) (by rw [← e]; exact hA _ (by omega) (by omega))
      (by rw [← e]; exact hM _ (by omega) (by omega))
  have ht := LocalWindow.telescope_lt (fun j => c.score (cell x (N + j)))
    (fun j => c.pot (cell x (N + j))) c.slope T hstep
  have h0 : c.pot (cell x (N + 0)) ≤ c.span :=
    c.check_span hc (cell_bounds x _).2.2 (hA _ (by omega) (by omega)) (hM _ (by omega) (by omega))
  have h1 := c.pot_nonneg (cell x (N + T))
  rw [sum_score] at ht
  have htR : ((c.slope : ℤ) : ℝ) * T - c.span ≤
      (c.w1 : ℝ) * (2 * (winOnes ((1 : ℕ) * x) N T : ℝ) - T) +
        c.w3 * (2 * (winOnes ((3 : ℕ) * x) N T : ℝ) - T) +
        c.w5 * (2 * (winOnes ((5 : ℕ) * x) N T : ℝ) - T) +
        c.p1 * (4 * (winPairs ((1 : ℕ) * x) N T : ℝ) - T) +
        c.p5 * (4 * (winPairs ((5 : ℕ) * x) N T : ℝ) - T) := by
    have hz : (c.slope : ℤ) * T - c.span ≤
        c.w1 * (2 * (winOnes ((1 : ℕ) * x) N T : ℤ) - T) +
          c.w3 * (2 * (winOnes ((3 : ℕ) * x) N T : ℤ) - T) +
          c.w5 * (2 * (winOnes ((5 : ℕ) * x) N T : ℤ) - T) +
          c.p1 * (4 * (winPairs ((1 : ℕ) * x) N T : ℤ) - T) +
          c.p5 * (4 * (winPairs ((5 : ℕ) * x) N T : ℤ) - T) := by linarith
    exact_mod_cast hz
  have bnd : ∀ (w : ℤ) (k s : ℝ), 0 < k → |s - T / k| ≤ T / D →
      (w : ℝ) * (k * s - T) ≤ |(w : ℝ)| * (k * (T / D)) := by
    intro w k s hk hs
    calc (w : ℝ) * (k * s - T) ≤ |(w : ℝ) * (k * s - T)| := le_abs_self _
      _ = |(w : ℝ)| * (k * |s - T / k|) := by
          rw [abs_mul, show k * s - (T : ℝ) = k * (s - T / k) by field_simp, abs_mul,
            abs_of_pos hk]
      _ ≤ |(w : ℝ)| * (k * (T / D)) := by gcongr
  have := bnd c.w1 2 _ (by norm_num) (hf 1 (by norm_num))
  have := bnd c.w3 2 _ (by norm_num) (hf 3 (by norm_num))
  have := bnd c.w5 2 _ (by norm_num) (hf 5 (by norm_num))
  have := bnd c.p1 4 _ (by norm_num) (hp 1 (by norm_num))
  have := bnd c.p5 4 _ (by norm_num) (hp 5 (by norm_num))
  have hcost : ((c.cost : ℤ) : ℝ) = 2 * (|(c.w1 : ℝ)| + |(c.w3 : ℝ)| + |(c.w5 : ℝ)|) +
      4 * (|(c.p1 : ℝ)| + |(c.p5 : ℝ)|) := by simp [FCert.cost]
  have hmain : (c.slope : ℝ) * T - c.span ≤ c.cost * (T / D) := by
    push_cast at htR; rw [hcost]; nlinarith
  have hpos : 0 < D * (c.slope : ℝ) - c.cost := by
    have : (0 : ℝ) ≤ D * c.span := by positivity
    exact pos_of_mul_pos_right (lt_of_le_of_lt this hcon) hL0.le
  have hfin : D * ((c.slope : ℝ) * T - c.span) ≤ c.cost * T := by
    have := mul_le_mul_of_nonneg_left hmain hD.le
    rw [show D * (c.cost * (T / D)) = c.cost * T by field_simp] at this
    exact this
  have : L * (D * c.slope - c.cost) ≤ T * (D * c.slope - c.cost) :=
    mul_le_mul_of_nonneg_right hL hpos.le
  nlinarith

/-- The conclusion: one member of `x, 3x, 5x` has all eight triples starting in `[N, N + T]`. -/
def Member (x : ℝ) (N T : ℕ) : Prop :=
  (∀ t < 8, ∃ n, N ≤ n ∧ n ≤ N + T ∧ OccursAt 2 x (word3 t) n) ∨
    (∀ t < 8, ∃ n, N ≤ n ∧ n ≤ N + T ∧ OccursAt 2 (3 * x) (word3 t) n) ∨
    (∀ t < 8, ∃ n, N ≤ n ∧ n ≤ N + T ∧ OccursAt 2 (5 * x) (word3 t) n)

/-- **Five window counts, any certified tolerance.**  If every certificate of every key meets
`D span < L (D slope - cost)` and `T ≥ L`, the five counts within `T / D` force `Member`. -/
theorem five_window_core {x : ℝ} {N T : ℕ} {D L : ℝ} (hD : 0 < D) (hL0 : 0 < L)
    (hL : (L : ℝ) ≤ T)
    (hcon : ∀ i < 512, ∀ c ∈ (keyData i).certs, D * (c.span : ℝ) < L * (D * c.slope - c.cost))
    (hf : ∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) → |(winOnes ((m : ℕ) * x) N T : ℝ) - T / 2| ≤ T / D)
    (hp : ∀ m : ℕ, (m = 1 ∨ m = 5) → |(winPairs ((m : ℕ) * x) N T : ℝ) - T / 4| ≤ T / D) :
    Member x N T := by
  by_contra h
  obtain ⟨i, hi, hA⟩ := LocalWindow.key_of_missing h
  have hok := all_ok i hi
  obtain ⟨c, hcm, hM⟩ := cover hok (f := fun k => cell x (N + k)) (T := T)
    (fun k => (cell_bounds x _).2.2)
    (fun k _ => by
      obtain ⟨b, hb, e⟩ := step_bit x (N + k)
      exact ⟨b, hb, by simpa [add_assoc] using e⟩)
    (fun k hk => hA _ (by omega) (by omega))
  have hcc : c.check i = true := by
    simp only [KeyData.ok, Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.1 c hcm
  refine cert_core hcc hD hL0 hL (hcon i hi c hcm) hA (fun n h1 h2 => ?_) hf hp
  have := hM (n - N) (by omega)
  rwa [show N + (n - N) = n by omega] at this

/-- The per-certificate constants, read off the kernel checks. -/
theorem certs_con {i : ℕ} (hi : i < 512) {c : FCert} (hc : c ∈ (keyData i).certs) :
    200 * (c.span : ℤ) < 43 * (200 * c.slope - c.cost) ∧
      100 * (c.span : ℤ) < 75 * (100 * c.slope - c.cost) := by
  have hok := all_ok i hi
  simp only [KeyData.ok, Bool.and_eq_true, List.all_eq_true] at hok
  exact (FCert.check_head (hok.1 c hc)).2

/-- **Five window counts at tolerance `1/200`, `T ≥ 43`** (no `11` count of `3x`). -/
theorem five_window {x : ℝ} {N T : ℕ} (hT : 43 ≤ T)
    (hf : ∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) →
      |(winOnes ((m : ℕ) * x) N T : ℝ) - T / 2| ≤ T / 200)
    (hp : ∀ m : ℕ, (m = 1 ∨ m = 5) → |(winPairs ((m : ℕ) * x) N T : ℝ) - T / 4| ≤ T / 200) :
    Member x N T :=
  five_window_core (D := 200) (L := 43) (by norm_num) (by norm_num) (by exact_mod_cast hT)
    (fun i hi c hc => by exact_mod_cast (certs_con hi hc).1) hf hp

/-- **Five window counts at tolerance `1/100`, `T ≥ 75`.** -/
theorem five_window_100 {x : ℝ} {N T : ℕ} (hT : 75 ≤ T)
    (hf : ∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) →
      |(winOnes ((m : ℕ) * x) N T : ℝ) - T / 2| ≤ T / 100)
    (hp : ∀ m : ℕ, (m = 1 ∨ m = 5) → |(winPairs ((m : ℕ) * x) N T : ℝ) - T / 4| ≤ T / 100) :
    Member x N T :=
  five_window_core (D := 100) (L := 75) (by norm_num) (by norm_num) (by exact_mod_cast hT)
    (fun i hi c hc => by exact_mod_cast (certs_con hi hc).2) hf hp

/-! ## Control: the pair count of `x` cannot be traded for that of `3x` -/

/-- A cell path for key `(0, 2, 1)` (`x, 3x, 5x` miss `000, 010, 001`), `T = 331` steps
(`window_witness.py`). -/
def p1Path : List ℕ := [
   17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34,
   68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17,
   34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68,
   17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34,
   68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 34, 68, 17, 35, 70, 20,
   40, 80, 41, 83, 47, 95, 71, 22, 44, 88, 56, 112, 104, 88, 56, 112, 104, 88, 56, 112,
   104, 88, 56, 113, 107, 95, 70, 20, 40, 80, 41, 83, 47, 95, 70, 20, 40, 80, 41, 83,
   47, 95, 71, 22, 44, 88, 56, 112, 104, 88, 56, 112, 104, 88, 56, 112, 104, 88, 56, 113,
   107, 95, 70, 20, 40, 80, 41, 83, 47, 95, 70, 20, 40, 80, 41, 83, 47, 95, 71, 22,
   44, 88, 56, 112, 104, 88, 56, 112, 104, 88, 56, 112, 104, 88, 56, 113, 107, 95, 70, 20,
   40, 80, 41, 83, 47, 95, 70, 20, 40, 80, 41, 83, 47, 95, 71, 22, 44, 88, 56, 112,
   104, 88, 56, 112, 104, 88, 56, 112, 104, 88, 56, 113, 107, 95, 70, 20, 40, 80, 41, 83,
   47, 95, 70, 20, 40, 81, 42, 84, 48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24,
   48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24,
   48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24,
   48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24,
   48, 96, 72, 24, 48, 96, 72, 24, 48, 96, 72, 24]

/-- **Control**: a genuine cell path of `T = 331` steps, all cells allowed for key `(0, 2, 1)`.
Its one-counts `165, 164, 166` and the pair counts of `3x` and `5x`, `83, 83`, are within
`T / 200` of `T / 2` and `T / 4`; the pair count of `x` is `65`.  So `five_window` fails with the
`11` count of `x` replaced by that of `3x` (at this length and tolerance). -/
theorem p1_needed :
    p1Path.length = 332 ∧
    (List.range 331).all (fun j => p1Path.getD (j + 1) 0 == nx (p1Path.getD j 0) 0 ||
      p1Path.getD (j + 1) 0 == nx (p1Path.getD j 0) 1) = true ∧
    p1Path.all (fun v => allowed (64 * 0 + 8 * 2 + 1) v) = true ∧
    LocalWindow.onesOn 1 p1Path = 165 ∧ LocalWindow.onesOn 3 p1Path = 164 ∧
    LocalWindow.onesOn 5 p1Path = 166 ∧ LocalWindow.pairsOn 3 p1Path = 83 ∧
    LocalWindow.pairsOn 5 p1Path = 83 ∧ LocalWindow.pairsOn 1 p1Path = 65 := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.FiveWindow
