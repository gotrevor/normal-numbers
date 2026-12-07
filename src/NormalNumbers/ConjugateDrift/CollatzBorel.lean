/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.Abstract
import NormalNumbers.SeqDefs
import NormalNumbers.Counting
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Collatz-Borel: the `3x + 1` expansion of an algebraic number

The binary expansion and the `3x + 1` parity sequence are two *numeration systems* on the 2-adic
integers `ℤ₂`: both read one binary digit per step, and both are conjugate to the full shift.
Put the classical statements about the first next to the conjectures about the second.

| | binary shift `x ↦ (x - x₀)/2` | `3x + 1` map `x ↦ x/2 ∣ (3x + 1)/2` |
|---|---|---|
| rational `x` | expansion eventually periodic (theorem) | parity sequence eventually periodic (the Collatz conjecture without cycle uniqueness, for `ℤ`; the Lagarias periodicity conjecture for `ℚ ∩ ℤ₂`) |
| rational `x`, unconditionally | never normal | **never normal** (`not_normal_of_int_orbit`, covering every rational with odd denominator through the `3x + d` form) |
| algebraic irrational `x` | normal (Borel's conjecture, 2-adic form) | **normal** (`AlgebraicDichotomy 3`; the instance `SqrtSeventeenCollatzNormal`) |

So one statement, `AlgebraicDichotomy q` ("the orbit of an algebraic 2-adic integer repeats or its
parity sequence is normal"), has the no-divergence half of the Collatz conjecture as its rational
case (`threeX_noDivergence_of_dichotomy`, proved from the drift lemma) and a Borel-type normality
statement as its irrational case (`sqrt17_of_dichotomy`).

**Why the rational case is forced and the irrational one is not.**  For a rational start the
orbit lives in a lattice `(1/d)ℤ ⊂ ℝ`, so a non-repeating orbit has real size tending to infinity
and the drift lemma bounds the odd-step frequency below by `log 2 / log 3 > 1/2`.  For `√17 ∈ ℤ₂`
the orbit `(3ᵏ √17 + c) / 2ⁿ` is integral at one prime above 2 and has size `2ⁿ` at the other, so
the total drift is positive and the lemma is silent.  That is the same place-by-place bookkeeping
as base 2 on `ℤ[√2]` (`Parallels.lean`).

**Numerics** (`experiments/conjugate_drift/collatz_borel.py`, 200 000 steps, exact 2-adic
arithmetic, prediction registered first).  For `q = 3` and `q = 5`: `±√17`, `√-7` and a
pseudo-random 2-adic integer have every word of length `≤ 6` within `3.2σ` of `2^{-len}`.
Controls that had to fail and did: the integers `27`, `7` and the rational `1/5` under `q = 3`
(`|z| > 1000`).  Under `q = 5` the integer `7` passes, as the divergence heuristic predicts.

**Weight.**  Elementary theorems plus two conjecture nodes.  The unconditional theorem is the
classical drift remark in frequency form, joined to "periodic is not normal".  Nothing here moves
the Collatz conjecture or Borel's conjecture; the content is that both are cases of one statement
about one map, split by rationality.
-/

namespace NormalNumbers.ConjugateDrift.CollatzBorel

open Filter Topology Function

/-- `o` is an orbit of the accelerated `qx + d` map with itinerary `b`: an even step
(`b k = false`) halves, an odd step (`b k = true`) sends `x` to `(q x + d) / 2`.  Written without
division, so it makes sense in `ℤ`, in `ℤ_[2]`, and in any ring where `2` is not a unit.  For odd
`q` and `d` the itinerary is forced: `b k` is the parity of `o k`. -/
def IsOrbit {R : Type*} [CommRing R] (q d : R) (o : ℕ → R) (b : ℕ → Bool) : Prop :=
  ∀ k, 2 * o (k + 1) = if b k then q * o k + d else o k

/-- The itinerary as a base-2 digit sequence. -/
def bits (b : ℕ → Bool) : ℕ → ℕ := fun k => (b k).toNat

/-- Non-vacuity anchor: `1 → 2 → 1` is a `3x + 1` orbit with itinerary `1, 0, 1, 0, …`. -/
theorem isOrbit_one_two :
    IsOrbit (3 : ℤ) 1 (fun k => if k % 2 = 0 then 1 else 2) (fun k => decide (k % 2 = 0)) := by
  intro k
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h' : (k + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (k + 1) % 2 = 0 := by omega
    simp [h, h']

/-- **Drift in frequency form.**  A non-repeating integer orbit of `qx + d` has odd-step lower
frequency at least `log 2 / log q`.

English proof: an injective sequence in `ℤ` has `|o k| → ∞`.  From the orbit
relation, `|o (k + 1)| ≤ g k * |o k| + |d| / 2` with `g k = q / 2` on odd steps and `1 / 2` on
even steps.  `Abstract.drift_of_tendsto` (with `m = 1/2`) gives
`∑_{k < n} log (g k) ≥ -ε' n` eventually.  The sum equals `c n * log q - n * log 2` where `c n`
is the number of odd steps before `n`; divide by `log q > 0`. -/
theorem oddFreq_of_injective (q : ℕ) (hq : 2 ≤ q) (d : ℤ) (o : ℕ → ℤ) (b : ℕ → Bool)
    (horb : IsOrbit (q : ℤ) d o b) (hinj : Injective o) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      (Real.log 2 / Real.log q - ε) * n ≤
        (((Finset.range n).filter (fun k => b k = true)).card : ℝ) := by
  intro ε hε
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hlq : 0 < Real.log q := Real.log_pos hq1
  have hq0 : (0 : ℝ) < q := by linarith
  -- `|o k| → ∞`
  have hti : Tendsto o atTop (atBot ⊔ atTop) := by
    rw [← Int.cofinite_eq, ← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
  have habs : Tendsto (fun z : ℤ => |z|) (atBot ⊔ atTop) atTop :=
    tendsto_abs_atBot_atTop.sup tendsto_abs_atTop_atTop
  have htend : Tendsto (fun k => |(o k : ℝ)|) atTop atTop := by
    have := (tendsto_intCast_atTop_iff (R := ℝ)).mpr (habs.comp hti)
    simpa [Function.comp, Int.cast_abs] using this
  set g : ℕ → ℝ := fun k => if b k then (q : ℝ) / 2 else 1 / 2 with hg
  have hgm : ∀ k, (1 / 2 : ℝ) ≤ g k := by
    intro k; simp only [hg]; split_ifs <;> linarith
  have hstep : ∀ k, |(o (k + 1) : ℝ)| ≤ g k * |(o k : ℝ)| + |(d : ℝ)| / 2 := by
    intro k
    have h := horb k
    simp only [hg]
    cases hb : b k
    · simp only [hb, Bool.false_eq_true, if_false] at h ⊢
      have h' : (2 : ℝ) * o (k + 1) = o k := by exact_mod_cast h
      have : (o (k + 1) : ℝ) = o k / 2 := by linarith
      rw [this, abs_div, abs_two]; have := abs_nonneg (d : ℝ); linarith
    · simp only [hb, if_true] at h ⊢
      have h' : (2 : ℝ) * o (k + 1) = q * o k + d := by exact_mod_cast h
      have : (o (k + 1) : ℝ) = (q * o k + d) / 2 := by linarith
      rw [this, abs_div, abs_two]
      have := abs_add_le ((q : ℝ) * o k) d
      rw [abs_mul, abs_of_pos hq0] at this
      linarith
  obtain ⟨N, hN⟩ := drift_of_tendsto _ g (|(d : ℝ)| / 2) (1 / 2) (by norm_num) hgm hstep
    htend (ε * Real.log q) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hsum : ∑ k ∈ Finset.range n, Real.log (g k) =
      (((Finset.range n).filter (fun k => b k = true)).card : ℝ) * Real.log q -
        n * Real.log 2 := by
    have : ∀ k, Real.log (g k) =
        Real.log q * (if b k = true then 1 else 0) - Real.log 2 := by
      intro k; simp only [hg]
      split_ifs <;> simp [Real.log_div, hq0.ne', Real.log_inv]
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have h1 := hN n hn
  rw [hsum] at h1
  have key : (Real.log 2 / Real.log q - ε) * n * Real.log q =
      n * Real.log 2 - ε * Real.log q * n := by
    field_simp
  have : (Real.log 2 / Real.log q - ε) * n * Real.log q ≤
      (((Finset.range n).filter (fun k => b k = true)).card : ℝ) * Real.log q := by
    rw [key]; linarith
  exact le_of_mul_le_mul_right this hlq

/-- For odd `q` and `d` an integer orbit that repeats has an eventually periodic itinerary.

English proof: parity forces `b k` (`b k = false` makes `o k` even,
`b k = true` makes `q * o k + d` even, hence `o k` odd), and `2` is cancellable, so `o (k + 1)`
and `b k` are functions of `o k`.  If `o m = o n` with `m < n` then by induction
`o (m + j) = o (n + j)` and `b (m + j) = b (n + j)`. -/
theorem itinerary_periodic_of_not_injective (q d : ℤ) (hq : Odd q) (hd : Odd d) (o : ℕ → ℤ)
    (b : ℕ → Bool) (horb : IsOrbit q d o b) (hinj : ¬ Injective o) :
    ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k := by
  have hb : ∀ k, b k = decide (Odd (o k)) := by
    intro k
    have h := horb k
    cases hbk : b k
    · rw [hbk] at h; simp only [Bool.false_eq_true, if_false] at h
      have : Even (o k) := ⟨o (k + 1), by omega⟩
      simp [Int.not_odd_iff_even.mpr this]
    · rw [hbk] at h; simp only [if_true] at h
      have he : Even (q * o k + d) := ⟨o (k + 1), by omega⟩
      have : Odd (o k) := by
        by_contra hc
        rw [Int.not_odd_iff_even] at hc
        exact (Int.not_even_iff_odd.mpr ((hc.mul_left q).add_odd hd)) he
      simp [this]
  have hf : ∀ k, o (k + 1) = (if Odd (o k) then q * o k + d else o k) / 2 := by
    intro k
    have h := horb k
    rw [hb k] at h
    by_cases ho : Odd (o k) <;> simp only [ho, decide_true, decide_false, if_true,
      if_false, Bool.false_eq_true] at h ⊢ <;> omega
  have hrep : ∀ i j, o i = o j → ∀ t, o (i + t) = o (j + t) := by
    intro i j hij t
    induction t with
    | zero => simpa using hij
    | succ t ih => rw [← Nat.add_assoc, ← Nat.add_assoc, hf, hf, ih]
  have main : ∀ i j, i < j → o i = o j → ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k := by
    intro i j hlt hij
    refine ⟨i, j - i, by omega, fun k hk => ?_⟩
    have := hrep i j hij (k - i)
    rw [hb, hb, show k + (j - i) = j + (k - i) by omega, ← this,
      show i + (k - i) = k by omega]
  unfold Injective at hinj
  push Not at hinj
  obtain ⟨i, j, hij, hne⟩ := hinj
  rcases lt_or_gt_of_ne hne with h | h
  · exact main i j h hij
  · exact main j i h hij.symm

/-- An eventually periodic binary sequence is not normal.

English proof: with preperiod `m` and period `p`, a window of length `L`
starting at `k ≥ m` is determined by `(k - m) % p`, so at most `p` words of length `L` occur at
positions `≥ m`.  Take `L` with `2 ^ L > p`: some word `w` of length `L` occurs at no position
`≥ m`, so its count is at most `m` and its frequency tends to `0 ≠ 2⁻ᴸ`. -/
theorem not_normal_of_eventually_periodic (b : ℕ → Bool) (m p : ℕ) (hp : 0 < p)
    (hper : ∀ k ≥ m, b (k + p) = b k) : ¬ IsNormalSequence 2 (bits b) := by
  intro hN
  set s := bits b with hs
  have hper' : ∀ t k, m ≤ k → b (k + t * p) = b k := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro k hk
      rw [show k + (t + 1) * p = (k + t * p) + p by ring, hper _ (by omega), ih k hk]
  let W : ℕ → List ℕ := fun i => (List.range p).map (fun j => s (i + j))
  have hW : ∀ i ≥ m, W i = W (m + (i - m) % p) := by
    intro i hi
    simp only [W, hs, bits]
    refine List.map_congr_left (fun j _ => ?_)
    have : i + j = (m + (i - m) % p + j) + ((i - m) / p) * p := by
      have := Nat.div_add_mod (i - m) p
      rw [Nat.mul_comm] at this
      omega
    rw [this, hper' _ _ (by omega)]
  -- all binary words of length `p`
  let A : Finset (List ℕ) :=
    (Finset.univ : Finset (Fin p → Fin 2)).image (fun f => List.ofFn (fun i => (f i : ℕ)))
  have hA : A.card = 2 ^ p := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro f g hfg
      have := List.ofFn_injective hfg
      funext i
      exact Fin.ext (congrFun this i)
  let S : Finset (List ℕ) := (Finset.range p).image (fun j => W (m + j))
  have hS : S.card < A.card := by
    rw [hA]
    exact lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) (Nat.lt_two_pow_self)
  obtain ⟨w, hwA, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hwA
  set w := List.ofFn (fun i => (f i : ℕ)) with hw
  have hwlen : w.length = p := by simp [hw]
  have hwne : w ≠ [] := by
    intro h; have := congrArg List.length h; rw [hwlen] at this; simp at this; omega
  have hwd : ∀ d ∈ w, d < 2 := by
    intro d hd
    rw [hw, List.mem_ofFn] at hd
    obtain ⟨i, rfl⟩ := hd
    exact (f i).isLt
  -- no match at positions `≥ m`
  have hno : ∀ i ≥ m, ¬ MatchesAt s w i := by
    intro i hi hm
    apply hwS
    have : w = W i := by
      apply List.ext_getElem
      · simp [W, hwlen]
      · intro j h1 h2
        have := hm j h1
        simp only [W, List.getElem_map, List.getElem_range]
        rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
        rfl
    rw [this, hW i hi]
    exact Finset.mem_image.mpr ⟨(i - m) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩
  have hcount : ∀ n, countOccurrences w ((List.range n).map s) ≤ m := by
    intro n
    refine (card_filter_matchesAt_le s w hwne n).1.trans ?_
    calc ((Finset.range n).filter (MatchesAt s w)).card
        ≤ (Finset.range m).card := by
          apply Finset.card_le_card
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]
          by_contra hc
          exact hno i (by omega) hi.2
      _ = m := Finset.card_range m
  have hlim := hN w hwne hwd
  have h0 : Tendsto (fun n => (countOccurrences w ((List.range n).map s) : ℝ) / n)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun n : ℕ => (m : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hm
    gcongr
    exact_mod_cast hcount n
  have := tendsto_nhds_unique hlim h0
  have hpos : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ w.length := by positivity
  exact (inv_pos.mpr hpos).ne' this

/-- **No rational is `3x + 1`-normal.**  The parity sequence of an integer orbit of `3x + d`
(`d` odd) is never normal.  Taking `d` to be the denominator, this covers the `3x + 1` parity
sequence of every rational with odd denominator.

English proof: if `o` is not injective the itinerary is eventually periodic
(`itinerary_periodic_of_not_injective`), hence not normal
(`not_normal_of_eventually_periodic`).  If `o` is injective, `oddFreq_of_injective` with `q = 3`
and `ε = (log 2 / log 3 - 1/2) / 2 > 0` keeps the frequency of the word `[1]` above
`1/2 + ε` eventually, so it does not tend to `1/2`; the count of the word `[1]` in
`(List.range n).map (bits b)` is the number of `k < n` with `b k = true`. -/
theorem not_normal_of_int_orbit (d : ℤ) (hd : Odd d) (o : ℕ → ℤ) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ) d o b) : ¬ IsNormalSequence 2 (bits b) := by
  by_cases hinj : Injective o
  · intro hN
    have horb' : IsOrbit ((3 : ℕ) : ℤ) d o b := by simpa using horb
    have hgap : (1 : ℝ) / 2 < Real.log 2 / Real.log 3 := by
      have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      rw [lt_div_iff₀ h3]
      have : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    set δ := Real.log 2 / Real.log 3 - 1 / 2 with hδ
    have hδ0 : 0 < δ := by linarith
    obtain ⟨N, hN'⟩ := oddFreq_of_injective 3 (by norm_num) d o b horb' hinj (δ / 2)
      (by positivity)
    have hcnt : ∀ n, (countOccurrences [1] ((List.range n).map (bits b)) : ℝ) =
        (((Finset.range n).filter (fun k => b k = true)).card : ℝ) := by
      intro n
      rw [countOccurrences_range_map]
      suffices hset : (Finset.range (n + 1)).filter
          (fun i => i + [1].length ≤ n ∧ MatchesAt (bits b) [1] i) =
          (Finset.range n).filter (fun k => b k = true) by rw [hset]
      ext i
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      simp only [MatchesAt, List.length_singleton]
      constructor
      · rintro ⟨-, h1, h2⟩
        have := h2 0 (by norm_num)
        refine ⟨by omega, ?_⟩
        simp only [Nat.add_zero, bits, List.getD_cons_zero] at this
        cases hbi : b i <;> simp_all
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, by omega, fun j hj => ?_⟩
        obtain rfl : j = 0 := by omega
        simp [bits, h2]
    have hlim := hN [1] (by simp) (by simp)
    simp only [List.length_singleton, pow_one, Nat.cast_ofNat] at hlim
    have hev : ∀ᶠ n : ℕ in atTop,
        (countOccurrences [1] ((List.range n).map (bits b)) : ℝ) / n < 1 / 2 + δ / 2 :=
      hlim.eventually (gt_mem_nhds (by norm_num; linarith))
    obtain ⟨N', hN''⟩ := eventually_atTop.mp hev
    have hn := hN'' (max (N + 1) N') (le_max_right _ _)
    have hc := hN' (max (N + 1) N') (by omega)
    rw [hcnt] at hn
    have hpos : (0 : ℝ) < (max (N + 1) N' : ℕ) := by
      have : 0 < max (N + 1) N' := by omega
      exact_mod_cast this
    rw [div_lt_iff₀ hpos] at hn
    have : Real.log 2 / Real.log 3 - δ / 2 = 1 / 2 + δ / 2 := by rw [hδ]; ring
    rw [Nat.cast_ofNat, this] at hc
    linarith
  · obtain ⟨m, p, hp, hper⟩ :=
      itinerary_periodic_of_not_injective 3 d (by decide) hd o b horb hinj
    exact not_normal_of_eventually_periodic b m p hp hper

/-- **Open node (Collatz-Borel dichotomy).**  The `qx + 1` orbit of an algebraic 2-adic integer
either repeats or has a normal parity sequence.

For `q = 3` the rational case is the no-divergence half of the Collatz
conjecture together with the Lagarias periodicity conjecture; the irrational case is a Borel-type
statement supported by the numerics in the module docstring.  For `q = 5` the rational case says
divergent `5x + 1` orbits have normal parity (the strengthening of
`Parallels.FiveXDivergentGeneric` from one digit to all words).  No proof
mechanism in any case. -/
def AlgebraicDichotomy (q : ℕ) : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (q : ℤ_[2]) 1 o b → IsAlgebraic ℤ (o 0) →
    ¬ Injective o ∨ IsNormalSequence 2 (bits b)

/-- **Edge: the dichotomy at `q = 3` gives Collatz without divergence.**  Every integer `3x + 1`
orbit repeats.

English proof: cast the orbit into `ℤ_[2]` (the relation is preserved by the
ring homomorphism, and an integer is algebraic over `ℤ`).  The dichotomy gives either a repeat,
which pulls back because `ℤ → ℤ_[2]` is injective, or a normal itinerary, which
`not_normal_of_int_orbit` (with `d = 1`) forbids. -/
theorem threeX_noDivergence_of_dichotomy (h : AlgebraicDichotomy 3) (o : ℕ → ℤ) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ) 1 o b) : ¬ Injective o := by
  intro hinj
  have horb' : IsOrbit ((3 : ℕ) : ℤ_[2]) 1 (fun k => (o k : ℤ_[2])) b := by
    intro k
    have h := congrArg (Int.cast : ℤ → ℤ_[2]) (horb k)
    cases hb : b k <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
      push_cast at h ⊢ <;> exact h
  have halg : IsAlgebraic ℤ ((o 0 : ℤ) : ℤ_[2]) := by
    simpa [algebraMap_int_eq, eq_intCast] using isAlgebraic_algebraMap (R := ℤ) (A := ℤ_[2]) (o 0)
  rcases h _ b horb' halg with h1 | h1
  · exact h1 (Int.cast_injective.comp hinj)
  · exact not_normal_of_int_orbit 1 odd_one o b horb h1

/-- A repeating orbit starts at a rational point: in a characteristic-zero domain, if an orbit
of `qx + d` (integers `q`, `d`, with `q` odd) repeats, then `D * o 0 = c` for integers `D ≠ 0`,
`c`.

English proof: by induction `2 ^ k * o k = q ^ t * o 0 + e` for some `t ≤ k`
and integer `e` (the number of odd steps and the accumulated constant).  If `o m = o n`, `m < n`,
then `2 ^ n * (q ^ t * o 0 + e) = 2 ^ m * (q ^ t' * o 0 + e')` after multiplying the two
identities across, i.e. `(2 ^ n * q ^ t - 2 ^ m * q ^ t') * o 0 = 2 ^ m * e' - 2 ^ n * e`.  The
integer coefficient is nonzero: `q` is odd and `n > m`, so the two terms have different 2-adic
valuations. -/
theorem rational_of_not_injective {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (q d : ℤ) (hq : Odd q) (o : ℕ → R) (b : ℕ → Bool)
    (horb : IsOrbit (q : R) (d : R) o b) (hinj : ¬ Injective o) :
    ∃ D c : ℤ, D ≠ 0 ∧ (D : R) * o 0 = (c : R) := by
  have hlin : ∀ k, ∃ (t : ℕ) (e : ℤ), (2 : R) ^ k * o k = ((q ^ t : ℤ) : R) * o 0 + (e : R) := by
    intro k
    induction k with
    | zero => exact ⟨0, 0, by simp⟩
    | succ k ih =>
      obtain ⟨t, e, he⟩ := ih
      have h := horb k
      cases hb : b k
      · simp only [hb, Bool.false_eq_true, if_false] at h
        refine ⟨t, e, ?_⟩
        rw [pow_succ, mul_assoc, h, he]
      · simp only [hb, if_true] at h
        refine ⟨t + 1, q * e + 2 ^ k * d, ?_⟩
        rw [pow_succ, mul_assoc, h]
        push_cast at he ⊢
        linear_combination (q : R) * he
  have main : ∀ m n, m < n → o m = o n → ∃ D c : ℤ, D ≠ 0 ∧ (D : R) * o 0 = (c : R) := by
    intro m n hmn hmo
    obtain ⟨t, e, he⟩ := hlin m
    obtain ⟨t', e', he'⟩ := hlin n
    refine ⟨2 ^ n * q ^ t - 2 ^ m * q ^ t', 2 ^ m * e' - 2 ^ n * e, ?_, ?_⟩
    · intro h0
      have h1 : (2 : ℤ) ^ m * (2 ^ (n - m) * q ^ t) = 2 ^ m * q ^ t' := by
        rw [← mul_assoc, ← pow_add, show m + (n - m) = n by omega]; linarith
      have h2 := mul_left_cancel₀ (pow_ne_zero m (two_ne_zero)) h1
      have hev : Even ((2 : ℤ) ^ (n - m) * q ^ t) :=
        (Int.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
      rw [h2] at hev
      exact (Int.not_even_iff_odd.mpr (hq.pow)) hev
    · have key : (2 : R) ^ n * ((2 : R) ^ m * o m) = (2 : R) ^ m * ((2 : R) ^ n * o n) := by
        rw [hmo]; ring
      rw [he, he'] at key
      push_cast at key ⊢
      linear_combination key
  unfold Injective at hinj
  push Not at hinj
  obtain ⟨i, j, hij, hne⟩ := hinj
  rcases lt_or_gt_of_ne hne with h | h
  · exact main i j h hij
  · exact main j i h hij.symm

/-- **Open node (the first irrational instance).**  The `3x + 1` parity sequence of a 2-adic
square root of `17` is normal.  Numerics in the module docstring; no proof
mechanism. -/
def SqrtSeventeenCollatzNormal : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b → o 0 ^ 2 = 17 →
    IsNormalSequence 2 (bits b)

/-- **Edge: the dichotomy gives the irrational instance.**

English proof: `o 0` is a root of `X ^ 2 - 17`, so it is algebraic over `ℤ`.
If the orbit repeated, `rational_of_not_injective` (with `R = ℤ_[2]`, `q = 3`, `d = 1`) would
give `D * o 0 = c` with `D ≠ 0`; squaring, `17 * D ^ 2 = c ^ 2` in `ℤ_[2]`, hence in `ℤ`
(the cast is injective), which is impossible because `17` is not a rational square.  So the
dichotomy's second branch holds. -/
theorem sqrt17_of_dichotomy (h : AlgebraicDichotomy 3) : SqrtSeventeenCollatzNormal := by
  intro o b horb h17
  have halg : IsAlgebraic ℤ (o 0) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 17, Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, h17]; simp
  have horb' : IsOrbit ((3 : ℕ) : ℤ_[2]) 1 o b := by simpa using horb
  rcases h o b horb' halg with h1 | h1
  · exfalso
    obtain ⟨D, c, hD, hc⟩ := rational_of_not_injective (R := ℤ_[2]) 3 1 (by decide) o b
      (by simpa using horb) h1
    have hsq : ((17 * D ^ 2 : ℤ) : ℤ_[2]) = ((c ^ 2 : ℤ) : ℤ_[2]) := by
      push_cast; rw [← hc, ← h17]; ring
    have hZ : 17 * D ^ 2 = c ^ 2 := Int.cast_injective hsq
    have hirr : Irrational (Real.sqrt 17) := by
      have := Nat.Prime.irrational_sqrt (p := 17) (by norm_num)
      simpa using this
    set r : ℚ := c / D
    have hr : ((r : ℝ)) ^ 2 = 17 := by
      have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
      have hZ' : (17 : ℝ) * D ^ 2 = c ^ 2 := by exact_mod_cast hZ
      simp only [r]; push_cast
      field_simp
      linarith
    apply hirr
    refine ⟨|r|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hr]
  · exact h1

/-- Non-vacuity anchor: `ℤ_[2]` contains a square root of `17`.

English proof: Hensel's lemma for `X ^ 2 - 17` at `a = 1`:
`‖1 - 17‖ = 2⁻⁴ < 2⁻² = ‖2‖ ^ 2`. -/
theorem exists_sqrt_seventeen : ∃ s : ℤ_[2], s ^ 2 = 17 := by
  have h16 : ‖((16 : ℤ_[2]))‖ = (2 : ℝ) ^ (-4 : ℤ) := by
    have := PadicInt.norm_p_pow (p := 2) 4
    norm_num at this ⊢
    exact this
  have h2 : ‖((2 : ℤ_[2]))‖ = (2 : ℝ)⁻¹ := by
    have := PadicInt.norm_p (p := 2)
    norm_num at this ⊢
    exact this
  set F : Polynomial ℤ_[2] := Polynomial.X ^ 2 - Polynomial.C 17 with hF
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := 2) (F := F) (a := 1)
    (by
      have e1 : Polynomial.aeval (1 : ℤ_[2]) F = -16 := by
        rw [hF, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; simp; norm_num
      have e2 : Polynomial.aeval (1 : ℤ_[2]) (Polynomial.derivative F) = 2 := by
        rw [hF]; simp; norm_num
      rw [e1, e2, norm_neg, h16, h2]
      norm_num)
  refine ⟨z, ?_⟩
  rw [hF, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hz
  simp at hz
  linear_combination hz

/-- Non-vacuity anchor: every 2-adic integer starts a `qx + d` orbit when `q` and `d` are odd.

English proof: an element of `ℤ_[2]` whose image in `ZMod 2` is zero is `2 * y`
for some `y`.  For `x` with residue `0` take `b = false`; for residue `1` the element
`q * x + d` has residue `1 + 1 = 0`, take `b = true`.  This gives a step function
`ℤ_[2] → ℤ_[2] × Bool`; iterate it. -/
theorem exists_orbit (q d : ℤ) (hq : Odd q) (hd : Odd d) (x : ℤ_[2]) :
    ∃ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), o 0 = x ∧ IsOrbit (q : ℤ_[2]) (d : ℤ_[2]) o b := by
  have hdiv : ∀ y : ℤ_[2], PadicInt.toZMod y = 0 → ∃ z, 2 * z = y := by
    intro y hy
    have : y ∈ RingHom.ker (PadicInt.toZMod : ℤ_[2] →+* ZMod 2) := hy
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    obtain ⟨z, hz⟩ := this
    exact ⟨z, by rw [hz]; norm_num⟩
  have hodd : ∀ z : ℤ, Odd z → ((z : ℤ) : ZMod 2) = 1 := by
    intro z hz
    obtain ⟨k, rfl⟩ := hz
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide]; simp
  have hstep : ∀ y : ℤ_[2], (∃ z, 2 * z = y) ∨ (∃ z, 2 * z = (q : ℤ_[2]) * y + d) := by
    intro y
    have h01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    rcases h01 (PadicInt.toZMod y) with h | h
    · exact Or.inl (hdiv y h)
    · right; apply hdiv
      rw [map_add, map_mul, map_intCast, map_intCast, h, hodd q hq, hodd d hd]; decide
  classical
  let F : ℤ_[2] → ℤ_[2] × Bool := fun y =>
    if h : ∃ z, 2 * z = y then (h.choose, false)
    else ((hstep y).resolve_left h |>.choose, true)
  have hF : ∀ y, 2 * (F y).1 = if (F y).2 then (q : ℤ_[2]) * y + d else y := by
    intro y
    by_cases h : ∃ z, 2 * z = y
    · simp only [F, dif_pos h, Bool.false_eq_true, if_false]; exact h.choose_spec
    · simp only [F, dif_neg h, if_true]; exact ((hstep y).resolve_left h).choose_spec
  refine ⟨fun k => (fun y => (F y).1)^[k] x, fun k => (F ((fun y => (F y).1)^[k] x)).2, rfl, ?_⟩
  intro k
  simp only
  rw [Function.iterate_succ_apply']
  exact hF _

end NormalNumbers.ConjugateDrift.CollatzBorel
