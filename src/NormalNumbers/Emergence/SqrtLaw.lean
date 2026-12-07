/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Walsh
import NormalNumbers.RealDefs
import NormalNumbers.ConjugateDrift.CollatzBorel

/-!
# The square-root law: one ladder for Liouville, `√2`, and `3x + 1`

For a binary sequence `s` and a finite offset set `S`, the parity character
`χ_S(n) = ∏_{i ∈ S} (-1)^{s (n + i)}` (`Walsh.parityChar`) has partial sums `A_S(N)`.
Three rungs, each a statement about the size of `A_S(N)`:

| rung | statement | Liouville `λ` | binary digits of `√2` | `3x + 1` parity of 2-adic `√17` |
|---|---|---|---|---|
| simple normality | `A_{0}(N) = o(N)` | the prime number theorem | open | open |
| normality | `A_S(N) = o(N)` for all `S ≠ ∅` | Chowla's conjecture (`chowla_iff_normal`) | Borel's conjecture | Collatz-Borel (`CollatzBorel.SqrtSeventeenCollatzNormal`) |
| square-root law | `A_S(N) = O(N^θ)` for all `S ≠ ∅`, `θ > 1/2` (`SqrtCancel`) | at `S = {0}`: the Riemann hypothesis (`rh_of_sqrtCancel`, through Landau's equivalence as a hypothesis) | `SqrtTwoSqrtLaw` | `CollatzSqrtLaw` |

So the Riemann hypothesis is the one-point instance, for the Liouville sequence, of the same
statement whose `o(N)` shadow for the digits of `√2` is Borel's conjecture.

**Why `1/2` is the end of the ladder** (`sqrt_floor`).  No binary sequence does better
uniformly: for every `s` and `N`, among the offset sets inside a window of length `L` with
`2 N ≤ 2 ^ L` some nonempty `S` has `A_S(N)² ≥ N / 2`.  This is Parseval for the Walsh
transform: `∑_{S ⊆ [0, L)} A_S(N)² = 2 ^ L · #{(n, m) : equal windows} ≥ 2 ^ L N`.  The exponent
in the Riemann hypothesis is the extremal one for this family of sums.

**Numerics** (`experiments/conjugate_drift/sqrt_law.py`, `N = 200 000`, all 31 nonempty
`S ⊆ [0, 5)`, prediction registered first): `max |A_S| / √N` is `2.38` for Liouville, `1.83` for
`√2`, `2.49` for the `3x + 1` parity of `√17`, `2.15` for a pseudo-random control.  Controls that
had to fail and did: binary Champernowne `27.6`, Thue-Morse `149`.

**Weight.**  A dictionary and a floor.  `chowla_iff_normal` is Sarnak's framing made exact
through the repo's Walsh criterion; `sqrt_floor` is a Parseval count; the three square-root laws
are open nodes with no mechanism, and the Liouville one is stronger than RH and Chowla together.
Nothing here moves any of the named conjectures.
-/

namespace NormalNumbers.Emergence

open Finset Filter Topology
open NormalNumbers.Walsh NormalNumbers.ConjugateDrift.CollatzBorel

/-- The Liouville function as a binary sequence: `(-1) ^ liouvilleBits n = λ (n + 1)`. -/
def liouvilleBits (n : ℕ) : ℕ := ArithmeticFunction.cardFactors (n + 1) % 2

/-- English proof: `liouville_apply` and `(-1) ^ (k % 2) = (-1) ^ k`. -/
theorem neg_one_pow_liouvilleBits (n : ℕ) :
    (-1 : ℝ) ^ liouvilleBits n = ((ArithmeticFunction.liouville (n + 1) : ℤ) : ℝ) := by
  rw [ArithmeticFunction.liouville_apply (Nat.succ_ne_zero n), liouvilleBits]
  push_cast
  rw [← Nat.mod_add_div (ArithmeticFunction.cardFactors (n + 1)) 2]
  rw [pow_add, pow_mul]
  simp [Nat.add_mul_mod_self_left]

/-- **Chowla's conjecture** (natural density, distinct shifts): every nontrivial autocorrelation
of the Liouville function has mean zero.  Open; believed true (the standard belief). -/
def Chowla : Prop :=
  ∀ S : Finset ℕ, S.Nonempty →
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      ∏ i ∈ S, ((ArithmeticFunction.liouville (n + 1 + i) : ℤ) : ℝ)) / N) atTop (𝓝 0)

/-- **Chowla's conjecture is the normality of the Liouville sequence.**

English proof: by `neg_one_pow_liouvilleBits`, the summand is
`Walsh.parityChar liouvilleBits S n`, so the statement is
`∀ S, S.Nonempty → Tendsto (parityMean liouvilleBits S) atTop (𝓝 0)`, which is
`Walsh.isNormalSequence_two_iff_parityMean` (`liouvilleBits m < 2` by `Nat.mod_lt`). -/
theorem chowla_iff_normal : Chowla ↔ IsNormalSequence 2 liouvilleBits := by
  have hpc : ∀ S n, parityChar liouvilleBits S n
      = ∏ i ∈ S, ((ArithmeticFunction.liouville (n + 1 + i) : ℤ) : ℝ) := by
    intro S n
    refine prod_congr rfl fun i _ => ?_
    rw [neg_one_pow_liouvilleBits, add_right_comm]
  rw [isNormalSequence_two_iff_parityMean liouvilleBits (fun m => Nat.mod_lt _ two_pos), Chowla]
  refine forall_congr' fun S => imp_congr_right fun _ => ?_
  have : parityMean liouvilleBits S = fun N : ℕ => (∑ n ∈ range N,
      ∏ i ∈ S, ((ArithmeticFunction.liouville (n + 1 + i) : ℤ) : ℝ)) / N := by
    funext N; simp only [parityMean, hpc]
  rw [this]

/-- **The square-root law** for a binary sequence: every nontrivial parity character has partial
sums `O(N ^ θ)` for every `θ > 1/2`. -/
def SqrtCancel (s : ℕ → ℕ) : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → ∀ θ : ℝ, 1 / 2 < θ →
    ∃ C : ℝ, ∀ N : ℕ, |∑ n ∈ range N, parityChar s S n| ≤ C * (N : ℝ) ^ θ

/-- The square-root law implies normality.

English proof: take `θ = 3/4`; `|parityMean s S N| ≤ C * N ^ (-(1/4)) → 0`
(squeeze); then `Walsh.isNormalSequence_two_iff_parityMean`. -/
theorem normal_of_sqrtCancel (s : ℕ → ℕ) (hs : ∀ m, s m < 2) (h : SqrtCancel s) :
    IsNormalSequence 2 s := by
  rw [isNormalSequence_two_iff_parityMean s hs]
  intro S hS
  obtain ⟨C, hC⟩ := h S hS (3 / 4) (by norm_num)
  have hlim : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop
    simpa using this.const_mul C
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun N => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  show |(∑ n ∈ range N, parityChar s S n) / N| ≤ _
  rw [abs_div, abs_of_pos hNr, div_le_iff₀ hNr]
  calc _ ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) := hC N
    _ = C * (N : ℝ) ^ (-(1 / 4 : ℝ)) * N := by
        rw [mul_assoc, ← Real.rpow_add_one hNr.ne']; norm_num

/-- **Landau's equivalence**, as a literature hypothesis: the Riemann hypothesis holds iff the
summatory Liouville function is `O(N ^ θ)` for every `θ > 1/2`.  (From
`∑ λ(n) n^{-s} = ζ(2s) / ζ(s)`: a bound `O(N ^ θ)` continues the right side to `Re s > θ`, where
`ζ(2s)` has no zeros, so `ζ` has none; the converse is the standard consequence of RH.) -/
def LandauLiouville : Prop :=
  RiemannHypothesis ↔ ∀ θ : ℝ, 1 / 2 < θ →
    ∃ C : ℝ, ∀ N : ℕ,
      |∑ n ∈ range N, ((ArithmeticFunction.liouville (n + 1) : ℤ) : ℝ)| ≤ C * (N : ℝ) ^ θ

/-- **Open node.**  The square-root law for the Liouville sequence (power-saving Chowla for every
fixed pattern).  No mechanism. -/
def LiouvilleSqrtLaw : Prop := SqrtCancel liouvilleBits

/-- **Edge: the Liouville square-root law contains the Riemann hypothesis** (its `S = {0}` case),
given Landau's equivalence.  English proof: `S = {0}`,
`parityChar liouvilleBits {0} n = λ (n + 1)` by `neg_one_pow_liouvilleBits`. -/
theorem rh_of_sqrtCancel (hL : LandauLiouville) (h : LiouvilleSqrtLaw) : RiemannHypothesis := by
  refine hL.mpr fun θ hθ => ?_
  obtain ⟨C, hC⟩ := h {0} (singleton_nonempty 0) θ hθ
  refine ⟨C, fun N => ?_⟩
  have := hC N
  simpa [parityChar, neg_one_pow_liouvilleBits] using this

/-- **Edge: it also contains Chowla's conjecture.**
English proof: `normal_of_sqrtCancel` and `chowla_iff_normal`. -/
theorem chowla_of_sqrtCancel (h : LiouvilleSqrtLaw) : Chowla := by
  exact chowla_iff_normal.mpr
    (normal_of_sqrtCancel liouvilleBits (fun m => Nat.mod_lt _ two_pos) h)

/-- **Open node.**  The square-root law for the binary digits of `√2` (a strong form of Borel's
conjecture).  Numerics in the module docstring; no mechanism. -/
def SqrtTwoSqrtLaw : Prop := SqrtCancel (digitOf 2 (Int.fract (Real.sqrt 2)))

/-- Edge to Borel's conjecture for `√2`. -/
theorem isNormal_sqrt_two_of_sqrtLaw (h : SqrtTwoSqrtLaw) : IsNormal 2 (Real.sqrt 2) := by
  exact normal_of_sqrtCancel (digitOf 2 (Int.fract (Real.sqrt 2))) (fun m => Nat.mod_lt _ two_pos) h

/-- **Open node.**  The square-root law for the `3x + 1` parity sequence of a 2-adic `√17`.
Numerics in the module docstring; no mechanism. -/
def CollatzSqrtLaw : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b → o 0 ^ 2 = 17 →
    SqrtCancel (bits b)

/-- Edge to the Collatz-Borel instance. -/
theorem collatzBorel_of_sqrtLaw (h : CollatzSqrtLaw) : SqrtSeventeenCollatzNormal := by
  intro o b ho h17
  exact normal_of_sqrtCancel _ (fun m => by unfold bits; cases b m <;> simp) (h o b ho h17)

/-- **The floor: nothing beats square-root cancellation uniformly.**  For every sequence, every
`N ≥ 1` and every window length `L` with `2 N ≤ 2 ^ L`, some nonempty offset set `S ⊆ [0, L)`
has `(∑_{n < N} χ_S(n))² ≥ N / 2`.

English proof: write `A S = ∑ n ∈ range N, parityChar s S n`.  Then
`∑ S ∈ (range L).powerset, (A S) ^ 2 = ∑ n, ∑ m, ∑ S, ∏ i ∈ S, e n m i` with
`e n m i = (-1) ^ (s (n + i) + s (m + i))`, and `∑ S ∈ powerset, ∏ i ∈ S, e i = ∏ i ∈ range L,
(1 + e i)` (`Finset.prod_one_add`), which is `≥ 0` always and `= 2 ^ L` when `n = m`.  So the
total is `≥ 2 ^ L * N`.  The term `S = ∅` is `N ^ 2 ≤ 2 ^ L * N / 2`.  The remaining
`2 ^ L - 1` terms sum to at least `2 ^ L * N / 2`, so one of them is at least `N / 2`
(otherwise the sum is `< 2 ^ L * N / 2`). -/
theorem sqrt_floor (s : ℕ → ℕ) (N L : ℕ) (hN : 0 < N) (hL : 2 * N ≤ 2 ^ L) :
    ∃ S : Finset ℕ, S ⊆ range L ∧ S.Nonempty ∧
      (N : ℝ) / 2 ≤ (∑ n ∈ range N, parityChar s S n) ^ 2 := by
  classical
  set A : Finset ℕ → ℝ := fun S => ∑ n ∈ range N, parityChar s S n with hA
  set e : ℕ → ℕ → ℕ → ℝ := fun n m i => (-1 : ℝ) ^ s (n + i) * (-1 : ℝ) ^ s (m + i)
  have he : ∀ n m i, 0 ≤ 1 + e n m i := by
    intro n m i
    simp only [e, ← pow_add]
    rcases neg_one_pow_eq_or ℝ (s (n + i) + s (m + i)) with h | h <;> rw [h] <;> norm_num
  have hpar : ∀ S, A S ^ 2 = ∑ n ∈ range N, ∑ m ∈ range N, ∏ i ∈ S, e n m i := by
    intro S
    simp only [A, sq, sum_mul_sum, parityChar, e, prod_mul_distrib]
  have htot : ∑ S ∈ (range L).powerset, A S ^ 2
      = ∑ n ∈ range N, ∑ m ∈ range N, ∏ i ∈ range L, (1 + e n m i) := by
    simp only [hpar, prod_one_add]
    rw [sum_comm]; refine sum_congr rfl fun n _ => ?_
    rw [sum_comm]
  have hlow : (2 : ℝ) ^ L * N ≤ ∑ S ∈ (range L).powerset, A S ^ 2 := by
    rw [htot]
    calc (2 : ℝ) ^ L * N = ∑ n ∈ range N, ∏ i ∈ range L, (1 + e n n i) := by
          have : ∀ n i, e n n i = 1 := by
            intro n i; simp only [e, ← pow_add, ← two_mul, pow_mul]; norm_num
          simp [this, mul_comm]; norm_num
      _ ≤ _ := by
          refine sum_le_sum fun n hn => ?_
          exact single_le_sum (f := fun m => ∏ i ∈ range L, (1 + e n m i))
            (fun m _ => prod_nonneg fun i _ => he n m i) hn
  by_contra hcon
  push Not at hcon
  have hemp : (∅ : Finset ℕ) ∈ (range L).powerset := empty_mem_powerset _
  rw [← add_sum_erase _ _ hemp] at hlow
  have hA0 : A ∅ ^ 2 = (N : ℝ) ^ 2 := by simp [A]
  have hrest : ∑ S ∈ ((range L).powerset).erase ∅, A S ^ 2
      ≤ (((range L).powerset).erase ∅).card * ((N : ℝ) / 2) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun S hS => ?_
    rw [mem_erase, mem_powerset] at hS
    exact (hcon S hS.2 (nonempty_iff_ne_empty.mpr hS.1)).le
  rw [card_erase_of_mem hemp, card_powerset, card_range] at hrest
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [Nat.cast_sub h1] at hrest
  have hLr : (2 : ℝ) * N ≤ 2 ^ L := by exact_mod_cast hL
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  push_cast at hrest
  rw [hA0] at hlow
  nlinarith

end NormalNumbers.Emergence
