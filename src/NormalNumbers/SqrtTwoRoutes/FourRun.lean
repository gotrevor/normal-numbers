/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BadEvent
import NormalNumbers.SqrtTwoRoutes.DyadicAtoms
import NormalNumbers.SqrtTwoRoutes.CircleExpansion
import Mathlib.Combinatorics.Colex

/-!
# The four-run assembly (piece 7)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

Part 1, bit sets: `pw s = Σ_{p ∈ s} 2^p`, `testBit_pw`, `Sep`, `fib_pw`, `fib_add_pw` (a legal
label plus a separated bit set it avoids, with neighbours, is legal), and `AvoidI` (bits of a
label avoid a run interval with its neighbours) with its closure lemmas.
Part 2, constants over a `Design` `D` (grid half-width `D.w`, batch positions `D.np`, net
radius `D.ρn`), with `L = m + 8`, `QQ = 2^(2L)`, block `WW = 2 D.w L`, threshold
`βb = 2^-(WW+12L+16)`, batch spacing `GG`, budgets `AA = D.np L · GG`, `BB`, `Ub`; `GridW D`
(every residue modulo an odd `h ≤ 2^(2L)` is `p g`, `g` legal below `2^WW`) and `GoodNet D`
(at `D.np L` good positions, legal labels reach every normalized target within `D.ρn L`).
Stored runs (`RunOK`: doubling phases from a residual `0 < |r| < 2^(WW+1) βb` that reaches size
`1`) and `State`: after `k` bad events, a coarse grid of denominator `P ≤ QQ^k`, error
`≤ k 2^WW βb`, labels below `2^(U-1)` avoiding every stored run, runs ordered and separated.

Part 3, `step`: from `State` with `k < 4`, either all batch positions are good (`GoodNet` plus
`CoarseGrid.lift` give `CoverR (U + AA)` of radius `D.ρn L + E`), or a bad position reduces to
an odd denominator `h ≤ QQ` (`BadEvent.reduce`), refines the grid
(`CompressedGrid.refineQW`) and stores a run whose end is predetermined by the quadratic norm
(`BadEvent.norm_lower`, `run_end`).

Part 4, `finish4`: after four bad events, atom `i < 2L` sits in bin `i/2` on run `lr i`
(bins of each parity use their own two runs), so atom bits are separated (`atom_sep`), avoid
the coarse labels, and flip for negative residuals (`signed_sum`); `DyadicAtoms.circle_net`
gives a `2^-L` net and the coarse grid absorbs the integer part: `CoverR U (2^-L + E)`.

Part 5: `cover_radius` (exact: `CoverR (Ub D L 4 + AA D L) (ρmax D L)`, and `ρmax D L ≤ 4·2^-L`
when `D.ρn L ≤ 2·2^-L`), `Ub_four` (`16 + 31 np GG + 15 BB` bits), `fibCoverAt_four_run`.
Instances: `dCub` (`ModGrid`, binary batch `goodNet_binary`): `fibCoverAt_poly`,
`FibCoverAt (256 (m+8)^3) m`; `dLog` (`CompressedGrid`, binary batch):
`fibCoverAt_quadlog`, `FibCoverAt (256 (m+8)^2 (log₂(2(m+8)) + 2)) m`; `dPk` (`CompressedGrid`,
thirteen circle packets `CircleExpansion.good_packets`, `13 (log₂(L+6) + 1)` positions, radius
`13/p`, `p` a Bertrand prime in `(2^(L+5), 2^(L+6)]`): `fibCoverAt_nearlin`,
`FibCoverAt (4096 (m+8) (log₂(2(m+8)) + 1)^2) m`.  Bridges `good_words`, `good_words_quadlog`,
`good_words_nearlin` to `AllPhasePell.Good m` witnesses.

POSITIVE (kernel, unconditional): `O(m log^2 m)`-rate fibbinary covering at `1/√2`, against the
exponential rate of `LinearCutoff.explicit_cover` / `fibCover_of_cover` and the
`BugeaudEvertseLines`-conditional rate of `RidoutCover`.  Scope: covering only, i.e. every
window of width `2^-(m+5)` contains some `F/√2 mod 1` with `F` fibbinary; nothing about the
digits of `√2` itself, and not the linear rate.

Phase abstraction: every part runs at a general phase denominator
`σ > 0` (`CoverR σ`, `GoodNet σ`, `State σ`, `PhaseCoverAt σ`); the ONE arithmetic input is
`BadEvent.NormLower σ` (the quadratic-norm lower bound `|X/σ - J| ≥ 1/(4X)`), used once in
`step`.  `phaseCoverAt_four_run`, `phaseCoverAt_poly`, `phaseCoverAt_quadlog`,
`phaseCoverAt_nearlin` are the generic forms; the `fibCoverAt_*` names are their `σ = √2`
instances (`BadEvent.normLower_sqrt2`, `fibCoverAt_iff`), statements unchanged.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourRun

open Finset FibCover ModGrid LegalPrefixDifferences

/-- The number with bit set `s`. -/
def pw (s : Finset ℕ) : ℕ := ∑ p ∈ s, 2 ^ p

theorem testBit_pw_iff (s : Finset ℕ) (i : ℕ) : (pw s).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, pw, Finset.toFinset_bitIndices_sum_two_pow]

theorem pw_bits (F : ℕ) : pw F.bitIndices.toFinset = F :=
  Finset.sum_toFinset_bitIndices_two_pow F

/-- No two adjacent positions. -/
def Sep (s : Finset ℕ) : Prop := ∀ p ∈ s, p + 1 ∉ s

theorem fib_pw {s : Finset ℕ} (hs : Sep s) : Fib (pw s) := by
  rw [Fib, fib_iff]
  intro i hi
  rw [testBit_pw_iff] at hi
  by_contra h
  rw [Bool.not_eq_false, testBit_pw_iff] at h
  exact hs i hi h

/-- **A legal label plus a separated bit set it avoids (with neighbours) is legal.** -/
theorem fib_add_pw {F : ℕ} (hF : Fib F) {s : Finset ℕ} (hs : Sep s)
    (hav : ∀ p ∈ s, F.testBit p = false ∧ F.testBit (p + 1) = false ∧
      ∀ q, q + 1 = p → F.testBit q = false) : Fib (F + pw s) := by
  set A := F.bitIndices.toFinset
  have hA : ∀ i, i ∈ A ↔ F.testBit i = true := fun i => by
    rw [List.mem_toFinset, Nat.mem_bitIndices]
  have hdisj : Disjoint A s := by
    rw [Finset.disjoint_left]
    intro i hiA his
    have := (hav i his).1; rw [(hA i).mp hiA] at this; exact absurd this (by simp)
  have hsum : F + pw s = pw (A ∪ s) := by
    have e : pw (A ∪ s) = pw A + pw s := by simp only [pw]; exact sum_union hdisj
    rw [e, pw_bits]
  rw [hsum]
  have hFi := (fib_iff F).mp hF
  apply fib_pw
  intro i hi hi1
  rcases mem_union.mp hi with hiA | his
  · rcases mem_union.mp hi1 with h1A | h1s
    · have := hFi i ((hA i).mp hiA); rw [(hA (i + 1)).mp h1A] at this; exact absurd this (by simp)
    · have := (hav (i + 1) h1s).2.2 i rfl; rw [(hA i).mp hiA] at this; exact absurd this (by simp)
  · rcases mem_union.mp hi1 with h1A | h1s
    · have := (hav i his).2.1; rw [(hA (i + 1)).mp h1A] at this; exact absurd this (by simp)
    · exact hs i his h1s

/-- The bits of `F` avoid the run interval `[n, T]` and its two neighbours. -/
def AvoidI (F n T : ℕ) : Prop := ∀ i, F.testBit i = true → i + 1 < n ∨ T + 1 < i

theorem avoidI_of_lt {F k n T : ℕ} (hF : F < 2 ^ k) (hk : k + 1 ≤ n) : AvoidI F n T := by
  intro i hi
  left
  have : i < k := by
    by_contra h
    push Not at h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) h))
    rw [hi] at this; exact absurd this (by simp)
  omega

theorem avoidI_block {C g u' n T : ℕ} (hC : AvoidI C n T) (hCu : C < 2 ^ u') (hT : T + 1 < u') :
    AvoidI (2 ^ u' * g + C) n T := by
  intro i hi
  rw [Nat.testBit_two_pow_mul_add _ hCu] at hi
  by_cases h : i < u'
  · rw [if_pos h] at hi; exact hC i hi
  · right; omega

/-! ### Part 2: constants, runs, the state after `k` bad events, and one step -/

/-- A four-run design: modular-grid half-width `w`, number `np` of good-batch positions, and
the radius `ρn` of the normalized net a good batch provides. -/
structure Design where
  w : ℕ → ℕ
  np : ℕ → ℕ
  ρn : ℕ → ℝ
  ρn_nonneg : ∀ L, 0 ≤ ρn L
  /-- Norm function: the phase obeys `BadEvent.NormLowerG σ ng` (`ng N = 2 + N` for
  bounded-type quadratic phases, `a + b N` under `NormLowerAB σ a b`). -/
  ng : ℕ → ℕ
  ng_mono : Monotone ng

section Constants

variable (σ : ℝ) (D : Design) (L : ℕ)

def bb : ℕ := 2 * L
def WW : ℕ := 2 * D.w L
def QQ : ℕ := 2 ^ bb L
noncomputable def βb : ℝ := (1 / 2) ^ (WW D L + 12 * L + 16)
def KK : ℕ := D.w L + 7 * L + 10
def GG : ℕ := WW D L + 14 * L + 22
def AA : ℕ := D.np L * GG D L
def BB : ℕ := WW D L + 4 * L + 6
def Ub : ℕ → ℕ
  | 0 => 1
  | k + 1 => (Ub k + AA D L) + D.ng (8 * L + (Ub k + AA D L)) + BB D L

/-- A stored run: denominator `Pr`, raw interval `[n, T]`, initial residual `r`. -/
structure Run where
  Pr : ℕ
  n : ℕ
  T : ℕ
  r : ℝ

def RunOK (R : Run) : Prop :=
  0 < R.Pr ∧ R.n ≤ R.T ∧
    (∀ i ≤ R.T - R.n, ∃ z : ℤ, (R.Pr : ℝ) * (2 ^ (R.n + i) / σ) = z + 2 ^ i * R.r) ∧
    0 < |R.r| ∧ |R.r| < 2 ^ (WW D L + 1) * βb D L ∧ 1 ≤ 2 ^ (R.T - R.n) * |R.r|

/-- The state after `k` bad events: fresh start `U`, coarse denominator `P`, error `E`. -/
def State (k U P : ℕ) (E : ℝ) (R : ℕ → Run) : Prop :=
  1 ≤ U ∧ U ≤ Ub D L k ∧ 0 < P ∧ P ≤ QQ L ^ k ∧ 0 ≤ E ∧ E ≤ k * (2 ^ WW D L * βb D L) ∧
    CoarseGrid.CoarseQ σ P E (U - 1) (fun F => ∀ ℓ < k, AvoidI F (R ℓ).n (R ℓ).T) ∧
    (∀ ℓ < k, RunOK σ D L (R ℓ) ∧ (R ℓ).Pr ∣ P ∧ P ≤ (R ℓ).Pr * QQ L ^ (k - 1 - ℓ) ∧
      (R ℓ).T + 2 ≤ U) ∧
    (∀ ℓ, ℓ + 1 < k → (R ℓ).T + 2 ≤ (R (ℓ + 1)).n)

/-- Every target within `ρ` (mod 1) of a legal label below `2^n`. -/
def CoverR (n : ℕ) (ρ : ℝ) : Prop :=
  ∀ x : ℝ, ∃ F : ℕ, F < 2 ^ n ∧ Fib F ∧ ∃ k : ℤ, |(F : ℝ) / σ - x - k| ≤ ρ

/-- `FibWitness.FibCoverAt` at phase denominator `σ`; `fibCoverAt_iff` is the case `σ = √2`. -/
def PhaseCoverAt (n m : ℕ) : Prop :=
  ∀ x : ℝ, ∃ F : ℕ, F < 2 ^ n ∧ FibWitness.Fib F ∧ ∃ k : ℤ,
    x ≤ (F : ℝ) / σ + k ∧ (F : ℝ) / σ + k ≤ x + 1 / 2 ^ (m + 5)

/-- An abstract modular grid of half-width `w`: every residue modulo an odd `h ≤ 2^(2L)` is
`p g` with `g` legal below `2^(2 D.w L)`. -/
def GridW : Prop := ∀ L h p : ℕ, Odd h → Nat.Coprime p h → h ≤ 2 ^ bb L →
  ∀ r : ZMod h, ∃ g : ℕ, Fib g ∧ g < 2 ^ WW D L ∧ ((p * g : ℕ) : ZMod h) = r

/-- A good-batch net: at `np L` good positions spaced `GG`, legal labels below `2^(np L · GG)`
reach every normalized target within `ρn L` (for `L ≥ 8`). -/
def GoodNet : Prop := ∀ L, 8 ≤ L → ∀ P N : ℕ, (∀ t < D.np L, ∀ q : ℤ, 1 ≤ q →
    q ≤ (QQ L : ℤ) → ∀ j : ℤ, βb D L ≤ |q * ((P : ℝ) * (2 ^ (N + 1 + t * GG D L) / σ)) - j|) →
  ∀ y : ℝ, ∃ F : ℕ, Fib F ∧ F < 2 ^ (D.np L * GG D L) ∧ ∃ k : ℤ,
    |(P : ℝ) * ((2 ^ (N + 1) * F : ℕ) / σ) - y - k| ≤ D.ρn L

end Constants

theorem fibCoverAt_iff (n m : ℕ) : FibWitness.FibCoverAt n m ↔ PhaseCoverAt √2 n m := Iff.rfl

variable {σ : ℝ} {D : Design}

theorem state_zero (D : Design) (L : ℕ) (R : ℕ → Run) : State σ D L 0 1 1 0 R := by
  refine ⟨le_rfl, by simp [Ub], one_pos, by simp, le_rfl, by simp, ?_,
    fun ℓ h => absurd h (by omega),
    fun ℓ h => absurd h (by omega)⟩
  exact CoarseGrid.coarseQ_one _ (fun ℓ h => absurd h (by omega))

theorem coarseQ_mono {P N N' : ℕ} {E : ℝ} {Q0 : ℕ → Prop} (h : CoarseGrid.CoarseQ σ P E N Q0)
    (hN : N ≤ N') : CoarseGrid.CoarseQ σ P E N' Q0 := fun r => by
  obtain ⟨F, h1, h2, h3, h4⟩ := h r
  exact ⟨F, lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hN), h2, h3, h4⟩

theorem βb_pos (D : Design) (L : ℕ) : 0 < βb D L := by unfold βb; positivity

theorem βb_lt_half (D : Design) (L : ℕ) : βb D L < 1 / 2 := by
  unfold βb
  calc (1 / 2 : ℝ) ^ (WW D L + 12 * L + 16) ≤ (1 / 2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ < 1 / 2 := by norm_num

/-! ### Part 3: one step (a good batch finishes, a bad position stores a run) -/

theorem QQ_pos (L : ℕ) : 0 < QQ L := by unfold QQ; positivity

theorem inv_βb (D : Design) (L : ℕ) : 1 / βb D L = 2 ^ (WW D L + 12 * L + 16) := by
  unfold βb; rw [one_div_pow, one_div_one_div]

/-- The multiplier bound feeding `GoodBatch.good_batch` with block size `KK D L`. -/
theorem hK_bound (D : Design) (L : ℕ) :
    ((QQ L : ℕ) : ℝ) * (1 / βb D L + 1) ≤ 2 * mask (KK D L) := by
  have hm := SwitchGrid.mask_bound (D.w L + 7 * L + 7) 1
  have hKK : D.w L + 7 * L + 7 + (1 + 1) / 2 + 2 = KK D L := by unfold KK; omega
  rw [hKK] at hm
  have h4 : 4 * 4 ^ (D.w L + 7 * L + 7) * 2 ^ 1 = 2 ^ (2 * L + (WW D L + 12 * L + 17)) := by
    have e1 : (4 : ℕ) ^ (D.w L + 7 * L + 7) = 2 ^ (2 * (D.w L + 7 * L + 7)) := by
      rw [pow_mul]; norm_num
    rw [e1]
    have e2 : 2 * L + (WW D L + 12 * L + 17) = 2 * (D.w L + 7 * L + 7) + 3 := by
      unfold WW; omega
    rw [e2, pow_add]; ring
  rw [h4] at hm
  have hm' : ((2 ^ (2 * L + (WW D L + 12 * L + 17)) : ℕ) : ℝ) ≤ 2 * mask (KK D L) := by
    exact_mod_cast hm
  refine le_trans ?_ hm'
  rw [inv_βb]
  have hQ : ((QQ L : ℕ) : ℝ) = 2 ^ (2 * L) := by unfold QQ bb; push_cast; ring
  rw [hQ]
  push_cast
  rw [pow_add (2 : ℝ) (2 * L)]
  have h1 : (1 : ℝ) ≤ 2 ^ (WW D L + 12 * L + 16) := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (WW D L + 12 * L + 17) = 2 * 2 ^ (WW D L + 12 * L + 16) := by
    rw [show WW D L + 12 * L + 17 = WW D L + 12 * L + 16 + 1 by ring, pow_succ]; ring
  rw [h2]
  have h3 : (0 : ℝ) < 2 ^ (2 * L) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h3.le

/-- **One step.**  From the state after `k < 4` bad events: either the next `L` batch positions
are all good, and a cover of radius `2^-L + L/(2(QQ+1)) + E` follows below `2^(U + AA)`; or some
batch position is bad, and its reduced denominator `h` refines the coarse grid, stores a new
run above the refinement block, and gives the state after `k + 1` bad events. -/
theorem step {L k U P : ℕ} {E : ℝ} {R : ℕ → Run} (hσ : 0 < σ)
    (hnorm : BadEvent.NormLowerG σ D.ng)
    (hG : GridW D) (hN : GoodNet σ D) (hL8 : 8 ≤ L)
    (hS : State σ D L k U P E R) (hk : k < 4) :
    CoverR σ (U + AA D L) (D.ρn L + E) ∨
      ∃ U' P' : ℕ, ∃ E' : ℝ, ∃ R' : ℕ → Run, State σ D L (k + 1) U' P' E' R' := by
  obtain ⟨hU1, hUb, hP0, hPQ, hE0, hEk, hC, hruns, hchain⟩ := hS
  by_cases hg : ∀ t < D.np L, ∀ q : ℤ, 1 ≤ q → q ≤ (QQ L : ℤ) → ∀ j : ℤ,
      βb D L ≤ |q * ((P : ℝ) * (2 ^ (U - 1 + 1 + t * GG D L) / σ)) - j|
  · left
    intro x
    obtain ⟨F, hF, hFf, k', hk'⟩ := CoarseGrid.lift hP0 (CoarseGrid.coarse_of_coarseQ hC)
      (fun F : {F : ℕ // Fib F ∧ F < 2 ^ (D.np L * GG D L)} => F.1) (fun F => F.2)
      (fun y => by
        obtain ⟨F, h1, h2, k, hk⟩ := hN L hL8 P (U - 1) hg y
        exact ⟨⟨F, h1, h2⟩, k, hk⟩) x
    refine ⟨F, ?_, hFf, k', ?_⟩
    · have : U - 1 + 1 + D.np L * GG D L = U + AA D L := by unfold AA; omega
      rwa [this] at hF
    · refine le_trans hk' ?_
      have hη : 0 ≤ D.ρn L := D.ρn_nonneg L
      have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP0
      have := div_le_self hη hP1
      linarith
  · right
    push Not at hg
    obtain ⟨t, htL, q, hq1, hqQ, j, hlt⟩ := hg
    obtain ⟨qn, hqn⟩ : ∃ qn : ℕ, (qn : ℤ) = q := ⟨q.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hqr : ((qn : ℕ) : ℝ) = (q : ℝ) := by rw [← hqn, Int.cast_natCast]
    have hqQn : qn ≤ QQ L := by omega
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (P : ℝ) * (2 ^ (U - 1 + 1 + t * GG D L) / σ) := ⟨_, rfl⟩
    rw [← hx] at hlt
    obtain ⟨v, h, p, n, hodd, hcop, hvh, hred⟩ := BadEvent.reduce x qn (by omega) j
    rw [hqr] at hred
    have hh0 : 0 < h := hodd.pos
    have hhr : (h : ℝ) ≠ 0 := by exact_mod_cast hh0.ne'
    have hhv : h ≤ 2 ^ v * h := Nat.le_mul_of_pos_left _ (by positivity)
    have hhQ : h ≤ QQ L := by omega
    have hv : v ≤ 2 * L := by
      have h2v : 2 ^ v ≤ 2 ^ (2 * L) := by
        have : 2 ^ v ≤ 2 ^ v * h := Nat.le_mul_of_pos_right _ hh0
        have hQd : QQ L = 2 ^ (2 * L) := rfl
        omega
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2v
    obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u' = U + t * GG D L + v := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = (h : ℝ) * (2 ^ v * x) - (p + h * n) := ⟨_, rfl⟩
    have heβ : |e| < βb D L := by rw [he]; exact lt_of_le_of_lt hred hlt
    have h2v : (P : ℝ) * (2 ^ u' / σ) = 2 ^ v * x := by
      rw [hx, hu', show U - 1 + 1 + t * GG D L = U + t * GG D L by omega, pow_add]; ring
    have hrat : (P : ℝ) * (2 ^ u' / σ) = (p + e) / h + n := by
      rw [h2v, he]; field_simp; ring
    -- the norm lower bound and the run's end
    obtain ⟨X, hXd⟩ : ∃ X : ℕ, X = h * P * 2 ^ u' := ⟨_, rfl⟩
    have hX : 0 < X := by rw [hXd]; positivity
    have heX : e = (X : ℝ) / σ - (((p : ℤ) + h * n : ℤ) : ℝ) := by
      have : (X : ℝ) / σ = h * ((P : ℝ) * (2 ^ u' / σ)) := by rw [hXd]; push_cast; ring
      rw [this, h2v, he]; push_cast; ring
    have hXb : X ≤ 2 ^ (8 * L + u') := by
      have hP6 : P ≤ 2 ^ (6 * L) := by
        calc P ≤ QQ L ^ k := hPQ
          _ ≤ QQ L ^ 3 := Nat.pow_le_pow_right (QQ_pos L) (by omega)
          _ = 2 ^ (6 * L) := by unfold QQ bb; rw [← pow_mul]; ring_nf
      have hhP : h * P ≤ 2 ^ (2 * L) * 2 ^ (6 * L) := Nat.mul_le_mul hhQ hP6
      rw [hXd, pow_add, show 8 * L = 2 * L + 6 * L by ring, pow_add]
      exact Nat.mul_le_mul_right _ hhP
    have hlow : 1 / 2 ^ (D.ng (8 * L + u')) ≤ |e| := by
      rw [heX]
      exact hnorm _ X hX hXb _ (by rw [← heX]; linarith [βb_lt_half D L])
    have hend := BadEvent.run_end_g (W := WW D L) hlow
    have hepos : 0 < |e| := lt_of_lt_of_le (by positivity) hlow
    -- the new run and the new run list
    obtain ⟨R', hR'⟩ : ∃ R' : ℕ → Run, R' = fun ℓ => if ℓ = k then
        (⟨P * h, u' + WW D L + 1, u' + WW D L + D.ng (8 * L + u') + 1,
          2 ^ (WW D L + 1) * e⟩ : Run)
        else R ℓ := ⟨_, rfl⟩
    have hRk : R' k =
        ⟨P * h, u' + WW D L + 1, u' + WW D L + D.ng (8 * L + u') + 1,
          2 ^ (WW D L + 1) * e⟩ := by
      rw [hR']; simp
    have hRl : ∀ ℓ, ℓ ≠ k → R' ℓ = R ℓ := fun ℓ hℓ => by rw [hR']; simp [hℓ]
    have hnew : RunOK σ D L (R' k) := by
      rw [hRk]
      refine ⟨Nat.mul_pos hP0 hh0, by dsimp only; omega,
        fun i _ => BadEvent.run_phase n hrat hh0 i, ?_, ?_, hend⟩
      · rw [abs_mul]; positivity
      · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (WW D L + 1))]
        exact mul_lt_mul_of_pos_left heβ (by positivity)
    -- refine the coarse grid
    have hcl : ∀ C g, C < 2 ^ (U - 1) → g < 2 ^ WW D L →
        (fun F => ∀ ℓ < k, AvoidI F (R ℓ).n (R ℓ).T) C →
        (fun F => ∀ ℓ < k + 1, AvoidI F (R' ℓ).n (R' ℓ).T) (2 ^ u' * g + C) := by
      intro C g hCU hg hQ0 ℓ hℓ
      have hCu : C < 2 ^ u' := lt_of_lt_of_le hCU (Nat.pow_le_pow_right (by norm_num) (by omega))
      by_cases hℓk : ℓ = k
      · rw [hℓk, hRk]
        apply avoidI_of_lt (k := u' + WW D L) _ (by dsimp only; omega)
        rw [pow_add]
        have : 2 ^ u' * g + 2 ^ u' ≤ 2 ^ u' * 2 ^ WW D L := by
          rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hg
        omega
      · rw [hRl ℓ hℓk]
        have hT := (hruns ℓ (by omega)).2.2.2
        exact avoidI_block (hQ0 ℓ (by omega)) hCu (by omega)
    have href := CompressedGrid.refineQW (W := WW D L)
      (Q' := fun F => ∀ ℓ < k + 1, AvoidI F (R' ℓ).n (R' ℓ).T) hσ hP0 n hC hcl (by omega) hodd
      (hG L h p hodd hcop hhQ) hrat
    refine ⟨u' + WW D L + D.ng (8 * L + u') + 3, P * h,
      E + 2 ^ WW D L * |e| / P, R', ?_⟩
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP0
    have hdiv : 2 ^ WW D L * |e| / P ≤ 2 ^ WW D L * βb D L := by
      calc 2 ^ WW D L * |e| / P ≤ 2 ^ WW D L * |e| := div_le_self (by positivity) hP1
        _ ≤ 2 ^ WW D L * βb D L := mul_le_mul_of_nonneg_left heβ.le (by positivity)
    have hAA : AA D L = D.np L * GG D L := rfl
    have hGG : 2 * L ≤ GG D L := by unfold GG; omega
    have htG : (t + 1) * GG D L ≤ D.np L * GG D L := Nat.mul_le_mul_right _ (by omega)
    have htG' := add_one_mul t (GG D L)
    refine ⟨by omega, ?_, Nat.mul_pos hP0 hh0, ?_, by positivity, ?_, ?_, ?_, ?_⟩
    · show _ ≤ (Ub D L k + AA D L) + D.ng (8 * L + (Ub D L k + AA D L)) + BB D L
      have hu'U : u' ≤ Ub D L k + AA D L := by omega
      have := D.ng_mono (show 8 * L + u' ≤ 8 * L + (Ub D L k + AA D L) by omega)
      unfold BB; omega
    · rw [pow_succ]; exact Nat.mul_le_mul hPQ hhQ
    · push_cast
      have := hdiv
      nlinarith
    · exact coarseQ_mono href (by omega)
    · intro ℓ hℓ
      by_cases hℓk : ℓ = k
      · subst hℓk
        refine ⟨hnew, by rw [hRk], by rw [hRk]; simp, by rw [hRk]⟩
      · obtain ⟨hok, hdvd, hle, hT⟩ := hruns ℓ (by omega)
        rw [hRl ℓ hℓk]
        refine ⟨hok, Dvd.dvd.mul_right hdvd h, ?_, by omega⟩
        rw [show k + 1 - 1 - ℓ = k - 1 - ℓ + 1 by omega, pow_succ, ← mul_assoc]
        exact Nat.mul_le_mul hle hhQ
    · intro ℓ hℓ
      by_cases hℓk : ℓ + 1 < k
      · rw [hRl ℓ (by omega), hRl (ℓ + 1) (by omega)]; exact hchain ℓ hℓk
      · rw [hRl ℓ (by omega), show ℓ + 1 = k by omega, hRk]
        have hT := (hruns ℓ (by omega)).2.2.2
        show _ ≤ u' + WW D L + 1
        omega

/-! ### Part 4: the four-run finish -/

theorem chain_gap {nn TT : ℕ → ℕ} {k : ℕ} (hch : ∀ ℓ, ℓ + 1 < k → TT ℓ + 2 ≤ nn (ℓ + 1))
    (hnT : ∀ ℓ < k, nn ℓ ≤ TT ℓ) : ∀ a b, a < b → b < k → TT a + 2 ≤ nn b := by
  intro a b hab hbk
  induction b with
  | zero => omega
  | succ b ih =>
    have h1 := hch b (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · have := ih h (by omega); have := hnT b (by omega); omega
    · subst h; exact h1

theorem pw_lt {s : Finset ℕ} {m : ℕ} (h : ∀ p ∈ s, p < m) : pw s < 2 ^ m :=
  Nat.geomSum_lt le_rfl h

theorem avoid_bits {C n T p : ℕ} (hC : AvoidI C n T) (hn : n ≤ p) (hT : p ≤ T) :
    C.testBit p = false ∧ C.testBit (p + 1) = false ∧ ∀ q, q + 1 = p → C.testBit q = false := by
  have key : ∀ i, n ≤ i + 1 → i ≤ T + 1 → C.testBit i = false := by
    intro i h1 h2
    by_contra h
    rw [Bool.not_eq_false] at h
    rcases hC i h with h' | h' <;> omega
  exact ⟨key p (by omega) (by omega), key (p + 1) (by omega) (by omega),
    fun q hq => key q (by omega) (by omega)⟩

/-- Run index of atom `i`: bin `i / 2` uses runs `2 (bin mod 2)` and `2 (bin mod 2) + 1`. -/
def lr (i : ℕ) : ℕ := 2 * (i / 2 % 2) + i % 2

theorem lr_lt (i : ℕ) : lr i < 4 := by unfold lr; omega

/-- Bit position of atom `i`: `i / 2` doublings before the run's bin-`0` index `ist`. -/
def apos (nn ist : ℕ → ℕ) (i : ℕ) : ℕ := nn (lr i) + (ist (lr i) - i / 2)

/-- **Atom positions** lie in their runs, are separated, and are distinct. -/
theorem atom_sep {L : ℕ} {nn TT ist : ℕ → ℕ}
    (hgap : ∀ a b, a < b → b < 4 → TT a + 2 ≤ nn b)
    (hist : ∀ l < 4, L ≤ ist l ∧ nn l + ist l ≤ TT l) :
    (∀ i < 2 * L, nn (lr i) ≤ apos nn ist i ∧ apos nn ist i ≤ TT (lr i)) ∧
    (∀ i < 2 * L, ∀ i' < 2 * L, apos nn ist i' ≠ apos nn ist i + 1) ∧
    (∀ i < 2 * L, ∀ i' < 2 * L, apos nn ist i = apos nn ist i' → i = i') := by
  have hint : ∀ i < 2 * L, nn (lr i) ≤ apos nn ist i ∧ apos nn ist i ≤ TT (lr i) := by
    intro i hi
    have := hist (lr i) (lr_lt i)
    unfold apos; omega
  have hdiff : ∀ i < 2 * L, ∀ i' < 2 * L, lr i < lr i' → apos nn ist i + 2 ≤ apos nn ist i' := by
    intro i hi i' hi' hlt
    have h1 := hint i hi; have h2 := hint i' hi'
    have := hgap (lr i) (lr i') hlt (lr_lt i')
    omega
  have hsame : ∀ i < 2 * L, ∀ i' < 2 * L, lr i = lr i' →
      apos nn ist i + i / 2 = apos nn ist i' + i' / 2 ∧ i / 2 % 2 = i' / 2 % 2 ∧
        i % 2 = i' % 2 := by
    intro i hi i' hi' he
    have hL := (hist (lr i) (lr_lt i)).1
    refine ⟨?_, ?_, ?_⟩
    · unfold apos; rw [← he]; omega
    · unfold lr at he; omega
    · unfold lr at he; omega
  refine ⟨hint, fun i hi i' hi' h => ?_, fun i hi i' hi' h => ?_⟩
  · rcases lt_trichotomy (lr i) (lr i') with hl | hl | hl
    · have := hdiff i hi i' hi' hl; omega
    · obtain ⟨h1, h2, -⟩ := hsame i hi i' hi' hl; omega
    · have := hdiff i' hi' i hi hl; omega
  · rcases lt_trichotomy (lr i) (lr i') with hl | hl | hl
    · have := hdiff i hi i' hi' hl; omega
    · obtain ⟨h1, h2, h3⟩ := hsame i hi i' hi' hl; omega
    · have := hdiff i' hi' i hi hl; omega

open Classical in
/-- **Signed subset sums.**  Flipping the membership of the negative atoms turns a subset sum
into a signed sum, offset by the negative total. -/
theorem signed_sum (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) (α : ℕ → ℝ) (neg : ℕ → Prop) :
    ∑ i ∈ (range n).filter (fun i => ¬((i ∈ S) ↔ neg i)), (if neg i then -1 else 1) * α i =
      ∑ i ∈ S, α i + ∑ i ∈ (range n).filter neg, -α i := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∑ i ∈ S, α i = ∑ i ∈ range n, if i ∈ S then α i else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ S <;> by_cases h2 : neg i <;> simp [h1, h2]

/-- The run sizes: multiplier at most `2^(6L)` times a residual below `2^(W+1) β`. -/
theorem rho_small (D : Design) (L M : ℕ) (hM : M ≤ 2 ^ (6 * L)) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a < 2 ^ (WW D L + 1) * βb D L) : (M : ℝ) * a < (1 / 2) ^ (L + 1) := by
  have hMr : (M : ℝ) ≤ 2 ^ (6 * L) := by exact_mod_cast hM
  have key : (2 : ℝ) ^ (6 * L) * (2 ^ (WW D L + 1) * βb D L) = (1 / 2) ^ (6 * L + 15) := by
    unfold βb
    rw [show WW D L + 12 * L + 16 = (6 * L + 15) + (6 * L + (WW D L + 1)) by ring,
      pow_add (1 / 2 : ℝ) (6 * L + 15), pow_add (1 / 2 : ℝ) (6 * L)]
    have h1 : (2 : ℝ) ^ (6 * L) * (1 / 2) ^ (6 * L) = 1 := by rw [← mul_pow]; norm_num
    have h2 : (2 : ℝ) ^ (WW D L + 1) * (1 / 2) ^ (WW D L + 1) = 1 := by rw [← mul_pow]; norm_num
    calc _ = ((2 : ℝ) ^ (6 * L) * (1 / 2) ^ (6 * L)) *
          ((2 : ℝ) ^ (WW D L + 1) * (1 / 2) ^ (WW D L + 1)) * (1 / 2) ^ (6 * L + 15) := by ring
      _ = _ := by rw [h1, h2]; ring
  calc (M : ℝ) * a ≤ 2 ^ (6 * L) * a := mul_le_mul_of_nonneg_right hMr ha0
    _ < 2 ^ (6 * L) * (2 ^ (WW D L + 1) * βb D L) := mul_lt_mul_of_pos_left ha (by positivity)
    _ = (1 / 2) ^ (6 * L + 15) := key
    _ ≤ (1 / 2) ^ (L + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- **The four-run finish.**  After four bad events, `2L` atoms (two per dyadic bin, bins of
each parity drawn from their own pair of runs) give a `2^-L` circle net at the coarse
denominator; their bits are separated, avoid every coarse label, and lie below `U - 1`. -/
theorem finish4 {L U P : ℕ} {E : ℝ} {R : ℕ → Run} (hσ : 0 < σ) (hL : 1 ≤ L)
    (hS : State σ D L 4 U P E R) :
    CoverR σ U ((1 / 2) ^ L + E) := by
  classical
  have hσ0 : σ ≠ 0 := hσ.ne'
  obtain ⟨hU1, -, hP0, -, hE0, -, hC, hruns, hchain⟩ := hS
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP0
  -- multipliers `M l = P / Pr l`
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, M = fun l => P / (R l).Pr := ⟨_, rfl⟩
  have hMf : ∀ l < 4, M l * (R l).Pr = P ∧ 1 ≤ M l ∧ M l ≤ 2 ^ (6 * L) := by
    intro l hl
    obtain ⟨hok, hdvd, hle, -⟩ := hruns l hl
    have hPr0 := hok.1
    have e : M l * (R l).Pr = P := by rw [hM]; exact Nat.div_mul_cancel hdvd
    refine ⟨e, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (M l) with h | h
      · rw [h, zero_mul] at e; omega
      · exact h
    · have h1 : M l ≤ QQ L ^ (4 - 1 - l) := by
        rw [← e, mul_comm] at hle
        exact Nat.le_of_mul_le_mul_left hle hPr0
      calc M l ≤ QQ L ^ (4 - 1 - l) := h1
        _ ≤ QQ L ^ 3 := Nat.pow_le_pow_right (QQ_pos L) (by omega)
        _ = 2 ^ (6 * L) := by unfold QQ bb; rw [← pow_mul]; ring_nf
  -- run sizes `ρ l = M l |r l|`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun l => (M l : ℝ) * |(R l).r| := ⟨_, rfl⟩
  have hρf : ∀ l < 4, 0 < ρ l ∧ ρ l < (1 / 2) ^ (L + 1) ∧
      1 / 2 ≤ ρ l * 2 ^ ((R l).T - (R l).n) := by
    intro l hl
    obtain ⟨-, hM1, hM6⟩ := hMf l hl
    obtain ⟨-, -, -, hr0, hrb, hr1⟩ := (hruns l hl).1
    have hM1r : (1 : ℝ) ≤ M l := by exact_mod_cast hM1
    simp only [hρ]
    refine ⟨mul_pos (by linarith) hr0, rho_small D L (M l) hM6 (abs_nonneg _) hrb, ?_⟩
    calc (1 / 2 : ℝ) ≤ 1 * 1 := by norm_num
      _ ≤ M l * (2 ^ ((R l).T - (R l).n) * |(R l).r|) :=
          mul_le_mul hM1r hr1 zero_le_one (by linarith)
      _ = _ := by ring
  -- bin-`0` indices along each run
  have hrun : ∀ l, ∃ ist : ℕ, l < 4 → L ≤ ist ∧ (R l).n + ist ≤ (R l).T ∧ ∀ s < L,
      (1 / 2 : ℝ) ^ (s + 2) ≤ ρ l * 2 ^ (ist - s) ∧ ρ l * 2 ^ (ist - s) < (1 / 2) ^ (s + 1) := by
    intro l
    by_cases hl : l < 4
    · obtain ⟨h0, hsm, hbig⟩ := hρf l hl
      obtain ⟨ist, hLi, hbins⟩ := DyadicAtoms.run_bins (ρ l) L _ h0 hsm hbig
      refine ⟨ist, fun _ => ⟨hLi, ?_, hbins⟩⟩
      have h0b := (hbins 0 (by omega)).2
      simp only [Nat.sub_zero, zero_add, pow_one] at h0b
      have h2 : (2 : ℝ) ^ ist < 2 ^ ((R l).T - (R l).n) :=
        lt_of_mul_lt_mul_left (lt_of_lt_of_le h0b hbig) h0.le
      have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
      have := (hruns l hl).1.2.1
      omega
    · exact ⟨0, fun h => absurd h hl⟩
  choose ist hist using hrun
  -- signs and phases
  obtain ⟨sg, hsg⟩ : ∃ sg : ℕ → ℝ, sg = fun l => if (R l).r < 0 then -1 else 1 := ⟨_, rfl⟩
  have hph : ∀ l < 4, ∀ i' ≤ (R l).T - (R l).n, ∃ z : ℤ,
      (P : ℝ) * (2 ^ ((R l).n + i') / σ) = z + sg l * (ρ l * 2 ^ i') := by
    intro l hl i' hi'
    obtain ⟨z, hz⟩ := (hruns l hl).1.2.2.1 i' hi'
    refine ⟨M l * z, ?_⟩
    have hPM : (P : ℝ) = M l * (R l).Pr := by exact_mod_cast (hMf l hl).1.symm
    have hs : sg l * |(R l).r| = (R l).r := by
      simp only [hsg]; split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (not_lt.mp h)]; ring
    rw [hPM, mul_assoc, hz]
    simp only [hρ]
    push_cast
    have : sg l * ((M l : ℝ) * |(R l).r| * 2 ^ i') = M l * 2 ^ i' * (sg l * |(R l).r|) := by ring
    rw [this, hs]; ring
  -- atoms
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun i => ρ (lr i) * 2 ^ (ist (lr i) - i / 2) := ⟨_, rfl⟩
  have hbin : ∀ i < 2 * L, (1 / 2 : ℝ) ^ (i / 2 + 2) ≤ α i ∧ α i < (1 / 2) ^ (i / 2 + 1) := by
    intro i hi; simp only [hα]; exact ((hist (lr i) (lr_lt i)).2.2) (i / 2) (by omega)
  have hnT : ∀ ℓ < 4, (R ℓ).n ≤ (R ℓ).T := fun ℓ hℓ => (hruns ℓ hℓ).1.2.1
  have hgap := chain_gap (nn := fun l => (R l).n) (TT := fun l => (R l).T) hchain hnT
  obtain ⟨hint, hsep, hinj⟩ := atom_sep (L := L) (ist := ist) hgap
    (fun l hl => ⟨(hist l hl).1, (hist l hl).2.1⟩)
  set pos := apos (fun l => (R l).n) ist with hpos
  have hzi : ∀ i, ∃ z : ℤ, i < 2 * L →
      (P : ℝ) * (2 ^ pos i / σ) = z + sg (lr i) * α i := by
    intro i
    by_cases hi : i < 2 * L
    · have hh := hist (lr i) (lr_lt i)
      obtain ⟨z, hz⟩ := hph (lr i) (lr_lt i) (ist (lr i) - i / 2) (by omega)
      exact ⟨z, fun _ => by simp only [hpos, apos, hα]; exact hz⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hzi
  -- the target
  intro x
  set negs := (range (2 * L)).filter (fun i => (R (lr i)).r < 0)
  obtain ⟨S, hS, k0, hk0⟩ := DyadicAtoms.circle_net α L hbin (P * x - ∑ i ∈ negs, -α i)
  set A := (range (2 * L)).filter (fun i => ¬((i ∈ S) ↔ (R (lr i)).r < 0)) with hAdef
  have hA : ∀ i ∈ A, i < 2 * L := fun i hi => mem_range.mp (mem_filter.mp hi).1
  set B := A.image pos with hBdef
  have hinjA : Set.InjOn pos A := fun i hi i' hi' h => hinj i (hA i hi) i' (hA i' hi') h
  have hsum : ∑ i ∈ A, sg (lr i) * α i = ∑ i ∈ S, α i + ∑ i ∈ negs, -α i := by
    rw [← signed_sum (2 * L) S hS α (fun i => (R (lr i)).r < 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hsg]
  have hpwB : (P : ℝ) * ((pw B : ℕ) / σ) =
      (∑ i ∈ A, z i : ℤ) + (∑ i ∈ S, α i + ∑ i ∈ negs, -α i) := by
    rw [← hsum, pw, Finset.sum_image hinjA]
    push_cast
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hz i (hA i hi)
  obtain ⟨C, hCU, hCf, hCav, k1, hk1⟩ := hC (-(∑ i ∈ A, z i + k0))
  have hBpos : ∀ p ∈ B, ∃ i < 2 * L, p = pos i := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact ⟨i, hA i hi, rfl⟩
  refine ⟨C + pw B, ?_, ?_, k1, ?_⟩
  · have hB : pw B < 2 ^ (U - 1) := pw_lt fun p hp => by
      obtain ⟨i, hi, rfl⟩ := hBpos p hp
      have := (hint i hi).2
      have := (hruns (lr i) (lr_lt i)).2.2.2
      omega
    have : 2 ^ U = 2 ^ (U - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    omega
  · apply fib_add_pw hCf
    · intro p hp hp1
      obtain ⟨i, hi, rfl⟩ := hBpos p hp
      obtain ⟨i', hi', he⟩ := hBpos _ hp1
      exact hsep i hi i' hi' he.symm
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := hBpos p hp
      exact avoid_bits (hCav (lr i) (lr_lt i)) (hint i hi).1 (hint i hi).2
  · set D : ℝ := ∑ i ∈ S, α i - (P * x - ∑ i ∈ negs, -α i) - k0 with hD
    have hpw' : ((pw B : ℕ) : ℝ) / σ = ((∑ i ∈ A, z i : ℤ) + (∑ i ∈ S, α i +
        ∑ i ∈ negs, -α i)) / P := by
      rw [eq_div_iff hPr.ne', mul_comm]; exact hpwB
    have key : ((C + pw B : ℕ) : ℝ) / σ - x - k1 =
        ((C : ℝ) / σ - ((-(∑ i ∈ A, z i + k0) : ℤ) : ℝ) / P - k1) + D / P := by
      rw [Nat.cast_add, add_div, hpw', hD]
      push_cast
      field_simp
      ring
    rw [key]
    have hDP : |D / P| ≤ (1 / 2) ^ L := by
      rw [abs_div, abs_of_pos hPr]
      exact le_trans (div_le_self (abs_nonneg _) hP1) hk0
    calc _ ≤ |(C : ℝ) / σ - ((-(∑ i ∈ A, z i + k0) : ℤ) : ℝ) / P - k1| + |D / P| :=
          abs_add_le _ _
      _ ≤ E + (1 / 2) ^ L := add_le_add hk1 hDP
      _ = _ := by ring

/-! ### Part 5: the chain and the polynomial cover -/

theorem coverR_mono {n n' : ℕ} {ρ ρ' : ℝ} (h : CoverR σ n ρ) (hn : n ≤ n') (hρ : ρ ≤ ρ') :
    CoverR σ n' ρ' := fun x => by
  obtain ⟨F, hF, hFf, k, hk⟩ := h x
  exact ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) hn), hFf, k, le_trans hk hρ⟩

theorem Ub_le_succ (D : Design) (L k : ℕ) : Ub D L k ≤ Ub D L (k + 1) := by
  show _ ≤ (Ub D L k + AA D L) + D.ng (8 * L + (Ub D L k + AA D L)) + BB D L
  omega

theorem Ub_mono (D : Design) (L : ℕ) {k k' : ℕ} (h : k ≤ k') : Ub D L k ≤ Ub D L k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Ub_le_succ D L _)

/-- The uniform cover radius over all exits (a good batch after `k ≤ 3` events, or the
four-run finish). -/
noncomputable def ρmax (D : Design) (L : ℕ) : ℝ :=
  (1 / 2) ^ L + D.ρn L + 4 * (2 ^ WW D L * βb D L)

theorem cover_from_state (D : Design) (hσ : 0 < σ) (hnorm : BadEvent.NormLowerG σ D.ng)
    (hG : GridW D) (hN : GoodNet σ D) (L : ℕ) (hL : 8 ≤ L) :
    ∀ j k U P E R, k + j = 4 →
    State σ D L k U P E R → CoverR σ (Ub D L 4 + AA D L) (ρmax D L) := by
  intro j
  induction j with
  | zero =>
    intro k U P E R hk hS
    have hk4 : k = 4 := by omega
    subst hk4
    have hU := hS.2.1
    have hE := hS.2.2.2.2.2.1
    refine coverR_mono (finish4 hσ (by omega) hS) (by omega) ?_
    unfold ρmax
    have : (0 : ℝ) ≤ D.ρn L := D.ρn_nonneg L
    push_cast at hE
    linarith
  | succ j ih =>
    intro k U P E R hk hS
    have hU := hS.2.1
    have hE := hS.2.2.2.2.2.1
    have hUk : Ub D L k ≤ Ub D L 4 := Ub_mono D L (by omega)
    rcases step hσ hnorm hG hN hL hS (by omega) with h | ⟨U', P', E', R', h⟩
    · refine coverR_mono h (by omega) ?_
      unfold ρmax
      have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
      have hc : (0 : ℝ) ≤ 2 ^ WW D L * βb D L := by have := βb_pos D L; positivity
      have := mul_le_mul_of_nonneg_right hk' hc
      have : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
      linarith
    · exact ih (k + 1) U' P' E' R' (by omega) h

/-- **Exact radius.**  For every `L ≥ 1`, legal labels below `2^(Ub D L 4 + AA D L)` reach every
target within `ρmax D L`, mod 1. -/
theorem cover_radius (D : Design) (hσ : 0 < σ) (hnorm : BadEvent.NormLowerG σ D.ng)
    (hG : GridW D) (hN : GoodNet σ D) (L : ℕ) (hL : 8 ≤ L) :
    CoverR σ (Ub D L 4 + AA D L) (ρmax D L) :=
  cover_from_state D hσ hnorm hG hN L hL 4 0 1 1 0 (fun _ => ⟨0, 0, 0, 0⟩) rfl (state_zero D L _)

/-- One affine restart: under `ng N = a + b N`, `Ub (k+1) = (b+1) (Ub k + AA) + BB'`. -/
theorem Ub_affine (D : Design) (L : ℕ) {a b : ℕ} (h : ∀ N, D.ng N = a + b * N) (k : ℕ) :
    Ub D L (k + 1) = (b + 1) * (Ub D L k + AA D L) + (WW D L + 8 * b * L + 4 * L + a + 6) := by
  show (Ub D L k + AA D L) + D.ng (8 * L + (Ub D L k + AA D L)) + BB D L = _
  rw [h]; unfold BB; ring

/-- The four-restart budget in closed form, for an affine norm function `ng N = a + b N`. -/
theorem Ub_four (D : Design) (L : ℕ) {a b : ℕ} (h : ∀ N, D.ng N = a + b * N) :
    Ub D L 4 + AA D L = (b + 1) ^ 4 +
      (1 + (b + 1) + (b + 1) ^ 2 + (b + 1) ^ 3 + (b + 1) ^ 4) * (D.np L * GG D L) +
      (1 + (b + 1) + (b + 1) ^ 2 + (b + 1) ^ 3) * (WW D L + 8 * b * L + 4 * L + a + 6) := by
  rw [Ub_affine D L h 3, Ub_affine D L h 2, Ub_affine D L h 1, Ub_affine D L h 0]
  simp only [Ub, AA]; ring

/-- `Ub_four` at `ng N = 2 + N`: `16 + 31 np GG + 15 (WW + 12L + 8)` bits. -/
theorem Ub_four_one (D : Design) (L : ℕ) (h : ∀ N, D.ng N = 2 + N) :
    Ub D L 4 + AA D L = 16 + 31 * (D.np L * GG D L) + 15 * (WW D L + 12 * L + 8) := by
  rw [Ub_four D L (a := 2) (b := 1) (fun N => by rw [h]; ring)]; ring

theorem βterm_le (D : Design) (L : ℕ) : 4 * (2 ^ WW D L * βb D L) ≤ (1 / 2) ^ L := by
  have h12 : (0 : ℝ) < (1 / 2) ^ L := by positivity
  unfold βb
  rw [show WW D L + 12 * L + 16 = WW D L + (L + (11 * L + 16)) by ring,
    pow_add (1 / 2 : ℝ) (WW D L), pow_add (1 / 2 : ℝ) L]
  have h1 : (2 : ℝ) ^ WW D L * (1 / 2) ^ WW D L = 1 := by rw [← mul_pow]; norm_num
  have h2 : (1 / 2 : ℝ) ^ (11 * L + 16) ≤ (1 / 2) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h4 : 4 * (1 / 2 : ℝ) ^ (11 * L + 16) ≤ 1 := by norm_num at h2 ⊢; linarith
  calc (4 : ℝ) * (2 ^ WW D L * ((1 / 2) ^ WW D L * ((1 / 2) ^ L * (1 / 2) ^ (11 * L + 16)))) =
        (2 ^ WW D L * (1 / 2) ^ WW D L) * ((1 / 2) ^ L * (4 * (1 / 2) ^ (11 * L + 16))) := by ring
    _ ≤ 1 * ((1 / 2) ^ L * 1) := by
        rw [h1, one_mul, one_mul]; exact mul_le_mul_of_nonneg_left h4 h12.le
    _ = _ := by ring

theorem ρmax_le (D : Design) (L : ℕ) (hρ : D.ρn L ≤ 2 * (1 / 2) ^ L) :
    ρmax D L ≤ 4 * (1 / 2) ^ L := by
  unfold ρmax; have := βterm_le D L; linarith

/-- **The four-run cover for any design**: with `L = m + 8`, fibbinary labels below
`2^(Ub D L 4 + AA D L)` hit every window of width `2^-(m+5)`, mod 1. -/
theorem phaseCoverAt_four_run (D : Design) (hσ : 0 < σ) (hnorm : BadEvent.NormLowerG σ D.ng)
    (hG : GridW D) (hN : GoodNet σ D) (hρ : ∀ L, D.ρn L ≤ 2 * (1 / 2) ^ L) (m : ℕ) :
    PhaseCoverAt σ (Ub D (m + 8) 4 + AA D (m + 8)) m := by
  intro x
  obtain ⟨F, hF, hFf, k, hk⟩ :=
    cover_radius D hσ hnorm hG hN (m + 8) (by omega) (x + 1 / 2 ^ (m + 6))
  have hρm : ρmax D (m + 8) ≤ 1 / 2 ^ (m + 6) := by
    refine le_trans (ρmax_le D _ (hρ _)) (le_of_eq ?_)
    rw [show m + 8 = m + 6 + 2 by ring, pow_add, ← one_div_pow]; ring
  have hw : (1 : ℝ) / 2 ^ (m + 5) = 2 * (1 / 2 ^ (m + 6)) := by
    rw [pow_succ]; field_simp; ring
  obtain ⟨h1, h2⟩ := abs_le.mp (le_trans hk hρm)
  refine ⟨F, hF, hFf, -k, ?_, ?_⟩ <;> push_cast <;> linarith

/-- The `1/√2` instance of `phaseCoverAt_four_run`. -/
theorem fibCoverAt_four_run (D : Design) (hab : ∀ N, 2 + N ≤ D.ng N) (hG : GridW D)
    (hN : GoodNet √2 D) (hρ : ∀ L, D.ρn L ≤ 2 * (1 / 2) ^ L) (m : ℕ) :
    FibWitness.FibCoverAt (Ub D (m + 8) 4 + AA D (m + 8)) m := by
  have h : BadEvent.NormLowerG √2 D.ng :=
    (BadEvent.normLowerG_two BadEvent.normLower_sqrt2).mono hab
  exact phaseCoverAt_four_run D (by positivity) h hG hN hρ m

/-! #### The binary-switch good batch (`GoodBatch.good_batch`) -/

/-- Net radius of the binary-switch batch. -/
noncomputable def ρbin (L : ℕ) : ℝ := (1 / 2) ^ L + L * (1 / (2 * ((QQ L : ℝ) + 1)))

theorem ρbin_nonneg (L : ℕ) : 0 ≤ ρbin L := by unfold ρbin; positivity

theorem ρbin_le (L : ℕ) : ρbin L ≤ 2 * (1 / 2) ^ L := by
  unfold ρbin
  have hinv : (1 / 2 : ℝ) ^ L * 2 ^ L = 1 := by rw [← mul_pow]; norm_num
  have hb : (L : ℝ) * (1 / (2 * ((QQ L : ℝ) + 1))) ≤ (1 / 2) ^ L := by
    have hL2 : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hQ : (QQ L : ℝ) = 2 ^ L * 2 ^ L := by
      unfold QQ bb; push_cast; rw [← pow_add]; ring_nf
    rw [mul_one_div, div_le_iff₀ (by positivity), hQ]
    have e : (1 / 2 : ℝ) ^ L * (2 * (2 ^ L * 2 ^ L + 1)) =
        2 * ((1 / 2) ^ L * 2 ^ L) * 2 ^ L + 2 * (1 / 2) ^ L := by ring
    rw [e, hinv]
    have := pow_pos (by norm_num : (0 : ℝ) < 2) L
    have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) L
    linarith
  linarith

theorem goodNet_binary (D : Design) (hnp : ∀ L, D.np L = L) (hρ : ∀ L, D.ρn L = ρbin L) :
    GoodNet σ D := by
  intro L _ P N hg y
  have hKG : 2 * KK D L + 1 ≤ GG D L := by unfold KK GG WW; omega
  rw [hnp] at hg
  obtain ⟨Gf, hGf, hnet⟩ := GoodBatch.good_batch (P := P) (N := N) (L := L) (G := GG D L)
    (K := KK D L) (QQ_pos L) (βb_pos D L) (hK_bound D L) hKG hg
  obtain ⟨S, k, hk⟩ := hnet y
  exact ⟨Gf S, (hGf S).1, by rw [hnp]; exact (hGf S).2, k, by rw [hρ]; exact hk⟩

/-! #### Instance 1: `ModGrid` block, binary batch (cubic) -/

/-- Half-width of the `ModGrid` block: `b (b+3) = 2 L (2L+3)` bits at `b = 2L`. -/
def wCub (L : ℕ) : ℕ := L * (2 * L + 3)

noncomputable def dCub : Design :=
  ⟨wCub, fun L => L, ρbin, ρbin_nonneg, fun N => 2 + N, fun _ _ h => Nat.add_le_add_left h 2⟩

theorem gridW_cub : GridW dCub := fun L h p hh hp hb r => by
  have e : bb L * (bb L + 3) = WW dCub L := by unfold WW dCub wCub bb; ring
  rw [← e]; exact CompressedGrid.grid_of_modGrid h p (bb L) hh hp hb r

/-- **Cubic bit budget**: `PhaseCoverAt σ (256 (m+8)^3) m`, given `NormLower σ`. -/
theorem phaseCoverAt_poly (hσ : 0 < σ) (hnorm : BadEvent.NormLower σ) (m : ℕ) :
    PhaseCoverAt σ (256 * (m + 8) ^ 3) m := by
  intro x
  obtain ⟨F, hF, hFf, hk⟩ :=
    phaseCoverAt_four_run dCub hσ (BadEvent.normLowerG_two hnorm) gridW_cub
    (goodNet_binary dCub (fun _ => rfl) (fun _ => rfl)) ρbin_le m x
  refine ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) ?_), hFf, hk⟩
  rw [Ub_four_one _ _ fun _ => rfl]
  simp only [GG, WW, dCub, wCub]; ring_nf; omega

/-- The `1/√2` instance of `phaseCoverAt_poly`. -/
theorem fibCoverAt_poly (m : ℕ) : FibWitness.FibCoverAt (256 * (m + 8) ^ 3) m :=
  phaseCoverAt_poly (by positivity) BadEvent.normLower_sqrt2 m

/-- **Bridge to target words**: a fibbinary witness below `2^(256 (m+8)^3)` that is
`AllPhasePell.Good m`. -/
theorem good_words (m : ℕ) : ∃ F : ℕ, F < 2 ^ (256 * (m + 8) ^ 3) ∧ FibWitness.Fib F ∧
    AllPhasePell.Good m (F, CantorTent.yOf F) :=
  FibWitness.good_of_fibCover (fibCoverAt_poly m)

/-! #### Instance 2: compressed grid, binary batch (`O(L^2 log L)`) -/

/-- Half-width of the compressed block: `2 (b+3) t` bits at `b = 2L`, `t = log₂(2L) + 1`. -/
def wLog (L : ℕ) : ℕ := (bb L + 3) * (Nat.log 2 (bb L) + 1)

noncomputable def dLog : Design :=
  ⟨wLog, fun L => L, ρbin, ρbin_nonneg, fun N => 2 + N, fun _ _ h => Nat.add_le_add_left h 2⟩

theorem gridW_log : GridW dLog := fun L h p hh hp hb r =>
  CompressedGrid.compressed_grid h p (bb L) _ hh hp hb
    (Nat.lt_pow_succ_log_self (by norm_num) _) r

/-- **Quadratic-log bit budget**: `PhaseCoverAt σ (256 (m+8)^2 (log₂(2(m+8)) + 2)) m`, given
`NormLower σ`. -/
theorem phaseCoverAt_quadlog (hσ : 0 < σ) (hnorm : BadEvent.NormLower σ) (m : ℕ) :
    PhaseCoverAt σ (256 * (m + 8) ^ 2 * (Nat.log 2 (2 * (m + 8)) + 2)) m := by
  intro x
  obtain ⟨F, hF, hFf, hk⟩ :=
    phaseCoverAt_four_run dLog hσ (BadEvent.normLowerG_two hnorm) gridW_log
    (goodNet_binary dLog (fun _ => rfl) (fun _ => rfl)) ρbin_le m x
  refine ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) ?_), hFf, hk⟩
  have hl : 4 ≤ Nat.log 2 (2 * (m + 8)) := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 (2 * (m + 8)) = j + 4 :=
    ⟨Nat.log 2 (2 * (m + 8)) - 4, by omega⟩
  rw [Ub_four_one _ _ fun _ => rfl]
  simp only [GG, WW, dLog, wLog, bb]; rw [hj]; ring_nf; omega

/-- The `1/√2` instance of `phaseCoverAt_quadlog`. -/
theorem fibCoverAt_quadlog (m : ℕ) :
    FibWitness.FibCoverAt (256 * (m + 8) ^ 2 * (Nat.log 2 (2 * (m + 8)) + 2)) m :=
  phaseCoverAt_quadlog (by positivity) BadEvent.normLower_sqrt2 m

/-- **Bridge to target words** at the quadratic-log budget. -/
theorem good_words_quadlog (m : ℕ) :
    ∃ F : ℕ, F < 2 ^ (256 * (m + 8) ^ 2 * (Nat.log 2 (2 * (m + 8)) + 2)) ∧ FibWitness.Fib F ∧
      AllPhasePell.Good m (F, CantorTent.yOf F) :=
  FibWitness.good_of_fibCover (fibCoverAt_quadlog m)

/-! #### Instance 3: compressed grid, thirteen circle packets (`O(L log^2 L)`, direction C) -/

/-- A prime in `(2^(L+5), 2^(L+6)]` (Bertrand). -/
noncomputable def pr (L : ℕ) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul (2 ^ (L + 5)) (by positivity))

theorem pr_spec (L : ℕ) : (pr L).Prime ∧ 2 ^ (L + 5) < pr L ∧ pr L ≤ 2 * 2 ^ (L + 5) :=
  Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (2 ^ (L + 5)) (by positivity))

theorem pr_pos (L : ℕ) : (0 : ℝ) < pr L := by exact_mod_cast (pr_spec L).1.pos

noncomputable def dPk : Design :=
  ⟨wLog, fun L => 13 * (Nat.log 2 (L + 6) + 1), fun L => 13 / (pr L : ℝ),
    fun L => div_nonneg (by norm_num) (pr_pos L).le, fun N => 2 + N,
    fun _ _ h => Nat.add_le_add_left h 2⟩

theorem gridW_pk : GridW dPk := fun L h p hh hp hb r =>
  CompressedGrid.compressed_grid h p (bb L) _ hh hp hb
    (Nat.lt_pow_succ_log_self (by norm_num) _) r

theorem ρpk_le (L : ℕ) : dPk.ρn L ≤ 2 * (1 / 2) ^ L := by
  show 13 / (pr L : ℝ) ≤ 2 * (1 / 2) ^ L
  have hlo : (2 : ℝ) ^ (L + 5) < pr L := by exact_mod_cast (pr_spec L).2.1
  have hinv : (1 / 2 : ℝ) ^ L * 2 ^ L = 1 := by rw [← mul_pow]; norm_num
  rw [div_le_iff₀ (pr_pos L)]
  have e : (2 : ℝ) ^ (L + 5) = 32 * 2 ^ L := by rw [pow_add]; norm_num; ring
  rw [e] at hlo
  have h0 : (0 : ℝ) < (1 / 2) ^ L := by positivity
  nlinarith

theorem goodNet_pk : GoodNet σ dPk := by
  intro L hL P N hg y
  obtain ⟨hp, hlo, hhi⟩ := pr_spec L
  have hKG : 2 * KK dPk L + 1 ≤ GG dPk L := by unfold KK GG WW; omega
  have hpb : pr L ≤ 2 ^ (L + 6) := by rw [pow_succ]; omega
  have hpQ : pr L ≤ QQ L := by
    refine le_trans hpb ?_
    unfold QQ bb; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h131 : 131 ≤ pr L := by
    have : 2 ^ 13 ≤ 2 ^ (L + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact CircleExpansion.good_packets (P := P) (N := N) (J := Nat.log 2 (L + 6) + 1)
    (G := GG dPk L) (K := KK dPk L) (b := L + 6) (QQ_pos L) (βb_pos dPk L) (hK_bound dPk L)
    hKG hg hp hpQ h131 hpb (Nat.lt_pow_succ_log_self (by norm_num) _) y

/-- The near-linear budget arithmetic of `dPk`. -/
theorem budget_nearlin (m : ℕ) :
    Ub dPk (m + 8) 4 + AA dPk (m + 8) ≤ 4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2 := by
  have hl : 4 ≤ Nat.log 2 (2 * (m + 8)) := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlam : Nat.log 2 (m + 8 + 6) ≤ Nat.log 2 (2 * (m + 8)) := Nat.log_mono_right (by omega)
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 (2 * (m + 8)) = j + 4 :=
    ⟨Nat.log 2 (2 * (m + 8)) - 4, by omega⟩
  rw [Ub_four_one _ _ fun _ => rfl]
  have hnp0 : dPk.np (m + 8) ≤ 13 * (j + 5) := by
    show 13 * (Nat.log 2 (m + 8 + 6) + 1) ≤ _; omega
  have hGG : GG dPk (m + 8) = 2 * ((2 * (m + 8) + 3) * (j + 5)) + 14 * (m + 8) + 22 := by
    simp only [GG, WW, dPk, wLog, bb]; rw [hj]
  have hBB : WW dPk (m + 8) + 12 * (m + 8) + 8 =
      2 * ((2 * (m + 8) + 3) * (j + 5)) + 12 * (m + 8) + 8 := by
    simp only [WW, dPk, wLog, bb]; rw [hj]
  rw [hGG, hBB, hj]
  generalize dPk.np (m + 8) = np at hnp0 ⊢
  have key : 16 + 31 * (13 * (j + 5) * (2 * ((2 * (m + 8) + 3) * (j + 5)) + 14 * (m + 8) + 22)) +
      15 * (2 * ((2 * (m + 8) + 3) * (j + 5)) + 12 * (m + 8) + 8) ≤
      4096 * (m + 8) * (j + 4 + 1) ^ 2 := by ring_nf; omega
  refine le_trans ?_ key
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left 31 (Nat.mul_le_mul_right _ hnp0)) 16) _

/-- **Near-linear bit budget**: `PhaseCoverAt σ (4096 (m+8) (log₂(2(m+8)) + 1)^2) m`, given
`NormLower σ`. -/
theorem phaseCoverAt_nearlin (hσ : 0 < σ) (hnorm : BadEvent.NormLower σ) (m : ℕ) :
    PhaseCoverAt σ (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) m := by
  intro x
  obtain ⟨F, hF, hFf, hk⟩ := phaseCoverAt_four_run dPk hσ
    (BadEvent.normLowerG_two hnorm) gridW_pk goodNet_pk ρpk_le m x
  exact ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) (budget_nearlin m)), hFf, hk⟩

/-- The `1/√2` instance of `phaseCoverAt_nearlin`. -/
theorem fibCoverAt_nearlin (m : ℕ) :
    FibWitness.FibCoverAt (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) m :=
  phaseCoverAt_nearlin (by positivity) BadEvent.normLower_sqrt2 m

/-- **Bridge to target words** at the near-linear budget. -/
theorem good_words_nearlin (m : ℕ) :
    ∃ F : ℕ, F < 2 ^ (4096 * (m + 8) * (Nat.log 2 (2 * (m + 8)) + 1) ^ 2) ∧
      FibWitness.Fib F ∧ AllPhasePell.Good m (F, CantorTent.yOf F) :=
  FibWitness.good_of_fibCover (fibCoverAt_nearlin m)

end NormalNumbers.SqrtTwoRoutes.FourRun
