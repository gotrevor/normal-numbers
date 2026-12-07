/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzCarryBinary
import NormalNumbers.ConjugateDrift.CollatzTransitionFloor
import NormalNumbers.ConjugateDrift.CollatzFamily

/-!
# Signed carries at the shift: a power law for the digit changes of a class of algebraic numbers

At the shift member (`q = 1`, `d = -1`) the itinerary is the binary digit sequence `b`.  With
`s_k = b_{k-1} - b_k` (`b_{-1} = 0`) one has `x = ∑ s_k 2^k`, and `s_k ≠ 0` exactly at the digit
changes.  The generating polynomial of the signed digits below `N` is
`sgnZ b N = binZ b N * (X - 1)` (`sgnZ_eq_binZ_mul`); its `ℓ¹` norm is at most twice the number of
`01` occurrences plus two (`chg_le`).

**Carries.**  For `P(x) = 0` put `A = P(sgnZ b N)` and `S_n = ∑_{m<n} A_m 2^m` (`truncSum`).
Then `2^n ∣ S_n` for `n ≤ N` (`truncSum_dvd`), and the integers `K_n = S_n / 2^n` satisfy
`2 K_{n+1} = K_n + A_n`.  They are, up to sign and a shift, the coefficients of
`P(G(X)) / (X - 2)`.  Summing the recursion (`card_carry_ne_zero_le`):

`#{1 ≤ n ≤ N : S_n ≠ 0} ≤ ∑_{m<N} |A_m| ≤ ∑_j |P_j| (2 · zeroOneCount b N + 2)^j`.

This holds for every integer annihilator of every 2-adic integer (`digit_change_count_dead`).
All the difficulty is in the *dead cutoffs* `S_n = 0`: on a sparse digit sequence the carry must
vanish on most of every long gap, so the inequality is empty unless dead cutoffs are excluded.

**The class.**  If an integer `u` divides every coefficient of `P` except the constant one, then
`S_n ≡ P_0 (mod u)` for `n ≥ 1` (`truncSum_scarryZ_sub`), so there is no dead cutoff and

`N ≤ ∑_j |P_j| (2 · zeroOneCount b N + 2)^j`           (`digit_change_count`),

a power law `N ≤ c (zeroOneCount b N + 1)^D` (`transition_powerLaw_of_congruence`).  Instance:
both 2-adic roots of `17 x² = 1` have `N ≤ 69 (zeroOneCount b N + 1)²`
(`inv_sqrt_seventeen_transitions`).

**Outside the class dead cutoffs occur.**  For `x² = 17` and the root `≡ 9 (mod 16)` the cutoff
`n = 4` is dead (`exists_sqrt_seventeen_dead_cutoff`); numerically about 15% of the cutoffs below 400 are
dead for a dozen square roots (`experiments/conjugate_drift/digit_change.py`).  The polynomial
digit-change count for every algebraic irrational is the open node
`ShiftTransitionPolynomialBound`; it follows from a density bound on dead cutoffs
(`shiftTransitionPolynomialBound_of_liveDensity`), for which no mechanism is known.

**Literature.**  Real base-`b` analogues: Bugeaud and Evertse (Acta Arith. 133, 2008) for every
algebraic irrational, of order `(log N)^{3/2}`; Kaneko (J. Aust. Math. Soc. 89, 2010; Unif.
Distrib. Theory 7, 2012) polynomial bounds under a divisibility condition on the minimal
polynomial.  Known here from titles and search snippets only;
the 2-adic statement and proof below were derived independently and no novelty is claimed.

**At `q = 3`** the same signed carrier exists (`CollatzTransitionCarrier`), and the congruence
would again give nonvanishing, but the carries lie in `3^{-D t} ℤ` with `t` the number of odd
steps, so a nonzero carry is only bounded below by `3^{-D t}` and the count degrades to the mixed
bound of `CollatzTransitionMixedBound`.  The count needs carries that are integral at `3`.
-/

namespace NormalNumbers.ConjugateDrift.CollatzDigitChange

open Function Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzCarry NormalNumbers.ConjugateDrift.CollatzCarryBinary
  NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
  NormalNumbers.ConjugateDrift.CollatzTransitionFloor

/-! ### The abstract signed carry count -/

/-- The truncated value `∑_{m<n} A_m 2^m` of an integer polynomial at `2`. -/
noncomputable def truncSum (A : ℤ[X]) (n : ℕ) : ℤ := ∑ m ∈ range n, A.coeff m * 2 ^ m

theorem truncSum_zero (A : ℤ[X]) : truncSum A 0 = 0 := by simp [truncSum]

theorem truncSum_succ (A : ℤ[X]) (n : ℕ) :
    truncSum A (n + 1) = truncSum A n + A.coeff n * 2 ^ n := sum_range_succ _ _

/-- If `2^N ∣ A(2)` then every truncation below `N` is divisible by its own power of two. -/
theorem truncSum_dvd_of_eval (A : ℤ[X]) {n N : ℕ} (hn : n ≤ N) (h : (2 : ℤ) ^ N ∣ A.eval 2) :
    (2 : ℤ) ^ n ∣ truncSum A n := by
  have hsplit : A.eval 2 = truncSum A n +
      2 ^ n * ∑ e ∈ range (A.natDegree + 1), A.coeff (n + e) * 2 ^ e := by
    unfold truncSum
    rw [eval_eq_sum_range' (n := n + (A.natDegree + 1)) (by omega), sum_range_add, mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [pow_add]; ring
  have h2 : (2 : ℤ) ^ n ∣ A.eval 2 := (pow_dvd_pow 2 hn).trans h
  rw [hsplit] at h2
  exact (dvd_add_left (dvd_mul_right _ _)).mp h2

/-- **Signed carry count.**  If every truncation `S_n = ∑_{m<n} A_m 2^m`, `n ≤ N`, is divisible
by `2^n`, then the number of cutoffs `1 ≤ n ≤ N` with `S_n ≠ 0` is at most `∑_{m<N} |A_m|`.
Proof: `K_n = S_n / 2^n` satisfies `2 K_{n+1} = K_n + A_n`, so
`∑_{1 ≤ j ≤ n} |K_j| + |K_n| ≤ ∑_{m<n} |A_m|` by induction. -/
theorem card_carry_ne_zero_le (A : ℤ[X]) (N : ℕ) (hdiv : ∀ n ≤ N, (2 : ℤ) ^ n ∣ truncSum A n) :
    (((range N).filter (fun n => truncSum A (n + 1) ≠ 0)).card : ℤ) ≤
      ∑ m ∈ range N, |A.coeff m| := by
  set K : ℕ → ℤ := fun n => truncSum A n / 2 ^ n with hK
  have hKmul : ∀ n ≤ N, truncSum A n = 2 ^ n * K n := fun n hn =>
    (Int.mul_ediv_cancel' (hdiv n hn)).symm
  have hrec : ∀ n, n + 1 ≤ N → 2 * K (n + 1) = K n + A.coeff n := by
    intro n hn
    have h1 := hKmul (n + 1) hn
    have h2 := hKmul n (by omega)
    rw [truncSum_succ, h2, pow_succ] at h1
    have hpos : (2 : ℤ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    apply mul_left_cancel₀ hpos
    linear_combination -h1
  have hinv : ∀ n ≤ N, ∑ j ∈ range n, |K (j + 1)| + |K n| ≤ ∑ m ∈ range n, |A.coeff m| := by
    intro n
    induction n with
    | zero => intro _; simp [hK, truncSum_zero]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hrec n hn
      have h3 : 2 * |K (n + 1)| ≤ |K n| + |A.coeff n| := by
        have := abs_add_le (K n) (A.coeff n)
        rw [← h2, abs_mul, abs_two] at this
        exact this
      rw [sum_range_succ, sum_range_succ]
      linarith
  have hcard : (((range N).filter (fun n => truncSum A (n + 1) ≠ 0)).card : ℤ) ≤
      ∑ j ∈ range N, |K (j + 1)| := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j + 1 ≤ N := by have := mem_range.mp hj; omega
    split_ifs with h
    · have hne : K (j + 1) ≠ 0 := by
        intro h0
        apply h
        rw [hKmul (j + 1) hj', h0, mul_zero]
      exact Int.one_le_abs hne
    · exact abs_nonneg _
  have := hinv N le_rfl
  linarith [abs_nonneg (K N)]

/-- With no dead cutoff, `N ≤ ∑_{m<N} |A_m|`. -/
theorem le_sum_abs_of_carry_ne_zero (A : ℤ[X]) (N : ℕ)
    (hdiv : ∀ n ≤ N, (2 : ℤ) ^ n ∣ truncSum A n)
    (hne : ∀ n, n < N → truncSum A (n + 1) ≠ 0) :
    (N : ℤ) ≤ ∑ m ∈ range N, |A.coeff m| := by
  have h := card_carry_ne_zero_le A N hdiv
  rwa [Finset.filter_true_of_mem (fun n hn => hne n (mem_range.mp hn)), card_range] at h

/-! ### Coefficientwise domination -/

/-- `g` dominates `f` coefficientwise. -/
def Dom (f g : ℤ[X]) : Prop := ∀ m, |f.coeff m| ≤ g.coeff m

theorem Dom.add {f f' g g' : ℤ[X]} (h : Dom f g) (h' : Dom f' g') : Dom (f + f') (g + g') := by
  intro m
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (h m) (h' m))

theorem Dom.mul {f f' g g' : ℤ[X]} (h : Dom f g) (h' : Dom f' g') : Dom (f * f') (g * g') := by
  intro m
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h x.1) (h' x.2) (abs_nonneg _) ((abs_nonneg _).trans (h x.1))

theorem dom_one : Dom (1 : ℤ[X]) 1 := by
  intro m
  rw [coeff_one]
  split_ifs <;> simp

theorem Dom.pow {f g : ℤ[X]} (h : Dom f g) : ∀ j : ℕ, Dom (f ^ j) (g ^ j)
  | 0 => by simpa using dom_one
  | j + 1 => by
    rw [pow_succ, pow_succ]
    exact (Dom.pow h j).mul h

theorem dom_C (a : ℤ) : Dom (C a) (C |a|) := by
  intro m
  rw [coeff_C, coeff_C]
  split_ifs <;> simp

theorem dom_C_mul_X_pow (a : ℤ) (k : ℕ) : Dom (C a * X ^ k) (C |a| * X ^ k) := by
  intro m
  rw [coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> simp

theorem dom_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ[X]) (h : ∀ i ∈ s, Dom (f i) (g i)) :
    Dom (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro m
  rw [finsetSum_coeff, finsetSum_coeff]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h i hi m)

/-- The `ℓ¹` mass of `f` below any cutoff is at most the value of a dominating polynomial at `1`. -/
theorem Dom.sum_abs_le {f g : ℤ[X]} (h : Dom f g) (N : ℕ) :
    ∑ m ∈ range N, |f.coeff m| ≤ g.eval 1 := by
  have hg : ∀ m, 0 ≤ g.coeff m := fun m => (abs_nonneg _).trans (h m)
  rw [eval_eq_sum_range' (n := max N (g.natDegree + 1))
    (lt_max_of_lt_right (Nat.lt_succ_self _))]
  simp only [one_pow, mul_one]
  calc ∑ m ∈ range N, |f.coeff m| ≤ ∑ m ∈ range N, g.coeff m :=
        Finset.sum_le_sum fun m _ => h m
    _ ≤ ∑ m ∈ range (max N (g.natDegree + 1)), g.coeff m :=
        Finset.sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
          fun m _ _ => hg m

/-! ### The signed digit polynomial -/

/-- The digit below position `k`, as an integer (`0` below position `0`). -/
def prev (b : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | k + 1 => if b k then 1 else 0

theorem prev_nonneg (b : ℕ → Bool) (k : ℕ) : 0 ≤ prev b k := by
  cases k with
  | zero => simp [prev]
  | succ k => simp only [prev]; split_ifs <;> norm_num

theorem prev_le_one (b : ℕ → Bool) (k : ℕ) : prev b k ≤ 1 := by
  cases k with
  | zero => simp [prev]
  | succ k => simp only [prev]; split_ifs <;> norm_num

/-- The signed digit polynomial `∑_{k<N} (b_{k-1} - b_k) X^k + b_{N-1} X^N`. -/
noncomputable def sgnZ (b : ℕ → Bool) (N : ℕ) : ℤ[X] :=
  ∑ k ∈ range N, C (prev b k - prev b (k + 1)) * X ^ k + C (prev b N) * X ^ N

theorem sgnZ_succ (b : ℕ → Bool) (N : ℕ) :
    sgnZ b (N + 1) = sgnZ b N + C (prev b (N + 1)) * (X ^ (N + 1) - X ^ N) := by
  unfold sgnZ
  rw [sum_range_succ, C_sub]
  ring

/-- The signed digit polynomial is the digit polynomial times `X - 1`. -/
theorem sgnZ_eq_binZ_mul (b : ℕ → Bool) : ∀ N, sgnZ b N = binZ b N * (X - 1)
  | 0 => by simp [sgnZ, binZ, prev]
  | N + 1 => by
    rw [sgnZ_succ, sgnZ_eq_binZ_mul b N]
    cases hb : b N <;> simp [binZ, prev, hb]
    ring

theorem sgnZ_eval_two (b : ℕ → Bool) (N : ℕ) : (sgnZ b N).eval 2 = (bin b N : ℤ) := by
  rw [sgnZ_eq_binZ_mul, eval_mul, binZ_eval]
  simp

/-- Coefficientwise absolute value of `sgnZ`. -/
noncomputable def chgZ (b : ℕ → Bool) (N : ℕ) : ℤ[X] :=
  ∑ k ∈ range N, C |prev b k - prev b (k + 1)| * X ^ k + C |prev b N| * X ^ N

theorem dom_sgnZ (b : ℕ → Bool) (N : ℕ) : Dom (sgnZ b N) (chgZ b N) :=
  (dom_sum _ _ _ fun k _ => dom_C_mul_X_pow _ k).add (dom_C_mul_X_pow _ N)

/-- The `ℓ¹` norm of the signed digit polynomial: the number of digit changes among
`0, b_0, …, b_{N-1}, 0`. -/
def chg (b : ℕ → Bool) (N : ℕ) : ℤ :=
  ∑ k ∈ range N, |prev b k - prev b (k + 1)| + |prev b N|

theorem chg_nonneg (b : ℕ → Bool) (N : ℕ) : 0 ≤ chg b N :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)

theorem chgZ_eval_one (b : ℕ → Bool) (N : ℕ) : (chgZ b N).eval 1 = chg b N := by
  simp [chgZ, chg, eval_finsetSum]

private theorem zeroOneCount_succ' (b : ℕ → Bool) (n : ℕ) :
    zeroOneCount b (n + 1) =
      zeroOneCount b n + if b n = false ∧ b (n + 1) = true then 1 else 0 := by
  rw [zeroOneCount, zeroOneCount, Finset.range_add_one, Finset.filter_insert]
  by_cases h : b n = false ∧ b (n + 1) = true <;> simp [h]

/-- Exact value: the changes among `0, b_0, …, b_N, 0` are twice the rises. -/
theorem chg_succ_eq (b : ℕ → Bool) :
    ∀ N, chg b (N + 1) = 2 * prev b 1 + 2 * (zeroOneCount b N : ℤ)
  | 0 => by
    cases hb : b 0 <;> simp [chg, prev, hb, zeroOneCount]
  | N + 1 => by
    have e : chg b (N + 2) = chg b (N + 1) - |prev b (N + 1)| +
        |prev b (N + 1) - prev b (N + 2)| + |prev b (N + 2)| := by
      unfold chg
      rw [sum_range_succ _ (N + 1)]
      ring
    rw [e, chg_succ_eq b N, zeroOneCount_succ']
    cases hb : b N <;> cases hb' : b (N + 1) <;> simp [prev, hb, hb']
    all_goals ring

/-- The signed digit polynomial has `ℓ¹` norm at most `2 · zeroOneCount + 2`. -/
theorem chg_le (b : ℕ → Bool) (N : ℕ) : chg b N ≤ 2 * (zeroOneCount b N : ℤ) + 2 := by
  cases N with
  | zero =>
    have : (0 : ℤ) ≤ (zeroOneCount b 0 : ℤ) := Nat.cast_nonneg _
    simp only [chg, prev, Finset.range_zero, Finset.sum_empty, abs_zero, add_zero]
    linarith
  | succ N =>
    rw [chg_succ_eq]
    have h1 := prev_le_one b 1
    have h2 : (zeroOneCount b N : ℤ) ≤ zeroOneCount b (N + 1) := by
      rw [zeroOneCount_succ']
      push_cast
      split_ifs <;> linarith
    linarith

/-! ### The carries of `P(x) = 0` on the signed digits -/

/-- `P(sgnZ b N)` as an integer polynomial. -/
noncomputable def scarryZ (P : ℤ[X]) (b : ℕ → Bool) (N : ℕ) : ℤ[X] :=
  ∑ j ∈ range (P.natDegree + 1), C (P.coeff j) * sgnZ b N ^ j

theorem scarryZ_eval_two (P : ℤ[X]) (b : ℕ → Bool) (N : ℕ) :
    (scarryZ P b N).eval 2 = P.eval (bin b N : ℤ) := by
  unfold scarryZ
  rw [eval_finsetSum, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, sgnZ_eval_two]

/-- `2^N ∣ P(bin b N)` when `P` vanishes at the 2-adic integer with digits `b`. -/
theorem scarryZ_dvd (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (1 : ℤ_[2]) (-1) o b)
    (P : ℤ[X]) (hroot : aeval (o 0) P = 0) (N : ℕ) :
    (2 : ℤ) ^ N ∣ (scarryZ P b N).eval 2 := by
  rw [scarryZ_eval_two]
  apply int_dvd_of_padic
  have hbin : (bin b N : ℤ_[2]) = o 0 - 2 ^ N * o N := by
    have := bin_affine o b horb N
    linear_combination this
  have hev : ((P.eval (bin b N : ℤ) : ℤ) : ℤ_[2]) = ∑ j ∈ range (P.natDegree + 1),
      (P.coeff j : ℤ_[2]) * (o 0 - 2 ^ N * o N) ^ j := by
    rw [eval_eq_sum_range]
    push_cast
    rw [hbin]
  have hr : (0 : ℤ_[2]) = ∑ j ∈ range (P.natDegree + 1), (P.coeff j : ℤ_[2]) * (o 0) ^ j := by
    rw [← hroot, aeval_eq_sum_range]
    simp [zsmul_eq_mul]
  have hdiff : ∑ j ∈ range (P.natDegree + 1), (P.coeff j : ℤ_[2]) * (o 0 - 2 ^ N * o N) ^ j =
      ∑ j ∈ range (P.natDegree + 1),
        (P.coeff j : ℤ_[2]) * ((o 0 - 2 ^ N * o N) ^ j - o 0 ^ j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← hr, sub_zero]
  rw [hev, hdiff]
  refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
  have := sub_dvd_pow_sub_pow (o 0 - 2 ^ N * o N) (o 0) j
  rw [sub_sub_cancel_left] at this
  exact (dvd_neg.mpr (dvd_mul_right _ _)).trans this

/-- Every truncation of `P(sgnZ b N)` below `N` is divisible by its power of two. -/
theorem truncSum_dvd (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (1 : ℤ_[2]) (-1) o b)
    (P : ℤ[X]) (hroot : aeval (o 0) P = 0) {n N : ℕ} (hn : n ≤ N) :
    (2 : ℤ) ^ n ∣ truncSum (scarryZ P b N) n :=
  truncSum_dvd_of_eval _ hn (scarryZ_dvd o b horb P hroot N)

/-- The `ℓ¹` mass of `P(sgnZ b N)` is at most `∑_j |P_j| (2 · zeroOneCount b N + 2)^j`. -/
theorem sum_abs_scarryZ_le (P : ℤ[X]) (b : ℕ → Bool) (N : ℕ) :
    ∑ m ∈ range N, |(scarryZ P b N).coeff m| ≤
      ∑ j ∈ range (P.natDegree + 1), |P.coeff j| * (2 * (zeroOneCount b N : ℤ) + 2) ^ j := by
  have hdom : Dom (scarryZ P b N)
      (∑ j ∈ range (P.natDegree + 1), C |P.coeff j| * chgZ b N ^ j) :=
    dom_sum _ _ _ fun j _ => (dom_C _).mul ((dom_sgnZ b N).pow j)
  have h2 := hdom.sum_abs_le N
  rw [eval_finsetSum] at h2
  simp only [eval_mul, eval_C, eval_pow, chgZ_eval_one] at h2
  refine h2.trans (Finset.sum_le_sum fun j _ => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (chg_nonneg b N) (chg_le b N) j)
    (abs_nonneg _)

/-- **Digit-change count with dead cutoffs.**  For every integer annihilator `P` of the 2-adic
integer with digits `b`: the number of cutoffs `1 ≤ n ≤ N` at which the signed carry does not
vanish is at most `∑_j |P_j| (2 · zeroOneCount b N + 2)^j`.  No hypothesis on `P`. -/
@[blueprint (title := "Signed carry count at the shift: live cutoffs are bounded by a polynomial in the 01 count")]
theorem digit_change_count_dead (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (1 : ℤ_[2]) (-1) o b) (P : ℤ[X]) (hroot : aeval (o 0) P = 0) (N : ℕ) :
    (((range N).filter (fun n => truncSum (scarryZ P b N) (n + 1) ≠ 0)).card : ℤ) ≤
      ∑ j ∈ range (P.natDegree + 1), |P.coeff j| * (2 * (zeroOneCount b N : ℤ) + 2) ^ j :=
  (card_carry_ne_zero_le _ N fun _ hn => truncSum_dvd o b horb P hroot hn).trans
    (sum_abs_scarryZ_le P b N)

/-- If `u` divides every coefficient of `P` except the constant one, the truncations of
`P(sgnZ b N)` at positive cutoffs are congruent to `P_0` modulo `u`. -/
theorem truncSum_scarryZ_sub (P : ℤ[X]) (b : ℕ → Bool) (N : ℕ) (u : ℤ)
    (hu : ∀ j, 1 ≤ j → u ∣ P.coeff j) (n : ℕ) :
    u ∣ truncSum (scarryZ P b N) (n + 1) - P.coeff 0 := by
  have hcoef : ∀ m, u ∣ (scarryZ P b N).coeff m - (C (P.coeff 0) : ℤ[X]).coeff m := by
    intro m
    unfold scarryZ
    rw [sum_range_succ', pow_zero, mul_one, coeff_add, add_sub_cancel_right, finsetSum_coeff]
    refine Finset.dvd_sum fun j _ => ?_
    rw [coeff_C_mul]
    exact dvd_mul_of_dvd_left (hu (j + 1) (by omega)) _
  have hconst : truncSum (C (P.coeff 0) : ℤ[X]) (n + 1) = P.coeff 0 := by
    unfold truncSum
    rw [sum_range_succ', Finset.sum_eq_zero fun x _ => by rw [coeff_C_succ, zero_mul],
      coeff_C_zero]
    ring
  rw [← hconst]
  unfold truncSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m _ => ?_
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (hcoef m) _

/-- **Digit-change count for the congruence class.**  Let `x` be a 2-adic integer with binary
digits `b` and `P(x) = 0`, where some integer `u` divides every coefficient of `P` except the
constant one.  Then `N ≤ ∑_j |P_j| (2 · zeroOneCount b N + 2)^j` for every `N`. -/
@[blueprint (title := "Digit changes at the shift: N <= sum |P_j| (2*zeroOne(N)+2)^j when u | P_j (j>=1), u does not divide P_0")]
theorem digit_change_count (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (1 : ℤ_[2]) (-1) o b) (P : ℤ[X]) (hroot : aeval (o 0) P = 0) (u : ℤ)
    (hu : ∀ j, 1 ≤ j → u ∣ P.coeff j) (hu0 : ¬ u ∣ P.coeff 0) (N : ℕ) :
    (N : ℤ) ≤
      ∑ j ∈ range (P.natDegree + 1), |P.coeff j| * (2 * (zeroOneCount b N : ℤ) + 2) ^ j := by
  have hne : ∀ n, n < N → truncSum (scarryZ P b N) (n + 1) ≠ 0 := by
    intro n _ h0
    have := truncSum_scarryZ_sub P b N u hu n
    rw [h0, zero_sub, dvd_neg] at this
    exact hu0 this
  exact (le_sum_abs_of_carry_ne_zero _ N (fun _ hn => truncSum_dvd o b horb P hroot hn) hne).trans
    (sum_abs_scarryZ_le P b N)

/-- The polynomial bound in the shape `c (z + 1)^D`. -/
theorem poly_bound (P : ℤ[X]) (z : ℕ) :
    (∑ j ∈ range (P.natDegree + 1), |P.coeff j| * (2 * (z : ℤ) + 2) ^ j) ≤
      (((∑ j ∈ range (P.natDegree + 1), (P.coeff j).natAbs * 2 ^ j) *
        (z + 1) ^ P.natDegree : ℕ) : ℤ) := by
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ P.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hz : (1 : ℤ) ≤ (z : ℤ) + 1 := by
    have : (0 : ℤ) ≤ (z : ℤ) := Nat.cast_nonneg _
    linarith
  calc |P.coeff j| * (2 * (z : ℤ) + 2) ^ j
      = |P.coeff j| * 2 ^ j * ((z : ℤ) + 1) ^ j := by
        rw [show 2 * (z : ℤ) + 2 = 2 * ((z : ℤ) + 1) by ring, mul_pow]
        ring
    _ ≤ |P.coeff j| * 2 ^ j * ((z : ℤ) + 1) ^ P.natDegree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hj') (by positivity)

/-- **Transition power law at the shift, congruence class.**  In the shape of
`CollatzTransitionFloor.InjectiveTransitionPolynomialBound`: `N ≤ c (zeroOneCount b N + 1)^D`
with `D` the degree of `P` and `c = ∑_j |P_j| 2^j`. -/
@[blueprint (title := "Transition power law at the shift for the congruence class: N <= c (zeroOne(N)+1)^deg P")]
theorem transition_powerLaw_of_congruence (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (1 : ℤ_[2]) (-1) o b) (P : ℤ[X]) (hroot : aeval (o 0) P = 0) (u : ℤ)
    (hu : ∀ j, 1 ≤ j → u ∣ P.coeff j) (hu0 : ¬ u ∣ P.coeff 0) (N : ℕ) :
    N ≤ (∑ j ∈ range (P.natDegree + 1), (P.coeff j).natAbs * 2 ^ j) *
      (zeroOneCount b N + 1) ^ P.natDegree := by
  have h := digit_change_count o b horb P hroot u hu hu0 N
  exact_mod_cast h.trans (poly_bound P (zeroOneCount b N))

/-! ### Instance: the 2-adic roots of `17 x² = 1` -/

/-- Non-vacuity: `ℤ_[2]` contains a root of `17 x² = 1`. -/
theorem exists_inv_sqrt_seventeen : ∃ s : ℤ_[2], 17 * s ^ 2 = 1 := by
  obtain ⟨s, hs⟩ := exists_sqrt_seventeen
  have hu : IsUnit (17 : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (norm_int_eq_one_of_odd (Y := 17) (by decide))
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  exact ⟨s * w, by linear_combination (17 * w ^ 2) * hs + (17 * w + 1) * hw⟩

/-- **Both 2-adic roots of `17 x² = 1` have at least `√(N / 69) - 1` occurrences of `01` among
their first `N` binary digits.** -/
@[blueprint (title := "The 2-adic roots of 17 x^2 = 1 have N <= 69 (zeroOne(N)+1)^2 in binary")]
theorem inv_sqrt_seventeen_transitions (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (1 : ℤ_[2]) (-1) o b) (h17 : 17 * o 0 ^ 2 = 1) (N : ℕ) :
    N ≤ 69 * (zeroOneCount b N + 1) ^ 2 := by
  have hcoeff : ∀ j, (C 17 * X ^ 2 - C 1 : ℤ[X]).coeff j =
      17 * (if j = 2 then 1 else 0) - (if j = 0 then 1 else 0) := by
    intro j
    rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
  have hP : (C 17 * X ^ 2 - C 1 : ℤ[X]).natDegree = 2 := by
    rw [natDegree_sub_C, natDegree_C_mul_X_pow 2 17 (by norm_num)]
  have hroot : aeval (o 0) (C 17 * X ^ 2 - C 1 : ℤ[X]) = 0 := by
    rw [map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_C]
    simp only [map_ofNat, map_one]
    linear_combination h17
  have h := transition_powerLaw_of_congruence o b horb _ hroot 17
    (fun j hj => by
      rw [hcoeff, if_neg (show ¬ j = 0 by omega), sub_zero]
      exact dvd_mul_right _ _)
    (by rw [hcoeff]; decide) N
  rw [hP] at h
  have hc : ∑ j ∈ range (2 + 1), ((C 17 * X ^ 2 - C 1 : ℤ[X]).coeff j).natAbs * 2 ^ j = 69 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcoeff]
    decide
  rwa [hc] at h

/-! ### Dead cutoffs: the intrinsic carry, the open node, and a control -/

theorem X_pow_dvd_sgnZ_sub (b : ℕ → Bool) {n N : ℕ} (h : n ≤ N) :
    (X : ℤ[X]) ^ n ∣ sgnZ b N - sgnZ b n := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sgnZ_succ, show sgnZ b N + C (prev b (N + 1)) * (X ^ (N + 1) - X ^ N) - sgnZ b n =
      (sgnZ b N - sgnZ b n) + C (prev b (N + 1)) * (X ^ N * (X - 1)) by ring]
    exact dvd_add ih (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow X hN) _) _)

/-- The coefficients of `P(sgnZ b N)` below `n ≤ N` do not depend on `N`. -/
theorem coeff_scarryZ_stable (P : ℤ[X]) (b : ℕ → Bool) {m n N : ℕ} (hm : m < n) (hn : n ≤ N) :
    (scarryZ P b N).coeff m = (scarryZ P b n).coeff m := by
  have hdvd : (X : ℤ[X]) ^ n ∣ scarryZ P b N - scarryZ P b n := by
    unfold scarryZ
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right ((X_pow_dvd_sgnZ_sub b hn).trans (sub_dvd_pow_sub_pow _ _ _)) _
  have := (X_pow_dvd_iff.mp hdvd) m hm
  rwa [coeff_sub, sub_eq_zero] at this

theorem truncSum_scarryZ_stable (P : ℤ[X]) (b : ℕ → Bool) {n N : ℕ} (hn : n ≤ N) :
    truncSum (scarryZ P b N) n = truncSum (scarryZ P b n) n :=
  Finset.sum_congr rfl fun m hm => by rw [coeff_scarryZ_stable P b (mem_range.mp hm) hn]

/-- The signed carry numerator `S_n` of `P` on the digits `b` (the carry is `S_n / 2^n`). -/
noncomputable def scarry (P : ℤ[X]) (b : ℕ → Bool) (n : ℕ) : ℤ := truncSum (scarryZ P b n) n

/-- The number of live cutoffs `1 ≤ n ≤ N`, those with `S_n ≠ 0`. -/
noncomputable def liveCount (P : ℤ[X]) (b : ℕ → Bool) (N : ℕ) : ℕ :=
  ((range N).filter (fun n => scarry P b (n + 1) ≠ 0)).card

/-- **Live cutoffs are polynomially few in the `01` count**, for every integer annihilator. -/
@[blueprint (title := "Live signed-carry cutoffs at the shift: liveCount(N) <= c (zeroOne(N)+1)^deg P for every annihilator")]
theorem liveCount_le (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (1 : ℤ_[2]) (-1) o b) (P : ℤ[X]) (hroot : aeval (o 0) P = 0) (N : ℕ) :
    liveCount P b N ≤ (∑ j ∈ range (P.natDegree + 1), (P.coeff j).natAbs * 2 ^ j) *
      (zeroOneCount b N + 1) ^ P.natDegree := by
  have h := digit_change_count_dead o b horb P hroot N
  have e : (range N).filter (fun n => scarry P b (n + 1) ≠ 0) =
      (range N).filter (fun n => truncSum (scarryZ P b N) (n + 1) ≠ 0) := by
    refine Finset.filter_congr fun n hn => ?_
    rw [scarry, truncSum_scarryZ_stable P b (Nat.succ_le_of_lt (mem_range.mp hn))]
  rw [← e] at h
  exact_mod_cast h.trans (poly_bound P (zeroOneCount b N))

/-- In the congruence class every cutoff is live. -/
theorem liveCount_eq_of_congruence (P : ℤ[X]) (b : ℕ → Bool) (u : ℤ)
    (hu : ∀ j, 1 ≤ j → u ∣ P.coeff j) (hu0 : ¬ u ∣ P.coeff 0) (N : ℕ) :
    liveCount P b N = N := by
  unfold liveCount
  rw [Finset.filter_true_of_mem, card_range]
  intro n _ h0
  have := truncSum_scarryZ_sub P b (n + 1) u hu n
  rw [show truncSum (scarryZ P b (n + 1)) (n + 1) = scarry P b (n + 1) from rfl, h0, zero_sub,
    dvd_neg] at this
  exact hu0 this

/-- **Open node (the transition rung at the shift member).**  Every algebraic irrational 2-adic
integer has polynomially many `01` occurrences in its binary expansion: the `q = 1`, `d = -1`
sibling of `CollatzTransitionFloor.InjectiveTransitionPolynomialBound`.

Believed true (implied by `CollatzFamily.TwoAdicBorel`,
`shiftTransitionPolynomialBound_of_twoAdicBorel`).  Proved here on the congruence
class (`transition_powerLaw_of_congruence`).  In general the best unconditional statement in this
repository is the logarithmic floor; in the literature the real base-`b` analogue is known with
`(log N)^{3/2}`-type bounds for every algebraic irrational (Bugeaud and Evertse 2008, recalled
from a search snippet, unread).  Unproved premise for the carry route: `ShiftLiveCutoffDensity`.
Mechanism for the premise: none known. -/
def ShiftTransitionPolynomialBound : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (1 : ℤ_[2]) (-1) o b →
    IsAlgebraic ℤ (o 0) → Injective o →
    ∃ D L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ D

/-- **Open premise (the wall of the signed carry count).**  Every algebraic irrational 2-adic
integer has an integer annihilator whose live cutoffs have positive lower density.

Evidence: for twelve square roots about 85% of the cutoffs below 400 are
live (`experiments/conjugate_drift/digit_change.py`; control: the congruence class has no dead
cutoff, as proved).  That is evidence about generic-looking digits, which already have linearly
many transitions; the premise matters only for a hypothetical sparse expansion, where
`liveCount_le` forces most cutoffs to be dead.  So the premise is not easier than the node it
implies: it restates where a proof must work (exclude exact vanishing of
`∑_{m<n} A_m 2^m` on long gaps). -/
def ShiftLiveCutoffDensity : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (1 : ℤ_[2]) (-1) o b →
    IsAlgebraic ℤ (o 0) → Injective o →
    ∃ (P : ℤ[X]) (L K : ℕ), aeval (o 0) P = 0 ∧ ∀ N, N ≤ L + K * liveCount P b N

/-- **Edge: a positive lower density of live cutoffs gives the polynomial transition count.** -/
@[blueprint (title := "Positive lower density of live signed-carry cutoffs implies the polynomial transition count at the shift")]
theorem shiftTransitionPolynomialBound_of_liveDensity (h : ShiftLiveCutoffDensity) :
    ShiftTransitionPolynomialBound := by
  intro o b horb halg hinj
  obtain ⟨P, L, K, hroot, hK⟩ := h o b horb halg hinj
  refine ⟨P.natDegree, L, K * ∑ j ∈ range (P.natDegree + 1), (P.coeff j).natAbs * 2 ^ j,
    fun N => ?_⟩
  have h1 := liveCount_le o b horb P hroot N
  calc N ≤ L + K * liveCount P b N := hK N
    _ ≤ L + K * ((∑ j ∈ range (P.natDegree + 1), (P.coeff j).natAbs * 2 ^ j) *
          (zeroOneCount b N + 1) ^ P.natDegree) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left K h1) L
    _ = L + K * (∑ j ∈ range (P.natDegree + 1), (P.coeff j).natAbs * 2 ^ j) *
          (zeroOneCount b N + 1) ^ P.natDegree := by rw [mul_assoc]

/-! ### Control: a dead cutoff on an actual quadratic irrational -/

theorem bin_lt (b : ℕ → Bool) : ∀ n, bin b n < 2 ^ n
  | 0 => by simp [bin]
  | n + 1 => by
    have := bin_lt b n
    simp only [bin]
    split_ifs <;> rw [pow_succ] <;> omega

theorem truncSum_add_X_pow_mul (B R : ℤ[X]) (n : ℕ) :
    truncSum (B + X ^ n * R) n = truncSum B n := by
  unfold truncSum
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeff_add, coeff_X_pow_mul', if_neg (not_le.mpr (mem_range.mp hm)), add_zero]

theorem truncSum_eq_eval (B : ℤ[X]) (n : ℕ) (h : B.natDegree < n) :
    truncSum B n = B.eval 2 := (eval_eq_sum_range' h 2).symm

theorem scarryZ_sq_sub_C (d : ℤ) (b : ℕ → Bool) (N : ℕ) :
    scarryZ (X ^ 2 - C d) b N = sgnZ b N ^ 2 - C d := by
  have hcoeff : ∀ j, (X ^ 2 - C d : ℤ[X]).coeff j =
      (if j = 2 then 1 else 0) - (if j = 0 then d else 0) := by
    intro j
    rw [coeff_sub, coeff_X_pow, coeff_C]
  unfold scarryZ
  rw [natDegree_X_pow_sub_C, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hcoeff]
  norm_num
  ring

/-- A 2-adic square root of `17` congruent to `9` modulo `16` (in fact modulo `32`). -/
theorem exists_sqrt_seventeen_near_nine :
    ∃ y : ℤ_[2], y ^ 2 = 17 ∧ (2 : ℤ_[2]) ^ 4 ∣ y - 9 := by
  have h9 : ‖(9 : ℤ_[2])‖ = 1 := norm_int_eq_one_of_odd (Y := 9) (by decide)
  have h18 : ‖(18 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [show (18 : ℤ_[2]) = 2 * 9 by norm_num, norm_mul, h9, mul_one]
    simpa using PadicInt.norm_p (p := 2)
  have h64 : ‖(64 : ℤ_[2])‖ = ((2 : ℝ)⁻¹) ^ 6 := by
    rw [show (64 : ℤ_[2]) = 2 ^ 6 by norm_num, CollatzSubspace.norm_two_pow']
  let F : (ℤ_[2])[X] := X ^ 2 - C 17
  have hev : aeval (9 : ℤ_[2]) F = 64 := by norm_num [F]
  have hder : aeval (9 : ℤ_[2]) F.derivative = 18 := by norm_num [F]
  obtain ⟨y, hy, hnear, _⟩ := hensels_lemma (p := 2) (F := F) (a := 9) (by
    rw [hev, hder, h64, h18]
    norm_num)
  have hy17 : y ^ 2 = 17 := sub_eq_zero.mp (by simpa [F] using hy)
  rw [hder, h18] at hnear
  have hother : ‖y + 9‖ = (2 : ℝ)⁻¹ := by
    have hn : ‖y - 9‖ ≠ ‖(18 : ℤ_[2])‖ := by rw [h18]; exact ne_of_lt hnear
    have h := PadicInt.norm_add_eq_max_of_ne hn
    rw [h18, max_eq_right hnear.le] at h
    rw [show y + 9 = y - 9 + 18 by ring]
    exact h
  have hprod : (y - 9) * (y + 9) = -64 := by linear_combination hy17
  have hnorm := congrArg norm hprod
  rw [norm_mul, hother, norm_neg, h64] at hnorm
  have hle : ‖y - 9‖ ≤ (2 : ℝ) ^ (-(4 : ℤ)) := by
    norm_num at hnorm ⊢
    linarith
  refine ⟨y, hy17, ?_⟩
  simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using
    (PadicInt.norm_le_pow_iff_mem_span_pow (y - 9) 4).mp hle

/-- **Control: dead cutoffs exist on an actual quadratic irrational.**  The 2-adic square root
of `17` that is `≡ 9 (mod 16)` has binary digits `1, 0, 0, 1, …`, signed digit polynomial
`-1 + X - X³ + X⁴ + …`, and `∑_{j+k<4} s_j s_k 2^{j+k} = 1 - 4 + 4 + 16 = 17`: the signed carry
of `X² - 17` vanishes at the cutoff `4`.  So the congruence hypothesis of `digit_change_count`
cannot be replaced by irrationality in the proof of nonvanishing. -/
@[blueprint (title := "A 2-adic square root of 17 has a dead signed-carry cutoff at n = 4")]
theorem exists_sqrt_seventeen_dead_cutoff :
    ∃ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (1 : ℤ_[2]) (-1) o b ∧ o 0 ^ 2 = 17 ∧
      Injective o ∧ scarry (X ^ 2 - C 17) b 4 = 0 := by
  obtain ⟨y, hy, z, hz⟩ := exists_sqrt_seventeen_near_nine
  obtain ⟨o, b, h0, ho⟩ := exists_orbit 1 (-1) (by decide) (by decide) y
  have ho' : IsOrbit (1 : ℤ_[2]) (-1) o b := by simpa using ho
  have hinj : Injective o := by
    by_contra h
    exact CollatzRational.not_isRat_of_sq_eq_seventeen (h0 ▸ hy)
      (rational_of_not_injective (R := ℤ_[2]) 1 (-1) (by decide) o b ho h)
  have hbin : bin b 4 = 9 := by
    have haff := bin_affine o b ho' 4
    rw [h0] at haff
    have hdvd : (2 : ℤ) ^ 4 ∣ (bin b 4 : ℤ) - 9 := by
      apply int_dvd_of_padic
      refine ⟨z - o 4, ?_⟩
      push_cast
      linear_combination haff + hz
    have hlt := bin_lt b 4
    norm_num at hdvd hlt
    omega
  have hb : b 0 = true ∧ b 1 = false ∧ b 2 = false ∧ b 3 = true := by
    rcases hb0 : b 0 <;> rcases hb1 : b 1 <;> rcases hb2 : b 2 <;> rcases hb3 : b 3 <;>
      simp [bin, hb0, hb1, hb2, hb3] at hbin ⊢
  have hG : sgnZ b 4 = -1 + X - X ^ 3 + X ^ 4 := by
    unfold sgnZ
    simp [Finset.sum_range_succ, prev, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    ring
  have hsplit : (-1 + X - X ^ 3 + X ^ 4 : ℤ[X]) ^ 2 - C 17 =
      (-16 - 2 * X + X ^ 2 + 2 * X ^ 3) +
        X ^ 4 * (-4 + 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) := by
    rw [show (C 17 : ℤ[X]) = 17 from map_ofNat C 17]
    ring
  refine ⟨o, b, ho', h0 ▸ hy, hinj, ?_⟩
  unfold scarry
  rw [scarryZ_sq_sub_C, hG, hsplit, truncSum_add_X_pow_mul,
    truncSum_eq_eval _ _ (Nat.lt_succ_of_le (by compute_degree))]
  norm_num

/-- The proposed transfer "an irrational quadratic point has no dead cutoff". -/
def QuadraticShiftCarryZeroFree : Prop :=
  ∀ (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (1 : ℤ_[2]) (-1) o b → o 0 ^ 2 = d →
    Injective o → ∀ n, 1 ≤ n → scarry (X ^ 2 - C d) b n ≠ 0

/-- **Refuted.**  Irrationality does not exclude dead cutoffs.  This refutes zero-freeness only:
the density of dead cutoffs (`ShiftLiveCutoffDensity`) is untouched. -/
@[blueprint (title := "Irrationality does not exclude dead signed-carry cutoffs at the shift")]
theorem not_quadraticShiftCarryZeroFree : ¬ QuadraticShiftCarryZeroFree := by
  intro h
  obtain ⟨o, b, ho, hy, hinj, hz⟩ := exists_sqrt_seventeen_dead_cutoff
  exact h 17 o b ho hy hinj 4 (by norm_num) hz

/-! ### Edges from the dichotomy: both transition nodes sit below the headline -/

/-- A normal itinerary has linearly many `01` occurrences: `N ≤ L + 8 (zeroOneCount b N + 1)`. -/
theorem zeroOne_linear_of_normal (b : ℕ → Bool) (h : IsNormalSequence 2 (bits b)) :
    ∃ L : ℕ, ∀ N, N ≤ L + 8 * (zeroOneCount b N + 1) := by
  have hlim := h [0, 1] (by simp) (by simp)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) / 8 < (countOccurrences [0, 1] ((List.range n).map (bits b)) : ℝ) / n :=
    hlim.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hle : ∀ n, countOccurrences [0, 1] ((List.range n).map (bits b)) ≤ zeroOneCount b n := by
    intro n
    rw [countOccurrences_range_map]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, List.length_cons, List.length_nil] at hi
    obtain ⟨_, hin, hm⟩ := hi
    have h0 := hm 0 (by norm_num)
    have h1 := hm 1 (by norm_num)
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, ?_⟩
    · cases hb : b i <;> simp_all [bits]
    · cases hb : b (i + 1) <;> simp_all [bits]
  refine ⟨max N₀ 1, fun N => ?_⟩
  rcases le_or_gt N (max N₀ 1) with hN | hN
  · omega
  · have hNpos : (0 : ℝ) < N := by
      have : 0 < N := by omega
      exact_mod_cast this
    have h1 := hN₀ N (by omega)
    rw [lt_div_iff₀ hNpos] at h1
    have h2 : (countOccurrences [0, 1] ((List.range N).map (bits b)) : ℝ) ≤ zeroOneCount b N := by
      exact_mod_cast hle N
    have h3 : (N : ℝ) < 8 * zeroOneCount b N := by linarith
    have h4 : N < 8 * zeroOneCount b N := by exact_mod_cast h3
    omega

/-- **Edge: the 2-adic Borel statement gives the polynomial transition count at the shift.** -/
theorem shiftTransitionPolynomialBound_of_twoAdicBorel (h : CollatzFamily.TwoAdicBorel) :
    ShiftTransitionPolynomialBound := by
  intro o b horb halg hinj
  rcases h o b (by simpa using horb) halg with h1 | h1
  · exact absurd hinj h1
  · obtain ⟨L, hL⟩ := zeroOne_linear_of_normal b h1
    exact ⟨1, L, 8, fun N => by simpa using hL N⟩

/-- **Edge: the dichotomy at `q = 3` gives the polynomial transition count for `3x + 1`.**
`CollatzTransitionFloor.InjectiveTransitionPolynomialBound` is a consequence of the headline;
no converse and no mechanism is known. -/
theorem injectiveTransitionPolynomialBound_of_dichotomy (h : AlgebraicDichotomy 3) :
    InjectiveTransitionPolynomialBound := by
  intro o b horb halg hinj
  rcases h o b (by simpa using horb) halg with h1 | h1
  · exact absurd hinj h1
  · obtain ⟨L, hL⟩ := zeroOne_linear_of_normal b h1
    exact ⟨1, L, 8, fun N => by simpa using hL N⟩

end NormalNumbers.ConjugateDrift.CollatzDigitChange
