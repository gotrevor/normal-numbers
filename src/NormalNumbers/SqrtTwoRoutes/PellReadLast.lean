/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PellGreedy
import NormalNumbers.SqrtTwoRoutes.PellExtreme

/-!
# The last greedy Pell digit, read from the phase; the literal `0`-or-`5` criterion

* `last_digit`: for every `M > 0`, the canonical last Pell digit of `M` is
  `⌊β · fract (α M)⌋`.
* `extreme_digit_iff`: the last digit of `2^n + 5` is `0` or `5` iff `4α < y (n + 1)`.
* **`eleven_iff_extreme_digit`**: binary `11` recurs in unscaled `√2` iff the literal extreme
  last digits recur.

**Weight.**  An exact restatement of the headline as a last-digit question.  It claims no
recurrence.
-/

namespace NormalNumbers.SqrtTwoRoutes.PellReadLast
open NormalNumbers.SqrtTwoRoutes.PellGreedy

/-- One multiplication by beta reads the bottom digit and shifts the remaining phase. -/
theorem read_step (n M : ℕ) :
    beta * phi (n+1) M = t n M + phi n (h n M) := by
  induction n generalizing M with
  | zero =>
    rw [phi_succ]
    simp [U_one, phi, g, t, h, Nat.mod_one]
    linear_combination (M:ℝ) * alpha_mul_beta
  | succ n ih =>
    let r := M % U (n+2)
    let d := M / U (n+2)
    have hr : r < U (n+2) := Nat.mod_lt _ (U_pos (n+1))
    obtain ⟨hd,hm⟩ := divmod (d := d) ((h_bound n r).1 hr)
    rw [phi_succ (n+1)]
    change beta * ((d:ℝ)*alpha^(n+2) + phi (n+1) r) =
      (t n r:ℝ) + phi (n+1) (d*U (n+1)+h n r)
    rw [phi_succ n (d*U (n+1)+h n r), hd, hm, pow_succ alpha (n+1), mul_add, ih]
    linear_combination (d:ℝ)*alpha^(n+1)*alpha_mul_beta

theorem phi_unit (n r : ℕ) (hr : r < U (n+1)) : 0 ≤ phi n r ∧ phi n r < 1 := by
  refine ⟨(phi_nonneg n r hr).1, ?_⟩
  have hp : 0 < alpha^n*(1-alpha) :=
    mul_pos (pow_pos alpha_pos _) (by linarith [five_alpha_lt, alpha_pos])
  linarith [(phi_upper n r).1 hr]

theorem alpha_phase (n M : ℕ) (hM : M < U (n+1)) :
    Int.fract (alpha*(M:ℝ)) = phi n M := by
  obtain ⟨lo,hi⟩ := phi_unit n M hM
  apply Int.fract_eq_iff.mpr
  refine ⟨lo,hi,6*(M:ℤ)-(g n M:ℤ),?_⟩
  unfold phi
  push_cast
  linear_combination (M:ℝ)*alpha_add_beta

theorem last_digit (M : ℕ) (hM : 0 < M) : (greedyDigits M).getLast? =
    some ⌊beta * Int.fract (alpha*(M:ℝ))⌋₊ := by
  have hb : M < U (M+2) := (lt_U M).trans_le (U_mono (by omega))
  obtain ⟨l,hl⟩ := dig_last M M
  obtain ⟨l',hl'⟩ := dropWhile_append_last l _ (hl ▸ dig_ne_zero (M+1) M hb hM)
  rw [greedyDigits_eq (M+1) M hb, hl, hl', List.getLast?_append, List.getLast?_singleton]
  simp only [Option.some_or, Option.some.injEq]
  rw [alpha_phase (M+1) M hb, read_step]
  obtain ⟨lo,hi⟩ := phi_unit M (h M M) ((h_bound M M).1 hb)
  symm
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩

open NormalNumbers.SqrtTwoRoutes.PellBeatty11
open NormalNumbers.SqrtTwoRoutes.PellExtreme
open NormalNumbers.SqrtTwoRoutes.TripleCountFive

theorem extreme_floor (v : ℝ) (hv : 0 ≤ v ∧ v < 1) :
    (⌊beta*v⌋₊ = 0 ∨ ⌊beta*v⌋₊ = 5) ↔ v < alpha ∨ 5*alpha ≤ v := by
  have hb : 0 < beta := by unfold beta; positivity
  have h0 := mul_nonneg hb.le hv.1
  have h6 : beta*v < 6 := by
    have := mul_lt_mul_of_pos_left hv.2 hb
    linarith [alpha_add_beta, alpha_pos]
  have h1 : beta*alpha = 1 := by rw [mul_comm, alpha_mul_beta]
  have h5 : beta*(5*alpha) = 5 := by linear_combination 5*h1
  rw [Nat.floor_eq_iff h0, Nat.floor_eq_iff h0]
  norm_num only [Nat.cast_zero, Nat.cast_ofNat, zero_add, Nat.reduceAdd] 
  constructor
  · rintro (h|h)
    · left; apply lt_of_mul_lt_mul_left _ hb.le; linarith
    · right; apply le_of_mul_le_mul_left _ hb; linarith
  · rintro (h|h)
    · exact Or.inl ⟨h0, by linarith [mul_lt_mul_of_pos_left h hb]⟩
    · exact Or.inr ⟨by linarith [mul_le_mul_of_nonneg_left h hb.le], by linarith⟩

theorem shifted_phase (n : ℕ) :
    Int.fract (alpha * ((2^n+5:ℕ):ℝ)) = Int.fract (5*α-y (n+1)) := by
  have he : Int.fract (-((2:ℝ)^n*α)) = y (n+1) := by
    rw [← neg_mul]; unfold α y; exact phase_eq n
  rw [← he, show Int.fract (-((2:ℝ)^n*α)) = -((2:ℝ)^n*α)-↑⌊-((2:ℝ)^n*α)⌋ from rfl]
  push_cast
  change Int.fract (α * ((2:ℝ)^n+5)) = _
  rw [show 5*α-(-((2:ℝ)^n*α)-↑⌊-((2:ℝ)^n*α)⌋) =
    α*((2:ℝ)^n+5)+↑⌊-((2:ℝ)^n*α)⌋ by ring, Int.fract_add_intCast]

theorem orbit_positive (m : ℕ) : 0 < y m := by
  unfold y
  apply Int.fract_pos.mpr
  intro eqn
  have hi := (irrational_iff_ne_rational _).mp irrational_sqrt_two
    ⌊(2:ℝ)^m * Real.sqrt 2⌋ (2^m)
  apply hi (by positivity)
  rw [eq_div_iff (by positivity)]
  push_cast
  linarith

theorem extreme_phase (Y : ℝ) (hY : 0 < Y ∧ Y < 1) :
    (Int.fract (5*α-Y) < α ∨ 5*α ≤ Int.fract (5*α-Y)) ↔ 4*α < Y := by
  by_cases h : Y ≤ 5*α
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith [five_α_lt_one]⟩]
    constructor
    · rintro (h'|h') <;> linarith
    · intro h'; left; linarith
  · have hf : Int.fract (5*α-Y) = 5*α-Y+1 := by
      apply Int.fract_eq_iff.mpr
      exact ⟨by linarith [α_pos], by linarith, -1, by norm_num⟩
    rw [hf]
    exact ⟨fun _ => by linarith [α_pos], fun _ => Or.inr (by linarith)⟩

def ExtremeDigit (n : ℕ) : Prop :=
  (greedyDigits (2^n+5)).getLast? = some 0 ∨ (greedyDigits (2^n+5)).getLast? = some 5

theorem extreme_digit_iff (n : ℕ) : ExtremeDigit n ↔ 4*α < y (n+1) := by
  unfold ExtremeDigit
  rw [last_digit (2^n+5) (by positivity)]
  simp only [Option.some.injEq]
  rw [extreme_floor _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, shifted_phase]
  exact extreme_phase _ ⟨orbit_positive _, y_lt_one _⟩

theorem eleven_iff_extreme_digit :
    Recurs (Real.sqrt 2) [1,1] ↔ ∀ N, ∃ n ≥ N, ExtremeDigit n := by
  rw [eleven_iff_extreme]
  constructor <;> intro h N <;> obtain ⟨n,hn,hit⟩ := h (N+1) <;> refine ⟨n,by omega,?_⟩
  · exact (extreme_digit_iff _).mpr
      (lt_of_le_of_ne ((extreme_iff n (by omega)).mp hit) (y_ne_four_α _).symm)
  · exact (extreme_iff n (by omega)).mpr ((extreme_digit_iff _).mp hit).le

end NormalNumbers.SqrtTwoRoutes.PellReadLast
