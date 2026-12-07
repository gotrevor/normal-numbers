/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Greedy Pell numeration: `⌊β k⌋ + 1` appends a zero 🔢

A step on the unscaled `√2` route.  Let
`β = 3 + 2√2`, `α = 3 - 2√2 = 1/β`, and `U 0 = 0, U 1 = 1, U (j+2) = 6 U (j+1) - U j`
(here built without subtraction from the pair `(U, D)`, with `D j = U j - U (j-1)`,
stepping `(U, D) ↦ (5U + D, 4U + D)`).

The greedy algorithm is the honest one: `dig n r` lists the quotients of `r` by
`U n, U (n-1), …, U 1`, most significant first, each remainder passed down.  `greedyDigits M`
is `dig M M` with its leading zeros dropped (`M < U (M+1)`, so level `M` always suffices, and
any sufficient level gives the same list: `greedyDigits_eq`).  No digit string is assumed to be
admissible anywhere.

* `shift_dig`: for `0 < k < U (n+1)`, `dig (n+1) (⌊β k⌋₊ + 1) = dig n k ++ [0]`.
* `greedyDigits_shift`: for `0 < k`, `greedyDigits (⌊β k⌋₊ + 1) = greedyDigits k ++ [0]`.
* `beatty_iff_last_zero`: for `0 < m`, `m = ⌊β k⌋₊` for some natural `k` iff the greedy
  expansion of `m + 1` ends in `0`.  Level form: `beatty_iff_dig`.
* `floor_floor`: `⌊β ⌊β k⌋₊⌋₊ = 6 ⌊β k⌋₊ - k`.

Mechanism.  `g n r` is the value of the greedy digits of `r` read one place up, and
`φ n r = g n r - β r = Σ dᵢ αⁱ` because `β U i = U (i+1) - αⁱ` (`beta_U`).  Two states bound
it, by induction on the level, with no language characterization needed:
`r < U (n+1) → φ ≤ 1 - αⁿ(1-α)` (free) and `r < D (n+1) → φ ≤ 1 - αⁿ` (after a top digit 5).
The identities used are `1 - 5α = α(1-α)` and `5α < 1`.  So `0 < φ < 1` for `r > 0`, that is
`g n r = ⌊β r⌋ + 1`.  The matching integer bounds (`g_bound`) say the shifted digits are again
greedy.  The converse uses the unshift `h` and the last digit `t`: `g n (h n M) + t n M = M`.

Scope: an exact numeration identity.  It converts membership of `2^n + 4` in the Beatty set
into the last greedy digit of `2^n + 5`; it says nothing about how often that digit is zero.
The real-to-binary bridge for `√2` is the sibling lane's and is not here.
-/

namespace NormalNumbers.SqrtTwoRoutes.PellGreedy

/-! ## The Pell scale -/

/-- `(U n, D n)` with `D n = U n - U (n-1)` (and `D 0 = 1`). -/
def UD : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => (5 * (UD n).1 + (UD n).2, 4 * (UD n).1 + (UD n).2)

/-- `U 0 = 0, U 1 = 1, U 2 = 6, U 3 = 35, …` -/
def U (n : ℕ) : ℕ := (UD n).1

/-- `D n = U n - U (n-1)`: `1, 1, 5, 29, …` -/
def D (n : ℕ) : ℕ := (UD n).2

@[simp] lemma U_zero : U 0 = 0 := rfl
@[simp] lemma D_zero : D 0 = 1 := rfl
lemma U_succ (n : ℕ) : U (n+1) = 5 * U n + D n := rfl
lemma D_succ (n : ℕ) : D (n+1) = 4 * U n + D n := rfl
@[simp] lemma U_one : U 1 = 1 := rfl
@[simp] lemma U_two : U 2 = 6 := rfl
@[simp] lemma D_one : D 1 = 1 := rfl

lemma D_pos (n : ℕ) : 0 < D n := by
  induction n with
  | zero => simp
  | succ n ih => rw [D_succ]; omega

lemma U_pos (n : ℕ) : 0 < U (n+1) := by rw [U_succ]; have := D_pos n; omega

lemma D_le_U (n : ℕ) : D (n+1) ≤ U (n+1) := by rw [U_succ, D_succ]; omega

/-- The Pell recurrence, subtraction-free. -/
lemma U_rec (n : ℕ) : U (n+2) + U n = 6 * U (n+1) := by
  rw [U_succ (n+1), D_succ n, U_succ n]; ring

lemma U_le_succ (n : ℕ) : U n ≤ U (n+1) := by rw [U_succ]; omega

lemma U_mono {n m : ℕ} (h : n ≤ m) : U n ≤ U m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (U_le_succ _)

lemma lt_U (n : ℕ) : n < U (n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [U_succ (n+1)]; have := D_pos (n+1); omega

/-! ## Greedy digits, the shifted value, the unshift -/

/-- Greedy digits of `r` at places `n, …, 1` (most significant first). -/
def dig : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, r => (r / U (n+1)) :: dig n (r % U (n+1))

/-- The value of `dig n r` read one place up: digit at place `i` weighs `U (i+1)`. -/
def g : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, r => (r / U (n+1)) * U (n+2) + g n (r % U (n+1))

/-- The value of the greedy digits of `M` at places `n+1, …, 2`, read one place down
(the place-1 digit is dropped). -/
def h : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, M => (M / U (n+2)) * U (n+1) + h n (M % U (n+2))

/-- The place-1 greedy digit of `M` at level `n+1`. -/
def t : ℕ → ℕ → ℕ
  | 0, M => M
  | n + 1, M => t n (M % U (n+2))

lemma divmod {d x u : ℕ} (hx : x < u) : (d * u + x) / u = d ∧ (d * u + x) % u = x := by
  have hu : 0 < u := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hu, Nat.div_eq_of_lt hx, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

/-- One greedy step at scale `A` with tail scale `Dn ≤ A`: the top digit is at most 5,
and it is 5 only over a remainder below `Dn`; below `4A + Dn` it is at most 4, and 4 only
over a remainder below `Dn`. -/
lemma top_digit {r A Dn : ℕ} (hA : 0 < A) (hD : Dn ≤ A) (hr : r < 5 * A + Dn) :
    r / A ≤ 5 ∧ (r / A = 5 → r % A < Dn) ∧ (r < 4 * A + Dn → r / A ≤ 4 ∧ (r / A = 4 → r % A < Dn)) := by
  have e := Nat.div_add_mod r A
  have hm := Nat.mod_lt r hA
  generalize r / A = d at *
  generalize r % A = r' at *
  have h6 : d ≤ 5 := by
    by_contra hc
    have : A * 6 ≤ A * d := Nat.mul_le_mul_left A (by omega)
    omega
  interval_cases d <;> omega

theorem g_bound (n : ℕ) : ∀ r, (r < U (n+1) → g n r < U (n+2)) ∧ (r < D (n+1) → g n r < D (n+2)) := by
  induction n with
  | zero => intro r; simp [g, D_succ]
  | succ n ih =>
    intro r
    have hA := U_pos n
    have hD := D_le_U n
    have e := Nat.div_add_mod r (U (n+1))
    have hm := Nat.mod_lt r hA
    have ih' := ih (r % U (n+1))
    have hU3 : U (n+3) = 5 * U (n+2) + D (n+2) := U_succ (n+2)
    have hD3 : D (n+3) = 4 * U (n+2) + D (n+2) := D_succ (n+2)
    have hU2 : U (n+2) = 5 * U (n+1) + D (n+1) := U_succ (n+1)
    have hD2 : D (n+2) = 4 * U (n+1) + D (n+1) := D_succ (n+1)
    show (r < U (n+2) → (r / U (n+1)) * U (n+2) + g n (r % U (n+1)) < U (n+3)) ∧
      (r < D (n+2) → (r / U (n+1)) * U (n+2) + g n (r % U (n+1)) < D (n+3))
    constructor
    · intro hr
      obtain ⟨h5, h5', -⟩ := top_digit hA hD (by omega : r < 5 * U (n+1) + D (n+1))
      have hg := ih'.1 hm
      generalize r / U (n+1) = d at *
      interval_cases d
      all_goals omega
    · intro hr
      obtain ⟨-, -, h4⟩ := top_digit hA hD (by omega : r < 5 * U (n+1) + D (n+1))
      obtain ⟨h4, h4'⟩ := h4 (by omega)
      have hg := ih'.1 hm
      generalize r / U (n+1) = d at *
      interval_cases d
      all_goals omega

theorem h_bound (n : ℕ) : ∀ M, (M < U (n+2) → h n M < U (n+1)) ∧ (M < D (n+2) → h n M < D (n+1)) := by
  induction n with
  | zero => intro M; simp [h]
  | succ n ih =>
    intro M
    have hA : 0 < U (n+2) := U_pos (n+1)
    have hD : D (n+2) ≤ U (n+2) := D_le_U (n+1)
    have e := Nat.div_add_mod M (U (n+2))
    have hm := Nat.mod_lt M hA
    have ih' := ih (M % U (n+2))
    have hU3 : U (n+3) = 5 * U (n+2) + D (n+2) := U_succ (n+2)
    have hD3 : D (n+3) = 4 * U (n+2) + D (n+2) := D_succ (n+2)
    have hU2 : U (n+2) = 5 * U (n+1) + D (n+1) := U_succ (n+1)
    have hD2 : D (n+2) = 4 * U (n+1) + D (n+1) := D_succ (n+1)
    show (M < U (n+3) → (M / U (n+2)) * U (n+1) + h n (M % U (n+2)) < U (n+2)) ∧
      (M < D (n+3) → (M / U (n+2)) * U (n+1) + h n (M % U (n+2)) < D (n+2))
    constructor
    · intro hr
      obtain ⟨h5, h5', -⟩ := top_digit hA hD (by omega : M < 5 * U (n+2) + D (n+2))
      have hg := ih'.1 hm
      generalize M / U (n+2) = d at *
      interval_cases d
      all_goals omega
    · intro hr
      obtain ⟨-, -, h4⟩ := top_digit hA hD (by omega : M < 5 * U (n+2) + D (n+2))
      obtain ⟨h4, h4'⟩ := h4 (by omega)
      have hg := ih'.1 hm
      generalize M / U (n+2) = d at *
      interval_cases d
      all_goals omega

/-- The shifted digits are the greedy digits of the shifted value. -/
theorem dig_g (n : ℕ) : ∀ r, r < U (n+1) → dig (n+1) (g n r) = dig n r ++ [0] := by
  induction n with
  | zero => intro r _; simp [dig, g]
  | succ n ih =>
    intro r hr
    have hm := Nat.mod_lt r (U_pos n)
    have hg := (g_bound n (r % U (n+1))).1 hm
    obtain ⟨q1, q2⟩ := divmod (d := r / U (n+1)) hg
    show ((r / U (n+1)) * U (n+2) + g n (r % U (n+1))) / U (n+2) ::
        dig (n+1) (((r / U (n+1)) * U (n+2) + g n (r % U (n+1))) % U (n+2)) =
      ((r / U (n+1)) :: dig n (r % U (n+1))) ++ [0]
    rw [q1, q2, ih _ hm]; rfl

lemma g_zero (n : ℕ) : g n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [g, ih]

theorem g_h (n : ℕ) : ∀ M, g n (h n M) + t n M = M := by
  induction n with
  | zero => intro M; simp [g, t]
  | succ n ih =>
    intro M
    have hm := Nat.mod_lt M (U_pos (n+1))
    have hb := (h_bound n (M % U (n+2))).1 hm
    obtain ⟨q1, q2⟩ := divmod (d := M / U (n+2)) hb
    show g (n+1) ((M / U (n+2)) * U (n+1) + h n (M % U (n+2))) + t n (M % U (n+2)) = M
    show ((M / U (n+2)) * U (n+1) + h n (M % U (n+2))) / U (n+1) * U (n+2) +
        g n (((M / U (n+2)) * U (n+1) + h n (M % U (n+2))) % U (n+1)) + t n (M % U (n+2)) = M
    rw [q1, q2, add_assoc, ih]
    have := Nat.div_add_mod M (U (n+2))
    rw [mul_comm] at this; exact this

theorem t_g (n : ℕ) : ∀ r, r < U (n+1) → t n (g n r) = 0 := by
  induction n with
  | zero => intro r _; rfl
  | succ n ih =>
    intro r _
    have hm := Nat.mod_lt r (U_pos n)
    have hg := (g_bound n (r % U (n+1))).1 hm
    obtain ⟨-, q2⟩ := divmod (d := r / U (n+1)) hg
    show t n (((r / U (n+1)) * U (n+2) + g n (r % U (n+1))) % U (n+2)) = 0
    rw [q2, ih _ hm]

/-- `t n M` is the last greedy digit at level `n+1`. -/
theorem dig_last (n : ℕ) : ∀ M, ∃ l, dig (n+1) M = l ++ [t n M] := by
  induction n with
  | zero => intro M; exact ⟨[], by simp [dig, t]⟩
  | succ n ih =>
    intro M
    obtain ⟨l, hl⟩ := ih (M % U (n+2))
    exact ⟨(M / U (n+2)) :: l, by
      show (M / U (n+2)) :: dig (n+1) (M % U (n+2)) = _
      rw [hl]; rfl⟩

lemma last_eq {l l' : List ℕ} {a b : ℕ} (e : l ++ [a] = l' ++ [b]) : a = b := by
  have := congrArg List.reverse e
  simp at this
  exact this.1

/-! ## The real identity `φ = Σ dᵢ αⁱ` and its two-state bound -/

/-- `β = 3 + 2√2`. -/
noncomputable def beta : ℝ := 3 + 2 * Real.sqrt 2

/-- `α = 3 - 2√2 = 1/β`. -/
noncomputable def alpha : ℝ := 3 - 2 * Real.sqrt 2

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma alpha_pos : 0 < alpha := by
  unfold alpha; nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]

lemma five_alpha_lt : 5 * alpha < 1 := by
  unfold alpha; nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]

lemma alpha_add_beta : alpha + beta = 6 := by unfold alpha beta; ring

lemma alpha_mul_beta : alpha * beta = 1 := by
  unfold alpha beta; linear_combination (-4) * sqrt2_sq

lemma alpha_sq : alpha ^ 2 = 6 * alpha - 1 := by
  unfold alpha; linear_combination 4 * sqrt2_sq

lemma beta_gt_one : 1 < beta := by
  unfold beta; nlinarith [Real.sqrt_nonneg 2]

/-- `β U n = U (n+1) - αⁿ`. -/
theorem beta_U (n : ℕ) : beta * U n = U (n+1) - alpha ^ n := by
  suffices H : ∀ n, beta * U n = U (n+1) - alpha ^ n ∧ beta * U (n+1) = U (n+2) - alpha ^ (n+1) from
    (H n).1
  intro n
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp only [U_one, U_two, Nat.cast_one, Nat.cast_ofNat, zero_add, pow_one, mul_one]
    linarith [alpha_add_beta]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨ih0, ih1⟩ := ih
    have h2 : (U (n+2) : ℝ) + U n = 6 * U (n+1) := by exact_mod_cast U_rec n
    have h3 : (U (n+3) : ℝ) + U (n+1) = 6 * U (n+2) := by exact_mod_cast U_rec (n+1)
    linear_combination beta * h2 - h3 + 6 * ih1 - ih0 + alpha ^ n * alpha_sq

/-- `φ n r = g n r - β r`. -/
noncomputable def phi (n r : ℕ) : ℝ := (g n r : ℝ) - beta * r

theorem phi_succ (n r : ℕ) :
    phi (n+1) r = ((r / U (n+1) : ℕ) : ℝ) * alpha ^ (n+1) + phi n (r % U (n+1)) := by
  unfold phi
  have e := Nat.div_add_mod r (U (n+1))
  have hb : beta * U (n+1) = U (n+2) - alpha ^ (n+1) := beta_U (n+1)
  show (((r / U (n+1)) * U (n+2) + g n (r % U (n+1)) : ℕ) : ℝ) - beta * r = _
  generalize r / U (n+1) = d at *
  generalize r % U (n+1) = r' at *
  subst e
  push_cast
  linear_combination (-(d : ℝ)) * hb

theorem phi_nonneg (n : ℕ) : ∀ r, r < U (n+1) → 0 ≤ phi n r ∧ (0 < r → 0 < phi n r) := by
  induction n with
  | zero => intro r hr; simp at hr; subst hr; simp [phi, g]
  | succ n ih =>
    intro r hr
    have hm := Nat.mod_lt r (U_pos n)
    obtain ⟨i0, i1⟩ := ih _ hm
    rw [phi_succ]
    have ha := pow_pos alpha_pos (n+1)
    have hd : (0 : ℝ) ≤ ((r / U (n+1) : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨by positivity, fun hr0 => ?_⟩
    rcases Nat.eq_zero_or_pos (r / U (n+1)) with h0 | h0
    · have : r % U (n+1) = r := by
        have := Nat.div_add_mod r (U (n+1)); rw [h0] at this; omega
      rw [h0]; simp only [Nat.cast_zero, zero_mul, zero_add]
      exact i1 (by omega)
    · have : (0 : ℝ) < ((r / U (n+1) : ℕ) : ℝ) := by exact_mod_cast h0
      have := mul_pos this ha
      linarith

theorem phi_upper (n : ℕ) : ∀ r,
    (r < U (n+1) → phi n r ≤ 1 - alpha ^ n * (1 - alpha)) ∧ (r < D (n+1) → phi n r ≤ 1 - alpha ^ n) := by
  induction n with
  | zero =>
    intro r
    constructor
    · intro hr; simp at hr; subst hr; simp [phi, g]; exact alpha_pos.le
    · intro hr; simp at hr; subst hr; simp [phi, g]
  | succ n ih =>
    intro r
    have hA := U_pos n
    have hD := D_le_U n
    have hm := Nat.mod_lt r hA
    have e := Nat.div_add_mod r (U (n+1))
    obtain ⟨iF, iC⟩ := ih (r % U (n+1))
    have hF := iF hm
    rw [phi_succ]
    have hU2 : U (n+2) = 5 * U (n+1) + D (n+1) := U_succ (n+1)
    have hD2 : D (n+2) = 4 * U (n+1) + D (n+1) := D_succ (n+1)
    have ht := pow_pos alpha_pos n
    have hsq := alpha_sq
    have h5 := five_alpha_lt
    -- `αⁿ⁺¹(1-α) = αⁿ(1-α) - 4αⁿ⁺¹ = αⁿ - 5αⁿ⁺¹`
    have k1 : alpha ^ (n+1) * (1 - alpha) = alpha ^ n * (1 - alpha) - 4 * alpha ^ (n+1) := by
      rw [pow_succ]; linear_combination (-(alpha ^ n)) * hsq
    have k2 : alpha ^ (n+1) = alpha ^ n * alpha := pow_succ _ _
    have k3 : 0 ≤ alpha ^ n * (1 - 5 * alpha) := mul_nonneg ht.le (by linarith)
    constructor
    · intro hr
      replace hr : r < U (n+2) := hr
      obtain ⟨b5, b5', -⟩ := top_digit hA hD (by omega : r < 5 * U (n+1) + D (n+1))
      generalize r / U (n+1) = d at *
      rcases (by omega : d ≤ 4 ∨ d = 5) with hd | hd
      · have : (d : ℝ) * alpha ^ (n+1) ≤ 4 * alpha ^ (n+1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (pow_pos alpha_pos _).le
        linarith
      · subst hd
        have := iC (b5' rfl)
        push_cast
        linarith
    · intro hr
      replace hr : r < D (n+2) := hr
      obtain ⟨-, -, b4⟩ := top_digit hA hD (by omega : r < 5 * U (n+1) + D (n+1))
      obtain ⟨b4, b4'⟩ := b4 (by omega)
      generalize r / U (n+1) = d at *
      rcases (by omega : d ≤ 3 ∨ d = 4) with hd | hd
      · have : (d : ℝ) * alpha ^ (n+1) ≤ 3 * alpha ^ (n+1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (pow_pos alpha_pos _).le
        nlinarith
      · subst hd
        have := iC (b4' rfl)
        push_cast
        nlinarith

/-- **`g n k = ⌊β k⌋ + 1`** for `0 < k < U (n+1)`. -/
theorem floor_add_one (n k : ℕ) (hk : 0 < k) (hkU : k < U (n+1)) :
    ⌊beta * k⌋₊ + 1 = g n k := by
  have l := (phi_nonneg n k hkU).2 hk
  have u := (phi_upper n k).1 hkU
  have ht := pow_pos alpha_pos n
  have hα : alpha < 1 := by linarith [five_alpha_lt, alpha_pos]
  have u' : phi n k < 1 := by nlinarith
  unfold phi at l u'
  have hb : 0 < beta * k := mul_pos (by linarith [beta_gt_one]) (by exact_mod_cast hk)
  have hg1 : 1 ≤ g n k := by
    have : (0 : ℝ) < g n k := by linarith
    exact_mod_cast this
  have : ⌊beta * k⌋₊ = g n k - 1 := by
    rw [Nat.floor_eq_iff hb.le]
    rw [Nat.cast_sub hg1]; push_cast
    constructor <;> linarith
  omega

/-! ## The headline: shifting appends a zero -/

/-- At a fixed sufficient level. -/
theorem shift_dig (n k : ℕ) (hk : 0 < k) (hkU : k < U (n+1)) :
    dig (n+1) (⌊beta * k⌋₊ + 1) = dig n k ++ [0] := by
  rw [floor_add_one n k hk hkU]; exact dig_g n k hkU

/-- Level form of the corollary: for `0 < m` and `m + 1 < U (n+2)`, `m` is in the Beatty set
`{⌊β k⌋}` iff the level-`(n+1)` greedy digits of `m+1` end in `0`. -/
theorem beatty_iff_dig (n m : ℕ) (hm : 0 < m) (hmU : m + 1 < U (n+2)) :
    (∃ k : ℕ, ⌊beta * k⌋₊ = m) ↔ ∃ l, dig (n+1) (m+1) = l ++ [0] := by
  constructor
  · rintro ⟨k, rfl⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hm
      · exact h0
    have hkU : k < U (n+1) := by
      by_contra hc
      push Not at hc
      have h1 : beta * (U (n+1) : ℝ) ≤ beta * k :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by linarith [beta_gt_one])
      rw [beta_U] at h1
      have h2 : alpha ^ (n+1) ≤ 1 := pow_le_one₀ alpha_pos.le (by linarith [five_alpha_lt, alpha_pos])
      have h3 : ((U (n+2) - 1 : ℕ) : ℝ) ≤ beta * k := by
        rw [Nat.cast_sub (by have := U_pos (n+1); omega)]; push_cast; linarith
      have := Nat.le_floor h3
      omega
    exact ⟨dig n k, shift_dig n k hk hkU⟩
  · rintro ⟨l, hl⟩
    obtain ⟨l', hl'⟩ := dig_last n (m+1)
    have ht : t n (m+1) = 0 := last_eq (hl'.symm.trans hl)
    have e := g_h n (m+1)
    rw [ht, add_zero] at e
    have hkU := (h_bound n (m+1)).1 hmU
    have hk : 0 < h n (m+1) := by
      rcases Nat.eq_zero_or_pos (h n (m+1)) with h0 | h0
      · rw [h0, g_zero] at e; omega
      · exact h0
    refine ⟨h n (m+1), ?_⟩
    have := floor_add_one n _ hk hkU
    omega

/-! ## Canonical form: leading zeros dropped -/

/-- The canonical greedy `U`-expansion of `M`, most significant digit first. -/
def greedyDigits (M : ℕ) : List ℕ := (dig M M).dropWhile (fun d => decide (d = 0))

lemma dig_lead (n r : ℕ) (hr : r < U (n+1)) : dig (n+1) r = 0 :: dig n r := by
  show (r / U (n+1)) :: dig n (r % U (n+1)) = _
  rw [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

lemma dig_level (n r : ℕ) (hr : r < U (n+1)) :
    ∀ j, dig (n+j) r = List.replicate j 0 ++ dig n r := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, dig_lead _ _ (lt_of_lt_of_le hr (U_mono (by omega))), ih]
    simp [List.replicate_succ]

lemma dropWhile_replicate (j : ℕ) (l : List ℕ) :
    (List.replicate j 0 ++ l).dropWhile (fun d => decide (d = 0)) =
      l.dropWhile (fun d => decide (d = 0)) := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, ih]

/-- Any sufficient level gives the canonical expansion. -/
theorem greedyDigits_eq (n r : ℕ) (hr : r < U (n+1)) :
    greedyDigits r = (dig n r).dropWhile (fun d => decide (d = 0)) := by
  unfold greedyDigits
  have hr' := lt_U r
  rcases le_total n r with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [dig_level n _ hr j, dropWhile_replicate]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [dig_level r _ hr' j, dropWhile_replicate]

lemma dig_ne_zero (n : ℕ) : ∀ r, r < U (n+1) → 0 < r → ∃ x ∈ dig n r, x ≠ 0 := by
  induction n with
  | zero => intro r hr h0; simp at hr; omega
  | succ n ih =>
    intro r hr h0
    show ∃ x ∈ (r / U (n+1)) :: dig n (r % U (n+1)), x ≠ 0
    rcases Nat.eq_zero_or_pos (r / U (n+1)) with hq | hq
    · have hlt : r < U (n+1) := by
        by_contra hc; push Not at hc
        have := Nat.div_pos hc (U_pos n); omega
      rw [Nat.mod_eq_of_lt hlt]
      obtain ⟨x, hx, hx0⟩ := ih r hlt h0
      exact ⟨x, List.mem_cons_of_mem _ hx, hx0⟩
    · exact ⟨_, List.mem_cons_self, by omega⟩

lemma dropWhile_append_last (l : List ℕ) (a : ℕ) (hne : ∃ x ∈ l ++ [a], x ≠ 0) :
    ∃ l'', (l ++ [a]).dropWhile (fun d => decide (d = 0)) = l'' ++ [a] := by
  induction l with
  | nil =>
    simp at hne
    exact ⟨[], by simp [hne]⟩
  | cons b l ih =>
    by_cases hb : b = 0
    · subst hb
      have : ∃ x ∈ l ++ [a], x ≠ 0 := by
        obtain ⟨x, hx, hx0⟩ := hne
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd rfl hx0
        · exact ⟨x, hx, hx0⟩
      obtain ⟨l'', hl''⟩ := ih this
      exact ⟨l'', by simpa [List.dropWhile_cons] using hl''⟩
    · exact ⟨b :: l, by simp [hb]⟩

lemma dropWhile_append_zero (l : List ℕ) (hne : ∃ x ∈ l, x ≠ 0) :
    (l ++ [0]).dropWhile (fun d => decide (d = 0)) = l.dropWhile (fun d => decide (d = 0)) ++ [0] := by
  induction l with
  | nil => simp at hne
  | cons b l ih =>
    by_cases hb : b = 0
    · subst hb
      have : ∃ x ∈ l, x ≠ 0 := by
        obtain ⟨x, hx, hx0⟩ := hne
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd rfl hx0
        · exact ⟨x, hx, hx0⟩
      simpa [List.dropWhile_cons] using ih this
    · simp [hb]

/-- **Headline.**  For `k > 0`, the canonical greedy `U`-expansion of `⌊β k⌋ + 1` is that of
`k` with a zero appended. -/
theorem greedyDigits_shift (k : ℕ) (hk : 0 < k) :
    greedyDigits (⌊beta * k⌋₊ + 1) = greedyDigits k ++ [0] := by
  have hkU := lt_U k
  have hM : ⌊beta * k⌋₊ + 1 < U (k+2) := by
    rw [floor_add_one k k hk hkU]; exact (g_bound k k).1 hkU
  rw [greedyDigits_eq (k+1) _ hM, shift_dig k k hk hkU, greedyDigits_eq k k hkU,
    dropWhile_append_zero _ (dig_ne_zero k k hkU hk)]

/-- **Corollary.**  For `m > 0`, `m = ⌊β k⌋` for some natural `k` iff the canonical greedy
`U`-expansion of `m + 1` ends in `0`. -/
theorem beatty_iff_last_zero (m : ℕ) (hm : 0 < m) :
    (∃ k : ℕ, ⌊beta * k⌋₊ = m) ↔ (greedyDigits (m+1)).getLast? = some 0 := by
  have hmU : m + 1 < U (m+2) := lt_U (m+1)
  rw [beatty_iff_dig m m hm hmU]
  obtain ⟨l', hl'⟩ := dig_last m (m+1)
  have hne : ∃ x ∈ l' ++ [t m (m+1)], x ≠ 0 := hl' ▸ dig_ne_zero (m+1) (m+1) hmU (by omega)
  obtain ⟨l'', hl''⟩ := dropWhile_append_last l' _ hne
  have hg : greedyDigits (m+1) = l'' ++ [t m (m+1)] := by
    rw [greedyDigits_eq (m+1) _ hmU, hl', hl'']
  rw [hg, List.getLast?_append, List.getLast?_singleton]
  simp only [Option.some_or, Option.some.injEq]
  constructor
  · rintro ⟨l, hl⟩; exact last_eq (hl'.symm.trans hl)
  · intro h0; exact ⟨l', h0 ▸ hl'⟩

/-! ## Bonus: `B (B k) = 6 B k - k` for `B k = ⌊β k⌋` -/

theorem floor_floor (k : ℕ) : ⌊beta * ⌊beta * k⌋₊⌋₊ = 6 * ⌊beta * k⌋₊ - k := by
  have hb := beta_gt_one
  have h0 : 0 ≤ beta * k := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have f1 := Nat.floor_le h0
  have f2 := Nat.lt_floor_add_one (beta * k)
  generalize hm : ⌊beta * k⌋₊ = m at *
  have hkm : k ≤ m := by
    rw [← hm]; apply Nat.le_floor
    have : (k : ℝ) ≤ beta * k := le_mul_of_one_le_left (Nat.cast_nonneg _) hb.le
    exact this
  have e : beta * m = 6 * m - k + alpha * (beta * k - m) := by
    linear_combination (m : ℝ) * alpha_add_beta - (k : ℝ) * alpha_mul_beta
  have ha := alpha_pos
  have hα : alpha < 1 := by linarith [five_alpha_lt]
  have p1 : 0 ≤ alpha * (beta * k - m) := mul_nonneg ha.le (by linarith)
  have p2 : alpha * (beta * k - m) < 1 := by
    have : alpha * (beta * k - m) < alpha * 1 := mul_lt_mul_of_pos_left (by linarith) ha
    linarith
  rw [Nat.floor_eq_iff (by nlinarith), Nat.cast_sub (by omega)]
  push_cast
  constructor <;> linarith

end NormalNumbers.SqrtTwoRoutes.PellGreedy
