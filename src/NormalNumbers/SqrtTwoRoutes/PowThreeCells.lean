/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveBitEscape
import NormalNumbers.SqrtTwoRoutes.DiophantineControl

/-!
# Cell walks for a general modulus, and five-bit codes of the multiples `3^i x`

The modulus-`Q` version of `FiveBitEscape` (which is specialized to `Q = 3360` and 13-bit blocks).
Cell `j = ⌊Q · frac(2^n x)⌋`; doubling sends cell `j` to `(2j + d) mod Q`, with `d` the next binary
digit of `frac(Q · frac(2^n x))`.  When `32 m D = Q` the five bits of `m x` at `n` are
`⌊j / D⌋ mod 32` (`bits5_pathQ`).  For `Q = 32 · 3^M` and `m = 3^i`, `i ≤ M`, this is
`D = 3^(M − i)`.

`escape_of_walksQ`: a start cell `j₀` and two distinct `p`-bit return blocks whose walks avoid the
code `w` for every `3^i`, `i ≤ M`, give an irrational `x` such that no `3^i x` ever shows the word.
Any aperiodic selector works (`DiophantineControl.Aperiodic`); the powers of two are used.

Scope.  Generic machinery; the instances live in `PowThreeFloor.lean`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PowThreeCells

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape
  DiophantineControl

/-- One step of the modulus-`Q` cell walk. -/
def stepQ (Q j d : ℕ) : ℕ := (2 * j + d) % Q

/-- The cell path driven by the digits of `t`. -/
noncomputable def pathQ (Q j₀ : ℕ) (t : ℝ) : ℕ → ℕ
  | 0 => j₀
  | n + 1 => stepQ Q (pathQ Q j₀ t n) (dg t n)

theorem pathQ_lt {Q j₀ : ℕ} (hj : j₀ < Q) (t : ℝ) : ∀ n, pathQ Q j₀ t n < Q
  | 0 => hj
  | n + 1 => Nat.mod_lt _ (by omega)

/-- **The orbit of `(j₀ + t)/Q` follows the digit path of `t`.** -/
theorem orb_eq_pathQ {Q j₀ : ℕ} (hj : j₀ < Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ n, (Q : ℝ) * orb ((j₀ + t) / Q) n = pathQ Q j₀ t n + orb t n := by
  have hQ : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  intro n
  induction n with
  | zero =>
    have hj1 : j₀ + 1 ≤ Q := hj
    have hj' : (j₀ : ℝ) + 1 ≤ Q := by exact_mod_cast hj1
    have hx : orb ((j₀ + t) / Q) 0 = (j₀ + t) / Q := by
      unfold orb; rw [pow_zero, one_mul, Int.fract_eq_self]
      constructor <;> [positivity; (rw [div_lt_one hQr]; linarith)]
    have ht : orb t 0 = t := by unfold orb; rw [pow_zero, one_mul, Int.fract_eq_self]; exact ⟨ht0, ht1⟩
    rw [hx, ht]; simp only [pathQ]; field_simp
  | succ n ih =>
    set P := pathQ Q j₀ t n
    set τ := orb t n
    have hP := pathQ_lt hj t n
    have hd := dg_le t n
    have hτ' : orb t (n + 1) = 2 * τ - (dg t n : ℝ) := by
      rw [orb_succ, Int.fract, ← dg_int]; push_cast; ring
    have hτ0 := orb_nonneg t (n + 1)
    have hτ1 := orb_lt_one t (n + 1)
    have hx : orb ((j₀ + t) / Q) (n + 1) = Int.fract (2 * orb ((j₀ + t) / Q) n) :=
      orb_succ _ n
    have h2 : 2 * orb ((j₀ + t) / Q) n = ((2 * P + dg t n : ℕ) + orb t (n + 1)) / Q := by
      rw [hτ', eq_div_iff hQr.ne']; push_cast; linarith
    show (Q : ℝ) * orb ((j₀ + t) / Q) (n + 1) = (stepQ Q P (dg t n) : ℝ) + orb t (n + 1)
    rw [hx, h2]
    unfold stepQ
    rcases Nat.lt_or_ge (2 * P + dg t n) Q with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, Int.fract_eq_self.mpr]
      · field_simp
      · have hlt1 : 2 * P + dg t n + 1 ≤ Q := hlt
        have : ((2 * P + dg t n : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hlt1
        exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hτ0) hQr.le,
          by rw [div_lt_one hQr]; linarith⟩
    · have hlt2 : 2 * P + dg t n - Q < Q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      have e : (((2 * P + dg t n : ℕ) : ℝ) + orb t (n + 1)) / Q
          = (((2 * P + dg t n - Q : ℕ) : ℝ) + orb t (n + 1)) / Q + ((1 : ℤ) : ℝ) := by
        rw [Nat.cast_sub hge]; field_simp; push_cast; ring
      rw [e, Int.fract_add_intCast, Int.fract_eq_self.mpr]
      · field_simp
      · have hlt3 : 2 * P + dg t n - Q + 1 ≤ Q := hlt2
        have : ((2 * P + dg t n - Q : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hlt3
        exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hτ0) hQr.le,
          by rw [div_lt_one hQr]; linarith⟩

/-- **Five bits from a cell**: if `32 m D = Q`, the five bits of `m x` at `n` are
`pathQ n / D mod 32`. -/
theorem bits5_pathQ {Q j₀ : ℕ} (hj : j₀ < Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n m D : ℕ)
    (hD : 0 < D) (hmq : 32 * m * D = Q) :
    16 * dg ((m : ℝ) * ((j₀ + t) / Q)) n + 8 * dg ((m : ℝ) * ((j₀ + t) / Q)) (n + 1) +
      4 * dg ((m : ℝ) * ((j₀ + t) / Q)) (n + 2) + 2 * dg ((m : ℝ) * ((j₀ + t) / Q)) (n + 3) +
      dg ((m : ℝ) * ((j₀ + t) / Q)) (n + 4) = pathQ Q j₀ t n / D % 32 := by
  set x := (j₀ + t) / Q
  have he := orb_eq_pathQ hj ht0 ht1 n
  have hτ0 := orb_nonneg t n
  have hτ1 := orb_lt_one t n
  set c := pathQ Q j₀ t n
  have key := five_bits ((m : ℝ) * x) n
  rw [orb_mul, floor_32_fract, ← mul_assoc] at key
  have hfl : ⌊32 * (m : ℝ) * orb x n⌋ = ((c / D : ℕ) : ℤ) := by
    have hqr : (0 : ℝ) < D := by exact_mod_cast hD
    have e : (32 * m : ℝ) * orb x n = (c + orb t n) / D := by
      rw [eq_div_iff hqr.ne']
      have h32 : (32 * m * D : ℝ) = Q := by exact_mod_cast hmq
      have he' : (Q : ℝ) * orb x n = c + orb t n := he
      rw [show (32 * m : ℝ) * orb x n * D = (32 * m * D) * orb x n by ring, h32]
      exact he'
    obtain ⟨k, hk⟩ : ∃ k, k = c / D := ⟨_, rfl⟩
    rw [← hk]
    have k1 : D * k ≤ c := hk ▸ Nat.mul_div_le c D
    have k2 : c + 1 ≤ D * (k + 1) := by
      have := Nat.lt_mul_div_succ c hD; rw [← hk] at this; linarith
    have r1 : ((D * k : ℕ) : ℝ) ≤ c := by exact_mod_cast k1
    have r2 : ((c + 1 : ℕ) : ℝ) ≤ ((D * (k + 1) : ℕ) : ℝ) := by exact_mod_cast k2
    push_cast at r1 r2
    rw [e, Int.floor_eq_iff, le_div_iff₀ hqr, div_lt_iff₀ hqr]
    have : ((k : ℤ) : ℝ) = (k : ℝ) := by norm_cast
    rw [this]
    constructor <;> nlinarith
  rw [hfl] at key
  have : ((16 * dg ((m : ℝ) * x) n + 8 * dg ((m : ℝ) * x) (n + 1) + 4 * dg ((m : ℝ) * x) (n + 2) +
      2 * dg ((m : ℝ) * x) (n + 3) + dg ((m : ℝ) * x) (n + 4) : ℕ) : ℤ)
      = ((c / D % 32 : ℕ) : ℤ) := by push_cast; rw [key]; push_cast; rfl
  exact_mod_cast this

/-- Bit `r` (from the top) of a `p`-bit block. -/
def bitP (p W r : ℕ) : ℕ := W / 2 ^ (p - 1 - r) % 2

/-- The walk after `r` bits of the `p`-bit block `W`, from `j₀`. -/
def walkQ (Q j₀ p W : ℕ) : ℕ → ℕ
  | 0 => j₀
  | r + 1 => stepQ Q (walkQ Q j₀ p W r) (bitP p W r)

/-- The walk returns to `j₀` after `p` bits, and no visited cell `j` has
`⌊j / 3^(M − i)⌋ mod 32 = w` for any `i ≤ M`. -/
def walkOKQ (Q M j₀ p W w : ℕ) : Bool :=
  walkQ Q j₀ p W p == j₀ && (List.range p).all fun r =>
    (List.range (M + 1)).all fun i => walkQ Q j₀ p W r / 3 ^ (M - i) % 32 != w

theorem walkOKQ_spec {Q M j₀ p W w : ℕ} (h : walkOKQ Q M j₀ p W w = true) :
    walkQ Q j₀ p W p = j₀ ∧ ∀ r < p, ∀ i ≤ M, walkQ Q j₀ p W r / 3 ^ (M - i) % 32 ≠ w := by
  unfold walkOKQ at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun r hr i hi => ?_⟩
  have := h.2 r (List.mem_range.mpr hr)
  rw [List.all_eq_true] at this
  exact bne_iff_ne.mp (this i (List.mem_range.mpr (by omega)))

/-- **Irrationality for any aperiodic selector**, `p`-bit blocks (`sel_irrational` has `p = 13`). -/
theorem sel_irrational_p {p : ℕ} (hp : 1 ≤ p) {S : ℕ → Prop} (hS : Aperiodic S) {U U' : ℕ}
    (hne : U ≠ U') (hU : U + 2 ≤ 2 ^ p) (hU' : U' + 2 ≤ 2 ^ p) :
    Irrational (blockReal p (sel S U U')) := by
  set B : ℕ → ℕ := sel S U U' with hBdef
  have hB : ∀ k, B k + 2 ≤ 2 ^ p := fun k => by
    rcases sel_cases S U U' k with h | h <;> rw [hBdef, h] <;> omega
  by_contra hx
  obtain ⟨n₀, q, hq, hper⟩ := digit_period_of_rational hx
  obtain ⟨j, hj', hj1, hj2⟩ := hS n₀ q hq
  have hblk : B (j + q) = B j := by
    apply word_eq_of_bits (p := p) (by have := hB (j + q); omega) (by have := hB j; omega)
    intro r hr
    rw [← dg_blockReal hp hB _ r hr, ← dg_blockReal hp hB _ r hr]
    have := digit_period_iter hper p (p * j + r - n₀)
    have hpj : n₀ ≤ p * j + r := by nlinarith
    rw [show p * j + r - n₀ + n₀ = p * j + r by omega,
      show p * j + r + q * p = p * (j + q) + r by ring] at this
    exact this
  simp only [hBdef, sel, if_pos hj1, if_neg hj2] at hblk
  exact hne hblk

/-- **Escape from two return blocks, modulus `Q = 32 · 3^M`**: an irrational `x` such that no
`3^i x`, `i ≤ M`, ever shows the five-bit word. -/
theorem escape_of_walksQ {M j₀ p U U' : ℕ} (hj : j₀ < 32 * 3 ^ M) (hp : 1 ≤ p) (hne : U ≠ U')
    (hU : U + 2 ≤ 2 ^ p) (hU' : U' + 2 ≤ 2 ^ p) {b0 b1 b2 b3 b4 w : ℕ}
    (hw : 16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4 = w)
    (cU : walkOKQ (32 * 3 ^ M) M j₀ p U w = true) (cU' : walkOKQ (32 * 3 ^ M) M j₀ p U' w = true) :
    ∃ x : ℝ, Irrational x ∧ ∀ i ≤ M, ∀ n, ¬ OccursAt 2 ((3 : ℝ) ^ i * x) [b0, b1, b2, b3, b4] n := by
  set Q := 32 * 3 ^ M
  set B : ℕ → ℕ := sel IsPow2 U U' with hBdef
  have hB : ∀ k, B k + 2 ≤ 2 ^ p := fun k => by
    rcases sel_cases IsPow2 U U' k with h | h <;> rw [hBdef, h] <;> omega
  have hcB : ∀ k, walkOKQ Q M j₀ p (B k) w = true := fun k => by
    rcases sel_cases IsPow2 U U' k with h | h <;> rw [hBdef, h] <;> assumption
  set t := blockReal p B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one hp hB
  have hirr : Irrational t := sel_irrational_p hp pow2_aperiodic hne hU hU'
  have hdig : ∀ k r, r < p → dg t (p * k + r) = bitP p (B k) r := by
    intro k r hr
    rw [dg_blockReal hp hB k r hr]; rfl
  have hwalk : ∀ k, (∀ r, r ≤ p → pathQ Q j₀ t (p * k + r) = walkQ Q j₀ p (B k) r) ∧
      pathQ Q j₀ t (p * k) = j₀ := by
    intro k
    induction k with
    | zero =>
      have h0 : pathQ Q j₀ t 0 = j₀ := rfl
      refine ⟨fun r hr => ?_, h0⟩
      induction r with
      | zero => show pathQ Q j₀ t (p * 0 + 0) = j₀; simpa using h0
      | succ r ihr =>
        show stepQ Q (pathQ Q j₀ t (p * 0 + r)) (dg t (p * 0 + r)) = stepQ Q (walkQ Q j₀ p (B 0) r) _
        rw [ihr (by omega), hdig 0 r (by omega)]
    | succ k ih =>
      have hstart : pathQ Q j₀ t (p * (k + 1)) = j₀ := by
        have := ih.1 p le_rfl
        rw [show p * k + p = p * (k + 1) by ring] at this
        rw [this]
        exact (walkOKQ_spec (hcB k)).1
      refine ⟨fun r hr => ?_, hstart⟩
      induction r with
      | zero => show pathQ Q j₀ t (p * (k + 1) + 0) = j₀; simpa using hstart
      | succ r ihr =>
        show stepQ Q (pathQ Q j₀ t (p * (k + 1) + r)) (dg t (p * (k + 1) + r))
          = stepQ Q (walkQ Q j₀ p (B (k + 1)) r) _
        rw [ihr (by omega), hdig (k + 1) r (by omega)]
  have hcode : ∀ n, ∀ i ≤ M, pathQ Q j₀ t n / 3 ^ (M - i) % 32 ≠ w := by
    intro n i hi
    have hn : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    rw [hn, (hwalk (n / p)).1 (n % p) (Nat.mod_lt _ (by omega)).le]
    exact (walkOKQ_spec (hcB (n / p))).2 (n % p) (Nat.mod_lt _ (by omega)) i hi
  refine ⟨(j₀ + t) / Q, ?_, ?_⟩
  · have h1 : Irrational ((j₀ : ℝ) + t) := by
      simpa [add_comm] using hirr.add_natCast j₀
    exact h1.div_natCast (m := Q) (by positivity)
  · intro i hi n hocc
    have hv := value_of_occurs hocc
    rw [hw] at hv
    have hmq : 32 * 3 ^ i * 3 ^ (M - i) = Q := by
      simp only [Q]; rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
    have hb := bits5_pathQ hj ht0 ht1 n (3 ^ i) (3 ^ (M - i)) (by positivity) hmq
    push_cast at hb
    rw [hb] at hv
    exact hcode n i hi hv

end NormalNumbers.SqrtTwoRoutes.PowThreeCells
