/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import Mathlib.Tactic
import NormalNumbers.Disjunctive

/-!
# The Newton remainder test for `11` at depth `2n` in binary `√2`

Read `../../../MAZE.md` and `docs/sqrt-two-routes/newton-remainder.md`.

For `t = 2ⁿ`, `p = ⌊t√2⌋` (`pN n = Nat.sqrt (2·4ⁿ)`), `u = t√2 − p` (the orbit point at `n`),
`r = t³ mod p` and `e = t·u²/(2p)`, one Newton step from `tp` toward `√(2t⁴)` gives the exact
identity (`newton_identity`)

  `t²√2 = (tp/2 + ⌊t³/p⌋) + r/p − e`.

* `newton_eleven` (local implication): if the two bits after depth `n`
  are `10` and `12r < p`, the two bits after depth `2n` are `11`.
* `orbit_two_mul_eq` and `residue_eq_fract_orbit` — **the residue is the target orbit**:
  `r/p = frac(τ₂ₙ + e)` with `τₘ = frac(2ᵐ√2)`.  The filter `12r < p` computed from the
  `n`-bit prefix is therefore exactly the window condition `frac(τ₂ₙ + e) < 1/12` on the
  `2n`-orbit, because by quadratic convergence the `n`-bit prefix already determines `2n` bits.
-/

namespace NormalNumbers.SqrtTwoRoutes.Newton

open Real

/-- `pN n = ⌊2ⁿ√2⌋`. -/
def pN (n : ℕ) : ℕ := Nat.sqrt (2 * 4 ^ n)

/-- The Newton residue `r = t³ mod p`. -/
def rN (n : ℕ) : ℕ := (2 ^ n) ^ 3 % pN n

/-- The Newton quotient `⌊t³/p⌋`. -/
def qN (n : ℕ) : ℕ := (2 ^ n) ^ 3 / pN n

/-- The orbit point at depth `n`, `u = 2ⁿ√2 − p`. -/
noncomputable def uN (n : ℕ) : ℝ := 2 ^ n * √2 - pN n

/-- The Newton error `e = t·u²/(2p)`. -/
noncomputable def eN (n : ℕ) : ℝ := 2 ^ n * uN n ^ 2 / (2 * pN n)

lemma sqrt_two_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma two_pow_mul_sqrt_two (n : ℕ) : (2 : ℝ) ^ n * √2 = √((2 * 4 ^ n : ℕ) : ℝ) := by
  push_cast
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  ring

lemma pN_le (n : ℕ) : (pN n : ℝ) ≤ 2 ^ n * √2 := by
  rw [two_pow_mul_sqrt_two]
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast Nat.sqrt_le' (2 * 4 ^ n)

lemma lt_pN_add_one (n : ℕ) : (2 : ℝ) ^ n * √2 < pN n + 1 := by
  rw [two_pow_mul_sqrt_two, Real.sqrt_lt' (by positivity)]
  exact_mod_cast Nat.lt_succ_sqrt' (2 * 4 ^ n)

lemma uN_mem (n : ℕ) : 0 ≤ uN n ∧ uN n < 1 := by
  unfold uN
  constructor <;> linarith [pN_le n, lt_pN_add_one n]

/-- The orbit at depth `n` is `uN n`. -/
theorem orbit_eq_uN (n : ℕ) : orbit 2 √2 n = uN n := by
  unfold orbit
  rw [Int.fract_eq_iff]
  refine ⟨(uN_mem n).1, (uN_mem n).2, pN n, ?_⟩
  unfold uN; push_cast; ring

lemma pN_pos (n : ℕ) : 0 < pN n := by
  unfold pN
  exact Nat.sqrt_pos.mpr (by positivity)

/-- **Newton identity** (exact): `t²√2 = (2ⁿ⁻¹p + ⌊t³/p⌋) + r/p − e`, written for `n = k+1`. -/
theorem newton_identity (k : ℕ) :
    √2 * (2 : ℝ) ^ (2 * (k + 1)) =
      ((2 ^ k * pN (k + 1) + qN (k + 1) : ℕ) : ℝ) +
        ((rN (k + 1) : ℝ) / pN (k + 1) - eN (k + 1)) := by
  have hp : (pN (k + 1) : ℝ) ≠ 0 := by exact_mod_cast (pN_pos (k + 1)).ne'
  have hdm : ((pN (k + 1) * qN (k + 1) + rN (k + 1) : ℕ) : ℝ) = ((2 ^ (k + 1)) ^ 3 : ℕ) := by
    unfold qN rN; rw [Nat.div_add_mod]
  push_cast at hdm ⊢
  unfold eN uN
  have hs := sqrt_two_sq
  have h1 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h2 : (2 : ℝ) ^ (2 * (k + 1)) = 4 * ((2 : ℝ) ^ k) ^ 2 := by
    rw [two_mul, pow_add, h1]; ring
  rw [h1] at hdm
  rw [h2, h1]
  clear h1 h2
  generalize (2 : ℝ) ^ k = T at *
  generalize (pN (k + 1) : ℝ) = p at *
  generalize (qN (k + 1) : ℝ) = q at *
  generalize (rN (k + 1) : ℝ) = r at *
  generalize √2 = s at *
  have key : p * (s * (4 * T ^ 2) - (T * p + q + (r / p - 2 * T * (2 * T * s - p) ^ 2 / (2 * p)))) =
      4 * T ^ 3 * (s ^ 2 - 2) - (p * q + r - (2 * T) ^ 3) := by
    field_simp; ring
  rw [hs, hdm] at key
  have : p * (s * (4 * T ^ 2) - (T * p + q + (r / p - 2 * T * (2 * T * s - p) ^ 2 / (2 * p)))) = 0 := by
    rw [key]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hp
  · linarith

/-- **The `2n`-orbit from the Newton data:** `τ₂ₙ = frac(r/p − e)`. -/
theorem orbit_two_mul_eq (k : ℕ) :
    orbit 2 √2 (2 * (k + 1)) = Int.fract ((rN (k + 1) : ℝ) / pN (k + 1) - eN (k + 1)) := by
  simp only [orbit, Nat.cast_ofNat]
  rw [mul_comm, ← mul_comm √2, newton_identity]
  exact Int.fract_natCast_add _ _

/-- **The residue is the target orbit:** `r/p = frac(τ₂ₙ + e)`.  The prefix-computable
filter `12r < p` is a window condition on the depth-`2n` orbit point. -/
@[blueprint (title := "The Newton residue r/p equals the 2n-orbit of sqrt 2 shifted by the n-scale error")]
theorem residue_eq_fract_orbit (k : ℕ) :
    (rN (k + 1) : ℝ) / pN (k + 1) = Int.fract (orbit 2 √2 (2 * (k + 1)) + eN (k + 1)) := by
  have hp : (0 : ℝ) < pN (k + 1) := by exact_mod_cast pN_pos (k + 1)
  have hr0 : (0 : ℝ) ≤ (rN (k + 1) : ℝ) / pN (k + 1) := by positivity
  have hr1 : (rN (k + 1) : ℝ) / pN (k + 1) < 1 := by
    rw [div_lt_one hp]; exact_mod_cast Nat.mod_lt _ (pN_pos (k + 1))
  rw [orbit_two_mul_eq, eq_comm, Int.fract_eq_iff]
  refine ⟨hr0, hr1, -⌊(rN (k + 1) : ℝ) / pN (k + 1) - eN (k + 1)⌋, ?_⟩
  rw [Int.fract]
  push_cast
  ring

/-- Under bits `10` at depth `n ≥ 2`, the Newton error lies in `(1/12, 1/4)`. -/
lemma eN_bounds (k : ℕ) (hu : 1 / 2 ≤ uN (k + 2) ∧ uN (k + 2) < 3 / 4) :
    1 / 12 < eN (k + 2) ∧ eN (k + 2) < 1 / 4 := by
  set t : ℝ := 2 ^ (k + 2) with ht
  set p : ℝ := (pN (k + 2) : ℝ) with hpdef
  have ht4 : (4 : ℝ) ≤ t := by
    rw [ht, pow_add]; norm_num
    exact one_le_pow₀ (by norm_num)
  have hs1 : (1.4 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √2 < (1.5 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hple : p ≤ t * √2 := pN_le (k + 2)
  have hplt : t * √2 < p + 1 := lt_pN_add_one (k + 2)
  have hp_hi : p < 3 / 2 * t := by nlinarith
  have hp_lo : 9 / 8 * t < p := by nlinarith
  have hp0 : 0 < p := by linarith
  have hu0 := hu.1
  have hu1 := hu.2
  unfold eN
  rw [← ht, ← hpdef]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul hu0 hu0 (by norm_num) (by linarith)]
  · rw [div_lt_iff₀ (by positivity)]
    have : uN (k + 2) ^ 2 < 9 / 16 := by nlinarith
    nlinarith

/-- **Local implication.**  If the bits after depth `n ≥ 2` start `10` and
`12r < p`, the bits after depth `2n` start `11`. -/
@[blueprint (title := "Newton remainder test: 10 at n with 12r < p forces 11 at 2n")]
theorem newton_eleven (n : ℕ) (hn : 2 ≤ n) (h10 : OccursAt 2 √2 [1, 0] n)
    (hr : 12 * rN n < pN n) : OccursAt 2 √2 [1, 1] (2 * n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [occursAt_iff_orbit_mem 2 le_rfl _ _ (by simp) _] at h10 ⊢
  simp [blockNatVal] at h10 ⊢
  norm_num at h10 ⊢
  rw [orbit_eq_uN] at h10
  have he := eN_bounds k h10
  have hp : (0 : ℝ) < pN (k + 2) := by exact_mod_cast pN_pos (k + 2)
  have hr' : (rN (k + 2) : ℝ) / pN (k + 2) < 1 / 12 := by
    rw [div_lt_iff₀ hp]
    have : ((12 * rN (k + 2) : ℕ) : ℝ) < pN (k + 2) := by exact_mod_cast hr
    push_cast at this; linarith
  have hr0 : (0 : ℝ) ≤ (rN (k + 2) : ℝ) / pN (k + 2) := by positivity
  rw [show 2 * (k + 2) = 2 * ((k + 1) + 1) by ring, orbit_two_mul_eq]
  have hfr : Int.fract ((rN (k + 2) : ℝ) / pN (k + 2) - eN (k + 2)) =
      (rN (k + 2) : ℝ) / pN (k + 2) - eN (k + 2) + 1 := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, -1, by push_cast; ring⟩
  rw [hfr]
  constructor <;> linarith

/-- Positive control (the `n = 87` instance) and the residue filter's teeth at `n = 2`,
where the input `10` has `12r ≥ p` and the output is `10`, not `11`. -/
theorem newton_controls :
    pN 87 = 218838949120258359057546633 ∧ rN 87 = 536723246256944463683954 ∧
    12 * rN 87 < pN 87 ∧ pN 2 = 5 ∧ rN 2 = 4 ∧ ¬ 12 * rN 2 < pN 2 := by native_decide

/-! ## The coincidence premise and its orbit form -/

/-- **Open premise (the coincidence question).**  Infinitely many depths `n ≥ 2` carry
the input `10` together with the residue filter `12r < p`. -/
def NewtonCoincidenceSupply : Prop :=
  ∀ M, ∃ n, M ≤ n ∧ 2 ≤ n ∧ OccursAt 2 √2 [1, 0] n ∧ 12 * rN n < pN n

/-- The premise implies recurrence of `11` (at even depths). -/
theorem eleven_recurs_of_newtonCoincidenceSupply (h : NewtonCoincidenceSupply) :
    ∀ M, ∃ m, M ≤ m ∧ OccursAt 2 √2 [1, 1] m := by
  intro M
  obtain ⟨n, hMn, hn, h10, hr⟩ := h M
  exact ⟨2 * n, by omega, newton_eleven n hn h10 hr⟩

/-- **Derived constraint under eventual isolation.**  If `11` never starts at depth `≥ M`, every
input `10` at a depth `n ≥ max 2 M` has `p ≤ 12r`. -/
theorem residue_large_of_isolated (M : ℕ) (hiso : ∀ m, M ≤ m → ¬ OccursAt 2 √2 [1, 1] m)
    (n : ℕ) (hn : 2 ≤ n) (hMn : M ≤ n) (h10 : OccursAt 2 √2 [1, 0] n) : pN n ≤ 12 * rN n := by
  by_contra h
  exact hiso (2 * n) (by omega) (newton_eleven n hn h10 (by omega))

/-- **The coincidence is a two-scale orbit visit.**  The prefix-computable filter is equivalent
to `frac(τ₂ₙ + eₙ) < 1/12`, with `eₙ` a function of `τₙ`, so the premise asks for infinitely
many joint visits of `(τₙ, τ₂ₙ)` to a region inside `[1/2, 3/4) × (3/4, 1)`. -/
@[blueprint (title := "The Newton coincidence premise is a joint visit of the n- and 2n-orbits of sqrt 2")]
theorem newtonCoincidenceSupply_iff_orbit :
    NewtonCoincidenceSupply ↔ ∀ M, ∃ n, M ≤ n ∧ 2 ≤ n ∧
      orbit 2 √2 n ∈ Set.Ico (1 / 2 : ℝ) (3 / 4) ∧
      Int.fract (orbit 2 √2 (2 * n) + eN n) < 1 / 12 := by
  have hocc : ∀ n, OccursAt 2 √2 [1, 0] n ↔ orbit 2 √2 n ∈ Set.Ico (1 / 2 : ℝ) (3 / 4) := by
    intro n
    rw [occursAt_iff_orbit_mem 2 le_rfl _ _ (by simp) _]
    simp [blockNatVal]; norm_num
  have hfil : ∀ n, 2 ≤ n → (12 * rN n < pN n ↔ Int.fract (orbit 2 √2 (2 * n) + eN n) < 1 / 12) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [← residue_eq_fract_orbit k]
    have hp : (0 : ℝ) < pN (k + 1) := by exact_mod_cast pN_pos (k + 1)
    rw [div_lt_iff₀ hp]
    constructor
    · intro h; have : ((12 * rN (k + 1) : ℕ) : ℝ) < pN (k + 1) := by exact_mod_cast h
      push_cast at this; linarith
    · intro h; have : ((12 * rN (k + 1) : ℕ) : ℝ) < pN (k + 1) := by push_cast; linarith
      exact_mod_cast this
  unfold NewtonCoincidenceSupply
  constructor
  · intro h M
    obtain ⟨n, h1, h2, h3, h4⟩ := h M
    exact ⟨n, h1, h2, (hocc n).1 h3, (hfil n h2).1 h4⟩
  · intro h M
    obtain ⟨n, h1, h2, h3, h4⟩ := h M
    exact ⟨n, h1, h2, (hocc n).2 h3, (hfil n h2).2 h4⟩

end NormalNumbers.SqrtTwoRoutes.Newton
