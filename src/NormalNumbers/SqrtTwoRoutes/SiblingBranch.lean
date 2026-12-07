/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.Bridge
import NormalNumbers.Disjunctive
import NormalNumbers.SqrtTwoRoutes.ConvolutionCarry
import NormalNumbers.SqrtTwoRoutes.SiblingCover

/-!
# The isolated-square sibling exists (edge E4, infinite stitch)

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E4).

`ConvCarry.IsolatedSquareSibling` asks for an irrational `x` whose binary digits eventually
have no `11` while those of `x²` eventually have no `00` - the two pattern classes that
"`√2` has `11` only finitely often" would force on `x = √2 − 1` (via `x² = 3 − 2√2`).
It is now a theorem: `isolatedSquareSibling`, in the strong form
`isolatedSquareSibling_strong` (no `11` in `x` and no `00` in `x²` from the first digit).

**Method.**  Run two digit registers `x = 0.x₁x₂…`, `z = 0.z₁z₂…`, both without `11`, and
track the residual `R = 2^N (1 − X² − Z)` of their `N`-bit prefixes.  Appending `r`-bit words
`a, b` gives exactly `R' = 2^r R − s·a − b − err` (`rval_step`), with frozen slope
`s = 2X₀` and square error `err ∈ [0, η]` (`err_bounds`).  `Params.TwoWay` - every state in
the invariant interval has two fitting moves with distinct `x`-words - is the finite
certificate (`SiblingCover.real_cover`, an exact table).  Then:

* every branch `β : ℕ → Bool` keeps `R` bounded, so `x² + z = 1` in the limit (`sq_add`);
* `x² = 1 − z` has the complementary digits of `z`, so no `11` in `z` is no `00` in `x²`,
  as long as `z` is not dyadic (`realOfDigits_add_compl`);
* distinct branches give distinct `x` (`xr_injective`), so uncountably many `x`, while only
  countably many have `x²` rational; any other branch is the witness
  (`exists_irrational_branch`).

**Weight.**  This closes the pattern-class sibling only: it says the two digit patterns are
jointly consistent with irrationality, so a proof of "`√2` has `11` infinitely often" must use
the exact link between the digits of `x` and of `x²` (here `x² + z = 1` with `z` an
independent register), not the two pattern classes.  It says nothing about `√2` itself.
-/


namespace NormalNumbers.SqrtTwoRoutes.SiblingBranch

/-- Bit `m` of `P`, as a digit. -/
def bit (P m : ℕ) : ℕ := P / 2 ^ m % 2

/-- No two adjacent ones in the binary expansion. -/
def NoAdj (P : ℕ) : Prop := P &&& (P / 2) = 0

theorem bit_lt_two (P m : ℕ) : bit P m < 2 := Nat.mod_lt _ (by norm_num)

theorem bit_eq_one_iff (P m : ℕ) : bit P m = 1 ↔ P.testBit m = true := by
  simp [bit, Nat.testBit_eq_decide_div_mod_eq]

theorem bit_succ (P m : ℕ) : bit P (m + 1) = bit (P / 2) m := by
  simp only [bit, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

theorem noAdj_iff (P : ℕ) : NoAdj P ↔ ∀ m, ¬ (P.testBit m = true ∧ P.testBit (m + 1) = true) := by
  constructor
  · intro h m ⟨h1, h2⟩
    have := congrArg (fun t => Nat.testBit t m) h
    simp [Nat.testBit_div_two, h1, h2] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.testBit_land, Nat.testBit_div_two, Nat.zero_testBit]
    by_cases h1 : P.testBit m <;> by_cases h2 : P.testBit (m + 1) <;> simp_all

theorem noAdj_bits {P : ℕ} (h : NoAdj P) (m : ℕ) : ¬ (bit P m = 1 ∧ bit P (m + 1) = 1) := by
  rw [bit_eq_one_iff, bit_eq_one_iff]; exact (noAdj_iff P).1 h m

/-- Appending an `r`-bit no-`11` word `a` to a no-`11` prefix `P`, compatible at the seam. -/
theorem noAdj_append {r P a : ℕ} (hr : 1 ≤ r) (hP : NoAdj P) (ha : a < 2 ^ r) (haa : NoAdj a)
    (hseam : P % 2 = 0 ∨ a < 2 ^ (r - 1)) : NoAdj (2 ^ r * P + a) := by
  rw [noAdj_iff] at *
  intro m ⟨h1, h2⟩
  rw [Nat.testBit_two_pow_mul_add _ ha] at h1 h2
  by_cases hm : m + 1 < r
  · rw [if_pos (by omega)] at h1; rw [if_pos hm] at h2
    exact haa m ⟨h1, h2⟩
  · by_cases hm' : m < r
    · rw [if_pos hm'] at h1; rw [if_neg hm] at h2
      have hmr : m = r - 1 := by omega
      have hz : m + 1 - r = 0 := by omega
      rw [hz, Nat.testBit_zero] at h2
      rcases hseam with h | h
      · simp [h] at h2
      · rw [hmr, Nat.testBit_lt_two_pow h] at h1; exact absurd h1 (by simp)
    · rw [if_neg hm'] at h1; rw [if_neg hm] at h2
      exact hP (m - r) ⟨h1, by rwa [show m + 1 - r = m - r + 1 by omega] at h2⟩

theorem bit_eq_of_testBit {P Q m n : ℕ} (h : P.testBit m = Q.testBit n) : bit P m = bit Q n := by
  have h1 := bit_lt_two P m
  have h2 := bit_lt_two Q n
  have e1 := bit_eq_one_iff P m
  have e2 := bit_eq_one_iff Q n
  have h3 : bit P m = 0 ∨ bit P m = 1 := by omega
  have h4 : bit Q n = 0 ∨ bit Q n = 1 := by omega
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> simp_all

/-- Low bits survive reduction mod `2^L`. -/
theorem bit_mod_pow {P L j : ℕ} (h : j < L) : bit (P % 2 ^ L) j = bit P j := by
  apply bit_eq_of_testBit
  rw [Nat.testBit_mod_two_pow]
  simp [h]

/-- Appending to a prefix whose low `m` bits are no-`11` keeps the low `r + m` bits no-`11`; the
seam test reads only the last bit of the prefix.  This lets the stitch start from any seed. -/
theorem noAdj_mod_append {r m P a : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (hP : NoAdj (P % 2 ^ m))
    (ha : a < 2 ^ r) (haa : NoAdj a) (hseam : P % 2 = 0 ∨ a < 2 ^ (r - 1)) :
    NoAdj ((2 ^ r * P + a) % 2 ^ (r + m)) := by
  have hlt : 2 ^ r * (P % 2 ^ m) + a < 2 ^ (r + m) := by
    have h1 : P % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    calc 2 ^ r * (P % 2 ^ m) + a < 2 ^ r * (P % 2 ^ m) + 2 ^ r := by omega
      _ = 2 ^ r * (P % 2 ^ m + 1) := by ring
      _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (r + m) := by rw [pow_add]
  have he : (2 ^ r * P + a) % 2 ^ (r + m) = 2 ^ r * (P % 2 ^ m) + a := by
    conv_lhs => rw [← Nat.div_add_mod P (2 ^ m)]
    rw [show 2 ^ r * (2 ^ m * (P / 2 ^ m) + P % 2 ^ m) + a =
        (2 ^ r * (P % 2 ^ m) + a) + 2 ^ (r + m) * (P / 2 ^ m) by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [he]
  refine noAdj_append hr hP ha haa ?_
  have h2 : (P % 2 ^ m) % 2 = P % 2 := Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
  rwa [h2]

/-- The digit sum of an `N`-bit number, most significant bit first. -/
theorem sum_bits (N : ℕ) : ∀ P : ℕ, P < 2 ^ N →
    ∑ i ∈ Finset.range N, (bit P (N - 1 - i) : ℝ) / 2 ^ (i + 1) = (P : ℝ) / 2 ^ N := by
  induction N with
  | zero => intro P hP; simp at hP; simp [hP]
  | succ N ih =>
    intro P hP
    rw [Finset.sum_range_succ]
    have h2 : P / 2 < 2 ^ N := by rw [pow_succ] at hP; omega
    have hs : ∑ i ∈ Finset.range N, (bit P (N + 1 - 1 - i) : ℝ) / 2 ^ (i + 1)
        = ∑ i ∈ Finset.range N, (bit (P / 2) (N - 1 - i) : ℝ) / 2 ^ (i + 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show N + 1 - 1 - i = (N - 1 - i) + 1 by omega, bit_succ]
    rw [hs, ih _ h2, show N + 1 - 1 - N = 0 by omega]
    have hP2 : (P : ℝ) = 2 * ((P / 2 : ℕ) : ℝ) + ((P % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod P 2).symm
    simp only [bit, pow_zero, Nat.div_one]
    rw [hP2, pow_succ]
    field_simp

/-- Bits of a shifted prefix. -/
theorem bit_div_pow (P k j : ℕ) : bit (P / 2 ^ k) j = bit P (k + j) := by
  simp only [bit, Nat.div_div_eq_div_mul, ← pow_add]


/-- The real residual `R = 2^N (1 − X² − Z)` of prefixes `X = P/2^N`, `Z = Q/2^N`. -/
noncomputable def Rval (N P Q : ℕ) : ℝ := 2 ^ N * (1 - ((P : ℝ) / 2 ^ N) ^ 2 - (Q : ℝ) / 2 ^ N)

theorem rval_step (N r P Q a b : ℕ) :
    Rval (N + r) (2 ^ r * P + a) (2 ^ r * Q + b) =
      2 ^ r * Rval N P Q - 2 * ((P : ℝ) / 2 ^ N) * a - (a : ℝ) ^ 2 / 2 ^ (N + r) - b := by
  unfold Rval
  push_cast
  rw [pow_add]
  have hT : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hA : (2 : ℝ) ^ r ≠ 0 := by positivity
  generalize (2 : ℝ) ^ N = T at *
  generalize (2 : ℝ) ^ r = A at *
  field_simp
  ring

/-- The square error of one step is in `[0, η]`. -/
theorem err_bounds {n0 k r u P a : ℕ} {η : ℝ} (hη : 3 * 2 ^ r ≤ η * 2 ^ n0)
    (hlo : u * 2 ^ k ≤ P) (hhi : P < (u + 1) * 2 ^ k) (ha : a < 2 ^ r) :
    0 ≤ 2 * ((P : ℝ) / 2 ^ (n0 + k) - 2 * (u : ℝ) / 2 ^ n0 / 2) * a + (a : ℝ) ^ 2 / 2 ^ (n0 + k + r)
    ∧ 2 * ((P : ℝ) / 2 ^ (n0 + k) - 2 * (u : ℝ) / 2 ^ n0 / 2) * a + (a : ℝ) ^ 2 / 2 ^ (n0 + k + r)
      ≤ η := by
  have hlo' : (u : ℝ) * 2 ^ k ≤ P := by exact_mod_cast hlo
  have hhi' : (P : ℝ) ≤ (u + 1) * 2 ^ k := by exact_mod_cast hhi.le
  have ha' : (a : ℝ) ≤ 2 ^ r := by exact_mod_cast ha.le
  have ha0 : (0 : ℝ) ≤ a := by positivity
  rw [pow_add, pow_add, pow_add]
  have hT0 : (0 : ℝ) < 2 ^ n0 := by positivity
  have hA : (0 : ℝ) < 2 ^ r := by positivity
  generalize (2 : ℝ) ^ n0 = T0 at *
  generalize (2 : ℝ) ^ r = A at *
  have hD : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ k = D at *
  have hD0 : 0 < D := by linarith
  have key : 2 * ((P : ℝ) / (T0 * D) - 2 * (u : ℝ) / T0 / 2) * a + (a : ℝ) ^ 2 / (T0 * D * A)
      = (2 * ((P : ℝ) - u * D) * a * A + a ^ 2) / (T0 * D * A) := by
    field_simp
  rw [key]
  have hp0 : 0 ≤ (P : ℝ) - u * D := by linarith
  have hp1 : (P : ℝ) - u * D ≤ D := by linarith
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * ((P : ℝ) - u * D) * a * A ≤ 2 * D * A * A := by
      have := mul_le_mul hp1 ha' ha0 hD0.le
      nlinarith
    have h2 : (a : ℝ) ^ 2 ≤ D * A * A := by
      have h3 : (a : ℝ) ^ 2 ≤ A * A := by nlinarith
      have h4 : A * A ≤ D * (A * A) := le_mul_of_one_le_left (by positivity) hD
      nlinarith
    nlinarith


/-- Parameters of a branching certificate: seed prefixes `u, v` of length `n0`, block length
`r`, error allowance `η`, invariant interval `[L, U i j]`. -/
structure Params where
  n0 : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  η : ℝ
  L : ℝ
  U : ℕ → ℕ → ℝ

namespace Params

variable (p : Params)

/-- An `r`-bit no-`11` word, compatible with the preceding bit `i`. -/
def Adm (i a : ℕ) : Prop := a < 2 ^ p.r ∧ NoAdj a ∧ (i = 0 ∨ a < 2 ^ (p.r - 1))

/-- The frozen slope `s = 2X₀`. -/
noncomputable def slope : ℝ := 2 * (p.u : ℝ) / 2 ^ p.n0

def Inv (i j : ℕ) (R : ℝ) : Prop := p.L ≤ R ∧ R ≤ p.U i j

/-- `(a, b)` keeps the invariant for every square error in `[0, η]`. -/
def Fits (i j a b : ℕ) (R : ℝ) : Prop :=
  p.Adm i a ∧ p.Adm j b ∧ p.slope * a + b + p.L + p.η ≤ 2 ^ p.r * R ∧
    2 ^ p.r * R ≤ p.slope * a + b + p.U (a % 2) (b % 2)

/-- **The finite certificate's content**: every invariant state has two fitting moves with
distinct `x`-words. -/
def TwoWay : Prop :=
  ∀ i j, i ≤ 1 → j ≤ 1 → ∀ R, p.Inv i j R →
    ∃ a b c d : ℕ, a ≠ c ∧ p.Fits i j a b R ∧ p.Fits i j c d R

/-- Side conditions: the seed is valid and the square error of a block fits in `η`.  The seed
words themselves may contain `11`; only the appended blocks are constrained, so the digit
conditions hold from position `n0 − 1` on (`no11E`).  `NoAdj p.u ∧ NoAdj p.v` upgrades them to
every position (`no11`). -/
structure Good : Prop where
  hr : 1 ≤ p.r
  hη : 3 * 2 ^ p.r ≤ p.η * 2 ^ p.n0
  hu : p.u < 2 ^ p.n0
  hv : p.v < 2 ^ p.n0
  seed : p.Inv (p.u % 2) (p.v % 2) (Rval p.n0 p.u p.v)

/-- A chooser: a total move function, correct on invariant states. -/
def Chooser (g : ℕ → ℕ → ℝ → Bool → ℕ × ℕ) : Prop :=
  ∀ i j R, i ≤ 1 → j ≤ 1 → p.Inv i j R →
    (g i j R false).1 ≠ (g i j R true).1 ∧ ∀ β, p.Fits i j (g i j R β).1 (g i j R β).2 R

theorem exists_chooser (h : p.TwoWay) : ∃ g, p.Chooser g := by
  classical
  have : ∀ i j R, ∃ q : (ℕ × ℕ) × (ℕ × ℕ), i ≤ 1 → j ≤ 1 → p.Inv i j R →
      q.1.1 ≠ q.2.1 ∧ p.Fits i j q.1.1 q.1.2 R ∧ p.Fits i j q.2.1 q.2.2 R := by
    intro i j R
    by_cases hc : i ≤ 1 ∧ j ≤ 1 ∧ p.Inv i j R
    · obtain ⟨a, b, c, d, h1, h2, h3⟩ := h i j hc.1 hc.2.1 R hc.2.2
      exact ⟨((a, b), (c, d)), fun _ _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨((0, 0), (0, 0)), fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose q hq using this
  refine ⟨fun i j R β => if β then (q i j R).2 else (q i j R).1, ?_⟩
  intro i j R hi hj hinv
  obtain ⟨h1, h2, h3⟩ := hq i j R hi hj hinv
  refine ⟨by simpa using h1, fun β => ?_⟩
  cases β <;> simpa

/-- The prefix pair after `n` blocks along the branch choice `β`. -/
noncomputable def path (g : ℕ → ℕ → ℝ → Bool → ℕ × ℕ) (β : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (p.u, p.v)
  | n + 1 =>
    (2 ^ p.r * (path g β n).1 +
        (g ((path g β n).1 % 2) ((path g β n).2 % 2)
          (Rval (p.n0 + p.r * n) (path g β n).1 (path g β n).2) (β n)).1,
      2 ^ p.r * (path g β n).2 +
        (g ((path g β n).1 % 2) ((path g β n).2 % 2)
          (Rval (p.n0 + p.r * n) (path g β n).1 (path g β n).2) (β n)).2)

/-- The per-level invariant. -/
structure StInv (n P Q : ℕ) : Prop where
  hP : P < 2 ^ (p.n0 + p.r * n)
  hQ : Q < 2 ^ (p.n0 + p.r * n)
  nP : NoAdj (P % 2 ^ (p.r * n + 1))
  nQ : NoAdj (Q % 2 ^ (p.r * n + 1))
  lo : p.u * 2 ^ (p.r * n) ≤ P
  hi : P < (p.u + 1) * 2 ^ (p.r * n)
  inv : p.Inv (P % 2) (Q % 2) (Rval (p.n0 + p.r * n) P Q)

theorem append_lt {r N P a : ℕ} (hP : P < 2 ^ N) (ha : a < 2 ^ r) :
    2 ^ r * P + a < 2 ^ (N + r) := by
  calc 2 ^ r * P + a < 2 ^ r * P + 2 ^ r := by omega
    _ = 2 ^ r * (P + 1) := by ring
    _ ≤ 2 ^ r * 2 ^ N := Nat.mul_le_mul_left _ hP
    _ = 2 ^ (N + r) := by rw [pow_add, mul_comm]

theorem append_mod_two {r P a : ℕ} (hr : 1 ≤ r) : (2 ^ r * P + a) % 2 = a % 2 := by
  have : 2 ^ r * P = 2 * (2 ^ (r - 1) * P) := by
    rw [← mul_assoc, ← pow_succ']; congr 2; omega
  omega

/-- One step of the invariant. -/
theorem stInv_step {g} (hp : p.Good) (hg : p.Chooser g) {n P Q : ℕ} (h : p.StInv n P Q)
    (β : Bool) :
    p.StInv (n + 1)
      (2 ^ p.r * P + (g (P % 2) (Q % 2) (Rval (p.n0 + p.r * n) P Q) β).1)
      (2 ^ p.r * Q + (g (P % 2) (Q % 2) (Rval (p.n0 + p.r * n) P Q) β).2) := by
  obtain ⟨hP, hQ, nP, nQ, lo, hi, inv⟩ := h
  obtain ⟨ha, hb, hfl, hfu⟩ := (hg _ _ _ (by omega) (by omega) inv).2 β
  generalize (g (P % 2) (Q % 2) (Rval (p.n0 + p.r * n) P Q) β) = c at ha hb hfl hfu ⊢
  obtain ⟨a, b⟩ := c
  simp only at ha hb hfl hfu ⊢
  have hN : p.n0 + p.r * (n + 1) = p.n0 + p.r * n + p.r := by ring
  have hk : p.r * (n + 1) = p.r * n + p.r := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN]; exact append_lt hP ha.1
  · rw [hN]; exact append_lt hQ hb.1
  · rw [show p.r * (n + 1) + 1 = p.r + (p.r * n + 1) by ring]
    exact noAdj_mod_append hp.hr (by omega) nP ha.1 ha.2.1 ha.2.2
  · rw [show p.r * (n + 1) + 1 = p.r + (p.r * n + 1) by ring]
    exact noAdj_mod_append hp.hr (by omega) nQ hb.1 hb.2.1 hb.2.2
  · rw [hk, pow_add]
    calc p.u * (2 ^ (p.r * n) * 2 ^ p.r) = 2 ^ p.r * (p.u * 2 ^ (p.r * n)) := by ring
      _ ≤ 2 ^ p.r * P := Nat.mul_le_mul_left _ lo
      _ ≤ _ := Nat.le_add_right _ _
  · rw [hk, pow_add]
    have ha1 := ha.1
    calc 2 ^ p.r * P + a < 2 ^ p.r * P + 2 ^ p.r := by omega
      _ = 2 ^ p.r * (P + 1) := by ring
      _ ≤ 2 ^ p.r * ((p.u + 1) * 2 ^ (p.r * n)) := Nat.mul_le_mul_left _ hi
      _ = _ := by ring
  · rw [append_mod_two hp.hr, append_mod_two hp.hr, hN, rval_step]
    obtain ⟨e0, e1⟩ := err_bounds (k := p.r * n) hp.hη lo hi ha.1
    have hs : p.slope = 2 * (p.u : ℝ) / 2 ^ p.n0 := rfl
    rw [hs] at hfl hfu
    obtain ⟨il, iu⟩ := inv
    constructor <;> nlinarith

theorem path_inv {g} (hp : p.Good) (hg : p.Chooser g) (β : ℕ → Bool) :
    ∀ n, p.StInv n (p.path g β n).1 (p.path g β n).2
  | 0 => by
    show p.StInv 0 p.u p.v
    have h01 : ∀ w : ℕ, NoAdj (w % 2 ^ (p.r * 0 + 1)) := by
      intro w
      rw [mul_zero, zero_add, pow_one]
      rcases Nat.mod_two_eq_zero_or_one w with h | h <;> rw [h] <;> (unfold NoAdj; decide)
    exact ⟨by simpa using hp.hu, by simpa using hp.hv, h01 _, h01 _, by simp, by simp,
      by simpa using hp.seed⟩
  | n + 1 => p.stInv_step hp hg (path_inv hp hg β n) (β n)

end Params

namespace Params

variable (p : Params)

/-- Prefix length after `n` blocks. -/
def len (n : ℕ) : ℕ := p.n0 + p.r * n

theorem path_succ_div {g} (hp : p.Good) (hg : p.Chooser g) (β : ℕ → Bool) (n : ℕ) :
    (p.path g β (n + 1)).1 / 2 ^ p.r = (p.path g β n).1 ∧
      (p.path g β (n + 1)).2 / 2 ^ p.r = (p.path g β n).2 := by
  obtain ⟨ha, hb, -, -⟩ := (hg _ _ _ (by omega) (by omega) (p.path_inv hp hg β n).inv).2 (β n)
  have h2 : 0 < 2 ^ p.r := by positivity
  constructor
  · show (2 ^ p.r * _ + _) / 2 ^ p.r = _
    rw [Nat.mul_add_div h2, Nat.div_eq_of_lt ha.1, add_zero]
  · show (2 ^ p.r * _ + _) / 2 ^ p.r = _
    rw [Nat.mul_add_div h2, Nat.div_eq_of_lt hb.1, add_zero]

theorem path_div {g} (hp : p.Good) (hg : p.Chooser g) (β : ℕ → Bool) (m : ℕ) :
    ∀ d, (p.path g β (m + d)).1 / 2 ^ (p.r * d) = (p.path g β m).1 ∧
      (p.path g β (m + d)).2 / 2 ^ (p.r * d) = (p.path g β m).2
  | 0 => by simp
  | d + 1 => by
    obtain ⟨h1, h2⟩ := path_div hp hg β m d
    obtain ⟨k1, k2⟩ := p.path_succ_div hp hg β (m + d)
    rw [show p.r * (d + 1) = p.r + p.r * d by ring, pow_add, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ← add_assoc, k1, k2]
    exact ⟨h1, h2⟩

theorem bit_stable {g} (hp : p.Good) (hg : p.Chooser g) (β : ℕ → Bool) {m n k : ℕ}
    (hmn : m ≤ n) (hk : k < p.len m) :
    bit (p.path g β n).1 (p.len n - 1 - k) = bit (p.path g β m).1 (p.len m - 1 - k) ∧
      bit (p.path g β n).2 (p.len n - 1 - k) = bit (p.path g β m).2 (p.len m - 1 - k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have he : p.len (m + d) - 1 - k = p.r * d + (p.len m - 1 - k) := by
    simp only [len] at *; rw [mul_add]; omega
  obtain ⟨h1, h2⟩ := p.path_div hp hg β m d
  rw [he, ← bit_div_pow, ← bit_div_pow, h1, h2]
  exact ⟨rfl, rfl⟩

theorem lt_len (hp : p.Good) (k : ℕ) : k < p.len (k + 1) := by
  have := hp.hr; simp only [len]; nlinarith

/-- The `x` digits along branch `β` (digit `k` is the `(k+1)`-th binary place). -/
noncomputable def xs (g : ℕ → ℕ → ℝ → Bool → ℕ × ℕ) (β : ℕ → Bool) (k : ℕ) : ℕ :=
  bit (p.path g β (k + 1)).1 (p.len (k + 1) - 1 - k)

/-- The `z` digits along branch `β`. -/
noncomputable def zs (g : ℕ → ℕ → ℝ → Bool → ℕ × ℕ) (β : ℕ → Bool) (k : ℕ) : ℕ :=
  bit (p.path g β (k + 1)).2 (p.len (k + 1) - 1 - k)

theorem digits_eq {g} (hp : p.Good) (hg : p.Chooser g) (β : ℕ → Bool) {n k : ℕ}
    (hk : k < p.len n) :
    p.xs g β k = bit (p.path g β n).1 (p.len n - 1 - k) ∧
      p.zs g β k = bit (p.path g β n).2 (p.len n - 1 - k) := by
  rcases le_total (k + 1) n with h | h
  · obtain ⟨h1, h2⟩ := p.bit_stable hp hg β h (p.lt_len hp k)
    exact ⟨h1.symm, h2.symm⟩
  · exact p.bit_stable hp hg β h hk

theorem partial_sums {g} (hp : p.Good) (hg : p.Chooser g) (β : ℕ → Bool) (n : ℕ) :
    ∑ i ∈ Finset.range (p.len n), (p.xs g β i : ℝ) / 2 ^ (i + 1) =
        ((p.path g β n).1 : ℝ) / 2 ^ p.len n ∧
      ∑ i ∈ Finset.range (p.len n), (p.zs g β i : ℝ) / 2 ^ (i + 1) =
        ((p.path g β n).2 : ℝ) / 2 ^ p.len n := by
  have hI := p.path_inv hp hg β n
  constructor
  · rw [← sum_bits (p.len n) _ hI.hP]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(p.digits_eq hp hg β (Finset.mem_range.1 hi)).1]
  · rw [← sum_bits (p.len n) _ hI.hQ]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(p.digits_eq hp hg β (Finset.mem_range.1 hi)).2]

theorem xs_lt (g) (β : ℕ → Bool) (k : ℕ) : p.xs g β k < 2 := bit_lt_two _ _
theorem zs_lt (g) (β : ℕ → Bool) (k : ℕ) : p.zs g β k < 2 := bit_lt_two _ _

/-- **Eventual digit conditions**: from position `n0 − 1` on, `x` has no `11` and `z` has no
`11` (so `x² = 1 − z` has no `00`).  Any seed. -/
theorem no11E {g} (hp : p.Good) (hg : p.Chooser g) (β : ℕ → Bool) {k : ℕ} (hk : p.n0 ≤ k + 1) :
    ¬ (p.xs g β k = 1 ∧ p.xs g β (k + 1) = 1) ∧ ¬ (p.zs g β k = 1 ∧ p.zs g β (k + 1) = 1) := by
  have hr := hp.hr
  have hk1 : k + 1 < p.len (k + 2) := by simp only [len]; nlinarith
  have hk0 : k < p.len (k + 2) := by omega
  obtain ⟨x0, z0⟩ := p.digits_eq hp hg β hk0
  obtain ⟨x1, z1⟩ := p.digits_eq hp hg β hk1
  have hI := p.path_inv hp hg β (k + 2)
  have he : p.len (k + 2) - 1 - k = (p.len (k + 2) - 1 - (k + 1)) + 1 := by omega
  have hj : p.len (k + 2) - 1 - k < p.r * (k + 2) + 1 := by
    simp only [len]; omega
  rw [x0, x1, he]; rw [z0, z1, he]
  rw [he] at hj
  refine ⟨fun h => noAdj_bits hI.nP (p.len (k + 2) - 1 - (k + 1)) ⟨?_, ?_⟩,
    fun h => noAdj_bits hI.nQ (p.len (k + 2) - 1 - (k + 1)) ⟨?_, ?_⟩⟩
  · rw [bit_mod_pow (by omega)]; exact h.2
  · rw [bit_mod_pow hj]; exact h.1
  · rw [bit_mod_pow (by omega)]; exact h.2
  · rw [bit_mod_pow hj]; exact h.1

/-- With no-`11` seeds, the prefixes themselves are no-`11`. -/
theorem path_noAdj {g} (hp : p.Good) (hg : p.Chooser g) (hs : NoAdj p.u ∧ NoAdj p.v)
    (β : ℕ → Bool) : ∀ n, NoAdj (p.path g β n).1 ∧ NoAdj (p.path g β n).2
  | 0 => hs
  | n + 1 => by
    obtain ⟨h1, h2⟩ := path_noAdj hp hg hs β n
    obtain ⟨ha, hb, -, -⟩ := (hg _ _ _ (by omega) (by omega) (p.path_inv hp hg β n).inv).2 (β n)
    exact ⟨noAdj_append hp.hr h1 ha.1 ha.2.1 ha.2.2, noAdj_append hp.hr h2 hb.1 hb.2.1 hb.2.2⟩

/-- **Digit conditions from the first digit**, for no-`11` seeds. -/
theorem no11 {g} (hp : p.Good) (hg : p.Chooser g) (hs : NoAdj p.u ∧ NoAdj p.v) (β : ℕ → Bool)
    (k : ℕ) :
    ¬ (p.xs g β k = 1 ∧ p.xs g β (k + 1) = 1) ∧ ¬ (p.zs g β k = 1 ∧ p.zs g β (k + 1) = 1) := by
  have hk1 : k + 1 < p.len (k + 2) := by have := hp.hr; simp only [len]; nlinarith
  have hk0 : k < p.len (k + 2) := by omega
  obtain ⟨x0, z0⟩ := p.digits_eq hp hg β hk0
  obtain ⟨x1, z1⟩ := p.digits_eq hp hg β hk1
  have hI := p.path_noAdj hp hg hs β (k + 2)
  have he : p.len (k + 2) - 1 - k = (p.len (k + 2) - 1 - (k + 1)) + 1 := by omega
  rw [x0, x1, he]; rw [z0, z1, he]
  exact ⟨fun h => noAdj_bits hI.1 _ ⟨h.2, h.1⟩, fun h => noAdj_bits hI.2 _ ⟨h.2, h.1⟩⟩

end Params

open Filter Topology NormalNumbers

theorem hasSum_digits (s : ℕ → ℕ) (hs : ∀ i, s i < 2) :
    HasSum (fun i => (s i : ℝ) / 2 ^ (i + 1)) (realOfDigits 2 s) := by
  have hsum : Summable (fun i => (s i : ℝ) / 2 ^ (i + 1)) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      ((hasSum_geometric_two' 1).summable)
    have : (s i : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (hs i)
    rw [pow_succ]
    have h2 : (0 : ℝ) < 2 ^ i := by positivity
    rw [div_le_div_iff₀ (by positivity) h2]
    nlinarith
  unfold realOfDigits
  push_cast
  exact hsum.hasSum

theorem realOfDigits_add_compl (s : ℕ → ℕ) (hs : ∀ i, s i < 2) :
    realOfDigits 2 s + realOfDigits 2 (fun i => 1 - s i) = 1 := by
  have h := (hasSum_digits s hs).add (hasSum_digits (fun i => 1 - s i) (fun i => by omega))
  refine h.unique ?_
  convert hasSum_geometric_two' 1 using 1
  funext i
  have : ((1 - s i : ℕ) : ℝ) = 1 - s i := by
    rw [Nat.cast_sub (by have := hs i; omega)]; simp
  rw [this, pow_succ]
  field_simp
  ring

theorem realOfDigits_rat_of_eventually_zero (s : ℕ → ℕ) (hs : ∀ i, s i < 2) (M : ℕ)
    (hz : ∀ i, M ≤ i → s i = 0) : ∃ q : ℚ, realOfDigits 2 s = q := by
  refine ⟨∑ i ∈ Finset.range M, (s i : ℚ) / 2 ^ (i + 1), ?_⟩
  rw [(hasSum_digits s hs).tsum_eq.symm, tsum_eq_sum (s := Finset.range M)]
  · push_cast; rfl
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    simp [hz i hi]

theorem properDigits_of_no11 (s : ℕ → ℕ) (h : ∀ k, ¬ (s k = 1 ∧ s (k + 1) = 1)) :
    ProperDigits 2 s := by
  intro N
  by_cases hN : s N = 1
  · exact ⟨N + 1, by omega, fun h1 => h N ⟨hN, h1⟩⟩
  · exact ⟨N, le_rfl, hN⟩

theorem properDigits_of_eventually_no11 (s : ℕ → ℕ) (M : ℕ)
    (h : ∀ k, M ≤ k → ¬ (s k = 1 ∧ s (k + 1) = 1)) : ProperDigits 2 s := by
  intro N
  have hN := le_max_left N M
  have hM := le_max_right N M
  by_cases h1 : s (max N M) = 1
  · exact ⟨max N M + 1, by omega, fun h2 => h _ hM ⟨h1, h2⟩⟩
  · exact ⟨max N M, hN, h1⟩

namespace Params

variable (p : Params)

/-- The `x` digits are proper (not eventually all ones). -/
theorem xs_proper {g} (hp : p.Good) (hg : p.Chooser g) (β : ℕ → Bool) :
    ProperDigits 2 (p.xs g β) :=
  properDigits_of_eventually_no11 _ p.n0 fun _ hk => (p.no11E hp hg β (by omega)).1

theorem len_tendsto (hp : p.Good) : Tendsto p.len atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_id
  have := hp.hr; simp only [len, id]; nlinarith

/-- The real numbers on branch `β`. -/
noncomputable def xr (g : ℕ → ℕ → ℝ → Bool → ℕ × ℕ) (β : ℕ → Bool) : ℝ :=
  realOfDigits 2 (p.xs g β)

noncomputable def zr (g : ℕ → ℕ → ℝ → Bool → ℕ × ℕ) (β : ℕ → Bool) : ℝ :=
  realOfDigits 2 (p.zs g β)

theorem rval_div (N P Q : ℕ) :
    Rval N P Q / 2 ^ N = 1 - ((P : ℝ) / 2 ^ N) ^ 2 - (Q : ℝ) / 2 ^ N := by
  unfold Rval
  have : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

/-- **The square identity holds in the limit**: `x² + z = 1`. -/
theorem sq_add {g} (hp : p.Good) (hg : p.Chooser g) (β : ℕ → Bool) :
    p.xr g β ^ 2 + p.zr g β = 1 := by
  have hX : Tendsto (fun n => ((p.path g β n).1 : ℝ) / 2 ^ p.len n) atTop (𝓝 (p.xr g β)) := by
    have := ((hasSum_digits _ (p.xs_lt g β)).tendsto_sum_nat).comp (p.len_tendsto hp)
    refine this.congr fun n => ?_
    exact (p.partial_sums hp hg β n).1
  have hZ : Tendsto (fun n => ((p.path g β n).2 : ℝ) / 2 ^ p.len n) atTop (𝓝 (p.zr g β)) := by
    have := ((hasSum_digits _ (p.zs_lt g β)).tendsto_sum_nat).comp (p.len_tendsto hp)
    refine this.congr fun n => ?_
    exact (p.partial_sums hp hg β n).2
  set C := |p.L| + |p.U 0 0| + |p.U 0 1| + |p.U 1 0| + |p.U 1 1| with hC
  have hb : ∀ n, |Rval (p.len n) (p.path g β n).1 (p.path g β n).2| ≤ C := by
    intro n
    obtain ⟨il, iu⟩ := (p.path_inv hp hg β n).inv
    simp only [len] at *
    have hUle : p.U ((p.path g β n).1 % 2) ((p.path g β n).2 % 2) ≤
        |p.U 0 0| + |p.U 0 1| + |p.U 1 0| + |p.U 1 1| := by
      rcases Nat.mod_two_eq_zero_or_one (p.path g β n).1 with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (p.path g β n).2 with h2 | h2 <;>
      rw [h1, h2] <;>
      linarith [le_abs_self (p.U 0 0), le_abs_self (p.U 0 1), le_abs_self (p.U 1 0),
        le_abs_self (p.U 1 1), abs_nonneg (p.U 0 0), abs_nonneg (p.U 0 1),
        abs_nonneg (p.U 1 0), abs_nonneg (p.U 1 1)]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le p.L, abs_nonneg (p.U 0 0), abs_nonneg (p.U 0 1),
        abs_nonneg (p.U 1 0), abs_nonneg (p.U 1 1)]
    · linarith [abs_nonneg p.L]
  have hR : Tendsto (fun n => Rval (p.len n) (p.path g β n).1 (p.path g β n).2 / 2 ^ p.len n)
      atTop (𝓝 0) := by
    have hg0 : Tendsto (fun n => C * (1 / 2 : ℝ) ^ p.len n) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (p.len_tendsto hp)).const_mul C
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) hg0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p.len n),
      one_div_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (hb n) (by positivity)
  have hlim : Tendsto (fun n => Rval (p.len n) (p.path g β n).1 (p.path g β n).2 / 2 ^ p.len n)
      atTop (𝓝 (1 - p.xr g β ^ 2 - p.zr g β)) := by
    refine (((hX.pow 2).const_sub 1).sub hZ).congr fun n => ?_
    rw [rval_div]
  have := tendsto_nhds_unique hlim hR
  linarith

end Params

namespace Params

variable (p : Params)

/-- Branches that agree before `n` reach the same state at `n`. -/
theorem path_agree (g : ℕ → ℕ → ℝ → Bool → ℕ × ℕ) {β β' : ℕ → Bool} :
    ∀ n, (∀ m < n, β m = β' m) → p.path g β n = p.path g β' n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := path_agree g n (fun m hm => h m (by omega))
    simp only [path, ih, h n (by omega)]

/-- Distinct branches give distinct `x`-digit sequences. -/
theorem xs_injective {g} (hp : p.Good) (hg : p.Chooser g) : Function.Injective (p.xs g) := by
  classical
  intro β β' hxs
  by_contra hne
  have hex : ∃ n, β n ≠ β' n := by
    by_contra h; push Not at h; exact hne (funext h)
  let n := Nat.find hex
  have hn : β n ≠ β' n := Nat.find_spec hex
  have hlt : ∀ m < n, β m = β' m := fun m hm => by
    by_contra h; exact Nat.find_min hex hm h
  have hsame := p.path_agree g n hlt
  -- equal digit sequences force equal prefixes at level `n + 1`
  have hP : (p.path g β (n + 1)).1 = (p.path g β' (n + 1)).1 := by
    have h1 := (p.partial_sums hp hg β (n + 1)).1
    have h2 := (p.partial_sums hp hg β' (n + 1)).1
    rw [hxs] at h1
    have : ((p.path g β (n + 1)).1 : ℝ) = (p.path g β' (n + 1)).1 := by
      have h3 : ((p.path g β (n + 1)).1 : ℝ) / 2 ^ p.len (n + 1) =
          ((p.path g β' (n + 1)).1 : ℝ) / 2 ^ p.len (n + 1) := h1.symm.trans h2
      have h4 : (2 : ℝ) ^ p.len (n + 1) ≠ 0 := by positivity
      field_simp at h3; exact h3
    exact_mod_cast this
  have hI := (p.path_inv hp hg β n).inv
  have hd := (hg _ _ _ (by omega) (by omega) hI).1
  simp only [path] at hP
  rw [hsame] at hP hd
  have hab := Nat.add_left_cancel hP
  rcases Bool.eq_false_or_eq_true (β n) with h | h <;>
  · have h' : β' n = !β n := by cases hb : β n <;> cases hb' : β' n <;> simp_all
    rw [h'] at hab
    rw [h] at hab
    first | exact hd hab | exact hd hab.symm

theorem xr_injective {g} (hp : p.Good) (hg : p.Chooser g) : Function.Injective (p.xr g) := by
  intro β β' h
  apply p.xs_injective hp hg
  have e1 := digitOf_realOfDigits 2 le_rfl _ (p.xs_lt g β) (p.xs_proper hp hg β)
  have e2 := digitOf_realOfDigits 2 le_rfl _ (p.xs_lt g β') (p.xs_proper hp hg β')
  unfold xr at h
  rw [← e1, ← e2, h]

/-- A branch whose `x²` is irrational. -/
theorem exists_irrational_branch {g} (hp : p.Good) (hg : p.Chooser g) :
    ∃ β, ∀ q : ℚ, p.xr g β ^ 2 ≠ q := by
  by_contra hall
  push Not at hall
  have hcount : (Set.univ : Set (ℕ → Bool)).Countable := by
    have hsub : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ q : ℚ, {β | p.xr g β ^ 2 = q} := by
      intro β _
      obtain ⟨q, hq⟩ := hall β
      exact Set.mem_iUnion.2 ⟨q, hq⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun q => ?_)
    refine Set.Subsingleton.countable fun β hβ β' hβ' => ?_
    have h0 : 0 ≤ p.xr g β := (realOfDigits_mem_Ico 2 le_rfl _ (p.xs_lt g β)
      (p.xs_proper hp hg β)).1
    have h0' : 0 ≤ p.xr g β' := (realOfDigits_mem_Ico 2 le_rfl _ (p.xs_lt g β')
      (p.xs_proper hp hg β')).1
    have hsq : p.xr g β ^ 2 = p.xr g β' ^ 2 :=
      (hβ : p.xr g β ^ 2 = q).trans (hβ' : p.xr g β' ^ 2 = q).symm
    exact p.xr_injective hp hg ((sq_eq_sq₀ h0 h0').1 hsq)
  have hunc : Uncountable (ℕ → Bool) := by
    rw [← Cardinal.aleph0_lt_mk_iff, ← Cardinal.power_def]
    simpa using Cardinal.cantor Cardinal.aleph0
  exact Set.not_countable_univ hcount

/-- **The stitch**: a branching certificate yields an irrational `x` with no `11` in `x` and
no `00` in `x²`, both from the first digit on (for no-`11` seeds). -/
theorem sibling_of_twoWay (hp : p.Good) (hs : NoAdj p.u ∧ NoAdj p.v) (htw : p.TwoWay) :
    ∃ x : ℝ, Irrational x ∧ (∀ n, ¬ OccursAt 2 x [1, 1] n) ∧
      (∀ n, ¬ OccursAt 2 (x ^ 2) [0, 0] n) := by
  obtain ⟨g, hg⟩ := p.exists_chooser htw
  obtain ⟨β, hβ⟩ := p.exists_irrational_branch hp hg
  have hx : p.xr g β = realOfDigits 2 (p.xs g β) := rfl
  have hxP := properDigits_of_no11 _ fun k => (p.no11 hp hg hs β k).1
  have hx01 := realOfDigits_mem_Ico 2 le_rfl _ (p.xs_lt g β) hxP
  have hxd := digitOf_realOfDigits 2 le_rfl _ (p.xs_lt g β) hxP
  have hsq := p.sq_add hp hg β
  -- the `z` digits do not end in zeros, else `x² = 1 − z` would be rational
  have hzP : ProperDigits 2 (fun i => 1 - p.zs g β i) := by
    intro N
    by_contra hN
    push Not at hN
    obtain ⟨q, hq⟩ := realOfDigits_rat_of_eventually_zero (p.zs g β) (p.zs_lt g β) N
      (fun i hi => by have := hN i hi; have := p.zs_lt g β i; omega)
    exact hβ (1 - q) (by push_cast; unfold zr at hsq; rw [← hq]; linarith)
  have hcomp := realOfDigits_add_compl (p.zs g β) (p.zs_lt g β)
  have hx2 : p.xr g β ^ 2 = realOfDigits 2 (fun i => 1 - p.zs g β i) := by
    unfold zr at hsq; linarith
  have hlt : ∀ i, 1 - p.zs g β i < 2 := fun i => by omega
  have hy01 := realOfDigits_mem_Ico 2 le_rfl _ hlt hzP
  have hyd := digitOf_realOfDigits 2 le_rfl _ hlt hzP
  refine ⟨p.xr g β, ?_, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    exact hβ (q ^ 2) (by rw [← hq]; push_cast; ring)
  · intro n hocc
    have h0 := hocc 0 (by simp)
    have h1 := hocc 1 (by simp)
    rw [hx, Int.fract_eq_self.2 hx01, hxd] at h0 h1
    exact (p.no11 hp hg hs β n).1 ⟨by simpa using h0, by simpa using h1⟩
  · intro n hocc
    have h0 := hocc 0 (by simp)
    have h1 := hocc 1 (by simp)
    rw [hx2, Int.fract_eq_self.2 hy01, hyd] at h0 h1
    simp only [add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    have a0 := p.zs_lt g β n
    have a1 := p.zs_lt g β (n + 1)
    exact (p.no11 hp hg hs β n).2 ⟨by omega, by omega⟩

end Params

/-! ### The concrete certificate (`n0 = 24`, `r = 11`) -/

open NormalNumbers.SqrtTwoRoutes.SiblingCover in
/-- The seed and invariant. -/
noncomputable def e4 : Params where
  n0 := 24
  r := 11
  u := 10832165
  v := 9783457
  η := 1 / 1000
  L := 1 / 25
  U := realHi

open NormalNumbers.SqrtTwoRoutes.SiblingCover in
theorem e4_good : e4.Good where
  hr := by norm_num [e4]
  hη := by norm_num [e4]
  hu := by norm_num [e4]
  hv := by norm_num [e4]
  seed := by
    simp only [e4, Params.Inv, Rval, realHi, realSlope]
    norm_num

open NormalNumbers.SqrtTwoRoutes.SiblingCover in
theorem e4_twoWay : e4.TwoWay := by
  intro i j hi hj R hR
  obtain ⟨a, b, c, d, hac, ⟨ha, hb, h1, h2⟩, ⟨hc, hd, h3, h4⟩⟩ := real_cover i j hi hj R hR.1 hR.2
  have hadm : ∀ k w, allowed k w → e4.Adm k w := by
    intro k w ⟨w1, w2, w3⟩
    exact ⟨by norm_num [e4]; omega, w2, by norm_num [e4]; omega⟩
  have hs : e4.slope = realSlope := by norm_num [Params.slope, e4, realSlope]
  refine ⟨a, b, c, d, hac, ⟨hadm _ _ ha, hadm _ _ hb, ?_, ?_⟩, ⟨hadm _ _ hc, hadm _ _ hd, ?_, ?_⟩⟩ <;>
    (rw [hs]; simp only [e4]; norm_num; linarith)

/-- **`IsolatedSquareSibling` holds**, in the strong form: an irrational `x` whose binary
digits never contain `11`, while those of `x²` never contain `00`. -/
theorem isolatedSquareSibling_strong :
    ∃ x : ℝ, Irrational x ∧ (∀ n, ¬ OccursAt 2 x [1, 1] n) ∧
      (∀ n, ¬ OccursAt 2 (x ^ 2) [0, 0] n) :=
  e4.sibling_of_twoWay e4_good ⟨by simp only [e4, NoAdj]; decide, by simp only [e4, NoAdj]; decide⟩
    e4_twoWay

theorem isolatedSquareSibling : ConvCarry.IsolatedSquareSibling := by
  obtain ⟨x, hx, h1, h2⟩ := isolatedSquareSibling_strong
  exact ⟨x, hx, ⟨0, fun n _ => h1 n⟩, ⟨0, fun n _ => h2 n⟩⟩

end NormalNumbers.SqrtTwoRoutes.SiblingBranch
