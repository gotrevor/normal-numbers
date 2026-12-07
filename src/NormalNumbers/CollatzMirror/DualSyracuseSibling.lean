/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuseL2
import Mathlib.NumberTheory.Padics.Hensel

/-!
# The sibling family: `DualCharL2Bounded` is a specific-parameter problem

Lane G, review lap 28.  The open node `DualCharL2Bounded` (the unit second moment
`U_n = Σ_{3 ∤ c < 3^{n+1}} |φ_n(c)|²` of the dual Syracuse characteristic function is bounded) is
embedded in the one-parameter family obtained by replacing the multiplier `2` by `r`:

    K_0 = 1,   K_{n+1} = 1 + 3 r^a K_n,   P(a) = 2^{-a} (a ≥ 1),

with characteristic function `sibChar r` (`sibChar_two : sibChar 2 = dualChar`) and unit second
moment `sibUnitMass r` (`dualCharL2Bounded_iff_sibling`).

**What is proved here.**
* The control `r = 1` (finite order): `‖sibChar 1 n c‖ = 1` and `sibUnitMass 1 n ≥ 3^n`
  (`not_siblingL2Bounded_one`).  So boundedness needs the multiplier to have infinite order.
* **Exact separation for natural multipliers** (`wordVal_injective`): for every natural `r ≥ 2`,
  two valuation words of the same length with the same value `K` are equal.  (`K ≡ 1 mod r`, so
  `r^{a+1} K = r^{a'+1} K'` forces `a = a'`.)
* **An exceptional parameter with exact overlaps** (`wordVal_overlap`,
  `exists_exceptional_multiplier`): `K(0,2,h+1,w) − K(2,1,h,w) = 3r(1 − r)(1 + r + 3r³)` in every
  commutative ring, and `1 + r + 3r³` has a 3-adic root `r* ≡ −1 mod 3` (Hensel).  At `r*` the word
  pairs `(0,2,h+1,w)`, `(2,1,h,w)` collide exactly, for every `h` and every tail `w`.

**What the probe says** (`experiments/collatz_mirror/sibling_l2/`, lap 28, results in
`RESULTS.txt`; exact laws of `K_n mod 3^{n+1}`; known-answer controls `r = 1`: `U` multiplies by
exactly `3` per level, and `r = −1`: by exactly `5/3`, the predicted rates).
* `U_n(r)` stays bounded for every natural multiplier tried (`n ≤ 10`): `r = 2: 1.2205`
  (`n = 15`: `1.22206`), `5: 1.669`, `11: 1.688`, `4: 2.385`, `7: 2.121`, `−2: 2.078`, `8: 2.508`,
  `17: 1.953`, `10: 7.594`, `28: 27.56`, `82: ≈ 95`; the limit grows like `≈ 3^s` with
  `s = v_3(r − 1)`.
* Over the whole disk `r ≡ 2 mod 9` the **mean** of `U_n(r)` is flat (`1.4059, 1.4124, 1.4130,
  1.4128, 1.4128, 1.4128` for `n = 3..8`) while the **maximum** grows linearly (`1.80, 2.05, 2.27,
  2.53, 2.80` for `n = 4..8`).  The maximizers converge 3-adically (`56 → 218 → 947 → 5321 → 11882
  → 31565`) to `r*`, the root of `1 + r + 3r³` (`31565` solves it mod `3^11`), where `U_n` keeps
  growing with increasing increments (`2.27, 2.53, 2.80, 3.10, 3.43, 3.78` for `n = 6..11`).
* A heuristic that predicted unboundedness from the neutral recurrence
  `κ(r) = Σ_{k≠0} 2^{-|k|} v_3(r^k − 1) > 1` is **refuted**: `r = 4, 7, 8, 17` have `κ ≥ 1.36`
  and bounded `U`.

**Reading.**  This is the picture of Bernoulli convolutions: almost every parameter is fine,
exceptional algebraic parameters with exact overlaps exist, and `r = 2` is a specific parameter
with exact separation.  Bounded `U` at the critical `L²` exponent (`Σ_a 4^{-a} = 1/3` exactly) is a
quantitative-separation statement for one parameter; no finite-depth residue argument can reach it
(lap 26: saturation at `85/63`).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset
open NormalNumbers.CollatzMirror
open NormalNumbers.ConjecturePoolCollatzFourier

/-! ### The family -/

/-- **The sibling characteristic function** with multiplier `r`: `φ^{(r)}_n(c) = E e(c K_n/3^{n+1})`
for `K_{n+1} = 1 + 3 r^a K_n`, geometric valuations. -/
noncomputable def sibChar (r : ℕ) : ℕ → ℕ → ℂ
  | 0, c => ex ((c : ℝ) / 3)
  | n + 1, c => ex ((c : ℝ) / 3 ^ (n + 2)) *
      ∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) * sibChar r n (c * r ^ (a + 1))

/-- The multiplier `2` is the dual Syracuse characteristic function. -/
theorem sibChar_two : ∀ n c : ℕ, sibChar 2 n c = dualChar n c
  | 0, c => by rw [sibChar, dualChar_zero]
  | n + 1, c => by
    rw [sibChar, dualChar_succ]
    congr 1
    refine tsum_congr fun a => ?_
    rw [sibChar_two n]

/-- The unit second moment of the sibling. -/
noncomputable def sibUnitMass (r n : ℕ) : ℝ := ∑ c ∈ unitRes n, ‖sibChar r n c‖ ^ 2

theorem sibUnitMass_two (n : ℕ) : sibUnitMass 2 n = unitMass n := by
  unfold sibUnitMass unitMass
  refine sum_congr rfl fun c _ => ?_
  rw [sibChar_two]

/-- Bounded unit second moment for the multiplier `r`. -/
def SiblingL2Bounded (r : ℕ) : Prop := ∃ C : ℝ, ∀ n : ℕ, sibUnitMass r n ≤ C

theorem dualCharL2Bounded_iff_sibling : DualCharL2Bounded ↔ SiblingL2Bounded 2 := by
  unfold DualCharL2Bounded SiblingL2Bounded
  simp only [sibUnitMass_two]

/-! ### The control `r = 1` -/

theorem norm_sibChar_one : ∀ n c : ℕ, ‖sibChar 1 n c‖ = 1
  | 0, c => by rw [sibChar, norm_ex]
  | n + 1, c => by
    rw [sibChar]
    simp only [one_pow, mul_one]
    rw [tsum_mul_right, tsum_half_pow_succ_complex, one_mul, norm_mul, norm_ex,
      norm_sibChar_one n c, one_mul]

theorem three_pow_le_card_unitRes (n : ℕ) : 3 ^ n ≤ (unitRes n).card := by
  have hsub : (range (3 ^ n)).image (fun j => 3 * j + 1) ⊆ unitRes n := by
    intro c hc
    simp only [mem_image, mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    simp only [unitRes, mem_filter, mem_range]
    constructor
    · rw [pow_succ]; omega
    · omega
  have hinj : Set.InjOn (fun j => 3 * j + 1) (range (3 ^ n) : Set ℕ) := by
    intro x _ y _ h
    simp only at h
    omega
  calc 3 ^ n = ((range (3 ^ n)).image (fun j => 3 * j + 1)).card := by
        rw [card_image_of_injOn hinj, card_range]
    _ ≤ (unitRes n).card := card_le_card hsub

theorem sibUnitMass_one (n : ℕ) : sibUnitMass 1 n = (unitRes n).card := by
  unfold sibUnitMass
  simp only [norm_sibChar_one, one_pow, sum_const, nsmul_eq_mul, mul_one]

/-- **Control: the multiplier `1` (finite order) has `U_n ≥ 3^n`.** -/
theorem three_pow_le_sibUnitMass_one (n : ℕ) : (3 : ℝ) ^ n ≤ sibUnitMass 1 n := by
  rw [sibUnitMass_one]
  exact_mod_cast three_pow_le_card_unitRes n

@[blueprint (title := "Dual Syracuse sibling family: the finite-order multiplier r = 1 has unbounded unit second moment (control)")]
theorem not_siblingL2Bounded_one : ¬ SiblingL2Bounded 1 := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 3)
  linarith [hC n, three_pow_le_sibUnitMass_one n]

/-! ### Exact separation and exact overlaps -/

/-- The value of a valuation word: `K([]) = 1`, `K(a :: w) = 1 + 3 r^{a+1} K(w)` (letter `a` is the
valuation `a + 1`). -/
def wordVal {R : Type*} [CommSemiring R] (r : R) : List ℕ → R
  | [] => 1
  | a :: w => 1 + 3 * r ^ (a + 1) * wordVal r w

theorem wordVal_eq_one_add (r : ℕ) : ∀ w : List ℕ, ∃ m, wordVal r w = 1 + r * m
  | [] => ⟨0, by simp [wordVal]⟩
  | a :: w => ⟨3 * r ^ a * wordVal r w, by rw [wordVal, pow_succ]; ring⟩

theorem wordVal_mod {r : ℕ} (hr : 2 ≤ r) (w : List ℕ) : wordVal r w % r = 1 := by
  obtain ⟨m, hm⟩ := wordVal_eq_one_add r w
  rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show 1 < r by omega)]

theorem not_dvd_wordVal {r : ℕ} (hr : 2 ≤ r) (w : List ℕ) : ¬ r ∣ wordVal r w := by
  rw [Nat.dvd_iff_mod_eq_zero, wordVal_mod hr w]
  omega

/-- `r^{a+1} X = r^{a'+1} X'` with `r ∤ X, X'` forces `a = a'`. -/
theorem eq_of_pow_mul_eq {r : ℕ} (hr : 2 ≤ r) {a a' X X' : ℕ} (hX : ¬ r ∣ X) (hX' : ¬ r ∣ X')
    (h : r ^ (a + 1) * X = r ^ (a' + 1) * X') : a = a' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hpos : 0 < r ^ (a + 1) := by positivity
    have e : X = r ^ (a' - a) * X' := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [h, ← mul_assoc, ← pow_add]
      congr 2
      omega
    apply hX
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) _
  · have hpos : 0 < r ^ (a' + 1) := by positivity
    have e : X' = r ^ (a - a') * X := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [← h, ← mul_assoc, ← pow_add]
      congr 2
      omega
    apply hX'
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) _

/-- **Exact separation for natural multipliers.**  For `r ≥ 2`, words of equal length with equal
values are equal: the dual variable of a natural multiplier has no exact overlaps. -/
@[blueprint (title := "Dual Syracuse sibling family: natural multipliers r >= 2 have exact separation (no two valuation words share a value)")]
theorem wordVal_injective {r : ℕ} (hr : 2 ≤ r) :
    ∀ w w' : List ℕ, w.length = w'.length → wordVal r w = wordVal r w' → w = w'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: w, a' :: w', hl, he => by
    simp only [wordVal] at he
    have h3 : 3 * (r ^ (a + 1) * wordVal r w) = 3 * (r ^ (a' + 1) * wordVal r w') := by
      have := Nat.add_left_cancel he
      simpa only [mul_assoc] using this
    have h1 : r ^ (a + 1) * wordVal r w = r ^ (a' + 1) * wordVal r w' :=
      Nat.eq_of_mul_eq_mul_left (by norm_num) h3
    have haa : a = a' := eq_of_pow_mul_eq hr (not_dvd_wordVal hr w) (not_dvd_wordVal hr w') h1
    subst haa
    have hpos : 0 < r ^ (a + 1) := by positivity
    have hw : wordVal r w = wordVal r w' := Nat.eq_of_mul_eq_mul_left hpos h1
    rw [wordVal_injective hr w w' (by simpa using hl) hw]

/-- **The overlap identity.**  In every commutative ring,
`K(0,2,h+1,w) − K(2,1,h,w) = 3 r (1 − r)(1 + r + 3r³)`. -/
theorem wordVal_overlap {R : Type*} [CommRing R] (r : R) (h : ℕ) (w : List ℕ) :
    wordVal r (0 :: 2 :: (h + 1) :: w) - wordVal r (2 :: 1 :: h :: w)
      = 3 * r * (1 - r) * (1 + r + 3 * r ^ 3) := by
  simp only [wordVal]
  ring

/-- **An exceptional 3-adic multiplier.**  `1 + r + 3r³` has a root `r* ∈ ℤ_3` with
`r* ≡ −1 mod 3` (Hensel at `−1`: `F(−1) = −3`, `F'(−1) = 10`).  By `wordVal_overlap`, at `r*` the
words `(0,2,h+1,w)` and `(2,1,h,w)` have the same value for every `h` and `w`: exact overlaps.
`r* ≡ 31565 mod 3^11` (`exceptional_appr`). -/
@[blueprint (title := "Dual Syracuse sibling family: an exceptional 3-adic multiplier (root of 1 + r + 3r^3) with exact overlaps")]
theorem exists_exceptional_multiplier :
    ∃ z : ℤ_[3], 1 + z + 3 * z ^ 3 = 0 ∧ ‖z + 1‖ < 1 := by
  set F : Polynomial ℤ := Polynomial.C 3 * Polynomial.X ^ 3 + Polynomial.X + 1 with hF
  have hFa : F.aeval (-1 : ℤ_[3]) = -3 := by
    simp only [hF, map_add, map_mul, map_pow, Polynomial.aeval_X, map_one, map_ofNat]
    norm_num
  have h3' : (Polynomial.aeval (-1 : ℤ_[3])) (3 : Polynomial ℤ) = 3 := by
    have := map_natCast (Polynomial.aeval (R := ℤ) (-1 : ℤ_[3])) 3
    simpa using this
  have hF' : F.derivative.aeval (-1 : ℤ_[3]) = 10 := by
    norm_num [hF, h3']
  have h3 : ‖(-3 : ℤ_[3])‖ = 3⁻¹ := by
    rw [norm_neg]
    have := PadicInt.norm_p (p := 3)
    exact_mod_cast this
  have h10 : ‖(10 : ℤ_[3])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => ?_)
    have h := (PadicInt.norm_int_lt_one_iff_dvd (p := 3) 10).1 (by exact_mod_cast hlt)
    omega
  obtain ⟨z, hz, hdist, -, -⟩ := hensels_lemma (F := F) (a := -1)
    (by rw [hFa, hF', h3, h10]; norm_num)
  refine ⟨z, ?_, ?_⟩
  · have e : F.aeval z = 1 + z + 3 * z ^ 3 := by
      simp only [hF, map_add, map_mul, map_pow, Polynomial.aeval_X, map_one, map_ofNat]
      ring
    rw [← e, hz]
  · rw [hF', h10] at hdist
    simpa using hdist

/-- The natural approximant `31565` of `r*` solves `1 + r + 3r³ ≡ 0 mod 3^11` (the limit of the
probe's maximizers of `U_n` over the disk `r ≡ 2 mod 9`). -/
theorem exceptional_appr : (1 + 31565 + 3 * 31565 ^ 3) % 3 ^ 11 = 0 := by norm_num

/-! ### Open nodes -/

/-- **Open conjecture (lap 28): every natural multiplier `r ≥ 2` prime to 3 has bounded unit
second moment.**

Evidence (lap-28 probe, exact laws, `n ≤ 10`, controls `r = 1, −1` exact): bounded-looking `U_n(r)`
for `r = 2, 4, 5, 7, 8, 10, 11, 17, 28, 82` (limits listed in the module docstring, growing like
`≈ 3^{v_3(r−1)}`).  Natural multipliers have exact separation (`wordVal_injective`); the exceptional
3-adic multiplier `r*` (`exists_exceptional_multiplier`) does not, and there `U_n` grows.
Difficulty: a specific-parameter absolute-continuity statement at the critical `L²` exponent
(`Σ_a 4^{-a} = 1/3`), the 3-adic analogue of `L²` density for a fixed Bernoulli convolution; the
mean over the disk `r ≡ 2 mod 9` is bounded numerically (`DiskMeanBounded`), but no argument for a
fixed parameter is known.  Implies `DualCharL2Bounded`
(`dualCharL2Bounded_of_siblingNat`). -/
def SiblingL2BoundedNat : Prop := ∀ r : ℕ, 2 ≤ r → ¬ 3 ∣ r → SiblingL2Bounded r

theorem dualCharL2Bounded_of_siblingNat (h : SiblingL2BoundedNat) : DualCharL2Bounded :=
  dualCharL2Bounded_iff_sibling.2 (h 2 le_rfl (by norm_num))

/-- **Open node (lap 28): the mean over the disk `r ≡ 2 mod 9` is bounded** (the transversality,
"almost every parameter" form).  `U_n(r)` depends on `r` modulo `3^{n+1}`; the mean over the
`3^{n-1}` residues `r ≡ 2 mod 9` below `3^{n+1}` is `1.4059, 1.4124, 1.4130, 1.4128, 1.4128,
1.4128` for `n = 3..8` (lap-28 probe), while the maximum grows linearly.  Mechanism (transversality,
3-adic Hensel counting over the parameter) not yet carried out: the leading term `1 − r^d` of a
fresh collision is divisible by 3 for even `d`, so the count must go to second order. -/
def DiskMeanBounded : Prop :=
  ∃ C : ℝ, ∀ n : ℕ,
    (∑ r ∈ (range (3 ^ (n + 1))).filter (fun r => r % 9 = 2), sibUnitMass r n)
      ≤ C * ((range (3 ^ (n + 1))).filter (fun r => r % 9 = 2)).card

/-- **Open node (lap 28): the unit second moment is unbounded at the exceptional multiplier**,
read through its natural approximants `r*_n = appr(r*, n + 1)`.  Numerics along
`r ≡ 31565 mod 3^11`: `U_n = 2.27, 2.53, 2.80, 3.10, 3.43, 3.78` (`n = 6..11`), increments
increasing.  It would show that exact separation (`wordVal_injective`) is the
property that a proof of `SiblingL2BoundedNat` must use. -/
def ExceptionalUnbounded : Prop :=
  ∀ z : ℤ_[3], 1 + z + 3 * z ^ 3 = 0 → ∀ C : ℝ, ∃ n : ℕ, C < sibUnitMass (z.appr (n + 1)) n

end NormalNumbers.CollatzMirror.Sibling
