/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzFamily
import NormalNumbers.ConjugateDrift.GrayNormal

/-!
# The unit members of the Collatz family are both the 2-adic Borel statement

`CollatzFamily.lean` places the binary shift (`q = 1`, `d = -1`) and the `3x + 1` map in one
family `x ↦ x / 2 ∣ (q x + d) / 2` on `ℤ₂` and asks the dichotomy "an algebraic point repeats or
has a normal itinerary" of each member.  This file settles what the dichotomy *is* for every
member outside the range `|q| ≥ 3`, `q` odd, `d` odd.

| `(q, d)` | `AlgebraicDichotomyAt q d` | declaration |
|---|---|---|
| `q` odd, `d` odd | independent of `d` | `algebraicDichotomyAt_odd_iff` |
| `q = 1`, `d` odd | `⟺ TwoAdicBorel` | `algebraicDichotomyAt_one_iff`, `algebraicDichotomy_one_iff` |
| `q = -1`, `d` odd | `⟺ TwoAdicBorel` | `algebraicDichotomyAt_neg_one_iff` |
| `q` even, `d` odd | true, vacuously (only the zero orbit exists) | `algebraicDichotomyAt_of_even_odd`, `algebraicDichotomy_of_even` |
| `q = d = 2` | **false** (the itinerary is not forced; `o k = k`) | `not_algebraicDichotomyAt_two_two` |

**Mechanisms.**

* `d`-independence: `x ↦ (d / d') x` conjugates the `(q, d')` map to the `(q, d)` map and
  preserves parity, algebraicity and injectivity (`isOrbit_smul`).
* `q = 1`: with `d = -1` the map is the binary shift, so by `d`-independence the `x + 1` map
  (the `q = 1` member of the headline family `AlgebraicDichotomy q`) is the shift read on `-x`.
* `q = -1`: the `(-1, -1)` map is `x ↦ x / 2` on even `x` and `x ↦ (-x - 1) / 2` on odd `x`.  As
  `-x - 1` is the bitwise complement, the map is "drop the low digit; if it was `1`, complement
  the rest".  So the orbit is the shift orbit `y` of the same point, complemented when the
  previous digit was `1` (`twist`), and the itinerary is the **Gray code** `c k xor c (k - 1)` of
  the binary digits `c` (`isOrbit_gray`, `isOrbit_cumXor`).  Binary normality is invariant under
  the Gray-code map in both directions (`GrayNormal.normal_gray_iff`).

**What this does and does not say.**  The two unit members carry exactly the content of the
2-adic Borel conjecture, by explicit finite-state conjugacies.  The even members carry none, and
the definition `AlgebraicDichotomyAt` is false outside odd `d` (so "for all `q`, `d`" readings of
the family must keep `d` odd).  Nothing here touches `q = 3`: the conjugacy from the `3x + 1` map
to the shift is not finite-state, and the Maze row's REOPEN condition (a transfer between the
`q = 1` and `q = 3` members) is untouched.

Numerical check with controls that fail: `experiments/conjugate_drift/unit_members.py`.
-/

namespace NormalNumbers.ConjugateDrift.CollatzUnits

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzFamily
  NormalNumbers.ConjugateDrift.GrayNormal

/-! ## Parity in `ℤ_[2]` -/

theorem toZMod_two_mul (z : ℤ_[2]) : PadicInt.toZMod (2 * z) = 0 := by
  have h2 : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
    rw [map_ofNat]; decide
  rw [map_mul, h2, zero_mul]

theorem toZMod_intCast_of_odd {d : ℤ} (hd : Odd d) : PadicInt.toZMod (d : ℤ_[2]) = 1 := by
  rw [map_intCast]
  obtain ⟨k, rfl⟩ := hd
  push_cast
  rw [show (2 : ZMod 2) = 0 by decide]; simp

theorem toZMod_intCast_of_even {q : ℤ} (hq : Even q) : PadicInt.toZMod (q : ℤ_[2]) = 0 := by
  rw [map_intCast]
  obtain ⟨k, rfl⟩ := hq
  push_cast
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide]; simp

theorem isUnit_intCast_of_odd {d : ℤ} (hd : Odd d) : IsUnit (d : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => ?_)
  rw [PadicInt.norm_int_lt_one_iff_dvd] at hlt
  exact (Int.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr (by exact_mod_cast hlt))

/-- **Determinism.**  For odd `d` the itinerary and the next point are functions of the current
point (no parity assumption on `q`). -/
theorem orbit_det (d : ℤ) (hd : Odd d) {q : ℤ_[2]} (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit q (d : ℤ_[2]) o b) {m n : ℕ} (h : o m = o n) :
    b m = b n ∧ o (m + 1) = o (n + 1) := by
  have hm := horb m
  have hn := horb n
  have key : ∀ x y z : ℤ_[2], 2 * y = q * x + d → 2 * z = x → False := by
    intro x y z h1 h2
    have e1 := congrArg PadicInt.toZMod h1
    have e2 := congrArg PadicInt.toZMod h2
    rw [toZMod_two_mul] at e1 e2
    rw [map_add, map_mul, ← e2, mul_zero, zero_add, toZMod_intCast_of_odd hd] at e1
    exact absurd e1 (by decide)
  have h2 : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
  cases hbm : b m <;> cases hbn : b n <;>
    simp only [hbm, hbn, Bool.false_eq_true, if_false, if_true] at hm hn
  · exact ⟨rfl, mul_left_cancel₀ h2 (by rw [hm, hn, h])⟩
  · exact (key (o n) (o (n + 1)) (o (m + 1)) hn (by rw [hm, h])).elim
  · exact (key (o m) (o (m + 1)) (o (n + 1)) hm (by rw [hn, h])).elim
  · exact ⟨rfl, mul_left_cancel₀ h2 (by rw [hm, hn, h])⟩

theorem orbit_shift (d : ℤ) (hd : Odd d) {q : ℤ_[2]} (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit q (d : ℤ_[2]) o b) {m n : ℕ} (h : o m = o n) (j : ℕ) :
    o (m + j) = o (n + j) := by
  induction j with
  | zero => simpa using h
  | succ j ih => exact (orbit_det d hd o b horb ih).2

/-! ## Independence of `d` -/

/-- Scaling an orbit of `qx + d` by `a` gives an orbit of `qx + a d` with the same itinerary. -/
theorem isOrbit_smul {R : Type*} [CommRing R] (a q d : R) (o : ℕ → R) (b : ℕ → Bool)
    (h : IsOrbit q d o b) : IsOrbit q (a * d) (fun k => a * o k) b := by
  intro k
  have hk := h k
  cases hb : b k <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hk ⊢ <;>
    linear_combination a * hk

/-- The dichotomy at `(q, d)` transfers to `(q, d')` for odd `d`, `d'`: the maps are conjugate by
`x ↦ (d / d') x`. -/
theorem algebraicDichotomyAt_of_odd (q d d' : ℤ) (hd : Odd d) (hd' : Odd d')
    (h : AlgebraicDichotomyAt q d) : AlgebraicDichotomyAt q d' := by
  intro o b horb halg
  obtain ⟨u, hu⟩ := (isUnit_intCast_of_odd hd').exists_right_inv
  set a : ℤ_[2] := (d : ℤ_[2]) * u with ha
  have had : a * (d' : ℤ_[2]) = d := by rw [ha]; linear_combination (d : ℤ_[2]) * hu
  have horb' : IsOrbit (q : ℤ_[2]) (d : ℤ_[2]) (fun k => a * o k) b := by
    have := isOrbit_smul a _ _ o b horb
    rwa [had] at this
  have hd0 : (d : ℤ_[2]) ≠ 0 := by
    intro h0
    have h0' : d = 0 := by exact_mod_cast h0
    subst h0'
    simp at hd
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have ha0 : a ≠ 0 := mul_ne_zero hd0 hu0
  have halg_u : IsAlgebraic ℤ u := by
    refine ⟨Polynomial.C d' * Polynomial.X - 1, fun h0 => ?_, ?_⟩
    · have := congrArg (Polynomial.eval 0) h0
      simp at this
    · rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
      simpa [sub_eq_zero] using hu
  have halg_d : IsAlgebraic ℤ (d : ℤ_[2]) := by
    simpa [algebraMap_int_eq, eq_intCast] using isAlgebraic_algebraMap (R := ℤ) (A := ℤ_[2]) d
  have halg' : IsAlgebraic ℤ (a * o 0) := (halg_d.mul halg_u).mul halg
  rcases h _ b horb' halg' with h1 | h1
  · exact Or.inl fun hinj => h1 ((mul_right_injective₀ ha0).comp hinj)
  · exact Or.inr h1

/-- **The dichotomy does not depend on the odd shift `d`.** -/
theorem algebraicDichotomyAt_odd_iff (q d d' : ℤ) (hd : Odd d) (hd' : Odd d') :
    AlgebraicDichotomyAt q d ↔ AlgebraicDichotomyAt q d' :=
  ⟨algebraicDichotomyAt_of_odd q d d' hd hd', algebraicDichotomyAt_of_odd q d' d hd' hd⟩

/-! ## `q = 1` -/

/-- **`q = 1`: every `x + d` member is the 2-adic Borel statement.** -/
theorem algebraicDichotomyAt_one_iff (d : ℤ) (hd : Odd d) :
    AlgebraicDichotomyAt 1 d ↔ TwoAdicBorel :=
  algebraicDichotomyAt_odd_iff 1 d (-1) hd (by decide)

/-- **The `q = 1` member of the headline family is the 2-adic Borel statement.** -/
theorem algebraicDichotomy_one_iff : AlgebraicDichotomy 1 ↔ TwoAdicBorel := by
  rw [algebraicDichotomy_iff]
  exact_mod_cast algebraicDichotomyAt_one_iff 1 (by decide)

/-! ## `q = -1`: the Gray code -/

/-- Complement the point when the previous binary digit was `1`. -/
def twist {R : Type*} [CommRing R] (c : ℕ → Bool) (y : ℕ → R) (k : ℕ) : R :=
  if prev c k then -(y k) - 1 else y k

theorem twist_zero {R : Type*} [CommRing R] (c : ℕ → Bool) (y : ℕ → R) : twist c y 0 = y 0 := by
  simp [twist]

theorem twist_succ {R : Type*} [CommRing R] (c : ℕ → Bool) (y : ℕ → R) (k : ℕ) :
    twist c y (k + 1) = if c k then -(y (k + 1)) - 1 else y (k + 1) := rfl

/-- One step of the conjugacy, shift to `(-1, -1)`. -/
theorem twist_step {R : Type*} [CommRing R] (ck pk : Bool) (y y' : R)
    (h : 2 * y' = if ck then 1 * y + -1 else y) :
    2 * (if ck then -y' - 1 else y') =
      if Bool.xor ck pk then (-1) * (if pk then -y - 1 else y) + -1
      else (if pk then -y - 1 else y) := by
  cases ck <;> cases pk <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true] at h ⊢ <;>
    first
      | linear_combination h
      | linear_combination (-1 : R) * h

/-- One step of the conjugacy, `(-1, -1)` to the shift. -/
theorem untwist_step {R : Type*} [CommRing R] (ck pk : Bool) (o o' : R)
    (h : 2 * o' = if Bool.xor ck pk then (-1) * o + -1 else o) :
    2 * (if ck then -o' - 1 else o') =
      if ck then 1 * (if pk then -o - 1 else o) + -1 else (if pk then -o - 1 else o) := by
  cases ck <;> cases pk <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true] at h ⊢ <;>
    first
      | linear_combination h
      | linear_combination (-1 : R) * h

/-- **The shift is conjugate to the `(-1, -1)` map, and the itinerary is the Gray code.** -/
theorem isOrbit_gray {R : Type*} [CommRing R] (y : ℕ → R) (c : ℕ → Bool)
    (h : IsOrbit (1 : R) (-1) y c) : IsOrbit (-1 : R) (-1) (twist c y) (gray c) := by
  intro k
  rw [twist_succ]
  exact twist_step (c k) (prev c k) (y k) (y (k + 1)) (h k)

/-- **Conversely**: the `(-1, -1)` orbit untwists to the shift orbit whose digits are the running
xor of the itinerary. -/
theorem isOrbit_cumXor {R : Type*} [CommRing R] (o : ℕ → R) (b : ℕ → Bool)
    (h : IsOrbit (-1 : R) (-1) o b) :
    IsOrbit (1 : R) (-1) (twist (cumXor b) o) (cumXor b) := by
  intro k
  rw [twist_succ]
  have hb : b k = Bool.xor (cumXor b k) (prev (cumXor b) k) := (congrFun (gray_cumXor b) k).symm
  have hk := h k
  rw [hb] at hk
  exact untwist_step (cumXor b k) (prev (cumXor b) k) (o k) (o (k + 1)) hk

/-- **From Borel to the `-x - 1` map.** -/
theorem dichotomy_neg_one_of_borel (hB : TwoAdicBorel) : AlgebraicDichotomyAt (-1) (-1) := by
  intro o b horb halg
  have horb' : IsOrbit (-1 : ℤ_[2]) (-1) o b := by simpa using horb
  set c := cumXor b with hc
  have hy : IsOrbit (1 : ℤ_[2]) (-1) (twist c o) c := isOrbit_cumXor o b horb'
  have hy' : IsOrbit ((1 : ℤ) : ℤ_[2]) ((-1 : ℤ) : ℤ_[2]) (twist c o) c := by simpa using hy
  rcases hB (twist c o) c hy' (by rw [twist_zero]; exact halg) with h | h
  · refine Or.inl fun hinj => h fun m n hmn => ?_
    obtain ⟨hcm, hsucc⟩ := orbit_det (-1) (by decide) _ _ hy' hmn
    have hoo : o (m + 1) = o (n + 1) := by
      rw [twist_succ, twist_succ, hcm] at hsucc
      cases hcn : c n <;> simp only [hcn, if_true, if_false, Bool.false_eq_true] at hsucc
      · exact hsucc
      · linear_combination -hsucc
    exact Nat.succ_injective (hinj hoo)
  · refine Or.inr ?_
    have := normal_gray c h
    rwa [hc, gray_cumXor] at this

/-- **From the `-x - 1` map to Borel.** -/
theorem borel_of_dichotomy_neg_one (hG : AlgebraicDichotomyAt (-1) (-1)) : TwoAdicBorel := by
  intro y c horb halg
  have horb' : IsOrbit (1 : ℤ_[2]) (-1) y c := by simpa using horb
  have ho : IsOrbit (-1 : ℤ_[2]) (-1) (twist c y) (gray c) := isOrbit_gray y c horb'
  have ho' : IsOrbit ((-1 : ℤ) : ℤ_[2]) ((-1 : ℤ) : ℤ_[2]) (twist c y) (gray c) := by
    simpa using ho
  rcases hG _ _ ho' (by rw [twist_zero]; exact halg) with h | h
  · refine Or.inl fun hinj => h ?_
    -- equal twisted points with equal previous digits are equal shift points
    have key : ∀ i j, prev c i = prev c j → twist c y i = twist c y j → i = j := by
      intro i j hp hij
      apply hinj
      unfold twist at hij
      rw [hp] at hij
      cases hpj : prev c j <;> simp only [hpj, if_true, if_false, Bool.false_eq_true] at hij
      · exact hij
      · linear_combination -hij
    have main : ∀ m n, m < n → twist c y m = twist c y n → False := by
      intro m n hmn hij
      have h1 : twist c y n = twist c y (n + (n - m)) := by
        have := orbit_shift (-1) (by decide) _ _ ho' hij (n - m)
        rwa [show m + (n - m) = n by omega] at this
      by_cases e01 : prev c m = prev c n
      · have := key m n e01 hij; omega
      · by_cases e12 : prev c n = prev c (n + (n - m))
        · have := key _ _ e12 h1; omega
        · have e02 : prev c m = prev c (n + (n - m)) := by
            cases h0 : prev c m <;> cases h1' : prev c n <;>
              cases h2 : prev c (n + (n - m)) <;> simp_all
          have := key _ _ e02 (hij.trans h1); omega
    intro m n hmn
    rcases Nat.lt_trichotomy m n with hlt | heq | hgt
    · exact (main m n hlt hmn).elim
    · exact heq
    · exact (main n m hgt hmn.symm).elim
  · exact Or.inr (normal_of_gray c h)

/-- **`q = -1`: every `-x + d` member is the 2-adic Borel statement** (through the Gray code). -/
theorem algebraicDichotomyAt_neg_one_iff (d : ℤ) (hd : Odd d) :
    AlgebraicDichotomyAt (-1) d ↔ TwoAdicBorel :=
  ⟨fun h => borel_of_dichotomy_neg_one (algebraicDichotomyAt_of_odd (-1) d (-1) hd (by decide) h),
   fun h => algebraicDichotomyAt_of_odd (-1) (-1) d (by decide) hd (dichotomy_neg_one_of_borel h)⟩

/-- **Both unit members of the family are the 2-adic Borel statement.** -/
theorem algebraicDichotomyAt_unit_iff (q d : ℤ) (hq : q = 1 ∨ q = -1) (hd : Odd d) :
    AlgebraicDichotomyAt q d ↔ TwoAdicBorel := by
  rcases hq with rfl | rfl
  · exact algebraicDichotomyAt_one_iff d hd
  · exact algebraicDichotomyAt_neg_one_iff d hd

/-! ## Degenerate members -/

/-- **Even `q`, odd `d`: the dichotomy holds vacuously.**  An odd step is impossible (`q x + d` is
a unit), so `o k = 2 o (k + 1)` for all `k` and the only orbit is the zero orbit. -/
theorem algebraicDichotomyAt_of_even_odd (q d : ℤ) (hq : Even q) (hd : Odd d) :
    AlgebraicDichotomyAt q d := by
  intro o b horb _
  refine Or.inl ?_
  have hb : ∀ k, b k = false := by
    intro k
    by_contra hbk
    rw [Bool.not_eq_false] at hbk
    have hk := horb k
    simp only [hbk, if_true] at hk
    have e := congrArg PadicInt.toZMod hk
    rw [toZMod_two_mul, map_add, map_mul, toZMod_intCast_of_even hq, zero_mul, zero_add,
      toZMod_intCast_of_odd hd] at e
    exact absurd e (by decide)
  have hstep : ∀ k, o k = 2 * o (k + 1) := by
    intro k
    have hk := horb k
    simp only [hb k, Bool.false_eq_true, if_false] at hk
    exact hk.symm
  have hpow : ∀ j k, o k = 2 ^ j * o (k + j) := by
    intro j
    induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k
      have h1 := ih k
      have h2 := hstep (k + j)
      show o k = 2 ^ (j + 1) * o (k + j + 1)
      rw [h1, h2, pow_succ]; ring
  have h2norm : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    have := PadicInt.norm_p (p := 2)
    norm_num at this ⊢
    exact this
  have hzero : ∀ k, o k = 0 := by
    intro k
    by_contra hne
    have hpos : 0 < ‖o k‖ := norm_pos_iff.mpr hne
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : ((2 : ℝ)⁻¹) < 1)
    have hle : ‖o k‖ ≤ ((2 : ℝ)⁻¹) ^ j := by
      rw [hpow j k, norm_mul, norm_pow, h2norm]
      calc ((2 : ℝ)⁻¹) ^ j * ‖o (k + j)‖ ≤ ((2 : ℝ)⁻¹) ^ j * 1 := by
            gcongr; exact PadicInt.norm_le_one _
        _ = _ := mul_one _
    linarith
  intro hinj
  have := hinj ((hzero 0).trans (hzero 1).symm)
  omega

/-- The headline family at even `q` is vacuous. -/
theorem algebraicDichotomy_of_even (q : ℕ) (hq : Even q) : AlgebraicDichotomy q :=
  (algebraicDichotomy_iff q).mpr
    (algebraicDichotomyAt_of_even_odd q 1 ((Int.even_coe_nat q).mpr hq) odd_one)

/-- **`AlgebraicDichotomyAt 2 2` is false.**  With `q` and `d` both even the itinerary is not
forced by parity: `o k = k` with every step "odd" is an injective orbit of `x ↦ (2x + 2) / 2`
starting at the algebraic point `0`, with constant itinerary.  So the family statement needs odd
`d`. -/
theorem not_algebraicDichotomyAt_two_two : ¬ AlgebraicDichotomyAt 2 2 := by
  intro h
  have horb : IsOrbit ((2 : ℤ) : ℤ_[2]) ((2 : ℤ) : ℤ_[2]) (fun k => (k : ℤ_[2]))
      (fun _ => true) := by
    intro k
    simp only [if_true]
    push_cast
    ring
  have halg : IsAlgebraic ℤ (((0 : ℕ) : ℤ_[2])) := by
    rw [Nat.cast_zero]; exact isAlgebraic_zero
  rcases h _ _ horb halg with h1 | h1
  · exact h1 Nat.cast_injective
  · exact not_normal_of_eventually_periodic (fun _ => true) 0 1 one_pos (fun _ _ => rfl) h1

/-! ## The rational case at the units -/

/-- **The rational case at the units is a theorem.**  For `q = ±1` every orbit starting at a
rational 2-adic integer repeats.  This extends `CollatzFamily.not_injective_of_unit` from `ℤ` to
`ℚ ∩ ℤ₂`: with `D * o 0 = C` the numbers `D * o k` are integers bounded by `max |C| |D d|`.  So at
the units the dichotomy has content only at irrational algebraic points, where it is
`TwoAdicBorel`. -/
theorem not_injective_of_rational_unit (q d : ℤ) (hq : q = 1 ∨ q = -1) (o : ℕ → ℤ_[2])
    (b : ℕ → Bool) (horb : IsOrbit (q : ℤ_[2]) (d : ℤ_[2]) o b) (D C : ℤ) (hD : D ≠ 0)
    (h0 : (D : ℤ_[2]) * o 0 = C) : ¬ Injective o := by
  set M : ℤ := max |C| |D * d| with hM
  have hDd : |D * d| ≤ M := le_max_right _ _
  -- an integer that is twice a 2-adic integer is even
  have hhalf : ∀ (a : ℤ) (z : ℤ_[2]), (2 : ℤ_[2]) * z = a → ∃ a' : ℤ, a = 2 * a' ∧ z = a' := by
    intro a z hz
    have hlt : ‖(a : ℤ_[2])‖ < 1 := by
      rw [← hz, PadicInt.norm_lt_one_iff_dvd]
      exact ⟨z, by norm_num⟩
    rw [PadicInt.norm_int_lt_one_iff_dvd] at hlt
    obtain ⟨a', ha'⟩ := hlt
    refine ⟨a', by exact_mod_cast ha', ?_⟩
    have h2 : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2
    rw [hz, ha']; push_cast; ring
  have hint : ∀ k, ∃ a : ℤ, (D : ℤ_[2]) * o k = a ∧ |a| ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨C, h0, le_max_left _ _⟩
    | succ k ih =>
      obtain ⟨a, ha, hab⟩ := ih
      have hk := horb k
      cases hb : b k <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hk
      · obtain ⟨a', ha', hz⟩ := hhalf a ((D : ℤ_[2]) * o (k + 1)) (by rw [← ha]; linear_combination (D : ℤ_[2]) * hk)
        refine ⟨a', hz, ?_⟩
        have : |a| = 2 * |a'| := by rw [ha', abs_mul]; norm_num
        have := abs_nonneg a'
        omega
      · obtain ⟨a', ha', hz⟩ := hhalf (q * a + D * d) ((D : ℤ_[2]) * o (k + 1)) (by
          push_cast; rw [← ha]; linear_combination (D : ℤ_[2]) * hk)
        refine ⟨a', hz, ?_⟩
        have h1 : |q * a + D * d| ≤ |a| + |D * d| := by
          calc |q * a + D * d| ≤ |q * a| + |D * d| := abs_add_le _ _
            _ = |a| + |D * d| := by rcases hq with rfl | rfl <;> simp
        have h2 : |q * a + D * d| = 2 * |a'| := by rw [ha', abs_mul]; norm_num
        have := abs_nonneg a'
        omega
  choose a ha hab using hint
  intro hinj
  have hDz : (D : ℤ_[2]) ≠ 0 := by exact_mod_cast hD
  have hfin : (Set.range a).Finite :=
    (Set.finite_Icc (-M) M).subset (by rintro _ ⟨k, rfl⟩; exact abs_le.mp (hab k))
  have hainj : Injective a := by
    intro i j hij
    apply hinj
    apply mul_left_cancel₀ hDz
    rw [ha i, ha j, hij]
  exact Set.infinite_range_of_injective hainj hfin

end NormalNumbers.ConjugateDrift.CollatzUnits
