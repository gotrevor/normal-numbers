/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairSqrtCount

/-!
# Every irrational quadratic of height `≤ 8` has `11` by `34`, of height `≤ 16` by `41`, sharply

Read `../../../MAZE.md` (row "Universal quadratic first-hit (tail height)").

**POSITIVE, kernel-checked, sharp.**  If `a ≠ 0` and `|a|, |b|, |c| ≤ 8`, every irrational real
root `x` of `a x² + b x + c` (anywhere on the line; the digits are those of `fract x`) has `11`
starting at some `n ≤ 34` (`height_eight`); the plus root of `5 x² + 8 x - 3`,
`(√124 - 8) / 10 ∈ (0, 1)`, has its first `11` at exactly `34` (`height_eight_sharp`).  At height
`≤ 16` the bound is `41` (`height_sixteen`), attained by the plus root of `10 x² + 16 x - 5`,
`(√456 - 16) / 20` (`height_sixteen_sharp`).

**Certificate.**  For `x = (-b ± √D) / (2a)`, `a > 0`, `D = b² - 4ac`, and `s = ⌊√(D 4^k)⌋`,
`⌊2^k x⌋` is `(-b 2^k + s) div 2a` (plus) or `(-b 2^k - s - 1) div 2a` (minus, `√(D 4^k)` being
irrational): `floor_plus`, `floor_minus`.  An `11` starts at `n` iff `⌊2^(n+2) x⌋ ≡ 3 mod 4`
(`occurs_iff_floor`).  `check H B` runs over all `H (2H+1)²` triples with `0 < a ≤ H`,
recomputes `s` by integer Newton steps and *validates* `s² ≤ D 4^k < (s+1)²` at every use, so
the iteration itself needs no proof (`Nat.sqrt` is irreducible well-founded recursion, stuck in
the kernel).  `check_eight`, `check_sixteen` are closed by `decide +kernel` (kernel GMP
arithmetic, about 5 s and 1 min; no `native_decide`).  Negative `a` is the same root set.

Scope: two finite heights, each a uniform bound across thousands of roots at once, not a
named-root computation and not evidence for any growth law of the first-hit function
(`QuadTail.FirstHitBound`).  `experiments/quad_height/table.py` reproduces the table
(`H = 32`: max `50`, numerical only).
-/

namespace NormalNumbers.SqrtTwoRoutes.QuadHeight

open NormalNumbers TriplePin PairSqrtCount MenuCoverEleven

/-! ## Reading an `11` from one floor -/

/-- **An `11` starts at `n` iff `⌊2^(n+2) x⌋ ≡ 3 (mod 4)`.** -/
theorem occurs_iff_floor (x : ℝ) (n : ℕ) :
    OccursAt 2 x [1, 1] n ↔ ⌊(2 : ℝ) ^ (n + 2) * x⌋ % 4 = 3 := by
  set f := Int.fract ((2 : ℝ) ^ n * x) with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have hsplit : ⌊(2 : ℝ) ^ (n + 2) * x⌋ = 4 * ⌊(2 : ℝ) ^ n * x⌋ + ⌊4 * f⌋ := by
    have : (2 : ℝ) ^ (n + 2) * x = ((4 * ⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ) + 4 * f := by
      rw [hf, Int.fract]; push_cast; ring
    rw [this, Int.floor_intCast_add]
  have hr0 : 0 ≤ ⌊4 * f⌋ := Int.floor_nonneg.mpr (by linarith)
  have hr4 : ⌊4 * f⌋ < 4 := by rw [Int.floor_lt]; push_cast; linarith
  have hmod : ⌊(2 : ℝ) ^ (n + 2) * x⌋ % 4 = 3 ↔ ⌊4 * f⌋ = 3 := by rw [hsplit]; omega
  have h3 : ⌊4 * f⌋ = 3 ↔ 3 / 4 ≤ f := by
    rw [Int.floor_eq_iff]; push_cast
    constructor
    · rintro ⟨h, -⟩; linarith
    · intro h; constructor <;> linarith
  rw [hmod, h3, occursAt_pair_iff]
  constructor
  · rintro ⟨e0, e1⟩
    have d0 := dg_eq_floor x n
    have d1 := dg_eq_floor x (n + 1)
    rw [e0, ← hf] at d0
    have hge : (1 : ℝ) / 2 ≤ f := by
      have := Int.floor_le (2 * f); rw [← d0] at this; push_cast at this; linarith
    have hfl : ⌊2 * f⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : Int.fract ((2 : ℝ) ^ (n + 1) * x) = 2 * f - 1 := by
      rw [show (2 : ℝ) ^ (n + 1) * x = 2 * (2 ^ n * x) by ring, ← fract_two_mul_fract, ← hf,
        Int.fract, hfl]; push_cast; ring
    rw [e1, hfr] at d1
    have := Int.floor_le (2 * (2 * f - 1)); rw [← d1] at this; push_cast at this; linarith
  · exact pair_of_ge x n

/-! ## The integer reader -/

/-- Newton iteration for the integer square root (fuel-bounded; never trusted, see `valid`). -/
def newton : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, n, g => if (g + n / g) / 2 < g then newton f n ((g + n / g) / 2) else g

/-- Candidate for `⌊√(D 4^k)⌋`, started at `(⌊D/2⌋ + 1) 2^k ≥ √D 2^k`. -/
def isq (D : ℤ) (k : ℕ) : ℕ := newton 64 (D * 4 ^ k).toNat ((D.toNat / 2 + 1) * 2 ^ k)

/-- The candidate really is `⌊√(D 4^k)⌋`. -/
def valid (D : ℤ) (k : ℕ) : Bool :=
  (isq D k : ℤ) * isq D k ≤ D * 4 ^ k && D * 4 ^ k < ((isq D k : ℤ) + 1) * ((isq D k : ℤ) + 1)

/-- `⌊2^k x⌋` at the plus root. -/
def codeP (a b D : ℤ) (k : ℕ) : ℤ := (-b * 2 ^ k + isq D k) / (2 * a)

/-- `⌊2^k x⌋` at the minus root. -/
def codeM (a b D : ℤ) (k : ℕ) : ℤ := (-b * 2 ^ k - isq D k - 1) / (2 * a)

theorem floor_sqrt_eq (D : ℤ) (k : ℕ) (hv : valid D k = true) :
    ⌊Real.sqrt ((D : ℝ) * 4 ^ k)⌋ = isq D k ∧
      (isq D k : ℝ) ≤ Real.sqrt ((D : ℝ) * 4 ^ k) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨h1, h2⟩ := hv
  set s := isq D k
  have h1' : (s : ℝ) * s ≤ (D : ℝ) * 4 ^ k := by exact_mod_cast h1
  have h2' : (D : ℝ) * 4 ^ k < ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast h2
  have hle : (s : ℝ) ≤ Real.sqrt ((D : ℝ) * 4 ^ k) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  refine ⟨?_, hle⟩
  rw [Int.floor_eq_iff]
  refine ⟨by exact_mod_cast hle, ?_⟩
  push_cast
  rw [Real.sqrt_lt' (by positivity)]
  nlinarith

theorem sqrt_four_pow (D : ℝ) (k : ℕ) : Real.sqrt (D * 4 ^ k) = 2 ^ k * Real.sqrt D := by
  rw [Real.sqrt_mul' _ (by positivity), show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num, Real.sqrt_sq (by positivity), mul_comm]

/-- **Reader, plus root.** -/
theorem floor_plus (a b D : ℤ) (ha : 0 < a) (x : ℝ) (h : 2 * a * x + b = Real.sqrt D) (k : ℕ)
    (hv : valid D k = true) : ⌊(2 : ℝ) ^ k * x⌋ = codeP a b D k := by
  obtain ⟨hs, -⟩ := floor_sqrt_eq D k hv
  have ha' : (0 : ℝ) < 2 * a := by exact_mod_cast (by omega : (0 : ℤ) < 2 * a)
  have e : (2 : ℝ) ^ k * x
      = (((-b * 2 ^ k : ℤ) : ℝ) + Real.sqrt ((D : ℝ) * 4 ^ k)) / ((2 * a : ℤ) : ℝ) := by
    rw [sqrt_four_pow, ← h]; push_cast; field_simp; ring
  rw [e, Int.floor_div_cast_of_nonneg (by omega), Int.floor_intCast_add, hs, codeP]

/-- **Reader, minus root** (`√(D 4^k)` is irrational because `x` is). -/
theorem floor_minus (a b D : ℤ) (ha : 0 < a) (x : ℝ) (hx : Irrational x)
    (h : 2 * a * x + b = -Real.sqrt D) (k : ℕ)
    (hv : valid D k = true) : ⌊(2 : ℝ) ^ k * x⌋ = codeM a b D k := by
  obtain ⟨hs, hle⟩ := floor_sqrt_eq D k hv
  set t := Real.sqrt ((D : ℝ) * 4 ^ k) with ht
  have ha' : (0 : ℝ) < 2 * a := by exact_mod_cast (by omega : (0 : ℤ) < 2 * a)
  have htx : t = -(2 * a * 2 ^ k * x + b * 2 ^ k) := by
    rw [ht, sqrt_four_pow, ← neg_eq_iff_eq_neg.mpr h]; ring
  have hne : t ≠ isq D k := by
    intro he
    apply hx
    refine ⟨((-(isq D k : ℤ) - b * 2 ^ k : ℤ) : ℚ) / ((2 * a * 2 ^ k : ℤ) : ℚ), ?_⟩
    have hT : (0 : ℝ) < 2 * a * 2 ^ k := by positivity
    push_cast
    field_simp
    linarith
  have hlt : (isq D k : ℝ) < t := lt_of_le_of_ne hle (Ne.symm hne)
  have hup : t < (isq D k : ℝ) + 1 := by
    have := Int.lt_floor_add_one t; rw [hs] at this; exact_mod_cast this
  have e : (2 : ℝ) ^ k * x = (((-b * 2 ^ k : ℤ) : ℝ) - t) / ((2 * a : ℤ) : ℝ) := by
    rw [htx]; push_cast; field_simp; ring
  have hfl : ⌊((-b * 2 ^ k : ℤ) : ℝ) - t⌋ = -b * 2 ^ k - isq D k - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [e, Int.floor_div_cast_of_nonneg (by omega), hfl, codeM]

/-! ## The certificate -/

def hitP (a b D : ℤ) (B : ℕ) : Bool :=
  (List.range (B + 1)).any fun n => valid D (n + 2) && codeP a b D (n + 2) % 4 == 3

def hitM (a b D : ℤ) (B : ℕ) : Bool :=
  (List.range (B + 1)).any fun n => valid D (n + 2) && codeM a b D (n + 2) % 4 == 3

/-- One triple `a > 0`: no real root, a rational root, or both roots hit `11` by `B`. -/
def entry (B : ℕ) (a b c : ℤ) : Bool :=
  decide (b * b - 4 * a * c ≤ 0) ||
    (valid (b * b - 4 * a * c) 0 &&
      ((isq (b * b - 4 * a * c) 0 : ℤ) * isq (b * b - 4 * a * c) 0 == b * b - 4 * a * c ||
        (hitP a b (b * b - 4 * a * c) B && hitM a b (b * b - 4 * a * c) B)))

def coefs (H : ℕ) : List ℤ := (List.range (2 * H + 1)).map fun i : ℕ => (i : ℤ) - H

def leads (H : ℕ) : List ℤ := (List.range H).map fun i : ℕ => (i : ℤ) + 1

def check (H B : ℕ) : Bool :=
  (leads H).all fun a => (coefs H).all fun b => (coefs H).all fun c => entry B a b c

theorem check_eight : check 8 34 = true := by decide +kernel

theorem check_sixteen : check 16 41 = true := by decide +kernel

theorem mem_coefs (H : ℕ) (b : ℤ) (hb : |b| ≤ H) : b ∈ coefs H := by
  rw [abs_le] at hb
  simp only [coefs, List.mem_map, List.mem_range]
  exact ⟨(b + H).toNat, by omega, by omega⟩

theorem mem_leads (H : ℕ) (a : ℤ) (h0 : 0 < a) (h8 : a ≤ H) : a ∈ leads H := by
  simp only [leads, List.mem_map, List.mem_range]; exact ⟨(a - 1).toNat, by omega, by omega⟩

/-! ## Soundness -/

/-- A real root of `a x² + b x + c` satisfies `(2 a x + b)² = D`. -/
theorem sq_eq_disc (a b c : ℤ) (x : ℝ) (h : a * x ^ 2 + b * x + c = 0) :
    (2 * a * x + b) ^ 2 = ((b * b - 4 * a * c : ℤ) : ℝ) := by
  push_cast; linear_combination (4 * (a : ℝ)) * h

theorem not_rat (a b : ℤ) (ha : 0 < a) (x : ℝ) (hx : Irrational x) (q : ℤ)
    (h : 2 * a * x + b = q) : False := by
  apply hx
  refine ⟨((q - b : ℤ) : ℚ) / ((2 * a : ℤ) : ℚ), ?_⟩
  have ha' : (0 : ℝ) < 2 * a := by exact_mod_cast (by omega : (0 : ℤ) < 2 * a)
  push_cast
  field_simp
  linarith

theorem height_pos {H B : ℕ} (hch : check H B = true) (a b c : ℤ) (ha0 : 0 < a) (ha : a ≤ H)
    (hb : |b| ≤ H) (hc : |c| ≤ H) (x : ℝ) (hx : Irrational x) (h : a * x ^ 2 + b * x + c = 0) :
    ∃ n, n ≤ B ∧ OccursAt 2 x [1, 1] n := by
  have he : entry B a b c = true := by
    simp only [check, List.all_eq_true] at hch
    exact hch a (mem_leads H a ha0 ha) b (mem_coefs H b hb) c (mem_coefs H c hc)
  set D := b * b - 4 * a * c with hD
  have hsq := sq_eq_disc a b c x h
  rw [← hD] at hsq
  have hD0 : (0 : ℝ) ≤ D := by rw [← hsq]; positivity
  have habs : |2 * a * x + b| = Real.sqrt D := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
  simp only [entry, ← hD, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    hitP, hitM, List.any_eq_true, List.mem_range] at he
  rcases he with hle | ⟨hv0, hsq0 | ⟨⟨n, hn, hvn, hcn⟩, ⟨m, hm, hvm, hcm⟩⟩⟩
  · -- `D = 0`: the root is rational
    have : (D : ℝ) = 0 := le_antisymm (by exact_mod_cast hle) hD0
    have h0 : 2 * a * x + b = ((0 : ℤ) : ℝ) := by
      have := hsq; rw [‹(D : ℝ) = 0›] at this; push_cast; exact pow_eq_zero_iff (n := 2)
        (by norm_num) |>.mp this
    exact (not_rat a b ha0 x hx 0 h0).elim
  · -- `D` a perfect square: the root is rational
    obtain ⟨hs, -⟩ := floor_sqrt_eq D 0 hv0
    have hsD : Real.sqrt D = isq D 0 := by
      have : ((isq D 0 : ℤ) : ℝ) * (isq D 0 : ℤ) = D := by exact_mod_cast hsq0
      rw [← this, Real.sqrt_mul_self (by positivity)]; push_cast; ring
    rcases abs_eq (by positivity : (0 : ℝ) ≤ (isq D 0 : ℝ)) |>.mp (habs.trans hsD) with e | e
    · exact (not_rat a b ha0 x hx (isq D 0) (by rw [e]; push_cast; ring)).elim
    · exact (not_rat a b ha0 x hx (-(isq D 0 : ℤ)) (by rw [e]; push_cast; ring)).elim
  · rcases abs_eq (Real.sqrt_nonneg _) |>.mp habs with e | e
    · refine ⟨n, by omega, (occurs_iff_floor x n).2 ?_⟩
      rw [floor_plus a b D ha0 x e _ hvn]; exact hcn
    · refine ⟨m, by omega, (occurs_iff_floor x m).2 ?_⟩
      rw [floor_minus a b D ha0 x hx e _ hvm]; exact hcm

/-- A passing `check H B` bounds the first `11` of every irrational quadratic of height `≤ H`. -/
theorem height_of_check {H B : ℕ} (hch : check H B = true) (a b c : ℤ) (ha0 : a ≠ 0)
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H)
    (x : ℝ) (hx : Irrational x) (h : a * x ^ 2 + b * x + c = 0) :
    ∃ n, n ≤ B ∧ OccursAt 2 x [1, 1] n := by
  rw [abs_le] at ha
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · refine height_pos hch (-a) (-b) (-c) (by omega) (by omega) (by rwa [abs_neg])
      (by rwa [abs_neg]) x hx ?_
    push_cast; linear_combination -h
  · exact height_pos hch a b c hpos (by omega) hb hc x hx h

/-- **POSITIVE (kernel).**  Every irrational root of an integer quadratic of height `≤ 8` has
`11` starting at some `n ≤ 34`. -/
theorem height_eight (a b c : ℤ) (ha0 : a ≠ 0) (ha : |a| ≤ 8) (hb : |b| ≤ 8) (hc : |c| ≤ 8)
    (x : ℝ) (hx : Irrational x) (h : a * x ^ 2 + b * x + c = 0) :
    ∃ n, n ≤ 34 ∧ OccursAt 2 x [1, 1] n :=
  height_of_check check_eight a b c ha0 (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) x hx h

/-- **POSITIVE (kernel).**  Every irrational root of an integer quadratic of height `≤ 16` has
`11` starting at some `n ≤ 41`. -/
theorem height_sixteen (a b c : ℤ) (ha0 : a ≠ 0) (ha : |a| ≤ 16) (hb : |b| ≤ 16)
    (hc : |c| ≤ 16) (x : ℝ) (hx : Irrational x) (h : a * x ^ 2 + b * x + c = 0) :
    ∃ n, n ≤ 41 ∧ OccursAt 2 x [1, 1] n :=
  height_of_check check_sixteen a b c ha0 (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) x hx h

/-! ## Sharpness -/

/-- Plus-root data: no `11` before `B`, one at `B`. -/
def witness (a b D : ℤ) (B : ℕ) : Bool :=
  (List.range B).all (fun n => valid D (n + 2) && codeP a b D (n + 2) % 4 != 3) &&
    valid D (B + 2) && codeP a b D (B + 2) % 4 == 3

theorem first_of_witness (a b D : ℤ) (ha : 0 < a) (B : ℕ) (hw : witness a b D B = true)
    (x : ℝ) (e : 2 * a * x + b = Real.sqrt D) :
    (∀ n < B, ¬ OccursAt 2 x [1, 1] n) ∧ OccursAt 2 x [1, 1] B := by
  simp only [witness, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq,
    beq_iff_eq] at hw
  obtain ⟨⟨hall, hvB⟩, hcB⟩ := hw
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨hv, hc⟩ := hall n hn
    rw [occurs_iff_floor, floor_plus a b D ha x e _ hv]
    exact hc
  · rw [occurs_iff_floor, floor_plus a b D ha x e _ hvB]
    exact hcB

theorem witness_eight : witness 5 8 124 34 = true := by decide +kernel

theorem witness_sixteen : witness 10 16 456 41 = true := by decide +kernel

theorem not_isSquare_of_between (D r : ℕ) (h1 : r * r < D) (h2 : D < (r + 1) * (r + 1)) :
    ¬ IsSquare D := by
  rintro ⟨t, rfl⟩
  rcases lt_or_ge t (r + 1) with h | h
  · have : t ≤ r := by omega
    have := Nat.mul_le_mul this this; omega
  · have := Nat.mul_le_mul h h; omega

/-- The plus root `(√D - b) / (2a)` is irrational when `D` is not a square. -/
theorem plus_root_irrational (a b : ℤ) (ha : a ≠ 0) (D : ℕ) (hD : ¬ IsSquare D) :
    Irrational ((Real.sqrt D - b) / (2 * a)) := by
  have h := irrational_sqrt_natCast_iff.2 hD
  rintro ⟨q, hq⟩
  apply h
  refine ⟨2 * a * q + b, ?_⟩
  have ha' : (2 * a : ℝ) ≠ 0 := by exact_mod_cast (by omega : (2 * a : ℤ) ≠ 0)
  push_cast; rw [hq]; field_simp; ring

/-- **Sharpness at height 8.**  `x = (√124 - 8) / 10 ∈ (0, 1)`, a root of `5 x² + 8 x - 3`, has
its first `11` at position `34`. -/
theorem height_eight_sharp :
    ∃ x : ℝ, Irrational x ∧ 5 * x ^ 2 + 8 * x - 3 = 0 ∧ 0 < x ∧ x < 1 ∧
      (∀ n < 34, ¬ OccursAt 2 x [1, 1] n) ∧ OccursAt 2 x [1, 1] 34 := by
  have hx := plus_root_irrational 5 8 (by norm_num) 124
    (not_isSquare_of_between 124 11 (by norm_num) (by norm_num))
  set x : ℝ := (Real.sqrt ((124 : ℕ) : ℝ) - ((8 : ℤ) : ℝ)) / (2 * ((5 : ℤ) : ℝ)) with hxd
  have e : 2 * ((5 : ℤ) : ℝ) * x + ((8 : ℤ) : ℝ) = Real.sqrt ((124 : ℤ) : ℝ) := by
    rw [hxd]; push_cast; ring
  have hs : Real.sqrt 124 ^ 2 = 124 := Real.sq_sqrt (by norm_num)
  have hlo : 8 < Real.sqrt 124 := by
    rw [show (8 : ℝ) = Real.sqrt (8 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 124 < 18 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨h1, h2⟩ := first_of_witness 5 8 124 (by norm_num) 34 witness_eight x e
  refine ⟨x, hx, ?_, ?_, ?_, h1, h2⟩ <;> rw [hxd] <;> push_cast
  · nlinarith
  · linarith
  · linarith

/-- **Sharpness at height 16.**  `x = (√456 - 16) / 20 ∈ (0, 1)`, a root of `10 x² + 16 x - 5`,
has its first `11` at position `41`. -/
theorem height_sixteen_sharp :
    ∃ x : ℝ, Irrational x ∧ 10 * x ^ 2 + 16 * x - 5 = 0 ∧ 0 < x ∧ x < 1 ∧
      (∀ n < 41, ¬ OccursAt 2 x [1, 1] n) ∧ OccursAt 2 x [1, 1] 41 := by
  have hx := plus_root_irrational 10 16 (by norm_num) 456
    (not_isSquare_of_between 456 21 (by norm_num) (by norm_num))
  set x : ℝ := (Real.sqrt ((456 : ℕ) : ℝ) - ((16 : ℤ) : ℝ)) / (2 * ((10 : ℤ) : ℝ)) with hxd
  have e : 2 * ((10 : ℤ) : ℝ) * x + ((16 : ℤ) : ℝ) = Real.sqrt ((456 : ℤ) : ℝ) := by
    rw [hxd]; push_cast; ring
  have hs : Real.sqrt 456 ^ 2 = 456 := Real.sq_sqrt (by norm_num)
  have hlo : 16 < Real.sqrt 456 := by
    rw [show (16 : ℝ) = Real.sqrt (16 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 456 < 36 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨h1, h2⟩ := first_of_witness 10 16 456 (by norm_num) 41 witness_sixteen x e
  refine ⟨x, hx, ?_, ?_, ?_, h1, h2⟩ <;> rw [hxd] <;> push_cast
  · nlinarith
  · linarith
  · linarith

end NormalNumbers.SqrtTwoRoutes.QuadHeight
