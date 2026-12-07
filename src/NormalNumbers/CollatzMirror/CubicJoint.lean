/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.VeryDeepSplit

/-!
# The joint value–slope digit filter (lane G, lap 34)

The cubic stratum `Cubic7` (`3^7 ∣ c_1`, `3^7 ∣ c_2`, `v_3(c_3) = 6`, only for `v_3(e) = 1`) has an
inflection point `t` in the disk, and at `t` the local form is `V + W x + 3^6 u x³ + ⋯`.  A root
cluster of three roots at scale `3^{-δ}` needs `v_3(W) ≥ 7 + 2δ` and `v_3(V) ≥ 6 + 3δ`, while it
contributes `3^{2δ}`: the value stream alone (parity weight `5/9` per digit) is too weak, but the
value and the slope streams **together** are strong enough.

This file proves the two probabilistic ingredients:

* `deriv_pairPolyS_snoc_dvd` (**fresh slope digit**): one more letter pair `(a, b)` changes the
  derivative of the disk polynomial, at every point, by
  `−3^{k+3}(A'(−1)^{A'} − E'(−1)^{B'})` modulo `3^{k+4}`, where `A' = A + a + 1`, `B' = B + b + 1`
  are the new letter sums and `E' = 2e + B'`.  (The value changes by `3^{k+1}((−1)^{A'} − (−1)^{B'})`
  modulo `3^{k+2}`: `pairPolyS_snoc_dvd`.)
* `pairParityQ_le` (**joint weight**): for any targets `g₀, g₁` the fresh letters hit both digits
  with weight at most `65/189 ≈ 0.344` (against `5/9` for the value digit alone).  The pair
  `((−1)^{A'}, A'(−1)^{A'}) mod 3` determines `A' mod 6`, so the good cells form a partial matching
  between the classes of `a` and of `b` mod 6; the weight is at most `Σ_c p_c² = 1365/3969` with
  `p_c = 2^{5−c}/63` the law of `a mod 6`.  The finite check `qEv_cells` is by `decide +kernel`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

/-! ### The fresh letter pair -/

/-- **One more letter pair, exactly.** -/
theorem pairPolyS_snoc_eq (e : ℕ) {u u' : List ℕ} (hl : u.length = u'.length) (a b : ℕ) :
    pairPolyS e (u ++ [a]) (u' ++ [b]) = pairPolyS e u u' + C ((3 : ℤ) ^ (u.length + 1)) *
      ((2 + 9 * X) ^ (letterSum u + (a + 1)) -
        (2 + 9 * X) ^ (2 * e + (letterSum u' + (b + 1)))) := by
  unfold pairPolyS wordPolyS
  rw [wordVal_append, wordVal_append, ← hl]
  simp only [wordVal, mul_one, C_pow, show (C (3 : ℤ)) = 3 from rfl]
  ring

theorem eval_deriv_base_pow (j : ℕ) (s : ℤ) :
    (derivative ((2 + 9 * X : ℤ[X]) ^ (j + 1))).eval s = 9 * ((j : ℤ) + 1) * (2 + 9 * s) ^ j := by
  rw [derivative_pow_succ]
  simp
  ring_nf

/-- **Fresh slope digit.**  At every point of the disk the derivative of the disk polynomial changes,
modulo `3^{k+4}`, by `−3^{k+3}(A'(−1)^{A'} − E'(−1)^{B'})` (`A' = A + a + 1`, `B' = B + b + 1`,
`E' = 2e + B'`). -/
theorem deriv_pairPolyS_snoc_dvd (e : ℕ) {u u' : List ℕ} (hl : u.length = u'.length) (a b : ℕ)
    (s : ℤ) :
    (3 : ℤ) ^ (u.length + 4) ∣ (pairPolyS e (u ++ [a]) (u' ++ [b])).derivative.eval s -
      (pairPolyS e u u').derivative.eval s + 3 ^ (u.length + 3) *
        (((letterSum u + (a + 1) : ℕ) : ℤ) * (-1) ^ (letterSum u + (a + 1)) -
          ((2 * e + (letterSum u' + (b + 1)) : ℕ) : ℤ) * (-1) ^ (letterSum u' + (b + 1))) := by
  rw [pairPolyS_snoc_eq e hl a b, derivative_add, derivative_C_mul, derivative_sub]
  have hA : letterSum u + (a + 1) = (letterSum u + a) + 1 := by omega
  have hE : 2 * e + (letterSum u' + (b + 1)) = (2 * e + (letterSum u' + b)) + 1 := by omega
  have hB : (-1 : ℤ) ^ (letterSum u' + (b + 1)) = -(-1) ^ (2 * e + (letterSum u' + b)) := by
    rw [pow_add (-1 : ℤ) (2 * e), pow_mul]
    norm_num
    rw [show letterSum u' + (b + 1) = (letterSum u' + b) + 1 by omega, pow_succ]
    ring
  rw [hB, hA, hE]
  set A := letterSum u + a
  set E := 2 * e + (letterSum u' + b)
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_deriv_base_pow]
  have hr : ∀ m : ℕ, (3 : ℤ) ∣ (2 + 9 * s) ^ m - (-1) ^ m := fun m =>
    dvd_trans ⟨1 + 3 * s, by ring⟩ (sub_dvd_pow_sub_pow (2 + 9 * s) (-1) m)
  obtain ⟨x, hx⟩ := hr A
  obtain ⟨y, hy⟩ := hr E
  refine ⟨((A : ℤ) + 1) * x - ((E : ℤ) + 1) * y, ?_⟩
  push_cast
  rw [pow_succ (-1 : ℤ) A]
  linear_combination (3 : ℤ) ^ (u.length + 3) * ((A : ℤ) + 1) * hx -
    (3 : ℤ) ^ (u.length + 3) * ((E : ℤ) + 1) * hy

/-! ### The joint weight -/

/-- **Period-6 evaluation** of a half-geometric sum. -/
theorem tsum_half_ite_six (I : ℕ → Prop) [DecidablePred I] (hper : ∀ a, I (a + 6) ↔ I a) :
    ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0) =
      64 / 63 * ∑ c ∈ range 6, (1 / 2 : ℝ) ^ (c + 1) * (if I c then 1 else 0) := by
  have hs := summable_half_ite I
  have h := hs.sum_add_tsum_nat_add 6
  have hshift : ∀ a, (1 / 2 : ℝ) ^ (a + 6 + 1) * (if I (a + 6) then 1 else 0) =
      1 / 64 * ((1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) := by
    intro a
    have hc : (if I (a + 6) then (1 : ℝ) else 0) = if I a then 1 else 0 := by
      by_cases h : I a
      · rw [if_pos ((hper a).2 h), if_pos h]
      · rw [if_neg (mt (hper a).1 h), if_neg h]
    rw [hc, show a + 6 + 1 = (a + 1) + 6 by ring, pow_add]
    norm_num
    ring_nf
  rw [tsum_congr hshift, tsum_mul_left] at h
  linarith

/-- The joint digit event in `ZMod 3`: the value digit `x + (−1)^m − (−1)^{m'}` and the slope digit
`y + m(−1)^m − m'(−1)^{m'}` both vanish. -/
def QEv (x y : ZMod 3) (m m' : ℕ) : Prop :=
  x + (-1) ^ m - (-1) ^ m' = 0 ∧ y + (m : ZMod 3) * (-1) ^ m - (m' : ZMod 3) * (-1) ^ m' = 0

instance (x y : ZMod 3) (m m' : ℕ) : Decidable (QEv x y m m') := by unfold QEv; infer_instance

/-- **The finite check**: on the 36 cells of `(a mod 6, b mod 6)` with weights `2^{10−c−d}`, the
joint event carries at most `1365 = Σ_c 4^{5−c}`. -/
theorem qEv_cells : ∀ A B : Fin 6, ∀ x y : ZMod 3,
    (∑ c ∈ range 6, ∑ d ∈ range 6,
      if QEv x y (A.val + (c + 1)) (B.val + (d + 1)) then 2 ^ (10 - c - d) else 0) ≤ 1365 := by
  decide +kernel

theorem qEv_mod_six (x y : ZMod 3) (m m' : ℕ) :
    QEv x y m m' ↔ QEv x y (m % 6) (m' % 6) := by
  have h1 : ∀ k : ℕ, (-1 : ZMod 3) ^ k = (-1) ^ (k % 6) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul]
    norm_num
  have h2 : ∀ k : ℕ, (k : ZMod 3) = ((k % 6 : ℕ) : ZMod 3) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 6]
    push_cast
    rw [show (6 : ZMod 3) = 0 from rfl]
    ring
  unfold QEv
  rw [h1 m, h1 m', h2 m, h2 m']

theorem qEv_shift_six (x y : ZMod 3) (A B c d : ℕ) :
    QEv x y (A + (c + 1)) (B + (d + 1)) ↔ QEv x y (A % 6 + (c + 1)) (B % 6 + (d + 1)) := by
  rw [qEv_mod_six, qEv_mod_six x y (A % 6 + (c + 1))]
  have e1 : (A + (c + 1)) % 6 = (A % 6 + (c + 1)) % 6 := by omega
  have e2 : (B + (d + 1)) % 6 = (B % 6 + (d + 1)) % 6 := by omega
  rw [e1, e2]

/-- `3 ∣ z` in `ℤ` is `z = 0` in `ZMod 3`. -/
theorem three_dvd_iff_zmod (z : ℤ) : (3 : ℤ) ∣ z ↔ ((z : ZMod 3) = 0) := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num

/-- The joint event of the fresh letters, over the integers. -/
def JointEv (g₀ g₁ : ℤ) (A B a b : ℕ) : Prop :=
  (3 : ℤ) ∣ g₀ + (-1) ^ (A + (a + 1)) - (-1) ^ (B + (b + 1)) ∧
    (3 : ℤ) ∣ g₁ + ((A + (a + 1) : ℕ) : ℤ) * (-1) ^ (A + (a + 1)) -
      ((B + (b + 1) : ℕ) : ℤ) * (-1) ^ (B + (b + 1))

instance (g₀ g₁ : ℤ) (A B a b : ℕ) : Decidable (JointEv g₀ g₁ A B a b) := by
  unfold JointEv; infer_instance

theorem jointEv_iff (g₀ g₁ : ℤ) (A B a b : ℕ) :
    JointEv g₀ g₁ A B a b ↔ QEv (g₀ : ZMod 3) (g₁ : ZMod 3) (A + (a + 1)) (B + (b + 1)) := by
  unfold JointEv QEv
  rw [three_dvd_iff_zmod, three_dvd_iff_zmod]
  push_cast
  rfl

/-- **Joint weight.**  For any targets `g₀, g₁` and prefix letter sums `A, B`, the fresh letters
`(a, b)` make both the value digit `g₀ + (−1)^{A'} − (−1)^{B'}` and the slope digit
`g₁ + A'(−1)^{A'} − B'(−1)^{B'}` divisible by 3 with weight at most `65/189`. -/
@[blueprint (title := "Joint value-slope parity weight: fresh letters hit a prescribed value digit and slope digit mod 3 with weight at most 65/189")]
theorem pairParityQ_le (g₀ g₁ : ℤ) (A B : ℕ) :
    ∑' q : ℕ × ℕ, letG q * (if JointEv g₀ g₁ A B q.1 q.2 then (1 : ℝ) else 0) ≤ 65 / 189 := by
  classical
  set I : ℕ → ℕ → Prop := fun a b => JointEv g₀ g₁ A B a b with hI
  have hpa : ∀ a b, I (a + 6) b ↔ I a b := by
    intro a b; simp only [hI, jointEv_iff]
    rw [qEv_shift_six, qEv_shift_six (A := A)]
    have : (A + (a + 6 + 1)) % 6 = (A + (a + 1)) % 6 := by omega
    rw [qEv_mod_six, qEv_mod_six _ _ (A % 6 + (a + 1))]
    have e1 : (A % 6 + (a + 6 + 1)) % 6 = (A % 6 + (a + 1)) % 6 := by omega
    rw [e1]
  have hpb : ∀ a b, I a (b + 6) ↔ I a b := by
    intro a b; simp only [hI, jointEv_iff]
    rw [qEv_mod_six, qEv_mod_six _ _ (A + (a + 1))]
    have e1 : (B + (b + 6 + 1)) % 6 = (B + (b + 1)) % 6 := by omega
    rw [e1]
  set f : ℕ × ℕ → ℝ := fun q => (1 / 2 : ℝ) ^ (q.1 + 1) *
    ((1 / 2 : ℝ) ^ (q.2 + 1) * (if I q.1 q.2 then 1 else 0)) with hf
  have hfe : ∀ q : ℕ × ℕ, letG q * (if JointEv g₀ g₁ A B q.1 q.2 then (1 : ℝ) else 0) = f q := by
    intro q; simp only [hf, hI, letG]; ring
  rw [tsum_congr hfe]
  have hfs : Summable f := by
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) summable_letG
    · simp only [hf]; split_ifs <;> positivity
    · simp only [hf, letG]; split_ifs <;> simp
  have hinner : ∀ a, ∑' b, f (a, b) = (1 / 2 : ℝ) ^ (a + 1) *
      (64 / 63 * ∑ d ∈ range 6, (1 / 2 : ℝ) ^ (d + 1) * (if I a d then 1 else 0)) := by
    intro a
    simp only [hf]
    rw [tsum_mul_left, tsum_half_ite_six (I a) (fun b => hpb a b)]
  rw [hfs.tsum_prod' (fun a => hfs.prod_factor a), tsum_congr hinner]
  have hsplit : ∀ a : ℕ, (1 / 2 : ℝ) ^ (a + 1) *
      (64 / 63 * ∑ d ∈ range 6, (1 / 2 : ℝ) ^ (d + 1) * (if I a d then 1 else 0)) =
      64 / 63 * ∑ d ∈ range 6, (1 / 2 : ℝ) ^ (d + 1) *
        ((1 / 2 : ℝ) ^ (a + 1) * (if I a d then 1 else 0)) := by
    intro a; rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun d _ => by ring
  rw [tsum_congr hsplit, tsum_mul_left, Summable.tsum_finsetSum (fun d _ =>
    ((summable_half_ite (fun a => I a d)).mul_left _))]
  have hout : ∀ d ∈ range 6, ∑' a : ℕ, (1 / 2 : ℝ) ^ (d + 1) *
      ((1 / 2 : ℝ) ^ (a + 1) * (if I a d then 1 else 0)) =
      (1 / 2 : ℝ) ^ (d + 1) * (64 / 63 * ∑ c ∈ range 6, (1 / 2 : ℝ) ^ (c + 1) *
        (if I c d then 1 else 0)) := by
    intro d _
    rw [tsum_mul_left, tsum_half_ite_six (fun a => I a d) (fun a => hpa a d)]
  rw [sum_congr rfl hout]
  -- the finite sum
  have hcell : ∀ c ∈ range 6, ∀ d ∈ range 6, (1 / 2 : ℝ) ^ (d + 1) * ((1 / 2 : ℝ) ^ (c + 1) *
      (if I c d then 1 else 0)) =
      (((if QEv (g₀ : ZMod 3) (g₁ : ZMod 3) (A % 6 + (c + 1)) (B % 6 + (d + 1))
        then 2 ^ (10 - c - d) else 0 : ℕ) : ℝ)) / 4096 := by
    intro c hc d hd
    have hiff : I c d ↔ QEv (g₀ : ZMod 3) (g₁ : ZMod 3) (A % 6 + (c + 1)) (B % 6 + (d + 1)) := by
      simp only [hI]; rw [jointEv_iff, qEv_shift_six]
    rw [mem_range] at hc hd
    by_cases h : I c d
    · rw [if_pos h, if_pos (hiff.1 h)]
      interval_cases c <;> interval_cases d <;> norm_num
    · rw [if_neg h, if_neg (mt hiff.2 h)]; simp
  have hS : ∑ d ∈ range 6, (1 / 2 : ℝ) ^ (d + 1) * (64 / 63 * ∑ c ∈ range 6,
      (1 / 2 : ℝ) ^ (c + 1) * (if I c d then 1 else 0)) =
      64 / 63 * ((∑ c ∈ range 6, ∑ d ∈ range 6,
        (if QEv (g₀ : ZMod 3) (g₁ : ZMod 3) (A % 6 + (c + 1)) (B % 6 + (d + 1))
          then 2 ^ (10 - c - d) else 0 : ℕ) : ℝ) / 4096) := by
    have hL : ∑ d ∈ range 6, (1 / 2 : ℝ) ^ (d + 1) * (64 / 63 * ∑ c ∈ range 6,
        (1 / 2 : ℝ) ^ (c + 1) * (if I c d then 1 else 0)) =
        ∑ d ∈ range 6, ∑ c ∈ range 6, 64 / 63 * ((1 / 2 : ℝ) ^ (d + 1) *
          ((1 / 2 : ℝ) ^ (c + 1) * (if I c d then 1 else 0))) := by
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun c _ => by ring
    rw [hL, sum_comm, sum_div, mul_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [sum_div, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [hcell c hc d hd]
  rw [hS]
  have hfin := qEv_cells ⟨A % 6, Nat.mod_lt _ (by norm_num)⟩ ⟨B % 6, Nat.mod_lt _ (by norm_num)⟩
    (g₀ : ZMod 3) (g₁ : ZMod 3)
  simp only at hfin
  have hR : ((∑ c ∈ range 6, ∑ d ∈ range 6,
      (if QEv (g₀ : ZMod 3) (g₁ : ZMod 3) (A % 6 + (c + 1)) (B % 6 + (d + 1))
        then 2 ^ (10 - c - d) else 0 : ℕ) : ℝ)) ≤ 1365 := by exact_mod_cast hfin
  have h0 : (0 : ℝ) ≤ ((∑ c ∈ range 6, ∑ d ∈ range 6,
      (if QEv (g₀ : ZMod 3) (g₁ : ZMod 3) (A % 6 + (c + 1)) (B % 6 + (d + 1))
        then 2 ^ (10 - c - d) else 0 : ℕ) : ℝ)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

end NormalNumbers.CollatzMirror.Sibling
