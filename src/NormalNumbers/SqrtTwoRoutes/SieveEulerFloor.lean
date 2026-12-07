/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SieveBridge
import Mathlib.Data.Nat.Squarefree

/-!
# An elementary Euler-product floor for the truncated sieve

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

For a finite set `P` of primes `p ≤ 2^a`, `a ≥ 1`: one dyadic squarefree sum (`bin_sum`,
`bin_bounds`, `weighted`: the products `n = Π T` are distinct by unique factorization, and in the
bin `2^k ≤ n < 2^(k+1)` one has `#T ≥ ⌊k/a⌋`) gives both `Π (1 - 1/p) ≥ (2a)^-4`
(`euler_floor`, via `(1 - 1/p)(1 + 1/(2p))^4 ≥ 1`) and `Π (1 + 2/p) ≤ (2a)^4` (`tail_product`).
`truncated_main` and `divisor_count` then give `survivors`: with `2a ≤ 2^b` and Bonferroni order
`t = 8b + 1`, discrepancies `|A_T - A_∅/Π T| ≤ ε` for `#T ≤ t` leave surviving weight at least
`A_∅/(2 (2a)^4) - ε 2^(a t)`.

**POSITIVE (kernel), elementary.**  No Mertens, no Chebyshev.  Only divisors `≤ 2^(a t)` enter.
-/

namespace NormalNumbers.SqrtTwoRoutes.SieveEulerFloor


open Finset

private theorem bin_sum (a J : ℕ) (ha : 0 < a) :
    ∑ k ∈ range (a * J), (1 / 2 : ℝ)^(k / a) =
      2 * a * (1 - (1 / 2 : ℝ)^J) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have h : ∀ r ∈ range a, (a * J + r) / a = J := by
      intro r hr
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ ha,
        Nat.div_eq_of_lt (mem_range.mp hr), Nat.zero_add]
    rw [sum_congr rfl (fun r hr => congrArg ((1/2 : ℝ)^·) (h r hr))]
    simp [pow_succ]
    ring

private def label (T : Finset ℕ) := ∏ p ∈ T, p
private def bin (T : Finset ℕ) := Nat.log 2 (label T)

private theorem bin_bounds {P : Finset ℕ} {a : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hsize : ∀ p ∈ P, p ≤ 2^a)
    {T : Finset ℕ} (hT : T ∈ P.powerset) :
    2^bin T ≤ label T ∧ label T < 2^(bin T + 1) ∧ bin T ≤ a * T.card := by
  have hn : 0 < label T := prod_pos fun p h => (hp p (mem_powerset.mp hT h)).pos
  have hlo := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (label T)
  have hh : label T ≤ 2^(a*T.card) := by
    calc label T ≤ ∏ _p ∈ T, 2^a := prod_le_prod' fun p h => hsize p (mem_powerset.mp hT h)
         _ = _ := by simp [pow_mul]
  exact ⟨hlo, hhi, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans hh)⟩

private theorem weighted (P : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, p ≤ 2^a) :
    ∑ T ∈ P.powerset, (1 / 2 : ℝ)^T.card / (label T : ℝ) ≤ 2 * a := by
  let J := P.card+1
  have maps : ∀ T ∈ P.powerset, bin T ∈ range (a*J) := by
    intro T hT
    have hb := (bin_bounds hp hs hT).2.2
    have ht := card_le_card (mem_powerset.mp hT)
    have := Nat.mul_le_mul_left a ht
    simp only [J, Nat.mul_succ, mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ k ∈ range (a*J), (1/2 : ℝ)^(k/a) := by
      apply sum_le_sum
      intro k _
      let S := P.powerset.filter (fun T => bin T = k)
      have bd (T : Finset ℕ) (hT : T ∈ S) :
          2^k ≤ label T ∧ label T < 2^(k+1) ∧ k ≤ a*T.card := by
        obtain ⟨hs', he⟩ := mem_filter.mp hT
        simpa only [← he] using bin_bounds hp hs hs'
      have count : S.card ≤ 2^k := by
        have h := card_le_card_of_injOn (s := S) (t := Ico (2^k) (2^(k+1))) label
          (fun T hT => mem_Ico.mpr ⟨(bd T hT).1,(bd T hT).2.1⟩) (by
            intro T hT V hV e
            have fac (T : Finset ℕ) (h : T ∈ S) : (label T).primeFactors = T :=
              Nat.primeFactors_prod fun p hp' => hp p ((mem_powerset.mp (mem_filter.mp h).1) hp')
            exact (fac T hT).symm.trans ((congrArg Nat.primeFactors e).trans (fac V hV)))
        simp only [Nat.card_Ico, pow_succ] at h
        omega
      have pos : (0:ℝ) < 2^k := by positivity
      change ∑ T ∈ S, _ ≤ _
      calc
        _ ≤ ∑ _T ∈ S, (1/2 : ℝ)^(k/a) / 2^k := by
          apply sum_le_sum
          intro T hT
          have he : k/a ≤ T.card := Nat.div_le_of_le_mul (bd T hT).2.2
          exact div_le_div₀ (by positivity)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) he) pos
            (by exact_mod_cast (bd T hT).1)
        _ = (S.card : ℝ) * ((1/2 : ℝ)^(k/a) / 2^k) := by simp
        _ ≤ 2^k * ((1/2 : ℝ)^(k/a) / 2^k) := by gcongr; exact_mod_cast count
        _ = _ := by field_simp
    _ ≤ _ := by rw [bin_sum a J ha]; nlinarith [show 0 ≤ (a:ℝ) * (1/2:ℝ)^J by positivity]

private theorem half_product (P : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, p ≤ 2^a) :
    ∏ p ∈ P, (1 + 1 / (2*(p:ℝ))) ≤ 2*a := by
  rw [NormalNumbers.SqrtTwoRoutes.SieveBridge.prod_one_add]
  convert weighted P a ha hp hs using 1
  apply sum_congr rfl
  intro T _
  simp [label, ← Finset.prod_inv_distrib, Finset.prod_mul_distrib, div_eq_mul_inv, mul_comm]

/-- A polynomial lower bound in the bit length of the prime cutoff. -/
theorem euler_floor (P : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, p ≤ 2^a) :
    1 / (2*(a:ℝ))^4 ≤ ∏ p ∈ P, (1 - 1/(p:ℝ)) := by
  let f := fun p : ℕ => 1 / (2*(p:ℝ))
  let A := ∏ p ∈ P, (1 + f p)
  have hA : A ≤ 2*a := half_product P a ha hp hs
  have prime_factor (p : ℕ) (h : p ∈ P) : 1 ≤ (1-1/(p:ℝ)) * (1 + f p)^4 := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    have hpos : 0 < (p:ℝ) := by positivity
    have hpow : 1+4*(f p) ≤ (1+f p)^4 := by
      have hf : 0 ≤ f p := by dsimp [f]; positivity
      nlinarith [sq_nonneg (f p), show 0 ≤ (f p)^3 by positivity, show 0 ≤ (f p)^4 by positivity]
    have base : 1 ≤ (1-1/(p:ℝ)) * (1+4*f p) := by
      dsimp [f]
      field_simp
      nlinarith
    exact base.trans (mul_le_mul_of_nonneg_left hpow (by
      have := (div_le_one hpos).2 (by linarith : (1:ℝ) ≤ p); linarith))
  have all := Finset.prod_le_prod₀ (s := P) (f := fun _ => (1:ℝ))
    (fun _ _ => zero_le_one) prime_factor
  simp only [prod_const_one, prod_mul_distrib, prod_pow] at all
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (2*a)^4)).mpr
  exact all.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by dsimp [A,f]; positivity) hA 4) (prod_nonneg fun p h => by
      have h2 : (1:ℝ) ≤ p := by exact_mod_cast (hp p h).one_le
      exact sub_nonneg.mpr ((div_le_one (by positivity)).2 h2)))

/-- Bounding the positive Euler product also controls the Bonferroni tail. -/
theorem tail_product (P : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, p ≤ 2^a) :
    ∏ p ∈ P, (1 + 2/(p:ℝ)) ≤ (2*(a:ℝ))^4 := by
  calc
    _ ≤ ∏ p ∈ P, (1 + 1/(2*(p:ℝ)))^4 := by
      apply prod_le_prod₀ (fun p _ => by positivity)
      intro p _
      have h : -2 ≤ 1/(2*(p:ℝ)) := le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)
      convert one_add_mul_le_pow h 4 using 1
      norm_num [div_eq_mul_inv]
      ring
    _ = _ := prod_pow ..
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (half_product P a ha hp hs) 4

/-- A positive truncated main term at odd order logarithmic in the bit length. -/
theorem truncated_main (P : Finset ℕ) (a b : ℕ) (ha : 0 < a) (hb : 2*a ≤ 2^b)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, p ≤ 2^a) :
    1 / (2 * (2*(a:ℝ))^4) ≤
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 8*b+1),
        (-1 : ℝ)^T.card / ∏ p ∈ T, (p:ℝ) := by
  have h := NormalNumbers.SqrtTwoRoutes.SieveBridge.truncated_mobius P
    (fun p h => (hp p h).two_le) (8*b+1)
  have hd : (2*(a:ℝ))^8 ≤ ((2:ℝ)^b)^8 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) 8
  have he : (2:ℝ)^(8*b+1+1) = ((2:ℝ)^b)^8 * 4 := by
    rw [Nat.mul_comm 8 b, pow_succ, pow_succ, pow_mul]; ring
  have htail : (1/2:ℝ)^(8*b+1+1) * (2*(a:ℝ))^4 ≤ 1 / (2*(2*(a:ℝ))^4) := by
    rw [one_div_pow, he]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hd, show 0 ≤ ((2:ℝ)^b)^8 by positivity]
  have hcost := mul_le_mul_of_nonneg_left (tail_product P a ha hp hs)
    (show 0 ≤ (1/2:ℝ)^(8*b+1+1) by positivity)
  have hbase := euler_floor P a ha hp hs
  have hsplit : 1 / (2*(a:ℝ))^4 = 2 * (1 / (2*(2*(a:ℝ))^4)) := by ring
  linarith

/-- Only moduli up to the product cutoff are tested, and they are distinct. -/
theorem divisor_count (P : Finset ℕ) (a t : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, p ≤ 2^a) :
    (P.powerset.filter (fun T => T.card ≤ t)).card ≤ 2^(a*t) := by
  let S := P.powerset.filter (fun T => T.card ≤ t)
  have fac (T : Finset ℕ) (h : T ∈ S) : (label T).primeFactors = T :=
    Nat.primeFactors_prod fun p hp' => hp p ((mem_powerset.mp (mem_filter.mp h).1) hp')
  have maps (T : Finset ℕ) (h : T ∈ S) : label T ∈ Icc 1 (2^(a*t)) := by
    obtain ⟨hP, ht⟩ := mem_filter.mp h
    refine mem_Icc.mpr ⟨prod_pos fun p h => (hp p (mem_powerset.mp hP h)).pos, ?_⟩
    calc label T ≤ ∏ _p ∈ T, 2^a := prod_le_prod' fun p h => hs p (mem_powerset.mp hP h)
         _ = 2^(a*T.card) := by simp [pow_mul]
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a ht)
  have h := card_le_card_of_injOn (s := S) (t := Icc 1 (2^(a*t))) label maps (by
    intro T hT V hV e
    exact (fac T hT).symm.trans ((congrArg Nat.primeFactors e).trans (fac V hV)))
  simpa [Nat.card_Icc, S] using h

open NormalNumbers.SqrtTwoRoutes.SieveBridge in
/-- Weighted survivors at the full prime cutoff, with an explicit discrepancy budget. -/
theorem survivors (X P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x)
    (a b : ℕ) (ha : 0 < a) (hb : 2*a ≤ 2^b)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, p ≤ 2^a)
    (ε : ℝ) (hε : 0 ≤ ε) (herr : ∀ T ∈ P.powerset.filter (fun T => T.card ≤ 8*b+1),
      |A X w T - A X w ∅ / ∏ p ∈ T, (p:ℝ)| ≤ ε) :
    A X w ∅ / (2*(2*(a:ℝ))^4) - ε * (2:ℝ)^(a*(8*b+1)) ≤
      ∑ x ∈ X, if ∀ p ∈ P, ¬ p ∣ x then w x else 0 := by
  let S := P.powerset.filter (fun T => T.card ≤ 8*b+1)
  have hA : 0 ≤ A X w ∅ := sum_nonneg fun x hx => by simp [hw x hx]
  have hmain := mul_le_mul_of_nonneg_left (truncated_main P a b ha hb hp hs) hA
  have hc : (S.card : ℝ) ≤ (2:ℝ)^(a*(8*b+1)) := by exact_mod_cast divisor_count P a (8*b+1) hp hs
  have haT (T : Finset ℕ) (hT : T ∈ S) :
      A X w ∅ * ((-1:ℝ)^T.card / ∏ p ∈ T, (p:ℝ)) - ε ≤ (-1:ℝ)^T.card * A X w T := by
    have he := herr T hT
    rcases neg_one_pow_eq_or ℝ T.card with h | h <;> rw [h, ← mul_div_assoc] <;>
      simp only [one_mul, mul_one, mul_neg, neg_mul, neg_div] <;>
      linarith [abs_le.mp he |>.1, abs_le.mp he |>.2]
  have hsum := sum_le_sum haT
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hlow := sieve_lower X P w hw (8*b+1) (by omega)
  change (∑ T ∈ S, _) ≤ _ at hlow
  change _ ≤ A X w ∅ * (∑ T ∈ S, _) at hmain
  rw [← mul_div_assoc, mul_one] at hmain
  have hcost := mul_le_mul_of_nonneg_right hc hε
  rw [mul_comm ε]
  exact (sub_le_sub hmain hcost).trans (hsum.trans hlow)

end NormalNumbers.SqrtTwoRoutes.SieveEulerFloor
