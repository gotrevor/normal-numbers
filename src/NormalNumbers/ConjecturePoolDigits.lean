/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Wall
import Architect

/-!
# Comparing the digits of powers of two in bases three and six

Removing one leading digit per exponent leaves the sites `1 ≤ j` with
`b^j ≤ 2^n`.  The following finite comparisons count visits to *any*
set with multiplicity.  Their asymptotic use is in
`docs/conjecture-pool/ternary-senary.md`.
-/

namespace NormalNumbers.ConjecturePoolDigits

/-- Position j of the expansion of a^n in base b, read from the right. -/
def point (a b n j : ℕ) : ℚ := Int.fract ((a : ℚ)^n / (b : ℚ)^j)

theorem point_shear {a : ℕ} (ha : 0 < a) (b m j : ℕ) :
    point a (a*b) (m+j) j = point a b m j := by
  unfold point
  congr 1
  push_cast
  rw [pow_add, mul_pow]
  have : (a : ℚ) ≠ 0 := by positivity
  rw [mul_comm ((a : ℚ)^m), mul_div_mul_left _ _ (pow_ne_zero j this)]

theorem shear_size {a : ℕ} (ha : 0 < a) (b m j : ℕ) :
    (a*b)^j ≤ a^(m+j) ↔ b^j ≤ a^m := by
  rw [mul_pow, pow_add, mul_comm (a^m)]
  exact Nat.mul_le_mul_left_iff (pow_pos ha _)

private theorem index_bound {a b n j : ℕ} (hb : 2 ≤ b) (h : b^j ≤ a^n) : j ≤ a*n := by
  have ha : a ≤ b^a := (Nat.lt_two_pow_self (n := a)).le.trans
    (Nat.pow_le_pow_left hb a)
  have : b^j ≤ b^(a*n) := by
    rw [pow_mul]
    exact h.trans (Nat.pow_le_pow_left ha n)
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp this

/-- The second box bound contains every admissible j, by index_bound. -/
noncomputable def sites (a b N : ℕ) (E : Set ℚ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 (a*N))).filter fun p =>
    b^p.2 ≤ a^p.1 ∧ point a b p.1 p.2 ∈ E

theorem mem_sites {a b N n j : ℕ} {E : Set ℚ} (hb : 2 ≤ b) :
    (n, j) ∈ sites a b N E ↔ 1 ≤ n ∧ n ≤ N ∧ 1 ≤ j ∧ b^j ≤ a^n ∧ point a b n j ∈ E := by
  classical
  simp only [sites, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hn, hnN⟩, ⟨hj,_⟩⟩, hp, he⟩
    exact ⟨hn,hnN,hj,hp,he⟩
  · rintro ⟨hn,hnN,hj,hp,he⟩
    exact ⟨⟨⟨hn,hnN⟩,⟨hj,(index_bound hb hp).trans (Nat.mul_le_mul_left a hnN)⟩⟩, hp,he⟩

/-- Read a^n in bases b and a*b.  K is any integer for which a ≤ b^K.
The comparison holds for every set of rational test points, with multiplicities. -/
@[blueprint (title := "A shear compares digit-site counts in bases b and ab")]
theorem site_count_shear {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (K : ℕ) (hK : a ≤ b^K) (N : ℕ) (E : Set ℚ) :
    (sites a (a*b) N E).card ≤ (sites a b N E).card ∧
    (sites a b N E).card ≤ (sites a (a*b) ((1+K)*N) E).card := by
  classical
  have ha0 : 0 < a := by omega
  have hab : 2 ≤ a*b := by nlinarith
  have hjle {n j : ℕ} (hp : (a*b)^j ≤ a^n) : j ≤ n := by
    have hbase : a ≤ a*b := by nlinarith
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < a)).mp
      ((Nat.pow_le_pow_left hbase j).trans hp)
  constructor
  · apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1-p.2,p.2))
    · rintro ⟨n,j⟩ h
      obtain ⟨_, hnN, hj, hp, hx⟩ := (mem_sites hab).mp h
      have he : n-j+j = n := Nat.sub_add_cancel (hjle hp)
      have hter := (shear_size ha0 b (n-j) j).mp (by rwa [he])
      have hm : 1 ≤ n-j := by
        by_contra! hz
        rw [show n-j = 0 by omega, pow_zero] at hter
        have hbj := Nat.le_self_pow (by omega : j ≠ 0) b
        omega
      apply (mem_sites hb).mpr
      exact ⟨hm,by omega,hj,hter,by rwa [← point_shear ha0, he]⟩
    · rintro ⟨n,j⟩ hn ⟨m,l⟩ hm he
      have h₁ := hjle ((mem_sites hab).mp hn).2.2.2.1
      have h₂ := hjle ((mem_sites hab).mp hm).2.2.2.1
      simp only [Prod.mk.injEq] at he ⊢
      omega
  · apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1+p.2,p.2))
    · rintro ⟨m,j⟩ h
      obtain ⟨hm,hmN,hj,hp,hx⟩ := (mem_sites hb).mp h
      have he : b^j ≤ b^(K*m) := by rw [pow_mul]; exact hp.trans (Nat.pow_le_pow_left hK m)
      have hjK := (Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp he
      apply (mem_sites hab).mpr
      refine ⟨by omega, ?_, hj, (shear_size ha0 b m j).mpr hp, by rwa [point_shear ha0]⟩
      rw [add_mul, one_mul]
      exact Nat.add_le_add hmN (hjK.trans (Nat.mul_le_mul_left _ hmN))
    · rintro ⟨n,j⟩ _ ⟨m,l⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      omega

theorem site_count_sandwich (N : ℕ) (E : Set ℚ) :
    (sites 2 6 N E).card ≤ (sites 2 3 N E).card ∧
    (sites 2 3 N E).card ≤ (sites 2 6 (2*N) E).card :=
  site_count_shear (a := 2) (b := 3) (by decide) (by decide) 1 (by decide) N E

/-- Total number of written digits after rows 1 through N. -/
def prefixLength (a b N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, (Nat.digits b (a^(i+1))).length

/-- The real whose base-b digits concatenate a, a², a³, ... in that base. -/
noncomputable def concatenation (a b : ℕ) : ℝ :=
  ∑' i : ℕ, (a : ℝ)^(i+1) / (b : ℝ)^(prefixLength a b (i+1))

/-- Base-transfer statement, proved by `concatenationNormalityEquivalence` in
`NormalNumbers.ConjecturePoolBaseTransfer`. -/
def ConcatenationNormalityEquivalence : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
    (IsNormal b (concatenation a b) ↔ IsNormal (a*b) (concatenation a (a*b)))

/-- Arithmetic input singled out by the paper under ×2,×3 measure rigidity.
The interval wraps around zero on the circle.  Both cutoffs may depend on d and ε. -/
def NoRationalConcentration : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ε : ℚ, 0 < ε → ∃ η : ℚ, 0 < η ∧
    ∀ᶠ N in Filter.atTop,
      ((sites 2 3 N {x | min (Int.fract (d*x)) (1 - Int.fract (d*x)) ≤ η}).card : ℚ) ≤
        ε * (sites 2 3 N Set.univ).card

end NormalNumbers.ConjecturePoolDigits
