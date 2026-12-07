/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolDigits

namespace NormalNumbers.ConjecturePoolDigits

/-- The triangle contains a square of side t once the cutoff reaches (b+1)t.
Its rows are bt+1 through bt+t and its columns are 1 through t. -/
theorem sq_le_sites_card {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {N t : ℕ}
    (ht : (b+1)*t ≤ N) : t^2 ≤ (sites a b N Set.univ).card := by
  classical
  have hpow : b ≤ a^b := (Nat.lt_two_pow_self (n := b)).le.trans (Nat.pow_le_pow_left ha b)
  have hinj : ((Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t)).card ≤
      (sites a b N Set.univ).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (b*t+p.1,p.2))
    · rintro ⟨i,j⟩ h
      change (i,j) ∈ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) at h
      simp only [Finset.mem_product, Finset.mem_Icc] at h
      apply (mem_sites hb).2
      refine ⟨by omega, ?_, h.2.1, ?_, Set.mem_univ _⟩
      · simpa only [add_mul, one_mul] using (Nat.add_le_add_left h.1.2 (b*t)).trans
          (by simpa only [add_mul, one_mul] using ht)
      · calc b^j ≤ b^t := Nat.pow_le_pow_right (by omega) h.2.2
             _ ≤ (a^b)^t := Nat.pow_le_pow_left hpow t
             _ ≤ a^(b*t+i) := by
               rw [← pow_mul]
               exact Nat.pow_le_pow_right (by omega) (by omega)
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
      simpa using he
  simpa [Finset.card_product, Nat.card_Icc, pow_two] using hinj

/-- A quadratic mass lower bound with an explicit constant for the ternary triangle. -/
theorem ternary_sq_le_mass {N : ℕ} (hN : 4 ≤ N) :
    N^2 ≤ 64*(sites 2 3 N Set.univ).card := by
  have h := sq_le_sites_card (a := 2) (b := 3) (by decide) (by decide)
    (N := N) (t := N/4) (by omega)
  have hcut : N ≤ 8*(N/4) := by omega
  calc N^2 ≤ (8*(N/4))^2 := Nat.pow_le_pow_left hcut 2
       _ = 64*(N/4)^2 := by ring
       _ ≤ _ := Nat.mul_le_mul_left 64 h

end NormalNumbers.ConjecturePoolDigits
