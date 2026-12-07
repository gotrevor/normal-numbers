/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTransfer

namespace NormalNumbers.ConjecturePoolDigits

/-- A diagonal point just below an integer forces a square of sites into the
same upper-end interval.  The sites have coordinates (k+i,k−h) for i,h<t. -/
@[blueprint (title := "A diagonal near-integer forces a square of digit sites")]
theorem diagonal_square_count {a b k t : ℕ} (hb : 2 ≤ b) (hba : b ≤ a)
    (ht : t ≤ k) (m : ℕ) {δ ε : ℚ}
    (hδ : 0 < δ) (hε : ε ≤ 1) (hclose : (a : ℚ)^k / (b : ℚ)^k = m - δ)
    (hscale : ((a : ℚ)*b)^t * δ ≤ ε) :
    t^2 ≤ (sites a b (k+t) (Set.Ico (1-ε) 1)).card := by
  classical
  have hbq : (1 : ℚ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have haq : (1 : ℚ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hb0 : (0 : ℚ) < b := by linarith
  have ha0 : (0 : ℚ) < a := by linarith
  have hinj : ((Finset.range t) ×ˢ (Finset.range t)).card ≤
      (sites a b (k+t) (Set.Ico (1-ε) 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (k+p.1,k-p.2))
    · rintro ⟨i,h⟩ hp
      change (i,h) ∈ (Finset.range t) ×ˢ (Finset.range t) at hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have hhk : h ≤ k := by omega
      apply (mem_sites hb).2
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · calc b^(k-h) ≤ a^(k-h) := Nat.pow_le_pow_left hba _
             _ ≤ a^(k+i) := Nat.pow_le_pow_right (by omega) (by omega)
      · let D : ℕ := a^i*b^h
        have hD : (D : ℚ) = (a : ℚ)^i*(b : ℚ)^h := by simp [D]
        have hpos : 0 < (D : ℚ)*δ := by rw [hD]; positivity
        have hsmall : (D : ℚ)*δ ≤ ε := by
          apply le_trans _ hscale
          apply mul_le_mul_of_nonneg_right _ hδ.le
          rw [hD, mul_pow]
          exact mul_le_mul (pow_le_pow_right₀ haq hp.1.le)
            (pow_le_pow_right₀ hbq hp.2.le) (by positivity) (by positivity)
        have hratio : (a : ℚ)^(k+i)/(b : ℚ)^(k-h) =
            (D : ℚ)*((a : ℚ)^k/(b : ℚ)^k) := by
          have hden : (b : ℚ)^k = (b : ℚ)^(k-h)*(b : ℚ)^h := by
            rw [← pow_add, Nat.sub_add_cancel hhk]
          rw [hD, hden, pow_add]
          field_simp
        unfold point
        rw [hratio, hclose, mul_sub]
        have hshift : Int.fract ((D : ℚ)*m-(D : ℚ)*δ) = 1-(D : ℚ)*δ := by
          apply (Int.fract_eq_fract.mpr (show ∃ z : ℤ,
            (D : ℚ)*m-(D : ℚ)*δ - (1-(D : ℚ)*δ) = z from
            ⟨(D : ℤ)*m-1, by push_cast; ring⟩)).trans
          apply Int.fract_eq_self.2
          constructor <;> linarith
        rw [hshift]
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨i,h⟩ h₁ ⟨j,l⟩ h₂ he
      change (i,h) ∈ (Finset.range t) ×ˢ (Finset.range t) at h₁
      change (j,l) ∈ (Finset.range t) ×ˢ (Finset.range t) at h₂
      simp only [Finset.mem_product, Finset.mem_range] at h₁ h₂
      change (k+i,k-h) = (k+j,k-l) at he
      simp only [Prod.mk.injEq] at he ⊢
      omega
  simpa [pow_two] using hinj

/-- A Mahler near miss forces a full square into the last depth-r binary cell,
for any r ≤ t ≤ k/10. -/
theorem mahler_binary_square {k t r m : ℕ} (ht : 10*t ≤ k) (hr : r ≤ t)
    (hpos : 0 < (m : ℚ) - (3/2 : ℚ)^k)
    (hmiss : (m : ℚ) - (3/2 : ℚ)^k ≤ (3/4 : ℚ)^k) :
    t^2 ≤ (sites 3 2 (k+t) (Set.Ico (1-(1/2 : ℚ)^r) 1)).card := by
  apply diagonal_square_count (by decide) (by decide) (by omega) m hpos
    (pow_le_one₀ (by norm_num) (by norm_num))
  · rw [div_pow]
    ring
  · norm_num only [Nat.cast_ofNat, show (3 : ℚ)*2 = 6 by norm_num]
    calc
      _ ≤ (6 : ℚ)^t*(3/4 : ℚ)^(10*t) :=
        mul_le_mul_of_nonneg_left (hmiss.trans (pow_le_pow_of_le_one (by norm_num)
          (by norm_num) ht)) (by positivity)
      _ = (6*(3/4 : ℚ)^10)^t := by rw [pow_mul, mul_pow]
      _ ≤ (1/2 : ℚ)^t := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ ≤ (1/2 : ℚ)^r := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr

/-- The binary interval bound on the powers of three excludes these exponentially
close approaches to an integer from below at all sufficiently large exponents. -/
theorem eventually_no_mahler_near_miss (hs : SiteIntervalUpper 3 2) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ m : ℕ, 0 < (m : ℚ) - (3/2 : ℚ)^k →
      (3/4 : ℚ)^k < (m : ℚ) - (3/2 : ℚ)^k := by
  obtain ⟨C,hC⟩ := hs
  let r := 400*C+1
  let w : ℚ := (1/2 : ℚ)^r
  have hw : 0 < w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hthin : (C : ℚ)*400*w < 1 := by
    have hpow : C*400 < 2^r := by
      have := Nat.lt_two_pow_self (n := r)
      dsimp [r] at *
      omega
    change (C : ℚ)*400*(1/2 : ℚ)^r < 1
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_lt_one (by positivity)]
    exact_mod_cast hpow
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.1
    (hC (1-w) 1 (by linarith) (by linarith) le_rfl)
  filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop (10*(r+1))]
    with k hk hklarge
  intro m hpos
  by_contra! hmiss
  let t := k/10
  have ht : 10*t ≤ k := by dsimp [t]; omega
  have hr : r ≤ t := by dsimp [t]; omega
  have htpos : 0 < t := by dsimp [t]; omega
  have hlow := mahler_binary_square ht hr hpos hmiss
  have hup := hN₀ (k+t) (by omega)
  have hlowQ : (t : ℚ)^2 ≤ ((sites 3 2 (k+t) (Set.Ico (1-w) 1)).card : ℚ) := by
    exact_mod_cast hlow
  have hN : k+t ≤ 20*t := by dsimp [t]; omega
  have hNQ : ((k+t : ℕ) : ℚ)^2 ≤ 400*(t : ℚ)^2 := by
    have hsquare := Nat.pow_le_pow_left hN 2
    have heq : (20*t)^2 = 400*t^2 := by ring
    rw [heq] at hsquare
    exact_mod_cast hsquare
  have hlast : (C : ℚ)*w*(400*(t : ℚ)^2) < (t : ℚ)^2 := by
    calc _ = ((C : ℚ)*400*w)*(t : ℚ)^2 := by ring
         _ < _ := by simpa using mul_lt_mul_of_pos_right hthin (by positivity : (0 : ℚ) < (t : ℚ)^2)
  rw [sub_sub_cancel] at hup
  exact (not_lt_of_ge (hlowQ.trans (hup.trans (mul_le_mul_of_nonneg_left hNQ
    (by positivity)))) hlast)

end NormalNumbers.ConjecturePoolDigits
