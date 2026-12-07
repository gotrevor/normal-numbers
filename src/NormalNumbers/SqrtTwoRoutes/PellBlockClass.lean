/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PellGap
import NormalNumbers.SqrtTwoRoutes.PellGapNormalize

/-!
# Classifying a rate-two near-miss block of `√2` by an odd reduced norm

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").
**`classify`**: with `L = p + C + 2`,
`s ≥ L`, `s ≤ k + C` and a `p`-periodic block of `√2` on `[s, s + p + k)`, there are `h < L`, odd
`A` and odd `d` with `|d| < 4^L`, `A² - 2 ((2^p - 1) 2^(s-h))² = d` and
`|A - (2^p - 1) 2^(s-h) √2| < 1`.  All norm parities are covered (`PellGapNormalize`).
-/

namespace NormalNumbers.SqrtTwoRoutes.PellBlockClass
open PeriodicBlocks

/-- Every sufficiently late block with a repeated tail k ≥ s-C has one
bounded class after normalization, regardless of the original norm's parity. -/
theorem classify {p C s k : ℕ} (hp : 1 ≤ p) (hs : p+C+2 ≤ s) (hk : s ≤ k+C)
    (block : PerBlock (Real.sqrt 2) p s (s+p+k)) :
    ∃ h < p+C+2, ∃ A d : ℤ, Odd A ∧ Odd d ∧ |d| < (4:ℤ)^(p+C+2) ∧
      A^2 - 2*((((2^p-1:ℕ):ℤ))*2^(s-h))^2 = d ∧
      |(A:ℝ)-((2^p-1:ℕ):ℝ)*2^(s-h)*Real.sqrt 2| < 1 := by
  let q : ℕ := 2^p-1
  let L := p+C+2
  obtain ⟨X,close,nz,norm⟩ := PellGap.near_miss_norm hp block
  let d₀ : ℤ := X^2-2*((q:ℤ)*2^s)^2
  have hz : d₀ ≠ 0 := by simpa [d₀,q] using nz
  have hn : (|d₀|:ℝ)*2^k < 4*(q:ℝ)*2^s := by
    push_cast at norm ⊢
    simpa [d₀,q,mul_assoc,Nat.cast_sub (Nat.one_le_two_pow),Nat.cast_pow] using norm
  have bound : |d₀| < (4:ℤ)^L := by
    have hq : (q:ℝ) ≤ 2^p := by exact_mod_cast (Nat.sub_le (2^p) 1)
    have hpow : (2:ℝ)^s ≤ 2^(k+C) := pow_le_pow_right₀ (by norm_num) hk
    have h1 : 4*(q:ℝ)*2^s ≤ 2^L*2^k := by
      calc 4*(q:ℝ)*2^s ≤ 4*2^p*2^(k+C) := by gcongr
           _ = 2^L*2^k := by simp [L,pow_add]; ring
    have h2 : (|d₀|:ℝ) < 2^L := lt_of_mul_lt_mul_right (hn.trans_le h1) (by positivity)
    have h3 : (|d₀|:ℤ) < 2^L := by exact_mod_cast h2
    exact h3.trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  obtain ⟨h,hh,A,d,hX,_,oA,od,hd,hle⟩ :=
    PellGapNormalize.normalize (q:=(q:ℤ)) (X:=X) (D:=d₀) hs rfl hz bound
  have hc : |(X:ℝ)-(q:ℝ)*2^s*Real.sqrt 2| < 1 := by
    have he : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa [q,Nat.cast_mul,Nat.cast_pow] using close.trans_le he
  refine ⟨h,hh,A,d,oA,od,hle.trans_lt bound,hd,?_⟩
  exact PellGapNormalize.approx (q := (q:ℤ)) (hh.le.trans hs) hX
    (by simpa only [Int.cast_natCast] using hc)

/-- **All near-miss blocks, counted** (on `classify`): fix `p` and `C`, `L = p + C + 2`.
In a start interval `[S, S + 2^(S-L))`, `S ≥ L`, the starts `s` carrying a `p`-periodic block of
`√2` on `[s, s + p + k)` with tail `k ≥ s - C` number at most `L (2·4^L + 1) 4^L 4^L`, whatever
their norms (any parity) and colors.  Colors are `(h, d, A mod d, Y mod d)` with the reduced
`Y = (2^p - 1) 2^(s-h)`; equal colors at `s₁ < s₂` give `2^(s₁-h-1) ≤ s₂ - s₁`
(`PellGap.gap_principle` at `s₁ - h`, `s₂ - h`), impossible inside the interval. -/
theorem block_count_all {p C S : ℕ} (hp : 1 ≤ p) (hS : p + C + 2 ≤ S) (T : Finset ℕ)
    (hT : ∀ s ∈ T, S ≤ s ∧ s < S + 2 ^ (S - (p + C + 2)))
    (ev : ∀ s ∈ T, ∃ k : ℕ, s ≤ k + C ∧ PerBlock (Real.sqrt 2) p s (s + p + k)) :
    T.card ≤ (p + C + 2) * (2 * 4 ^ (p + C + 2) + 1) * 4 ^ (p + C + 2) * 4 ^ (p + C + 2) := by
  classical
  set L := p + C + 2 with hLdef
  have cls : ∀ s ∈ T, ∃ h < L, ∃ A d : ℤ, Odd A ∧ Odd d ∧ |d| < (4 : ℤ) ^ L ∧
      A ^ 2 - 2 * ((((2 ^ p - 1) * 2 ^ (s - h) : ℕ) : ℤ)) ^ 2 = d ∧
      |(A : ℝ) - (((2 ^ p - 1) * 2 ^ (s - h) : ℕ) : ℝ) * Real.sqrt 2| < 1 := by
    intro s hs
    obtain ⟨k, hk, hb⟩ := ev s hs
    obtain ⟨h, hh, A, d, oA, od, hd, hn, hc⟩ :=
      classify hp (le_trans hS (hT s hs).1) hk hb
    refine ⟨h, hh, A, d, oA, od, hd, by push_cast at hn ⊢; exact hn, ?_⟩
    have e : (((2 ^ p - 1) * 2 ^ (s - h) : ℕ) : ℝ) = ((2 ^ p - 1 : ℕ) : ℝ) * 2 ^ (s - h) := by
      push_cast; ring
    rw [e]; exact hc
  choose! hf hhL A d oA od hd hn hc using cls
  let Y : ℕ → ℤ := fun s => (((2 ^ p - 1) * 2 ^ (s - hf s) : ℕ) : ℤ)
  let f : ℕ → ℕ × ℤ × ℤ × ℤ := fun s => (hf s, d s, A s % d s, Y s % d s)
  let B : ℤ := 4 ^ L
  let box : Finset (ℕ × ℤ × ℤ × ℤ) :=
    Finset.range L ×ˢ Finset.Icc (-B) B ×ˢ Finset.Ico 0 B ×ˢ Finset.Ico 0 B
  have hd0 : ∀ s ∈ T, d s ≠ 0 := fun s hs h0 => by
    have := od s hs; rw [h0] at this; exact absurd this (by decide)
  have maps : ∀ s ∈ T, f s ∈ box := by
    intro s hs
    have hb := hd s hs
    have hz := hd0 s hs
    have hb' : ((d s).natAbs : ℤ) < B := by rw [Int.natCast_natAbs]; exact hb
    simp only [box, f, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, Finset.mem_Ico]
    refine ⟨hhL s hs, ⟨by linarith [neg_abs_le (d s)], by linarith [le_abs_self (d s)]⟩,
      ⟨Int.emod_nonneg _ hz, lt_trans (Int.emod_lt _ hz) hb'⟩,
      ⟨Int.emod_nonneg _ hz, lt_trans (Int.emod_lt _ hz) hb'⟩⟩
  have key : ∀ a ∈ T, ∀ b ∈ T, a < b → f a = f b → False := by
    intro a ha b hb hab he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨eh, eD, eX, eY⟩ := he
    have ha' := hT a ha
    have hb' := hT b hb
    have hLa := hhL a ha
    have g := PellGap.gap_principle (X₁ := A a) (X₂ := A b) (D := d a)
      (s₁ := a - hf a) (s₂ := b - hf a) hp (by omega) (by omega) (od a ha) (hn a ha)
      (by rw [show b - hf a = b - hf b by rw [eh]]; rw [eD]; exact hn b hb)
      (by show A a % d a = A b % d a; rw [eX, eD])
      (by show Y a % d a = (((2 ^ p - 1) * 2 ^ (b - hf a) : ℕ) : ℤ) % d a
          rw [show b - hf a = b - hf b by rw [eh]]; rw [eY, eD])
      (hc a ha) (by rw [show b - hf a = b - hf b by rw [eh]]; exact hc b hb)
    have : 2 ^ (S - L) ≤ 2 ^ (a - hf a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have inj : Set.InjOn f T := by
    intro a ha b hb he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key a ha b hb hlt he
    · exact key b hb a ha hlt he.symm
  have hcard := Finset.card_le_card_of_injOn f maps inj
  have hB0 : (0 : ℤ) ≤ B := by positivity
  have hbox : box.card = L * (2 * 4 ^ L + 1) * 4 ^ L * 4 ^ L := by
    simp only [box, Finset.card_product, Finset.card_range, Int.card_Icc, Int.card_Ico, B]
    have e1 : ((4 : ℤ) ^ L + 1 - -(4 : ℤ) ^ L).toNat = 2 * 4 ^ L + 1 := by
      have : ((4 : ℤ) ^ L + 1 - -(4 : ℤ) ^ L) = ((2 * 4 ^ L + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have e2 : ((4 : ℤ) ^ L - 0).toNat = 4 ^ L := by
      rw [sub_zero, show (4 : ℤ) ^ L = ((4 ^ L : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
    rw [e1, e2]; ring
  omega

end NormalNumbers.SqrtTwoRoutes.PellBlockClass
