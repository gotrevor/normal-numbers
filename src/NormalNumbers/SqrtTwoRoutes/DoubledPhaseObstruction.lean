/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MultPhase

/-!
# The doubled-phase obstruction (integer core)

For odd `M > 1` with `M < B = 2^h < 2M`, `available_scales` gives arbitrarily large `ℓ` with
`B ∣ u = 2^ℓ`, `M ∣ u - 1` and `u > M (B - 1) + B + 1`.  The cell of `W = t M (B - 1) + M - 1`
(`u = B t`) contains exactly one multiple of `M`, so `doubled`: every residue
`M r - a (u² - 1)` in it forces `r = (u + 1)((B - 1) + a d)` (`u = M d + 1`), two identical
`ℓ`-bit halves.  `doubled_sign`: such `r` has parity sign `+1`.  `family`: at arbitrarily large
widths `2ℓ`, a strictly interior `W` all of whose periodic preimages are even.
Consumers: `MultObstruction`.
-/

namespace NormalNumbers.SqrtTwoRoutes.DoubledPhaseObstruction
open MultPhase TripleParity

/-- A target cell with exactly one multiple of M. Every periodic preimage of it
has two identical halves when u is a power of two. -/
theorem doubled {M B u t d r a : ℤ} (hM : 0 < M) (hB' : B < 2*M)
    (h₁ : u = B*t) (h₂ : u = M*d+1) :
    let W := t*M*(B-1)+M-1
    B*W ≤ M*r-a*(u*u-1) → M*r-a*(u*u-1) < B*(W+1) →
    r = (u+1)*((B-1)+a*d) := by
  intro W lo hi
  let L := (u+1)*(B-1)
  have hc : M*L = B*W+(B-M) := by dsimp [L,W]; rw [h₁]; ring
  have hm : M*(r-(u+1)*((B-1)+a*d)) = M*r-a*(u*u-1)-M*L := by
    unfold L
    rw [h₂]
    ring
  have up : B*(W+1)=B*W+B := by ring
  have close : -M < M*(r-(u+1)*((B-1)+a*d)) ∧ M*(r-(u+1)*((B-1)+a*d)) < M := by
    rw [hm,hc]
    omega
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have neg : r-(u+1)*((B-1)+a*d) ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left neg hM.le
    simpa using
      (show ¬ M*(r-(u+1)*((B-1)+a*d)) ≤ M*(-1) by simpa using not_le_of_gt close.1) this
  · have pos : 1 ≤ r-(u+1)*((B-1)+a*d) := by omega
    have := mul_le_mul_of_nonneg_left pos hM.le
    simp only [mul_one] at this
    omega

theorem doubled_sign (l v : ℕ) (hv : v < 2^l) : sgnk (l+l) ((2^l+1)*v) = 1 := by
  have upper (i : ℕ) (hi : i < l) : wk (l+l) ((2^l+1)*v) i = wk l v i := by
    unfold wk
    rw [show l+l-1-i=l+(l-1-i) by omega, pow_add, ← Nat.div_div_eq_div_mul]
    rw [show (2^l+1)*v=v+2^l*v by ring, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hv, zero_add]
  have lower (i : ℕ) (hi : i < l) : wk (l+l) ((2^l+1)*v) (l+i) = wk l v i := by
    unfold wk
    rw [show l+l-1-(l+i)=l-1-i by omega]
    let e := l-1-i
    have split : (2^l+1)*v = v+2^e*(2*(2^i*v)) := by
      rw [show l=e+(i+1) by dsimp [e]; omega, pow_add, pow_succ]
      ring
    rw [split, Nat.add_mul_div_left _ _ (by positivity)]
    dsimp only [e]
    omega
  unfold sgnk
  rw [Finset.prod_range_add]
  have one := Finset.prod_congr (s₁ := Finset.range l) rfl
    (fun i hi => congrArg sg (upper i (Finset.mem_range.mp hi)))
  have two := Finset.prod_congr (s₁ := Finset.range l) rfl
    (fun i hi => congrArg sg (lower i (Finset.mem_range.mp hi)))
  rw [one,two]
  rcases sgnk_pm l v with h | h <;> unfold sgnk at h <;> rw [h] <;> norm_num

/-- The doubled-width construction has arbitrarily large usable scales for each odd M. -/
theorem available_scales (M h L : ℕ) (hM : 1 < M) (ho : Odd M) :
    ∃ l ≥ L, h ≤ l ∧ 2^h ∣ 2^l ∧ M ∣ 2^l-1 ∧ M*(2^h-1)+2^h+1 < 2^l := by
  let J := L+h+M*(2^h-1)+2^h+1
  let l := M.totient*J
  have hphi : 0 < M.totient := Nat.totient_pos.mpr (by omega)
  have hjl : J ≤ l := by
    dsimp only [l]
    simpa using Nat.mul_le_mul_right J (show 1 ≤ M.totient by omega)
  have hg : 1 ≤ (2:ℕ)^h := Nat.one_le_two_pow
  have hhl : h ≤ l := (show h ≤ J by dsimp [J]; generalize 2^h = B; omega).trans hjl
  have hcop : Nat.Coprime 2 M := Nat.coprime_two_left.mpr ho
  have he := (Nat.ModEq.pow_totient hcop).pow J
  rw [← pow_mul, one_pow] at he
  refine ⟨l,(show L ≤ J by dsimp [J]; generalize 2^h = B; omega).trans hjl,hhl,
    pow_dvd_pow 2 hhl,?_,?_⟩
  · have hu : 1 ≤ 2^l := Nat.one_le_two_pow
    exact (Nat.modEq_iff_dvd' hu).mp he.symm
  · have := Nat.lt_two_pow_self (n := l)
    dsimp [J] at hjl
    omega

/-- At arbitrarily large doubled widths there is a strictly interior target cell
all of whose periodic preimages under multiplication by M have even bit parity. -/
theorem family (M h L : ℕ) (hm : 1 < M) (ho : Odd M)
    (hmB : M < 2^h) (hBM : 2^h < 2*M) :
    ∃ l ≥ L, h ≤ l ∧ ∃ W : ℤ, 0 < W ∧ (2:ℤ)^h*(W+1) < (2:ℤ)^(l+l)-1 ∧
      ∀ r : ℕ, r < 2^(l+l) →
        (2:ℤ)^h*W ≤ (M*(r:ℤ)) % ((2:ℤ)^(l+l)-1) →
        (M*(r:ℤ)) % ((2:ℤ)^(l+l)-1) < (2:ℤ)^h*(W+1) →
        sgnk (l+l) r = 1 := by
  obtain ⟨l,hl,hhl,⟨t,ht⟩,⟨d,hd⟩,hsize⟩ := available_scales M h L hm ho
  let B := (2:ℤ)^h
  let u := (2:ℤ)^l
  have hB : (M:ℤ) < B := by dsimp [B]; exact_mod_cast hmB
  have hBm : B < 2*(M:ℤ) := by dsimp [B]; exact_mod_cast hBM
  have hm' : 1 < (M:ℤ) := by exact_mod_cast hm
  have hB0 : 1 ≤ (2:ℕ)^h := Nat.one_le_two_pow
  have hu0 : 1 ≤ (2:ℕ)^l := Nat.one_le_two_pow
  have hu' : 0 < u := by dsimp [u]; positivity
  have ht' : u=B*t := by dsimp [u,B]; exact_mod_cast ht
  have hd' : u=(M:ℤ)*d+1 := by
    have : (2:ℕ)^l = M*d+1 := by omega
    dsimp [u]; exact_mod_cast this
  have hlarge : (M:ℤ)*(B-1)+B+1 < u := by
    dsimp [u,B]
    exact_mod_cast (show (M:ℤ)*(((2:ℕ)^h:ℤ)-1)+((2:ℕ)^h:ℤ)+1 < ((2:ℕ)^l:ℤ) by
      have hh := (Nat.cast_lt (α := ℤ)).mpr hsize
      push_cast [Nat.cast_sub hB0] at hh
      simpa using hh)
  let W : ℤ := t*M*(B-1)+M-1
  have hw : 0 < W := by
    have hf : 0 ≤ (t:ℤ)*M*(B-1) := mul_nonneg (by positivity) (by omega)
    dsimp [W]
    omega
  have hc : B*(W+1)=(u+1)*((M:ℤ)*(B-1))+M := by dsimp [W]; rw [ht']; ring
  have cap : B*(W+1) < u*u-1 := by
    rw [hc]
    have hh := mul_le_mul_of_nonneg_left
      (show (M:ℤ)*(B-1) ≤ u-B-2 by omega) (show 0 ≤ u+1 by omega)
    have : 0 ≤ u*B := mul_nonneg hu'.le (by omega)
    nlinarith
  refine ⟨l,hl,hhl,W,hw,by simpa only [pow_add] using cap,?_⟩
  intro r hr hlo hhi
  rw [pow_add] at hlo hhi
  let a := ((M:ℤ)*r)/(u*u-1)
  have H : (M*(r:ℤ)) % (u*u-1) = (M:ℤ)*r-a*(u*u-1) := by rw [Int.emod_def]; unfold a; ring
  change B*W ≤ _ at hlo
  change _ < B*(W+1) at hhi
  change B*W ≤ (M*(r:ℤ))%(u*u-1) at hlo
  change (M*(r:ℤ))%(u*u-1) < B*(W+1) at hhi
  rw [H] at hlo hhi
  have e := doubled (r:=(r:ℤ)) (a:=a) (by omega : 0 < (M:ℤ)) hBm ht' hd' hlo hhi
  let b : ℤ := B-1+a*d
  change (r:ℤ)=(u+1)*b at e
  have hb0 : 0 ≤ b := by
    by_contra! hn
    have := mul_neg_of_pos_of_neg (show 0 < u+1 by omega) hn
    omega
  have hr' : (r:ℤ) < u*u := by rw [pow_add] at hr; dsimp [u]; exact_mod_cast hr
  have hb1 : b < u := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ u+1 by omega)
    nlinarith
  have hv : b.toNat < 2^l := by
    exact_mod_cast (show (b.toNat:ℤ) < (2:ℤ)^l by simpa [Int.toNat_of_nonneg hb0] using hb1)
  have er : r = (2^l+1)*b.toNat := by
    exact_mod_cast (show (r:ℤ)=((2:ℤ)^l+1)*(b.toNat:ℤ) by
      simpa [Int.toNat_of_nonneg hb0] using e)
  rw [er]
  exact doubled_sign l b.toNat hv

end NormalNumbers.SqrtTwoRoutes.DoubledPhaseObstruction
