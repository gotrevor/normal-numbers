/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AllPhaseNewton
import NormalNumbers.SqrtTwoRoutes.TrinomialWords
import NormalNumbers.SqrtTwoRoutes.SqrtDensity
import NormalNumbers.LnTwoRuns

/-!
# Newton prime sieve: fixed slow phases force sixteen zeros at a certified cut

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

For a fixed numerator `s` and `m`, `⌊2^(ℓ+m) s / q⌋ = ⌊2^m s / √2⌋` at every late cut, because
`2^ℓ / q = 2^N / p` tends to `1/√2` from above (`stable`, through the 96-bit prefix of `√2`).  For
the primes `s = 395533` and `s = 475907` and `m = 32` the right-hand integers are `11`-free, so
the unit `s / q` waits past `ℓ + 32` for `11` (`prime_wait`), unless `s ∣ q`.  With
`AllPhase.shadow_bound` this gives `sixteen_zeros`; `AllPhase.cubic_ceiling` removes the
preliminary size hypothesis on `q`: `sixteen_zeros_of_cut`, for `N ≥ 64` a certificate for `11`
at the cut forces `0^16` in `√2` at `N` unless `188236923431 = 395533 · 475907` divides `q N`.

**NECESSARY CONDITION (kernel)** on the denominator-only certificate only; no density is claimed
for the exceptional cuts.
-/

namespace NormalNumbers.SqrtTwoRoutes.NewtonPrimeSieve
open NormalNumbers NormalNumbers.SqrtTwoRoutes Newton AllPhase

private theorem floor_from_bounds (s q A k F : ℕ) (hq : 0<q) (hF : 0<F)
    (hl : A*(F*q) ≤ s*(F*2^k)) (hr : s*(F*2^k)<(A+1)*(F*q)) :
    ⌊((s:ℝ)/q)*2^k⌋₊ = A := by
  have h1 : A*q ≤ s*2^k := Nat.le_of_mul_le_mul_left (c := F)
    (by simpa only [Nat.mul_left_comm] using hl) hF
  have h2 : s*2^k < (A+1)*q := Nat.lt_of_mul_lt_mul_left (a := F)
    (by simpa only [Nat.mul_left_comm] using hr)
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div, Nat.floor_eq_iff (by positivity : 0≤(s:ℝ)*2^k/q), le_div_iff₀ hqR,
    div_lt_iff₀ hqR]
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

set_option maxHeartbeats 900000 in
private theorem stable (s A : ℕ) (lo : A*(26087635650665564424+1) ≤ s*2^96)
    (hi : s*2^96<(A+1)*26087635650665564424) (N : ℕ) (hN : 64 ≤ N) :
    ⌊((s:ℝ)/q N)*2^(N-e N+32)⌋₊ = A := by
  let L := 26087635650665564424
  let B := 2^(N-64)
  have hB : 0<B := by dsimp [B]; positivity
  have hd : pN N / B = L := by
    have ht : N=64+(N-64) := by omega
    change Nat.sqrt (2*4^N)/2^(N-64) = L
    have hsplit : 2*4^N=(2*4^64)*4^(N-64) := by
      rw [Nat.mul_assoc,←pow_add,←ht]
    rw [hsplit,SqrtDensity.sqrt_div_pow]
    symm
    exact Nat.eq_sqrt.mpr ⟨by decide,by decide⟩
  have hp : L*B  ≤  pN N := hd ▸ Nat.div_mul_le_self _ _
  have hp' : pN N < (L+1)*B := (Nat.div_lt_iff_lt_mul hB).mp (by omega)
  have htotal : 2^(N+32)=2^96*B := by
    change 2^(N+32)=2^96*2^(N-64)
    exact (congrArg (fun n : ℕ => 2^n) (by omega : N+32=96+(N-64))).trans (pow_add 2 96 (N-64))
  have hl : A*pN N  ≤  s*2^(N+32) := calc
    _  ≤  A*((L+1)*B) := Nat.mul_le_mul_left _ hp'.le
    _  ≤  _ := by rw [htotal, ←Nat.mul_assoc, ←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ lo
  have hr : s*2^(N+32) < (A+1)*pN N := calc
    _ < (A+1)*(L*B) := by
      rw [htotal, ←Nat.mul_assoc, ←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hi hB
    _  ≤  _ := Nat.mul_le_mul_left _ hp
  have hpq := pN_eq N
  have hx : 2^(N+32)=2^(e N)*2^(N-e N+32) := by
    have hn := e_le N
    exact (congrArg (fun n : ℕ => 2^n) (by omega : N+32=e N+(N-e N+32))).trans
      (pow_add 2 (e N) (N-e N+32))
  rw [hpq,hx] at hl hr
  exact floor_from_bounds s (q N) A (N-e N+32) (2^(e N)) (q_pos N) (by positivity) hl hr

private theorem no_pair (s A : ℕ) (hs : 0<s) (hA : (A &&& (A >>> 1)) = 0)
    (N M : ℕ) (hfloor : ⌊((s:ℝ)/q N)*2^M⌋₊=A) (hsq : s<q N)
    (i : ℕ) (hi : i+2 ≤ M) : ¬ OccursAt 2 ((s:ℝ)/q N) [1,1] i := by
  intro hit
  have hpos : (0:ℝ)<q N := by exact_mod_cast q_pos N
  have hx0 : 0 ≤ (s:ℝ)/q N := by positivity
  have hx1 : (s:ℝ)/q N<1 := (div_lt_one hpos).mpr (by exact_mod_cast hsq)
  have bit1 (u : ℕ) (hu : u<2) : A.testBit (M-1-(i+u)) = true := by
    have h := hit u hu
    rw [TrinomialWords.digit_of_floor _ hx0 hx1 M _ (by omega),hfloor] at h
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hh : [1,1][u]'hu = (1:ℕ) := by interval_cases u <;> rfl
    simpa [hh] using h
  let t := M-1-(i+1)
  have hb := congrArg (fun a : ℕ => a.testBit t) hA
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit] at hb
  have h1 := bit1 0 (by decide)
  have h2 := bit1 1 (by decide)
  change A.testBit t = true at h2
  have ht : 1+t = M-1-(i+0) := by dsimp [t]; omega
  rw [ht,h1,h2] at hb
  contradiction

private theorem wait (N C s A : ℕ) (hN : 64 ≤ N) (hs : 0<s) (hsq : s<q N)
    (hc : Nat.Coprime s (q N)) (lo : A*(26087635650665564424+1) ≤ s*2^96)
    (hi : s*2^96<(A+1)*26087635650665564424) (hA : A &&& (A >>> 1) = 0)
    (hcover : AllPhaseCert (q N) C [1,1]) : N-e N+32<C := by
  obtain ⟨i,hi',hit⟩ := hcover s hs hsq hc
  by_contra! hh
  have hlen : [1,1].length=2 := rfl
  exact no_pair s A hs hA N _ (stable s A lo hi N hN) hsq i (by simp [hlen] at hi'; omega) hit

/-- Outside one residue class, two explicit unit witnesses force the cover to
exceed the denominator's binary length by 32 bits. -/
theorem prime_wait (N C : ℕ) (hN : 64 ≤ N) (hq : 475907<q N)
    (hexc : ¬188236923431 ∣ q N) (hcover : AllPhaseCert (q N) C [1,1]) :
    N-e N+32<C := by
  have h1 : Nat.Prime 395533 := by norm_num
  have h2 : Nat.Prime 475907 := by norm_num
  by_cases h : 395533 ∣ q N
  · have hn : ¬475907 ∣ q N := by
      intro hh
      have cop : Nat.Coprime 395533 475907 := by decide
      exact hexc (cop.mul_dvd_of_dvd_of_dvd h hh)
    exact wait N C 475907 1445329796942101 hN (by decide) hq (h2.coprime_iff_not_dvd.mpr hn)
      (by decide) (by decide) (by decide) hcover
  · exact wait N C 395533 1201233918757026 hN (by decide) (by omega) (h1.coprime_iff_not_dvd.mpr h)
      (by decide) (by decide) (by decide) hcover

/-- All-phase success for 11 forces sixteen consecutive zeros at the cut,
unless the odd denominator is a multiple of both witness primes. -/
theorem sixteen_zeros (N C : ℕ) (hN : 64 ≤ N) (hq : 475907<q N)
    (hexc : ¬188236923431 ∣ q N) (cert : Certified N C)
    (hcover : AllPhaseCert (q N) C [1,1]) :
    OccursAt 2 (Real.sqrt 2) (List.replicate 16 0) N := by
  have hw := prime_wait N C hN hq hexc hcover
  let ell := N-e N
  have hp : (2:ℝ)^(ell+33) ≤ 2^C := pow_le_pow_right₀ (by norm_num) (by dsimp [ell]; omega)
  have hpow : (0:ℝ)<2^ell := by positivity
  have ht := (mul_le_mul_of_nonneg_right hp (sq_nonneg (uN N))).trans_lt (shadow_bound N C cert)
  have hu := (mantissa N (by omega)).2
  have hroot : Real.sqrt 2<2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ)≤2); nlinarith
  have hqtop : (q N:ℝ)<2*2^ell := hu.trans_lt (mul_lt_mul_of_pos_right hroot hpow)
  rw [pow_add] at ht
  have hs : 2^ell*((2:ℝ)^33 * (uN N)^2)<2^ell*2 := by nlinarith only [ht,hqtop]
  have hs' := lt_of_mul_lt_mul_left hs hpow.le
  apply (occursAt_replicate_zero_iff _ _ _).mpr
  refine ⟨(orbit_mem_Ico 2 (Real.sqrt 2) N).1,?_⟩
  rw [orbit_eq_uN]
  norm_num at hs' ⊢
  by_contra! hn
  nlinarith [mul_nonneg (show 0≤uN N-1/65536 by linarith) (show 0≤uN N+1/65536 by linarith)]

/-- The cubic ceiling makes the size condition on the odd denominator automatic. -/
theorem sixteen_zeros_of_cut (N C : ℕ) (hN : 64 ≤ N)
    (hexc : ¬188236923431 ∣ q N) (cert : Certified N C)
    (cover : AllPhaseCert (q N) C [1,1]) :
    OccursAt 2 (Real.sqrt 2) (List.replicate 16 0) N := by
  have hc := cubic_ceiling N C (by omega) cert
  have he := e_le N
  have hl : 20 ≤ N - e N := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have hm := (mantissa N (by omega)).1
  have hnum : 2 ^ 20 = (1048576 : ℕ) := by decide
  exact sixteen_zeros N C hN (by omega) hexc cert cover

end NormalNumbers.SqrtTwoRoutes.NewtonPrimeSieve
