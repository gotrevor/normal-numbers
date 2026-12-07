/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HoleEntropyWall
import NormalNumbers.LnTwoRuns

/-!
# Newton phase trap: an all-phase certificate for `11` forces zeros at the cut

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

The odd unit `s = (q + 1) / 2` is the doubling predecessor of `1/q`: its digits are `1`, then the
digits of `1/q`.  Under the mantissa bounds `4·2^ℓ < 3q`, `q < 2^(ℓ+1)`, the first significant
pair of `1/q` is `10`, so `11` cannot start in `s/q` before `ℓ + 3` (`predecessor_wait`).  Feeding
this slow phase into the shadow bound `2^C τ² < q`:

* `tau_lt_quarter`: full unit-phase coverage for `11` within `C` digits forces `τ < 1/4`;
* `zero_pair_at_cut`: so the original number shows `00` at the cut;
* `zero_run_at_cut`: for a target `1 1 v` the cut starts with `⌊(|v| + 4)/2⌋` zeros.

So certifying `11` this way at arbitrarily late cuts would also prove recurrence of `00` (and,
for a long target beginning `11`, of long zero runs) in the number itself.  Note the slow unit
`(q+1)/2 = 2⁻¹` lies in the odd-power doubling coset of `1`, so restricting to that coset alone
does not remove it.
-/

namespace NormalNumbers.SqrtTwoRoutes.NewtonPhaseTrap
open NormalNumbers NormalNumbers.SqrtTwoRoutes.HoleEntropyWall

/-- The predecessor of phase 1/q under doubling begins with 1, then the bits
of 1/q. The mantissa bounds force the first significant pair of 1/q to be 10. -/
theorem predecessor_wait {q ell i : ℕ} (hq : 3≤q)
    (hl : 4*2^ell<3*q) (hu : q<2^(ell+1))
    (hi : OccursAt 2 (((q:ℝ)+1)/(2*q)) [1,1] i) : ell+3 ≤ i := by
  have hq' : (3:ℝ)≤q := by exact_mod_cast hq
  have hpos : (0:ℝ)<q := by linarith
  have htop : (2:ℝ)^ell/q<3/4 := by
    rw [div_lt_div_iff₀ hpos (by norm_num : (0:ℝ)<4)]
    exact_mod_cast (show 2^ell*4<3*q by omega)
  have hbot : (1:ℝ)/2 < 2^ell/q := by
    rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<2) hpos]
    rw [pow_succ] at hu
    simpa using (show (q:ℝ)<2^ell*2 by exact_mod_cast hu)
  have h := ((occurs11_iff _ _).mp hi).1
  by_contra! hbad
  cases i with
  | zero =>
    have hlim : ((q:ℝ)+1)/(2*q)<3/4 :=
      (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    simp only [pow_zero,one_mul, Int.fract_eq_self.mpr
      ⟨by positivity,lt_trans hlim (by norm_num : (3:ℝ)/4<1)⟩] at h
    exact (not_le_of_gt hlim) h
  | succ i =>
    have he : (2:ℝ)^(i+1)*((q+1)/(2*q)) = ((2^i:ℕ):ℝ) + 2^i/q := by
      push_cast; rw [pow_succ]; field_simp
    rw [he,Int.fract_natCast_add] at h
    by_cases hil : i≤ell
    · have hr : (2:ℝ)^i/q < 3/4 :=
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hil) hpos.le).trans_lt htop
      rw [Int.fract_eq_self.mpr ⟨by positivity,lt_trans hr (by norm_num)⟩] at h
      linarith
    · have heq : i=ell+1 := by omega
      subst i
      have hh : Int.fract ((2:ℝ)^(ell+1)/q) = 2*((2:ℝ)^ell/q)-1 := by
        apply Int.fract_eq_iff.mpr
        refine ⟨by linarith,by linarith,1,?_⟩
        rw [pow_succ]; push_cast; ring
      rw [hh] at h
      linarith

/-- An admissible numerator that witnesses the wait in the unit-phase test. -/
private theorem slow_unit {q ell : ℕ} (hq : 3≤q) (hodd : Odd q)
    (hl : 4*2^ell<3*q) (hu : q<2^(ell+1)) :
    ∃ s : ℕ, 0<s ∧ s<q ∧ Nat.Coprime s q ∧
      ∀ i, OccursAt 2 ((s:ℝ)/q) [1,1] i → ell+3 ≤ i := by
  obtain ⟨b,hb⟩ := hodd
  let s := b+1
  have hs : 2*s=q+1 := by dsimp [s]; omega
  have hs' : Nat.Coprime s q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 := Nat.gcd_dvd_left s q
    have h2 := Nat.gcd_dvd_right s q
    have h3 : Nat.gcd s q ∣ 2*s := dvd_mul_of_dvd_right h1 _
    rw [hs] at h3
    have h4 : Nat.gcd s q ∣ 1 := (Nat.dvd_add_iff_left h2).mpr (by simpa [Nat.add_comm] using h3)
    exact Nat.dvd_one.mp h4
  have hsR : (2:ℝ)*s=q+1 := by exact_mod_cast hs
  have he : (s:ℝ)/q = (q+1)/(2*q) := by
    have hqR : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
    field_simp
    nlinarith
  refine ⟨s,by dsimp [s]; omega,by omega,hs',fun i h => ?_⟩
  rw [he] at h
  exact predecessor_wait hq hl hu h

/-- Full unit-phase coverage plus a shared C-bit prefix is possible only
when the original doubling orbit is already inside the 00 cylinder. -/
theorem tau_lt_quarter {q ell C : ℕ} (hq : 3≤q) (hodd : Odd q)
    (hl : 4*2^ell<3*q) (hu : q<2^(ell+1)) {tau : ℝ}
    (hprec : (2:ℝ)^C*tau^2<q)
    (cover : ∀ s : ℕ, 0<s → s<q → Nat.Coprime s q →
      ∃ i : ℕ, i+2≤C ∧ OccursAt 2 ((s:ℝ)/q) [1,1] i) : tau<1/4 := by
  obtain ⟨s,hs,hq',hc,hw'⟩ := slow_unit hq hodd hl hu
  obtain ⟨i,hC,hocc⟩ := cover s hs hq' hc
  have hw := hw' i hocc
  have hm : (2:ℝ)^(ell+5) ≤ 2^C := pow_le_pow_right₀ (by norm_num) (by omega)
  have hupper : (q:ℝ)<2^(ell+1) := by exact_mod_cast hu
  have hlow := (mul_le_mul_of_nonneg_right hm (sq_nonneg tau)).trans_lt hprec
  rw [show ell+5=ell+1+4 by omega,pow_add] at hlow
  norm_num at hlow
  have hpow : (0:ℝ)<2^(ell+1) := by positivity
  by_contra! h
  have ht : 1≤16*tau^2 := by
    nlinarith [mul_nonneg (by linarith : 0≤tau-1/4) (by linarith : 0≤tau+1/4)]
  nlinarith only [hlow,hupper,mul_le_mul_of_nonneg_left ht hpow.le]

/-- In particular, certifying 11 by this all-phase test at arbitrarily late cuts
would also prove recurrence of 00 in the unscaled number. -/
theorem zero_pair_at_cut (x : ℝ) (N : ℕ) {q ell C : ℕ} (hq : 3≤q) (hodd : Odd q)
    (hl : 4*2^ell<3*q) (hu : q<2^(ell+1))
    (hprec : (2:ℝ)^C*(orbit 2 x N)^2<q)
    (cover : ∀ s : ℕ, 0<s → s<q → Nat.Coprime s q →
      ∃ i : ℕ, i+2≤C ∧ OccursAt 2 ((s:ℝ)/q) [1,1] i) :
    OccursAt 2 x [0,0] N := by
  change OccursAt 2 x (List.replicate 2 0) N
  apply (occursAt_replicate_zero_iff x N 2).mpr
  exact ⟨(orbit_mem_Ico 2 x N).1,by norm_num; exact tau_lt_quarter hq hodd hl hu hprec cover⟩

/-- For a k-bit target beginning 11, the same cut must start with at least
floor((k+2)/2) consecutive zero bits in the original number. -/
theorem zero_run_at_cut (x : ℝ) (N : ℕ) (v : List ℕ) {q ell C m : ℕ}
    (hq : 3≤q) (hodd : Odd q) (hl : 4*2^ell<3*q) (hu : q<2^(ell+1))
    (hm : 2*m≤v.length+4)
    (hprec : (2:ℝ)^C*(orbit 2 x N)^2<q)
    (cover : ∀ s : ℕ, 0<s → s<q → Nat.Coprime s q →
      ∃ i : ℕ, i+(1::1::v).length≤C ∧ OccursAt 2 ((s:ℝ)/q) (1::1::v) i) :
    OccursAt 2 x (List.replicate m 0) N := by
  obtain ⟨s,hs,hq',hc,slow⟩ := slow_unit hq hodd hl hu
  obtain ⟨i,hC,occ⟩ := cover s hs hq' hc
  have ho : OccursAt 2 ((s:ℝ)/q) [1,1] i := by
    intro u hu
    have hu' : u<2 := hu
    interval_cases u
    · exact occ 0 (by simp)
    · exact occ 1 (by simp)
  have hw := slow i ho
  simp only [List.length_cons] at hC
  have hp : (2:ℝ)^(ell+1+2*m) ≤ 2^C := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht := (mul_le_mul_of_nonneg_right hp (sq_nonneg (orbit 2 x N))).trans_lt hprec
  have hupper : (q:ℝ)<2^(ell+1) := by exact_mod_cast hu
  rw [pow_add (2:ℝ) (ell+1) (2*m),show 2*m=m+m by omega,pow_add (2:ℝ) m m] at ht
  have hpp : (0:ℝ)<2^m := by positivity
  have hy : 0≤orbit 2 x N := (orbit_mem_Ico 2 x N).1
  apply (occursAt_replicate_zero_iff x N m).mpr
  refine ⟨hy, (lt_div_iff₀ hpp).mpr ?_⟩
  by_contra! h
  have hsq : 1≤(orbit 2 x N*2^m)^2 := by nlinarith [sq_nonneg (orbit 2 x N*2^m-1)]
  have hterm := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ)≤2^(ell+1))
  nlinarith only [hterm,ht,hupper]

end NormalNumbers.SqrtTwoRoutes.NewtonPhaseTrap
