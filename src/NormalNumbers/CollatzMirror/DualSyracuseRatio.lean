/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuseL2Gain
import NormalNumbers.CollatzMirror.DualSyracuseL2Full
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# The unit second moment is a weighted ratio density

Lane G, lap 27.  The open node `DualCharL2Bounded` (`U_n = Σ_{3 ∤ c < 3^{n+1}} |φ_n(c)|²` bounded)
is recast exactly as a statement about the **multiplicative autocorrelation**

    C_n(u) = Σ_{c < 3^{n+1}} φ_n(c) · conj φ_n(c u)            (`fullCorr`)

which, since `φ_n` is the characteristic function of `K_n mod 3^{n+1}`, equals
`3^{n+1} P(K_n ≡ u K'_n mod 3^{n+1})` for two independent copies: the density at `u` of the
ratio `K/K'` of two independent dual Syracuse variables (3-adic, Haar-normalized).

**The identity (`unitMass_succ_succ_eq`).**  For `n ≥ 1`,

    U_{n+1} = 2 Σ_{e ≥ 1} 4^{-e} Re C_n(4^e).

Proof: with `g = Rφ_n` (`R h(z) = Σ_{a≥1} 2^{-a} h(z 2^a)`), `g(z) = ½φ(2z) + ½g(2z)`, and
`z ↦ 2z` permutes residues, so `S = Σ|g|²` satisfies `S = ¼P + ¼S + ½ Re X` with
`X = Σ φ conj g = Σ_{a≥1} 2^{-a} C_n(2^a)` (`three_mul_sum_rot_sq`); `3S` is the full mass at
level `n + 1`.  The twist `φ_n(c + 3^n) = e(1/3) φ_n(c)` kills `C_n(2^a)` for odd `a`
(`corr_odd_eq_zero`).  So `Q_{n+1} = Q_n + 2 Σ_e 4^{-e} Re C_n(4^e)` (`fullMass_succ_succ_eq`)
with `Q` the full mass, and `Q_{n+1} - Q_n = U_{n+1}`.

**What it says.**  `C_n(1) = Q_n ~ U_∞ n` (the ratio density has a logarithmic singularity at
`u = 1`: the "neutral" coincidence `a_i = a'_i`, which has total weight exactly `3 · 1/3 = 1` per
level).  `DualCharL2Bounded` holds **iff** the weighted average of the ratio density over the
points `4^e` stays bounded (`dualCharL2Bounded_iff`), and it follows from a pointwise bound with
a logarithmic singularity at `1` (`RatioDensityLogBound` → `RatioDensityLinBound` →
`DualCharL2Bounded`).  The trivial bound `|C_n(u)| ≤ Q_n` gives `Q_{n+1} ≤ (5/3) Q_n`
(`fullMass_succ_succ_le`), the full-mass form of lap 26's `unitMass_succ_le`: the lap-26 gain is
exactly Cauchy–Schwarz on this identity, and every further gain must show that `φ_n` and
`φ_n(4^e ·)` decorrelate.

Numerics (numerical probe, lap 27; exact laws of `K_n mod 3^{n+1}`
computed on the cyclic unit group, control `Q_1 = 5` exactly and `Q_n − Q_{n-1} = U_n` from the
independent Fourier recursion): `U_n = 2, 1.429, 1.565, 1.289, 1.198, 1.200, 1.208, 1.220, 1.222,
1.2205, 1.2206, 1.2219, 1.2222, 1.2221` (`n = 1..14`).  Ratio density at `u = 4`: `1.784` at
`n = 8`, converging.  Maximum of the ratio density over `v_3(u − 1) = s`: `3.54, 5.45, 6.37,
7.90, 9.08, 10.10, 11.13, 12.28` (`s = 1..8`, `n = 8`), i.e. `≈ 1.22 s + 2.3`: one logarithmic
singularity, at `u = 1`, with coefficient `U_∞`.  The maximum for `s = 1` sits at `u = 7^{±1}`
and still creeps up (`2.00, 2.45, 2.83, 3.04, 3.21, 3.36, 3.46, 3.54`, increments shrinking by
`≈ 0.8`): the pair chain `(u, t) ↦ (u 2^{b-a}, 2^{-a}(t − 1 + u)/3)` sends `(7, 0)` to
`(7/2, 1/2)`, which is fixed by `a = b = 1` alone (both variables at the spike `−1/5` of
`K`), multiplier `3 · 2^{-2} = 3/4 < 1`: a bounded bump, not a singularity.  Every fixed point of
a single map `T_{a,b}` other than `(1, 0)` has multiplier `3 · 4^{-a} ≤ 3/4`, and `(1, 0)` is the
only point fixed by more than one map (`a = b` forced, then `t = (u − 1)/(3·2^a − 1)`).
-/

namespace NormalNumbers.CollatzMirror.Ratio

open Finset ComplexConjugate
open NormalNumbers.CollatzMirror NormalNumbers.CollatzMirror.L2Gain
open NormalNumbers.ConjecturePoolCollatzFourier

/-! ### Abstract part on `ZMod M` -/

section Abstract

variable {M : ℕ} [NeZero M]

/-- The multiplicative autocorrelation `Σ_z H(z) conj H(z u)`. -/
noncomputable def corr (H : ZMod M → ℂ) (u : ZMod M) : ℂ := ∑ z, H z * conj (H (z * u))

theorem norm_half_add_half_sq (p q : ℂ) :
    ‖(1 / 2 : ℂ) * p + (1 / 2 : ℂ) * q‖ ^ 2
      = (1 / 4) * ‖p‖ ^ 2 + (1 / 4) * ‖q‖ ^ 2 + (1 / 2) * (p * conj q).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

theorem sum_mul_unit (u : (ZMod M)ˣ) {β : Type*} [AddCommMonoid β] (F : ZMod M → β) :
    ∑ z, F (z * u) = ∑ z, F z :=
  Fintype.sum_equiv (Units.mulRight u) _ _ (fun _ => rfl)

theorem summable_corr_terms (H : ZMod M → ℂ) (z : ZMod M) :
    Summable fun a : ℕ => (1 / 2 : ℂ) ^ (a + 1) * (H z * conj (H (z * 2 ^ (a + 1)))) := by
  obtain ⟨B, hB⟩ := exists_bound H
  refine Summable.of_norm_bounded (summable_half_pow_succ.mul_right (B * B)) (fun a => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_half_complex, Complex.norm_conj]
  have h0 : 0 ≤ ‖H z‖ := norm_nonneg _
  gcongr
  · exact (norm_nonneg _).trans (hB z)
  · exact hB _
  · exact hB _

/-- `Σ_z H(z) conj (R H(z)) = Σ_{a ≥ 0} 2^{-(a+1)} C(2^{a+1})`. -/
theorem sum_mul_conj_rot (H : ZMod M → ℂ) :
    ∑ z, H z * conj (rot H z) = ∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) * corr H (2 ^ (a + 1)) := by
  have hc : ∀ a : ℕ, conj ((1 / 2 : ℂ) ^ (a + 1)) = (1 / 2 : ℂ) ^ (a + 1) := by
    intro a; rw [map_pow, map_div₀, map_one, map_ofNat]
  have h1 : ∀ z, H z * conj (rot H z)
      = ∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) * (H z * conj (H (z * 2 ^ (a + 1)))) := by
    intro z
    unfold rot
    rw [Complex.conj_tsum, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [map_mul, hc]; ring
  rw [sum_congr rfl (fun z _ => h1 z)]
  rw [← Summable.tsum_finsetSum (fun z _ => summable_corr_terms H z)]
  refine tsum_congr fun a => ?_
  unfold corr
  rw [mul_sum]

/-- **The `S`-identity.**  `3 Σ |R H|² = Σ |H|² + 2 Re Σ_{a≥0} 2^{-(a+1)} C(2^{a+1})`. -/
theorem three_mul_sum_rot_sq (u2 : (ZMod M)ˣ) (hu2 : (u2 : ZMod M) = 2) (H : ZMod M → ℂ) :
    3 * ∑ z, ‖rot H z‖ ^ 2
      = ∑ z, ‖H z‖ ^ 2 + 2 * (∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) * corr H (2 ^ (a + 1))).re := by
  rw [← sum_mul_conj_rot, Complex.re_sum]
  have key : ∑ z, ‖rot H z‖ ^ 2 = (1 / 4) * ∑ z, ‖H z‖ ^ 2 + (1 / 4) * ∑ z, ‖rot H z‖ ^ 2
      + (1 / 2) * ∑ z, (H z * conj (rot H z)).re := by
    have e2 := sum_mul_unit u2 (fun w => (1 / 4) * ‖H w‖ ^ 2 + (1 / 4) * ‖rot H w‖ ^ 2
        + (1 / 2) * (H w * conj (rot H w)).re)
    simp only [hu2] at e2
    calc ∑ z, ‖rot H z‖ ^ 2 = ∑ z, ((1 / 4) * ‖H (z * 2)‖ ^ 2 + (1 / 4) * ‖rot H (z * 2)‖ ^ 2
          + (1 / 2) * (H (z * 2) * conj (rot H (z * 2))).re) := by
          refine sum_congr rfl fun z _ => ?_
          rw [rot_eq, norm_half_add_half_sq]
      _ = _ := e2
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linarith

omit [NeZero M] in
theorem twist_iter' {L : ZMod M} {H : ZMod M → ℂ} (hH : ∀ z, H (z + L) = om * H z)
    (z : ZMod M) (m : ℕ) : H (z + L * m) = om ^ m * H z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show z + L * ((m + 1 : ℕ) : ZMod M) = (z + L * m) + L by push_cast; ring, hH, ih]
    ring

/-- **The odd autocorrelations vanish** for an `e(1/3)`-twisted function. -/
theorem corr_odd_eq_zero {L : ZMod M} {H : ZMod M → ℂ} (hH : ∀ z, H (z + L) = om * H z)
    (e : ℕ) : corr H (2 ^ (2 * e + 1)) = 0 := by
  set d := 2 * e + 1 with hd
  have hodd : ¬ Even d := by rw [hd]; exact Nat.not_even_iff_odd.mpr ⟨e, rfl⟩
  have hpow : om ^ (2 ^ d) = om ^ 2 := by rw [om_pow_two_pow, if_neg hodd]
  have hshift : corr H (2 ^ d) = om ^ 2 * corr H (2 ^ d) := by
    unfold corr
    have e := Fintype.sum_equiv (Equiv.addRight L)
      (fun z => H (z + L) * conj (H ((z + L) * 2 ^ d))) (fun z => H z * conj (H (z * 2 ^ d)))
      (fun _ => rfl)
    conv_lhs => rw [← e]
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have hsplit : (z + L) * 2 ^ d = z * 2 ^ d + L * ((2 ^ d : ℕ) : ZMod M) := by
      push_cast; ring
    rw [hsplit, twist_iter' hH, hH, hpow, map_mul, map_pow, conj_om]
    have h3 := om_pow_three
    calc om * H z * ((om ^ 2) ^ 2 * conj (H (z * 2 ^ d)))
        = om ^ 3 * om ^ 2 * (H z * conj (H (z * 2 ^ d))) := by ring
      _ = om ^ 2 * (H z * conj (H (z * 2 ^ d))) := by rw [h3, one_mul]
  have h0 : (1 - om ^ 2) * corr H (2 ^ d) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (sub_eq_zero.mp h).symm om_sq_ne_one
  · exact h

/-- **The trivial bound.**  `|C(u)| ≤ Σ |H|²` for a unit `u`. -/
theorem norm_corr_le (H : ZMod M → ℂ) (u : (ZMod M)ˣ) :
    ‖corr H u‖ ≤ ∑ z, ‖H z‖ ^ 2 := by
  unfold corr
  calc ‖∑ z, H z * conj (H (z * u))‖ ≤ ∑ z, ‖H z * conj (H (z * u))‖ := norm_sum_le _ _
    _ ≤ ∑ z, ((1 / 2) * ‖H z‖ ^ 2 + (1 / 2) * ‖H (z * u)‖ ^ 2) := by
        refine sum_le_sum fun z _ => ?_
        rw [norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖H z‖ - ‖H (z * u)‖)]
    _ = ∑ z, ‖H z‖ ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum,
          sum_mul_unit u (fun w => ‖H w‖ ^ 2)]
        ring

theorem norm_corr_le_bound (H : ZMod M → ℂ) {B : ℝ} (hB : ∀ w, ‖H w‖ ≤ B) (v : ZMod M) :
    ‖corr H v‖ ≤ ∑ z, ‖H z‖ * B := by
  unfold corr
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem summable_corr_pow (H : ZMod M → ℂ) :
    Summable fun a : ℕ => (1 / 2 : ℂ) ^ (a + 1) * corr H (2 ^ (a + 1)) := by
  obtain ⟨B, hB⟩ := exists_bound H
  refine Summable.of_norm_bounded (summable_half_pow_succ.mul_right (∑ z, ‖H z‖ * B)) (fun a => ?_)
  rw [norm_mul, norm_pow, norm_half_complex]
  exact mul_le_mul_of_nonneg_left (norm_corr_le_bound H hB _) (by positivity)

end Abstract

/-! ### Back to the dual Syracuse characteristic function -/

/-- **The multiplicative autocorrelation of `φ_n`**, `C_n(u) = Σ_{c < 3^{n+1}} φ_n(c) conj φ_n(c u)`:
the Haar-normalized density at `u` of the ratio `K_n / K'_n` of two independent copies modulo
`3^{n+1}`. -/
noncomputable def fullCorr (n u : ℕ) : ℂ :=
  ∑ c ∈ range (3 ^ (n + 1)), dualChar n c * conj (dualChar n (c * u))

theorem sum_range_eq_sum_zmod (n : ℕ) {β : Type*} [AddCommMonoid β] (g : ℕ → β) :
    ∑ c ∈ range (3 ^ (n + 1)), g c = ∑ z : ZMod (3 ^ (n + 1)), g z.val := by
  refine sum_nbij' (fun c => (c : ZMod (3 ^ (n + 1)))) (fun z => z.val) (fun _ _ => mem_univ _)
    (fun z _ => mem_range.mpr (ZMod.val_lt z))
    (fun c hc => ZMod.val_cast_of_lt (mem_range.mp hc)) (fun z _ => ZMod.natCast_zmod_val z)
    (fun c hc => by rw [ZMod.val_cast_of_lt (mem_range.mp hc)])

/-- `φ_n` as a function on `ZMod 3^{n+1}`. -/
noncomputable def Hn (n : ℕ) (z : ZMod (3 ^ (n + 1))) : ℂ := dualChar n z.val

theorem Hn_natCast (n c : ℕ) : Hn n (c : ZMod (3 ^ (n + 1))) = dualChar n c := by
  unfold Hn
  rw [ZMod.val_natCast, ← dualChar_mod]

theorem fullCorr_eq (n u : ℕ) : fullCorr n u = corr (Hn n) (u : ZMod (3 ^ (n + 1))) := by
  unfold fullCorr corr
  rw [sum_range_eq_sum_zmod]
  refine sum_congr rfl fun z _ => ?_
  have : z * (u : ZMod (3 ^ (n + 1))) = ((z.val * u : ℕ) : ZMod (3 ^ (n + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, Hn_natCast]
  rfl

theorem fullMass_eq_sum (n : ℕ) : fullMass n = ∑ z, ‖Hn n z‖ ^ 2 := by
  unfold fullMass
  rw [sum_range_eq_sum_zmod]
  rfl

/-- `Q_{n+1} = 3 Σ_{c < 3^{n+1}} |R φ_n(c)|²`. -/
theorem fullMass_succ_rot (n : ℕ) :
    fullMass (n + 1) = 3 * ∑ c ∈ range (3 ^ (n + 1)), ‖rotAvg n c‖ ^ 2 := by
  set M := 3 ^ (n + 1) with hM
  have hper : ∀ j x : ℕ, ‖rotAvg n (x + j * M)‖ ^ 2 = ‖rotAvg n x‖ ^ 2 := by
    intro j x; rw [hM, rotAvg_add_mul_pow]
  have hL : fullMass (n + 1) = ∑ c ∈ range (3 ^ (n + 2)), ‖rotAvg n c‖ ^ 2 := by
    unfold fullMass
    refine sum_congr rfl (fun c _ => ?_)
    rw [norm_dualChar_succ]
  rw [hL]
  have h3M : 3 ^ (n + 2) = M + M + M := by rw [hM, pow_succ]; ring
  rw [h3M, sum_range_add, sum_range_add]
  have e1 : ∑ x ∈ range M, ‖rotAvg n (M + x)‖ ^ 2 = ∑ x ∈ range M, ‖rotAvg n x‖ ^ 2 :=
    sum_congr rfl (fun x _ => by rw [add_comm, ← hper 1 x, one_mul])
  have e2 : ∑ x ∈ range M, ‖rotAvg n (M + M + x)‖ ^ 2 = ∑ x ∈ range M, ‖rotAvg n x‖ ^ 2 :=
    sum_congr rfl (fun x _ => by rw [show M + M + x = x + 2 * M by ring, hper])
  rw [e1, e2]
  ring

theorem rot_Hn (n : ℕ) (z : ZMod (3 ^ (n + 1))) : rot (Hn n) z = rotAvg n z.val := by
  unfold rotAvg rot
  refine tsum_congr fun a => ?_
  congr 1
  have : z * 2 ^ (a + 1) = ((z.val * 2 ^ (a + 1) : ℕ) : ZMod (3 ^ (n + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, Hn_natCast]

theorem Hn_twist (m : ℕ) (z : ZMod (3 ^ (m + 1 + 1))) :
    Hn (m + 1) (z + ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1 + 1)))) = om * Hn (m + 1) z := by
  have : z + ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1 + 1)))
      = ((z.val + 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1 + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, Hn_natCast, dualChar_add_pow]
  rfl

theorem summable_quarter_pow_succ : Summable (fun e : ℕ => (1 / 4 : ℝ) ^ (e + 1)) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem tsum_quarter_pow_succ : ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) = 1 / 3 := by
  have : ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) = (1 / 4) * ∑' e : ℕ, (1 / 4 : ℝ) ^ e := by
    rw [← tsum_mul_left]; congr 1; funext e; ring
  rw [this, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- **The ratio-density identity for the full mass.**  For `n ≥ 1`:
`Q_{n+1} = Q_n + 2 Σ_{e ≥ 1} 4^{-e} Re C_n(4^e)`. -/
@[blueprint (title := "Dual Syracuse collision mass: Q_(n+1) = Q_n + 2 sum_e 4^(-e) Re C_n(4^e) (ratio-density identity)")]
theorem fullMass_succ_succ_eq (m : ℕ) :
    fullMass (m + 2) = fullMass (m + 1)
      + 2 * ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * (fullCorr (m + 1) (4 ^ (e + 1))).re := by
  have hcop : Nat.Coprime 2 (3 ^ (m + 1 + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  set u2 := ZMod.unitOfCoprime 2 hcop
  have hu2 : (u2 : ZMod (3 ^ (m + 1 + 1))) = 2 :=
    (ZMod.coe_unitOfCoprime 2 hcop).trans (by norm_num)
  have h1 := three_mul_sum_rot_sq u2 hu2 (Hn (m + 1))
  have hrot : ∑ z, ‖rot (Hn (m + 1)) z‖ ^ 2
      = ∑ c ∈ range (3 ^ (m + 1 + 1)), ‖rotAvg (m + 1) c‖ ^ 2 := by
    rw [sum_range_eq_sum_zmod]
    refine sum_congr rfl fun z _ => ?_
    rw [rot_Hn]
  set f : ℕ → ℂ := fun a => (1 / 2 : ℂ) ^ (a + 1) * corr (Hn (m + 1)) (2 ^ (a + 1)) with hf
  have hs : Summable f := summable_corr_pow (Hn (m + 1))
  have hev : Summable fun k => f (2 * k) := hs.comp_injective (fun a b h => by omega)
  have hod : Summable fun k => f (2 * k + 1) := hs.comp_injective (fun a b h => by omega)
  have hsplit := tsum_even_add_odd hev hod
  have hzero : ∀ k, f (2 * k) = 0 := fun k => by
    simp only [hf]
    rw [corr_odd_eq_zero (Hn_twist m) k, mul_zero]
  have hodd : ∀ k, f (2 * k + 1)
      = (((1 / 4 : ℝ) ^ (k + 1) : ℝ) : ℂ) * fullCorr (m + 1) (4 ^ (k + 1)) := fun k => by
    simp only [hf]
    rw [fullCorr_eq]
    have e1 : (2 : ZMod (3 ^ (m + 1 + 1))) ^ (2 * k + 1 + 1)
        = ((4 ^ (k + 1) : ℕ) : ZMod (3 ^ (m + 1 + 1))) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; push_cast; norm_num
    have e2 : (1 / 2 : ℂ) ^ (2 * k + 1 + 1) = (((1 / 4 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; push_cast; norm_num
    rw [e1, e2]
  have hev0 : ∑' k, f (2 * k) = 0 := by
    rw [show (fun k => f (2 * k)) = fun _ => (0 : ℂ) from funext hzero, tsum_zero]
  have htot : ∑' a, f a = ∑' k, (((1 / 4 : ℝ) ^ (k + 1) : ℝ) : ℂ) * fullCorr (m + 1) (4 ^ (k + 1)) := by
    rw [← hsplit, hev0, zero_add]
    exact tsum_congr hodd
  have hre : (∑' a, f a).re = ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * (fullCorr (m + 1) (4 ^ (e + 1))).re := by
    rw [htot, Complex.re_tsum]
    · exact tsum_congr fun e => Complex.re_ofReal_mul _ _
    · exact hod.congr hodd
  have hF := fullMass_succ_rot (m + 1)
  rw [← hrot] at hF
  rw [fullMass_eq_sum (m + 1)]
  show fullMass (m + 1 + 1) = _
  rw [hF, h1, ← hre]

/-- **The ratio-density identity for the unit mass** (`n ≥ 1`):
`U_{n+1} = 2 Σ_{e ≥ 1} 4^{-e} Re C_n(4^e)`. -/
@[blueprint (title := "Dual Syracuse unit second moment = weighted ratio density: U_(n+1) = 2 sum_e 4^(-e) Re C_n(4^e)")]
theorem unitMass_succ_succ_eq (m : ℕ) :
    unitMass (m + 2)
      = 2 * ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * (fullCorr (m + 1) (4 ^ (e + 1))).re := by
  have h1 := fullMass_succ_succ_eq m
  have h2 : fullMass (m + 2) = unitMass (m + 2) + fullMass (m + 1) := fullMass_succ (m + 1)
  linarith

/-- The trivial bound `|C_n(u)| ≤ Q_n` for `3 ∤ u`. -/
theorem norm_fullCorr_le (n u : ℕ) (hu : Nat.Coprime u 3) : ‖fullCorr n u‖ ≤ fullMass n := by
  have hcop : Nat.Coprime u (3 ^ (n + 1)) := Nat.Coprime.pow_right _ hu
  rw [fullCorr_eq, fullMass_eq_sum]
  have := norm_corr_le (Hn n) (ZMod.unitOfCoprime u hcop)
  rwa [ZMod.coe_unitOfCoprime] at this

theorem coprime_four_pow (e : ℕ) : Nat.Coprime (4 ^ (e + 1)) 3 :=
  Nat.Coprime.pow_left _ (by norm_num)

theorem summable_corr_re (m : ℕ) :
    Summable fun e : ℕ => (1 / 4 : ℝ) ^ (e + 1) * (fullCorr (m + 1) (4 ^ (e + 1))).re := by
  refine Summable.of_norm_bounded (summable_quarter_pow_succ.mul_right (fullMass (m + 1)))
    (fun e => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  gcongr
  exact (Complex.abs_re_le_norm _).trans (norm_fullCorr_le _ _ (coprime_four_pow e))

/-- **`Q_{n+1} ≤ (5/3) Q_n`** for `n ≥ 1`: Cauchy–Schwarz on the ratio-density identity (the
full-mass form of `L2Gain.unitMass_succ_le`). -/
theorem fullMass_succ_succ_le (m : ℕ) : fullMass (m + 2) ≤ (5 / 3) * fullMass (m + 1) := by
  rw [fullMass_succ_succ_eq]
  have hle : ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * (fullCorr (m + 1) (4 ^ (e + 1))).re
      ≤ ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * fullMass (m + 1) := by
    refine Summable.tsum_le_tsum (fun e => ?_) (summable_corr_re m)
      (summable_quarter_pow_succ.mul_right _)
    gcongr
    exact (Complex.re_le_norm _).trans (norm_fullCorr_le _ _ (coprime_four_pow e))
  rw [tsum_mul_right, tsum_quarter_pow_succ] at hle
  linarith

/-- **`DualCharL2Bounded` is exactly a bounded weighted ratio density.** -/
@[blueprint (title := "DualCharL2Bounded iff the weighted ratio density sum_e 4^(-e) C_n(4^e) stays bounded")]
theorem dualCharL2Bounded_iff : DualCharL2Bounded ↔
    ∃ C : ℝ, ∀ m : ℕ, ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * (fullCorr (m + 1) (4 ^ (e + 1))).re ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / 2, fun m => ?_⟩
    have := hC (m + 2)
    rw [unitMass_succ_succ_eq] at this
    linarith
  · rintro ⟨C, hC⟩
    refine ⟨max (max (unitMass 0) (unitMass 1)) (2 * C), fun n => ?_⟩
    match n with
    | 0 => exact le_max_of_le_left (le_max_left _ _)
    | 1 => exact le_max_of_le_left (le_max_right _ _)
    | m + 2 =>
      refine le_max_of_le_right ?_
      rw [unitMass_succ_succ_eq]
      linarith [hC m]

/-- **Open (lap 27): the ratio density has a single logarithmic singularity, at `u = 1`.**
`|C_n(4^e)| ≤ C (1 + v_3(e))` for all `n` and `e ≥ 1` (`v_3(4^e − 1) = 1 + v_3(e)`).
Evidence (module docstring): the maximum of the ratio density over `v_3(u − 1) = s` is
`≈ 1.22 s + 2.3` for `s ≤ 8` at `n = 8`, coefficient `U_∞ ≈ 1.222` (the neutral coincidence,
total weight exactly `1` per level); the only other bump found (`u = 7^{±1}`) is the spike pair
`(7/2, 1/2)` of the pair chain with multiplier `3/4`.  Mechanism: none proved; it is a renewal
statement for the pair chain `(u, t) ↦ (u 2^{b-a}, 2^{-a}(t − 1 + u)/3)` (weight `3 · 2^{-a-b}`
on the constraint `t ≡ 1 − u (mod 3)`) with a unique neutral fixed point.  Implies
`DualCharL2Bounded` (`dualCharL2Bounded_of_log`). -/
def RatioDensityLogBound : Prop :=
  ∃ C : ℝ, ∀ n e : ℕ, ‖fullCorr n (4 ^ (e + 1))‖ ≤ C * (padicValNat 3 (e + 1) + 1)

/-- The weaker linear form, already sufficient. -/
def RatioDensityLinBound : Prop :=
  ∃ C : ℝ, ∀ n e : ℕ, ‖fullCorr n (4 ^ (e + 1))‖ ≤ C * (e + 1)

theorem padicValNat_three_le (e : ℕ) : padicValNat 3 (e + 1) ≤ e := by
  have h1 : 3 ^ padicValNat 3 (e + 1) ∣ e + 1 := pow_padicValNat_dvd
  have h2 : 3 ^ padicValNat 3 (e + 1) ≤ e + 1 := Nat.le_of_dvd (by omega) h1
  have h3 : padicValNat 3 (e + 1) < 3 ^ padicValNat 3 (e + 1) := Nat.lt_pow_self (by norm_num)
  omega

theorem ratioDensityLin_of_log (h : RatioDensityLogBound) : RatioDensityLinBound := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have h0 := hC 0 0
    have hv : padicValNat 3 (0 + 1) = 0 := by norm_num
    rw [hv] at h0
    norm_num at h0
    exact (norm_nonneg _).trans h0
  refine ⟨C, fun n e => (hC n e).trans ?_⟩
  have : (padicValNat 3 (e + 1) : ℝ) ≤ e := by exact_mod_cast padicValNat_three_le e
  gcongr

theorem le_half_pow (e : ℕ) : ((e : ℝ) + 1) * (1 / 4 : ℝ) ^ (e + 1) ≤ (1 / 2 : ℝ) ^ (e + 1) := by
  have hpow : ((e : ℝ) + 1) ≤ 2 ^ (e + 1) := by
    have : e + 1 < 2 ^ (e + 1) := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have hq : (1 / 4 : ℝ) ^ (e + 1) = (1 / 2) ^ (e + 1) * (1 / 2) ^ (e + 1) := by
    rw [← mul_pow]; norm_num
  rw [hq]
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ (e + 1) := by positivity
  calc ((e : ℝ) + 1) * ((1 / 2) ^ (e + 1) * (1 / 2) ^ (e + 1))
      = (((e : ℝ) + 1) * (1 / 2) ^ (e + 1)) * (1 / 2) ^ (e + 1) := by ring
    _ ≤ (2 ^ (e + 1) * (1 / 2) ^ (e + 1)) * (1 / 2) ^ (e + 1) := by gcongr
    _ = (1 / 2) ^ (e + 1) := by rw [← mul_pow]; norm_num

/-- **Edge: a linear ratio-density bound gives `DualCharL2Bounded`.** -/
theorem dualCharL2Bounded_of_lin (h : RatioDensityLinBound) : DualCharL2Bounded := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have h0 := hC 0 0
    norm_num at h0
    exact (norm_nonneg _).trans h0
  refine dualCharL2Bounded_iff.mpr ⟨C, fun m => ?_⟩
  calc ∑' e : ℕ, (1 / 4 : ℝ) ^ (e + 1) * (fullCorr (m + 1) (4 ^ (e + 1))).re
      ≤ ∑' e : ℕ, C * (1 / 2 : ℝ) ^ (e + 1) := by
        refine Summable.tsum_le_tsum (fun e => ?_) (summable_corr_re m)
          (summable_half_pow_succ.mul_left C)
        calc (1 / 4 : ℝ) ^ (e + 1) * (fullCorr (m + 1) (4 ^ (e + 1))).re
            ≤ (1 / 4 : ℝ) ^ (e + 1) * (C * (e + 1)) := by
              gcongr
              exact (Complex.re_le_norm _).trans (hC _ _)
          _ = C * (((e : ℝ) + 1) * (1 / 4 : ℝ) ^ (e + 1)) := by ring
          _ ≤ C * (1 / 2 : ℝ) ^ (e + 1) := by gcongr; exact le_half_pow e
    _ = C := by rw [tsum_mul_left, tsum_half_pow_succ, mul_one]

/-- **Edge: the logarithmic ratio-density bound gives `DualCharL2Bounded`.** -/
theorem dualCharL2Bounded_of_log (h : RatioDensityLogBound) : DualCharL2Bounded :=
  dualCharL2Bounded_of_lin (ratioDensityLin_of_log h)

end NormalNumbers.CollatzMirror.Ratio
