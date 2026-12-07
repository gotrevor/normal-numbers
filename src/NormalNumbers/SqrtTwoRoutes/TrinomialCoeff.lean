/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.InvWords

/-!
# Trinomial family: the Fuss–Catalan coefficient `C_r` is `2^j q⁻¹` in the `2`-adics

Read `../../../MAZE.md` (row "Trinomial family: 2-adic inverse words").

For the small root of `X^d - 4X + 2`, `d = 2^j`, the series has the
Fuss–Catalan coefficient `C_r = B(r,1) = binom(d r, r) - (d - 1) binom(d r, r - 1)`.  At
`r = q + 1`, `q = 3^a`:

* `fc_identity`: `q C_r = d binom(d r - 1, q - 1)` (Pascal-free: two absorption identities);
* `choose_before_multiple`: `binom(n, m) = (-1)^m` in
  `ZMod 2^L` once `m < 2^(J+1)` and `2^(J+L) ∣ n + 1`;
* `coeff_inv`: so `C_r = 2^j c` with `q c ≡ 1 (mod 2^L)` whenever `3^a - 1 < 2^(J+1)` and
  `J + L ≤ j`;
* `coeff_words`: with `InvWords.inv_words`, every binary word `w` with `3 · 2^|w| < 3^(a-1)` occurs
  among bits `j .. j + L - 1` of `C_r` (most significant first) once `L > 2 · 3^(a-1) + |w|`.

**POSITIVE (exact coefficient arithmetic, fixed family).**  The floor bridge (bits of the
root are bits of `C_r` modulo `2^(d+1)`) is separate; nothing here is about a single fixed root.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrinomialCoeff

/-! ## The binomial congruence -/

private theorem choose_dvd (n k L J : ℕ) (hk : k+1 < 2^(J+1))
    (hn : 2^(J+L) ∣ n+1) : 2^L ∣ (n+1).choose (k+1) := by
  obtain ⟨a,b,hodd,hab⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero k)
  have hb : 0 < b := by cases b with | zero => simp at hab | succ => omega
  have ha : a ≤ J := by
    have hpow : 2^a ≤ k+1 := by rw [show k+1=2^a*b from hab]; exact Nat.le_mul_of_pos_right _ hb
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (by omega : J+1≤a)
    omega
  have hdiv : 2^a*2^L ∣ (n+1).choose (k+1)*(k+1) := by
    rw [← Nat.add_one_mul_choose_eq, ←pow_add]
    exact (pow_dvd_pow 2 (by omega : a+L≤J+L)).trans (hn.trans (Nat.dvd_mul_right _ _))
  let c := (n+1).choose (k+1)
  change 2^a*2^L ∣ c*(k+1) at hdiv
  change 2^L ∣ c
  rw [show k+1=2^a*b from hab, show c*(2^a*b) = 2^a*(b*c) by ring] at hdiv
  have hbc : 2^L ∣ b*c := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^a) hdiv
  exact (hodd.coprime_two_left.pow_left L).dvd_of_dvd_mul_left hbc

/-- For small m, the binomial coefficient read near a multiple of 2^(L+J)
is (-1)^m modulo 2^L. Only logarithmic guard precision in m is needed. -/
theorem choose_before_multiple (n m L J : ℕ) (hm : m < 2^(J+1))
    (hn : 2^(J+L) ∣ n+1) :
    (n.choose m : ZMod (2^L)) = (-1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd := choose_dvd n m L J hm hn
    have hz : ((n+1).choose (m+1) : ZMod (2^L)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.choose_succ_succ',Nat.cast_add,ih (by omega)] at hz
    rw [pow_succ]
    linear_combination hz

/-! ## The Fuss–Catalan coefficient -/

/-- `C_r = binom(d r, r) - (d - 1) binom(d r, r - 1)` (`B(r, 1)`). -/
def C (d r : ℕ) : ℤ := (Nat.choose (d * r) r : ℤ) - ((d : ℤ) - 1) * Nat.choose (d * r) (r - 1)

/-- **The identity** `(s + 1) C_(s+2) = d binom(d (s+2) - 1, s)`. -/
theorem fc_identity (d s : ℕ) (hd : 1 ≤ d) :
    ((s : ℤ) + 1) * C d (s + 2) = d * Nat.choose (d * (s + 2) - 1) s := by
  set n := d * (s + 2) - 1
  have hN : d * (s + 2) = n + 1 := by
    have : 2 ≤ d * (s + 2) := le_trans (by omega) (Nat.mul_le_mul_right (s + 2) hd)
    omega
  have hns : s ≤ n := by
    have : s + 2 ≤ d * (s + 2) := le_trans (by omega) (Nat.mul_le_mul_right (s + 2) hd)
    omega
  unfold C
  rw [hN, show s + 2 - 1 = s + 1 by omega]
  have h1 := Nat.add_one_mul_choose_eq n s
  have h2 := Nat.add_one_mul_choose_eq n (s + 1)
  have h3 := Nat.choose_succ_right_eq n s
  have h1' : ((n : ℤ) + 1) * n.choose s = (n + 1).choose (s + 1) * ((s : ℤ) + 1) := by
    exact_mod_cast h1
  have h2' : ((n : ℤ) + 1) * n.choose (s + 1) = (n + 1).choose (s + 2) * ((s : ℤ) + 2) := by
    exact_mod_cast h2
  have h3' : (n.choose (s + 1) : ℤ) * ((s : ℤ) + 1) = n.choose s * ((n : ℤ) - s) := by
    rw [← Nat.cast_sub hns]; exact_mod_cast h3
  have hNz : ((n : ℤ) + 1) = d * ((s : ℤ) + 2) := by exact_mod_cast hN.symm
  have hs2 : ((s : ℤ) + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hs2
  linear_combination ((n : ℤ) + 1) * h3' - ((s : ℤ) + 1) * h2'
    + ((s : ℤ) + 2) * ((d : ℤ) - 1) * h1' + (n.choose s : ℤ) * ((n : ℤ) + 2) * hNz

/-- **`C_r = 2^j c` with `q c ≡ 1 (mod 2^L)`**, `r = q + 1`, `q = 3^a`, `d = 2^j`, once
`3^a - 1 < 2^(J+1)` and `J + L ≤ j`. -/
theorem coeff_inv (a j J L : ℕ) (hJ : 3 ^ a - 1 < 2 ^ (J + 1)) (hjL : J + L ≤ j) :
    ∃ c : ℕ, C (2 ^ j) (3 ^ a + 1) = 2 ^ j * c ∧ 3 ^ a * c % 2 ^ L = 1 % 2 ^ L := by
  set s := 3 ^ a - 1
  have h3 : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hs : 3 ^ a + 1 = s + 2 := by omega
  have hid := fc_identity (2 ^ j) s Nat.one_le_two_pow
  rw [← hs, show (s : ℤ) + 1 = ((3 ^ a : ℕ) : ℤ) by
    simp only [s]; push_cast [Nat.cast_sub h3]; ring] at hid
  set n := 2 ^ j * (3 ^ a + 1) - 1
  set b := n.choose s
  -- `2^j` divides `C`
  have hdvd : (2 ^ j : ℤ) ∣ C (2 ^ j) (3 ^ a + 1) := by
    have hcop : IsCoprime ((2 : ℤ) ^ j) ((3 : ℤ) ^ a) := by
      apply IsCoprime.pow
      exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
    refine hcop.dvd_of_dvd_mul_left ⟨b, ?_⟩
    push_cast at hid; rw [hid]
  obtain ⟨c', hc'⟩ := hdvd
  have hcb : (3 : ℤ) ^ a * c' = b := by
    rw [hc'] at hid; push_cast at hid
    have h2 : (2 : ℤ) ^ j ≠ 0 := by positivity
    apply mul_left_cancel₀ h2
    linear_combination hid
  have hc0 : 0 ≤ c' := by
    by_contra h; push Not at h
    have : (3 : ℤ) ^ a * c' < 0 := mul_neg_of_pos_of_neg (by positivity) h
    have : (0 : ℤ) ≤ b := by positivity
    linarith
  refine ⟨c'.toNat, by rw [hc', Int.toNat_of_nonneg hc0], ?_⟩
  -- `b ≡ 1 (mod 2^L)`
  have hb : (b : ZMod (2 ^ L)) = 1 := by
    have h := choose_before_multiple n s L J hJ (by
      rw [show n + 1 = 2 ^ j * (3 ^ a + 1) by
        have : 1 ≤ 2 ^ j * (3 ^ a + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        omega]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 hjL) _)
    rw [h]
    have hev : Even s := by
      have : Odd (3 ^ a) := Odd.pow (by decide)
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by omega⟩
    exact hev.neg_one_pow
  have hbN : (3 ^ a * c'.toNat : ℕ) = b := by
    have : ((3 ^ a * c'.toNat : ℕ) : ℤ) = b := by
      push_cast; rw [Int.toNat_of_nonneg hc0]; exact hcb
    exact_mod_cast this
  rw [← ZMod.natCast_eq_natCast_iff', hbN, hb, Nat.cast_one]

theorem bit_mod' (x e L : ℕ) (he : e < L) : x % 2 ^ L / 2 ^ e % 2 = x / 2 ^ e % 2 := by
  have h : 2 ^ L = 2 ^ e * 2 ^ (L - e) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 2 (by omega)

/-- **POSITIVE (every word in the coefficient).**  For `q = 3^a` with `3 · 2^|w| < 3^(a-1)`, any
`J` with `3^a - 1 < 2^(J+1)`, `L > 2 · 3^(a-1) + |w|` and `j ≥ J + L`: `C_(q+1) = 2^j c` and `w`
occurs among the low `L` bits of `c`, read most significant first. -/
theorem coeff_words (a j J L : ℕ) (w : List ℕ) (hw : ∀ d ∈ w, d < 2)
    (hq : 3 * 2 ^ w.length < 3 ^ (a - 1)) (hJ : 3 ^ a - 1 < 2 ^ (J + 1)) (hjL : J + L ≤ j)
    (hL : 2 * 3 ^ (a - 1) + w.length < L) :
    ∃ c : ℕ, C (2 ^ j) (3 ^ a + 1) = 2 ^ j * c ∧
      ∃ p, p + w.length < L ∧ ∀ i (hi : i < w.length), c / 2 ^ (L - 1 - (p + i)) % 2 = w[i] := by
  obtain ⟨c, hc, hinv⟩ := coeff_inv a j J L hJ hjL
  refine ⟨c, hc, ?_⟩
  have h1 : 1 % 2 ^ L = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hN : 3 ^ a * (c % 2 ^ L) % 2 ^ L = 1 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    hinv, h1]
  obtain ⟨p, hp, hbits⟩ := InvWords.inv_words a w hw hq L (c % 2 ^ L) hL
    (Nat.mod_lt _ (by positivity)) hN
  refine ⟨p, hp, fun i hi => ?_⟩
  rw [← bit_mod' c _ L (by omega)]
  exact hbits i hi

end NormalNumbers.SqrtTwoRoutes.TrinomialCoeff
