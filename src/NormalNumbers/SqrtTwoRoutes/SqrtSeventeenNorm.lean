/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic


/-!
# An exact integer reader for the binary digits of `√17` (split prime `2`)

A split-prime test.  In `ℚ(√17)` the prime `2` splits:
`p = (5 + √17)/2` and `p' = (5 - √17)/2` satisfy `p p' = 2` with `0 < p' < 3/4`.  The integer
sequences `A, B` (`X_(n+2) = 5 X_(n+1) - 2 X_n`, seeds `(2, 5)` and `(0, 1)`) satisfy
`A_n - √17 B_n = 2 p'^n`.  Multiplying by `2^n = (p p')^n` keeps the error at `(2p')^n → 0`.

* `pell_norms`: `A_n² - 17 B_n² = 4·2^n` and `C_n² - 17 D_n² = 4·(-2)^n` (the second pair from
  `r = (3 + √17)/2`, `r r' = -2`).
* `bracket`: at odd `n`, `2^n C_n/D_n < 2^n √17 < 2^n A_n/B_n`, each within `4 (3/4)^n`.
* **`integer_reader`**: for `0 < m ≤ 2^h` and `n ≥ 6(k + h + 1)`,
  `⌊m 2^(n+k) √17⌋ = (m 2^(n+k) A_n - 1) div B_n`.  So the `k`-bit word of `m √17` at position `n`
  is an integer quotient of recurrence terms reduced mod `2^k`, with no margin check.  For the
  seven-code menu (`k = 7`, `m ≤ 5`), `n ≥ 66` suffices.

**Weight: a working exact reader, a restatement and not a recurrence theorem.**  Exact readers
are generic: `floor_from_upper` works for any upper rational approximation, and the convergents of
any real quadratic number are recurrence terms, at an index proportional to `n`.  The norm-`2`
element only makes the index exactly `n`.  Splitting alone does not supply one: `2` splits in
`ℚ(√65)`, where `u² − 65v² = ±8` is impossible mod 5.
The open question is unchanged: a signed bias or forced residue of these quotients.  Neither
squaring nor numerics alone gives one.
-/

namespace NormalNumbers.SqrtTwoRoutes.SqrtSeventeenNorm

noncomputable def s : ℝ := Real.sqrt 17
noncomputable def p : ℝ := (5+s)/2
noncomputable def p' : ℝ := (5-s)/2
noncomputable def r : ℝ := (3+s)/2
noncomputable def r' : ℝ := (3-s)/2
noncomputable def u : ℝ := 4+s

theorem sq : s^2=17 := Real.sq_sqrt (by norm_num)
theorem size : 4 < s ∧ s < 9/2 := by
  have h := Real.sqrt_nonneg 17
  change 0 ≤ s at h
  constructor <;> nlinarith [sq]
theorem coupling : p*p'=2 ∧ r*r'= -2 ∧ u*(4-s)= -1 ∧ r=u*p' ∧ p*r=2*u := by
  unfold p p' r r' u
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith [sq]

def seq (t d a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n+2 => t*seq t d a b (n+1)-d*seq t d a b n

abbrev A (n : ℕ) := seq 5 2 2 5 n
abbrev B (n : ℕ) := seq 5 2 0 1 n
abbrev C (n : ℕ) := seq 3 (-2) 2 3 n
abbrev D (n : ℕ) := seq 3 (-2) 0 1 n

private theorem binet (t d : ℤ) (v w : ℝ) (h₁ : v+w=t) (h₂ : v*w=d) (n : ℕ) :
    (seq t d 2 t n : ℝ) = v^n+w^n ∧ (v-w)*(seq t d 0 1 n : ℝ) = v^n-w^n := by
  have hv : v^2 = t*v-d := by rw [← h₁, ← h₂]; ring
  have hw : w^2 = t*w-d := by rw [← h₁, ← h₂]; ring
  induction n using Nat.twoStepInduction with
  | zero => norm_num [seq]
  | one => simp [seq,h₁]
  | more n ih ih' =>
    simp only [seq,Int.cast_sub,Int.cast_mul]
    constructor
    · rw [ih'.1,ih.1,pow_add v n 2,pow_add w n 2,hv,hw,pow_succ,pow_succ]; ring
    · linear_combination (t:ℝ)*ih'.2 - (d:ℝ)*ih.2 - v^n*hv + w^n*hw

theorem pell_norms (n : ℕ) :
    A n ^ 2 - 17*B n ^ 2 = 4*(2:ℤ)^n ∧ C n ^ 2 - 17*D n ^ 2 = 4*(-2:ℤ)^n := by
  have core (t d : ℤ) (v w : ℝ) (h₁ : v+w=t) (h₂ : v*w=d) (hs : v-w=s) :
      seq t d 2 t n ^2-17*seq t d 0 1 n ^2=4*d^n := by
    obtain ⟨ha,hb⟩ := binet t d v w h₁ h₂ n
    rw [hs] at hb
    have hb' : s^2*(seq t d 0 1 n : ℝ)^2=(v^n-w^n)^2 := by rw [←mul_pow,hb]
    rw [sq] at hb'
    have he : (seq t d 2 t n : ℝ)^2-17*(seq t d 0 1 n : ℝ)^2=4*(d:ℝ)^n := by
      rw [ha,hb',←h₂,mul_pow]; ring
    exact_mod_cast he
  exact ⟨core 5 2 p p' (by unfold p p'; norm_num; ring) (by simpa using coupling.1)
      (by unfold p p';ring),
    core 3 (-2) r r' (by unfold r r';norm_num;ring) (by simpa using coupling.2.1)
      (by unfold r r';ring)⟩

private theorem denom_lower (t d : ℤ) (ht : (t=5 ∧ d=2) ∨ (t=3 ∧ d= -2)) (n : ℕ) :
    0 ≤ seq t d 0 1 n ∧ 2*seq t d 0 1 n ≤ seq t d 0 1 (n+1) := by
  induction n with
  | zero => norm_num [seq]
  | succ n ih =>
    change 0 ≤ seq t d 0 1 (n+1) ∧ 2*seq t d 0 1 (n+1) ≤ t*seq t d 0 1 (n+1)-d*seq t d 0 1 n
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

private theorem denom_pow (t d : ℤ) (ht : (t=5 ∧ d=2) ∨ (t=3 ∧ d= -2)) (k : ℕ) :
    (2:ℤ)^k ≤ seq t d 0 1 (k+1) := by
  induction k with
  | zero => norm_num [seq]
  | succ k ih =>
    have h := (denom_lower t d ht (k+1)).2
    rw [pow_succ]; omega

/-- Odd, synchronized exponents. The two directed rational approximations
enclose the actual binary phase before reduction modulo one. -/
theorem bracket (k : ℕ) :
    let n := 2*k+1
    let Y := (2:ℝ)^n
    Y * (C n / (D n : ℝ)) < Y*s ∧ Y*s < Y*(A n / (B n : ℝ)) ∧
    Y*s-Y*(C n / (D n : ℝ)) < 4*(3/4:ℝ)^n ∧
    Y*(A n / (B n : ℝ))-Y*s < 4*(3/4:ℝ)^n := by
  let n := 2*k+1
  have hB : (2:ℝ)^(2*k) ≤ B n := by exact_mod_cast denom_pow 5 2 (Or.inl ⟨rfl,rfl⟩) (2*k)
  have hD : (2:ℝ)^(2*k) ≤ D n := by exact_mod_cast denom_pow 3 (-2) (Or.inr ⟨rfl,rfl⟩) (2*k)
  have hp : 0 < p' ∧ p' < 3/4 := by unfold p'; constructor <;> linarith [size.1,size.2]
  have hr : 0 < -r' ∧ -r' < 3/4 := by unfold r'; constructor <;> linarith [size.1,size.2]
  have signs : (r')^n = -((-r')^n) := by rw [(show Odd n from ⟨k,rfl⟩).neg_pow,neg_neg]
  obtain ⟨ha,hb⟩ := binet 5 2 p p' (by unfold p p';norm_num;ring) (by simpa using coupling.1) n
  obtain ⟨hc,hd⟩ := binet 3 (-2) r r' (by unfold r r';norm_num;ring) (by simpa using coupling.2.1) n
  rw [show p-p'=s by unfold p p';ring] at hb
  rw [show r-r'=s by unfold r r';ring] at hd
  have b : (A n:ℝ)-s*B n = 2*(p')^n := by change (A n:ℝ)=_ at ha; linarith
  have d : s*D n-(C n:ℝ) = 2*(-r')^n := by rw [signs] at hc hd; change (C n:ℝ)=_ at hc; linarith
  have est (z : ℝ) (hz : 0 < z ∧ z < 3/4) (V : ℝ) (hV : (2:ℝ)^(2*k) ≤ V) :
      0 < (2:ℝ)^n*(2*z^n)/V ∧ (2:ℝ)^n*(2*z^n)/V < 4*(3/4:ℝ)^n := by
    have hV' : 0<V := lt_of_lt_of_le (by positivity) hV
    have hpow := pow_lt_pow_left₀ hz.2 hz.1.le (by dsimp [n];omega : n ≠ 0)
    constructor
    · exact div_pos (mul_pos (by positivity) (mul_pos (by norm_num) (pow_pos hz.1 _))) hV'
    · apply (div_lt_iff₀ hV').mpr
      have hu := mul_le_mul_of_nonneg_left hV (by positivity : (0:ℝ) ≤ 4*(3/4:ℝ)^n)
      have he : (2:ℝ)^n = 2^(2*k)*2 := by dsimp [n]; rw [pow_succ]
      rw [he]; nlinarith only [hu,mul_lt_mul_of_pos_left hpow (by positivity : (0:ℝ)<2^(2*k))]
  have hbpos : (B n:ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hB)
  have hdpos : (D n:ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hD)
  have upper : 2^n*(A n / (B n:ℝ)) - 2^n*s = 2^n*(2*(p')^n)/(B n) := by
    field_simp; linear_combination b
  have lower : 2^n*s - 2^n*(C n / (D n:ℝ)) = 2^n*(2*(-r')^n)/(D n) := by
    field_simp; linear_combination d
  obtain ⟨bl,bu⟩ := est p' hp _ hB
  obtain ⟨dl,du⟩ := est (-r') hr _ hD
  change _ < (2:ℝ)^n*s ∧ _ < _ ∧ _ < 4*(3/4:ℝ)^n ∧ _ < _
  exact ⟨by linarith only [lower,dl],by linarith only [upper,bl],
    lower.trans_lt du,upper.trans_lt bu⟩

private theorem floor_from_upper (x : ℝ) (K V : ℤ) (hV : 0 < V)
    (h : 0 < (K:ℝ)-V*x ∧ (K:ℝ)-V*x ≤ 1) : ⌊x⌋ = (K-1)/V := by
  let a := (K-1)/V
  have hd : a*V ≤ K-1 := Int.ediv_mul_le _ hV.ne'
  have hu : K-1 < (a+1)*V := Int.lt_ediv_add_one_mul_self _ hV
  have hl : (a:ℝ)*V ≤ (K:ℝ)-1 := by exact_mod_cast hd
  have hh : (K:ℝ) ≤ ((a:ℝ)+1)*V := by exact_mod_cast (show K ≤ (a+1)*V by omega)
  have hp : (0:ℝ)<V := by exact_mod_cast hV
  apply Int.floor_eq_iff.mpr
  change (a:ℝ) ≤ x ∧ x < (a:ℝ)+1
  constructor
  · apply le_of_mul_le_mul_right _ hp; linarith
  · apply lt_of_mul_lt_mul_right _ hp.le; linarith

private theorem error_budget (n k h m : ℕ) (hm : m ≤ 2^h)
    (hn : 6*(k+h+1) ≤ n) : (m:ℝ)*2^(k+1)*(2*p')^n ≤ 1 := by
  have h0 : 0 ≤ 2*p' := by unfold p'; linarith [size.2]
  have hs : (37/9:ℝ) < s := by nlinarith [sq, size.1]
  have h1 : 2*p' ≤ 8/9 := by unfold p'; linarith
  have h6 : (2*p')^6 ≤ (1/2:ℝ) :=
    (pow_le_pow_left₀ h0 h1 6).trans (by norm_num)
  have he : (2*p')^n ≤ (1/2:ℝ)^(k+h+1) := by
    calc _ ≤ (2*p')^(6*(k+h+1)) := pow_le_pow_of_le_one h0 (by linarith) hn
      _ = ((2*p')^6)^(k+h+1) := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h6 _
  have hm' : (m:ℝ) ≤ 2^h := by exact_mod_cast hm
  have hb : (m:ℝ)*2^(k+1) ≤ 2^(k+h+1) := by
    rw [show k+h+1=h+(k+1) by omega,pow_add (2:ℝ) h (k+1)]
    exact mul_le_mul_of_nonneg_right hm' (by positivity)
  calc _ ≤ (2:ℝ)^(k+h+1)*(1/2:ℝ)^(k+h+1) :=
      mul_le_mul hb he (pow_nonneg h0 _) (by positivity)
    _ = 1 := by rw [←mul_pow]; norm_num

/-- For a multiplier of at most h bits in the sense m ≤ 2^h, the integer
quotient reads through the next k bits at exponent n. Taking the answer
modulo 2^k gives the k-bit word. No margin or coprimality test is needed. -/
theorem integer_reader (n k h m : ℕ) (hm0 : 0 < m) (hm : m ≤ 2^h)
    (hn : 6*(k+h+1) ≤ n) :
    ⌊(m:ℝ)*2^(n+k)*s⌋ = ((m:ℤ)*2^(n+k)*A n-1)/B n := by
  have hn0 : n = (n-1)+1 := by omega
  have hB : 0 < B n := by
    have h := denom_pow 5 2 (Or.inl ⟨rfl,rfl⟩) (n-1)
    rw [← hn0] at h
    exact lt_of_lt_of_le (by positivity) h
  have hp : 0 < p' := by unfold p'; linarith [size.2]
  obtain ⟨ha,hb⟩ := binet 5 2 p p' (by unfold p p';norm_num;ring) (by simpa using coupling.1) n
  rw [show p-p'=s by unfold p p';ring] at hb
  have hA : (A n:ℝ)-s*B n = 2*p'^n := by change (A n:ℝ)=_ at ha; linarith
  apply floor_from_upper _ _ _ hB
  push_cast
  have he : (m:ℝ)*2^(n+k)*A n-(B n:ℝ)*(m*2^(n+k)*s) =
      (m:ℝ)*2^(k+1)*(2*p')^n := by
    rw [mul_pow,pow_succ,pow_add]; linear_combination (m:ℝ)*2^n*2^k*hA
  rw [he]
  exact ⟨by positivity,error_budget n k h m hm hn⟩

end NormalNumbers.SqrtTwoRoutes.SqrtSeventeenNorm

