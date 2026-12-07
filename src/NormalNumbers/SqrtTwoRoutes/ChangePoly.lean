/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ChangeRecip

/-!
# `Ω(N^(1/d))` digit changes in `x / (P M)`, and every word in one `x / q`, all degrees 🧮

The all-degree signed-power route.

* `msum s = Σ_{e ∈ s} 2^e` for a multiset `s` of exponents; `V_add_msum`, `V_sub_msum`.
* `Rep z s`: `z = msum P - msum M` with `|P| + |M| ≤ s`.  Closed under `+`, `-`, `×`
  (`Rep_mul`: sizes multiply), powers, integer scalars, finite sums.  `V_of_Rep`: `V n ≤ 2 s`.
* `Rep_A`: `A = ⌊2^N y⌋` has `Rep A (changeCount y N + 2)` (the signed digits).
* `poly_error`: with `T = 2^N`, `u = T y`, `A ≤ u < A + 1`, `u ≤ T`:
  `|Σ e_i T^(D-i) (u^i - A^i)| ≤ D E T^(D-1)`, `E = Σ |e_i|`.
* **`changes_of_poly`**: `0 ≤ y < 1`, `Σ_{i ≤ D} e_i y^i = a / b` with `a / b` non-dyadic,
  `b < 2^L`: some `K` has `N ≤ K (changeCount y N + 1)^D` for every `N`.
  `Q = Σ e_i T^(D-i) A^i` has `Rep Q (E (ch+2)^D)`, and `Q / 2^((D-1)N)` is within `DE` of
  `⌊a 2^N / b⌋`, whose `V` is `≥ N / L` (`ChangeRecip.Bg_lower`).
* **`alg_changes`**: for irrational algebraic `x > 0` of degree `≤ d` there is a prime `P` such that
  every `M` with `x < P M` has `N ≤ K (changeCount (x / (P M)) N + 1)^d`.  (`P ∤ c₀`, the cleared
  minimal-polynomial constant, makes the constant `|c₀| / P` non-dyadic.)
* **`word_reciprocal_alg`**: for every binary word `W` and such `x`, one positive integer `q`
  has `κ T^(1/d) ≤ K · occCount (x / q) W (T + C)` at arbitrarily large `T`.

Weight.  The change bound is prior art in the scaled form: Kaneko, J. Aust. Math. Soc. 2010,
Theorem 1.1, gives `N^(1/D)`-order changes when a prime divides every nonconstant
minimal-polynomial coefficient but not the constant,
which is the shape of the rescaled `x / (P M)` proved here elementarily.  No unscaled all-degree
statement is claimed.  The word corollary is for `x / q` with `q` depending on
`W` (and on `x`); it does not give `q = 1`, and says nothing about a word in `x` itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.ChangePoly

open NormalNumbers TriplePin ChangeTransfer OnesTransfer QuadraticOnes ChangeSqrt ChangeRecip
  BBCPProof Polynomial
open scoped Classical

/-! ## `V` moves by at most the distance -/

lemma V_sub_le (n : ℕ) : ∀ e, V (n - e) ≤ V n + e := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rcases Nat.eq_zero_or_pos (n - e) with h | h
    · rw [show n - (e + 1) = 0 by omega, V_zero]; omega
    · have := (V_succ (n - (e + 1))).2
      rw [show n - (e + 1) + 1 = n - e by omega] at this
      omega

lemma V_near {m n c : ℕ} (h1 : m ≤ n + c) (h2 : n ≤ m + c) : V m ≤ V n + c := by
  rcases le_total n m with h | h
  · have := V_add_le n (m - n)
    rw [show n + (m - n) = m by omega] at this; omega
  · have := V_sub_le n (n - m)
    rw [show n - (n - m) = m by omega] at this; omega

/-! ## Sums of powers of two over a multiset of exponents -/

/-- `msum s = Σ_{e ∈ s} 2^e`. -/
def msum (s : Multiset ℕ) : ℕ := (s.map fun e => 2 ^ e).sum

@[simp] lemma msum_zero : msum 0 = 0 := by simp [msum]

@[simp] lemma msum_cons (a : ℕ) (s : Multiset ℕ) : msum (a ::ₘ s) = 2 ^ a + msum s := by
  simp [msum]

@[simp] lemma msum_add (s t : Multiset ℕ) : msum (s + t) = msum s + msum t := by simp [msum]

lemma msum_shift (a : ℕ) (s : Multiset ℕ) : msum (s.map (a + ·)) = 2 ^ a * msum s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp only [Multiset.map_cons, msum_cons, ih, pow_add]; ring

/-- Exponent multiset of a product. -/
def mprod (P Q : Multiset ℕ) : Multiset ℕ := P.bind fun e => Q.map (e + ·)

lemma msum_mprod (P Q : Multiset ℕ) : msum (mprod P Q) = msum P * msum Q := by
  induction P using Multiset.induction_on with
  | empty => simp [mprod]
  | cons a P ih =>
    simp only [mprod, Multiset.cons_bind, msum_add, msum_cons] at ih ⊢
    rw [ih, msum_shift]; ring

lemma card_mprod (P Q : Multiset ℕ) :
    Multiset.card (mprod P Q) = Multiset.card P * Multiset.card Q := by
  induction P using Multiset.induction_on with
  | empty => simp [mprod]
  | cons a P ih =>
    simp only [mprod, Multiset.cons_bind, Multiset.card_add, Multiset.card_map,
      Multiset.card_cons] at ih ⊢
    rw [ih]; ring

lemma V_add_msum (s : Multiset ℕ) : ∀ n, V (n + msum s) ≤ V n + 2 * Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => intro n; simp
  | cons a s ih =>
    intro n
    rw [msum_cons, Multiset.card_cons]
    have h1 := (V_add_pow a (n + msum s)).1
    have h2 := ih n
    rw [show n + (2 ^ a + msum s) = n + msum s + 2 ^ a by ring]
    omega

lemma V_sub_msum (s : Multiset ℕ) : ∀ n, msum s ≤ n → V (n - msum s) ≤ V n + 2 * Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => intro n _; simp
  | cons a s ih =>
    intro n hn
    rw [msum_cons] at hn
    rw [msum_cons, Multiset.card_cons]
    have hp : 0 < 2 ^ a := by positivity
    have h2 := ih n (by omega)
    have h1 := V_sub_pow (m := n - msum s) (e := a) (by omega)
    rw [show n - (2 ^ a + msum s) = n - msum s - 2 ^ a by omega]
    omega

/-! ## Signed representations -/

/-- `z = Σ_P 2^e - Σ_M 2^e` with at most `s` terms. -/
def Rep (z : ℤ) (s : ℕ) : Prop :=
  ∃ P M : Multiset ℕ, Multiset.card P + Multiset.card M ≤ s ∧ z = (msum P : ℤ) - msum M

lemma Rep.mono {z : ℤ} {s t : ℕ} (h : Rep z s) (hst : s ≤ t) : Rep z t := by
  obtain ⟨P, M, hc, hz⟩ := h; exact ⟨P, M, hc.trans hst, hz⟩

lemma Rep_zero : Rep 0 0 := ⟨0, 0, by simp, by simp⟩

lemma Rep_two_pow (k : ℕ) : Rep (2 ^ k) 1 := ⟨{k}, 0, by simp, by simp [msum]⟩

lemma Rep.add {z w : ℤ} {s t : ℕ} (h1 : Rep z s) (h2 : Rep w t) : Rep (z + w) (s + t) := by
  obtain ⟨P, M, hc, hz⟩ := h1
  obtain ⟨P', M', hc', hw⟩ := h2
  refine ⟨P + P', M + M', ?_, ?_⟩
  · simp only [Multiset.card_add]; omega
  · rw [hz, hw]; push_cast [msum_add]; ring

lemma Rep.neg {z : ℤ} {s : ℕ} (h : Rep z s) : Rep (-z) s := by
  obtain ⟨P, M, hc, hz⟩ := h
  exact ⟨M, P, by omega, by rw [hz]; ring⟩

lemma Rep.mul {z w : ℤ} {s t : ℕ} (h1 : Rep z s) (h2 : Rep w t) : Rep (z * w) (s * t) := by
  obtain ⟨P, M, hc, hz⟩ := h1
  obtain ⟨P', M', hc', hw⟩ := h2
  refine ⟨mprod P P' + mprod M M', mprod P M' + mprod M P', ?_, ?_⟩
  · simp only [Multiset.card_add, card_mprod]
    calc _ = (Multiset.card P + Multiset.card M) * (Multiset.card P' + Multiset.card M') := by ring
      _ ≤ s * t := Nat.mul_le_mul hc hc'
  · rw [hz, hw]; simp only [msum_add, msum_mprod]; push_cast; ring

lemma Rep.pow {z : ℤ} {s : ℕ} (h : Rep z s) (i : ℕ) : Rep (z ^ i) (s ^ i) := by
  induction i with
  | zero => simpa using Rep_two_pow 0
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma Rep.nsmul {z : ℤ} {s : ℕ} (h : Rep z s) (c : ℕ) : Rep (c * z) (c * s) := by
  induction c with
  | zero => simpa using Rep_zero
  | succ c ih =>
    have := ih.add h
    rw [show ((c + 1 : ℕ) : ℤ) * z = c * z + z by push_cast; ring,
      show (c + 1) * s = c * s + s by ring]
    exact this

lemma Rep.zsmul {z : ℤ} {s : ℕ} (h : Rep z s) (c : ℤ) : Rep (c * z) (c.natAbs * s) := by
  rcases Int.natAbs_eq c with hc | hc
  · have := h.nsmul c.natAbs; rwa [← hc] at this
  · have := (h.nsmul c.natAbs).neg; rwa [← neg_mul, ← hc] at this

lemma Rep.sum {ι : Type*} (S : Finset ι) (f : ι → ℤ) (s : ι → ℕ) (h : ∀ i ∈ S, Rep (f i) (s i)) :
    Rep (∑ i ∈ S, f i) (∑ i ∈ S, s i) := by
  induction S using Finset.induction_on with
  | empty => simpa using Rep_zero
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma V_of_Rep {n : ℕ} {s : ℕ} (h : Rep (n : ℤ) s) : V n ≤ 2 * s := by
  obtain ⟨P, M, hc, hz⟩ := h
  have e : n = msum P - msum M := by omega
  have hle : msum M ≤ msum P := by omega
  have h1 := V_sub_msum M (msum P) hle
  have h2 := V_add_msum P 0
  rw [zero_add, V_zero] at h2
  rw [e]; omega

/-! ## The signed digits of `A = ⌊2^N y⌋` -/

lemma msum_finset (S : Finset ℕ) (N : ℕ) :
    msum (S.val.map (N - ·)) = ∑ n ∈ S, 2 ^ (N - n) := by
  simp only [msum, Multiset.map_map, Function.comp_def]
  rw [Finset.sum_eq_multiset_sum]

lemma Rep_A (y : ℝ) (N : ℕ) : Rep (Acode y N : ℤ) (changeCount y N + 2) := by
  refine ⟨(Up y N).val.map (N - ·), (Dn y N).val.map (N - ·), ?_, ?_⟩
  · simp only [Multiset.card_map, Finset.card_val]; exact card_up_dn y N
  · rw [msum_finset, msum_finset]
    have := signed_identity y N
    omega

/-! ## The truncation error -/

lemma pow_sub_pow_le {v w T : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hwT : w ≤ T) (h1 : w - v ≤ 1) :
    ∀ j : ℕ, w ^ (j + 1) - v ^ (j + 1) ≤ (j + 1) * T ^ j := by
  have hT : 0 ≤ T := hv.trans (hvw.trans hwT)
  intro j
  induction j with
  | zero => simp; linarith
  | succ j ih =>
    have e : w ^ (j + 1 + 1) - v ^ (j + 1 + 1) = w * (w ^ (j + 1) - v ^ (j + 1)) +
        v ^ (j + 1) * (w - v) := by ring
    have h0 : 0 ≤ w ^ (j + 1) - v ^ (j + 1) := sub_nonneg.2 (pow_le_pow_left₀ hv hvw _)
    have hvT : v ^ (j + 1) ≤ T ^ (j + 1) := pow_le_pow_left₀ hv (hvw.trans hwT) _
    have t1 : w * (w ^ (j + 1) - v ^ (j + 1)) ≤ T * ((j + 1) * T ^ j) :=
      mul_le_mul hwT ih h0 hT
    have t2 : v ^ (j + 1) * (w - v) ≤ T ^ (j + 1) * 1 :=
      mul_le_mul hvT h1 (sub_nonneg.2 hvw) (by positivity)
    have e2 : T * ((j + 1) * T ^ j) = (j + 1) * T ^ (j + 1) := by ring
    rw [e]; push_cast; nlinarith

/-- `|Σ e_i T^(D-i) (u^i - A^i)| ≤ D E T^(D-1)`. -/
lemma poly_error {u A T : ℝ} (hA0 : 0 ≤ A) (hAu : A ≤ u) (hu1 : u - A ≤ 1) (huT : u ≤ T)
    {D : ℕ} (hD : 1 ≤ D) (e : ℕ → ℤ) :
    |∑ i ∈ Finset.range (D + 1), (e i : ℝ) * (T ^ (D - i) * (u ^ i - A ^ i))| ≤
      D * (∑ i ∈ Finset.range (D + 1), ((e i).natAbs : ℝ)) * T ^ (D - 1) := by
  have hT : 0 ≤ T := hA0.trans (hAu.trans huT)
  have hpt : ∀ i ∈ Finset.range (D + 1), T ^ (D - i) * (u ^ i - A ^ i) ≤ D * T ^ (D - 1) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp; positivity
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hb := pow_sub_pow_le hA0 hAu huT hu1 j
      have hsplit : T ^ (D - 1) = T ^ (D - (j + 1)) * T ^ j := by
        rw [← pow_add]; congr 1; omega
      have hjD : ((j : ℝ) + 1) ≤ D := by exact_mod_cast (by omega : j + 1 ≤ D)
      have hpos : 0 ≤ T ^ (D - (j + 1)) := by positivity
      have hTj : 0 ≤ T ^ j := by positivity
      calc T ^ (D - (j + 1)) * (u ^ (j + 1) - A ^ (j + 1))
          ≤ T ^ (D - (j + 1)) * ((j + 1) * T ^ j) := mul_le_mul_of_nonneg_left hb hpos
        _ = (j + 1) * T ^ (D - 1) := by rw [hsplit]; ring
        _ ≤ D * T ^ (D - 1) := mul_le_mul_of_nonneg_right hjD (by positivity)
  have hnn : ∀ i ∈ Finset.range (D + 1), 0 ≤ T ^ (D - i) * (u ^ i - A ^ i) := fun i _ =>
    mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_pow_left₀ hA0 hAu _))
  calc _ ≤ ∑ i ∈ Finset.range (D + 1), |(e i : ℝ) * (T ^ (D - i) * (u ^ i - A ^ i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (D + 1), ((e i).natAbs : ℝ) * (T ^ (D - i) * (u ^ i - A ^ i)) := by
        apply Finset.sum_congr rfl; intro i hi
        rw [abs_mul, abs_of_nonneg (hnn i hi), Nat.cast_natAbs, Int.cast_abs]
    _ ≤ ∑ i ∈ Finset.range (D + 1), ((e i).natAbs : ℝ) * (D * T ^ (D - 1)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (by positivity)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-! ## The change bound -/

lemma Acode_eq'' {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    (Acode y N : ℝ) = ⌊(2 : ℝ) ^ N * y⌋ := by
  rw [floor_code hy0 hy1]
  unfold Acode; push_cast
  apply Finset.sum_congr rfl; intro j _; ring

/-- **The core, for any signed representation of `A = ⌊2^N y⌋`.**  If `A` is a signed sum of at
most `s ≥ 1` powers of two, then `N ≤ L (2E + DE + 1) s^D`, `E = Σ |e_i|`.  The explicit constant
does not depend on `N`, `s` or on where the representation came from. -/
theorem changes_of_rep {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) {D : ℕ} (hD : 1 ≤ D) (e : ℕ → ℤ)
    {a b L : ℕ} (hb : 0 < b) (hL : b < 2 ^ L)
    (hrel : ∑ i ∈ Finset.range (D + 1), (e i : ℝ) * y ^ i = (a : ℝ) / b)
    (hnd : ∀ n, ¬ b ∣ a * 2 ^ n) {N s : ℕ} (hs : 1 ≤ s) (hR : Rep (Acode y N : ℤ) s) :
    N ≤ L * (2 * (∑ i ∈ Finset.range (D + 1), (e i).natAbs) +
      D * (∑ i ∈ Finset.range (D + 1), (e i).natAbs) + 1) * s ^ D := by
  set E : ℕ := ∑ i ∈ Finset.range (D + 1), (e i).natAbs
  set C : ℕ := 2 * E + D * E
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hL; omega
    · exact h
  set A := Acode y N
  set T : ℝ := (2 : ℝ) ^ N
  have hT1 : (1 : ℝ) ≤ T := one_le_pow₀ (by norm_num)
  set u : ℝ := T * y
  have hA := Acode_eq'' hy0 hy1 N
  have hlo : (A : ℝ) ≤ u := by rw [hA]; exact Int.floor_le _
  have hhi : u < (A : ℝ) + 1 := by rw [hA]; exact Int.lt_floor_add_one _
  have huT : u ≤ T := by
    have := mul_le_mul_of_nonneg_left hy1.le (by positivity : (0 : ℝ) ≤ T)
    simp only [u]; linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  -- the integer `Q`
  set Q : ℤ := ∑ i ∈ Finset.range (D + 1), e i * (2 ^ (N * (D - i)) * (A : ℤ) ^ i)
  have hRep : Rep Q (E * s ^ D) := by
    rw [show E * s ^ D = ∑ i ∈ Finset.range (D + 1), (e i).natAbs * s ^ D by
      rw [Finset.sum_mul]]
    refine (Rep.sum _ _ (fun i => (e i).natAbs * (1 * s ^ i)) fun i _ =>
      ((Rep_two_pow _).mul (hR.pow i)).zsmul (e i)).mono ?_
    apply Finset.sum_le_sum; intro i hi
    have := Finset.mem_range.1 hi
    rw [one_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQR : (Q : ℝ) = ∑ i ∈ Finset.range (D + 1), (e i : ℝ) * (T ^ (D - i) * (A : ℝ) ^ i) := by
    simp only [Q, T]; push_cast
    apply Finset.sum_congr rfl; intro i _; rw [pow_mul]
  -- the real identity `T^D (a/b) = Σ e_i T^(D-i) u^i`
  have hid : T ^ D * ((a : ℝ) / b) =
      ∑ i ∈ Finset.range (D + 1), (e i : ℝ) * (T ^ (D - i) * u ^ i) := by
    rw [← hrel, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
    have := Finset.mem_range.1 hi
    have hsp : T ^ D = T ^ (D - i) * T ^ i := by rw [← pow_add]; congr 1; omega
    simp only [u]; rw [hsp, mul_pow]; ring
  have herr := poly_error hA0 hlo (by linarith) huT hD e
  have hdiff : T ^ D * ((a : ℝ) / b) - Q =
      ∑ i ∈ Finset.range (D + 1), (e i : ℝ) * (T ^ (D - i) * (u ^ i - (A : ℝ) ^ i)) := by
    rw [hid, hQR, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  rw [← hdiff] at herr
  have hEcast : (∑ i ∈ Finset.range (D + 1), ((e i).natAbs : ℝ)) = (E : ℝ) := by
    simp only [E]; push_cast; rfl
  rw [hEcast] at herr
  -- set `G = 2^((D-1)N)`, `T^D = G T`
  set G : ℕ := 2 ^ (N * (D - 1))
  have hG : 0 < G := by positivity
  have hGR : (G : ℝ) = T ^ (D - 1) := by simp only [G, T]; push_cast; rw [pow_mul]
  have hTD : T ^ D = (G : ℝ) * T := by
    rw [hGR, ← pow_succ]; congr 1; omega
  -- `R = T a / b` and `Bg`
  set R : ℝ := T * a / b
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hBg1 : (Bg a b N : ℝ) ≤ R := by
    have h := Nat.div_mul_le_self (a * 2 ^ N) b
    have : ((Bg a b N : ℕ) : ℝ) * b ≤ a * T := by
      simp only [Bg, T]; exact_mod_cast h
    simp only [R]; rw [le_div_iff₀ hbR]; linarith
  have hBg2 : R < (Bg a b N : ℝ) + 1 := by
    have h := Nat.lt_mul_div_succ (a * 2 ^ N) hb
    have : (a : ℝ) * T < b * ((Bg a b N : ℕ) + 1) := by
      simp only [Bg, T]; exact_mod_cast h
    simp only [R]; rw [div_lt_iff₀ hbR]; linarith
  have hGT : (G : ℝ) * R = T ^ D * ((a : ℝ) / b) := by rw [hTD]; simp only [R]; ring
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have habs := abs_le.1 herr
  -- `Q / G` within `D E` of `R`
  have hQlo : (G : ℝ) * (R - D * E) ≤ Q := by
    rw [← hGR] at habs; nlinarith [habs.2]
  have hQhi : (Q : ℝ) ≤ (G : ℝ) * (R + D * E) := by
    rw [← hGR] at habs; nlinarith [habs.1]
  set Qn := Q.toNat
  set qd := Qn / G
  have hQn : (Q : ℝ) ≤ Qn := by exact_mod_cast Int.self_le_toNat Q
  have hq1 : Bg a b N ≤ qd + D * E := by
    have h := Nat.lt_mul_div_succ Qn hG
    have h' : (Qn : ℝ) < G * ((qd : ℝ) + 1) := by exact_mod_cast h
    have : (G : ℝ) * (Bg a b N) < G * ((qd : ℝ) + 1 + D * E) := by nlinarith
    have h3 : ((Bg a b N : ℕ) : ℝ) < ((qd + 1 + D * E : ℕ) : ℝ) := by
      push_cast; exact lt_of_mul_lt_mul_left this hGpos.le
    have := (Nat.cast_lt (α := ℝ)).1 h3
    omega
  have hq2 : qd ≤ Bg a b N + D * E := by
    rcases le_or_gt 0 Q with hQ0 | hQ0
    · have hQe : (Qn : ℝ) = Q := by exact_mod_cast Int.toNat_of_nonneg hQ0
      have h := Nat.div_mul_le_self Qn G
      have h' : (qd : ℝ) * G ≤ Qn := by exact_mod_cast h
      have : (G : ℝ) * qd < G * ((Bg a b N : ℝ) + 1 + D * E) := by nlinarith
      have h3 : ((qd : ℕ) : ℝ) < ((Bg a b N + 1 + D * E : ℕ) : ℝ) := by
        push_cast; exact lt_of_mul_lt_mul_left this hGpos.le
      have := (Nat.cast_lt (α := ℝ)).1 h3
      omega
    · have : Qn = 0 := Int.toNat_eq_zero.2 hQ0.le
      simp only [qd, this, Nat.zero_div]; omega
  have hV1 : V (Bg a b N) ≤ V qd + D * E := V_near hq1 hq2
  have hV2 : V qd ≤ V Qn := V_div_pow_le Qn _
  have hV3 : V Qn ≤ 2 * (E * s ^ D) := by
    rcases le_or_gt 0 Q with hQ0 | hQ0
    · have : ((Qn : ℕ) : ℤ) = Q := Int.toNat_of_nonneg hQ0
      exact V_of_Rep (this ▸ hRep)
    · have : Qn = 0 := Int.toNat_eq_zero.2 hQ0.le
      rw [this, V_zero]; omega
  have hlow := Bg_lower hb hL hnd N
  set X := s ^ D
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hDE : D * E ≤ D * E * X := Nat.le_mul_of_pos_right _ (by omega)
  have hq : N / L ≤ C * X := by
    have e1 : C * X = 2 * (E * X) + D * E * X := by simp only [C]; ring
    omega
  have hlt : N < L * (N / L + 1) := Nat.lt_mul_div_succ N hL0
  have h3 : L * (N / L + 1) ≤ L * (C * X + 1) := Nat.mul_le_mul_left L (by omega)
  have h4 : L ≤ L * X := Nat.le_mul_of_pos_right L (by omega)
  have e3 : L * (C + 1) * X = L * (C * X) + L * X := by ring
  have e4 : L * (C * X + 1) = L * (C * X) + L := by ring
  omega

/-- **`Ω(N^(1/D))` changes from a polynomial relation with non-dyadic constant.** -/
theorem changes_of_poly {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) {D : ℕ} (hD : 1 ≤ D) (e : ℕ → ℤ)
    {a b L : ℕ} (hb : 0 < b) (hL : b < 2 ^ L)
    (hrel : ∑ i ∈ Finset.range (D + 1), (e i : ℝ) * y ^ i = (a : ℝ) / b)
    (hnd : ∀ n, ¬ b ∣ a * 2 ^ n) :
    ∃ K : ℕ, ∀ N, N ≤ K * (changeCount y N + 1) ^ D := by
  set E : ℕ := ∑ i ∈ Finset.range (D + 1), (e i).natAbs
  refine ⟨L * (2 * E + D * E + 1) * 2 ^ D, fun N => ?_⟩
  have h := changes_of_rep hy0 hy1 hD e hb hL hrel hnd (by omega : 1 ≤ changeCount y N + 2)
    (Rep_A y N)
  have hsX : (changeCount y N + 2) ^ D ≤ 2 ^ D * (changeCount y N + 1) ^ D := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) D
  calc N ≤ L * (2 * E + D * E + 1) * (changeCount y N + 2) ^ D := h
    _ ≤ L * (2 * E + D * E + 1) * (2 ^ D * (changeCount y N + 1) ^ D) :=
        Nat.mul_le_mul_left _ hsX
    _ = _ := by ring

/-! ## Algebraic `x`: the rescaled `x / (P M)` -/

/-- **`Ω(N^(1/d))`-order changes in `x / (P M)` for irrational algebraic `x > 0`.**  There is a
prime `P` (not dividing the cleared constant term) such that for every `M` with `x < P M`,
`N ≤ K (changeCount (x / (P M)) N + 1)^d` for every `N`. -/
theorem alg_changes {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) {d : ℕ} {p : ℚ[X]} (hp : p ≠ 0)
    (hpd : p.natDegree ≤ d) (hpx : aeval x p = 0) :
    ∃ P : ℕ, P.Prime ∧ ∀ M : ℕ, x < P * M → ∃ K : ℕ, ∀ N,
      N ≤ K * (changeCount (x / ((P * M : ℕ) : ℝ)) N + 1) ^ d := by
  obtain ⟨hmon, hD2, hDd, hq0, hnrq⟩ := minpoly_data hx hp hpd hpx
  set q := minpoly ℚ x
  obtain ⟨cf, den, hden, -, hcf⟩ := cleared q hmon
  set D := q.natDegree
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hpoly : ∀ z : ℝ, aeval z q = 0 →
      ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * z ^ j = 0 := by
    intro z hz
    have hsum : ∑ j ∈ Finset.range (D + 1), (cf j : ℝ) * z ^ j =
        den * ∑ j ∈ Finset.range (D + 1), (q.coeff j : ℝ) * z ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      rw [hcf j (by have := Finset.mem_range.1 hj; omega)]; ring
    rw [hsum]
    have := aeval_eq_sum_range (p := q) z
    simp only [Rat.smul_def] at this
    rw [← this, hz, mul_zero]
  have hxr := hpoly x hq0
  -- the constant term is nonzero
  have hc0 : cf 0 ≠ 0 := by
    intro h0
    have h := hcf 0 (by omega)
    rw [h0, Int.cast_zero] at h
    have hq00 : (q.coeff 0 : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h1 | h1
      · exact h1
      · exact absurd h1 hdenR.ne'
    apply hnrq 0
    rw [← coeff_zero_eq_eval_zero]; exact_mod_cast hq00
  set c0 := (cf 0).natAbs
  have hc0pos : 0 < c0 := Int.natAbs_pos.2 hc0
  obtain ⟨P, hPge, hP⟩ := Nat.exists_infinite_primes (2 * c0 + 3)
  have hnd : ∀ n, ¬ P ∣ c0 * 2 ^ n := by
    intro n h
    rcases (Nat.Prime.dvd_mul hP).1 h with h1 | h1
    · have := Nat.le_of_dvd hc0pos h1; omega
    · have := Nat.le_of_dvd (by norm_num) (hP.dvd_of_dvd_pow h1); omega
  refine ⟨P, hP, fun M hM => ?_⟩
  have hPM : (0 : ℝ) < ((P * M : ℕ) : ℝ) := by
    have : (0 : ℝ) < (P : ℝ) * M := lt_trans hx0 hM
    push_cast; exact this
  set y := x / ((P * M : ℕ) : ℝ)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by
    rw [div_lt_one hPM]; push_cast; exact hM
  have hxy : x = (P : ℝ) * M * y := by simp only [y]; field_simp; push_cast; ring
  set σ : ℤ := if cf 0 < 0 then 1 else -1
  have hσ : (σ : ℝ) * (-(cf 0 : ℝ)) = (c0 : ℝ) := by
    simp only [σ, c0]
    split_ifs with h
    · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]; push_cast; ring
    · push Not at h
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast h)]; push_cast; ring
  set e : ℕ → ℤ := fun j => if j = 0 then 0 else σ * cf j * (P : ℤ) ^ (j - 1) * (M : ℤ) ^ j
  have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne_zero
  have hrel : ∑ j ∈ Finset.range (D + 1), (e j : ℝ) * y ^ j = (c0 : ℝ) / P := by
    rw [hxy] at hxr
    rw [Finset.sum_range_succ'] at hxr ⊢
    simp only [e, if_pos rfl, Int.cast_zero, add_zero, Nat.add_sub_cancel,
      Nat.succ_ne_zero, if_false, pow_zero, mul_one] at hxr ⊢
    have h1 : ∑ j ∈ Finset.range D, (cf (j + 1) : ℝ) * ((P : ℝ) * M * y) ^ (j + 1) = -cf 0 := by
      linarith
    have h2 : ∑ j ∈ Finset.range D, ((σ * cf (j + 1) * (P : ℤ) ^ j * (M : ℤ) ^ (j + 1) : ℤ) : ℝ) *
        y ^ (j + 1) = (σ : ℝ) / P * ∑ j ∈ Finset.range D,
          (cf (j + 1) : ℝ) * ((P : ℝ) * M * y) ^ (j + 1) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      push_cast; field_simp; ring
    rw [h2, h1, div_mul_eq_mul_div, hσ]
  have hd1 : 1 ≤ D := by omega
  obtain ⟨K, hK⟩ := changes_of_poly hy0 hy1 hd1 e hP.pos (Nat.lt_two_pow_self) hrel hnd
  exact ⟨K, fun N => (hK N).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hDd))⟩

/-! ## Every word in one `x / q` -/

/-- **Every binary word in one fixed `x / q`, `q` a positive integer, for every irrational
algebraic `x > 0` of degree `≤ d`.**  `κ T^(1/d) ≤ K · occCount (x / q) W (T + C)` at
arbitrarily large `T`, `K = (C + 1) · |menu k|`, `C = cC |W|`. -/
theorem word_reciprocal_alg (W : List ℕ) (hW : ∀ d ∈ W, d < 2) {x : ℝ} (hx : Irrational x)
    (hx0 : 0 < x) {d : ℕ} {p : ℚ[X]} (hp : p ≠ 0) (hpd : p.natDegree ≤ d) (hpx : aeval x p = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ q : ℕ, 0 < q ∧ ∀ T₀ : ℕ, ∃ T ≥ T₀,
      κ * (T : ℝ) ^ ((1 : ℝ) / d) ≤ ((cC W.length + 1) * (menu W.length).card : ℕ) *
        (ChangeTransfer.occCount (x / q) W (T + cC W.length) : ℝ) := by
  obtain ⟨-, hD2, hDd, -, -⟩ := minpoly_data hx hp hpd hpx
  have hd1 : 1 ≤ d := by omega
  obtain ⟨P, hP, hPM⟩ := alg_changes hx hx0 hp hpd hpx
  set k := W.length
  set H := cH k
  have hH := cH_pos k
  set M := cM k * (⌈x⌉₊ + 1)
  have hM : 0 < M := Nat.mul_pos (cM_pos k) (by omega)
  have hxM : x < P * M := by
    have h1 : x < ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil x]
    have h2 : ((⌈x⌉₊ + 1 : ℕ) : ℝ) ≤ ((P * M : ℕ) : ℝ) := by
      have : ⌈x⌉₊ + 1 ≤ P * M := by
        have hP1 : 1 ≤ P := hP.one_lt.le
        have hc1 : 1 ≤ cM k := cM_pos k
        calc ⌈x⌉₊ + 1 = 1 * (1 * (⌈x⌉₊ + 1)) := by ring
          _ ≤ P * (cM k * (⌈x⌉₊ + 1)) :=
            Nat.mul_le_mul hP1 (Nat.mul_le_mul hc1 le_rfl)
      exact_mod_cast this
    have := lt_of_lt_of_le h1 h2; push_cast at this; exact this
  obtain ⟨K, hK⟩ := hPM M hxM
  obtain ⟨κ, hκ, N₀, hch⟩ := pow_bound_to_rpow hd1 hK
  have hPMH : (0 : ℕ) < P * M * H := Nat.mul_pos (Nat.mul_pos hP.pos hM) hH
  set x' : ℝ := x / ((P * M * H : ℕ) : ℝ)
  have hx' : Irrational x' := hx.div_natCast hPMH.ne'
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hmul : (H : ℝ) * x' = x / ((P * M : ℕ) : ℝ) := by
    have h1 : ((P * M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hP.pos hM).ne'
    simp only [x']; push_cast at h1 ⊢; field_simp
  obtain ⟨o, ho, hfreq⟩ := fixed_multiplier W hW hx'
    (g := fun T => κ * (T : ℝ) ^ ((1 : ℝ) / d)) ⟨N₀, fun T hT => by rw [hmul]; exact hch T hT⟩
  have hod : o ∣ M := (menu_dvd ho).trans (Dvd.intro _ rfl)
  have ho0 : 0 < o := Nat.pos_of_dvd_of_pos hod hM
  set q := P * H * (M / o)
  have hqo : q * o = P * M * H := by
    simp only [q]; rw [mul_assoc, Nat.div_mul_cancel hod]; ring
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, zero_mul] at hqo; omega
  have hox : (o : ℝ) * x' = x / q := by
    have hc : ((P * M * H : ℕ) : ℝ) = (q : ℝ) * o := by exact_mod_cast hqo.symm
    have hoR : (o : ℝ) ≠ 0 := by exact_mod_cast ho0.ne'
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
    simp only [x']; rw [hc]; field_simp
  refine ⟨κ, hκ, q, hq0, fun T₀ => ?_⟩
  obtain ⟨T, hT, h⟩ := hfreq T₀
  rw [hox] at h
  exact ⟨T, hT, h⟩

end NormalNumbers.SqrtTwoRoutes.ChangePoly
