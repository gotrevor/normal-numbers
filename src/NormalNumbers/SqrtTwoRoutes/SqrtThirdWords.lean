/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SqrtThirdLag
import NormalNumbers.SqrtTwoRoutes.MenuCoverWord

/-!
# Every finite word in `√2` from one signed penalty premise, at every odd width

The general form of `SqrtThirdLag`.  `z = √2 / 3`.

* **`lag_odd`** (unconditional): for every ODD `k` there is `K` with
  `N ≤ K (lagc (dg z) k N + 1)^2` for every `N`.  With `H = 2^k - 1` and `a = ⌊H z⌋`,
  `y = H z - a` satisfies `y^2 + 2 a y = (2 H^2 - 9 a^2) / 9`, and `3 ∤ 2 H^2` because
  `2^k ≡ 2 (mod 3)` for odd `k` (`three_not_dvd`).  Then `ChangePoly.changes_of_poly` and
  `SqrtThirdLag.changes_le_lag` (`lag_of_changes`).
* `pen_eq`: the signed penalty is exactly `Pen_w N = N + sg(w) S_top N - 2^k occ_w N`, so the
  premise below is an occurrence statement at scale `o(√N)`, one-sided, along one sequence.
* `SmallPen x k w` (OPEN): for every `C` some `N` has `C (max(Pen_w N, 0) + C) ≤ √N`;
  `unbounded_of_lag` combines it with any `√N` lag bound.
* `pull_gen`: for any `m`, if `3 u ≡ W (mod 2^m)` and the `(m+2)`-bit window of `z` at
  `n` is `4 u` (the bits of `u`, then `00`), the `m`-bit window of `√2 = 3 z` at `n` is `W`.
* **`sqrt_two_odd`**: for a binary word `w` of ODD length `m`, `SmallPen z (m+2) (lift w)` (with
  `u = ((2^m + 1)/3 · W) mod 2^m`, `W` the value of `w`) makes `w` recur in `√2`.
  `sqrt_two_even` handles even length through the extension `w ++ [0]`.

`inv3 5 = 11`, so at `m = 5` the lift is `SqrtThirdLag.lift`.  Known-answer check
(`experiments/sqrt_third_lag/pull_check.py`, numerics): for odd `m ≤ 11` every `u00` window of
`z` in the first `2 · 10^5` digits gives `3u mod 2^m` in `√2`; the control `u = W` fails at
tens of thousands of starts for `m ≥ 3`.

The arithmetic leg is unconditional at every odd width; every statement about the words of `√2`
is conditional on `SmallPen` for one lift per word, and that premise is open.
-/

namespace NormalNumbers.SqrtTwoRoutes.SqrtThirdWords

open NormalNumbers TriplePin TwoFrequency EightBridge ChangeTransfer TripleParity ChangePoly
open SqrtThirdLag MenuCount MenuCoverWord ParityWords

/-! ## The lag leg at every odd width -/

/-- Any `√N` change bound for `(2^k - 1) x` gives a `√N` lag-`k` bound for `x`. -/
theorem lag_of_changes {x : ℝ} {k K : ℕ}
    (hK : ∀ N, N ≤ K * (changeCount (((2 : ℝ) ^ k - 1) * x) N + 1) ^ 2) :
    ∃ K' : ℕ, ∀ N, N ≤ K' * (lagc (dg x) k N + 1) ^ 2 := by
  refine ⟨4 * K + 1, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h1 := hK M
  have h2 := changes_le_lag x k M
  set l := lagc (dg x) k (M + 1)
  have h3 : (changeCount (((2 : ℝ) ^ k - 1) * x) M + 1) ^ 2 ≤ 4 * (l + 1) ^ 2 := by
    have : changeCount (((2 : ℝ) ^ k - 1) * x) M + 1 ≤ 2 * (l + 1) := by omega
    calc _ ≤ (2 * (l + 1)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = _ := by ring
  have h4 : 1 ≤ (l + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc M + 1 ≤ K * (4 * (l + 1) ^ 2) + 1 := by
        have := Nat.mul_le_mul_left K h3; omega
    _ ≤ _ := by nlinarith

theorem three_not_dvd {k : ℕ} (hk : Odd k) : ¬ 3 ∣ 2 ^ k - 1 := by
  obtain ⟨j, rfl⟩ := hk
  have h4 : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have e : 2 ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [e]
  omega

/-- **`√N` changes of `(2^k - 1) √2 / 3` for every odd `k`.** -/
theorem changes_odd {k : ℕ} (hk : Odd k) :
    ∃ K : ℕ, ∀ N, N ≤ K * (changeCount (((2 : ℝ) ^ k - 1) * z) N + 1) ^ 2 := by
  set H : ℕ := 2 ^ k - 1
  have hH1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hH : ((2 : ℝ) ^ k - 1) = (H : ℝ) := by
    simp only [H]; rw [Nat.cast_sub hH1]; push_cast; ring
  have hz0 : 0 ≤ (H : ℝ) * z := by unfold z; positivity
  set a : ℕ := ⌊(H : ℝ) * z⌋₊
  set y : ℝ := (H : ℝ) * z - a
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le hz0)
  have hy1 : y < 1 := by have := Nat.lt_floor_add_one ((H : ℝ) * z); simp only [y]; linarith
  have hsq : ((H : ℝ) * z) ^ 2 = 2 * (H : ℝ) ^ 2 / 9 := by
    unfold z; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have ha : 9 * a ^ 2 ≤ 2 * H ^ 2 := by
    have h1 : (a : ℝ) ≤ (H : ℝ) * z := Nat.floor_le hz0
    have h2 : (a : ℝ) ^ 2 ≤ ((H : ℝ) * z) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have : (9 * a ^ 2 : ℝ) ≤ 2 * H ^ 2 := by rw [hsq] at h2; linarith
    exact_mod_cast this
  set A : ℕ := 2 * H ^ 2 - 9 * a ^ 2
  have hA : (A : ℝ) = 2 * (H : ℝ) ^ 2 - 9 * (a : ℝ) ^ 2 := by
    simp only [A]; rw [Nat.cast_sub ha]; push_cast; ring
  have hnd : ∀ n, ¬ 9 ∣ A * 2 ^ n := by
    intro n hd
    have h3 : 3 ∣ A * 2 ^ n := dvd_trans (by norm_num) hd
    have hA3 : 3 ∣ A := by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
      · exact h
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; norm_num at this
    have h2H : 3 ∣ 2 * H ^ 2 := by
      have e : 2 * H ^ 2 = A + 3 * (3 * a ^ 2) := by simp only [A]; omega
      rw [e]; exact dvd_add hA3 (dvd_mul_right _ _)
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h2H with h | h
    · norm_num at h
    · exact three_not_dvd hk (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
  obtain ⟨K, hK⟩ := changes_of_poly hy0 hy1 (D := 2) (by norm_num)
    (fun i => if i = 1 then 2 * (a : ℤ) else if i = 2 then 1 else 0) (a := A) (b := 9) (L := 4)
    (by norm_num) (by norm_num) (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      rw [hA]
      have e : y + a = (H : ℝ) * z := by simp only [y]; ring
      have : (y + a) ^ 2 = 2 * (H : ℝ) ^ 2 / 9 := by rw [e, hsq]
      linarith) hnd
  refine ⟨K, fun N => ?_⟩
  have e : ((2 : ℝ) ^ k - 1) * z = y + ((a : ℤ) : ℝ) := by rw [hH]; simp only [y]; push_cast; ring
  have hc : changeCount (((2 : ℝ) ^ k - 1) * z) N = changeCount y N := by
    unfold changeCount; simp only [e, SixLimitPhase.dg_add_int]
  rw [hc]; exact hK N

/-- **Unconditional lag-`k` lower bound for `√2 / 3` at every odd `k`.** -/
theorem lag_odd {k : ℕ} (hk : Odd k) : ∃ K : ℕ, ∀ N, N ≤ K * (lagc (dg z) k N + 1) ^ 2 := by
  obtain ⟨K, hK⟩ := changes_odd hk
  exact lag_of_changes hK

/-! ## The penalty as an occurrence statement -/

/-- **The penalty is exact**: `Pen_w N = N + sg(w) S_top N - 2^k occ_w N`. -/
theorem pen_eq (d : ℕ → ℕ) (hd : ∀ n, d n < 2) {k : ℕ} (hk : 1 ≤ k) (w : ℕ → ℕ)
    (hw : ∀ i, w i < 2) (N : ℕ) :
    Pen d k w N = N + (∏ i ∈ Finset.range k, sg (w i)) * S d (Finset.range k) N -
      2 ^ k * occW d k w N := by
  rw [occ_moments d hd k w hw N]
  set P := (Finset.range k).powerset
  set f : Finset ℕ → ℤ := fun t => (∏ i ∈ t, sg (w i)) * S d t N
  have hne : (∅ : Finset ℕ) ≠ Finset.range k := by
    intro h; have := congrArg Finset.card h; simp at this; omega
  have hsplit : ∑ t ∈ P, f t = f ∅ + f (Finset.range k) + ∑ t ∈ proper k, f t := by
    have h1 : ∅ ∈ P := Finset.empty_mem_powerset _
    have h2 : Finset.range k ∈ P.erase ∅ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_powerset_self _⟩
    rw [← Finset.add_sum_erase P f h1, ← Finset.add_sum_erase _ f h2, add_assoc]
    congr 2
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [proper, Finset.mem_erase, Finset.mem_filter, P]
    tauto
  rw [hsplit]
  have hf0 : f ∅ = N := by simp [f, S_empty]
  have hP : Pen d k w N = -∑ t ∈ proper k, f t := rfl
  rw [hP, hf0]
  ring

/-! ## The open premise, any width -/

/-- **OPEN premise** for the word `w` of width `k` in `x`: for every `C` some `N` has
`C (max(Pen_w N, 0) + C) ≤ √N`. -/
def SmallPen (x : ℝ) (k : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∃ N : ℕ, ((C : ℤ) * (max (Pen (dg x) k w N) 0 + C)) ^ 2 ≤ N

/-- A `√N` lag bound plus `SmallPen` make `lagc - Pen` unbounded. -/
theorem unbounded_of_lag {x : ℝ} {k K : ℕ} (hK : ∀ N, N ≤ K * (lagc (dg x) k N + 1) ^ 2)
    {w : ℕ → ℕ} (h : SmallPen x k w) (B : ℤ) :
    ∃ N, B ≤ (lagc (dg x) k N : ℤ) - 2 - Pen (dg x) k w N := by
  set C : ℕ := 2 * (K + 1) + B.toNat + 3
  obtain ⟨N, hN⟩ := h C
  refine ⟨N, ?_⟩
  set A : ℤ := max (Pen (dg x) k w N) 0 + C
  set l : ℤ := (lagc (dg x) k N : ℤ)
  have hl0 : 0 ≤ l := by positivity
  have hKN : (N : ℤ) ≤ (K + 1) * (l + 1) ^ 2 := by
    have h' : (N : ℤ) ≤ (K : ℤ) * (l + 1) ^ 2 := by simp only [l]; exact_mod_cast hK N
    nlinarith
  have hA : (C : ℤ) ≤ A := by simp only [A]; linarith [le_max_right (Pen (dg x) k w N) 0]
  have hPen : Pen (dg x) k w N ≤ A - C := by
    simp only [A]; linarith [le_max_left (Pen (dg x) k w N) 0]
  have hC : (2 * (K + 1) : ℤ) ≤ C := by simp only [C]; push_cast; linarith [B.self_le_toNat]
  have hCB : B + 3 ≤ (C : ℤ) := by simp only [C]; push_cast; linarith [B.self_le_toNat]
  have hK1 : (1 : ℤ) ≤ K + 1 := by linarith [show (0 : ℤ) ≤ K by positivity]
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have h4 : 4 * (K + 1) * A ^ 2 ≤ (K + 1) * (l + 1) ^ 2 := by
    have hC2 : (4 * (K + 1) : ℤ) ≤ (C : ℤ) ^ 2 := by nlinarith
    have : (4 * (K + 1) : ℤ) * A ^ 2 ≤ (C : ℤ) ^ 2 * A ^ 2 :=
      mul_le_mul_of_nonneg_right hC2 (sq_nonneg A)
    nlinarith
  have h5 : 4 * A ^ 2 ≤ (l + 1) ^ 2 := by
    exact le_of_mul_le_mul_left (a := (K + 1 : ℤ)) (by linarith [h4]) (by linarith)
  have h6 : 2 * A ≤ l + 1 := by nlinarith
  linarith

/-! ## The pullback through `× 3`, any width -/

/-- **The pullback**: if `3 u ≡ W (mod 2^m)` and `z` has `(m+2)`-bit window `4 u` at `n`, then
`√2` has `m`-bit window `W` at `n`. -/
theorem pull_gen {m u W n : ℕ} (hW : W < 2 ^ m) (hu : 3 * u % 2 ^ m = W)
    (h : code (m + 2) ((2 : ℝ) ^ n * z) = 4 * u) :
    code m ((2 : ℝ) ^ n * Real.sqrt 2) = W := by
  unfold MenuCount.code at h ⊢
  set t := Int.fract ((2 : ℝ) ^ n * z)
  rw [Int.floor_eq_iff] at h
  set P : ℝ := (2 : ℝ) ^ m
  have hP : 0 < P := by positivity
  have h4 : (2 : ℝ) ^ (m + 2) = 4 * P := by simp only [P]; rw [pow_add]; ring
  rw [h4] at h
  push_cast at h
  set q := 3 * u / 2 ^ m
  have hq : (3 * u : ℝ) = W + P * q := by
    have := Nat.div_add_mod (3 * u) (2 ^ m)
    rw [hu] at this
    have : ((3 * u : ℕ) : ℝ) = ((2 ^ m * q + W : ℕ) : ℝ) := by rw [this]
    push_cast at this; simp only [P]; linarith
  have hWP : (W : ℝ) + 1 ≤ P := by
    have : W + 1 ≤ 2 ^ m := hW
    have : ((W + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  -- `fract (2^n √2) = 3 t - q`
  have e1 : (2 : ℝ) ^ n * Real.sqrt 2 = 3 * t + ((3 * ⌊(2 : ℝ) ^ n * z⌋ : ℤ) : ℝ) := by
    have : (2 : ℝ) ^ n * z = ⌊(2 : ℝ) ^ n * z⌋ + t := (Int.floor_add_fract _).symm
    unfold z at this ⊢
    push_cast
    linarith
  have hlo : (q : ℝ) ≤ 3 * t := by
    have : 4 * (u : ℝ) ≤ 4 * P * t := by linarith [h.1]
    nlinarith
  have hhi : 3 * t < q + 1 := by
    have : 4 * P * t < 4 * u + 1 := by linarith [h.2]
    nlinarith
  have hfr : Int.fract ((2 : ℝ) ^ n * Real.sqrt 2) = 3 * t - q := by
    rw [e1, Int.fract_add_intCast, Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, q, by push_cast; ring⟩
  rw [hfr, Int.floor_eq_iff]
  constructor
  · push_cast; nlinarith
  · push_cast; nlinarith

/-! ## Every finite word -/

/-- The inverse of `3` modulo `2^m`, for odd `m`. -/
def inv3 (m : ℕ) : ℕ := (2 ^ m + 1) / 3

theorem inv3_spec {m : ℕ} (hm : Odd m) : 3 * inv3 m = 2 ^ m + 1 := by
  unfold inv3
  obtain ⟨j, rfl⟩ := hm
  have h4 : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have e : 2 ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [e]
  omega

/-- The `(m+2)`-bit lift of the `m`-bit value `W`: the bits of `u = inv3 m · W mod 2^m`,
then `00`. -/
def liftW (m W : ℕ) : List ℕ := padWord 2 (m + 2) (4 * (inv3 m * W % 2 ^ m))

theorem lift_val_lt (m W : ℕ) : 4 * (inv3 m * W % 2 ^ m) < 2 ^ (m + 2) := by
  have := Nat.mod_lt (inv3 m * W) (show 0 < 2 ^ m by positivity)
  rw [pow_add]; omega

theorem lift_length (m W : ℕ) : (liftW m W).length = m + 2 :=
  length_padWord (by norm_num) (lift_val_lt m W)

theorem lift_digits (m W : ℕ) : ∀ d ∈ liftW m W, d < 2 := padWord_digits_lt (by norm_num) _ _

/-- The lift as a digit function. -/
def liftF (m W : ℕ) (i : ℕ) : ℕ := (liftW m W).getD i 0

theorem liftF_lt (m W i : ℕ) : liftF m W i < 2 := by
  unfold liftF
  rw [List.getD_eq_getElem?_getD]
  cases hv : (liftW m W)[i]? with
  | none => simp
  | some a => exact lift_digits m W a (List.mem_of_getElem? hv)

/-- **Conditional recurrence of every odd-length word in `√2`.**  The lag leg is unconditional
(`lag_odd`); the only open input is `SmallPen` for the one lift of `w`. -/
theorem sqrt_two_odd (w : List ℕ) (hw : ∀ b ∈ w, b < 2) (hm : Odd w.length)
    (h : SmallPen z (w.length + 2) (liftF w.length (blockNatVal 2 w))) :
    ∀ L : ℕ, ∃ n ≥ L, OccursAt 2 (Real.sqrt 2) w n := by
  intro L
  set m := w.length
  set W := blockNatVal 2 w
  have hWlt : W < 2 ^ m := blockNatVal_lt 2 w hw
  obtain ⟨K, hK⟩ := lag_odd (k := m + 2) (by obtain ⟨j, hj⟩ := hm; exact ⟨j + 1, by omega⟩)
  obtain ⟨n, hn, hd⟩ := recurs_of_unbounded (dg z) (dg_lt z) (by omega) _ (liftF_lt m W)
    (unbounded_of_lag hK h) L
  refine ⟨n, hn, ?_⟩
  -- `z` reads the lift at `n`
  have hocc : OccursAt 2 z (liftW m W) n := by
    intro i hi
    rw [lift_length] at hi
    have := hd i hi
    unfold liftF at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [lift_length]; exact hi),
      Option.getD_some] at this
    exact this
  rw [occursAt_iff_code z _ (lift_digits m W), lift_length, liftW,
    blockNatVal_padWord (by norm_num)] at hocc
  have hu : 3 * (inv3 m * W % 2 ^ m) % 2 ^ m = W := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, inv3_spec hm, add_mul, one_mul,
      Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hWlt]
  have := pull_gen hWlt hu (by exact_mod_cast hocc)
  rw [occursAt_iff_code _ w hw]
  exact_mod_cast this

/-- A word occurs wherever an extension of it occurs. -/
theorem occurs_of_append {x : ℝ} {w v : List ℕ} {n : ℕ} (h : OccursAt 2 x (w ++ v) n) :
    OccursAt 2 x w n := by
  intro i hi
  have := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at this

/-- **Even length** through the extension `w ++ [0]`. -/
theorem sqrt_two_even (w : List ℕ) (hw : ∀ b ∈ w, b < 2) (hm : Even w.length)
    (h : SmallPen z (w.length + 3) (liftF (w.length + 1) (blockNatVal 2 (w ++ [0])))) :
    ∀ L : ℕ, ∃ n ≥ L, OccursAt 2 (Real.sqrt 2) w n := by
  have hw' : ∀ b ∈ w ++ [0], b < 2 := by
    intro b hb; rcases List.mem_append.mp hb with h | h
    · exact hw b h
    · simp at h; omega
  have hl : (w ++ [0]).length = w.length + 1 := by simp
  have := sqrt_two_odd (w ++ [0]) hw' (by rw [hl]; exact hm.add_one) (by rw [hl]; exact h)
  intro L
  obtain ⟨n, hn, ho⟩ := this L
  exact ⟨n, hn, occurs_of_append ho⟩

end NormalNumbers.SqrtTwoRoutes.SqrtThirdWords
