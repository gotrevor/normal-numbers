/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EightChecker
import NormalNumbers.SqrtTwoRoutes.PowThreeBridge
import NormalNumbers.SqrtTwoRoutes.FiveBitEscape
import NormalNumbers.SqrtTwoRoutes.WindowedBlockReal

/-!
# Bridges for the all-eight cover: windows, cylinders, critical triples

The finite checker `EightChecker.coverOK` removes a cell of the grid of width `1/Q` when a
multiplier `m` maps the cell's interior into good `w`-bit cylinders.  This file supplies the
real-number and combinatorial facts that turn such a check into a statement about digits.

* `floor_pow_orb`: the `w`-bit window `⌊2^w frac(2^n y)⌋` is the binary number formed by the
  digits `n, …, n + w - 1` of `y`;
* `occurs_of_window`, `crit_of_window`: a triple read at bit position `p` of the window occurs in
  `y`, and a window passing `crit4` contains all four critical triples;
* `good_window`: if `coverOK Q w G m i` holds and `x` lies in cell `i` at time `n`, then the
  `w`-bit window of `m x` at time `n` is a good cylinder;
* `all_of_crit`: if the four critical triples `000`, `111`, `010`, `101` each occur arbitrarily
  late, then so do all eight binary triples.

The reduction to the four critical triples: between a late `111` and a later `000`
the first change and the last change produce `110` and `100`, and symmetrically `001` and `011`.
-/

namespace NormalNumbers.SqrtTwoRoutes.EightBridge

open NormalNumbers TriplePin TwoFrequency WindowedBlock PowThreeBridge EightChecker

/-- The four critical triples all occur in the `w`-bit word `j` (bits read from the top). -/
def crit4 (w j : ℕ) : Bool :=
  [0, 7, 2, 5].all fun c => (List.range (w - 2)).any fun p => (j >>> p) % 8 == c

/-! ### Windows of the doubling orbit -/

/-- One doubling peels off the top digit of a window. -/
theorem floor_pow_succ (y : ℝ) (w n : ℕ) :
    ⌊(2 : ℝ) ^ (w + 1) * orb y n⌋ = 2 ^ w * (dg y n : ℤ) + ⌊(2 : ℝ) ^ w * orb y (n + 1)⌋ := by
  have e : orb y (n + 1) = 2 * orb y n - ⌊2 * orb y n⌋ := by rw [orb_succ, Int.fract]
  rw [e, dg_int, show (2 : ℝ) ^ w * (2 * orb y n - ⌊2 * orb y n⌋) = (2 : ℝ) ^ (w + 1) * orb y n -
    ((2 ^ w * ⌊2 * orb y n⌋ : ℤ) : ℝ) by push_cast; ring, Int.floor_sub_intCast]
  ring

/-- **The bits of a window**: `⌊2^w frac(2^n y)⌋ = Σ_{k<w} 2^(w-1-k) dg y (n+k)`. -/
theorem floor_pow_orb (y : ℝ) (n w : ℕ) :
    (⌊(2 : ℝ) ^ w * orb y n⌋ : ℤ) =
      ∑ k ∈ Finset.range w, (2 : ℤ) ^ (w - 1 - k) * (dg y (n + k) : ℤ) := by
  induction w generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty]
    exact Int.floor_eq_zero_iff.mpr ⟨orb_nonneg y n, orb_lt_one y n⟩
  | succ w ih =>
    rw [floor_pow_succ, ih (n + 1), Finset.sum_range_succ', add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [show w + 1 - 1 - (k + 1) = w - 1 - k by omega, show n + 1 + k = n + (k + 1) by omega]

/-- A window of length `a + b` splits into a window of length `a` and the next of length `b`. -/
theorem floor_pow_split (y : ℝ) (n a b : ℕ) :
    ⌊(2 : ℝ) ^ (a + b) * orb y n⌋ =
      2 ^ b * ⌊(2 : ℝ) ^ a * orb y n⌋ + ⌊(2 : ℝ) ^ b * orb y (n + a)⌋ := by
  induction a generalizing n with
  | zero =>
    rw [zero_add, pow_zero, one_mul, Int.floor_eq_zero_iff.mpr ⟨orb_nonneg y n, orb_lt_one y n⟩,
      add_zero, mul_zero, zero_add]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, floor_pow_succ, ih (n + 1), floor_pow_succ y a n,
      show n + 1 + a = n + (a + 1) by omega]
    ring

theorem floor_pow_nonneg (y : ℝ) (n w : ℕ) : 0 ≤ ⌊(2 : ℝ) ^ w * orb y n⌋ :=
  Int.floor_nonneg.mpr (mul_nonneg (by positivity) (orb_nonneg y n))

theorem floor_pow_lt (y : ℝ) (n w : ℕ) : ⌊(2 : ℝ) ^ w * orb y n⌋ < 2 ^ w := by
  rw [Int.floor_lt]
  push_cast
  have := orb_lt_one y n
  have : (0 : ℝ) < 2 ^ w := by positivity
  nlinarith

/-- A three-letter occurrence is three digit equations. -/
theorem occursAt_three {y : ℝ} {a b c n : ℕ} :
    OccursAt 2 y [a, b, c] n ↔ dg y n = a ∧ dg y (n + 1) = b ∧ dg y (n + 2) = c := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp)⟩
  · rintro ⟨h0, h1, h2⟩ j hj
    simp only [List.length_cons, List.length_nil] at hj
    change dg y (n + j) = _
    interval_cases j
    · simpa using h0
    · exact h1
    · exact h2

/-- **A triple at bit position `p` of the window occurs in `y`**, at digit `n + (w - 3 - p)`. -/
theorem occurs_of_window {y : ℝ} {n w p c : ℕ} (hp : p + 3 ≤ w) (hc : c < 8)
    (h : (⌊(2 : ℝ) ^ w * orb y n⌋.toNat >>> p) % 8 = c) :
    OccursAt 2 y [c / 4 % 2, c / 2 % 2, c % 2] (n + (w - 3 - p)) := by
  set a := w - 3 - p
  have hw : a + (3 + p) = w := by omega
  have e1 := floor_pow_split y n a (3 + p)
  have e2 := floor_pow_split y (n + a) 3 p
  have e3 := floor_pow_orb y (n + a) 3
  rw [hw] at e1
  rw [e2] at e1
  obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le (floor_pow_nonneg y n a)
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (floor_pow_nonneg y (n + a) 3)
  obtain ⟨R, hR⟩ := Int.eq_ofNat_of_zero_le (floor_pow_nonneg y (n + a + 3) p)
  have hT8 : T < 8 := by
    have := floor_pow_lt y (n + a) 3
    rw [hT] at this
    exact_mod_cast this
  have hRp : R < 2 ^ p := by
    have := floor_pow_lt y (n + a + 3) p
    rw [hR] at this
    exact_mod_cast this
  rw [hA, hT, hR] at e1
  have hV : ⌊(2 : ℝ) ^ w * orb y n⌋ = ((R + 2 ^ p * (8 * A + T) : ℕ) : ℤ) := by
    rw [e1]; push_cast; ring
  rw [hV, Int.toNat_natCast, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hRp, zero_add] at h
  have hTc : T = c := by omega
  rw [hT] at e3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at e3
  norm_num at e3
  have d0 := dg_le y (n + a)
  have d1 := dg_le y (n + a + 1)
  have d2 := dg_le y (n + a + 2)
  rw [occursAt_three]
  omega

/-- **A window passing `crit4` contains all four critical triples**, inside the window. -/
theorem crit_of_window {y : ℝ} {n w : ℕ}
    (h : crit4 w ⌊(2 : ℝ) ^ w * orb y n⌋.toNat = true) :
    ∀ c ∈ ([0, 7, 2, 5] : List ℕ),
      ∃ k, k + 3 ≤ w ∧ OccursAt 2 y [c / 4 % 2, c / 2 % 2, c % 2] (n + k) := by
  intro c hc
  unfold crit4 at h
  rw [List.all_eq_true] at h
  obtain ⟨p, hp, hpc⟩ := List.any_eq_true.mp (h c hc)
  rw [List.mem_range] at hp
  have hc8 : c < 8 := by simp at hc; omega
  exact ⟨w - 3 - p, by omega, occurs_of_window (by omega) hc8 (beq_iff_eq.mp hpc)⟩

/-! ### The cover bridge -/

/-- The window of a fractional part is the window modulo `2^w`. -/
theorem floor_pow_fract (w : ℕ) (a : ℝ) :
    ⌊(2 : ℝ) ^ w * Int.fract a⌋ = ⌊(2 : ℝ) ^ w * a⌋ % 2 ^ w := by
  have e : (2 : ℝ) ^ w * Int.fract a = (2 : ℝ) ^ w * a - ((2 ^ w * ⌊a⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  have h0 : 0 ≤ ⌊(2 : ℝ) ^ w * Int.fract a⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg a))
  have h1 : ⌊(2 : ℝ) ^ w * Int.fract a⌋ < 2 ^ w := by
    rw [Int.floor_lt]
    push_cast
    have := Int.fract_lt_one a
    have : (0 : ℝ) < 2 ^ w := by positivity
    nlinarith
  rw [e, Int.floor_sub_intCast] at h0 h1 ⊢
  conv_rhs => rw [show ⌊(2 : ℝ) ^ w * a⌋ = (⌊(2 : ℝ) ^ w * a⌋ - 2 ^ w * ⌊a⌋) + 2 ^ w * ⌊a⌋ by ring,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

/-- **Cover bridge.**  If `coverOK Q w G m i` holds and `x` lies in cell `i` at time `n`, then
the `w`-bit window of `m x` at time `n` is a cylinder index `j` with `G.testBit j`.  (The closed
cell already suffices; irrationality is not used.) -/
theorem good_window {Q w G m i n : ℕ} {x : ℝ} (_hx : Irrational x) (hQ : 0 < Q) (hm : 0 < m)
    (hcov : coverOK Q w G m i = true) (hi : cellQ Q x n = i) :
    G.testBit (⌊(2 : ℝ) ^ w * orb ((m : ℝ) * x) n⌋.toNat) = true := by
  unfold coverOK at hcov
  rw [List.all_eq_true] at hcov
  set u := m * i % Q
  set K := m * i / Q
  set lo := u * 2 ^ w / Q
  set hi' := ((u + m) * 2 ^ w - 1) / Q
  set t := orb x n
  have hmi : m * i = Q * K + u := (Nat.div_add_mod (m * i) Q).symm
  obtain ⟨hb1, hb2⟩ := cellQ_bounds Q x n
  rw [hi] at hb1 hb2
  have hlo : Q * lo ≤ u * 2 ^ w := Nat.mul_div_le _ _
  have hhi : (u + m) * 2 ^ w ≤ Q * (hi' + 1) := by
    have h1 : (u + m) * 2 ^ w - 1 < Q * (hi' + 1) := Nat.lt_mul_div_succ _ hQ
    have h2 : 0 < (u + m) * 2 ^ w := by positivity
    omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hP : (0 : ℝ) < 2 ^ w := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo' : (Q : ℝ) * lo ≤ u * 2 ^ w := by exact_mod_cast hlo
  have hhi' : ((u : ℝ) + m) * 2 ^ w ≤ Q * (hi' + 1) := by exact_mod_cast hhi
  have hmi' : (m : ℝ) * i = Q * K + u := by exact_mod_cast hmi
  have hb1' : (m : ℝ) * 2 ^ w * i ≤ m * 2 ^ w * (Q * t) :=
    mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hb2' : (m : ℝ) * 2 ^ w * (Q * t) < m * 2 ^ w * (i + 1) :=
    mul_lt_mul_of_pos_left hb2 (by positivity)
  set F := ⌊(2 : ℝ) ^ w * ((m : ℝ) * t)⌋ with hF
  have hF1 : ((K * 2 ^ w + lo : ℕ) : ℤ) ≤ F := by
    rw [hF, Int.le_floor]
    push_cast
    have key : (Q : ℝ) * (K * 2 ^ w + lo) ≤ Q * (2 ^ w * (m * t)) := by nlinarith
    exact le_of_mul_le_mul_left key hQr
  have hF2 : F < ((K * 2 ^ w + hi' + 1 : ℕ) : ℤ) := by
    rw [hF, Int.floor_lt]
    push_cast
    have key : (Q : ℝ) * (2 ^ w * (m * t)) < Q * (K * 2 ^ w + hi' + 1) := by nlinarith
    exact lt_of_mul_lt_mul_left key hQr.le
  obtain ⟨f, hf⟩ := Int.eq_ofNat_of_zero_le (le_trans (by positivity) hF1)
  rw [hf] at hF1 hF2
  have hf1 : K * 2 ^ w + lo ≤ f := by exact_mod_cast hF1
  have hf2 : f < K * 2 ^ w + hi' + 1 := by exact_mod_cast hF2
  rw [orb_mul, floor_pow_fract, ← hF, hf,
    show ((f : ℤ) % 2 ^ w) = ((f % 2 ^ w : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  obtain ⟨k, rfl⟩ : ∃ k, f = K * 2 ^ w + lo + k := ⟨f - (K * 2 ^ w + lo), by omega⟩
  rw [show K * 2 ^ w + lo + k = lo + k + 2 ^ w * K by ring, Nat.add_mul_mod_self_left]
  exact hcov k (List.mem_range.mpr (by omega))

/-! ### Four critical triples force all eight -/

/-- The first change of a sequence after position `a`, before a position `b` where it differs. -/
theorem first_change (f : ℕ → ℕ) {a b v : ℕ} (hab : a ≤ b) (ha : f a = v) (hb : f b ≠ v) :
    ∃ r, a ≤ r ∧ r < b ∧ f (r + 1) ≠ v ∧ ∀ j, a ≤ j → j ≤ r → f j = v := by
  have hex : ∃ i, f (a + i) ≠ v := ⟨b - a, by rwa [Nat.add_sub_cancel' hab]⟩
  have hi0 : f (a + Nat.find hex) ≠ v := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, f (a + i) = v := fun i hi => not_not.mp (Nat.find_min hex hi)
  have hpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, add_zero] at hi0; exact absurd ha hi0
    · exact h
  have hle : Nat.find hex ≤ b - a := Nat.find_min' hex (by rwa [Nat.add_sub_cancel' hab])
  refine ⟨a + Nat.find hex - 1, by omega, by omega, ?_, ?_⟩
  · rwa [show a + Nat.find hex - 1 + 1 = a + Nat.find hex by omega]
  · intro j hj1 hj2
    have := hmin (j - a) (by omega)
    rwa [Nat.add_sub_cancel' hj1] at this

/-- The last change of a sequence before position `b`, after a position `a` where it differs. -/
theorem last_change (f : ℕ → ℕ) {a b v : ℕ} (hab : a ≤ b) (ha : f a ≠ v) (hb : f b = v) :
    ∃ s, a ≤ s ∧ s < b ∧ f s ≠ v ∧ ∀ j, s < j → j ≤ b → f j = v := by
  have hex : ∃ i, i ≤ b - a ∧ f (b - i) ≠ v := ⟨b - a, le_rfl, by rwa [Nat.sub_sub_self hab]⟩
  obtain ⟨hle, hi0⟩ := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, f (b - i) = v := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this (by omega)
  have hpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, Nat.sub_zero] at hi0; exact absurd hb hi0
    · exact h
  refine ⟨b - Nat.find hex, by omega, by omega, hi0, ?_⟩
  intro j hj1 hj2
  have := hmin (b - j) (by omega)
  rwa [Nat.sub_sub_self hj2] at this

/-- A late run `vvv` followed by a later run `v'v'v'` (`v' = 1 - v`) produces `vvv'` and `vv'v'`
past any bound. -/
theorem runs_mixed (f : ℕ → ℕ) (hf : ∀ n, f n ≤ 1) {v : ℕ} (hv : v ≤ 1)
    (hA : ∀ N, ∃ n ≥ N, f n = v ∧ f (n + 1) = v ∧ f (n + 2) = v)
    (hB : ∀ N, ∃ n ≥ N, f n = 1 - v ∧ f (n + 1) = 1 - v ∧ f (n + 2) = 1 - v) (N : ℕ) :
    (∃ n ≥ N, f n = v ∧ f (n + 1) = v ∧ f (n + 2) = 1 - v) ∧
    (∃ n ≥ N, f n = v ∧ f (n + 1) = 1 - v ∧ f (n + 2) = 1 - v) := by
  obtain ⟨p, hpN, p0, p1, p2⟩ := hA N
  obtain ⟨q, hqp, q0, q1, q2⟩ := hB (p + 3)
  constructor
  · obtain ⟨r, hpr, hrq, hr1, hrun⟩ :=
      first_change f (a := p) (b := q) (v := v) (by omega) p0 (by omega)
    rcases (show r = p ∨ r = p + 1 ∨ p + 2 ≤ r by omega) with rfl | rfl | hr
    · exact absurd p1 hr1
    · exact absurd p2 hr1
    refine ⟨r - 1, by omega, hrun _ (by omega) (by omega), ?_, ?_⟩
    · rw [show r - 1 + 1 = r by omega]; exact hrun r (by omega) le_rfl
    · rw [show r - 1 + 2 = r + 1 by omega]; have := hf (r + 1); omega
  · obtain ⟨s, hps, hsq, hs, hrun⟩ :=
      last_change f (a := p) (b := q + 2) (v := 1 - v) (by omega) (by omega) q2
    rcases (show s < q ∨ s = q ∨ s = q + 1 by omega) with hs' | rfl | rfl
    · refine ⟨s, by omega, ?_, hrun (s + 1) (by omega) (by omega), hrun (s + 2) (by omega)
        (by omega)⟩
      have := hf s; omega
    · exact absurd q0 hs
    · exact absurd q1 hs

/-- **Four critical triples recurring force all eight.**  If `000`, `111`, `010`, `101` each occur
arbitrarily late in the binary expansion of `y`, then every binary triple does. -/
theorem all_of_crit {y : ℝ}
    (h : ∀ c ∈ ([0, 7, 2, 5] : List ℕ), ∀ N, ∃ n ≥ N,
      OccursAt 2 y [c / 4 % 2, c / 2 % 2, c % 2] n) :
    ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) → ∀ N, ∃ n ≥ N, OccursAt 2 y T n := by
  have conv : ∀ a b c : ℕ, (∀ N, ∃ n ≥ N, dg y n = a ∧ dg y (n + 1) = b ∧ dg y (n + 2) = c) →
      ∀ N, ∃ n ≥ N, OccursAt 2 y [a, b, c] n := fun a b c hr N => by
    obtain ⟨n, hn, ho⟩ := hr N
    exact ⟨n, hn, occursAt_three.mpr ho⟩
  have get : ∀ c ∈ ([0, 7, 2, 5] : List ℕ), ∀ N, ∃ n ≥ N,
      dg y n = c / 4 % 2 ∧ dg y (n + 1) = c / 2 % 2 ∧ dg y (n + 2) = c % 2 := fun c hc N => by
    obtain ⟨n, hn, ho⟩ := h c hc N
    exact ⟨n, hn, occursAt_three.mp ho⟩
  have h0 := get 0 (by simp)
  have h7 := get 7 (by simp)
  have h2 := get 2 (by simp)
  have h5 := get 5 (by simp)
  norm_num at h0 h7 h2 h5
  intro T hT hd N
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ := T <;> simp at hT
  have ha : a < 2 := hd a (by simp)
  have hb : b < 2 := hd b (by simp)
  have hc : c < 2 := hd c (by simp)
  interval_cases a <;> interval_cases b <;> interval_cases c
  · exact conv _ _ _ h0 N
  · exact conv _ _ _ (fun N => (runs_mixed _ (dg_le y) (v := 0) (by norm_num) h0 h7 N).1) N
  · exact conv _ _ _ h2 N
  · exact conv _ _ _ (fun N => (runs_mixed _ (dg_le y) (v := 0) (by norm_num) h0 h7 N).2) N
  · exact conv _ _ _ (fun N => (runs_mixed _ (dg_le y) (v := 1) (by norm_num) h7 h0 N).2) N
  · exact conv _ _ _ h5 N
  · exact conv _ _ _ (fun N => (runs_mixed _ (dg_le y) (v := 1) (by norm_num) h7 h0 N).1) N
  · exact conv _ _ _ h7 N

end NormalNumbers.SqrtTwoRoutes.EightBridge
