/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SquareTile
import NormalNumbers.BorelClass.TopSquare

/-!
# The top-half joint tree as a queue: carries that run down, look-ahead that is never renormalised

Lane E, lap 7; see `TopSquare.lean` (the node `TopJointRate`)
and `TopRow.lean` (the row identities of lap 6).

The real joint tree is `{μ free : μ + ⌊μ²/2^n⌋ free}` (`TopRow.top_split`).  Lap 6 read it in rows
of `s` bits and met a two-way coupling when a row is cut into pieces: the output carry runs up, the
fractional part of the multiplier runs down.  Here the tree is read **one piece at a time** against
a queue of look-ahead pieces.

Fix the stratum `2^N ≤ μ < 2^(N+1)`, `n = N + 1 + s`.  For a depth `E` let `A_E = μ - μ mod 2^E` and
`G E = ⌊A_E² / 2^(N+1+E)⌋` (the square of the prefix, floored `s` bits below `E`).

* `out_split` (**output**): `W / 2^E = μ / 2^E + G (E + s) + κ` with `κ ≤ 2`, for `W = μ + ⌊μ²/2^n⌋ + e`.
  So the piece of `W` at `[E - b, E)` is `(i + ζ + κ') mod 2^b` with `i` the new piece of `μ`,
  `ζ = G (E - b + s) - 2^b G (E + s)` and `κ'` the carry from below, and the carry sent up is
  `(i + ζ + κ') / 2^b` (`step_carry`).  The carry is anti-causal: it is a state that the next
  piece has to produce.
* `push_cell` (**push**): `ζ' = G (E - b) - 2^b G E` is `⌊x + P i + η⌋`: in the cell `(X, Pn)` of
  `(x, P)` at precision `2^(-e)`, `2^(-b-e)` it is `pushV` or `pushV + 1`, the latter only under
  `pushFz`.  The cell `X` depends on the prefix only, not on `i`; `Pn` is the top `b + e + 1` bits of
  `μ`.  The pieces `ζ'` are **never renormalised**: a piece is pushed once, `s` bits below the piece
  of `μ` that produced it, and popped unchanged.  That is what removes the look-ahead carry.

**Weights.**  The top piece of the queue carries `ξ(p, q) · φ κ ζ` (`κ` = the carry it must send
up), every other piece carries `w ζ = φ 0 ζ + φ 1 ζ + φ 2 ζ`.  Splitting `w` over the expected carry
is what turns the carry guess into a maximum: when a piece becomes the top piece its weight goes
from `w ζ` to `ξ · φ κ' ζ`, and `∑_κ' φ κ' ζ · a κ' ≤ w ζ · max a`.

* `QTile` (**queue tile inequality**), `RTile` (single-piece rows, weight general in `(κ, p, q, ζ)`).
* `QTileAt b`, `RTileAt b`: the certificates at rate `(8/5)^b`.

**Status** (lap 11): everything here is proved.  The certificates are `TopCert.qTileAt_cert`,
`TopCert.rTileAt_cert` (nine `native_decide` checks), the potential argument is
`TopPotential.stratum_card_le`, and the headline `topJ_below_golden` is assembled in
`TopGolden.lean`.  The obstruction at rate `3/2` is `TopObstruct.no_qTile_four` (a theorem).

**What the probe says about `3/2`.**  The product form loses a constant factor (about `1.28` at
`4` and `5` bits) per piece against the exact single-row model, whose rates are `1.514, 1.476,
1.462` per bit at `3, 4, 5` bits.  So product queue tiles reach `3/2` only for pieces of `7` bits or
more (`17.012 < (3/2)^7 = 17.086`, floating point), and the stratum `s = 3` is above `3/2` even in
the exact single-row model.  `TopSquare.TopJointRate` stays open (its route by product tiles is retired); what
this file proves is the rate `8/5 < φ` for every stratum.
-/

namespace NormalNumbers.BorelClass.TopQueue

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.SquareTile (top)
open NormalNumbers.BorelClass.TopSquare (TopJ pencilSet pencilSet_subset)

/-! ## Free numbers are below two thirds -/

/-- A free number below `2^k` is below `(2/3) 2^k`. -/
theorem three_mul_lt_of_free (k : ℕ) : ∀ m : ℕ, Free m → m < 2 ^ k → 3 * m < 2 ^ (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => intro m _ hm; simp at hm; subst hm; norm_num
  | one => intro m _ hm; norm_num at hm ⊢; omega
  | more k ih0 ih1 =>
    intro m hf hm
    have hP : 0 < 2 ^ k := by positivity
    have e1 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by ring
    have e3 : (2 : ℕ) ^ (k + 2 + 1) = 8 * 2 ^ k := by ring
    by_cases h : m < 2 ^ (k + 1)
    · have := ih1 m hf h
      have e4 : (2 : ℕ) ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
      omega
    · push_neg at h
      have hb := hf.not_bits k
      have hdm := Nat.div_add_mod m (2 ^ k)
      have hr := Nat.mod_lt m hP
      have hq2 : 2 ≤ m / 2 ^ k := (Nat.le_div_iff_mul_le hP).2 (by omega)
      have hq4 : m / 2 ^ k < 4 := (Nat.div_lt_iff_lt_mul hP).2 (by omega)
      have hdd : m / 2 ^ (k + 1) = m / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hdd] at hb
      have hq : m / 2 ^ k = 2 := by
        generalize m / 2 ^ k = q at hb hq2 hq4
        omega
      have h0 := ih0 (m % 2 ^ k) (hf.mod k) hr
      rw [hq] at hdm
      omega

/-! ## Output and queue -/

/-- The output `μ + ⌊μ²/2^n⌋ + e` (`e ≤ 2` is the fuzz of `TopSquare.TopJ`). -/
def Wout (n μ e : ℕ) : ℕ := μ + μ * μ / 2 ^ n + e

/-- `G N μ E = ⌊A_E² / 2^(N+1+E)⌋`, `A_E = μ - μ mod 2^E`: the square of the prefix of `μ` down to
`E`, in units of `2^(E - s)` when `n = N + 1 + s`. -/
def G (N μ E : ℕ) : ℕ := (μ / 2 ^ E * 2 ^ E) * (μ / 2 ^ E * 2 ^ E) / 2 ^ (N + 1 + E)

/-- **Output.**  For a free `μ < 2^(N+1)` and `n = N + 1 + s`: above any depth `E ≥ 2` the output is
the prefix of `μ`, plus the square of the prefix `s` bits further up, plus a carry `κ ≤ 2`. -/
@[blueprint (title := "Queue output: W / 2^E = mu / 2^E + G (E + s) + kappa, kappa <= 2")]
theorem out_split (N s μ e E : ℕ) (hμ : μ < 2 ^ (N + 1)) (hf : Free μ) (he : e ≤ 2) (hE : 2 ≤ E) :
    ∃ κ ≤ 2, Wout (N + 1 + s) μ e / 2 ^ E = μ / 2 ^ E + G N μ (E + s) + κ := by
  unfold Wout G
  set K := E + s with hK
  set A := μ / 2 ^ K * 2 ^ K with hA
  set R' := μ % 2 ^ K with hR'
  have hμA : μ = A + R' := by rw [hA, hR']; exact (Nat.div_add_mod' μ (2 ^ K)).symm
  have h3μ : 3 * μ < 2 ^ (N + 2) := three_mul_lt_of_free (N + 1) μ hf hμ
  have h3R : 3 * R' < 2 ^ (K + 1) :=
    three_mul_lt_of_free K R' (hf.mod K) (Nat.mod_lt _ (by positivity))
  set M := 2 ^ (N + 1 + K) with hM
  have hMpos : 0 < M := by positivity
  have hD : (A + R') * (A + R') < A * A + M := by
    have h2 : R' * (2 * A + R') ≤ R' * (2 * μ) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 3 * R' * (3 * μ) < 4 * M := by
      have e : (2 : ℕ) ^ (K + 1) * 2 ^ (N + 2) = 4 * M := by rw [hM]; ring
      calc 3 * R' * (3 * μ) ≤ 2 ^ (K + 1) * (3 * μ) := Nat.mul_le_mul_right _ h3R.le
        _ < 2 ^ (K + 1) * 2 ^ (N + 2) := Nat.mul_lt_mul_of_pos_left h3μ (by positivity)
        _ = 4 * M := e
    nlinarith [h2, h3]
  have hsq : μ * μ = (A + R') * (A + R') := by rw [← hμA]
  set Gv := A * A / M with hG
  have hq1 : Gv ≤ μ * μ / M := Nat.div_le_div_right (by rw [hsq]; nlinarith)
  have hq2 : μ * μ / M ≤ Gv + 1 := by
    have hAA : A * A < M * (Gv + 1) := Nat.lt_mul_div_succ (A * A) hMpos
    have h1 : μ * μ < (Gv + 2) * M := by rw [hsq]; nlinarith
    have := (Nat.div_lt_iff_lt_mul hMpos).2 h1
    omega
  have hQ : μ * μ / 2 ^ (N + 1 + s) / 2 ^ E = μ * μ / M := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, hM, hK]
    congr 2; omega
  set Q := μ * μ / 2 ^ (N + 1 + s) with hQdef
  have hpe : 0 < 2 ^ E := by positivity
  have hE4 : 4 ≤ 2 ^ E := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE
  have h3R0 : 3 * (μ % 2 ^ E) < 2 ^ (E + 1) :=
    three_mul_lt_of_free E _ (hf.mod E) (Nat.mod_lt _ hpe)
  have hμd := Nat.div_add_mod μ (2 ^ E)
  have hQd := Nat.div_add_mod Q (2 ^ E)
  have hQm := Nat.mod_lt Q hpe
  have hW : (μ + Q + e) / 2 ^ E
      = μ / 2 ^ E + Q / 2 ^ E + (μ % 2 ^ E + Q % 2 ^ E + e) / 2 ^ E := by
    have : μ + Q + e = (μ % 2 ^ E + Q % 2 ^ E + e) + 2 ^ E * (μ / 2 ^ E + Q / 2 ^ E) := by
      rw [mul_add]; omega
    rw [this, Nat.add_mul_div_left _ _ hpe]; ring
  have hδ : (μ % 2 ^ E + Q % 2 ^ E + e) / 2 ^ E ≤ 1 := by
    have e1 : (2 : ℕ) ^ (E + 1) = 2 * 2 ^ E := by ring
    have : (μ % 2 ^ E + Q % 2 ^ E + e) / 2 ^ E < 2 := (Nat.div_lt_iff_lt_mul hpe).2 (by omega)
    omega
  refine ⟨μ * μ / M - Gv + (μ % 2 ^ E + Q % 2 ^ E + e) / 2 ^ E, by omega, ?_⟩
  rw [hW, hQ]
  omega

/-- **One step of the output.**  If the output above `E - b` and above `E` are both
`prefix + look-ahead + carry`, the carry sent up is `(i + ζ + κ') / 2^b` and the piece of the output
is `(i + ζ + κ') mod 2^b`. -/
theorem step_carry (b a g i ζ κ κ' Wq : ℕ) (h1 : Wq = (2 ^ b * a + i) + (2 ^ b * g + ζ) + κ')
    (h2 : Wq / 2 ^ b = a + g + κ) :
    κ = (i + ζ + κ') / 2 ^ b ∧ Wq % 2 ^ b = (i + ζ + κ') % 2 ^ b := by
  have hb : 0 < 2 ^ b := by positivity
  have e : Wq = (i + ζ + κ') + 2 ^ b * (a + g) := by rw [h1, mul_add]; omega
  constructor
  · rw [e, Nat.add_mul_div_left _ _ hb] at h2
    omega
  · rw [e, Nat.add_mul_mod_self_left]

/-! ## The pushed piece -/

/-- The pushed piece at the lower corner of the cell `(X, Pn)`: `⌊(X 2^b + Pn i) / 2^(b+e)⌋`. -/
def pushV (b e X Pn i : ℕ) : ℕ := (X * 2 ^ b + Pn * i) / 2 ^ (b + e)

/-- The cell can reach the next integer: remainder plus cell width `2^b + i + 2^(e-1)`. -/
def pushFz (b e X Pn i : ℕ) : Prop :=
  2 ^ (b + e) ≤ (X * 2 ^ b + Pn * i) % 2 ^ (b + e) + 2 ^ b + i + 2 ^ (e - 1)

instance (b e X Pn i : ℕ) : Decidable (pushFz b e X Pn i) := by unfold pushFz; infer_instance

/-- Finite step of `push_cell`: from `Y M ≤ D T < (Y + w) M` and `w ≤ D`, the quotient `T / M` is
`Y / D` or `Y / D + 1`, the latter only if the remainder reaches. -/
theorem push_fin_aux (Y Dd T M w : ℕ) (hM : 0 < M) (hD : 0 < Dd) (h1 : Y * M ≤ Dd * T)
    (h2 : Dd * T < (Y + w) * M) (hw : w ≤ Dd) :
    Y / Dd ≤ T / M ∧ T / M ≤ Y / Dd + 1 ∧ (T / M = Y / Dd + 1 → Dd ≤ Y % Dd + w) := by
  have hY := Nat.div_add_mod Y Dd
  have hYm := Nat.mod_lt Y hD
  have hzT : T / M * M ≤ T := Nat.div_mul_le_self T M
  have hpv : Y / Dd ≤ T / M := by
    rw [Nat.le_div_iff_mul_le hM]
    refine Nat.le_of_mul_le_mul_left (c := Dd) ?_ hD
    calc Dd * (Y / Dd * M) = (Dd * (Y / Dd)) * M := by ring
      _ ≤ Y * M := Nat.mul_le_mul_right _ (by omega)
      _ ≤ Dd * T := h1
  refine ⟨hpv, ?_, ?_⟩
  · have hlt : Dd * M * (T / M) < Dd * M * (Y / Dd + 2) := by
      calc Dd * M * (T / M) = Dd * (T / M * M) := by ring
        _ ≤ Dd * T := Nat.mul_le_mul_left _ hzT
        _ < (Y + w) * M := h2
        _ ≤ (Dd * (Y / Dd + 2)) * M := Nat.mul_le_mul_right _ (by rw [Nat.mul_add]; omega)
        _ = Dd * M * (Y / Dd + 2) := by ring
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  · intro hz
    by_contra hcon
    have hlt : Y + w ≤ Dd * (Y / Dd + 1) := by rw [Nat.mul_add]; omega
    have : (Y + w) * M ≤ Dd * T := by
      calc (Y + w) * M ≤ (Dd * (Y / Dd + 1)) * M := Nat.mul_le_mul_right _ hlt
        _ = Dd * (T / M * M) := by rw [hz]; ring
        _ ≤ Dd * T := Nat.mul_le_mul_left _ hzT
    omega

/-- **Push.**  With `E = E' + b`, `i` the piece of `μ` at `[E', E)`: `G E' = 2^b · G E + ζ` where, in
the cell `X` (a function of the prefix `μ / 2^E` only) and `Pn = μ / 2^(N - b - e)`, `ζ` is `pushV`
or `pushV + 1`, the latter only under `pushFz`. -/
@[blueprint (title := "Queue push: G (E - b) - 2^b G E is pushV or pushV + 1 in the cell (X, Pn)")]
theorem push_cell (N b e μ E' : ℕ) (he : 2 ≤ e) (hN : E' + b + b + e ≤ N) (hN2 : E' + 3 * b ≤ N) :
    ((μ / 2 ^ (E' + b) * 2 ^ (E' + b)) * (μ / 2 ^ (E' + b) * 2 ^ (E' + b)) % 2 ^ (N + 1 + (E' + b))
        * 2 ^ e / 2 ^ (N + 1 + E') < 2 ^ (b + e)) ∧
    ∃ ζ, G N μ E' = 2 ^ b * G N μ (E' + b) + ζ ∧
      pushV b e ((μ / 2 ^ (E' + b) * 2 ^ (E' + b)) * (μ / 2 ^ (E' + b) * 2 ^ (E' + b))
          % 2 ^ (N + 1 + (E' + b)) * 2 ^ e / 2 ^ (N + 1 + E'))
        (μ / 2 ^ (N - b - e)) (μ / 2 ^ E' % 2 ^ b) ≤ ζ ∧
      ζ ≤ pushV b e ((μ / 2 ^ (E' + b) * 2 ^ (E' + b)) * (μ / 2 ^ (E' + b) * 2 ^ (E' + b))
          % 2 ^ (N + 1 + (E' + b)) * 2 ^ e / 2 ^ (N + 1 + E'))
        (μ / 2 ^ (N - b - e)) (μ / 2 ^ E' % 2 ^ b) + 1 ∧
      (ζ = pushV b e ((μ / 2 ^ (E' + b) * 2 ^ (E' + b)) * (μ / 2 ^ (E' + b) * 2 ^ (E' + b))
          % 2 ^ (N + 1 + (E' + b)) * 2 ^ e / 2 ^ (N + 1 + E'))
        (μ / 2 ^ (N - b - e)) (μ / 2 ^ E' % 2 ^ b) + 1 →
        pushFz b e ((μ / 2 ^ (E' + b) * 2 ^ (E' + b)) * (μ / 2 ^ (E' + b) * 2 ^ (E' + b))
          % 2 ^ (N + 1 + (E' + b)) * 2 ^ e / 2 ^ (N + 1 + E'))
        (μ / 2 ^ (N - b - e)) (μ / 2 ^ E' % 2 ^ b)) := by
  -- the exponents
  obtain ⟨L, hL⟩ : ∃ L, N = L + b + e := ⟨N - b - e, by omega⟩
  have hLsub : N - b - e = L := by omega
  obtain ⟨d, hd⟩ : ∃ d, L = E' + b + d := ⟨L - (E' + b), by omega⟩
  obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hesub : e - 1 = e' := by omega
  -- the powers, as atoms
  have hBpos : 0 < 2 ^ b := by positivity
  have hPpos : 0 < 2 ^ E' := by positivity
  have hMpos : 0 < 2 ^ (N + 1 + E') := by positivity
  have hTLpos : 0 < 2 ^ L := by positivity
  have hEh2 : 2 ≤ 2 ^ e' := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hEe : (2 : ℕ) ^ e = 2 * 2 ^ e' := by rw [he']; ring
  have hEb : (2 : ℕ) ^ (E' + b) = 2 ^ b * 2 ^ E' := by ring
  have hM2 : (2 : ℕ) ^ (N + 1 + (E' + b)) = 2 ^ b * 2 ^ (N + 1 + E') := by ring
  have hDd : (2 : ℕ) ^ (b + e) = 2 ^ b * 2 ^ e := by ring
  have hMfac : (2 : ℕ) ^ (N + 1 + E') = 2 * 2 ^ E' * 2 ^ b * 2 ^ e * 2 ^ L := by
    rw [hL]; ring
  have hkey : 2 * (2 ^ b * 2 ^ b * 2 ^ b) * (2 ^ E' * 2 ^ E') ≤ 2 ^ (N + 1 + E') := by
    have : 2 * ((2 : ℕ) ^ b * 2 ^ b * 2 ^ b) * (2 ^ E' * 2 ^ E') = 2 ^ (1 + 3 * b + 2 * E') := by
      ring
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the prefix and the new piece
  have hq : μ / 2 ^ E' / 2 ^ b = μ / 2 ^ (E' + b) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hA' : μ / 2 ^ E' * 2 ^ E'
      = μ / 2 ^ (E' + b) * 2 ^ (E' + b) + μ / 2 ^ E' % 2 ^ b * 2 ^ E' := by
    have := Nat.div_add_mod (μ / 2 ^ E') (2 ^ b)
    rw [hq] at this
    calc μ / 2 ^ E' * 2 ^ E'
        = (2 ^ b * (μ / 2 ^ (E' + b)) + μ / 2 ^ E' % 2 ^ b) * 2 ^ E' := by rw [this]
      _ = _ := by rw [hEb]; ring
  have hilt : μ / 2 ^ E' % 2 ^ b < 2 ^ b := Nat.mod_lt _ hBpos
  have hPnA : μ / 2 ^ L * 2 ^ L ≤ μ / 2 ^ (E' + b) * 2 ^ (E' + b) := by
    have e1 : μ / 2 ^ L = μ / 2 ^ (E' + b) / 2 ^ d := by
      rw [hd, pow_add, Nat.div_div_eq_div_mul]
    have e2 : (2 : ℕ) ^ L = 2 ^ d * 2 ^ (E' + b) := by rw [hd]; ring
    rw [e1, e2, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hAPn : μ / 2 ^ (E' + b) * 2 ^ (E' + b) ≤ (μ / 2 ^ L + 1) * 2 ^ L := by
    have h1 : μ / 2 ^ (E' + b) * 2 ^ (E' + b) ≤ μ := Nat.div_mul_le_self _ _
    have h2 : μ < 2 ^ L * (μ / 2 ^ L + 1) := Nat.lt_mul_div_succ μ hTLpos
    rw [mul_comm] at h2
    omega
  unfold G pushV pushFz
  rw [hA', hM2, hLsub, hesub, hDd]
  -- abstract everything
  generalize μ / 2 ^ (E' + b) * 2 ^ (E' + b) = A at hPnA hAPn ⊢
  generalize μ / 2 ^ E' % 2 ^ b = i at hilt ⊢
  generalize μ / 2 ^ L = Pn at hPnA hAPn ⊢
  generalize (2 : ℕ) ^ (N + 1 + E') = M at hMpos hMfac hkey ⊢
  generalize (2 : ℕ) ^ L = TL at hTLpos hMfac hPnA hAPn
  generalize (2 : ℕ) ^ e = Ee at hEe hMfac ⊢
  generalize (2 : ℕ) ^ e' = Eh at hEh2 hEe ⊢
  generalize (2 : ℕ) ^ b = B at hBpos hilt hMfac hkey ⊢
  generalize (2 : ℕ) ^ E' = P at hPpos hMfac hkey ⊢
  subst hEe
  -- the square of the prefix
  have hBM : 0 < B * M := Nat.mul_pos hBpos hMpos
  have hdm := Nat.div_add_mod (A * A) (B * M)
  have hr := Nat.mod_lt (A * A) hBM
  generalize A * A % (B * M) = r at hdm hr ⊢
  generalize A * A / (B * M) = g at hdm ⊢
  -- the cell `X`
  have hX1 : r * (2 * Eh) / M * M ≤ r * (2 * Eh) := Nat.div_mul_le_self _ _
  have hX2 : r * (2 * Eh) < M * (r * (2 * Eh) / M + 1) := Nat.lt_mul_div_succ _ hMpos
  have hXlt : r * (2 * Eh) / M < B * (2 * Eh) := by
    rw [Nat.div_lt_iff_lt_mul hMpos]
    calc r * (2 * Eh) < B * M * (2 * Eh) := Nat.mul_lt_mul_of_pos_right hr (by omega)
      _ = B * (2 * Eh) * M := by ring
  generalize r * (2 * Eh) / M = X at hX1 hX2 hXlt ⊢
  refine ⟨hXlt, ?_⟩
  -- the pushed piece
  set T := r + 2 * A * i * P + i * i * (P * P) with hT
  have hsq : (A + i * P) * (A + i * P) = T + M * (B * g) := by
    have : (A + i * P) * (A + i * P) = A * A + 2 * A * i * P + i * i * (P * P) := by ring
    rw [this, ← hdm, hT]; ring
  have hG : (A + i * P) * (A + i * P) / M = B * g + T / M := by
    rw [hsq, Nat.add_mul_div_left _ _ hMpos, add_comm]
  -- the two inequalities of the cell
  have t1 : X * B * M ≤ B * (2 * Eh) * r := by
    calc X * B * M = B * (X * M) := by ring
      _ ≤ B * (r * (2 * Eh)) := Nat.mul_le_mul_left _ hX1
      _ = _ := by ring
  have t2 : Pn * i * M ≤ B * (2 * Eh) * (2 * A * i * P) := by
    rw [hMfac]
    calc Pn * i * (2 * P * B * (2 * Eh) * TL) = (Pn * TL) * (i * (2 * P * B * (2 * Eh))) := by ring
      _ ≤ A * (i * (2 * P * B * (2 * Eh))) := Nat.mul_le_mul_right _ hPnA
      _ = _ := by ring
  have u1 : B * (2 * Eh) * r < B * (X + 1) * M := by
    calc B * (2 * Eh) * r = B * (r * (2 * Eh)) := by ring
      _ < B * (M * (X + 1)) := Nat.mul_lt_mul_of_pos_left hX2 hBpos
      _ = _ := by ring
  have u2 : B * (2 * Eh) * (2 * A * i * P) ≤ (Pn + 1) * i * M := by
    rw [hMfac]
    calc B * (2 * Eh) * (2 * A * i * P) = A * (i * (2 * P * B * (2 * Eh))) := by ring
      _ ≤ (Pn + 1) * TL * (i * (2 * P * B * (2 * Eh))) := Nat.mul_le_mul_right _ hAPn
      _ = _ := by ring
  have u3 : B * (2 * Eh) * (i * i * (P * P)) ≤ Eh * M := by
    have hii : i * i ≤ B * B := Nat.mul_le_mul hilt.le hilt.le
    calc B * (2 * Eh) * (i * i * (P * P)) ≤ B * (2 * Eh) * (B * B * (P * P)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hii)
      _ = Eh * (2 * (B * B * B) * (P * P)) := by ring
      _ ≤ Eh * M := Nat.mul_le_mul_left _ hkey
  have h1 : (X * B + Pn * i) * M ≤ B * (2 * Eh) * T := by
    have e1 : (X * B + Pn * i) * M = X * B * M + Pn * i * M := by ring
    have e2 : B * (2 * Eh) * T = B * (2 * Eh) * r + B * (2 * Eh) * (2 * A * i * P)
        + B * (2 * Eh) * (i * i * (P * P)) := by rw [hT]; ring
    rw [e1, e2]
    omega
  have h2 : B * (2 * Eh) * T < (X * B + Pn * i + (B + i + Eh)) * M := by
    have e1 : (X * B + Pn * i + (B + i + Eh)) * M
        = B * (X + 1) * M + (Pn + 1) * i * M + Eh * M := by ring
    have e2 : B * (2 * Eh) * T = B * (2 * Eh) * r + B * (2 * Eh) * (2 * A * i * P)
        + B * (2 * Eh) * (i * i * (P * P)) := by rw [hT]; ring
    rw [e1, e2]
    omega
  have hw : B + i + Eh ≤ B * (2 * Eh) := by
    have a1 : B * 2 ≤ B * Eh := Nat.mul_le_mul_left _ hEh2
    have a2 : 1 * Eh ≤ B * Eh := Nat.mul_le_mul_right _ hBpos
    have a3 : B * (2 * Eh) = B * Eh + B * Eh := by ring
    omega
  obtain ⟨f1, f2, f3⟩ := push_fin_aux (X * B + Pn * i) (B * (2 * Eh)) T M (B + i + Eh) hMpos
    (by positivity) h1 h2 hw
  refine ⟨T / M, hG, f1, f2, fun hz => ?_⟩
  have := f3 hz
  omega

/-! ## The tile inequalities -/

/-- Boundary weight, indexed by the last bit `p` of the piece of `μ` above and the last bit `q` of
the piece of the output above: `10, 10, 9, 6` at `(0,0), (0,1), (1,0), (1,1)`. -/
def xiQ (p q : ℕ) : ℕ := if p = 0 then 10 else if q = 0 then 9 else 6

/-- Admissible pieces: free `i < 2^b`, compatible with the bit `p` above, sending the carry `κ` up
when `κ'` comes from below, with a free output piece `(i + ζ + κ') mod 2^b` compatible with the
bit `q` above. -/
def Adm (b ζ κ κ' p q : ℕ) : Finset ℕ :=
  (F b).filter fun i => ¬ (p = 1 ∧ top b i = 1) ∧ (i + ζ + κ') / 2 ^ b = κ ∧
    Free ((i + ζ + κ') % 2 ^ b) ∧ ¬ (q = 1 ∧ top b ((i + ζ + κ') % 2 ^ b) = 1)

/-- The weight of a pushed piece, with the worst case over the cell. -/
def wPush (w : ℕ → ℕ) (b e X Pn i : ℕ) : ℕ :=
  if pushFz b e X Pn i then max (w (pushV b e X Pn i)) (w (pushV b e X Pn i + 1))
  else w (pushV b e X Pn i)

/-- The weight of a queue piece that is not the top piece. -/
def wsum (φ : ℕ → ℕ → ℕ) (ζ : ℕ) : ℕ := φ 0 ζ + φ 1 ζ + φ 2 ζ

/-- **The queue tile inequality** for pieces of `b` bits, cells of precision `e`, weight `φ κ ζ` and
rate `num / den`: for every cell, every top piece `ζ`, every carry `κ` to send up, every carry `κ'`
from below and every pair `p, q` of bits above. -/
def QTile (b e : ℕ) (φ : ℕ → ℕ → ℕ) (num den : ℕ) : Prop :=
  ∀ X < 2 ^ (b + e), ∀ Pn, 2 ^ (b + e) ≤ Pn → 3 * Pn < 2 ^ (b + e + 2) → Free Pn →
    ∀ ζ, ∀ κ ≤ 2, ∀ κ' ≤ 2, ∀ p ≤ 1, ∀ q ≤ 1,
      den * ∑ i ∈ Adm b ζ κ κ' p q,
          xiQ (i % 2) ((i + ζ + κ') % 2) * wPush (wsum φ) b e X Pn i
        ≤ num * (xiQ p q * φ κ ζ)

/-- **The row inequality** for single-piece rows (`s = b`): the pushed piece is the next top piece,
so the carry `κ'` is paired with it exactly and the weight `g κ p q ζ` is general. -/
def RTile (b e : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (num den : ℕ) : Prop :=
  ∀ X < 2 ^ (b + e), ∀ Pn, 2 ^ (b + e) ≤ Pn → 3 * Pn < 2 ^ (b + e + 2) → Free Pn →
    ∀ ζ, ∀ κ ≤ 2, ∀ p ≤ 1, ∀ q ≤ 1,
      den * ∑ κ' ∈ Finset.range 3, ∑ i ∈ Adm b ζ κ κ' p q,
          wPush (g κ' (i % 2) ((i + ζ + κ') % 2)) b e X Pn i
        ≤ num * g κ p q ζ

/-- A queue certificate at rate `(8/5)^b`: weights at least `1`, queue weights within a factor
`(5/4)^b` of each other on the pushed range, and the tile inequality with cells of precision `3`. -/
def QTileAt (b : ℕ) : Prop :=
  ∃ φ : ℕ → ℕ → ℕ, (∀ κ ζ, 1 ≤ φ κ ζ) ∧
    (∃ lo hi, 0 < lo ∧ hi * 4 ^ b ≤ lo * 5 ^ b ∧
      ∀ ζ < 2 ^ (b + 1), lo ≤ wsum φ ζ ∧ wsum φ ζ ≤ hi) ∧
    QTile b 3 φ (8 ^ b) (5 ^ b)

/-- A single-piece row certificate at rate `(8/5)^b`. -/
def RTileAt (b : ℕ) : Prop :=
  ∃ g : ℕ → ℕ → ℕ → ℕ → ℕ, (∀ κ p q ζ, 1 ≤ g κ p q ζ) ∧
    (∃ hi, ∀ κ p q ζ, g κ p q ζ ≤ hi) ∧ RTile b 3 g (8 ^ b) (5 ^ b)

/-! ## The stratum -/

/-- The stratum `2^N ≤ μ < 2^(N+1)` of the real joint tree at level `n = N + 1 + s`, with the fuzz
`e` fixed: `μ` free and the output `μ + ⌊μ²/2^n⌋ + e` free. -/
def St (N s e : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ N) (2 ^ (N + 1))).filter fun μ => Free μ ∧ Free (Wout (N + 1 + s) μ e)

theorem mem_St {N s e μ : ℕ} : μ ∈ St N s e ↔
    (2 ^ N ≤ μ ∧ μ < 2 ^ (N + 1)) ∧ Free μ ∧ Free (Wout (N + 1 + s) μ e) := by
  simp [St]

end NormalNumbers.BorelClass.TopQueue
