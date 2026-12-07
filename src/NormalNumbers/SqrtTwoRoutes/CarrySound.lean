/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Width-generic soundness of direct and repeated certificates under `× M`

The bridge that turns a finite carry automaton certificate into certificates at every width.
Natural numbers only.

Setting: `M ≥ 1`, `B = 2^h ≥ M`, target width `m`, code width `k = m + h`, `Q = 2^k`.  The
predicate `SendsG M v a m W` says that the `a`-bit code `v`, multiplied by `M` with any carry
`c < M`, has top `m` bits `W`: `((M v + c) % 2^a) / 2^(a - m) = W`.

* `direct_sound`: if `M b ≡ B W + t (mod Q)` with `t + M ≤ B` and `W < 2^m`, then
  `SendsG M b k m W`.
* **`repeated_sound`** (cyclic carry): if `r < Q`, `M r = V + a (Q - 1)` with `V = B W + t`,
  `t + M ≤ B`, `0 < V` and `V + 2 ≤ Q`, then the `2k`-bit block `r r` (value `(Q + 1) r`)
  satisfies `SendsG M ((Q + 1) r) (2 k) m W`.  Proof: `M (Q + 1) r = a Q² + L` with
  `L = V Q + V + c - a ∈ [Q B W, Q B (W + 1))`, using `a < M` (from `0 < V`, `r < Q`).
  Equivalently the periodic point `M r / (Q - 1)` has fractional part `V / (Q - 1)` well inside
  the `W` cylinder.
* `repeated_needs_interior` (teeth, kernel): `M = 3`, `h = 2`, `m = 1`, `r = 7`, `a = 3`
  satisfies the cyclic-carry relation with `V = 0`, yet `r r` does not send `W = 0`; the
  hypothesis `0 < V` is load-bearing.
-/

namespace NormalNumbers.SqrtTwoRoutes.CarrySound

/-- The `a`-bit code `v` sends every carry `c < M` to the top-`m` value `W` under `× M`. -/
def SendsG (M v a m W : ℕ) : Prop := ∀ c < M, ((M * v + c) % 2 ^ a) / 2 ^ (a - m) = W

/-- **Direct soundness.** -/
theorem direct_sound {M h m b W t : ℕ} (hW : W < 2 ^ m)
    (hb : (M * b) % 2 ^ (m + h) = 2 ^ h * W + t) (ht : t + M ≤ 2 ^ h) :
    SendsG M b (m + h) m W := by
  intro c hc
  set Q := 2 ^ (m + h)
  set B := 2 ^ h
  have hQ : Q = 2 ^ m * B := by simp only [Q, B]; rw [pow_add]
  have hWB : B * W + B ≤ Q := by
    rw [hQ]; have : W + 1 ≤ 2 ^ m := hW; nlinarith
  have e := Nat.div_add_mod (M * b) Q
  rw [hb] at e
  have hmod : (M * b + c) % Q = B * W + t + c := by
    rw [← e, show Q * (M * b / Q) + (B * W + t) + c = (B * W + t + c) + Q * (M * b / Q) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod, show m + h - m = h by omega]
  show (B * W + t + c) / B = W
  exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)

/-- **Repeated soundness with a cyclic carry.** -/
theorem repeated_sound {M h m r a W t : ℕ} (hM : 1 ≤ M) (hMB : M ≤ 2 ^ h)
    (hr : r < 2 ^ (m + h))
    (hrel : M * r = (2 ^ h * W + t) + a * (2 ^ (m + h) - 1)) (ht : t + M ≤ 2 ^ h)
    (hV0 : 0 < 2 ^ h * W + t) (hV1 : 2 ^ h * W + t + 2 ≤ 2 ^ (m + h)) :
    SendsG M ((2 ^ (m + h) + 1) * r) (2 * (m + h)) m W := by
  intro c hc
  set Q := 2 ^ (m + h) with hQdef
  set B := 2 ^ h with hBdef
  set V := B * W + t with hVdef
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hBQ : B ≤ Q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQB : Q = 2 ^ m * B := by simp only [Q, B]; rw [pow_add]
  -- `a < M`
  have ha : a < M := by
    by_contra hge
    push Not at hge
    have h1 : M * (Q - 1) ≤ a * (Q - 1) := Nat.mul_le_mul_right _ hge
    have h2 : M * r ≤ M * (Q - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  -- the identity `M (Q + 1) r + c = a Q² + L`
  set L := V * Q + V + c - a with hL
  have haV : a ≤ V * Q := by
    have : 1 ≤ V := hV0
    have : a ≤ Q := by omega
    nlinarith
  have hid : M * ((Q + 1) * r) + c = a * (Q * Q) + L := by
    have hrelZ : (M : ℤ) * r = V + a * ((Q : ℤ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hrel
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hQ1, Nat.cast_one] at this
      simp only [V, Nat.cast_add, Nat.cast_mul]
      linarith
    have hLZ : (L : ℤ) = V * Q + V + c - a := by
      simp only [L]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have : ((M * ((Q + 1) * r) + c : ℕ) : ℤ) = ((a * (Q * Q) + L : ℕ) : ℤ) := by
      push_cast; rw [hLZ]; linear_combination ((Q : ℤ) + 1) * hrelZ
    exact_mod_cast this
  have hLlt : L < Q * Q := by
    have h1 : (V + 2) * Q ≤ Q * Q := Nat.mul_le_mul_right _ hV1
    have h2 : L ≤ V * Q + V + c := Nat.sub_le _ _
    have h3 : c < Q := by omega
    have h4 : V * Q + 2 * Q ≤ Q * Q := by
      have e : (V + 2) * Q = V * Q + 2 * Q := by ring
      omega
    omega
  have hmod : (M * ((Q + 1) * r) + c) % (Q * Q) = L := by
    rw [hid, show a * (Q * Q) + L = L + (Q * Q) * a by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hLlt]
  have hpow : 2 ^ (2 * (m + h)) = Q * Q := by simp only [Q]; rw [two_mul, pow_add]
  have hpow2 : 2 ^ (2 * (m + h) - m) = Q * B := by
    simp only [Q, B]; rw [show 2 * (m + h) - m = (m + h) + h by omega, pow_add]
  rw [hpow, hmod, hpow2]
  -- `Q B W ≤ L < Q B (W + 1)`
  have hlow : Q * B * W ≤ L := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · have hW1 : 1 ≤ W := by
        rcases Nat.eq_zero_or_pos W with hw | hw
        · exfalso
          have : V = 0 := by rw [hVdef, hw, h0]; ring
          omega
        · exact hw
      have hBW : B ≤ B * W := Nat.le_mul_of_pos_right _ hW1
      have : M ≤ V := by rw [hVdef, h0, add_zero]; omega
      have : Q * B * W = V * Q := by rw [hVdef, h0]; ring
      omega
    · have haQ : a ≤ Q := by omega
      have : Q ≤ t * Q := Nat.le_mul_of_pos_left _ h0
      have : V * Q = Q * B * W + t * Q := by rw [hVdef]; ring
      omega
  have hhigh : L < Q * B * (W + 1) := by
    have e1 : V * Q = Q * B * W + t * Q := by rw [hVdef]; ring
    have h3 : (t + M) * Q ≤ B * Q := Nat.mul_le_mul_right _ ht
    have e3 : (t + M) * Q = t * Q + M * Q := by ring
    have e4 : Q * B * (W + 1) = Q * B * W + B * Q := by ring
    have h5 : M + Q ≤ M * Q + 1 := by nlinarith
    have h6 : L ≤ V * Q + V + c := Nat.sub_le _ _
    omega
  exact Nat.div_eq_of_lt_le (by rw [mul_comm]; exact hlow) (by rw [mul_comm]; exact hhigh)

instance (M v a m W : ℕ) : Decidable (SendsG M v a m W) := by unfold SendsG; infer_instance

/-- Teeth: the interior hypothesis `0 < V` is needed. -/
theorem repeated_needs_interior :
    3 * 7 = (2 ^ 2 * 0 + 0) + 3 * (2 ^ (1 + 2) - 1) ∧
      ¬ SendsG 3 ((2 ^ (1 + 2) + 1) * 7) (2 * (1 + 2)) 1 0 := by decide

end NormalNumbers.SqrtTwoRoutes.CarrySound
