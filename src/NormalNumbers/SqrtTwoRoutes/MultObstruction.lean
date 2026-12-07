/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DoubledPhaseObstruction
import NormalNumbers.SqrtTwoRoutes.CarrySound

/-!
# Every fixed odd multiplier eventually defeats the minimal-width parity method

The general obstruction: integer core in `DoubledPhaseObstruction.family`; packaging, digit
bridge and ensemble statement here.

Setting: odd `M > 1`, `B = 2^h` with `M < B < 2M`.  At width `k = 2ℓ` (`ℓ` arbitrarily large,
`2^ℓ ≡ 1 mod M`, `B ∣ 2^ℓ`) a `k`-bit state `r` is the periodic point `r / (2^k - 1)`.

* `top_read`, `window_rat`: the `m`-bit window (`m = k - h`) of `M r / (2^k - 1)` at digit
  position `j` is `(2^j M r mod (2^k - 1)) / B`, exactly (`MenuCount.code`).
* `direct_reads`, `repeated_reads`: an all-carry code (`CarrySound.SendsG`), direct `r` or
  repeated `r r`, forces its periodic point to read `W` (the true carry `M r / (2^k-1) < M` is
  one of the carries).
* `sgnk_rot_pow`: doubling mod `2^k - 1` rotates bits, so it preserves parity.
* **`obstruction`**: for every odd `M > 1` and every `L` there are `ℓ ≥ L` and an interior `W`
  such that every periodic preimage of `W`, every direct code and every repeated code for `W`
  is EVEN, and every odd state's `× M` output omits `W` at every digit position.
* **`odd_moment_zero`**: the uniform odd-parity ensemble has every proper `k`-position moment
  exactly zero (`char_sum_zero`, bit-flip involution).
* Kernel instance and control at `M = 3`, `ℓ = 4`: `three_even` (all three preimages of
  `W = 38` even, `three_nonvacuous`), `three_control` (`W = 37` has odd preimages `50, 220`).

Weight.  This is a NEGATIVE result about a METHOD: for a fixed `M`, the minimal-width parity
certificates (opposite-parity direct/repeated codes, as in `SevenPhase`, `MultPhase.cert7`)
cannot exist for these `W`, and no proper-moment premise at width `k` alone can force `W`
(the odd ensemble satisfies every proper-moment condition and omits `W`).  It says nothing
about `√2`, leaves every fixed small-width result (`cert7`, `all32_seven`) intact, and does not
cover multipliers that grow with the width.  The ensemble is a formal invariant mixture, not an
individual real; an individual irrational control is separate work.
Numerics: `experiments/mult_obstruction/check.py` (exhaustive, `M = 3, 5, 7, 11, 13`).
-/

namespace NormalNumbers.SqrtTwoRoutes.MultObstruction

open MultPhase TripleParity ParityWords CarrySound DoubledPhaseObstruction

/-! ## Reading a periodic point -/

/-- For `R < Q - 1` with `Q = 2^m B`, the top `m` bits of `R / (Q - 1)` are `R / B`. -/
theorem top_read {m B R : ℕ} (hB : 1 ≤ B) (hR : R + 1 < 2 ^ m * B) :
    2 ^ m * R / (2 ^ m * B - 1) = R / B := by
  set P := 2 ^ m with hP
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < B ∧ R = B * q + s :=
    ⟨R / B, R % B, Nat.mod_lt _ (by omega), (Nat.div_add_mod R B).symm⟩
  have hq : (B * q + s) / B = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, zero_add]
  rw [hq]
  have hqP : q < P := by
    by_contra hc
    push Not at hc
    have : B * P ≤ B * q := Nat.mul_le_mul_left _ hc
    nlinarith
  apply Nat.div_eq_of_lt_le
  · have : q * (P * B) ≤ P * (B * q + s) := by nlinarith
    calc q * (P * B - 1) ≤ q * (P * B) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := this
  · -- `P s + q + 1 < P B`
    have key : P * s + q + 1 < P * B := by
      rcases Nat.lt_or_ge (s + 1) B with h1 | h1
      · nlinarith
      · have hsB : s = B - 1 := by omega
        have hq2 : q + 1 < P := by
          by_contra hc
          push Not at hc
          have hqe : q = P - 1 := by omega
          subst hqe hsB
          have : B * (P - 1) + (B - 1) + 1 = P * B := by
            rcases P with _ | P
            · omega
            · rcases B with _ | B
              · omega
              · simp only [Nat.add_sub_cancel]; ring
          omega
        have : P * s ≤ P * B - P := by
          rw [hsB, Nat.mul_sub_one]
        have : P ≤ P * B := Nat.le_mul_of_pos_right _ (by omega)
        omega
    have e1 : P * (B * q + s) = q * (P * B) + P * s := by ring
    have e2 : (q + 1) * (P * B - 1) + (q + 1) = (q + 1) * (P * B) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by nlinarith)]
    have e3 : (q + 1) * (P * B) = q * (P * B) + P * B := by ring
    omega

/-- The window of the rational `M v / (2^(m+h) - 1)` scaled by `2^j`: its top `m` bits are
`(2^j M v mod (2^(m+h) - 1)) / 2^h`. -/
theorem window_rat (M m h v j : ℕ) (hk : 1 ≤ m + h) :
    MenuCount.code m ((2 : ℝ) ^ j * (M * ((v : ℝ) / (2 ^ (m + h) - 1)))) =
      ((2 ^ j * M * v % (2 ^ (m + h) - 1) / 2 ^ h : ℕ) : ℤ) := by
  set D := 2 ^ (m + h) - 1 with hD
  have hQ : 2 ≤ 2 ^ (m + h) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + h) := Nat.pow_le_pow_right (by norm_num) hk
  have hD1 : 1 ≤ D := by omega
  have hDr : ((D : ℕ) : ℝ) = (2 : ℝ) ^ (m + h) - 1 := by
    rw [hD, Nat.cast_sub (by omega)]; push_cast; ring
  set N0 := 2 ^ j * M * v with hN0
  set R := N0 % D with hR
  have hRD : R < D := Nat.mod_lt _ (by omega)
  have hsplit : (N0 : ℝ) = D * (N0 / D : ℕ) + R := by
    have := Nat.div_add_mod N0 D
    exact_mod_cast this.symm
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hx0 : (2 : ℝ) ^ j * (M * ((v : ℝ) / (2 ^ (m + h) - 1))) = (N0 : ℝ) / D := by
    rw [hDr, hN0]; push_cast; ring
  have hx : (2 : ℝ) ^ j * (M * ((v : ℝ) / (2 ^ (m + h) - 1))) = (N0 / D : ℕ) + (R : ℝ) / D := by
    rw [hx0, hsplit]
    field_simp
  have hfr : Int.fract ((2 : ℝ) ^ j * (M * ((v : ℝ) / (2 ^ (m + h) - 1)))) = (R : ℝ) / D := by
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, ?_, ⟨(N0 / D : ℕ), by rw [hx, add_sub_cancel_right, Int.cast_natCast]⟩⟩
    rw [div_lt_one hDpos]; exact_mod_cast hRD
  unfold MenuCount.code
  rw [hfr]
  have htop := top_read (m := m) (B := 2 ^ h) Nat.one_le_two_pow
    (R := R) (by rw [← pow_add]; omega)
  rw [← pow_add, ← hD] at htop
  rw [← htop, Int.floor_eq_iff]
  have h1 := Nat.div_add_mod (2 ^ m * R) D
  have h2 := Nat.mod_lt (2 ^ m * R) (show 0 < D by omega)
  set n := 2 ^ m * R / D
  have e : (2 : ℝ) ^ m * ((R : ℝ) / D) = ((2 ^ m * R : ℕ) : ℝ) / D := by push_cast; ring
  rw [e]
  constructor
  · rw [le_div_iff₀ hDpos]
    have : n * D ≤ 2 ^ m * R := by rw [Nat.mul_comm]; omega
    exact_mod_cast this
  · rw [div_lt_iff₀ hDpos]
    have : 2 ^ m * R < (n + 1) * D := by
      have := Nat.mul_comm D n; rw [Nat.add_mul, one_mul]; omega
    push_cast at this ⊢
    exact_mod_cast this

/-! ## Rotations preserve parity -/

/-- Doubling modulo `2^k - 1` rotates the `k` bits of a periodic state left by one. -/
theorem rot_bits {k r : ℕ} (hk : 1 ≤ k) (hr : r + 1 < 2 ^ k) (i : ℕ) (hi : i < k) :
    wk k (2 * r % (2 ^ k - 1)) i = wk k r ((i + 1) % k) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set t := r / 2 ^ k with ht
  set r0 := r % 2 ^ k with hr0
  have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hr0l : r0 < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hre : r = 2 ^ k * t + r0 := (Nat.div_add_mod r _).symm
  have ht2 : t < 2 := by
    by_contra hc; push Not at hc
    have : 2 ^ k * 2 ≤ 2 ^ k * t := Nat.mul_le_mul_left _ hc
    omega
  have hmod : 2 * r % (2 ^ (k + 1) - 1) = 2 * r0 + t := by
    have e : 2 * r = (2 * r0 + t) + t * (2 ^ (k + 1) - 1) := by
      have h1 : t * (2 ^ (k + 1) - 1) + t = t * 2 ^ (k + 1) := by
        rw [← Nat.mul_succ]; congr 1; have := Nat.one_le_two_pow (n := k + 1); omega
      have h2 : t * 2 ^ (k + 1) = 2 * (2 ^ k * t) := by rw [hP]; ring
      omega
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    interval_cases t <;> omega
  rw [hmod]
  unfold wk
  rcases Nat.lt_or_ge (i + 1) (k + 1) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    -- here `i < k`
    have hik : i < k := by omega
    have hdiv : (2 * r0 + t) / 2 = r0 := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ht2, zero_add]
    set e := k - 1 - i with he
    rw [show k + 1 - 1 - i = e + 1 by omega, show k + 1 - 1 - (i + 1) = e by omega,
      pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
    rw [hre, show 2 ^ k = 2 ^ e * 2 ^ (i + 1) by rw [← pow_add]; congr 1; omega,
      show 2 ^ e * 2 ^ (i + 1) * t + r0 = r0 + 2 ^ e * (2 ^ (i + 1) * t) by ring,
      Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod,
      show 2 ^ (i + 1) * t = 2 * (2 ^ i * t) by rw [pow_succ]; ring, Nat.mul_mod_right]
    simp
  · have hik : i = k := by omega
    subst hik
    rw [Nat.mod_self, show i + 1 - 1 - i = 0 by omega, show i + 1 - 1 - 0 = i by omega]
    simp only [pow_zero, Nat.div_one]
    rw [← ht]
    omega

theorem sgnk_rot {k r : ℕ} (hk : 1 ≤ k) (hr : r + 1 < 2 ^ k) :
    sgnk k (2 * r % (2 ^ k - 1)) = sgnk k r := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold sgnk
  rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun i => sg (wk (k + 1) r i))]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [rot_bits hk hr i (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [rot_bits hk hr k (by omega), Nat.mod_self]

theorem sgnk_rot_pow {k r : ℕ} (hk : 1 ≤ k) (hr : r + 1 < 2 ^ k) (j : ℕ) :
    sgnk k (2 ^ j * r % (2 ^ k - 1)) = sgnk k r := by
  induction j with
  | zero => rw [pow_zero, one_mul, Nat.mod_eq_of_lt (by omega)]
  | succ j ih =>
    have hlt : 2 ^ j * r % (2 ^ k - 1) + 1 < 2 ^ k := by
      have := Nat.mod_lt (2 ^ j * r) (show 0 < 2 ^ k - 1 by omega); omega
    rw [← ih, ← sgnk_rot hk hlt, Nat.mul_mod_mod, pow_succ]
    congr 2
    ring

/-- The all-ones state of even width is even. -/
theorem sgnk_top (l : ℕ) : sgnk (l + l) (2 ^ (l + l) - 1) = 1 := by
  have e : 2 ^ (l + l) - 1 = (2 ^ l + 1) * (2 ^ l - 1) := by
    obtain ⟨w, hw⟩ : ∃ w, 2 ^ l = w + 1 :=
      ⟨2 ^ l - 1, by have := Nat.one_le_two_pow (n := l); omega⟩
    rw [pow_add, hw, Nat.add_sub_cancel]
    ring_nf
    omega
  rw [e]
  exact doubled_sign l _ (by have := Nat.one_le_two_pow (n := l); omega)

/-! ## A sending code fixes the periodic residue -/

/-- If the `k`-bit code `r` (a periodic state, `r < 2^k - 1`) sends `W` for every carry, then
the periodic point `M r / (2^k - 1)` reads `W`: its residue lies in the `W` cell.  The carry
used is the true one, `M r / (2^k - 1) < M`. -/
theorem direct_reads {M h m r W : ℕ} (hM : 1 ≤ M) (hr : r + 1 < 2 ^ (m + h))
    (hs : SendsG M r (m + h) m W) : M * r % (2 ^ (m + h) - 1) / 2 ^ h = W := by
  set D := 2 ^ (m + h) - 1 with hD
  have hD1 : D + 1 = 2 ^ (m + h) := by omega
  have hc : M * r / D < M := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hM
  have := hs _ hc
  have e := Nat.div_add_mod (M * r) D
  have hV := Nat.mod_lt (M * r) (show 0 < D by omega)
  rw [show M * r + M * r / D = M * r / D * 2 ^ (m + h) + M * r % D by
      rw [← hD1]; nlinarith [e],
    Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
    show m + h - m = h by omega] at this
  exact this

/-- The same for the repeated block `r r` of width `2k`, value `(2^k + 1) r`. -/
theorem repeated_reads {M h m r W : ℕ} (hM1 : 1 ≤ M) (hr : r + 1 < 2 ^ (m + h))
    (hs : SendsG M ((2 ^ (m + h) + 1) * r) (2 * (m + h)) m W) :
    M * r % (2 ^ (m + h) - 1) / 2 ^ h = W := by
  set Q := 2 ^ (m + h) with hQ
  set D := Q - 1 with hD
  have hD1 : D + 1 = Q := by omega
  have hM : 0 < M := hM1
  have hc : M * r / D < M := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hM
  have := hs _ hc
  set a := M * r / D
  set V := M * r % D
  have e : D * a + V = M * r := Nat.div_add_mod (M * r) D
  have hV : V < D := Nat.mod_lt _ (by omega)
  have hsum : M * ((Q + 1) * r) + a = a * Q ^ 2 + V * (Q + 1) := by
    rw [← hD1, show M * ((D + 1 + 1) * r) = (D + 2) * (M * r) by ring, ← e]
    ring
  have hlt : V * (Q + 1) < Q ^ 2 := by
    have : V + 2 ≤ Q := by omega
    nlinarith
  have hpow : 2 ^ (2 * (m + h)) = Q ^ 2 := by rw [hQ, ← pow_mul, Nat.mul_comm]
  have hVQ : V < Q := by omega
  have hQ0 : 0 < Q := by omega
  have key : (M * ((Q + 1) * r) + a) % 2 ^ (2 * (m + h)) / 2 ^ (2 * (m + h) - m) =
      V / 2 ^ h := by
    rw [hsum, hpow, Nat.mul_comm a, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt, show 2 * (m + h) - m = (m + h) + h by omega, pow_add, ← hQ,
      ← Nat.div_div_eq_div_mul, show V * (Q + 1) = V + Q * V by ring,
      Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt hVQ, zero_add]
  rw [key] at this
  exact this

/-! ## The packaged obstruction -/

/-- **The general obstruction**.  For every odd
`M > 1` with `M < B = 2^h < 2M` there are arbitrarily large `ℓ` and a strictly interior target
`W` of width `m = 2ℓ - h` such that, at code width `k = 2ℓ`:
* every periodic state `r` whose `× M` residue reads `W` is even;
* every all-carry direct code for `W` is even;
* every all-carry repeated code `r r` for `W` is even;
* the rational `M r / (2^k - 1)` of an odd state `r` reads `W` at NO digit position `j`.
So the minimal-width parity method has no opposite-parity certificate for `W`, and the uniform
odd-parity periodic ensemble omits `W` from its `× M` outputs. -/
theorem obstruction (M h L : ℕ) (hm : 1 < M) (ho : Odd M) (hmB : M < 2 ^ h)
    (hBM : 2 ^ h < 2 * M) :
    ∃ l ≥ L, h ≤ l ∧ ∃ W : ℕ, 0 < W ∧ 2 ^ h * (W + 1) + 1 < 2 ^ (l + l) ∧
      (∀ r < 2 ^ (l + l), M * r % (2 ^ (l + l) - 1) / 2 ^ h = W → sgnk (l + l) r = 1) ∧
      (∀ b < 2 ^ (l + l), SendsG M b (l + l) (l + l - h) W → sgnk (l + l) b = 1) ∧
      (∀ r < 2 ^ (l + l),
        SendsG M ((2 ^ (l + l) + 1) * r) (2 * (l + l)) (l + l - h) W → sgnk (l + l) r = 1) ∧
      (∀ r < 2 ^ (l + l), sgnk (l + l) r = -1 → ∀ j : ℕ,
        MenuCount.code (l + l - h) ((2 : ℝ) ^ j * (M * ((r : ℝ) / (2 ^ (l + l) - 1)))) ≠ W) := by
  obtain ⟨l, hl, hhl, W, hW0, hcap, hfam⟩ := family M h L hm ho hmB hBM
  lift W to ℕ using hW0.le with Wn
  have hh1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0; simp at hmB; omega
    · exact h0
  have hk : 1 ≤ l + l := by omega
  have e : l + l - h + h = l + l := by omega
  have hQ1 : 1 ≤ 2 ^ (l + l) := Nat.one_le_two_pow
  have hcap' : 2 ^ h * (Wn + 1) + 1 < 2 ^ (l + l) := by
    have : ((2 ^ h * (Wn + 1) + 1 : ℕ) : ℤ) < ((2 ^ (l + l) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  -- the residue form
  have hres : ∀ r < 2 ^ (l + l), M * r % (2 ^ (l + l) - 1) / 2 ^ h = Wn →
      sgnk (l + l) r = 1 := by
    intro r hr hread
    set R := M * r % (2 ^ (l + l) - 1) with hR
    have hcast : (R : ℤ) = (M : ℤ) * r % ((2 : ℤ) ^ (l + l) - 1) := by
      rw [hR, Int.natCast_mod, Nat.cast_sub hQ1]; push_cast; rfl
    have h1 := Nat.div_mul_le_self R (2 ^ h)
    have h2 := Nat.lt_div_mul_add (a := R) (show 0 < 2 ^ h by positivity)
    rw [hread] at h1 h2
    apply hfam r hr
    · rw [← hcast]; exact_mod_cast (by rw [Nat.mul_comm] at h1; exact h1)
    · rw [← hcast]
      exact_mod_cast (by rw [Nat.mul_add, mul_one, Nat.mul_comm]; exact h2)
  refine ⟨l, hl, hhl, Wn, by exact_mod_cast hW0, hcap', hres, ?_, ?_, ?_⟩
  · intro b hb hs
    rcases Nat.lt_or_ge (b + 1) (2 ^ (l + l)) with hbt | hbt
    · have := direct_reads (M := M) (r := b) (W := Wn) (m := l + l - h) (h := h) (by omega)
        (by rw [e]; exact hbt)
        (by rw [e]; exact hs)
      rw [e] at this
      exact hres b hb this
    · rw [show b = 2 ^ (l + l) - 1 by omega]; exact sgnk_top l
  · intro r hr hs
    rcases Nat.lt_or_ge (r + 1) (2 ^ (l + l)) with hrt | hrt
    · have := repeated_reads (M := M) (r := r) (W := Wn) (m := l + l - h) (h := h)
        (by omega) (by rw [e]; exact hrt)
        (by rw [e]; exact hs)
      rw [e] at this
      exact hres r hr this
    · rw [show r = 2 ^ (l + l) - 1 by omega]; exact sgnk_top l
  · intro r hr hodd j hread
    have hw := window_rat M (l + l - h) h r j (by omega)
    rw [e] at hw
    rw [hw] at hread
    have hread' : 2 ^ j * M * r % (2 ^ (l + l) - 1) / 2 ^ h = Wn := by exact_mod_cast hread
    have hrt : r + 1 < 2 ^ (l + l) := by
      by_contra hc
      rw [show r = 2 ^ (l + l) - 1 by omega, sgnk_top l] at hodd
      norm_num at hodd
    set D := 2 ^ (l + l) - 1 with hD
    have hr' : 2 ^ j * r % D < 2 ^ (l + l) := by
      have := Nat.mod_lt (2 ^ j * r) (show 0 < D by omega); omega
    have hrot := sgnk_rot_pow hk hrt j
    have hM' : M * (2 ^ j * r % D) % D / 2 ^ h = Wn := by
      rw [Nat.mul_mod_mod, show M * (2 ^ j * r) = 2 ^ j * M * r by ring]; exact hread'
    have := hres _ hr' hM'
    rw [hrot, hodd] at this
    norm_num at this

/-! ## The odd ensemble has no proper moment -/

theorem wk_testBit (k v i : ℕ) : wk k v i = (v.testBit (k - 1 - i)).toNat := by
  unfold wk; rw [Nat.toNat_testBit]

/-- Flipping bit `i0` of a `k`-bit code. -/
theorem wk_flip {k v i i0 : ℕ} (hi : i < k) (hi0 : i0 < k) :
    wk k (v ^^^ 2 ^ (k - 1 - i0)) i = if i = i0 then 1 - wk k v i else wk k v i := by
  rw [wk_testBit, wk_testBit, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : i = i0
  · subst h; cases v.testBit (k - 1 - i) <;> simp
  · have : ¬ (k - 1 - i0 = k - 1 - i) := by omega
    simp [h, this]

/-- **Character sums vanish**: for a nonempty `s ⊆ {0, …, k-1}`,
`Σ_{v < 2^k} Π_{i ∈ s} sg (bit i of v) = 0`. -/
theorem char_sum_zero {k : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range k) (hne : s.Nonempty) :
    ∑ v ∈ Finset.range (2 ^ k), ∏ i ∈ s, sg (wk k v i) = 0 := by
  obtain ⟨i0, hi0⟩ := hne
  have hi0k : i0 < k := Finset.mem_range.mp (hs hi0)
  set p := k - 1 - i0 with hp
  have hpk : 2 ^ p < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have flip : ∀ v, ∏ i ∈ s, sg (wk k (v ^^^ 2 ^ p) i) = -∏ i ∈ s, sg (wk k v i) := by
    intro v
    rw [← Finset.mul_prod_erase s _ hi0, ← Finset.mul_prod_erase s _ hi0]
    have hrest : ∏ i ∈ s.erase i0, sg (wk k (v ^^^ 2 ^ p) i) = ∏ i ∈ s.erase i0, sg (wk k v i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne := Finset.ne_of_mem_erase hi
      have hik : i < k := Finset.mem_range.mp (hs (Finset.mem_of_mem_erase hi))
      rw [wk_flip hik hi0k, if_neg hne]
    rw [hrest, wk_flip hi0k hi0k, if_pos rfl]
    have hb := wk_lt k v i0
    interval_cases (wk k v i0) <;> simp [sg]
  refine Finset.sum_involution (fun v _ => v ^^^ 2 ^ p) ?_ ?_ ?_ ?_
  · intro v _; rw [flip]; ring
  · intro v _ _ heq
    have := congrArg (fun x => x.testBit p) heq
    simp [Nat.testBit_xor] at this
  · intro v hv
    exact Finset.mem_range.mpr (Nat.xor_lt_two_pow (Finset.mem_range.mp hv) hpk)
  · intro v _
    simp

/-- **The uniform odd-parity ensemble has every proper moment zero**: for every proper nonempty
index set `t ⊊ {0, …, k-1}`, the sum of the character `Π_{i ∈ t} sg (bit i)` over the odd
`k`-bit codes is `0`.  (Rotations of odd states are odd, `sgnk_rot_pow`, so the same holds at
every phase of the periodic ensemble.) -/
theorem odd_moment_zero {k : ℕ} {t : Finset ℕ} (ht : t ∈ proper k) :
    ∑ v ∈ (Finset.range (2 ^ k)).filter (fun v => sgnk k v = -1), ∏ i ∈ t, sg (wk k v i) = 0 := by
  unfold proper at ht
  rw [Finset.mem_filter, Finset.mem_powerset] at ht
  obtain ⟨hsub, hne, hfull⟩ := ht
  set c := Finset.range k \ t with hc
  have hcne : c.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, hc, Ne, Finset.sdiff_eq_empty_iff_subset]
    exact fun h => hfull (Finset.Subset.antisymm hsub h)
  have hsplit : ∀ v, sgnk k v * ∏ i ∈ t, sg (wk k v i) = ∏ i ∈ c, sg (wk k v i) := by
    intro v
    unfold sgnk
    rw [← Finset.prod_sdiff hsub, ← hc, mul_assoc]
    have hsq : (∏ i ∈ t, sg (wk k v i)) * ∏ i ∈ t, sg (wk k v i) = 1 := by
      rcases prod_pm t (wk k v) (wk_lt k v) with h | h <;> rw [h] <;> norm_num
    rw [hsq, mul_one]
  have h2 : 2 * ∑ v ∈ (Finset.range (2 ^ k)).filter (fun v => sgnk k v = -1),
      ∏ i ∈ t, sg (wk k v i) =
      ∑ v ∈ Finset.range (2 ^ k), ∏ i ∈ t, sg (wk k v i) -
        ∑ v ∈ Finset.range (2 ^ k), ∏ i ∈ c, sg (wk k v i) := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hsplit v]
    rcases sgnk_pm k v with h | h <;> rw [h] <;> simp
    ring
  rw [char_sum_zero hsub (Finset.nonempty_iff_ne_empty.mpr hne),
    char_sum_zero (Finset.sdiff_subset) hcne, sub_zero] at h2
  omega

/-! ## Kernel instance and control at `M = 3`, `ℓ = 4` -/

/-- Every period-8 state whose `× 3` residue reads `W = 38` is even. -/
theorem three_even : ∀ r < 256, 3 * r % 255 / 4 = 38 → sgnk 8 r = 1 := by
  decide +kernel

/-- Non-vacuity: `51 = 17 · 3` reads `38`. -/
theorem three_nonvacuous : 3 * 51 % 255 / 4 = 38 ∧ sgnk 8 51 = 1 := by decide +kernel

/-- Control: the neighbouring word `W = 37` has the odd preimage `50`. -/
theorem three_control : 3 * 50 % 255 / 4 = 37 ∧ sgnk 8 50 = -1 := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.MultObstruction
