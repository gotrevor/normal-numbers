/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Emergence.Transverse

/-!
# The affine-state identity, and the two sporadic locks at `q = 7`

**The identity behind every phase argument** (`affine_state`).  For odd `q`, after `m` steps
`T^m x = T^m (x mod 2^m) + q^t · (x / 2^m)`, with `t` the number of odd steps so far.  The orbit
splits exactly into what the digits already read have produced (an integer, the *constant*) and
`q^t` times the digits not yet read.  `Transverse.itin_mod` is its parity shadow, and the phases
of `LockedCell.lean` are the special case where the constant can be named.

**The `q = 7` locks.**  For `7x + 1`, both "digits avoid `11`, itinerary avoids `00`" and
"digits avoid `00`, itinerary avoids `11`" leave exactly the alternating strings
(`locked_seven_no11_no00`, `locked_seven_no00_no11`): two nodes per level.  The states are
* `A`: `x_m = 7^t z_m + c`, reached with digit `m` equal to `1`;
* `B`: `x_m = 7^t z_m + 2 c`, reached with digit `m` equal to `0`;
with `3 c + 1 = 7^t` throughout (so `c` is even), starting from `t = 0`, `c = 0`.  `A` steps to
`B` with `t + 1` (`sevenA_step`), `B` steps to `A` (`sevenB_step`), and in each cell one of the
two constraints forces the next digit while the other is then automatically satisfied.

**What the three proved cells have in common** (observation, not a theorem).  In every state the
constant is `r - q^t ζ` for a rational pair: digits `ζ ∈ {-1/3, -2/3}` (the two alternating
2-adic integers) and orbit value `r`.  For `q = 7`, `r = ζ`: the points `-1/3 ↔ -2/3` form a
2-cycle of `7x + 1` whose parity sequence equals its own binary expansion, i.e. `-1/3` is a
fixed point of the `7x + 1` conjugacy map.  For `q = 3` (`LockedCell.lean`), `r` is `0` in phase C
and `1` in phase G.  So each of the three *proved* locks is carried by a rational point whose digits and
itinerary are both periodic with period two.  Period two is not the criterion: the multi-word
locked cells `{11, 0000} ∣ {11, 0000}` and `{11, 0000} ∣ {11, 000}` at `q = 3` are carried by
points with digits of period 4 and itinerary of period 3 (the cycle through `1/5`), seen
numerically at depth 22.  The common feature so far is a rational cycle; a criterion is open.

Brute-force checks with a failing control: `experiments/conjugate_drift/locked_seven.py`.

**Weight.**  One general identity (elementary, and the right bookkeeping for this whole
direction) and two more locked cells proved completely.  Three cells do not make a criterion.
-/

namespace NormalNumbers.Emergence.LockedSeven

open NormalNumbers.ConjugateDrift.Parallels NormalNumbers.Emergence.Transverse

theorem qx1_add (q x K : ℕ) :
    qx1 q (x + 2 * K) = qx1 q x + q ^ (if x % 2 = 1 then 1 else 0) * K := by
  unfold qx1
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [if_pos (show (x + 2 * K) % 2 = 0 by omega), if_pos h, if_neg (by omega), pow_zero, one_mul]
    omega
  · simp only [h, if_true, pow_one]
    rw [if_neg (by omega), if_neg (by omega), show q * (x + 2 * K) + 1 = (q * x + 1) + 2 * (q * K) by ring]
    omega

theorem iter_add_pow (q m : ℕ) : ∀ x y, (qx1 q)^[m] (x + 2 ^ m * y) =
    (qx1 q)^[m] x + q ^ ((List.range m).countP (itin q x)) * y := by
  induction m with
  | zero => intro x y; simp
  | succ m ih =>
    intro x y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show x + 2 ^ (m + 1) * y = x + 2 * (2 ^ m * y) by ring, qx1_add,
      show q ^ (if x % 2 = 1 then 1 else 0) * (2 ^ m * y) = 2 ^ m * (q ^ (if x % 2 = 1 then 1 else 0) * y) by ring,
      ih, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    have hc : (List.range m).countP (itin q x ∘ Nat.succ) = (List.range m).countP (itin q (qx1 q x)) := by
      congr 1
    rw [hc]
    have h0 : itin q x 0 = (x % 2 == 1) := by simp [itin]
    rw [h0]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, pow_succ, mul_assoc]

/-- **Affine state.**  The `m`-th iterate is the `m`-th iterate of the residue plus `q ^ t` times
the unread digits.

English proof: induction on `m`, generalizing over `x`.  Write
`x = 2 ^ (m + 1) * h + r` with `r < 2 ^ (m + 1)`.  The first `m` steps of `x` and of `r` have the
same parities (`Transverse.itin_mod`), so by the induction hypothesis applied to both,
`T^m x - T^m r = q ^ t * (x / 2 ^ m - r / 2 ^ m) = q ^ t * (2 * h)` with the same `t`.
`T^m x` and `T^m r` then have the same parity; an even step halves the difference
(`q ^ t * h`, `t` unchanged) and an odd step sends it to `q * (difference) / 2 = q ^ (t + 1) * h`.
Natural subtraction can be avoided by stating the step for the pair directly:
if `T^m x = T^m r + q ^ t * (2 * h)` with equal parities then the next iterates differ by
`q ^ t' * h`. -/
theorem affine_state (q : ℕ) (hq : q % 2 = 1) (m x : ℕ) :
    (qx1 q)^[m] x =
      (qx1 q)^[m] (x % 2 ^ m) + q ^ ((List.range m).countP (itin q x)) * (x / 2 ^ m) := by
  conv_lhs => rw [← Nat.mod_add_div x (2 ^ m)]
  rw [iter_add_pow]
  congr 3
  apply List.countP_congr
  intro i hi
  rw [itin_mod q hq m x i (List.mem_range.mp hi)]

/-- State `A` to state `B`: an odd step.  English proof: the argument is odd
(`7 ^ t` odd, `c` even because `3 c + 1` is odd); `7 * (7 ^ t * (2 z + 1) + c) + 1 =
2 * 7 ^ (t + 1) * z + 7 ^ (t + 1) + 7 c + 1` and `7 ^ (t + 1) = 21 c + 7`. -/
theorem sevenA_step (t z c : ℕ) (h : 3 * c + 1 = 7 ^ t) :
    qx1 7 (7 ^ t * (2 * z + 1) + c) = 7 ^ (t + 1) * z + 2 * (7 * c + 2) := by
  rw [show 7 ^ t * (2 * z + 1) + c = 2 * (7 ^ t * z) + 7 ^ t + c by ring,
    show 7 ^ (t + 1) * z = 7 * (7 ^ t * z) by ring, ← h]
  generalize 7 ^ t * z = w
  unfold qx1; split_ifs <;> omega

/-- State `B` to state `A`: an even step. -/
theorem sevenB_step (t z c : ℕ) : qx1 7 (7 ^ t * (2 * z) + 2 * c) = 7 ^ t * z + c := by
  rw [show 7 ^ t * (2 * z) + 2 * c = 2 * (7 ^ t * z + c) by ring]
  generalize 7 ^ t * z + c = w
  unfold qx1; split_ifs <;> omega

/-- Fully alternating digits on `[0, n)`. -/
def Alt (n x : ℕ) : Prop := ∃ s : ℕ, s ≤ 1 ∧ ∀ i < n, x.testBit i = decide ((i + s) % 2 = 0)

theorem ok_unpack1 {n x : ℕ} (h : ok 7 [[true, true]] [[false, false]] n x = true) :
    (∀ i, i + 1 < n → x / 2 ^ i % 2 = 0 ∨ x / 2 ^ (i + 1) % 2 = 0) ∧
    (∀ i, i + 1 < n → (qx1 7)^[i] x % 2 = 1 ∨ (qx1 7)^[i + 1] x % 2 = 1) := by
  simp only [ok, occurs, itin] at h
  simp at h
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨j, hj, hb⟩ := h.1 i (by omega)
    interval_cases j <;> simp [Nat.testBit_eq_decide_div_mod_eq] at hb <;> omega
  · obtain ⟨j, hj, hb⟩ := h.2 i (by omega)
    interval_cases j <;> simp [-Function.iterate_succ] at hb <;> omega

theorem ok_unpack2 {n x : ℕ} (h : ok 7 [[false, false]] [[true, true]] n x = true) :
    (∀ i, i + 1 < n → x / 2 ^ i % 2 = 1 ∨ x / 2 ^ (i + 1) % 2 = 1) ∧
    (∀ i, i + 1 < n → (qx1 7)^[i] x % 2 = 0 ∨ (qx1 7)^[i + 1] x % 2 = 0) := by
  simp only [ok, occurs, itin] at h
  simp at h
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨j, hj, hb⟩ := h.1 i (by omega)
    interval_cases j <;> simp [Nat.testBit_eq_decide_div_mod_eq] at hb <;> omega
  · obtain ⟨j, hj, hb⟩ := h.2 i (by omega)
    interval_cases j <;> simp [-Function.iterate_succ] at hb <;> omega

theorem div_two_pow_succ (x m : ℕ) : x / 2 ^ (m + 1) = x / 2 ^ m / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem seven_odd (t : ℕ) : 7 ^ t % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))

theorem mul_odd_mod (a z : ℕ) (ha : a % 2 = 1) : a * z % 2 = z % 2 := by
  rw [Nat.mul_mod, ha, one_mul, Nat.mod_mod]

/-- The two affine states at position `m`. -/
def St (x m : ℕ) : Prop := ∃ t c, 3 * c + 1 = 7 ^ t ∧
  (((qx1 7)^[m] x = 7 ^ t * (x / 2 ^ m) + c ∧ x / 2 ^ m % 2 = 1) ∨
    ((qx1 7)^[m] x = 7 ^ t * (x / 2 ^ m) + 2 * c ∧ x / 2 ^ m % 2 = 0))

theorem St_zero (x : ℕ) : St x 0 :=
  ⟨0, 0, rfl, by rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]⟩

/-- One step of either lock, given which of the four local constraints are available. -/
theorem St_succ {x m : ℕ} (hS : St x m)
    (hA : x / 2 ^ m % 2 = 1 → (qx1 7)^[m] x % 2 = 1 → (qx1 7)^[m + 1] x % 2 = (x / 2 ^ (m + 1)) % 2 →
      x / 2 ^ (m + 1) % 2 = 0)
    (hB : x / 2 ^ m % 2 = 0 → (qx1 7)^[m] x % 2 = 0 → (qx1 7)^[m + 1] x % 2 = (x / 2 ^ (m + 1)) % 2 →
      x / 2 ^ (m + 1) % 2 = 1) :
    St x (m + 1) ∧ x / 2 ^ (m + 1) % 2 ≠ x / 2 ^ m % 2 := by
  obtain ⟨t, c, hc, ⟨hX, hz⟩ | ⟨hX, hz⟩⟩ := hS
  all_goals
    have e := div_two_pow_succ x m
    have hX1 : (qx1 7)^[m + 1] x = qx1 7 ((qx1 7)^[m] x) := Function.iterate_succ_apply' _ _ _
    have h7 := seven_odd t
    have h7' := seven_odd (t + 1)
    have p1 := mul_odd_mod _ (x / 2 ^ (m + 1)) h7
    have p2 := mul_odd_mod _ (x / 2 ^ (m + 1)) h7'
    have p0 := mul_odd_mod _ (x / 2 ^ m) h7
  · have hq : x / 2 ^ m = 2 * (x / 2 ^ (m + 1)) + 1 := by omega
    have hN : (qx1 7)^[m + 1] x = 7 ^ (t + 1) * (x / 2 ^ (m + 1)) + 2 * (7 * c + 2) := by
      rw [hX1, hX, hq, sevenA_step _ _ _ hc]
    have h0 := hA hz (by rw [hX]; omega) (by rw [hN]; omega)
    exact ⟨⟨t + 1, 7 * c + 2, by rw [pow_succ]; omega, Or.inr ⟨hN, h0⟩⟩, by omega⟩
  · have hq : x / 2 ^ m = 2 * (x / 2 ^ (m + 1)) := by omega
    have hN : (qx1 7)^[m + 1] x = 7 ^ t * (x / 2 ^ (m + 1)) + c := by
      rw [hX1, hX, hq, sevenB_step]
    have h1 := hB hz (by rw [hX]; omega) (by rw [hN]; omega)
    exact ⟨⟨t, c, hc, Or.inl ⟨hN, h1⟩⟩, by omega⟩

/-- Consecutive digits differ on `[0, n)` gives `Alt`. -/
theorem alt_of_flip {n x : ℕ} (hf : ∀ m, m + 1 < n → x / 2 ^ (m + 1) % 2 ≠ x / 2 ^ m % 2) :
    Alt n x := by
  refine ⟨if x % 2 = 1 then 0 else 1, by split_ifs <;> omega, fun i hi => ?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_decide.mpr
  induction i with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx]
  | succ i ih =>
    have := hf i hi
    have := ih (by omega)
    split_ifs at * <;> omega

/-- **Lock: digits avoid `11`, itinerary avoids `00`.**

English proof.  With `z_m = x / 2 ^ m` and `x_m = (qx1 7)^[m] x`, prove by
induction on `m` that there are `t c` with `3 c + 1 = 7 ^ t` and either
`A`: `x_m = 7 ^ t * z_m + c` and digit `m` is `1` (when `m < n`), or
`B`: `x_m = 7 ^ t * z_m + 2 * c` and digit `m` is `0`; and that the digits below `m` alternate.
Start: `x_0 = z_0`, `t = 0`, `c = 0`, state by digit `0`.
`A` at `m` with `m + 1 < n`: digit `m + 1` is `0` (no `11`), so `z_m = 2 * z_(m+1) + 1` with
`z_(m+1)` even, and `sevenA_step` gives `B` at `m + 1` with `(t + 1, 7 c + 2)`
(`3 (7 c + 2) + 1 = 7 * 7 ^ t`).
`B` at `m` with `m + 1 < n`: `x_m` is even (`z_m` even, `2 c` even), `x_(m+1) = x_m / 2 =
7 ^ t * z_(m+1) + c` by `sevenB_step`, and it must be odd (no `00` in the itinerary); `c` is
even, so `z_(m+1)` is odd: digit `m + 1` is `1`, state `A` at `m + 1`.
So consecutive digits differ throughout `[0, n)`. -/
theorem locked_seven_no11_no00 (n x : ℕ)
    (h : ok 7 [[true, true]] [[false, false]] n x = true) : Alt n x := by
  obtain ⟨hD, hI⟩ := ok_unpack1 h
  have step : ∀ m, m + 1 < n → St x m → St x (m + 1) ∧ x / 2 ^ (m + 1) % 2 ≠ x / 2 ^ m % 2 :=
    fun m hm hS => St_succ hS (fun h1 _ _ => by have := hD m hm; omega)
      (fun _ h2 h3 => by have := hI m hm; omega)
  have all : ∀ m, m < n → St x m := by
    intro m; induction m with
    | zero => exact fun _ => St_zero x
    | succ m ih => exact fun hm => (step m hm (ih (by omega))).1
  exact alt_of_flip fun m hm => (step m hm (all m (by omega))).2

/-- **Lock: digits avoid `00`, itinerary avoids `11`.**

English proof: the same invariants.
`A` at `m` with `m + 1 < n`: `x_m` is odd, so `x_(m+1)` must be even (no `11` in the
itinerary); by `sevenA_step` with `z_m = 2 * z_(m+1) + 1`,
`x_(m+1) = 7 ^ (t + 1) * z_(m+1) + 2 * (7 c + 2)`, even iff `z_(m+1)` is even: digit `m + 1` is
`0`, state `B`.
`B` at `m` with `m + 1 < n`: digit `m + 1` is `1` (no `00`), and `sevenB_step` gives `A` at
`m + 1`. -/
theorem locked_seven_no00_no11 (n x : ℕ)
    (h : ok 7 [[false, false]] [[true, true]] n x = true) : Alt n x := by
  obtain ⟨hD, hI⟩ := ok_unpack2 h
  have step : ∀ m, m + 1 < n → St x m → St x (m + 1) ∧ x / 2 ^ (m + 1) % 2 ≠ x / 2 ^ m % 2 :=
    fun m hm hS => St_succ hS (fun _ h2 h3 => by have := hI m hm; omega)
      (fun h1 _ _ => by have := hD m hm; omega)
  have all : ∀ m, m < n → St x m := by
    intro m; induction m with
    | zero => exact fun _ => St_zero x
    | succ m ih => exact fun hm => (step m hm (ih (by omega))).1
  exact alt_of_flip fun m hm => (step m hm (all m (by omega))).2

open Classical in
theorem count_le_two (F F' : List (List Bool)) (n : ℕ)
    (hA : ∀ x, ok 7 F F' n x = true → Alt n x) : jointCount 7 F F' n ≤ 2 := by
  unfold jointCount
  set l := (List.range (2 ^ n)).filter (ok 7 F F' n)
  have hnd : l.Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let f : ℕ → ℕ := fun x => if h : Alt n x then h.choose else 0
  have key : ∀ x ∈ l.toFinset, f x ≤ 1 ∧ x < 2 ^ n ∧
      ∀ i < n, x.testBit i = decide ((i + f x) % 2 = 0) := by
    intro x hx
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range] at hx
    have h := hA x hx.2
    simp only [f, dif_pos h]
    exact ⟨h.choose_spec.1, hx.1, h.choose_spec.2⟩
  calc l.toFinset.card ≤ (Finset.range 2).card := by
        refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [Finset.mem_coe, Finset.mem_range]; have := (key x hx).1; omega
        · obtain ⟨-, hxn, hX⟩ := key x hx
          obtain ⟨-, hyn, hY⟩ := key y hy
          apply Nat.eq_of_testBit_eq
          intro i
          by_cases hi : i < n
          · rw [hX i hi, hY i hi, hxy]
          · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hxn (Nat.pow_le_pow_right (by omega) (by omega))),
              Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hyn (Nat.pow_le_pow_right (by omega) (by omega)))]
    _ = 2 := by simp

/-- Both cells have at most two nodes per level.  English proof: a survivor
below `2 ^ n` is determined by `s ∈ {0, 1}` (`Nat.eq_of_testBit_eq`, digits at or above `n`
vanish). -/
theorem jointCount_seven_le (n : ℕ) :
    jointCount 7 [[true, true]] [[false, false]] n ≤ 2 ∧
      jointCount 7 [[false, false]] [[true, true]] n ≤ 2 := by
  exact ⟨count_le_two _ _ n (locked_seven_no11_no00 n), count_le_two _ _ n (locked_seven_no00_no11 n)⟩

end NormalNumbers.Emergence.LockedSeven
