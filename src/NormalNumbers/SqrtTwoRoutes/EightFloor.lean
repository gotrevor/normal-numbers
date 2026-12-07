/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PowThreeCells

/-!
# Fifty odd multipliers do not force all eight triples into one stream

`eight_floor`: one irrational `x` such that each `m x`, `m` odd, `m ≤ 99`, misses some three-bit
word entirely.  `not_eight_forced_99` restates this as the failure of the forcing statement for
the menu of odd `m ≤ 99`.

The witness (two-loop data, checked here by `decide +kernel`).
Modulus `Q = 2^17 = 131072`, start cell `j₀ = 51609`.  The loops `A = 00110011001` (11 bits) and
`B = 100100110011001` (15 bits) both return to `j₀` under the cell walk `j ↦ (2j + d) mod Q`, so the
26-bit blocks `AB = 13420953` and `BA = 38586777` do too.  With `t = blockReal 26 B'`, where `B'`
places `BA` at the powers of two and `AB` elsewhere, `x = (j₀ + t)/Q` is irrational and its cell
`⌊Q · frac(2^n x)⌋` is the walk of `t`'s bits (`PowThreeCells.orb_eq_pathQ`).

The code lemma (`code_of_cell`).  At a cell `i`, with `u = m i mod Q`, the three bits of `m x` at `n`
read `j mod 8` for some `j ∈ [⌊8u/Q⌋, ⌊(8(u + m) − 1)/Q⌋]`.  The finite check `walkOK8` asks that the
block walk return to `j₀` and that no such `j` at any visited cell has `j mod 8 = c`.  The excluded
code for each odd `m ≤ 99` is the table `codes` (for `m = 99` the only one is `010`).  At `m = 101`
no code is excluded (`teeth_101`).

Scope.  A statement about one constructed `x` and a finite multiplier family; nothing about `√2`.
It is the companion of the upper bound "odd `m ≤ 101` forces all eight triples", which is being
certified separately.
-/

namespace NormalNumbers.SqrtTwoRoutes.EightFloor

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape
  DiophantineControl PowThreeCells

/-- Three consecutive digits read `⌊8 u⌋`. -/
theorem three_bits (y : ℝ) (n : ℕ) :
    (4 * dg y n + 2 * dg y (n + 1) + dg y (n + 2) : ℤ) = ⌊8 * orb y n⌋ := by
  have step : ∀ (k : ℕ) (i : ℕ), ⌊(2 : ℝ) ^ (k + 1) * orb y i⌋
      = 2 ^ k * (dg y i : ℤ) + ⌊(2 : ℝ) ^ k * orb y (i + 1)⌋ := by
    intro k i
    have e : orb y (i + 1) = 2 * orb y i - ⌊2 * orb y i⌋ := by rw [orb_succ, Int.fract]
    rw [e, dg_int, show (2 : ℝ) ^ k * (2 * orb y i - ⌊2 * orb y i⌋) = (2 : ℝ) ^ (k + 1) * orb y i -
      ((2 ^ k * ⌊2 * orb y i⌋ : ℤ) : ℝ) by push_cast; ring, Int.floor_sub_intCast]
    ring
  have h2 := step 2 n
  have h1 := step 1 (n + 1)
  have h0 : ⌊(2 : ℝ) ^ 1 * orb y (n + 2)⌋ = (dg y (n + 2) : ℤ) := by rw [pow_one, dg_int]
  norm_num at h2 h1 h0
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1
  rw [h2, h1, h0]
  ring

/-- `⌊8 · frac a⌋ = ⌊8 a⌋ mod 8`. -/
theorem floor_8_fract (a : ℝ) : ⌊8 * Int.fract a⌋ = ⌊8 * a⌋ % 8 := by
  have e : 8 * Int.fract a = 8 * a - ((8 * ⌊a⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
  have h0 : 0 ≤ ⌊8 * Int.fract a⌋ := Int.floor_nonneg.mpr (by
    have := Int.fract_nonneg a; positivity)
  have h8 : ⌊8 * Int.fract a⌋ < 8 := by
    rw [Int.floor_lt]; have := Int.fract_lt_one a; push_cast; linarith
  rw [e, Int.floor_sub_intCast] at h0 h8 ⊢
  omega

/-- An occurrence of a three-bit word pins its value. -/
theorem value_of_occurs3 {y : ℝ} {n b0 b1 b2 : ℕ} (h : OccursAt 2 y [b0, b1, b2] n) :
    4 * dg y n + 2 * dg y (n + 1) + dg y (n + 2) = 4 * b0 + 2 * b1 + b2 := by
  have e0 := h 0 (by simp); have e1 := h 1 (by simp); have e2 := h 2 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero] at e0 e1 e2
  unfold dg
  rw [e0, e1, e2]

/-- **The code lemma.**  At cell `i = pathQ n`, with `u = m i mod Q`, the three bits of `m x` at `n`
read `j mod 8` for some `j ∈ [⌊8u/Q⌋, ⌊(8(u + m) − 1)/Q⌋]`. -/
theorem code_of_cell {Q j₀ : ℕ} (hj : j₀ < Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n m : ℕ)
    (hm : 0 < m) : ∃ j : ℕ, 8 * (m * pathQ Q j₀ t n % Q) / Q ≤ j ∧
      j ≤ (8 * (m * pathQ Q j₀ t n % Q + m) - 1) / Q ∧
      4 * dg ((m : ℝ) * ((j₀ + t) / Q)) n + 2 * dg ((m : ℝ) * ((j₀ + t) / Q)) (n + 1) +
        dg ((m : ℝ) * ((j₀ + t) / Q)) (n + 2) = j % 8 := by
  have he := orb_eq_pathQ hj ht0 ht1 n
  set x := (j₀ + t) / Q
  have hQ : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hτ0 := orb_nonneg t n
  have hτ1 := orb_lt_one t n
  set i := pathQ Q j₀ t n
  set τ := orb t n
  set u := m * i % Q with hu
  set q := m * i / Q with hq
  set lo := 8 * u / Q with hlo
  set hi := (8 * (u + m) - 1) / Q with hhi
  have hdm : Q * q + u = m * i := Nat.div_add_mod (m * i) Q
  have hlo1 : lo * Q ≤ 8 * u := Nat.div_mul_le_self _ _
  have hhi1 : 8 * (u + m) ≤ Q * (hi + 1) := by
    have := Nat.lt_mul_div_succ (8 * (u + m) - 1) hQ
    rw [← hhi] at this
    omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hdmr : (Q : ℝ) * q + u = m * i := by exact_mod_cast hdm
  have hlo1r : (lo : ℝ) * Q ≤ 8 * u := by exact_mod_cast hlo1
  have hhi1r : 8 * ((u : ℝ) + m) ≤ Q * (hi + 1) := by exact_mod_cast hhi1
  have hmx : (m : ℝ) * orb x n = q + (u + m * τ) / Q := by
    have hx : orb x n = (i + τ) / Q := by rw [← he]; field_simp
    rw [hx]; field_simp; linarith [hdmr]
  have key := three_bits ((m : ℝ) * x) n
  rw [orb_mul, floor_8_fract, hmx, mul_add,
    show (8 : ℝ) * (q : ℝ) = ((8 * q : ℕ) : ℤ) by push_cast; ring, Int.floor_intCast_add] at key
  set J := ⌊8 * ((u + m * τ) / Q)⌋ with hJ
  have hJlo : (lo : ℤ) ≤ J := by
    rw [hJ, Int.le_floor, mul_div_assoc', le_div_iff₀ hQr]; push_cast; nlinarith
  have hJhi : J ≤ (hi : ℤ) := by
    rw [hJ, ← Int.lt_add_one_iff, Int.floor_lt, mul_div_assoc', div_lt_iff₀ hQr]; push_cast
    nlinarith
  clear_value J u q lo hi
  refine ⟨J.toNat, by omega, by omega, ?_⟩
  omega

/-- At cell `i`, no `j ∈ [⌊8u/Q⌋, ⌊(8(u + m) − 1)/Q⌋]` (with `u = m i mod Q`) has `j mod 8 = c`. -/
def missesCode (Q m i c : ℕ) : Bool :=
  (List.range ((8 * (m * i % Q + m) - 1) / Q + 1 - 8 * (m * i % Q) / Q)).all fun k =>
    (8 * (m * i % Q) / Q + k) % 8 != c

theorem missesCode_spec {Q m i c : ℕ} (h : missesCode Q m i c = true) {j : ℕ}
    (h1 : 8 * (m * i % Q) / Q ≤ j) (h2 : j ≤ (8 * (m * i % Q + m) - 1) / Q) : j % 8 ≠ c := by
  unfold missesCode at h
  rw [List.all_eq_true] at h
  generalize 8 * (m * i % Q) / Q = lo at h h1
  generalize (8 * (m * i % Q + m) - 1) / Q = hi at h h2
  have := h (j - lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel' h1] at this
  exact bne_iff_ne.mp this

/-- The walk of the `p`-bit block `W` returns to `j₀`, and every visited cell misses code `c` for
the multiplier `m`. -/
def walkOK8 (Q j₀ p W m c : ℕ) : Bool :=
  walkQ Q j₀ p W p == j₀ && (List.range p).all fun r => missesCode Q m (walkQ Q j₀ p W r) c

theorem walkOK8_spec {Q j₀ p W m c : ℕ} (h : walkOK8 Q j₀ p W m c = true) :
    walkQ Q j₀ p W p = j₀ ∧ ∀ r < p, missesCode Q m (walkQ Q j₀ p W r) c = true := by
  unfold walkOK8 at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun r hr => h.2 r (List.mem_range.mpr hr)⟩

/-- **The cell path follows the block walks**: if every block walk returns to `j₀` and the digits
of `t` are the block bits, then `pathQ n` is the walk of block `n / p` after `n % p` bits. -/
theorem pathQ_blocks {Q j₀ p : ℕ} {B : ℕ → ℕ} {t : ℝ} (hp : 1 ≤ p)
    (hret : ∀ k, walkQ Q j₀ p (B k) p = j₀)
    (hdig : ∀ k r, r < p → dg t (p * k + r) = bitP p (B k) r) (n : ℕ) :
    pathQ Q j₀ t n = walkQ Q j₀ p (B (n / p)) (n % p) := by
  have hwalk : ∀ k, (∀ r, r ≤ p → pathQ Q j₀ t (p * k + r) = walkQ Q j₀ p (B k) r) ∧
      pathQ Q j₀ t (p * k) = j₀ := by
    intro k
    induction k with
    | zero =>
      have h0 : pathQ Q j₀ t 0 = j₀ := rfl
      refine ⟨fun r hr => ?_, h0⟩
      induction r with
      | zero => show pathQ Q j₀ t (p * 0 + 0) = j₀; simpa using h0
      | succ r ihr =>
        show stepQ Q (pathQ Q j₀ t (p * 0 + r)) (dg t (p * 0 + r)) = stepQ Q (walkQ Q j₀ p (B 0) r) _
        rw [ihr (by omega), hdig 0 r (by omega)]
    | succ k ih =>
      have hstart : pathQ Q j₀ t (p * (k + 1)) = j₀ := by
        have := ih.1 p le_rfl
        rw [show p * k + p = p * (k + 1) by ring] at this
        rw [this]
        exact hret k
      refine ⟨fun r hr => ?_, hstart⟩
      induction r with
      | zero => show pathQ Q j₀ t (p * (k + 1) + 0) = j₀; simpa using hstart
      | succ r ihr =>
        show stepQ Q (pathQ Q j₀ t (p * (k + 1) + r)) (dg t (p * (k + 1) + r))
          = stepQ Q (walkQ Q j₀ p (B (k + 1)) r) _
        rw [ihr (by omega), hdig (k + 1) r (by omega)]
  have hn : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  conv_lhs => rw [hn]
  exact (hwalk (n / p)).1 (n % p) (Nat.mod_lt _ (by omega)).le

/-- **Escape from two return blocks, any modulus, three-bit codes.**  For `x = (j₀ + t)/Q` with
`t = blockReal p (sel IsPow2 U U')`: `x` is irrational, and whenever both block walks pass
`walkOK8` for `(m, c)`, no `m x` ever shows the three-bit word of value `c`. -/
theorem escape8 {Q j₀ p U U' : ℕ} (hj : j₀ < Q) (hp : 1 ≤ p) (hne : U ≠ U')
    (hU : U + 2 ≤ 2 ^ p) (hU' : U' + 2 ≤ 2 ^ p) :
    Irrational (((j₀ : ℝ) + blockReal p (sel IsPow2 U U')) / Q) ∧
      ∀ m c : ℕ, 0 < m → walkOK8 Q j₀ p U m c = true → walkOK8 Q j₀ p U' m c = true →
        ∀ b0 b1 b2 : ℕ, 4 * b0 + 2 * b1 + b2 = c → ∀ n,
          ¬ OccursAt 2 ((m : ℝ) * (((j₀ : ℝ) + blockReal p (sel IsPow2 U U')) / Q)) [b0, b1, b2] n := by
  set B : ℕ → ℕ := sel IsPow2 U U' with hBdef
  have hB : ∀ k, B k + 2 ≤ 2 ^ p := fun k => by
    rcases sel_cases IsPow2 U U' k with h | h <;> rw [hBdef, h] <;> omega
  set t := blockReal p B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one hp hB
  have hirr : Irrational t := sel_irrational_p hp pow2_aperiodic hne hU hU'
  have hdig : ∀ k r, r < p → dg t (p * k + r) = bitP p (B k) r := by
    intro k r hr
    rw [dg_blockReal hp hB k r hr]; rfl
  refine ⟨?_, ?_⟩
  · have h1 : Irrational ((j₀ : ℝ) + t) := by
      simpa [add_comm] using hirr.add_natCast j₀
    have hQ : 0 < Q := by omega
    exact h1.div_natCast (m := Q) (by omega)
  · intro m c hm cU cU' b0 b1 b2 hc n hocc
    have hcB : ∀ k, walkOK8 Q j₀ p (B k) m c = true := fun k => by
      rcases sel_cases IsPow2 U U' k with h | h <;> rw [hBdef, h] <;> assumption
    have hpath := pathQ_blocks (Q := Q) (j₀ := j₀) hp (fun k => (walkOK8_spec (hcB k)).1) hdig n
    obtain ⟨j, h1, h2, h3⟩ := code_of_cell hj ht0 ht1 n m hm
    have hv := value_of_occurs3 hocc
    rw [hpath] at h1 h2
    exact missesCode_spec ((walkOK8_spec (hcB (n / p))).2 (n % p) (Nat.mod_lt _ (by omega)))
      h1 h2 (by omega)

/-- The excluded code for the odd multiplier `2k + 1`, `k < 50` (computed from the witness data,
then checked by `codes_ok`). -/
def codes : List ℕ := [0, 0, 0, 2, 7, 0, 2, 0, 7, 0, 5, 2, 0, 7, 0, 7, 0, 5, 5, 0, 5, 0, 0, 5, 0,
  7, 0, 0, 2, 0, 5, 0, 0, 2, 0, 0, 0, 5, 7, 7, 0, 0, 0, 5, 7, 0, 0, 0, 2, 2]

/-- **The finite check**: for every odd `m = 2k + 1 ≤ 99`, both 26-bit blocks `AB`, `BA` return to
`j₀ = 51609` modulo `2^17` and every visited cell misses the code `codes[k]`. -/
theorem codes_ok : (List.range 50).all (fun k => decide (codes.getD k 0 < 8) &&
    walkOK8 131072 51609 26 13420953 (2 * k + 1) (codes.getD k 0) &&
    walkOK8 131072 51609 26 38586777 (2 * k + 1) (codes.getD k 0)) = true := by
  decide +kernel

/-- **One `x` for all odd multipliers through `99`**: an irrational `x` such that every `m x`, `m`
odd, `m ≤ 99`, misses some three-bit word. -/
theorem eight_floor : ∃ x : ℝ, Irrational x ∧ ∀ m : ℕ, Odd m → m ≤ 99 →
    ∃ T : List ℕ, T.length = 3 ∧ (∀ d ∈ T, d < 2) ∧ ∀ n, ¬ OccursAt 2 ((m : ℝ) * x) T n := by
  obtain ⟨hirr, hesc⟩ := escape8 (Q := 131072) (j₀ := 51609) (p := 26) (U := 13420953)
    (U' := 38586777) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_, hirr, fun m hodd hm => ?_⟩
  obtain ⟨k, rfl⟩ := hodd
  have hk : k < 50 := by omega
  have hck := List.all_eq_true.mp codes_ok k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨hc8, cU⟩, cU'⟩ := hck
  set c := codes.getD k 0
  refine ⟨[c / 4 % 2, c / 2 % 2, c % 2], rfl, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  · exact hesc (2 * k + 1) c (by omega) cU cU' _ _ _ (by omega)

/-- **No single odd multiplier through `99` is complete**: the odd `m ≤ 99` do not force all eight
triples into one stream `m x`, even once. -/
theorem not_eight_forced_99 : ¬ ∀ x : ℝ, Irrational x → ∃ m : ℕ, Odd m ∧ m ≤ 99 ∧
    ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) → ∃ n, OccursAt 2 ((m : ℝ) * x) T n := by
  intro h
  obtain ⟨x, hx, hmiss⟩ := eight_floor
  obtain ⟨m, hodd, hm, hall⟩ := h x hx
  obtain ⟨T, hT3, hT2, hno⟩ := hmiss m hodd hm
  obtain ⟨n, hn⟩ := hall T hT3 hT2
  exact hno n hn

/-- Teeth: at `m = 101` the check fails for every code `c`, on one of the two blocks. -/
theorem teeth_101 : ∀ c < 8, ¬ (walkOK8 131072 51609 26 13420953 101 c = true ∧
    walkOK8 131072 51609 26 38586777 101 c = true) := by
  decide +kernel

/-- Teeth: the table entry for `m = 99` is `010`, and it is the only code passing the check. -/
theorem only_010_at_99 : ∀ c < 8, (walkOK8 131072 51609 26 13420953 99 c = true ∧
    walkOK8 131072 51609 26 38586777 99 c = true) ↔ c = 2 := by
  decide +kernel

end NormalNumbers.SqrtTwoRoutes.EightFloor
