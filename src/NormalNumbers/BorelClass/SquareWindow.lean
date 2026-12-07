/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Architect

/-!
# Windows of a square: the carry mechanism behind the joint square rate

Lane E, lap 4; see `CubeBlock.lean` (the open node
`CubeBlock.SquareJointRate`: residues `r` with `r` and `r²` both free of adjacent ones).

Over `𝔽₂` the square of an `11`-free residue is always `11`-free (Frobenius), so the joint
condition costs nothing and the count is `fib (k + 2) ≈ φ^k`.  Over `ℤ/2^k` the carries of `r · r`
cost an exponential factor.  This file isolates the mechanism as finite window statements.

* `sq_window` (**window identity**): for `m + 1 ≤ K`, bits `[K + 1, K + 1 + m)` of `r²` are
  `(T + u h) mod 2^m`, with `h` the bits `[K, K + m)` of `r`, `u = r mod 2^K` and
  `T = ⌊(r mod 2^K)² / 2^(K+1)⌋`.  So each new window of `r` meets its own dilate by `r`.
* `W m T u`: the free `h < 2^m` with `(T + u h) mod 2^m` free; `B k`: the tree of `r < 2^k` with
  `r` and `r² mod 2^(k+1)` free.
* `step` (**window step**): if every window set of a class of low bits has `≤ μ` elements, then
  `m` more bits multiply the class by `≤ μ`.
* `Pairs b v τ`: pairs of free rows `(a, c)` with `(c + v a + τ) mod 2^b` free.
  `pairs_submul`: the pair count is submultiplicative in the row length (the carry between
  sub-rows is absorbed in `τ`).  `W_card_le_two_mul`: if `u ≡ 1 (mod 2^α)`, a window of length
  `2α` is a pair of rows with multiplier `⌊u/2^α⌋`, up to one carry bit.
* Certificates (`native_decide`): `certP_2 … certP_9` (pair counts `7, 190, 419, 924, 2038` for
  rows of `2, 6, 7, 8, 9` bits, every free odd multiplier and every `τ`) and `certB_true` (every
  window set of length `12` for `u ≡ 1 (mod 4)`, `u ≢ 1 (mod 2^11)` has `≤ 280 < (8/5)^12`
  elements).
* `omega_large`: for every `α ≥ 11` the pair count of `α`-bit rows is `≤ (64/25)^α / 2`, so a
  window of length `2α` in the stratum `r ≡ 1 + 2^α (mod 2^(α+1))` has `≤ (8/5)^(2α)` elements.

**What this gives.**  Both regimes multiply by at most `(8/5)^m` per `m` bits, against `φ^m` for
the free residues alone (`8/5 < φ`); the assembly into a bound on `B k` is in `JointRate.lean`.
The numbers are not tight: the pair count grows like `2.2053^b` (probe
`experiments/ruler_zero/probe4_window.py`, `b ≤ 9`, maximum always at `v = 1`), i.e. rate
`≈ 1.485` per bit for long rows, below the `3/2` of `SquareJointRate`; what keeps this file at
`8/5` is the carry factor `2` and the short strata.

**The carry.**  Every count here is a count of carries: `Pairs b v τ` has all `|F b|²` pairs when
the sum is replaced by XOR and `v` by the identity shift, and the certificate values are strictly
smaller only because `c + v a + τ` carries.
-/

namespace NormalNumbers.BorelClass.SquareWindow

/-- No two adjacent ones in binary. -/
def Free (n : ℕ) : Prop := n &&& (n >>> 1) = 0

instance : DecidablePred Free := fun n => inferInstanceAs (Decidable (n &&& (n >>> 1) = 0))

theorem free_iff_testBit (n : ℕ) :
    Free n ↔ ∀ i, ¬ (n.testBit i = true ∧ n.testBit (i + 1) = true) := by
  unfold Free
  constructor
  · rintro h i ⟨h1, h2⟩
    have h3 : (n &&& (n >>> 1)).testBit i = true := by
      rw [Nat.testBit_and, Nat.testBit_shiftRight, h1, add_comm 1 i, h2]; rfl
    rw [h, Nat.zero_testBit] at h3
    exact Bool.false_ne_true h3
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftRight, add_comm 1 i]
    have := h i
    cases h1 : n.testBit i <;> cases h2 : n.testBit (i + 1) <;> simp_all

theorem Free.div {n : ℕ} (h : Free n) (k : ℕ) : Free (n / 2 ^ k) := by
  rw [free_iff_testBit] at h ⊢
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, add_right_comm]
  exact h (i + k)

theorem Free.mod {n : ℕ} (h : Free n) (k : ℕ) : Free (n % 2 ^ k) := by
  rw [free_iff_testBit] at h ⊢
  rintro i ⟨h1, h2⟩
  rw [Nat.testBit_mod_two_pow] at h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  exact h i ⟨h1.2, h2.2⟩

/-- A free number is not `3 (mod 4)`. -/
theorem Free.mod_four_ne {n : ℕ} (h : Free n) : n % 4 ≠ 3 := by
  intro h3
  have := h.mod 2
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num, h3] at this
  exact absurd this (by decide)

/-! ## The window identity -/

/-- **Window identity.**  For `m + 1 ≤ K`, bits `[K + 1, K + 1 + m)` of `r²` are those of
`⌊ρ²/2^(K+1)⌋ + ρ h`, where `ρ = r mod 2^K` and `h` is the window `[K, K + m)` of `r`. -/
@[blueprint (title := "Window identity: bits [K+1,K+1+m) of r^2 are (T + (r mod 2^K) h) mod 2^m")]
theorem sq_window (ρ h g K m : ℕ) (hK : m + 1 ≤ K) :
    (ρ + 2 ^ K * h + 2 ^ (K + m) * g) ^ 2 / 2 ^ (K + 1) % 2 ^ m
      = (ρ ^ 2 / 2 ^ (K + 1) + ρ * h) % 2 ^ m := by
  obtain ⟨d, rfl⟩ : ∃ d, K = m + 1 + d := ⟨K - (m + 1), by omega⟩
  have e : (ρ + 2 ^ (m + 1 + d) * h + 2 ^ (m + 1 + d + m) * g) ^ 2
      = ρ ^ 2 + 2 ^ (m + 1 + d + 1) * (ρ * h + 2 ^ m *
          (2 ^ d * h ^ 2 + g * ρ + 2 ^ (m + 1 + d) * h * g + 2 ^ d * 2 ^ (2 * m) * g ^ 2)) := by
    ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), ← add_assoc, Nat.add_mul_mod_self_left]

/-- `r mod 2^K` fixes `r² mod 2^(K+1)` (for `K ≥ 1`). -/
theorem sq_mod_lift (r K : ℕ) (hK : 1 ≤ K) :
    (r % 2 ^ K) ^ 2 % 2 ^ (K + 1) = r ^ 2 % 2 ^ (K + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, K = d + 1 := ⟨K - 1, by omega⟩
  set s := r % 2 ^ (d + 1)
  set q := r / 2 ^ (d + 1)
  have hr : r = s + 2 ^ (d + 1) * q := (Nat.mod_add_div r _).symm
  have e : r ^ 2 = s ^ 2 + 2 ^ (d + 1 + 1) * (q * s + 2 ^ d * q ^ 2) := by
    rw [hr]; ring
  rw [e, Nat.add_mul_mod_self_left]

/-! ## Window sets -/

/-- Free numbers below `2^m`. -/
def F (m : ℕ) : Finset ℕ := (Finset.range (2 ^ m)).filter Free

theorem mem_F {m x : ℕ} : x ∈ F m ↔ x < 2 ^ m ∧ Free x := by
  simp [F]

/-- The window set: free `h < 2^m` with `(T + u h) mod 2^m` free. -/
def W (m T u : ℕ) : Finset ℕ := (F m).filter fun h => Free ((T + u * h) % 2 ^ m)

theorem mem_W {m T u h : ℕ} : h ∈ W m T u ↔ (h < 2 ^ m ∧ Free h) ∧ Free ((T + u * h) % 2 ^ m) := by
  simp [W, mem_F]

theorem W_mod (m T u : ℕ) : W m T u = W m (T % 2 ^ m) (u % 2 ^ m) := by
  ext h
  rw [mem_W, mem_W]
  have : (T + u * h) % 2 ^ m = (T % 2 ^ m + u % 2 ^ m * h) % 2 ^ m := by
    conv_lhs => rw [Nat.add_mod, Nat.mul_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
  rw [this]

/-- The tree: `r < 2^k` with `r` free and `r² mod 2^(k+1)` free. -/
def B (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter fun r => Free r ∧ Free (r ^ 2 % 2 ^ (k + 1))

theorem mem_B {k r : ℕ} : r ∈ B k ↔ r < 2 ^ k ∧ Free r ∧ Free (r ^ 2 % 2 ^ (k + 1)) := by
  simp [B]

/-- The tree restricted to a class of the low `m` bits. -/
def Bc (P : ℕ → Prop) [DecidablePred P] (m k : ℕ) : Finset ℕ :=
  (B k).filter fun r => P (r % 2 ^ m)

/-- **The window step.**  If every window set of a class has at most `μ` elements, then `m`
more bits multiply the class by at most `μ`. -/
@[blueprint (title := "Window step: m more bits multiply a class of the square tree by at most the window count")]
theorem step (m K μ : ℕ) (P : ℕ → Prop) [DecidablePred P] (hK : m + 1 ≤ K)
    (hμ : ∀ u T, Free u → P (u % 2 ^ m) → (W m T u).card ≤ μ) :
    (Bc P m (K + m)).card ≤ μ * (Bc P m K).card := by
  have hmK : (2 : ℕ) ^ m ∣ 2 ^ K := pow_dvd_pow 2 (by omega)
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun r => r % 2 ^ K) ?_ μ ?_
  · intro r hr
    simp only [Bc, Finset.mem_filter, mem_B] at hr ⊢
    obtain ⟨⟨-, hf, hs⟩, hP⟩ := hr
    refine ⟨⟨Nat.mod_lt _ (by positivity), hf.mod K, ?_⟩, ?_⟩
    · rw [sq_mod_lift r K (by omega)]
      have : r ^ 2 % 2 ^ (K + 1) = r ^ 2 % 2 ^ (K + m + 1) % 2 ^ (K + 1) :=
        (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))).symm
      rw [this]
      exact hs.mod _
    · rwa [Nat.mod_mod_of_dvd _ hmK]
  · intro ρ hρ
    simp only [Bc, Finset.mem_filter, mem_B] at hρ
    obtain ⟨⟨hρlt, hρf, -⟩, hρP⟩ := hρ
    refine le_trans ?_ (hμ ρ (ρ ^ 2 / 2 ^ (K + 1)) hρf hρP)
    refine Finset.card_le_card_of_injOn (fun r => r / 2 ^ K) ?_ ?_
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_filter] at hr
      simp only [Bc, Finset.mem_filter, mem_B] at hr
      obtain ⟨⟨⟨hrlt, hf, hs⟩, -⟩, hmod⟩ := hr
      have hr' : r = ρ + 2 ^ K * (r / 2 ^ K) + 2 ^ (K + m) * 0 := by
        rw [mul_zero, add_zero, ← hmod]; exact (Nat.mod_add_div r _).symm
      have hwin := sq_window ρ (r / 2 ^ K) 0 K m hK
      rw [← hr'] at hwin
      rw [Finset.mem_coe, mem_W]
      refine ⟨⟨?_, hf.div K⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hrlt
      · rw [← hwin, ← Nat.mod_mul_right_div_self, ← pow_add, add_right_comm]
        exact hs.div _
    · intro r hr r' hr' heq
      rw [Finset.mem_coe, Finset.mem_filter] at hr hr'
      have h1 := Nat.mod_add_div r (2 ^ K)
      have h2 := Nat.mod_add_div r' (2 ^ K)
      simp only at heq
      rw [hr.2, heq] at h1
      rw [hr'.2] at h2
      omega

/-! ## Pairs of rows -/

/-- Pairs of free `b`-bit rows `(a, c)` with `(c + v a + τ) mod 2^b` free. -/
def Pairs (b v τ : ℕ) : Finset (ℕ × ℕ) :=
  (F b ×ˢ F b).filter fun p => Free ((p.2 + v * p.1 + τ) % 2 ^ b)

theorem mem_Pairs {b v τ : ℕ} {p : ℕ × ℕ} :
    p ∈ Pairs b v τ ↔ ((p.1 < 2 ^ b ∧ Free p.1) ∧ (p.2 < 2 ^ b ∧ Free p.2)) ∧
      Free ((p.2 + v * p.1 + τ) % 2 ^ b) := by
  simp [Pairs, mem_F]

theorem Pairs_mod (b v τ : ℕ) : Pairs b v τ = Pairs b (v % 2 ^ b) (τ % 2 ^ b) := by
  ext p
  rw [mem_Pairs, mem_Pairs]
  have : (p.2 + v * p.1 + τ) % 2 ^ b = (p.2 + v % 2 ^ b * p.1 + τ % 2 ^ b) % 2 ^ b :=
    ((((Nat.ModEq.refl p.2).add ((Nat.mod_modEq v (2 ^ b)).mul_right p.1)).add
      (Nat.mod_modEq τ (2 ^ b)))).symm
  rw [this]

/-- **Rows split.**  The pair count is submultiplicative in the row length. -/
@[blueprint (title := "Pair count of free rows (a, c) with c + v a + tau free is submultiplicative in the row length")]
theorem pairs_submul (b b' v ω ω' : ℕ) (h : ∀ τ, (Pairs b v τ).card ≤ ω)
    (h' : ∀ τ, (Pairs b' v τ).card ≤ ω') (τ : ℕ) :
    (Pairs (b + b') v τ).card ≤ ω' * ω := by
  refine le_trans ?_ (Nat.mul_le_mul_left ω' (h τ))
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := fun p : ℕ × ℕ => (p.1 % 2 ^ b, p.2 % 2 ^ b)) ?_ ω' ?_
  · intro p hp
    rw [mem_Pairs] at hp ⊢
    obtain ⟨⟨⟨-, ha⟩, ⟨-, hc⟩⟩, hs⟩ := hp
    refine ⟨⟨⟨Nat.mod_lt _ (by positivity), ha.mod b⟩, ⟨Nat.mod_lt _ (by positivity), hc.mod b⟩⟩, ?_⟩
    have e : (p.2 % 2 ^ b + v * (p.1 % 2 ^ b) + τ) % 2 ^ b
        = (p.2 + v * p.1 + τ) % 2 ^ (b + b') % 2 ^ b := by
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
      have h1 : (v * (p.1 % 2 ^ b)) % 2 ^ b = (v * p.1) % 2 ^ b := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.add_mod, Nat.add_mod (p.2 % 2 ^ b), Nat.mod_mod, h1, ← Nat.add_mod p.2,
        ← Nat.add_mod]
    rw [e]
    exact hs.mod b
  · intro q hq
    rw [mem_Pairs] at hq
    refine le_trans ?_ (h' ((q.2 + v * q.1 + τ) / 2 ^ b))
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 / 2 ^ b, p.2 / 2 ^ b)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, mem_Pairs] at hp
      obtain ⟨⟨⟨⟨halt, ha⟩, ⟨hclt, hc⟩⟩, hs⟩, hpq⟩ := hp
      rw [Finset.mem_coe, mem_Pairs]
      refine ⟨⟨⟨?_, ha.div b⟩, ⟨?_, hc.div b⟩⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact halt
      · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hclt
      · have hq1 : q.1 = p.1 % 2 ^ b := by rw [← hpq]
        have hq2 : q.2 = p.2 % 2 ^ b := by rw [← hpq]
        have e : p.2 + v * p.1 + τ
            = (q.2 + v * q.1 + τ) + 2 ^ b * (p.2 / 2 ^ b + v * (p.1 / 2 ^ b)) := by
          have h1 := Nat.mod_add_div p.1 (2 ^ b)
          have h2 := Nat.mod_add_div p.2 (2 ^ b)
          rw [hq1, hq2]
          nth_rewrite 1 [← h2]
          nth_rewrite 1 [← h1]
          ring
        have e2 : (p.2 / 2 ^ b + v * (p.1 / 2 ^ b) + (q.2 + v * q.1 + τ) / 2 ^ b) % 2 ^ b'
            = (p.2 + v * p.1 + τ) % 2 ^ (b + b') / 2 ^ b := by
          rw [pow_add, Nat.mod_mul_right_div_self, e, Nat.add_mul_div_left _ _ (by positivity),
            add_comm]
        rw [e2]
        exact hs.div b
    · intro p hp p' hp' heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
      simp only [Prod.mk.injEq] at heq
      have h1 := hp.2
      have h2 := hp'.2
      rw [← h2] at h1
      simp only [Prod.mk.injEq] at h1
      have a1 := Nat.mod_add_div p.1 (2 ^ b)
      have a2 := Nat.mod_add_div p'.1 (2 ^ b)
      have c1 := Nat.mod_add_div p.2 (2 ^ b)
      have c2 := Nat.mod_add_div p'.2 (2 ^ b)
      rw [h1.1, heq.1] at a1
      rw [h1.2, heq.2] at c1
      exact Prod.ext (by omega) (by omega)

/-- **Two rows.**  If `u ≡ 1 (mod 2^α)`, a window of length `2α` is a pair of rows with
multiplier `v = ⌊u/2^α⌋`, up to the carry out of the low row. -/
theorem W_card_le_two_mul (α T u ω : ℕ) (hu : u % 2 ^ α = 1)
    (hω : ∀ τ, (Pairs α (u / 2 ^ α) τ).card ≤ ω) :
    (W (2 * α) T u).card ≤ 2 * ω := by
  set v := u / 2 ^ α with hv
  have hu' : u = 1 + 2 ^ α * v := by
    have := Nat.mod_add_div u (2 ^ α)
    rw [hu] at this
    exact this.symm
  have hsub : (W (2 * α) T u).card ≤ (Pairs α v (T / 2 ^ α) ∪ Pairs α v (T / 2 ^ α + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun h => (h % 2 ^ α, h / 2 ^ α)) ?_ ?_
    · intro h hh
      rw [Finset.mem_coe, mem_W] at hh
      obtain ⟨⟨hlt, hf⟩, hs⟩ := hh
      have hpos : 0 < 2 ^ α := by positivity
      have h0lt : h % 2 ^ α < 2 ^ α := Nat.mod_lt _ hpos
      have h1lt : h / 2 ^ α < 2 ^ α := by
        rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, ← two_mul]; exact hlt
      have hh' := Nat.mod_add_div h (2 ^ α)
      set h0 := h % 2 ^ α
      set h1 := h / 2 ^ α
      -- the high half of the output
      have e1 : T + u * h = (T + h0) + 2 ^ α * (h1 + v * h0 + 2 ^ α * (v * h1)) := by
        rw [hu', ← hh']; ring
      have e2 : (T + u * h) % 2 ^ (2 * α) / 2 ^ α
          = (h1 + v * h0 + (T + h0) / 2 ^ α) % 2 ^ α := by
        rw [two_mul, pow_add, Nat.mod_mul_right_div_self, e1,
          Nat.add_mul_div_left _ _ hpos, ← add_assoc, Nat.add_mul_mod_self_left, add_comm]
      have hfree := hs.div α
      rw [e2] at hfree
      have hT := Nat.mod_add_div T (2 ^ α)
      have hTlt : T % 2 ^ α < 2 ^ α := Nat.mod_lt _ hpos
      have e3 : (T + h0) / 2 ^ α = T / 2 ^ α + (T % 2 ^ α + h0) / 2 ^ α := by
        have : T + h0 = (T % 2 ^ α + h0) + 2 ^ α * (T / 2 ^ α) := by omega
        rw [this, Nat.add_mul_div_left _ _ hpos, add_comm]
      have hκ : (T % 2 ^ α + h0) / 2 ^ α = 0 ∨ (T % 2 ^ α + h0) / 2 ^ α = 1 := by
        have : (T % 2 ^ α + h0) / 2 ^ α < 2 := by
          rw [Nat.div_lt_iff_lt_mul hpos]; omega
        generalize (T % 2 ^ α + h0) / 2 ^ α = κ at this ⊢
        omega
      rw [Finset.mem_coe, Finset.mem_union, mem_Pairs, mem_Pairs]
      rcases hκ with hκ | hκ
      · left
        refine ⟨⟨⟨h0lt, hf.mod α⟩, ⟨h1lt, hf.div α⟩⟩, ?_⟩
        rw [e3, hκ, add_zero] at hfree
        exact hfree
      · right
        refine ⟨⟨⟨h0lt, hf.mod α⟩, ⟨h1lt, hf.div α⟩⟩, ?_⟩
        rw [e3, hκ] at hfree
        exact hfree
    · intro h _ h' _ heq
      simp only [Prod.mk.injEq] at heq
      have a1 := Nat.mod_add_div h (2 ^ α)
      have a2 := Nat.mod_add_div h' (2 ^ α)
      rw [heq.1, heq.2] at a1
      omega
  refine hsub.trans ((Finset.card_union_le _ _).trans ?_)
  have := hω (T / 2 ^ α)
  have := hω (T / 2 ^ α + 1)
  omega

/-! ## Counting free numbers -/

theorem card_F_le (m : ℕ) : (F m).card ≤ Nat.fib (m + 2) := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih1 ih2 =>
    have hsplit := Finset.card_filter_add_card_filter_not (s := F (m + 2))
      (fun x => x % 2 = 0)
    have hE : ((F (m + 2)).filter (fun x => x % 2 = 0)).card ≤ (F (m + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x / 2) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter, mem_F] at hx
        rw [Finset.mem_coe, mem_F]
        refine ⟨?_, by simpa using hx.1.2.div 1⟩
        have := hx.1.1
        have e1 : (2 : ℕ) ^ (m + 2) = 4 * 2 ^ m := by ring
        have e2 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
        rw [e1] at this
        show x / 2 < 2 ^ (m + 1)
        rw [e2]
        omega
      · intro x hx y hy h
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        simp only at h
        omega
    have hO : ((F (m + 2)).filter (fun x => ¬ x % 2 = 0)).card ≤ (F m).card := by
      refine Finset.card_le_card_of_injOn (fun x => x / 4) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter, mem_F] at hx
        rw [Finset.mem_coe, mem_F]
        have hd := hx.1.2.div 2
        rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at hd
        refine ⟨?_, hd⟩
        have := hx.1.1
        have e1 : (2 : ℕ) ^ (m + 2) = 4 * 2 ^ m := by ring
        rw [e1] at this
        show x / 4 < 2 ^ m
        omega
      · intro x hx y hy h
        rw [Finset.mem_coe, Finset.mem_filter, mem_F] at hx hy
        have hx4 := hx.1.2.mod_four_ne
        have hy4 := hy.1.2.mod_four_ne
        simp only at h
        omega
    have e : m + 1 + 2 = m + 2 + 1 := by omega
    rw [e] at ih2
    rw [Nat.fib_add_two (n := m + 2)]
    omega

theorem fib_mul_le (n : ℕ) : Nat.fib n * 8 ^ n ≤ 13 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [Nat.fib_add_two]
    have e1 : (8 : ℕ) ^ (n + 2) = 64 * 8 ^ n := by ring
    have e2 : (8 : ℕ) ^ (n + 1) = 8 * 8 ^ n := by ring
    have e3 : (13 : ℕ) ^ (n + 2) = 169 * 13 ^ n := by ring
    have e4 : (13 : ℕ) ^ (n + 1) = 13 * 13 ^ n := by ring
    rw [e2, e4] at ih2
    rw [e1, e3]
    have e5 : (Nat.fib n + Nat.fib (n + 1)) * (64 * 8 ^ n)
        = 64 * (Nat.fib n * 8 ^ n) + 8 * (Nat.fib (n + 1) * (8 * 8 ^ n)) := by ring
    rw [e5]
    omega

/-! ## Finite certificates (evaluated by `native_decide`) -/

/-- Boolean form of `Free`. -/
def freeB (n : ℕ) : Bool := n &&& (n >>> 1) == 0

theorem freeB_iff (n : ℕ) : freeB n = true ↔ Free n := by
  simp [freeB, Free]

/-- The free numbers below `2^m`, as a list. -/
def freeList (m : ℕ) : List ℕ := (List.range (2 ^ m)).filter freeB

theorem mem_freeList {m x : ℕ} : x ∈ freeList m ↔ x ∈ F m := by
  simp [freeList, mem_F, freeB_iff]

theorem nodup_freeList (m : ℕ) : (freeList m).Nodup := List.Nodup.filter _ List.nodup_range

theorem toFinset_freeList (m : ℕ) : (freeList m).toFinset = F m := by
  ext x
  simp [mem_freeList]

theorem W_card (m T u : ℕ) :
    (W m T u).card = (freeList m).countP (fun h => freeB ((T + u * h) % 2 ^ m)) := by
  have : W m T u = ((freeList m).filter (fun h => freeB ((T + u * h) % 2 ^ m))).toFinset := by
    ext h
    simp [mem_W, mem_freeList, mem_F, freeB_iff]
  rw [this, List.toFinset_card_of_nodup ((nodup_freeList m).filter _),
    List.countP_eq_length_filter]

/-- Pair count over a list of rows. -/
def pairCount (b v τ : ℕ) (L : List ℕ) : ℕ :=
  (L.map fun a => L.countP fun c => freeB ((c + v * a + τ) % 2 ^ b)).sum

theorem Pairs_card (b v τ : ℕ) : (Pairs b v τ).card = pairCount b v τ (freeList b) := by
  unfold Pairs pairCount
  rw [Finset.card_filter, Finset.sum_product, ← toFinset_freeList,
    List.sum_toFinset _ (nodup_freeList b)]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only
  rw [← Finset.card_filter]
  have : (freeList b).toFinset.filter (fun c => Free ((c + v * a + τ) % 2 ^ b))
      = ((freeList b).filter (fun c => freeB ((c + v * a + τ) % 2 ^ b))).toFinset := by
    ext c
    simp [freeB_iff]
  rw [this, List.toFinset_card_of_nodup ((nodup_freeList b).filter _),
    List.countP_eq_length_filter]

/-- Certificate: every pair count with a free odd multiplier `v < 2^b` is at most `ω`. -/
def certP (b ω : ℕ) : Bool :=
  (List.range (2 ^ b)).all fun v =>
    !(freeB v && v % 2 == 1) ||
      (List.range (2 ^ b)).all fun τ => Nat.ble (pairCount b v τ (freeList b)) ω

/-- `OmegaLe b ω`: every pair count of `b`-bit rows with a free odd multiplier is `≤ ω`. -/
def OmegaLe (b ω : ℕ) : Prop :=
  ∀ v, Free v → v % 2 = 1 → ∀ τ, (Pairs b v τ).card ≤ ω

theorem omegaLe_of_cert (b ω : ℕ) (hb : 1 ≤ b) (h : certP b ω = true) : OmegaLe b ω := by
  intro v hv hodd τ
  rw [Pairs_mod, Pairs_card]
  simp only [certP, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.and_eq_false_imp] at h
  have hpos : 0 < 2 ^ b := by positivity
  have h1 := h (v % 2 ^ b) (Nat.mod_lt _ hpos)
  have hodd' : v % 2 ^ b % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]; exact hodd
  rcases h1 with h1 | h1
  · exfalso
    have := (freeB_iff _).2 (hv.mod b)
    simp [this, hodd'] at h1
  · exact Nat.le_of_ble_eq_true (h1 (τ % 2 ^ b) (Nat.mod_lt _ hpos))

theorem OmegaLe.add {b b' ω ω' : ℕ} (h : OmegaLe b ω) (h' : OmegaLe b' ω') :
    OmegaLe (b + b') (ω' * ω) :=
  fun v hv hodd τ => pairs_submul b b' v ω ω' (h v hv hodd) (h' v hv hodd) τ

theorem certP_2 : certP 2 7 = true := by native_decide
theorem certP_6 : certP 6 190 = true := by native_decide
theorem certP_7 : certP 7 419 = true := by native_decide
theorem certP_8 : certP 8 924 = true := by native_decide
theorem certP_9 : certP 9 2038 = true := by native_decide

/-- **Long rows.**  For `α ≥ 11` the pair count of `α`-bit rows is at most `(64/25)^α / 2`. -/
@[blueprint (title := "Rows of alpha >= 11 bits: pair count at most (64/25)^alpha / 2, every free odd multiplier")]
theorem omega_large (α : ℕ) (hα : 11 ≤ α) : ∃ ω, OmegaLe α ω ∧ 2 * ω * 25 ^ α ≤ 64 ^ α := by
  have h2 := omegaLe_of_cert 2 7 (by norm_num) certP_2
  have h6 := omegaLe_of_cert 6 190 (by norm_num) certP_6
  have h7 := omegaLe_of_cert 7 419 (by norm_num) certP_7
  have h8 := omegaLe_of_cert 8 924 (by norm_num) certP_8
  have h9 := omegaLe_of_cert 9 2038 (by norm_num) certP_9
  induction α using Nat.strong_induction_on with
  | _ α ih =>
    by_cases h17 : 17 ≤ α
    · obtain ⟨ω, hω, hb⟩ := ih (α - 6) (by omega) (by omega)
      refine ⟨190 * ω, ?_, ?_⟩
      · have := hω.add h6
        rwa [show α - 6 + 6 = α by omega] at this
      · obtain ⟨β, rfl⟩ : ∃ β, α = β + 6 := ⟨α - 6, by omega⟩
        rw [show β + 6 - 6 = β by omega] at hb
        have e1 : (25 : ℕ) ^ (β + 6) = 25 ^ β * 244140625 := by rw [pow_add]; norm_num
        have e2 : (64 : ℕ) ^ (β + 6) = 64 ^ β * 68719476736 := by rw [pow_add]; norm_num
        rw [e1, e2]
        nlinarith [Nat.zero_le (64 ^ β)]
    · have hcases : α = 11 ∨ α = 12 ∨ α = 13 ∨ α = 14 ∨ α = 15 ∨ α = 16 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨14266, by simpa using h2.add h9, by norm_num⟩
      · exact ⟨36100, by simpa using h6.add h6, by norm_num⟩
      · exact ⟨79610, by simpa using h6.add h7, by norm_num⟩
      · exact ⟨175561, by simpa using h7.add h7, by norm_num⟩
      · exact ⟨387156, by simpa using h7.add h8, by norm_num⟩
      · exact ⟨853776, by simpa using h8.add h8, by norm_num⟩

/-- Certificate for the class `u ≡ 1 (mod 4)`, `u ≢ 1 (mod 2^11)` at window `12`. -/
def certB : Bool :=
  (List.range 4096).all fun u =>
    !(freeB u && u % 4 == 1 && u % 2048 != 1) ||
      (List.range 4096).all fun T =>
        Nat.ble ((freeList 12).countP fun h => freeB ((T + u * h) % 2 ^ 12)) 280

theorem certB_true : certB = true := by native_decide

end NormalNumbers.BorelClass.SquareWindow
