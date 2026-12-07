/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DiskTaylor

/-!
# Synchronized pairs have a frozen head (lane G, lap 30)

The lap-29 certificates for the degenerate gaps failed at the critical rate `1/3` because an
adversary can follow **synchronized** word pairs: once the offsets agree (`A_i = 2e + B_i`) and the
letters agree from then on, every new term of `h = W − r^{2e} W'` vanishes, and a sup-over-carries
model lets the frozen carries have as many zero digits as it likes.  This file shows that the
true process cannot do that.

* `wordVal_append`: `wordVal r (u ++ t) = wordVal r u + 3^{|u|} r^{S(u)} (wordVal r t − 1)`, where
  `S(u) = Σ (u_i + 1)`.
* `pair_synced_eq` (**the tail cancels exactly**, in every commutative ring, so also as polynomials
  in `r`): if `|u| = |u'|` and `S(u) = 2e + S(u')`, then
  `wordVal r (u ++ t) − r^{2e} wordVal r (u' ++ t) = wordVal r u − r^{2e} wordVal r u'`.
* `odd_pairVal_two`: at `r = 2` the pair value is odd for `e ≥ 1`, so never zero.
* `wordVal_two_lt`: `wordVal 2 u < 2·3^{|u|}·2^{S(u)}`.
* `synced_collision_lt` (**frozen-head bound**): a pair synchronized after its first `J` letters
  collides at `r = 2` modulo `3^N` only if `3^N < 2·3^J·2^{S(u)}`, whatever the common tail.  So a
  synchronized stretch after `J` letters survives at most `log_3 2·S(u) + 1` further levels; the
  carries it freezes are digits of one nonzero integer of bounded size.
-/

namespace NormalNumbers.CollatzMirror.Sibling

/-- `S(u) = Σ (u_i + 1)`, the exponent of `r` contributed by a word. -/
def letterSum (u : List ℕ) : ℕ := (u.map (· + 1)).sum

@[simp] theorem letterSum_nil : letterSum [] = 0 := rfl

@[simp] theorem letterSum_cons (a : ℕ) (u : List ℕ) : letterSum (a :: u) = a + 1 + letterSum u := by
  simp [letterSum]

theorem wordVal_append {R : Type*} [CommRing R] (r : R) :
    ∀ u t : List ℕ, wordVal r (u ++ t) = wordVal r u + 3 ^ u.length * r ^ letterSum u *
      (wordVal r t - 1)
  | [], t => by simp [wordVal]
  | a :: u, t => by
      simp only [List.cons_append, wordVal, wordVal_append r u t, List.length_cons,
        letterSum_cons, pow_succ, pow_add]
      ring

/-- **The common tail of a synchronized pair cancels exactly.** -/
@[blueprint (title := "Synchronized word pairs: the common tail cancels exactly, so the collision polynomial is the frozen head polynomial")]
theorem pair_synced_eq {R : Type*} [CommRing R] (r : R) (e : ℕ) {u u' : List ℕ}
    (hl : u.length = u'.length) (hs : letterSum u = 2 * e + letterSum u') (t : List ℕ) :
    wordVal r (u ++ t) - r ^ (2 * e) * wordVal r (u' ++ t) =
      wordVal r u - r ^ (2 * e) * wordVal r u' := by
  rw [wordVal_append, wordVal_append, hl, hs, pow_add]
  ring

theorem odd_wordVal_two : ∀ u : List ℕ, Odd (wordVal (2 : ℤ) u)
  | [] => by simp [wordVal]
  | a :: u => by
      simp only [wordVal]
      refine Even.one_add ?_
      rw [pow_succ]
      exact ⟨3 * 2 ^ a * wordVal 2 u, by ring⟩

/-- At `r = 2` the pair value is odd (for `e ≥ 1`), hence nonzero. -/
theorem odd_pairVal_two {e : ℕ} (he : 1 ≤ e) (u u' : List ℕ) :
    Odd (wordVal (2 : ℤ) u - 2 ^ (2 * e) * wordVal 2 u') := by
  have hev : Even ((2 : ℤ) ^ (2 * e) * wordVal 2 u') := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * e = k + 1 := ⟨2 * e - 1, by omega⟩
    rw [hk, pow_succ]
    exact ⟨2 ^ k * wordVal 2 u', by ring⟩
  exact (odd_wordVal_two u).sub_even hev

theorem wordVal_two_pos : ∀ u : List ℕ, 0 < wordVal (2 : ℤ) u
  | [] => by simp [wordVal]
  | a :: u => by
      simp only [wordVal]
      have := wordVal_two_pos u
      positivity

theorem wordVal_two_lt : ∀ u : List ℕ, wordVal (2 : ℤ) u < 2 * 3 ^ u.length * 2 ^ letterSum u
  | [] => by simp [wordVal]
  | a :: u => by
      have ih := wordVal_two_lt u
      simp only [wordVal, List.length_cons, letterSum_cons]
      have h2 : (0 : ℤ) < 2 ^ (a + 1) := by positivity
      have h6 : (6 : ℤ) ≤ 3 * 2 ^ (a + 1) := by
        have : (2 : ℤ) ≤ 2 ^ (a + 1) := by
          calc (2 : ℤ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have ih' : wordVal (2 : ℤ) u ≤ 2 * 3 ^ u.length * 2 ^ letterSum u - 1 := by linarith
      have key : 3 * 2 ^ (a + 1) * wordVal (2 : ℤ) u ≤
          3 * 2 ^ (a + 1) * (2 * 3 ^ u.length * 2 ^ letterSum u - 1) :=
        mul_le_mul_of_nonneg_left ih' (by positivity)
      have e1 : (2 : ℤ) * 3 ^ (u.length + 1) * 2 ^ (a + 1 + letterSum u) =
          3 * 2 ^ (a + 1) * (2 * 3 ^ u.length * 2 ^ letterSum u) := by
        rw [pow_succ, pow_add]; ring
      rw [e1]
      nlinarith

/-- **Frozen-head bound.**  If two words are synchronized after their first `J` letters (equal
lengths, `S(u) = 2e + S(u')`, common tail `t`), then a collision `3^N ∣ wordVal 2 (u ++ t) −
4^e wordVal 2 (u' ++ t)` forces `3^N < 2·3^J·2^{S(u)}`, whatever the tail. -/
@[blueprint (title := "Frozen-head bound: a word pair synchronized after J letters collides at r = 2 only to depth below J + 1 + S(u) log_3 2, whatever the common tail")]
theorem synced_collision_lt {e : ℕ} (he : 1 ≤ e) {u u' : List ℕ} (hl : u.length = u'.length)
    (hs : letterSum u = 2 * e + letterSum u') (t : List ℕ) {N : ℕ}
    (hN : (3 : ℤ) ^ N ∣ wordVal 2 (u ++ t) - 2 ^ (2 * e) * wordVal 2 (u' ++ t)) :
    (3 : ℤ) ^ N < 2 * 3 ^ u.length * 2 ^ letterSum u := by
  rw [pair_synced_eq (2 : ℤ) e hl hs t] at hN
  set D := wordVal (2 : ℤ) u - 2 ^ (2 * e) * wordVal 2 u' with hD
  have hD0 : D ≠ 0 := by
    intro h0; have := odd_pairVal_two he u u'; rw [← hD, h0] at this
    exact (Int.not_odd_iff_even.2 (by decide)) this
  have hle : (3 : ℤ) ^ N ≤ |D| := Int.le_of_dvd (abs_pos.2 hD0) ((dvd_abs _ _).2 hN)
  have hu := wordVal_two_lt u
  have hu' := wordVal_two_lt u'
  have hp := wordVal_two_pos u
  have hp' := wordVal_two_pos u'
  have hmax : (2 : ℤ) ^ (2 * e) * (2 * 3 ^ u'.length * 2 ^ letterSum u') =
      2 * 3 ^ u.length * 2 ^ letterSum u := by
    rw [hs, hl, pow_add]; ring
  have h4 : (0 : ℤ) < 2 ^ (2 * e) := by positivity
  have hb : (2 : ℤ) ^ (2 * e) * wordVal 2 u' < 2 * 3 ^ u.length * 2 ^ letterSum u := by
    rw [← hmax]; exact mul_lt_mul_of_pos_left hu' h4
  have hpos : (0 : ℤ) < 2 ^ (2 * e) * wordVal 2 u' := mul_pos h4 hp'
  have habs : |D| < 2 * 3 ^ u.length * 2 ^ letterSum u := by
    rw [abs_lt]; constructor <;> linarith
  linarith

/-- Over the whole disk a synchronized pair is its head: the collision polynomial in `s` does not
see the common tail. -/
theorem pairPolyS_synced (e : ℕ) {u u' : List ℕ} (hl : u.length = u'.length)
    (hs : letterSum u = 2 * e + letterSum u') (t : List ℕ) :
    pairPolyS e (u ++ t) (u' ++ t) = pairPolyS e u u' := by
  unfold pairPolyS wordPolyS
  exact pair_synced_eq _ e hl hs t

/-- **Constant-offset stretches reduce to one word.**  If two words share the tail `t` after heads
of equal length, the pair value is the head pair value plus `3^J (r^{S(u)} − r^{2e+S(u')})(W_t − 1)`:
over the stretch the offset `S(u) − 2e − S(u')` is constant and only the single word `t` is random.
The synchronized case `pair_synced_eq` is offset `0`. -/
theorem pair_append_eq {R : Type*} [CommRing R] (r : R) (e : ℕ) {u u' : List ℕ}
    (hl : u.length = u'.length) (t : List ℕ) :
    wordVal r (u ++ t) - r ^ (2 * e) * wordVal r (u' ++ t) =
      (wordVal r u - r ^ (2 * e) * wordVal r u') +
        3 ^ u.length * (r ^ letterSum u - r ^ (2 * e + letterSum u')) * (wordVal r t - 1) := by
  rw [wordVal_append, wordVal_append, hl, pow_add]
  ring

open NormalNumbers.CollatzMirror.Ratio (wt) in
/-- **Open node (lap 30): the joint value–derivative tail at `r = 2` decays faster than `3^{-k}`.**

`P_{w,w'}(3^{k+2} ∣ h(2), 3^k ∣ h'(2)) ≤ C (e+1) ρ^k` with `ρ < 1/3`, for word pairs with `n`
letters, `h = wordVal X w − X^{2e} wordVal X w'`, `3 ∣ e`.  This is the core of
`HighStratumBounded`: a pair stays non-transversal over the disk only while both conditions hold,
and its contribution is then `≈ 3^{2+τ}`.  Not yet an edge: the strata `τ ≥ 3` can also be
non-linear-dominant (quadratic coefficient tying with the linear one), which needs the same tail for
the next Taylor coefficient at the other disk centres.

Evidence.  True joint rate `≈ 1/9` (lap 29).  Certificates (`experiments/collatz_mirror/sibling_l2/rho_offset.py`, lap 30; exact
offset `c` with `|c| ≤ K`, `A mod 2·3^m`, value and derivative carries mod `3^m`, top digit
adversarial and fixed before the next letters): all states `0.3428` (`m = 1`); states `3 ∤ c`:
`0.290, 0.294, 0.296, 0.296` (`K = 6, 12, 24, 40`); all `c ≠ 0` at `m = 2`, `K = 10`: `0.2774`.
So the certificate is critical only through exact synchronization (`c = 0`, now bounded by
`synced_collision_lt`) and constant offsets `c ≡ 0 mod 2·3^m` (invisible at precision `m`; by
`pair_append_eq` a constant-offset stretch is one word hitting a target).  Mechanism (proposed):
precision growing with `v_3(c)`, sync stretches capped by the frozen-head bound. -/
def JointTailBound : Prop :=
  ∃ C ρ : ℝ, ρ < 1 / 3 ∧ ∀ e n k : ℕ, 3 ∣ e →
    (∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if (3 : ℤ) ^ (k + 2) ∣ (pairPoly e (List.ofFn p.1) (List.ofFn p.2)).eval 2 ∧
          (3 : ℤ) ^ k ∣ (pairPoly e (List.ofFn p.1) (List.ofFn p.2)).derivative.eval 2
        then (1 : ℝ) else 0)) ≤ C * (e + 1) * ρ ^ k

end NormalNumbers.CollatzMirror.Sibling
