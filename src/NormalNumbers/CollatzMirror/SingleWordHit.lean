/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.SyncFrozen

/-!
# A single sibling word hits a residue class with probability `≤ (2/3)^k` (lane G, lap 30)

Over a constant-offset stretch the pair value is the head value plus a fixed multiple of
`W_t − 1` for the common tail `t` (`pair_append_eq`), so the pair survives only if one random word
`W_t = wordVal r t` hits a prescribed class.  This file bounds that hitting probability.

**Theorem** (`hitMass_le`).  For `r ≡ 2 mod 3`, `3 ∤ m`, any target `x` and words of `n`
letters (weights `2^{-Σ(a_i+1)}`),

    P( 3^{k+1} ∣ m·wordVal r w − x ) ≤ (2/3)^{min n k}.

Proof: `wordVal r (a :: w) = 1 + 3 r^{a+1} wordVal r w` with `wordVal r w ≡ 1 mod 3`, so the class
of the target modulo 3 fixes the parity of the first letter `a` (`r ≡ −1 mod 3`); either parity has
weight at most `Σ_j 2^{-(2j+1)} = 2/3`.  Then recurse on the tail with multiplier `m r^{a+1}`.

So a constant-offset stretch survives a level with probability at most `(1/3)·(2/3) = 2/9 < 1/3`
(staying at the offset costs `P(b = a) = 1/3`): such stretches are subcritical, unlike exact
synchronization, which the frozen-head bound `synced_collision_lt` handles.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg summable_wt)

/-- The weight of one word if `3^k ∣ m·wordVal r w − x`, else `0`. -/
noncomputable def hitTerm (r m x : ℤ) (n k : ℕ) (w : Fin n → ℕ) : ℝ :=
  wt w * (if (3 : ℤ) ^ k ∣ m * wordVal r (List.ofFn w) - x then (1 : ℝ) else 0)

/-- The weight of words of `n` letters with `3^k ∣ m·wordVal r w − x`. -/
noncomputable def hitMass (r m x : ℤ) (n k : ℕ) : ℝ := ∑' w : Fin n → ℕ, hitTerm r m x n k w

theorem hitMass_term_le (r m x : ℤ) (n k : ℕ) (w : Fin n → ℕ) :
    hitTerm r m x n k w ≤ wt w := by
  unfold hitTerm
  have := wt_nonneg w
  split_ifs <;> simp [this]

theorem hitMass_term_nonneg (r m x : ℤ) (n k : ℕ) (w : Fin n → ℕ) :
    0 ≤ hitTerm r m x n k w := by
  unfold hitTerm
  have := wt_nonneg w
  split_ifs <;> simp [this]

theorem summable_hitMass_term (r m x : ℤ) (n k : ℕ) :
    Summable (fun w : Fin n → ℕ => hitTerm r m x n k w) :=
  Summable.of_nonneg_of_le (hitMass_term_nonneg r m x n k) (hitMass_term_le r m x n k)
    (summable_wt n)

theorem hitMass_nonneg (r m x : ℤ) (n k : ℕ) : 0 ≤ hitMass r m x n k :=
  tsum_nonneg (hitMass_term_nonneg r m x n k)

theorem hitMass_le_one (r m x : ℤ) (n k : ℕ) : hitMass r m x n k ≤ 1 := by
  have h1 : ∑' w : Fin n → ℕ, wt w = 1 := (hasSum_wordWeight n).tsum_eq
  calc hitMass r m x n k ≤ ∑' w : Fin n → ℕ, wt w :=
        Summable.tsum_le_tsum (hitMass_term_le r m x n k) (summable_hitMass_term r m x n k)
          (summable_wt n)
    _ = 1 := h1

/-- Words over `r ≡ 2 mod 3` are `≡ 1 mod 3`. -/
theorem three_dvd_wordVal_sub_one (r : ℤ) (w : List ℕ) : (3 : ℤ) ∣ wordVal r w - 1 := by
  obtain ⟨m, hm⟩ := wordVal_int_eq r w
  exact ⟨m, by rw [hm]; ring⟩

/-- **Parity weight.**  If `I` is `2`-periodic and not both `I 0`, `I 1` hold, the first-letter
weight of `I` is at most `2/3`. -/
theorem tsum_half_ite_le (I : ℕ → Prop) [DecidablePred I] (hper : ∀ a, I (a + 2) ↔ I a)
    (hnot : ¬ (I 0 ∧ I 1)) :
    ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0) ≤ 2 / 3 := by
  have hev : ∀ j, I (2 * j) ↔ I 0 := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [show 2 * (j + 1) = 2 * j + 2 by ring, hper]; exact ih
  have hod : ∀ j, I (2 * j + 1) ↔ I 1 := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, hper]; exact ih
  set i0 : ℝ := if I 0 then 1 else 0
  set i1 : ℝ := if I 1 then 1 else 0
  have hq : HasSum (fun j : ℕ => ((1 / 4 : ℝ)) ^ j) (4 / 3) := by
    have := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have h0 : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * j + 1) * (if I (2 * j) then 1 else 0))
      (i0 * (2 / 3)) := by
    have e : (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * j + 1) * (if I (2 * j) then 1 else 0)) =
        fun j => (1 / 2 * i0) * (1 / 4 : ℝ) ^ j := by
      funext j
      have hc : (if I (2 * j) then (1 : ℝ) else 0) = i0 := by simp only [i0, hev j]
      rw [hc, pow_succ, pow_mul]; norm_num; ring
    rw [e, show i0 * (2 / 3) = (1 / 2 * i0) * (4 / 3) by ring]
    exact hq.mul_left _
  have h1 : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * j + 1 + 1) * (if I (2 * j + 1) then 1 else 0))
      (i1 * (1 / 3)) := by
    have e : (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * j + 1 + 1) * (if I (2 * j + 1) then 1 else 0)) =
        fun j => (1 / 4 * i1) * (1 / 4 : ℝ) ^ j := by
      funext j
      have hc : (if I (2 * j + 1) then (1 : ℝ) else 0) = i1 := by simp only [i1, hod j]
      rw [hc, pow_succ, pow_succ, pow_mul]; norm_num; ring
    rw [e, show i1 * (1 / 3) = (1 / 4 * i1) * (4 / 3) by ring]
    exact hq.mul_left _
  have htot := HasSum.even_add_odd
    (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) h0 h1
  rw [htot.tsum_eq]
  by_cases a0 : I 0 <;> by_cases a1 : I 1
  · exact absurd ⟨a0, a1⟩ hnot
  · simp [i0, i1, a0, a1]
  · simp [i0, i1, a0, a1]; norm_num
  · simp [i0, i1, a0, a1]; norm_num

set_option maxHeartbeats 1000000 in
/-- **A sibling word hits a class mod `3^{k+1}` with probability at most `(2/3)^{min n k}`.** -/
@[blueprint (title := "A single sibling word hits a residue class mod 3^(k+1) with probability at most (2/3)^min(n,k): constant-offset stretches are subcritical")]
theorem hitMass_le {r : ℤ} (hr : r % 3 = 2) :
    ∀ (n k : ℕ) (m x : ℤ), ¬ (3 : ℤ) ∣ m → hitMass r m x n (k + 1) ≤ (2 / 3) ^ min n k
  | 0, k, m, x, _ => by simpa using hitMass_le_one r m x 0 (k + 1)
  | n + 1, 0, m, x, _ => by simpa using hitMass_le_one r m x (n + 1) 1
  | n + 1, k + 1, m, x, hm => by
      have hr3 : ¬ (3 : ℤ) ∣ r := by omega
      by_cases hmx : (3 : ℤ) ∣ m - x
      swap
      · -- no word hits: `m (1 + 3 …) − x ≡ m − x mod 3`
        have h0 : hitMass r m x (n + 1) (k + 1 + 1) = 0 := by
          unfold hitMass
          refine (tsum_congr fun v => ?_).trans tsum_zero
          unfold hitTerm
          rw [if_neg, mul_zero]
          intro hd
          apply hmx
          obtain ⟨t, ht⟩ := three_dvd_wordVal_sub_one r (List.ofFn v)
          have h3 : (3 : ℤ) ∣ m * wordVal r (List.ofFn v) - x :=
            dvd_trans (dvd_pow_self 3 (by omega)) hd
          have : m - x = (m * wordVal r (List.ofFn v) - x) - 3 * (m * t) := by
            rw [show wordVal r (List.ofFn v) = 1 + 3 * t by linarith]; ring
          rw [this]; exact dvd_sub h3 (dvd_mul_right _ _)
        rw [h0]; positivity
      obtain ⟨z, hz⟩ := hmx
      set y : ℤ := -z
      -- the parity indicator of the first letter
      let I : ℕ → Prop := fun a => (3 : ℤ) ∣ m * r ^ (a + 1) - y
      have hper : ∀ a, I (a + 2) ↔ I a := by
        intro a
        obtain ⟨q, hq⟩ : ∃ q, r = 3 * q + 2 := ⟨r / 3, by omega⟩
        have e : m * r ^ (a + 2 + 1) - y = (m * r ^ (a + 1) - y) + 3 * (m * r ^ (a + 1) *
            (3 * q ^ 2 + 4 * q + 1)) := by rw [hq]; ring
        simp only [I, e]
        exact (dvd_add_left (dvd_mul_right _ _))
      have hnot : ¬ (I 0 ∧ I 1) := by
        rintro ⟨h0, h1⟩
        have hd : (3 : ℤ) ∣ m * r * (r - 1) := by
          have h1' : (3 : ℤ) ∣ m * r ^ (1 + 1) - y := h1
          have h0' : (3 : ℤ) ∣ m * r ^ (0 + 1) - y := h0
          have e : m * r * (r - 1) = (m * r ^ (1 + 1) - y) - (m * r ^ (0 + 1) - y) := by ring
          rw [e]; exact dvd_sub h1' h0'
        rcases Int.prime_three.dvd_or_dvd hd with h | h
        · rcases Int.prime_three.dvd_or_dvd h with h' | h'
          · exact hm h'
          · exact hr3 h'
        · omega
      set B : ℝ := (2 / 3) ^ min n k
      -- the recursion
      have hrec : ∀ (a : ℕ) (w : Fin n → ℕ),
          hitTerm r m x (n + 1) (k + 1 + 1) (Fin.cons a w : Fin (n + 1) → ℕ) ≤
          ((1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) *
            hitTerm r (m * r ^ (a + 1)) y n (k + 1) w := by
        intro a w
        unfold hitTerm
        rw [wt_cons]
        have hw := wt_nonneg w
        have hp : (0 : ℝ) ≤ (1 / 2) ^ (a + 1) := by positivity
        have key : m * wordVal r (List.ofFn (Fin.cons a w : Fin (n + 1) → ℕ)) - x =
            3 * ((m * r ^ (a + 1)) * wordVal r (List.ofFn w) - y) := by
          simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, wordVal, y]
          linear_combination hz
        by_cases hd : (3 : ℤ) ^ (k + 1 + 1) ∣ m * wordVal r (List.ofFn
            (Fin.cons a w : Fin (n + 1) → ℕ)) - x
        · have hd' : (3 : ℤ) ^ (k + 1) ∣ (m * r ^ (a + 1)) * wordVal r (List.ofFn w) - y := by
            rw [key, pow_succ, mul_comm _ 3] at hd
            exact (mul_dvd_mul_iff_left (by norm_num)).1 hd
          have hI : I a := by
            obtain ⟨t, ht⟩ := three_dvd_wordVal_sub_one r (List.ofFn w)
            have h3 : (3 : ℤ) ∣ (m * r ^ (a + 1)) * wordVal r (List.ofFn w) - y :=
              dvd_trans (dvd_pow_self 3 (by omega)) hd'
            have : m * r ^ (a + 1) - y =
                ((m * r ^ (a + 1)) * wordVal r (List.ofFn w) - y) - 3 * (m * r ^ (a + 1) * t) := by
              rw [show wordVal r (List.ofFn w) = 1 + 3 * t by linarith]; ring
            show (3 : ℤ) ∣ m * r ^ (a + 1) - y
            rw [this]; exact dvd_sub h3 (dvd_mul_right _ _)
          rw [if_pos hd, if_pos hI, if_pos hd']
          ring_nf; exact le_refl _
        · rw [if_neg hd, mul_zero]
          split_ifs <;> positivity
      -- summability
      let G : ℕ × (Fin n → ℕ) → ℝ := fun p =>
        ((1 / 2 : ℝ) ^ (p.1 + 1) * (if I p.1 then 1 else 0)) *
          hitTerm r (m * r ^ (p.1 + 1)) y n (k + 1) p.2
      have hGnn : ∀ p, 0 ≤ G p := by
        intro p
        have := hitMass_term_nonneg r (m * r ^ (p.1 + 1)) y n (k + 1) p.2
        have : (0 : ℝ) ≤ (1 / 2) ^ (p.1 + 1) * (if I p.1 then 1 else 0) := by
          split_ifs <;> positivity
        positivity
      have hGle : ∀ p, G p ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * wt p.2 := by
        intro p
        have h1 := hitMass_term_le r (m * r ^ (p.1 + 1)) y n (k + 1) p.2
        have h2 := hitMass_term_nonneg r (m * r ^ (p.1 + 1)) y n (k + 1) p.2
        have h3 : (1 / 2 : ℝ) ^ (p.1 + 1) * (if I p.1 then 1 else 0) ≤ (1 / 2) ^ (p.1 + 1) := by
          split_ifs <;> simp
        have h4 : (0 : ℝ) ≤ (1 / 2) ^ (p.1 + 1) * (if I p.1 then 1 else 0) := by
          split_ifs <;> positivity
        calc G p ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * hitTerm r (m * r ^ (p.1 + 1)) y n (k + 1) p.2 :=
              mul_le_mul_of_nonneg_right h3 h2
          _ ≤ (1 / 2 : ℝ) ^ (p.1 + 1) * wt p.2 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      have hbase : Summable (fun p : ℕ × (Fin n → ℕ) => (1 / 2 : ℝ) ^ (p.1 + 1) * wt p.2) :=
        Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) (g := fun w => wt w)
          summable_half_pow_succ (summable_wt n) (fun a => by positivity) (fun w => wt_nonneg w)
      have hGs : Summable G := Summable.of_nonneg_of_le hGnn hGle hbase
      have hFs : Summable (fun p : ℕ × (Fin n → ℕ) =>
          hitTerm r m x (n + 1) (k + 1 + 1) (Fin.cons p.1 p.2 : Fin (n + 1) → ℕ)) :=
        Summable.of_nonneg_of_le (fun p => hitMass_term_nonneg r m x (n + 1) _ _)
          (fun p => hrec p.1 p.2) hGs
      -- assemble
      unfold hitMass
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq]
      have hcons : ∀ p : ℕ × (Fin n → ℕ),
          (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)) p = Fin.cons p.1 p.2 := fun p => rfl
      simp only [hcons]
      calc _ ≤ ∑' p : ℕ × (Fin n → ℕ), G p :=
            Summable.tsum_le_tsum (fun p => hrec p.1 p.2) hFs hGs
        _ = ∑' a : ℕ, ((1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) *
              hitMass r (m * r ^ (a + 1)) y n (k + 1) := by
            rw [hGs.tsum_prod' (fun a => by
              show Summable (fun c => ((1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) *
                hitTerm r (m * r ^ (a + 1)) y n (k + 1) c)
              exact (summable_hitMass_term r (m * r ^ (a + 1)) y n (k + 1)).mul_left _)]
            refine tsum_congr fun a => ?_
            show ∑' c, ((1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) *
                hitTerm r (m * r ^ (a + 1)) y n (k + 1) c = _
            rw [tsum_mul_left]
            rfl
        _ ≤ ∑' a : ℕ, ((1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) * B := by
            have hmr : ∀ a : ℕ, ¬ (3 : ℤ) ∣ m * r ^ (a + 1) := by
              intro a h
              rcases Int.prime_three.dvd_or_dvd h with h' | h'
              · exact hm h'
              · exact hr3 (Int.prime_three.dvd_of_dvd_pow h')
            have hs1 : Summable (fun a : ℕ => ((1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0))) :=
              Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity)
                (fun a => by split_ifs <;> simp) summable_half_pow_succ
            refine Summable.tsum_le_tsum (fun a => ?_) ?_ (hs1.mul_right B)
            · have h4 : (0 : ℝ) ≤ (1 / 2) ^ (a + 1) * (if I a then 1 else 0) := by
                split_ifs <;> positivity
              exact mul_le_mul_of_nonneg_left (hitMass_le hr n k _ y (hmr a)) h4
            · refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) hs1
              · have h4 : (0 : ℝ) ≤ (1 / 2) ^ (a + 1) * (if I a then 1 else 0) := by
                  split_ifs <;> positivity
                exact mul_nonneg h4 (hitMass_nonneg _ _ _ _ _)
              · have h4 : (0 : ℝ) ≤ (1 / 2) ^ (a + 1) * (if I a then 1 else 0) := by
                  split_ifs <;> positivity
                calc _ ≤ ((1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) * 1 :=
                      mul_le_mul_of_nonneg_left (hitMass_le_one _ _ _ _ _) h4
                  _ = _ := mul_one _
        _ = (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * (if I a then 1 else 0)) * B := tsum_mul_right
        _ ≤ (2 / 3) * B := by
            have hB : (0 : ℝ) ≤ B := by positivity
            exact mul_le_mul_of_nonneg_right (tsum_half_ite_le I hper hnot) hB
        _ = (2 / 3 : ℝ) ^ min (n + 1) (k + 1) := by
            rw [show min (n + 1) (k + 1) = min n k + 1 by omega, pow_succ]; ring

end NormalNumbers.CollatzMirror.Sibling
