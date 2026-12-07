/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.BandZero

/-!
# The band test below `2^56`, by a search of the 2-adic tree

Lane E, lap 14.

`BandZero.bandAll_cert` checks `BandOK c` for every `c < 2^24` one by one.  Almost every `c`
fails the hypotheses of `BandOK` (`c` and `c²` free), and the ones that pass are the integer
points of a thin tree: if `c` and `c²` have no two adjacent ones, then for every `k` the residue
`r = c mod 2^(k+1)` is free and `r² mod 2^(k+2)` is free (`sq_mod_lift`: the square mod `2^(k+2)`
depends on `c mod 2^(k+1)` only).  So a depth-first search of that tree visits every such `c`.

* `chk d p r`: the search from the node `r mod p` (`p = 2^k`), `d` more bits; at every child
  whose new top bit is set it runs the band test `bandB`.
* `chk_sound`: if the search from `(k, r)` returns `true`, every `c < 2^(k+d)` with
  `c ≡ r (mod 2^k)` and `c`, `c²` free passes `bandB`.
* `dfs_cert` (`native_decide`): the search from `(1, 1)` with `55` more bits returns `true`.
* `bandOK_lt_dfs`: `BandOK c` for every `c < 2^56`.
* `band_hit_dfs`: for `L ≤ 86`, odd `c > 1` and `20c³ + 8c < 4^L`, every root `x ∈ (0,1)` of
  `x² - 2^L x + c` has two adjacent ones, with no hypothesis (`band_hit_small` had `L ≤ 37`).

The tree has about `1.32^k` nodes at depth `k` (`experiments/ruler_zero/probe14_dfs.js`: `8.4·10⁷`
nodes below `2^56`, `319251` integers `c` with `c`, `c²` free, no failure of the band test; the
same probe run to `2^64`: `7.6·10⁸` nodes, `1141749` such `c`, no failure; control: with the cut
at `3m/2 + 3` instead of `m` the test fails at `c = 553`).
-/

namespace NormalNumbers.BorelClass.BandZero

open NormalNumbers.BorelClass.SquareWindow

/-- The square mod `2^(k+2)` depends on the residue mod `2^(k+1)` only. -/
theorem sq_mod_lift (c k : ℕ) :
    c ^ 2 % 2 ^ (k + 2) = (c % 2 ^ (k + 1)) * (c % 2 ^ (k + 1)) % 2 ^ (k + 2) := by
  have h := Nat.div_add_mod c (2 ^ (k + 1))
  set q := c / 2 ^ (k + 1)
  set r := c % 2 ^ (k + 1)
  have e : c ^ 2 = r * r + 2 ^ (k + 2) * (q * r + 2 ^ k * (q * q)) := by
    rw [← h]; ring
  rw [e, Nat.add_mul_mod_self_left]

/-- **The search.**  `chk d p r` with `p = 2^k`, `r < p`: the node `r mod 2^k`, `d` more bits.
The two children are `r` and `r + p` (mod `2p`); a child is kept when it is free and its square
mod `4p` is free; a kept child `r + p` must pass the band test. -/
def chk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | d + 1, p, r =>
    (!freeB (r * r % (4 * p)) || chk d (2 * p) r) &&
    (!(freeB (r + p) && freeB ((r + p) * (r + p) % (4 * p))) ||
      (bandB (r + p) && chk d (2 * p) (r + p)))

/-- **Soundness of the search.** -/
theorem chk_sound : ∀ d k r, r < 2 ^ k → bandB r = true → chk d (2 ^ k) r = true →
    ∀ c, c < 2 ^ (k + d) → c % 2 ^ k = r → Free c → Free (c ^ 2) → bandB c = true
  | 0, k, r, _, hb, _, c, hc, hcr, _, _ => by
    have hc' : c < 2 ^ k := by simpa using hc
    rw [Nat.mod_eq_of_lt hc'] at hcr
    rw [hcr]; exact hb
  | d + 1, k, r, hr, hb, h, c, hc, hcr, hf, hf2 => by
    have e2 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have e4 : 4 * 2 ^ k = 2 ^ (k + 2) := by rw [pow_add]; ring
    rw [chk, e2, e4, Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    have hpk : 0 < 2 ^ k := by positivity
    obtain ⟨r', hr'⟩ : ∃ r', c % 2 ^ (k + 1) = r' := ⟨_, rfl⟩
    have hr'lt : r' < 2 ^ (k + 1) := by rw [← hr']; exact Nat.mod_lt _ (by positivity)
    have hr'mod : r' % 2 ^ k = r := by
      rw [← hr', Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ k)), hcr]
    have hfr' : Free r' := by rw [← hr']; exact hf.mod (k + 1)
    have hfs : Free (r' * r' % 2 ^ (k + 2)) := by
      rw [← hr', ← sq_mod_lift]; exact hf2.mod (k + 2)
    have hc' : c < 2 ^ (k + 1 + d) := by
      rw [show k + 1 + d = k + (d + 1) by ring]; exact hc
    have hdm := Nat.div_add_mod r' (2 ^ k)
    rw [hr'mod] at hdm
    have hq : r' / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpk]; omega
    have hcase : r' = r ∨ r' = r + 2 ^ k := by
      generalize r' / 2 ^ k = q at hdm hq
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl
      · left; simpa using hdm.symm
      · right; rw [mul_one] at hdm; omega
    rcases hcase with he | he
    · rw [he] at hfs hr'
      rw [(freeB_iff _).2 hfs] at h0
      have hch : chk d (2 ^ (k + 1)) r = true := by simpa using h0
      have hr1 : r < 2 ^ (k + 1) := by rw [← e2]; omega
      exact chk_sound d (k + 1) r hr1 hb hch c hc' hr' hf hf2
    · rw [he] at hfs hfr' hr'
      rw [(freeB_iff _).2 hfs, (freeB_iff _).2 hfr'] at h1
      have h1' : bandB (r + 2 ^ k) = true ∧ chk d (2 ^ (k + 1)) (r + 2 ^ k) = true := by
        simpa using h1
      have hr1 : r + 2 ^ k < 2 ^ (k + 1) := by rw [← e2]; omega
      exact chk_sound d (k + 1) (r + 2 ^ k) hr1 h1'.1 h1'.2 c hc' hr' hf hf2

theorem bandB_one : bandB 1 = true := by
  simp [bandB]

/-- **The certificate**: the search from the node `1 mod 2` with `55` more bits passes
(about `8.4·10⁷` nodes, one minute of compiled evaluation). -/
theorem dfs_cert : chk 55 2 1 = true := by
  native_decide

/-- **`BandOK` below `2^56`.** -/
theorem bandOK_lt_dfs {c : ℕ} (hc : c < 2 ^ 56) : BandOK c := by
  intro hodd h1 hf hf2
  have hb : bandB c = true :=
    chk_sound 55 1 1 (by norm_num) bandB_one dfs_cert c (by simpa using hc) (by simpa using hodd)
      hf hf2
  exact bandOK_of_bandB hb hodd h1 hf hf2

/-- **The band for `L ≤ 86`, unconditionally.**  For `L ≤ 86`, odd `c > 1` and
`20c³ + 8c < 4^L`, every root `x ∈ (0,1)` of `x² - 2^L x + c` has two adjacent ones. -/
@[blueprint (title := "No 11-free root of x^2 - 2^L x + c for odd c, 20c^3 + 8c < 4^L, L <= 86")]
theorem band_hit_dfs {L c : ℕ} (hL : L ≤ 86) (hc : c % 2 = 1) (h1 : 1 < c)
    (hS : 20 * c ^ 3 + 8 * c < 4 ^ L) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  have hcB : c < 2 ^ 56 := by
    by_contra hge
    push Not at hge
    have h3 : (2 ^ 56) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hge 3
    have h4 : 4 ^ L ≤ 4 ^ 86 := Nat.pow_le_pow_right (by norm_num) hL
    have : (20 : ℕ) * (2 ^ 56) ^ 3 > 4 ^ 86 := by norm_num
    omega
  exact band_hit_of_ok (bandOK_lt_dfs hcB) hc h1 hS x hx0 hx1 hroot

end NormalNumbers.BorelClass.BandZero
