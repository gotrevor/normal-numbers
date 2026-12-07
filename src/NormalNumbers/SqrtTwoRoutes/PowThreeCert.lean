/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PowThreeChecker
import Mathlib.Tactic

/-!
# Soundness of the layered rank certificate

This file proves the soundness half of the layered certificate checked by `levelOK`
(`PowThreeChecker.lean`).  Consider a sequence `c` that, from some index `N` on, walks the graph
`v → (2v + e) mod q` (`e ∈ {0, 1}`), avoids residue `wd` mod 32, and whose `/3` always lies in the
previous level's packed array `Lp`.  If `levelOK` holds, then `level_sound` shows that either the
sequence eventually stays inside the next packed array `Lc`, or it is eventually deterministic: two
late times at the same cell have the same successor.  `eventually_periodic_of_det` turns the
second outcome into eventual periodicity.

The proof reads ranks along the walk.  Each certified edge does not increase the rank, so the rank
is eventually constant.  An odd constant rank means the cell is retained, hence in `Lc`.  An even
constant rank allows at most one same-rank successor, which forces determinism.

`getP` is treated as an opaque function throughout; only the facts checked by `levelOK` are used.
-/

namespace NormalNumbers.SqrtTwoRoutes.PowThreeCert

open NormalNumbers.SqrtTwoRoutes.PowThreeChecker

/-- Adjacent strict increase on `[0, n)` gives strict increase on `[0, n)`. -/
theorem strictMono_of_adj {f : ℕ → ℕ} {n : ℕ} (h : ∀ i, i + 1 < n → f i < f (i + 1)) :
    ∀ i j, i < j → j < n → f i < f j := by
  intro i j hij hjn
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h' | h'
    · exact lt_trans (ih h' (by omega)) (h j (by omega))
    · subst h'; exact h i hjn

/-- Adjacent strict increase on `[0, n)` gives injectivity on `[0, n)`. -/
theorem inj_of_adj {f : ℕ → ℕ} {n : ℕ} (h : ∀ i, i + 1 < n → f i < f (i + 1)) :
    ∀ i j, i < n → j < n → f i = f j → i = j := by
  intro i j hi hj he
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd he (ne_of_lt (strictMono_of_adj h i j h' hj))
  · exact h'
  · exact absurd he.symm (ne_of_lt (strictMono_of_adj h j i h' hi))

/-- The gap lemma: a value strictly between consecutive entries `f (s - 1)` and `f s` (with the
obvious conventions at the ends) is not attained on `[0, n)`. -/
theorem not_mem_of_gap {f : ℕ → ℕ} {n s p : ℕ} (h : ∀ i, i + 1 < n → f i < f (i + 1))
    (hs : s ≤ n) (hlo : s = 0 ∨ f (s - 1) < p) (hhi : s = n ∨ p < f s) :
    ∀ i < n, f i ≠ p := by
  intro i hi he
  by_cases his : i < s
  · rcases hlo with h0 | h0
    · omega
    · have : f i ≤ f (s - 1) := by
        rcases Nat.lt_or_ge i (s - 1) with h1 | h1
        · exact le_of_lt (strictMono_of_adj h i (s - 1) h1 (by omega))
        · have : i = s - 1 := by omega
          rw [this]
      omega
  · rcases hhi with h0 | h0
    · omega
    · have : f s ≤ f i := by
        rcases Nat.lt_or_ge s i with h1 | h1
        · exact le_of_lt (strictMono_of_adj h s i h1 hi)
        · have : s = i := by omega
          rw [this]
      omega

/-- The first conjunct of `levelOK`: `Lp` increases strictly at each adjacent pair. -/
theorem adj_of_levelOK {q wd nP Lp wP R wR E wE C wC Lc wLc nC : ℕ}
    (hok : levelOK q wd nP Lp wP R wR E wE C wC Lc wLc nC = true) :
    ∀ i, i + 1 < nP → getP Lp wP i < getP Lp wP (i + 1) := by
  simp only [levelOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hok
  intro i hi
  exact hok.1 i (by omega)

/-- A strictly increasing packed array (from the first conjunct of `levelOK`) is strictly
increasing on `[0, nP)`. -/
theorem getP_strictMono_of {q wd nP Lp wP R wR E wE C wC Lc wLc nC : ℕ}
    (hok : levelOK q wd nP Lp wP R wR E wE C wC Lc wLc nC = true) :
    ∀ i j, i < j → j < nP → getP Lp wP i < getP Lp wP j :=
  strictMono_of_adj (adj_of_levelOK hok)

/-- The second conjunct of `levelOK`: every candidate index passes `vertexAt`. -/
theorem vertex_of_levelOK {q wd nP Lp wP R wR E wE C wC Lc wLc nC : ℕ}
    (hok : levelOK q wd nP Lp wP R wR E wE C wC Lc wLc nC = true) :
    ∀ k < 3 * nP,
      vertexAt q wd nP Lp wP R wR E wE C wC Lc wLc nC k (3 * getP Lp wP (k / 3) + k % 3) = true := by
  simp only [levelOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  exact hok.2

/-- A certified edge to a successor that is not ignored and whose `/3` lies in `Lp` points at the
successor's candidate index, with rank at most `rk`. -/
theorem edge_succ {q wd nP Lp wP R wR rk u j : ℕ}
    (hadj : ∀ i, i + 1 < nP → getP Lp wP i < getP Lp wP (i + 1))
    (h : edgeOK q wd nP Lp wP R wR rk u j = true) (hu : u % 32 ≠ wd)
    (hm : ∃ i < nP, getP Lp wP i = u / 3) :
    j < 3 * nP ∧ getP Lp wP (j / 3) = u / 3 ∧ j % 3 = u % 3 ∧ getP R wR j ≤ rk := by
  unfold edgeOK at h
  simp only [Bool.or_eq_true, beq_iff_eq, hu, false_or] at h
  split_ifs at h with hj
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨hj, h.1.1, h.1.2, h.2⟩
  · exfalso
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    obtain ⟨i, hi, he⟩ := hm
    exact not_mem_of_gap hadj hs hlo hhi i hi he

/-- Soundness of one level.  A walk that eventually follows the graph, avoids `wd` mod 32 and has
its `/3` in `Lp` either eventually lies in `Lc`, or is eventually deterministic. -/
theorem level_sound {q wd nP Lp wP R wR E wE C wC Lc wLc nC : ℕ}
    (hok : levelOK q wd nP Lp wP R wR E wE C wC Lc wLc nC = true)
    (c : ℕ → ℕ) (N : ℕ)
    (hstep : ∀ n ≥ N, c (n + 1) = 2 * c n % q ∨ c (n + 1) = (2 * c n + 1) % q)
    (havoid : ∀ n ≥ N, c n % 32 ≠ wd)
    (hmem : ∀ n ≥ N, ∃ i < nP, getP Lp wP i = c n / 3) :
    (∃ N', ∀ n ≥ N', ∃ i < nC, getP Lc wLc i = c n) ∨
    (∃ N', ∀ n ≥ N', ∀ n' ≥ N', c n = c n' → c (n + 1) = c (n' + 1)) := by
  classical
  have hadj := adj_of_levelOK hok
  have hvert := vertex_of_levelOK hok
  have hmem' : ∀ n, ∃ i, N ≤ n → i < nP ∧ getP Lp wP i = c n / 3 := by
    intro n
    by_cases h : N ≤ n
    · obtain ⟨i, hi, he⟩ := hmem n h
      exact ⟨i, fun _ => ⟨hi, he⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose idx hidx using hmem'
  -- the candidate index of the cell at time `n`
  let k : ℕ → ℕ := fun n => 3 * idx n + c n % 3
  have hk_lt : ∀ n ≥ N, k n < 3 * nP := by
    intro n hn
    have := (hidx n hn).1
    show 3 * idx n + c n % 3 < 3 * nP
    omega
  have hk_div : ∀ n, k n / 3 = idx n := fun n => by
    show (3 * idx n + c n % 3) / 3 = idx n
    omega
  have hk_mod : ∀ n, k n % 3 = c n % 3 := fun n => by
    show (3 * idx n + c n % 3) % 3 = c n % 3
    omega
  have hk_cell : ∀ n ≥ N, 3 * getP Lp wP (k n / 3) + k n % 3 = c n := by
    intro n hn
    rw [hk_div, hk_mod, (hidx n hn).2]
    omega
  have hV : ∀ n ≥ N, vertexAt q wd nP Lp wP R wR E wE C wC Lc wLc nC (k n) (c n) = true := by
    intro n hn
    have := hvert (k n) (hk_lt n hn)
    rwa [hk_cell n hn] at this
  -- same cell, same candidate index
  have hk_eq : ∀ n ≥ N, ∀ n' ≥ N, c n = c n' → k n = k n' := by
    intro n hn n' hn' hc
    have hi : idx n = idx n' := inj_of_adj hadj _ _ (hidx n hn).1 (hidx n' hn').1
      (by rw [(hidx n hn).2, (hidx n' hn').2, hc])
    show 3 * idx n + c n % 3 = 3 * idx n' + c n' % 3
    rw [hi, hc]
  -- a certified edge along the walk points at the next candidate index
  have hedge : ∀ n ≥ N, ∀ u j, edgeOK q wd nP Lp wP R wR (getP R wR (k n)) u j = true →
      c (n + 1) = u → j = k (n + 1) ∧ getP R wR (k (n + 1)) ≤ getP R wR (k n) := by
    intro n hn u j he hu
    subst hu
    obtain ⟨hj, hLp, hmod, hR⟩ := edge_succ hadj he (havoid (n + 1) (by omega))
      (hmem (n + 1) (by omega))
    have hi : j / 3 = idx (n + 1) := inj_of_adj hadj _ _ (by omega) (hidx (n + 1) (by omega)).1
      (by rw [hLp, (hidx (n + 1) (by omega)).2])
    have hjk : j = k (n + 1) := by
      show j = 3 * idx (n + 1) + c (n + 1) % 3
      omega
    exact ⟨hjk, hjk ▸ hR⟩
  -- unpack `vertexAt` along the walk
  have hparts : ∀ n ≥ N,
      edgeOK q wd nP Lp wP R wR (getP R wR (k n)) (2 * c n % q) (getP E wE (2 * k n)) = true ∧
      edgeOK q wd nP Lp wP R wR (getP R wR (k n)) ((2 * c n + 1) % q)
        (getP E wE (2 * k n + 1)) = true ∧
      (getP R wR (k n) % 2 = 0 →
        (sameRk wd nP R wR (getP R wR (k n)) (2 * c n % q) (getP E wE (2 * k n)) &&
          sameRk wd nP R wR (getP R wR (k n)) ((2 * c n + 1) % q)
            (getP E wE (2 * k n + 1))) = false) ∧
      (getP R wR (k n) % 2 ≠ 0 →
        getP C wC (k n) < nC ∧ getP Lc wLc (getP C wC (k n)) = c n) := by
    intro n hn
    have h := hV n hn
    simp only [vertexAt, Bool.or_eq_true, beq_iff_eq, havoid n hn, false_or,
      Bool.and_eq_true] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hev => ?_, fun hod => ?_⟩
    · rw [if_pos hev] at h2
      simpa only [Bool.not_eq_true'] using h2
    · rw [if_neg hod] at h2
      simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using h2
  -- the rank along the walk is nonincreasing
  let ρ : ℕ → ℕ := fun n => getP R wR (k n)
  have hρ : ∀ n ≥ N, ρ (n + 1) ≤ ρ n := by
    intro n hn
    obtain ⟨h0, h1, -, -⟩ := hparts n hn
    rcases hstep n hn with hs | hs
    · exact (hedge n hn _ _ h0 hs).2
    · exact (hedge n hn _ _ h1 hs).2
  -- hence eventually constant, at its minimum value `m`
  have hex : ∃ r, ∃ n, N ≤ n ∧ ρ n = r := ⟨_, N, le_refl _, rfl⟩
  obtain ⟨n₀, hn₀, hρn₀⟩ := Nat.find_spec hex
  have hmin : ∀ n ≥ N, Nat.find hex ≤ ρ n := fun n hn => Nat.find_min' hex ⟨n, hn, rfl⟩
  have hanti : ∀ d, ρ (n₀ + d) ≤ ρ n₀ := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans (hρ (n₀ + d) (by omega)) ih
  have hconst : ∀ n ≥ n₀, ρ n = Nat.find hex := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := hanti d
    have := hmin (n₀ + d) (by omega)
    omega
  by_cases hm : Nat.find hex % 2 = 0
  · -- even constant rank: deterministic
    right
    refine ⟨n₀, ?_⟩
    have hcross : ∀ a ≥ n₀, ∀ b ≥ n₀, c a = c b → c (a + 1) = 2 * c a % q →
        c (b + 1) = (2 * c b + 1) % q → False := by
      intro a ha b hb hc ha1 hb1
      have hkab := hk_eq a (by omega) b (by omega) hc
      obtain ⟨h0, -, hev, -⟩ := hparts a (by omega)
      obtain ⟨-, h1, -, -⟩ := hparts b (by omega)
      have e0 := (hedge a (by omega) _ _ h0 ha1).1
      have e1 := (hedge b (by omega) _ _ h1 hb1).1
      have hρa : ρ a % 2 = 0 := by rw [hconst a ha]; exact hm
      have h := hev hρa
      have hs0 : sameRk wd nP R wR (getP R wR (k a)) (2 * c a % q) (getP E wE (2 * k a)) =
          true := by
        simp only [sameRk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← ha1]; exact havoid (a + 1) (by omega)
        · rw [e0]; exact hk_lt (a + 1) (by omega)
        · rw [e0]
          have h1' := hconst (a + 1) (by omega)
          have h2' := hconst a ha
          exact h1'.trans h2'.symm
      have hs1 : sameRk wd nP R wR (getP R wR (k a)) ((2 * c a + 1) % q)
          (getP E wE (2 * k a + 1)) = true := by
        simp only [sameRk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hc, ← hb1]; exact havoid (b + 1) (by omega)
        · rw [hkab, e1]; exact hk_lt (b + 1) (by omega)
        · rw [hkab, e1]
          have h1' := hconst (b + 1) (by omega)
          have h2' := hconst b hb
          exact h1'.trans h2'.symm
      rw [hs0, hs1] at h
      exact Bool.noConfusion h
    intro n hn n' hn' hc
    by_contra hne
    rcases hstep n (by omega) with h1 | h1 <;> rcases hstep n' (by omega) with h2 | h2
    · exact hne (by rw [h1, h2, hc])
    · exact hcross n hn n' hn' hc h1 h2
    · exact hcross n' hn' n hn hc.symm h2 h1
    · exact hne (by rw [h1, h2, hc])
  · -- odd constant rank: retained
    left
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨-, -, -, hod⟩ := hparts n (by omega)
    have hρn : ρ n % 2 ≠ 0 := by rw [hconst n hn]; exact hm
    obtain ⟨hlt, heq⟩ := hod hρn
    exact ⟨_, hlt, heq⟩

/-- A sequence of values below `q` that is eventually deterministic (two late times at the same
value have the same successor) is eventually periodic. -/
theorem eventually_periodic_of_det {c : ℕ → ℕ} {q N : ℕ} (hlt : ∀ n ≥ N, c n < q)
    (hdet : ∀ n ≥ N, ∀ n' ≥ N, c n = c n' → c (n + 1) = c (n' + 1)) :
    ∃ a p, 0 < p ∧ ∀ n ≥ a, c (n + p) = c n := by
  have hcard : (Finset.range q).card < (Finset.range (q + 1)).card := by simp
  obtain ⟨x, hx, y, hy, hxy, hc⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := fun d => c (N + d))
      (fun d _ => by simpa using hlt (N + d) (by omega))
  have key : ∀ x y, x < y → c (N + x) = c (N + y) →
      ∃ a p, 0 < p ∧ ∀ n ≥ a, c (n + p) = c n := by
    intro x y hxy hc
    refine ⟨N + x, y - x, by omega, fun n hn => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero =>
      have : N + x + 0 + (y - x) = N + y := by omega
      rw [this, ← hc, Nat.add_zero]
    | succ d ih =>
      have h := hdet (N + x + d + (y - x)) (by omega) (N + x + d) (by omega) (ih (by omega))
      have : N + x + (d + 1) + (y - x) = N + x + d + (y - x) + 1 := by omega
      rw [this, h]; rfl
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · exact key x y h hc
  · exact key y x h hc.symm

end NormalNumbers.SqrtTwoRoutes.PowThreeCert
