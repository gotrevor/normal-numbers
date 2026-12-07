/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlockReal
import NormalNumbers.SqrtTwoRoutes.FurstenbergWord
import NormalNumbers.SqrtTwoRoutes.SmallTripleFloors

/-!
# One multiplier of the trio `√2, 3√2, 5√2` has `k + 2` distinct `k`-factors in `[N, 4N + 65)` 🪜

The question: longer words for `{1, 3, 5}`.
Keep the exact original trio and window: `E = 4N + 65`, and
`p_k(y) = #{distinct length-k factors of y with START in [N, E)}` (`pc y N E k`; a factor may end
after `E`).  `sqrtTwo_covers_four_explicit_unconditional` gives a winner `m ∈ {1, 3, 5}` with
`p_2 = 4`.

* Finite-window Morse-Hedlund step (any real `y`): `pc_mono` (`p_j ≤ p_(j+1)`, prefixes);
  `plateau_exists` (`p_2 ≥ 4` and `p_k ≤ k + 1` give `2 ≤ j < k` with `p_j = p_(j+1)`);
  `ext_unique` (on a plateau every `j`-factor at a start in `[N, E)` has one right extension);
  `propagate`, `repeat_start` (two equal `j`-states among the first `p_j + 1` starts, `a < b`);
  **`periodic_of_plateau`**: the digits are `(b - a)`-periodic on `[a, E)`.
* `cap` (`m < 8`): a `p`-periodic stretch `[a, E)` of `m√2` has `E < 2(a + p) + 5`
  (`WindowedBlock.periodicOn_approx` and `FurstenbergWord.sqrtTwo_error_lower` at
  `H = (2^p - 1) m`; the constant loses `⌈log₂ m⌉ ≤ 3` against `√2` itself).
* **`ladder`**: for every `m ∈ (0, 8)` with `p_2 = 4` on `[N, 4N + 65)`, `p_k ≥ k + 2` for all
  `2 ≤ k ≤ N + 29`.
* **`trio_ladder`**: for every `N`, ONE `m ∈ {1, 3, 5}` (the covering winner) has `p_k ≥ k + 2`
  for all `2 ≤ k ≤ N + 29` at the same starts `[N, 4N + 65)`; `trio_three_four_five`: the same
  `m` shows `5` of the `8` triples, `6` of the `16` four-bit words and `7` of the `32` five-bit
  words there.
* Control **`six_triples_control`**: from `SmallTripleFloors.six_floor`, an irrational `x` and
  `N₀` with at most `5` distinct triples starting in `[N, E)` in each of `x, 3x, 5x`, for every
  `N ≥ N₀` and every `E`.  So `5` triples cannot be improved to `6` by any argument valid for
  every irrational with this trio.

**Weight.**  A quantitative ladder for one fixed member of the original trio in one fixed window;
it does not show that any particular word occurs, and `k + 2` is far below the full count `2^k`
(numerically `√2` multiples show all `2^k` words for small `k`).  The combinatorial step is the
classical Morse-Hedlund argument restricted to a window, the arithmetic is the quadratic norm of
`√2`; no novelty is claimed.  The winner `m` depends on `N` and is not identified.  The
extremal word `0^A 11 0^B` (`experiments/trio_complexity_check.py`) has `p_2 = 4` and
`p_k = k + 2` exactly, so the combinatorial step alone gives no more than `k + 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrioComplexity

open NormalNumbers TriplePin WindowedBlock
open scoped Classical

/-! ## Factors at a common start set -/

/-- The length-`j` factor of `y` starting at `i`. -/
noncomputable def factor (y : ℝ) (i j : ℕ) : List ℕ := (List.range j).map fun r => dg y (i + r)

/-- Distinct length-`j` factors with start in `[N, E)`. -/
noncomputable def facs (y : ℝ) (N E j : ℕ) : Finset (List ℕ) :=
  (Finset.Ico N E).image fun i => factor y i j

/-- `p_j`: their number. -/
noncomputable def pc (y : ℝ) (N E j : ℕ) : ℕ := (facs y N E j).card

lemma factor_succ (y : ℝ) (i j : ℕ) : factor y i (j + 1) = factor y i j ++ [dg y (i + j)] := by
  simp [factor, List.range_succ]

lemma length_factor (y : ℝ) (i j : ℕ) : (factor y i j).length = j := by simp [factor]

lemma take_factor (y : ℝ) (i j : ℕ) : (factor y i (j + 1)).take j = factor y i j := by
  rw [factor_succ, List.take_append_of_le_length (by rw [length_factor]),
    List.take_of_length_le (by rw [length_factor])]

lemma facs_eq_image (y : ℝ) (N E j : ℕ) :
    facs y N E j = (facs y N E (j + 1)).image (List.take j) := by
  unfold facs
  rw [Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp [take_factor]

lemma pc_mono (y : ℝ) (N E j : ℕ) : pc y N E j ≤ pc y N E (j + 1) := by
  unfold pc; rw [facs_eq_image]; exact Finset.card_image_le

lemma pc_mono_le (y : ℝ) (N E : ℕ) {j k : ℕ} (h : j ≤ k) : pc y N E j ≤ pc y N E k :=
  monotone_nat_of_le_succ (pc_mono y N E) h

lemma factor_eq_iff (y : ℝ) (i i' j : ℕ) :
    factor y i j = factor y i' j ↔ ∀ r < j, dg y (i + r) = dg y (i' + r) := by
  unfold factor
  rw [List.map_inj_left]
  simp

lemma mem_facs {y : ℝ} {N E i : ℕ} (j : ℕ) (h1 : N ≤ i) (h2 : i < E) : factor y i j ∈ facs y N E j :=
  Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨h1, h2⟩, rfl⟩

/-! ## The plateau step -/

/-- `p_2 ≥ 4` and `p_k ≤ k + 1` force a plateau `p_j = p_(j+1)` with `2 ≤ j < k`. -/
theorem plateau_exists (f : ℕ → ℕ) (mono : ∀ j, f j ≤ f (j + 1)) (h2 : 4 ≤ f 2) {k : ℕ}
    (hk2 : 2 ≤ k) (hk : f k ≤ k + 1) : ∃ j, 2 ≤ j ∧ j < k ∧ f j = f (j + 1) := by
  by_contra hno
  push Not at hno
  have grow : ∀ n, 2 ≤ n → n ≤ k → f 2 + (n - 2) ≤ f n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      intro hnk
      have h1 := ih (by omega)
      have h2 := mono n
      have h3 := hno n hn (by omega)
      omega
  have := grow k hk2 le_rfl
  omega

/-- On a plateau every `j`-factor at a start in `[N, E)` has exactly one right extension. -/
theorem ext_unique {y : ℝ} {N E j : ℕ} (hpl : pc y N E j = pc y N E (j + 1)) {i i' : ℕ}
    (hi1 : N ≤ i) (hi2 : i < E) (hi1' : N ≤ i') (hi2' : i' < E)
    (h : factor y i j = factor y i' j) : dg y (i + j) = dg y (i' + j) := by
  have hinj : Set.InjOn (List.take j) (facs y N E (j + 1) : Set (List ℕ)) := by
    rw [← Finset.card_image_iff, ← facs_eq_image]; exact hpl
  have he := hinj (Finset.mem_coe.2 (mem_facs (j + 1) hi1 hi2))
    (Finset.mem_coe.2 (mem_facs (j + 1) hi1' hi2')) (by rw [take_factor, take_factor]; exact h)
  rw [factor_succ, factor_succ] at he
  have := List.append_inj_right' he rfl
  simpa using this

/-- Equal states at `a < b` stay equal up to the last allowed start. -/
theorem propagate {y : ℝ} {N E j : ℕ} (hpl : pc y N E j = pc y N E (j + 1))
    {a b : ℕ} (hNa : N ≤ a) (hab : a < b) (h : factor y a j = factor y b j) :
    ∀ t, b + t < E → factor y (a + t) j = factor y (b + t) j := by
  intro t
  induction t with
  | zero => intro _; simpa using h
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have he := ext_unique hpl (i := a + t) (i' := b + t) (by omega) (by omega) (by omega)
      (by omega) ih'
    rw [factor_eq_iff] at ih' ⊢
    intro r hr
    rcases lt_or_ge (r + 1) j with hr1 | hr1
    · have := ih' (r + 1) hr1
      rw [show a + (t + 1) + r = a + t + (r + 1) by ring,
        show b + (t + 1) + r = b + t + (r + 1) by ring]
      exact this
    · have hrj : r + 1 = j := by omega
      rw [show a + (t + 1) + r = a + t + j by omega, show b + (t + 1) + r = b + t + j by omega]
      exact he

/-- **Plateau ⇒ periodic tail**: on a plateau, equal `j`-states at `a < b < E` make the digits
`(b - a)`-periodic on `[a, E)`. -/
theorem periodic_of_plateau {y : ℝ} {N E j : ℕ} (hj : 1 ≤ j)
    (hpl : pc y N E j = pc y N E (j + 1)) {a b : ℕ} (hNa : N ≤ a) (hab : a < b)
    (h : factor y a j = factor y b j) : PeriodicOn y (b - a) a E := by
  intro i hi hiE
  have := propagate hpl hNa hab h (i - a) (by omega)
  rw [factor_eq_iff] at this
  have h0 := this 0 hj
  rw [show a + (i - a) + 0 = i by omega, show b + (i - a) + 0 = i + (b - a) by omega] at h0
  exact h0.symm

/-- Two equal `j`-states among the first `p_j + 1` starts. -/
theorem repeat_start {y : ℝ} {N E j : ℕ} (hpE : N + pc y N E j < E) :
    ∃ a b, N ≤ a ∧ a < b ∧ b ≤ N + pc y N E j ∧ factor y a j = factor y b j := by
  have hc : (facs y N E j).card < (Finset.Ico N (N + pc y N E j + 1)).card := by
    rw [Nat.card_Ico, pc]; omega
  obtain ⟨u, hu, v, hv, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun i => factor y i j) (by
      intro i hi
      rw [Finset.mem_coe, Finset.mem_Ico] at hi
      exact Finset.mem_coe.2 (mem_facs j hi.1 (by omega)))
  rw [Finset.mem_Ico] at hu hv
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨u, v, hu.1, h, by omega, heq⟩
  · exact ⟨v, u, hv.1, h, by omega, heq.symm⟩

/-! ## The arithmetic cap for `m √2` -/

/-- **A `p`-periodic stretch `[a, E)` of `m √2` (`0 < m < 8`) has `E < 2(a + p) + 5`.** -/
theorem cap {m p a E : ℕ} (hm : 0 < m) (hm8 : m < 8) (hp : 1 ≤ p) (hlen : a + p ≤ E)
    (hper : PeriodicOn ((m : ℝ) * Real.sqrt 2) p a E) : E < 2 * (a + p) + 5 := by
  obtain ⟨P, hP⟩ := periodicOn_approx hlen hper
  set H : ℕ := (2 ^ p - 1) * m with hHdef
  have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h2p2 : 2 ≤ 2 ^ p :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have hH : 0 < H := Nat.mul_pos (by omega) hm
  have hHR : (H : ℝ) = ((2 : ℝ) ^ p - 1) * m := by
    rw [hHdef, Nat.cast_mul, Nat.cast_sub h2p]; push_cast; ring
  have low := FurstenbergWord.sqrtTwo_error_lower (H := H) (N := a) hH
  set Q : ℝ := (2 : ℝ) ^ a with hQ
  have hQ0 : 0 < Q := by positivity
  have hround := round_le ((H : ℝ) * 2 ^ a * Real.sqrt 2) P
  set D : ℝ := ((2 : ℝ) ^ p - 1) * ((m : ℝ) * Real.sqrt 2) - P / 2 ^ a with hD
  have hsplit : (H : ℝ) * 2 ^ a * Real.sqrt 2 - P = Q * D := by
    rw [hHR, hD, hQ]; field_simp
  rw [hsplit, abs_mul, abs_of_pos hQ0] at hround
  have hlt : 1 / (4 * (H : ℝ) * Q) < Q / 2 ^ (E - p) := by
    calc 1 / (4 * (H : ℝ) * Q) ≤ Q * |D| := low.trans hround
      _ < Q * (1 / 2 ^ (E - p)) := mul_lt_mul_of_pos_left hP hQ0
      _ = Q / 2 ^ (E - p) := by ring
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
  have hR : (2 : ℝ) ^ (E - p) < 4 * H * (2 ^ a * 2 ^ a) := by rw [hQ] at hlt; nlinarith
  have hN : 2 ^ (E - p) < 4 * H * (2 ^ a * 2 ^ a) := by exact_mod_cast hR
  have hH8 : H < 8 * 2 ^ p := by
    have : H ≤ (2 ^ p - 1) * 7 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hbig : 4 * H * (2 ^ a * 2 ^ a) < 2 ^ (2 * a + p + 5) := by
    have e : 2 ^ (2 * a + p + 5) = 4 * (8 * 2 ^ p) * (2 ^ a * 2 ^ a) := by ring
    rw [e]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (hN.trans hbig)
  omega

/-! ## The ladder -/

/-- **The ladder for one multiplier**: if `0 < m < 8` and `m √2` shows all four 2-bit words with
starts in `[N, 4N + 65)`, then `p_k ≥ k + 2` there for every `2 ≤ k ≤ N + 29`. -/
theorem ladder {m N : ℕ} (hm : 0 < m) (hm8 : m < 8)
    (h4 : 4 ≤ pc ((m : ℝ) * Real.sqrt 2) N (4 * N + 65) 2) {k : ℕ} (hk2 : 2 ≤ k)
    (hk : k ≤ N + 29) : k + 2 ≤ pc ((m : ℝ) * Real.sqrt 2) N (4 * N + 65) k := by
  set y := (m : ℝ) * Real.sqrt 2
  set E := 4 * N + 65 with hE
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj2, hjk, hpl⟩ := plateau_exists (pc y N E) (pc_mono y N E) h4 hk2 (by omega)
  have hjle : pc y N E j ≤ k + 1 := (pc_mono_le y N E hjk.le).trans (by omega)
  obtain ⟨a, b, hNa, hab, hbN, hfab⟩ := repeat_start (y := y) (N := N) (E := E) (j := j) (by omega)
  have hper := periodic_of_plateau (by omega) hpl hNa hab hfab
  have hc := cap hm hm8 (p := b - a) (a := a) (E := E) (by omega) (by omega) hper
  omega

/-- The four 2-bit words give `p_2 ≥ 4`. -/
theorem four_of_covers {y : ℝ} {N L : ℕ}
    (h : ∀ d < 2, ∀ e < 2, ∃ i, N ≤ i ∧ i < N + L ∧ OccursAt 2 y [d, e] i) :
    4 ≤ pc y N (N + L) 2 := by
  have hsub : ({[0, 0], [0, 1], [1, 0], [1, 1]} : Finset (List ℕ)) ⊆ facs y N (N + L) 2 := by
    intro w hw
    have key : ∀ d < 2, ∀ e < 2, [d, e] ∈ facs y N (N + L) 2 := by
      intro d hd e he
      obtain ⟨i, hi1, hi2, hocc⟩ := h d hd e he
      have h0 := hocc 0 (by simp)
      have h1 := hocc 1 (by simp)
      have hf : factor y i 2 = [d, e] := by
        simp only [factor, List.range_succ, List.range_zero, List.nil_append,
          List.map_cons, List.map_nil, List.cons_append]
        simp only [add_zero] at h0
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1
        exact congrArg₂ (fun u v => [u, v]) h0 h1
      rw [← hf]; exact mem_facs 2 hi1 hi2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact key _ (by norm_num) _ (by norm_num)
  have := Finset.card_le_card hsub
  rw [pc]
  exact le_trans (by decide) this

/-- **The same-three, same-window ladder**: for every `N`, one `m ∈ {1, 3, 5}` has
`p_k ≥ k + 2` distinct `k`-factors of `m √2` with starts in `[N, 4N + 65)`, for every
`2 ≤ k ≤ N + 29`. -/
theorem trio_ladder (N : ℕ) : ∃ m ∈ ({1, 3, 5} : Finset ℕ), ∀ k, 2 ≤ k → k ≤ N + 29 →
    k + 2 ≤ pc ((m : ℝ) * Real.sqrt 2) N (4 * N + 65) k := by
  obtain ⟨m, hm, hcov⟩ := sqrtTwo_covers_four_explicit_unconditional N
  have hm' : 0 < m ∧ m < 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have h4 := four_of_covers (L := 3 * N + 65) hcov
  rw [show N + (3 * N + 65) = 4 * N + 65 by ring] at h4
  exact ⟨m, hm, fun k hk2 hk => ladder hm'.1 hm'.2 h4 hk2 hk⟩

/-- **5 of 8 triples, 6 of 16 four-bit words, 7 of 32 five-bit words**, all in the same member
of the trio, with starts in `[N, 4N + 65)`, for every `N`. -/
theorem trio_three_four_five (N : ℕ) : ∃ m ∈ ({1, 3, 5} : Finset ℕ),
    5 ≤ pc ((m : ℝ) * Real.sqrt 2) N (4 * N + 65) 3 ∧
    6 ≤ pc ((m : ℝ) * Real.sqrt 2) N (4 * N + 65) 4 ∧
    7 ≤ pc ((m : ℝ) * Real.sqrt 2) N (4 * N + 65) 5 := by
  obtain ⟨m, hm, h⟩ := trio_ladder N
  exact ⟨m, hm, h 3 (by norm_num) (by omega), h 4 (by norm_num) (by omega),
    h 5 (by norm_num) (by omega)⟩

/-! ## Control: five triples is the generic limit for this trio -/

lemma factor_three_mem (y : ℝ) (i : ℕ) : factor y i 3 ∈ TripleCountFive.triples := by
  have h0 := dg_le y i
  have h1 := dg_le y (i + 1)
  have h2 := dg_le y (i + 2)
  have hf : factor y i 3 = [dg y i, dg y (i + 1), dg y (i + 2)] := by
    simp [factor, List.range_succ]
  rw [hf]
  unfold TripleCountFive.triples
  interval_cases (dg y i) <;> interval_cases (dg y (i + 1)) <;> interval_cases (dg y (i + 2)) <;>
    decide

lemma occurs_factor (y : ℝ) (i j : ℕ) : OccursAt 2 y (factor y i j) i := by
  intro r hr
  simp only [factor, List.getElem_map, List.getElem_range]
  rfl

/-- Late windows see only recurrent triples. -/
theorem late_subset (y : ℝ) :
    ∃ M, ∀ N ≥ M, ∀ E, facs y N E 3 ⊆ TripleCountFive.recTriples y := by
  have hw : ∀ w ∈ TripleCountFive.triples, ∃ M : ℕ, ∀ n ≥ M, OccursAt 2 y w n →
      w ∈ TripleCountFive.recTriples y := by
    intro w hw
    by_cases hr : TripleCountFive.Recurs y w
    · exact ⟨0, fun _ _ _ => TripleCountFive.mem_recTriples.2 ⟨hw, hr⟩⟩
    · unfold TripleCountFive.Recurs at hr
      push Not at hr
      obtain ⟨M, hM⟩ := hr
      exact ⟨M, fun n hn hocc => absurd hocc (hM n hn)⟩
  choose! Mf hMf using hw
  refine ⟨TripleCountFive.triples.sup Mf, fun N hN E w hwf => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hwf
  rw [Finset.mem_Ico] at hi
  have hmem := factor_three_mem y i
  exact hMf _ hmem i ((Finset.le_sup hmem).trans (hN.trans hi.1)) (occurs_factor y i 3)

/-- **Control**: an irrational `x` and `N₀` such that each of `x, 3x, 5x` has at most five
distinct triples starting in `[N, E)`, for every `N ≥ N₀` and every `E`
(`SmallTripleFloors.six_floor`). -/
theorem six_triples_control : ∃ x : ℝ, Irrational x ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ E : ℕ,
    ∀ m ∈ ({1, 3, 5} : Finset ℕ), pc ((m : ℝ) * x) N E 3 ≤ 5 := by
  obtain ⟨x, hx, hfl⟩ := SmallTripleFloors.six_floor
  obtain ⟨M1, h1⟩ := late_subset ((1 : ℕ) * x)
  obtain ⟨M3, h3⟩ := late_subset ((3 : ℕ) * x)
  obtain ⟨M5, h5⟩ := late_subset ((5 : ℕ) * x)
  refine ⟨x, hx, M1 + M3 + M5, fun N hN E m hm => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Finset.card_le_card (h1 N (by omega) E)).trans (hfl 1 (by decide))
  · exact (Finset.card_le_card (h3 N (by omega) E)).trans (hfl 3 (by decide))
  · exact (Finset.card_le_card (h5 N (by omega) E)).trans (hfl 5 (by decide))

end NormalNumbers.SqrtTwoRoutes.TrioComplexity
