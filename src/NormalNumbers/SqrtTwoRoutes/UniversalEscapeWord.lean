/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrioMaximalComponents

/-!
# One 8-bit word in `x` alone forces the full recurrent trio

An occurrence of a binary word `w` at `n` pins `fract(2^n x)` to the dyadic interval of `w`, so
it pins `cell x n` between `lo` and `hi` (`cell_pinned`); the suffix `w.drop j` occurs at `n + j`
(`occurs_drop`), pinning `cell x (n + j)` too.

* `esc_all` (kernel): for each of the 42 maximal sets, some suffix of `W = 00010111` pins a cell
  range disjoint from the set.
* **`universal_word`** (direct): for EVERY real `x`, if `W = 00010111` occurs in
  `x` at arbitrarily late positions, then all 8 triples recur in `x` itself (`triples_of_W`):
  six sit inside `W`, `100` is the last `1` before a later `000` (`last_before`), `110` is the
  end of the `111` run before a later `0` (`end_before`).  So `FullRecurrent x`
  (`full_iff_member`).  `universal_word'`: the same for the reflection `W' = 11101000`.
* `universal_word_masks`, `universal_word_masks'`: the same conclusion through the 42 sets
  (`TrioMaximalComponents.full_iff`, pinned cells).  These are the only 8-bit words
  passing the pinned-cell test (Python, `experiments/trio_components/universal_word.py`; a
  path-language enumeration agrees), and `pinned_no_seven` (kernel) says no 7-bit word
  passes it.
* **`no_short_real`** (the lower bound, every real `x`): for every
  `L ≤ 7` and every `L`-bit word `bits u L` there is a real `x` in which the word recurs and
  `FullRecurrent x` fails.  Witness `x = a / 255`, `a = 2u + bit` with odd popcount: its cells
  have period 8 (`cell_rat`, `2^8 ≡ 1 mod 255`), the word sits at every `8k` (`ctl_recurs`), and
  some key is allowed at all 8 phases (`ctl_not_full`); `ctl_ok`, `ctl_cover` (kernel) check the
  128 cases (16 rotation classes).  Shorter words are prefixes (`prefix_ok`).  The witnesses are
  rational: nothing is claimed for an irrational-only premise.
* **`full_iff_member`**: `FullRecurrent x` iff all 8 triples recur in one fixed member of
  `x, 3x, 5x` (`Rec3 y t` is `TripleCountFive.Recurs y (word3 t)` unfolded).  Finite quantifier
  negation; with `full_iff` it equates "one member has all triples" with the 42 escapes.

**Weight.**  A one-stream, one-word sufficient condition for the trio claim, sufficiency only.
Recurrence of a fixed 8-bit word in binary `√2` is itself open, so this calibrates the trio
claim against single-word recurrence; it proves nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.UniversalEscapeWord

open NormalNumbers TriplePin DepthOneKeys TrioMaximalComponents

/-- The universal escape word `00010111`. -/
def W : List ℕ := [0, 0, 0, 1, 0, 1, 1, 1]

/-- Least cell meeting the dyadic interval of value `v`, length `L`. -/
def lo (v L : ℕ) : ℕ := 120 * v / 2 ^ L

/-- Greatest cell meeting it. -/
def hi (v L : ℕ) : ℕ := (120 * (v + 1) - 1) / 2 ^ L

theorem cell_pinned {x : ℝ} {w : List ℕ} (hw : ∀ d ∈ w, d < 2) {n : ℕ}
    (h : OccursAt 2 x w n) :
    lo (blockNatVal 2 w) w.length ≤ cell x n ∧ cell x n ≤ hi (blockNatVal 2 w) w.length := by
  rw [occursAt_iff_orbit_mem 2 le_rfl x w hw n] at h
  obtain ⟨a1, a2, -⟩ := cell_bounds x n
  set V := blockNatVal 2 w
  set L := w.length
  have hP : (0 : ℝ) < 2 ^ L := by positivity
  have horb : orbit 2 x n = Int.fract (2 ^ n * x) := by
    unfold orbit; rw [mul_comm]; norm_num
  rw [horb] at h
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  rw [div_le_iff₀ hP] at h1
  rw [lt_div_iff₀ hP] at h2
  constructor
  · unfold lo
    have : (120 * V : ℝ) < (cell x n + 1) * 2 ^ L := by nlinarith
    have hlt : 120 * V < (cell x n + 1) * 2 ^ L := by exact_mod_cast this
    have := (Nat.div_lt_iff_lt_mul (by positivity)).2 hlt
    omega
  · unfold hi
    have : (cell x n : ℝ) * 2 ^ L < 120 * (V + 1) := by nlinarith
    have hlt : cell x n * 2 ^ L < 120 * (V + 1) := by exact_mod_cast this
    exact (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)

theorem occurs_drop {x : ℝ} {w : List ℕ} {n : ℕ} (h : OccursAt 2 x w n) (j : ℕ) :
    OccursAt 2 x (w.drop j) (n + j) := by
  intro i hi
  have hi' : j + i < w.length := by rw [List.length_drop] at hi; omega
  rw [List.getElem_drop, add_assoc]
  exact h (j + i) hi'

/-- Some suffix of `w` pins a cell range disjoint from `C`. -/
def escOK (w : List ℕ) (C : ℕ) : Bool :=
  (List.range w.length).any fun j =>
    (List.range 120).all fun c =>
      !(decide (lo (blockNatVal 2 (w.drop j)) (w.drop j).length ≤ c ∧
          c ≤ hi (blockNatVal 2 (w.drop j)) (w.drop j).length)) || !C.testBit c

theorem esc_all : maxima.all (fun p => escOK W p.2) = true := by decide +kernel

/-- The `L`-bit word of `v`, most significant bit first. -/
def bits (v L : ℕ) : List ℕ := (List.range L).map fun i => v / 2 ^ (L - 1 - i) % 2

/-- **Teeth**: no 7-bit word passes the pinned-cell test. -/
theorem pinned_no_seven :
    (List.range 128).all (fun v => !maxima.all fun p => escOK (bits v 7) p.2) = true := by
  decide +kernel

/-- **A word passing the pinned-cell test forces the full trio.** -/
theorem universal_of {x : ℝ} {w : List ℕ} (hw : ∀ d ∈ w, d < 2)
    (hc : maxima.all (fun p => escOK w p.2) = true)
    (h : ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x w n) : FullRecurrent x := by
  refine (full_iff x).2 fun p hp N => ?_
  obtain ⟨n, hn, hW⟩ := h N
  obtain ⟨j, hj, hall⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc p hp)
  have hdig : ∀ d ∈ w.drop j, d < 2 := fun d hd => hw d (List.mem_of_mem_drop hd)
  have hpin := cell_pinned hdig (occurs_drop hW j)
  refine ⟨n + j, by omega, ?_⟩
  have := List.all_eq_true.1 hall (cell x (n + j)) (List.mem_range.2 (cell_bounds x _).2.2)
  rw [Bool.or_eq_true] at this
  rcases this with h1 | h1
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact absurd hpin h1
  · simpa using h1

/-- `00010111` recurring forces the full trio, via the 42 sets. -/
theorem universal_word_masks {x : ℝ} (h : ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x W n) : FullRecurrent x :=
  universal_of (by simp [W]) esc_all h

/-- The reflection `11101000`. -/
def W' : List ℕ := [1, 1, 1, 0, 1, 0, 0, 0]

theorem esc_all' : maxima.all (fun p => escOK W' p.2) = true := by decide +kernel

/-- `11101000`, via the 42 sets. -/
theorem universal_word_masks' {x : ℝ} (h : ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x W' n) : FullRecurrent x :=
  universal_of (by simp [W']) esc_all' h

/-! ## The lower bound: rational witnesses `a / 255` -/

/-- The cell of `a / 255` at phase `i`. -/
def cellTab (a i : ℕ) : ℕ := 120 * (2 ^ i * a % 255) / 255

theorem cell_rat (a n : ℕ) : cell ((a : ℝ) / 255) n = cellTab a (n % 8) := by
  unfold cell cellTab
  have h1 : (2 : ℝ) ^ n * ((a : ℝ) / 255) = ((2 ^ n * a : ℕ) : ℝ) / ((255 : ℕ) : ℝ) := by
    push_cast; ring
  have h8 : 2 ^ (8 * (n / 8)) % 255 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have hmod : 2 ^ n * a % 255 = 2 ^ (n % 8) * a % 255 := by
    calc 2 ^ n * a % 255 = 2 ^ (8 * (n / 8)) * (2 ^ (n % 8) * a) % 255 := by
          rw [← mul_assoc, ← pow_add, Nat.div_add_mod]
      _ = 2 ^ (n % 8) * a % 255 := by rw [Nat.mul_mod, h8, one_mul, Nat.mod_mod]
  rw [h1, Int.fract_div_natCast_eq_div_natCast_mod, hmod,
    show (120 : ℝ) * (((2 ^ (n % 8) * a % 255 : ℕ) : ℝ) / ((255 : ℕ) : ℝ)) =
      ((120 * (2 ^ (n % 8) * a % 255) : ℕ) : ℝ) / ((255 : ℕ) : ℝ) by push_cast; ring,
    Nat.floor_div_eq_div]

/-- A key allowed at all 8 phases is never hit by `a / 255`. -/
theorem ctl_not_full {a : ℕ} {w : ℕ × ℕ × ℕ} (hk : Key w)
    (hall : ∀ i < 8, allowed w (cellTab a i) = true) : ¬ FullRecurrent ((a : ℝ) / 255) := by
  intro hf
  obtain ⟨n, -, hhit⟩ := hf w hk 0
  exact not_hit_of_allowed hk (by rw [cell_rat]; exact hall _ (Nat.mod_lt _ (by norm_num))) hhit

/-- The word read at phases `0, …, 6` recurs at every `8k`. -/
theorem ctl_recurs {u a : ℕ} (hd : ∀ j < 7, cellTab a j / 60 = (bits u 7).getD j 0) :
    ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 ((a : ℝ) / 255) (bits u 7) n := by
  intro N
  refine ⟨8 * N, by omega, fun j hj => ?_⟩
  have hj7 : j < 7 := by simpa [bits] using hj
  show dg _ (8 * N + j) = _
  rw [dg_cell, cell_rat, show (8 * N + j) % 8 = j by omega, hd j hj7]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- The 128 witnesses: word `u`, numerator `a`, avoided key. -/
def ctl : List (ℕ × ℕ × (ℕ × ℕ × ℕ)) := [
  (0, 1, (3, 2, 3)),
  (1, 2, (3, 2, 3)),
  (2, 4, (3, 2, 3)),
  (3, 7, (2, 3, 5)),
  (4, 8, (3, 2, 3)),
  (5, 11, (7, 3, 0)),
  (6, 13, (7, 0, 3)),
  (7, 14, (2, 3, 5)),
  (8, 16, (3, 2, 3)),
  (9, 19, (5, 0, 0)),
  (10, 21, (3, 0, 0)),
  (11, 22, (7, 3, 0)),
  (12, 25, (5, 0, 0)),
  (13, 26, (7, 0, 3)),
  (14, 28, (2, 3, 5)),
  (15, 31, (2, 0, 0)),
  (16, 32, (3, 2, 3)),
  (17, 35, (5, 0, 0)),
  (18, 37, (0, 0, 0)),
  (19, 38, (5, 0, 0)),
  (20, 41, (0, 0, 0)),
  (21, 42, (3, 0, 0)),
  (22, 44, (7, 3, 0)),
  (23, 47, (0, 2, 0)),
  (24, 49, (5, 0, 0)),
  (25, 50, (5, 0, 0)),
  (26, 52, (7, 0, 3)),
  (27, 55, (0, 0, 3)),
  (28, 56, (2, 3, 5)),
  (29, 59, (0, 2, 3)),
  (30, 61, (0, 0, 5)),
  (31, 62, (2, 0, 0)),
  (32, 64, (3, 2, 3)),
  (33, 67, (7, 0, 3)),
  (34, 69, (3, 0, 0)),
  (35, 70, (5, 0, 0)),
  (36, 73, (0, 0, 0)),
  (37, 74, (0, 0, 0)),
  (38, 76, (5, 0, 0)),
  (39, 79, (0, 0, 5)),
  (40, 81, (3, 0, 0)),
  (41, 82, (0, 0, 0)),
  (42, 84, (3, 0, 0)),
  (43, 87, (0, 2, 0)),
  (44, 88, (7, 3, 0)),
  (45, 91, (0, 3, 5)),
  (46, 93, (0, 2, 0)),
  (47, 94, (0, 2, 0)),
  (48, 97, (7, 3, 0)),
  (49, 98, (5, 0, 0)),
  (50, 100, (5, 0, 0)),
  (51, 103, (0, 2, 3)),
  (52, 104, (7, 0, 3)),
  (53, 107, (0, 3, 5)),
  (54, 109, (0, 3, 5)),
  (55, 110, (0, 0, 3)),
  (56, 112, (2, 3, 5)),
  (57, 115, (0, 0, 3)),
  (58, 117, (0, 2, 0)),
  (59, 118, (0, 2, 3)),
  (60, 121, (0, 2, 0)),
  (61, 122, (0, 0, 5)),
  (62, 124, (2, 0, 0)),
  (63, 127, (0, 0, 0)),
  (64, 128, (3, 2, 3)),
  (65, 131, (2, 3, 5)),
  (66, 133, (7, 3, 0)),
  (67, 134, (7, 0, 3)),
  (68, 137, (5, 0, 0)),
  (69, 138, (3, 0, 0)),
  (70, 140, (5, 0, 0)),
  (71, 143, (2, 0, 0)),
  (72, 145, (5, 0, 0)),
  (73, 146, (0, 0, 0)),
  (74, 148, (0, 0, 0)),
  (75, 151, (0, 2, 0)),
  (76, 152, (5, 0, 0)),
  (77, 155, (0, 0, 3)),
  (78, 157, (0, 2, 3)),
  (79, 158, (0, 0, 5)),
  (80, 161, (7, 0, 3)),
  (81, 162, (3, 0, 0)),
  (82, 164, (0, 0, 0)),
  (83, 167, (0, 0, 5)),
  (84, 168, (3, 0, 0)),
  (85, 171, (0, 2, 0)),
  (86, 173, (0, 3, 5)),
  (87, 174, (0, 2, 0)),
  (88, 176, (7, 3, 0)),
  (89, 179, (0, 2, 3)),
  (90, 181, (0, 3, 5)),
  (91, 182, (0, 3, 5)),
  (92, 185, (0, 0, 3)),
  (93, 186, (0, 2, 0)),
  (94, 188, (0, 2, 0)),
  (95, 191, (0, 0, 0)),
  (96, 193, (2, 3, 5)),
  (97, 194, (7, 3, 0)),
  (98, 196, (5, 0, 0)),
  (99, 199, (2, 0, 0)),
  (100, 200, (5, 0, 0)),
  (101, 203, (0, 2, 0)),
  (102, 205, (0, 0, 3)),
  (103, 206, (0, 2, 3)),
  (104, 208, (7, 0, 3)),
  (105, 211, (0, 0, 5)),
  (106, 213, (0, 2, 0)),
  (107, 214, (0, 3, 5)),
  (108, 217, (0, 2, 3)),
  (109, 218, (0, 3, 5)),
  (110, 220, (0, 0, 3)),
  (111, 223, (0, 0, 0)),
  (112, 224, (2, 3, 5)),
  (113, 227, (2, 0, 0)),
  (114, 229, (0, 2, 0)),
  (115, 230, (0, 0, 3)),
  (116, 233, (0, 0, 5)),
  (117, 234, (0, 2, 0)),
  (118, 236, (0, 2, 3)),
  (119, 239, (0, 0, 0)),
  (120, 241, (2, 0, 0)),
  (121, 242, (0, 2, 0)),
  (122, 244, (0, 0, 5)),
  (123, 247, (0, 0, 0)),
  (124, 248, (2, 0, 0)),
  (125, 251, (0, 0, 0)),
  (126, 253, (0, 0, 0)),
  (127, 254, (0, 0, 0))]

/-- One witness checks out. -/
def ctlOK (q : ℕ × ℕ × (ℕ × ℕ × ℕ)) : Bool :=
  decide (q.2.2.1 < 8) && decide (q.2.2.2.1 < 8) && decide (q.2.2.2.2 < 8) &&
    (List.range 8).all (fun i => allowed q.2.2 (cellTab q.2.1 i)) &&
    (List.range 7).all (fun j => cellTab q.2.1 j / 60 == (bits q.1 7).getD j 0)

theorem ctl_ok : ctl.all ctlOK = true := by decide +kernel

theorem ctl_cover : (List.range 128).all (fun u => ctl.any (·.1 == u)) = true := by decide +kernel

/-- **No 7-bit word forces the full trio for every real `x`.** -/
theorem no_seven_real (u : ℕ) (hu : u < 128) :
    ∃ x : ℝ, (∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x (bits u 7) n) ∧ ¬ FullRecurrent x := by
  obtain ⟨q, hq, hqu⟩ := List.any_eq_true.1 (List.all_eq_true.1 ctl_cover u (List.mem_range.2 hu))
  have hok := List.all_eq_true.1 ctl_ok q hq
  simp only [ctlOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨h1, h3⟩, h5⟩, hall⟩, hdig⟩ := hok
  have hqu' : q.1 = u := by simpa using hqu
  refine ⟨(q.2.1 : ℝ) / 255, ?_, ctl_not_full ⟨h1, h3, h5⟩ fun i hi => ?_⟩
  · rw [← hqu']
    exact ctl_recurs fun j hj => by
      have := List.all_eq_true.1 hdig j (List.mem_range.2 hj)
      simpa using this
  · exact List.all_eq_true.1 hall i (List.mem_range.2 hi)

theorem prefix_ok : (List.range 8).all (fun L => (List.range (2 ^ L)).all fun u =>
    (bits u L).isPrefixOf (bits (u * 2 ^ (7 - L)) 7)) = true := by decide +kernel

theorem occurs_prefix {x : ℝ} {w w' : List ℕ} (hp : w <+: w') {n : ℕ}
    (h : OccursAt 2 x w' n) : OccursAt 2 x w n := by
  obtain ⟨t, rfl⟩ := hp
  intro j hj
  rw [h j (by simp; omega), List.getElem_append_left hj]

/-- **No word of length at most 7 forces the full trio for every real `x`.** -/
theorem no_short_real (L u : ℕ) (hL : L ≤ 7) (hu : u < 2 ^ L) :
    ∃ x : ℝ, (∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x (bits u L) n) ∧ ¬ FullRecurrent x := by
  have hpre := List.all_eq_true.1 (List.all_eq_true.1 prefix_ok L (List.mem_range.2 (by omega)))
    u (List.mem_range.2 hu)
  have hu7 : u * 2 ^ (7 - L) < 128 := by
    calc u * 2 ^ (7 - L) < 2 ^ L * 2 ^ (7 - L) := Nat.mul_lt_mul_of_pos_right hu (by positivity)
      _ = 128 := by rw [← pow_add, show L + (7 - L) = 7 by omega]; norm_num
  obtain ⟨x, hrec, hnf⟩ := no_seven_real _ hu7
  refine ⟨x, fun N => ?_, hnf⟩
  obtain ⟨n, hn, ho⟩ := hrec N
  exact ⟨n, hn, occurs_prefix (List.isPrefixOf_iff_prefix.1 hpre) ho⟩

/-! ## Fixed-member form -/

/-- The triple `t` recurs in `y` (`TripleCountFive.Recurs y (word3 t)`, unfolded). -/
def Rec3 (y : ℝ) (t : ℕ) : Prop := ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 y (word3 t) n

/-- **The full trio iff one fixed member shows all 8 triples recurrently.** -/
theorem full_iff_member (x : ℝ) : FullRecurrent x ↔
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ (∀ t < 8, Rec3 (5 * x) t) := by
  constructor
  · intro hf
    by_contra hno
    simp only [not_or, not_forall, Rec3, not_exists, not_and, exists_prop] at hno
    obtain ⟨⟨t1, ht1, N1, h1⟩, ⟨t3, ht3, N3, h3⟩, ⟨t5, ht5, N5, h5⟩⟩ := hno
    obtain ⟨n, hn, hhit⟩ := hf (t1, t3, t5) ⟨ht1, ht3, ht5⟩ (max N1 (max N3 N5))
    rcases hhit with h | h | h
    · exact h1 n (by omega) h
    · exact h3 n (by omega) h
    · exact h5 n (by omega) h
  · rintro (h | h | h) w hw N
    · obtain ⟨n, hn, ho⟩ := h w.1 hw.1 N; exact ⟨n, hn, Or.inl ho⟩
    · obtain ⟨n, hn, ho⟩ := h w.2.1 hw.2.1 N; exact ⟨n, hn, Or.inr (Or.inl ho)⟩
    · obtain ⟨n, hn, ho⟩ := h w.2.2 hw.2.2 N; exact ⟨n, hn, Or.inr (Or.inr ho)⟩

/-- **One fixed member with all triples iff the 42 escapes** (every real `x`). -/
theorem member_iff_escapes (x : ℝ) :
    ((∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ (∀ t < 8, Rec3 (5 * x) t)) ↔
      ∀ p ∈ maxima, Escapes p.2 x :=
  (full_iff_member x).symm.trans (full_iff x)

/-! ## The direct route: `W` gives all 8 triples in `x` itself -/

section Direct

variable (d : ℕ → ℕ)

/-- The last `b` before a `c c c` run. -/
theorem last_before {b c : ℕ} (hbc : b ≠ c) (hd : ∀ n, d n = b ∨ d n = c) :
    ∀ k p q, q = p + k → p < q → d p = b → d q = c → d (q + 1) = c → d (q + 2) = c →
      ∃ r, p ≤ r ∧ d r = b ∧ d (r + 1) = c ∧ d (r + 2) = c := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p q hq hpq hp h0 h1 h2
    rcases hd (p + 1) with h | h
    · have hlt : p + 1 < q := by
        by_contra hc
        have e : q = p + 1 := by omega
        rw [e, h] at h0
        exact hbc h0
      obtain ⟨r, hr, h'⟩ := ih (k - 1) (by omega) (p + 1) q (by omega) hlt h h0 h1 h2
      exact ⟨r, by omega, h'⟩
    · rcases hd (p + 2) with h' | h'
      · have hlt : p + 2 < q := by
          by_contra hc
          rcases (show q = p + 2 ∨ q = p + 1 by omega) with e | e
          · rw [e, h'] at h0; exact hbc h0
          · rw [e] at h1; rw [h1] at h'; exact hbc h'.symm
        obtain ⟨r, hr, h''⟩ := ih (k - 2) (by omega) (p + 2) q (by omega) hlt h' h0 h1 h2
        exact ⟨r, by omega, h''⟩
      · exact ⟨p, le_rfl, hp, h, h'⟩

/-- The end of a `b b` run before a later `c`. -/
theorem end_before {b c : ℕ} (hd : ∀ n, d n = b ∨ d n = c) :
    ∀ k p z, z = p + 2 + k → d p = b → d (p + 1) = b → d z = c →
      ∃ r, p ≤ r ∧ d r = b ∧ d (r + 1) = b ∧ d (r + 2) = c := by
  intro k
  induction k with
  | zero => intro p z hz hp hp1 hz'; subst hz; exact ⟨p, le_rfl, hp, hp1, hz'⟩
  | succ k ih =>
    intro p z hz hp hp1 hz'
    rcases hd (p + 2) with h | h
    · obtain ⟨r, hr, h'⟩ := ih (p + 1) z (by omega) hp1 h hz'
      exact ⟨r, by omega, h'⟩
    · exact ⟨p, le_rfl, hp, hp1, h⟩

end Direct

theorem occ3 {x : ℝ} {n a b c : ℕ} (h0 : digitOf 2 (Int.fract x) n = a)
    (h1 : digitOf 2 (Int.fract x) (n + 1) = b) (h2 : digitOf 2 (Int.fract x) (n + 2) = c) :
    OccursAt 2 x [a, b, c] n := by
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j
  · simpa using h0
  · simpa using h1
  · simpa using h2

theorem digit01 (x : ℝ) (n : ℕ) :
    digitOf 2 (Int.fract x) n = 0 ∨ digitOf 2 (Int.fract x) n = 1 := by
  have := digitOf_lt 2 le_rfl (Int.fract x) n; omega

/-- **`00010111` recurring gives all 8 triples recurring in `x` itself** (every real `x`). -/
theorem triples_of_W {x : ℝ} (h : ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x W n) : ∀ t < 8, Rec3 x t := by
  have dig : ∀ q, OccursAt 2 x W q → ∀ j (hj : j < 8),
      digitOf 2 (Int.fract x) (q + j) = W[j] := fun q hq => hq
  intro t ht N
  obtain ⟨q, hq, hW⟩ := h N
  have g := dig q hW
  have d0 : digitOf 2 (Int.fract x) q = 0 := by simpa [W] using g 0 (by decide)
  have d1 : digitOf 2 (Int.fract x) (q + 1) = 0 := by simpa [W] using g 1 (by decide)
  have d2 : digitOf 2 (Int.fract x) (q + 2) = 0 := by simpa [W] using g 2 (by decide)
  have d3 : digitOf 2 (Int.fract x) (q + 3) = 1 := by simpa [W] using g 3 (by decide)
  have d4 : digitOf 2 (Int.fract x) (q + 4) = 0 := by simpa [W] using g 4 (by decide)
  have d5 : digitOf 2 (Int.fract x) (q + 5) = 1 := by simpa [W] using g 5 (by decide)
  have d6 : digitOf 2 (Int.fract x) (q + 6) = 1 := by simpa [W] using g 6 (by decide)
  have d7 : digitOf 2 (Int.fract x) (q + 7) = 1 := by simpa [W] using g 7 (by decide)
  obtain ⟨q2, hq2, hW2⟩ := h (q + 8)
  have g2 := dig q2 hW2
  have e0 : digitOf 2 (Int.fract x) q2 = 0 := by simpa [W] using g2 0 (by decide)
  have e1 : digitOf 2 (Int.fract x) (q2 + 1) = 0 := by simpa [W] using g2 1 (by decide)
  have e2 : digitOf 2 (Int.fract x) (q2 + 2) = 0 := by simpa [W] using g2 2 (by decide)
  interval_cases t
  · exact ⟨q, hq, occ3 d0 d1 d2⟩
  · exact ⟨q + 1, by omega, occ3 d1 (by simpa [add_assoc] using d2) (by simpa [add_assoc] using d3)⟩
  · exact ⟨q + 2, by omega, occ3 d2 (by simpa [add_assoc] using d3) (by simpa [add_assoc] using d4)⟩
  · exact ⟨q + 4, by omega, occ3 d4 (by simpa [add_assoc] using d5) (by simpa [add_assoc] using d6)⟩
  · obtain ⟨r, hr, h0, h1, h2⟩ := last_before (fun n => digitOf 2 (Int.fract x) n)
      (b := 1) (c := 0) (by norm_num) (fun n => (digit01 x n).symm) (q2 - (q + 3)) (q + 3) q2
      (by omega) (by omega) d3 e0 e1 e2
    exact ⟨r, by omega, occ3 h0 h1 h2⟩
  · exact ⟨q + 3, by omega, occ3 d3 (by simpa [add_assoc] using d4) (by simpa [add_assoc] using d5)⟩
  · obtain ⟨r, hr, h0, h1, h2⟩ := end_before (fun n => digitOf 2 (Int.fract x) n)
      (b := 1) (c := 0) (fun n => (digit01 x n).symm) (q2 - (q + 7)) (q + 5) q2
      (by omega) d5 (by simpa [add_assoc] using d6) e0
    exact ⟨r, by omega, occ3 h0 h1 h2⟩
  · exact ⟨q + 5, by omega, occ3 d5 (by simpa [add_assoc] using d6) (by simpa [add_assoc] using d7)⟩

/-- **`11101000` recurring gives all 8 triples recurring in `x` itself.** -/
theorem triples_of_W' {x : ℝ} (h : ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x W' n) :
    ∀ t < 8, Rec3 x t := by
  have dig : ∀ q, OccursAt 2 x W' q → ∀ j (hj : j < 8),
      digitOf 2 (Int.fract x) (q + j) = W'[j] := fun q hq => hq
  intro t ht N
  obtain ⟨q, hq, hW⟩ := h N
  have g := dig q hW
  have d0 : digitOf 2 (Int.fract x) q = 1 := by simpa [W'] using g 0 (by decide)
  have d1 : digitOf 2 (Int.fract x) (q + 1) = 1 := by simpa [W'] using g 1 (by decide)
  have d2 : digitOf 2 (Int.fract x) (q + 2) = 1 := by simpa [W'] using g 2 (by decide)
  have d3 : digitOf 2 (Int.fract x) (q + 3) = 0 := by simpa [W'] using g 3 (by decide)
  have d4 : digitOf 2 (Int.fract x) (q + 4) = 1 := by simpa [W'] using g 4 (by decide)
  have d5 : digitOf 2 (Int.fract x) (q + 5) = 0 := by simpa [W'] using g 5 (by decide)
  have d6 : digitOf 2 (Int.fract x) (q + 6) = 0 := by simpa [W'] using g 6 (by decide)
  have d7 : digitOf 2 (Int.fract x) (q + 7) = 0 := by simpa [W'] using g 7 (by decide)
  obtain ⟨q2, hq2, hW2⟩ := h (q + 8)
  have g2 := dig q2 hW2
  have e0 : digitOf 2 (Int.fract x) q2 = 1 := by simpa [W'] using g2 0 (by decide)
  have e1 : digitOf 2 (Int.fract x) (q2 + 1) = 1 := by simpa [W'] using g2 1 (by decide)
  have e2 : digitOf 2 (Int.fract x) (q2 + 2) = 1 := by simpa [W'] using g2 2 (by decide)
  interval_cases t
  · exact ⟨q + 5, by omega, occ3 d5 (by simpa [add_assoc] using d6) (by simpa [add_assoc] using d7)⟩
  · obtain ⟨r, hr, h0, h1, h2⟩ := end_before (fun n => digitOf 2 (Int.fract x) n)
      (b := 0) (c := 1) (digit01 x) (q2 - (q + 8)) (q + 6) q2
      (by omega) d6 (by simpa [add_assoc] using d7) e0
    exact ⟨r, by omega, occ3 h0 h1 h2⟩
  · exact ⟨q + 3, by omega, occ3 d3 (by simpa [add_assoc] using d4) (by simpa [add_assoc] using d5)⟩
  · obtain ⟨r, hr, h0, h1, h2⟩ := last_before (fun n => digitOf 2 (Int.fract x) n)
      (b := 0) (c := 1) (by norm_num) (digit01 x) (q2 - (q + 3)) (q + 3) q2
      (by omega) (by omega) d3 e0 e1 e2
    exact ⟨r, by omega, occ3 h0 h1 h2⟩
  · exact ⟨q + 4, by omega, occ3 d4 (by simpa [add_assoc] using d5) (by simpa [add_assoc] using d6)⟩
  · exact ⟨q + 2, by omega, occ3 d2 (by simpa [add_assoc] using d3) (by simpa [add_assoc] using d4)⟩
  · exact ⟨q + 1, by omega, occ3 d1 (by simpa [add_assoc] using d2) (by simpa [add_assoc] using d3)⟩
  · exact ⟨q, hq, occ3 d0 d1 d2⟩

/-- **`00010111` in `x` at arbitrarily late positions forces the full trio** (every real `x`). -/
theorem universal_word {x : ℝ} (h : ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x W n) : FullRecurrent x :=
  (full_iff_member x).2 (Or.inl (triples_of_W h))

/-- The same for `11101000`. -/
theorem universal_word' {x : ℝ} (h : ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x W' n) : FullRecurrent x :=
  (full_iff_member x).2 (Or.inl (triples_of_W' h))

end NormalNumbers.SqrtTwoRoutes.UniversalEscapeWord
