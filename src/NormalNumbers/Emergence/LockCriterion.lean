/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Emergence.LockedSeven

/-!
# When does a joint cell lock?  A criterion tested, half of it refuted

`Transverse.lean` left "unless locked" without a criterion.  After three proved locks
(`LockedCell`, `LockedSeven`) the surviving reading was *every lock is carried by a rational
cycle*.  Here that reading is turned into registered predictions and run on cells nobody had
looked at (`experiments/conjugate_drift/lock_criterion.py`, predictions in its docstring):
256 single-word cells at `q = 9, 11, 13, 15` and all 784 cells at `q = 3` whose two sides are
pairs of three-letter words.

**Vocabulary.**  A *finitely forced* rational is an admitted rational point `x` (digits avoid
`F`, itinerary avoids `F'`, orbit eventually periodic) such that at every scale `j` in a
48-long range the subtree entered by flipping digit `j` of `x` dies within 30 levels.

**G1, lock ⟹ a finitely forced rational exists.  HELD.**  All 8 unseen single-word locks and
all 451 locked three-letter-pair cells away from criticality have one.  It fails only in 4
near-critical cells (`ρ ρ' / 2 = 0.9707`), which the registration excluded; there the trunks are
still rational but the side branches die at the independent rate `0.97` per level, so no fixed
window forces them.

**G2, independent ⟹ no finitely forced rational.  REFUTED,** by 33 of 248 independent single-word cells
and 139 of 287 independent three-letter-pair cells.  An independent cell can contain an isolated rational point
while a Cantor set of survivors lives elsewhere.  The smallest instance is proved below
(`zero_isolated_eleven`): at `q = 11`, digits avoiding `11`, itinerary avoiding `010`, the point
`0` is isolated, and the cell grows at `1.4175` against the independence value `1.4197`.
So "an isolated admitted rational exists" does not characterise locking, and no criterion local
to one rational point can: locking is the statement that *every* branch is forced.

**G3, in a locked cell every trunk is rational.  HELD,** 498 of 498 locked cells.  Each
survivor trunk, read on digits and itinerary positions `[60, 300)`, splits into at most 4
periodic runs of period at most 12 (a random string of that length needs 18).  The runs beyond
the first are the defects of a polynomial family, e.g. `(10)ʲ 110 (10)^∞`.

**What else the sweep found.**
* New super-critical locks: `q = 13` with `{11} ∣ {110}`, `{110} ∣ {11}` (count `4`) and
  `{110} ∣ {110}` (count `12`); `q = 9` with `{11} ∣ {110}`, `{110} ∣ {11}` (count `n + 1`) and
  `{110} ∣ {110}` (count `2 n`); 54 super-critical locks among the `q = 3` three-letter pairs.
  The earlier survey line "no sporadic lock for `q = 11, 15, …, 31`" was about two-letter words
  only and still stands.
* Polynomial locks of degree two: `q = 3`, `{110, 100} ∣ {101, 110}` has count
  `⌊(n + 2)² / 4⌋` (to depth 300).  "Bounded or linear" was too narrow; "polynomial" is the
  shape.
* Super-critical cells can die: `q = 3`, `{111, 110} ∣ {000, 101}` has independence value
  `1.1857` and is empty from level 7 (`dead_supercritical`).
* The picture that fits all of it: a locked cell is a finite set of rational trunks (with
  polynomially many rational defect families), and whatever branches off a trunk grows or dies
  at the independent rate.  Sub-critical side branches die, which is why sub-critical cells
  collapse onto their rational points; near criticality they die slowly and the level count
  fluctuates (20 to 200 over 4000 levels) without growing.

**Weight.**  One registered conjecture killed with a kernel-checkable witness, two survived a
sweep of 1040 unseen cells, and the survivors are stated as open nodes below.  The proved
content of this file is small and local (bounded counts for two cells, one isolation lemma, one
empty cell).  Nothing here predicts *which* super-critical cells lock; the only test known is to
run the tree.  A decidable certificate (finitely many affine phases `a = r - qᵗ ζ`, each with at
most one admissible successor) would prove any single lock and is the natural next theorem.
-/

namespace NormalNumbers.Emergence.LockCriterion

open NormalNumbers.ConjugateDrift.Parallels NormalNumbers.Emergence.Transverse

/-! Anchors against the Python probe (values copied from its output). -/

-- `q = 13`, `{11} ∣ {110}`: locked, count `4`.
#guard (List.range 13).map (jointCount 13 [[true, true]] [[true, true, false]]) =
  [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
-- `q = 13`, `{110} ∣ {110}`: locked, count `12`.
#guard (List.range 13).map (jointCount 13 [[true, true, false]] [[true, true, false]]) =
  [1, 2, 4, 6, 8, 10, 11, 12, 12, 12, 12, 12, 12]
-- `q = 9`, `{11} ∣ {110}`: locked, count `n + 1`.
#guard (List.range 13).map (jointCount 9 [[true, true]] [[true, true, false]]) =
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
-- `q = 9`, `{110} ∣ {110}`: locked, count `2 n` from level 1.
#guard (List.range 13).map (jointCount 9 [[true, true, false]] [[true, true, false]]) =
  [1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24]
-- `q = 11`, `{11} ∣ {010}`: independent (rate `1.4175`), yet `0` is isolated.
#guard (List.range 13).map (jointCount 11 [[true, true]] [[false, true, false]]) =
  [1, 2, 3, 4, 4, 5, 7, 9, 11, 16, 22, 29, 41]
-- `q = 3`, `{110, 100} ∣ {101, 110}`: quadratic lock, count `⌊(n + 2)² / 4⌋`.
#guard (List.range 13).map (jointCount 3 [[true, true, false], [true, false, false]]
    [[true, false, true], [true, true, false]]) =
  (List.range 13).map fun n => (n + 2) ^ 2 / 4
-- `q = 3`, `{111, 110} ∣ {000, 101}`: super-critical and dead at level 7.
#guard (List.range 9).map (jointCount 3 [[true, true, true], [true, true, false]]
    [[false, false, false], [true, false, true]]) = [1, 2, 4, 4, 4, 2, 1, 0, 0]

/-! ## Helpers: heredity, shifting, counting by a table of odd survivors -/

theorem occurs_mono {s : ℕ → Bool} {w : List Bool} {m n : ℕ} (h : occurs s w m = true)
    (hmn : m ≤ n) : occurs s w n = true := by
  unfold occurs at *
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at *
  obtain ⟨i, hi, hj⟩ := h
  exact ⟨i, by omega, hj⟩

theorem occurs_shift {s : ℕ → Bool} {w : List Bool} {j m : ℕ}
    (h : occurs (fun i => s (j + i)) w m = true) : occurs s w (j + m) = true := by
  unfold occurs at *
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at *
  obtain ⟨i, hi, hj⟩ := h
  exact ⟨j + i, by omega, fun l hl => by rw [Nat.add_assoc]; exact hj l hl⟩

theorem ok_iff (q : ℕ) (F F' : List (List Bool)) (n x : ℕ) :
    ok q F F' n x = true ↔ (∀ w ∈ F, occurs (fun i => x.testBit i) w n = false) ∧
      ∀ w ∈ F', occurs (itin q x) w n = false := by
  simp [ok]

theorem ok_mono {q : ℕ} {F F' : List (List Bool)} {m n x : ℕ} (h : ok q F F' n x = true)
    (hmn : m ≤ n) : ok q F F' m x = true := by
  rw [ok_iff] at *
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · cases e : occurs (fun i => x.testBit i) w m
    · rfl
    · have := h.1 w hw; rw [occurs_mono e hmn] at this; exact this
  · cases e : occurs (itin q x) w m
    · rfl
    · have := h.2 w hw; rw [occurs_mono e hmn] at this; exact this

theorem ok_shift {q : ℕ} {F F' : List (List Bool)} {j k u : ℕ}
    (h : ok q F F' (j + k) (2 ^ j * u) = true) : ok q F F' k u = true := by
  have hit : (fun i => itin q (2 ^ j * u) (j + i)) = itin q u := by
    funext i; unfold itin; rw [add_comm, Function.iterate_add_apply, iter_halve]
  have hbit : (fun i => (2 ^ j * u).testBit (j + i)) = fun i => u.testBit i := by
    funext i; rw [mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp
  rw [ok_iff] at *
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · cases e : occurs (fun i => u.testBit i) w k
    · rfl
    · rw [← hbit] at e; have := h.1 w hw; rw [occurs_shift e] at this; exact this
  · cases e : occurs (itin q u) w k
    · rfl
    · rw [← hit] at e; have := h.2 w hw; rw [occurs_shift e] at this; exact this

/-- Counting by a table of odd survivors. -/
theorem count_le_table (q : ℕ) (hq : q % 2 = 1) (F F' : List (List Bool)) (W : ℕ) (hW : 1 ≤ W)
    (T : List (ℕ × ℕ))
    (hdead' : (List.range (2 ^ W)).all (fun u => !(u % 2 == 1 && ok q F F' W u)) = true)
    (htab' : (List.range W).all (fun k => (List.range (2 ^ k)).all
      (fun u => !(u % 2 == 1 && ok q F F' k u) || T.contains (k, u))) = true) (n : ℕ) :
    jointCount q F F' n ≤ T.length + 1 := by
  have hdead : ∀ u < 2 ^ W, u % 2 = 1 → ok q F F' W u = false := by
    intro u hu h2
    have := List.all_eq_true.mp hdead' u (List.mem_range.mpr hu)
    simpa [h2] using this
  have htab : ∀ k < W, ∀ u < 2 ^ k, u % 2 = 1 → ok q F F' k u = true → (k, u) ∈ T := by
    intro k hk u hu h2 h3
    have := List.all_eq_true.mp (List.all_eq_true.mp htab' k (List.mem_range.mpr hk)) u
      (List.mem_range.mpr hu)
    simpa [h2, h3] using this
  unfold jointCount
  set l := (List.range (2 ^ n)).filter (ok q F F' n)
  have hnd : l.Nodup := (List.nodup_range).filter _
  set L := 0 :: T.map (fun p => 2 ^ (n - p.1) * p.2)
  have hsub : l.toFinset ⊆ L.toFinset := by
    intro x hx
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range] at hx
    simp only [L, List.mem_toFinset, List.mem_cons, List.mem_map]
    obtain ⟨hxn, hok⟩ := hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · exact Or.inl rfl
    right
    obtain ⟨j, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx0.ne'
    have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu
    have hu0 : 0 < u := by omega
    have hjn : j < n := by
      by_contra hc
      have : 2 ^ n ≤ 2 ^ j * u := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        (Nat.le_mul_of_pos_right _ hu0)
      omega
    have hnk : n = j + (n - j) := by omega
    have huk : u < 2 ^ (n - j) := by
      rw [hnk, pow_add] at hxn
      exact Nat.lt_of_mul_lt_mul_left hxn
    rw [hnk] at hok
    have hk := ok_shift hok
    have hkW : n - j < W := by
      by_contra hc
      have h1 := ok_mono hk (show W ≤ n - j by omega)
      rw [← ok_mod q hq] at h1
      have hodd : u % 2 ^ W % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]; exact hu2
      rw [hdead _ (Nat.mod_lt _ (by positivity)) hodd] at h1
      exact Bool.false_ne_true h1
    exact ⟨(n - j, u), htab _ hkW u huk hu2 hk, by simp; left; omega⟩
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ L.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.length := List.toFinset_card_le L
    _ = T.length + 1 := by simp [L]

theorem occurs_of {s : ℕ → Bool} {w : List Bool} {i n : ℕ} (hn : i + w.length ≤ n)
    (h : ∀ l < w.length, s (i + l) = w.getD l false) : occurs s w n = true := by
  unfold occurs
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨i, by omega, fun l hl => h l hl⟩

/-- **The witness against G2.**  At `q = 11`, with digits avoiding `11` and itinerary avoiding
`010`, no survivor of depth `j + 2` has its lowest `1` at position `j ≥ 1`: the point `0` is
isolated in a cell that grows at the independent rate.

Proof: write `x = 2ʲ u + 2^(j+1) …`, so `x = 2ʲ u` with `u` odd.  Digits `j`,
`j + 1` are `1, b`; `b = 1` is the forbidden `11`, so `u ≡ 1 (mod 4)`.  The itinerary is `0ʲ`
(`iter_halve`), then bit `j = 1` since `u` is odd, then the parity of `(11 u + 1) / 2`; with
`u ≡ 1 (mod 4)`, `11 u + 1 ≡ 0 (mod 4)`, so bit `j + 1 = 0`.  Bits `j - 1, j, j + 1` read `010`,
and `j ≥ 1` puts that window inside the first `j + 2` bits. -/
theorem zero_isolated_eleven (j x : ℕ) (hj : 1 ≤ j) (hx : x % 2 ^ (j + 1) = 2 ^ j) :
    ok 11 [[true, true]] [[false, true, false]] (j + 2) x = false := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [← ok_mod 11 rfl]
  set P := 2 ^ (i + 1) with hP
  have h2 : 2 ^ (i + 1 + 1) = 2 * P := by rw [hP, pow_succ]; ring
  have h3 : 2 ^ (i + 1 + 2) = 2 * (2 * P) := by rw [hP, pow_add]; ring
  rw [h2] at hx
  rw [h3]
  have hPpos : 0 < P := by positivity
  have hy : x % (2 * (2 * P)) = P ∨ x % (2 * (2 * P)) = 3 * P := by
    have e1 := Nat.mod_add_div (x % (2 * (2 * P))) (2 * P)
    rw [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩, hx] at e1
    have hlt : x % (2 * (2 * P)) / (2 * P) < 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        have := Nat.mod_lt x (show 0 < 2 * (2 * P) by omega); linarith)
    interval_cases h : x % (2 * (2 * P)) / (2 * P) <;> omega
  have hbit : ∀ u l, (2 ^ (i + 1) * u).testBit (i + 1 + l) = u.testBit l := by
    intro u l; rw [mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp
  have hit : ∀ u l, itin 11 (2 ^ i * u) (i + l) = itin 11 u l := by
    intro u l; unfold itin; rw [add_comm, Function.iterate_add_apply, iter_halve]
  rcases hy with hy | hy <;> rw [hy]
  · have : occurs (itin 11 P) [false, true, false] (i + 1 + 2) = true := by
      apply occurs_of (i := i) (by simp)
      intro l hl
      rw [hP, pow_succ, hit]
      simp only [List.length_cons, List.length_nil] at hl
      interval_cases l <;> decide
    simp [ok, this]
  · have : occurs (fun k => (3 * P).testBit k) [true, true] (i + 1 + 2) = true := by
      apply occurs_of (i := i + 1) (by simp)
      intro l hl
      rw [hP, mul_comm 3, hbit]
      simp only [List.length_cons, List.length_nil] at hl
      interval_cases l <;> decide
    simp [ok, this]

/-- A new super-critical lock: `q = 13`, digits avoiding `11`, itinerary avoiding `110`.

Proof: let `x mod 2ⁿ` be a nonzero survivor with lowest `1` at position `j`.
Digits avoid `11`, so the odd part is `≡ 1 (mod 4)`; then `13 u + 1 ≡ 2 (mod 4)` and itinerary
bits `j, j + 1` are `1, 1`, so every later bit must be `1`.  The only 2-adic point with itinerary
`1^∞` is the fixed point `-1/11`, whose digits contain `11` early, so the branch dies within 3
levels of `j` (probe: forcing window 3).  Hence `j ≥ n - 3`: at most three nonzero survivors and
`0`.  A finite check over the odd part mod `2⁴` plus `iter_halve` / `affine_state`. -/
theorem jointCount_thirteen_le (n : ℕ) :
    jointCount 13 [[true, true]] [[true, true, false]] n ≤ 4 :=
  count_le_table 13 rfl _ _ 4 (by norm_num) [(1, 1), (2, 1), (3, 5)] (by decide +kernel)
    (by decide +kernel) n

/-- The same multiplier with `110` forbidden on both sides: count at most `12`.

Proof: as in `jointCount_thirteen_le`, every nonzero survivor has its lowest `1`
within 7 levels of the end (probe: forcing window 7 at the point `0`), and the survivors with
lowest `1` at `n - k` number at most `1, 1, 2, 2, 2, 2, 1` for `k = 1, …, 7`, by a finite check
of the odd part mod `2⁸`. -/
theorem jointCount_thirteen_110_le (n : ℕ) :
    jointCount 13 [[true, true, false]] [[true, true, false]] n ≤ 12 :=
  count_le_table 13 rfl _ _ 8 (by norm_num)
    [(1, 1), (2, 1), (2, 3), (3, 5), (3, 7), (4, 13), (4, 15), (5, 29), (5, 31), (6, 63), (7, 127)]
    (by decide +kernel) (by decide +kernel) n

/-- A super-critical cell that dies: independence predicts growth `1.1857`, and the cell is
empty from level 7 on.

Proof: `ok` is hereditary in `n` (a word occurring among the first `m` terms
occurs among the first `n ≥ m`) and depends only on `x mod 2ⁿ` (`ok_mod`), so it is enough that
no residue mod `2⁷` survives 7 levels, which is the `#guard` above made a `decide`. -/
theorem dead_supercritical (n : ℕ) (hn : 7 ≤ n) :
    jointCount 3 [[true, true, true], [true, true, false]]
      [[false, false, false], [true, false, true]] n = 0 := by
  have h7 : ∀ u < 2 ^ 7, ok 3 [[true, true, true], [true, true, false]]
      [[false, false, false], [true, false, true]] 7 u = false := by
    have h : (List.range (2 ^ 7)).all (fun u => !ok 3 [[true, true, true], [true, true, false]]
      [[false, false, false], [true, false, true]] 7 u) = true := by decide
    intro u hu
    simpa using List.all_eq_true.mp h u (List.mem_range.mpr hu)
  unfold jointCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x _ hx
  have h1 := ok_mono (by simpa using hx) hn
  rw [← ok_mod 3 rfl, h7 _ (Nat.mod_lt _ (by positivity))] at h1
  exact Bool.false_ne_true h1

/-! ## Open nodes -/

/-- An infinite branch of the joint tree: a compatible family of surviving residues. -/
def IsBranch (q : ℕ) (F F' : List (List Bool)) (x : ℕ → ℕ) : Prop :=
  ∀ n, ok q F F' n (x n) = true ∧ x (n + 1) % 2 ^ n = x n % 2 ^ n

/-- The joint tree has polynomial growth. -/
def PolyGrowth (q : ℕ) (F F' : List (List Bool)) : Prop :=
  ∃ C k : ℕ, ∀ n, jointCount q F F' n ≤ C * (n + 1) ^ k

/-- **Open (G3 as a statement).**  In a cell of polynomial growth every infinite branch has
eventually periodic binary digits, i.e. is a rational point.  Held on 498 of 498 locked cells
examined.  The risk is an aperiodic zero-entropy branch (Sturmian or automatic)
in a cell not yet looked at. -/
def LockIsRational : Prop :=
  ∀ (q : ℕ) (F F' : List (List Bool)) (x : ℕ → ℕ), q % 2 = 1 → PolyGrowth q F F' →
    IsBranch q F F' x →
      ∃ N P : ℕ, 0 < P ∧ ∀ i, N ≤ i → (x (i + P + 1)).testBit (i + P) = (x (i + 1)).testBit i

/-- **Open (all or nothing).**  A joint tree grows polynomially or exponentially; there is no
intermediate rate.  Near-critical cells are where it would break. -/
def RateDichotomy : Prop :=
  ∀ (q : ℕ) (F F' : List (List Bool)), q % 2 = 1 →
    PolyGrowth q F F' ∨ ∃ c : ℝ, 1 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n → c ^ n ≤ (jointCount q F F' n : ℝ)

/-- **Open.**  The `q = 9` linear lock: digits avoiding `11`, itinerary avoiding `110`, count
`n + 1` (exact to depth 300).  No phase description yet. -/
def LockedNine : Prop :=
  ∀ n, jointCount 9 [[true, true]] [[true, true, false]] n = n + 1

end NormalNumbers.Emergence.LockCriterion
