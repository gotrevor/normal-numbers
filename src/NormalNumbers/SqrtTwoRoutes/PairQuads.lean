/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairQuadsData
import NormalNumbers.SqrtTwoRoutes.TripleCountSix
import NormalNumbers.SqrtTwoRoutes.EightBridge
import NormalNumbers.SqrtTwoRoutes.FourBitWords

/-!
# Seven recurrent four-bit words in `7x` or `13x`

Read `TripleCountSix.lean` (the same rank certificate at width three) and
`experiments/width_four/pair_quads_check.py` first.

A four-bit word *recurs* in `z` if it occurs at arbitrarily late positions of the binary digits of
`frac z`.  **`seven_quads`**: for every irrational `x`, one of `7x, 13x` has at least seven of the
sixteen four-bit words recurring.  `sqrtTwo_seven_quads` is the `√2` instance.

**Recurrent words.**  `q4 z n = ⌊16 · frac(2^n z)⌋` is the four-bit word of `z` at `n`
(`q4_eq_iff`: its four digits).  `recQuads z` is the set of recurring values.  Late values are
recurrent (`late_in`), and the recurrent set is *closed*: each recurrent word has a recurrent
successor `2v, 2v + 1 (mod 16)` and a recurrent predecessor `⌊v/2⌋, ⌊v/2⌋ + 8` (`closed`, by
pigeonhole on the next or previous word).

**The finite reduction.**  Encode a word set as a 16-bit number (`enc`).  `cover_closed`: every
closed set of at most six words lies in one of 44 listed masks (all `2^16` sets checked).
`rect_cover`: every pair of masks lies in one of 110 certificate rectangles `(A, B)`.  Let
`c n = ⌊1456 · frac(2^n x)⌋` (`cellQ 1456 x n`); since `16 · 7 · 13 = 1456`, the four-bit words
of `7x` and `13x` at `n` are exactly `c n / 13 mod 16` and `c n / 7 mod 16` (`q4_cell`).  Each
certificate packs a rank per cell (`certs_ok`, `decide +kernel`): inside the allowed set
`{c : c / 13 % 16 ∈ A, c / 7 % 16 ∈ B}` ranks never increase along a doubling edge, and no cell
has both children allowed at its own rank.  Along the orbit the rank is eventually constant, and
then the path is deterministic, hence eventually periodic, so `x` is rational
(`PowThreeBridge.not_irrational_of_cell_periodic`).  The ranks are condensation heights generated
offline (`experiments/width_four/pair_quads_emit.py`, untrusted); `certs_teeth` is the failing
control (the zero rank fails every certificate).

**Weight.**  A finite-automaton fact about the two streams `7x, 13x` of an arbitrary irrational,
in the line of `TripleCountFive` / `TripleCountSix` (no novelty claimed; the method is the
project's cell-rank certificate).  The numerics (`pair_quads_check.py`) say it is a genuinely
four-bit statement: the same two-stream criterion at width three admits branching components, so
it does not force six recurrent triples (not kernel-checked here; no explicit irrational with at
most five recurrent triples in both streams is constructed), and the menu `{7}` alone fails at
width four.  Nothing here gives a window, a frequency, or which of `7√2, 13√2` wins.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairQuads

open NormalNumbers TriplePin TwoFrequency WindowedBlock PowThreeBridge PairQuadsData

/-! ## The finite certificate -/

/-- The cell is allowed by the word sets `A` (of `7x`) and `B` (of `13x`), as 16-bit masks. -/
def inC (A B v : ℕ) : Bool := A.testBit (v / 13 % 16) && B.testBit (v / 7 % 16)

/-- The packed rank of cell `v`. -/
def rk (r v : ℕ) : ℕ := (r >>> (RB * v)) % 2 ^ RB

/-- The local certificate condition at cell `v`. -/
def nodeOK (A B r v : ℕ) : Bool :=
  !inC A B v ||
    ((!inC A B (2 * v % 1456) || decide (rk r (2 * v % 1456) ≤ rk r v)) &&
     (!inC A B ((2 * v + 1) % 1456) || decide (rk r ((2 * v + 1) % 1456) ≤ rk r v)) &&
     !(inC A B (2 * v % 1456) && inC A B ((2 * v + 1) % 1456) &&
       decide (rk r (2 * v % 1456) = rk r v) && decide (rk r ((2 * v + 1) % 1456) = rk r v)))

/-- A certificate passes at every cell. -/
def certOK (c : ℕ × ℕ × ℕ) : Bool := (List.range 1456).all (nodeOK c.1 c.2.1 c.2.2)

theorem ok0 : certs0.all certOK = true := by decide +kernel
theorem ok1 : certs1.all certOK = true := by decide +kernel
theorem ok2 : certs2.all certOK = true := by decide +kernel
theorem ok3 : certs3.all certOK = true := by decide +kernel
theorem ok4 : certs4.all certOK = true := by decide +kernel
theorem ok5 : certs5.all certOK = true := by decide +kernel
theorem ok6 : certs6.all certOK = true := by decide +kernel
theorem ok7 : certs7.all certOK = true := by decide +kernel
theorem ok8 : certs8.all certOK = true := by decide +kernel
theorem ok9 : certs9.all certOK = true := by decide +kernel
theorem ok10 : certs10.all certOK = true := by decide +kernel

/-- Every certificate passes the local check at every cell. -/
theorem certs_ok : ∀ c ∈ certs, certOK c = true := by
  intro c hc
  simp only [certs, List.mem_append] at hc
  rcases hc with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact List.all_eq_true.mp ok0 c h
  · exact List.all_eq_true.mp ok1 c h
  · exact List.all_eq_true.mp ok2 c h
  · exact List.all_eq_true.mp ok3 c h
  · exact List.all_eq_true.mp ok4 c h
  · exact List.all_eq_true.mp ok5 c h
  · exact List.all_eq_true.mp ok6 c h
  · exact List.all_eq_true.mp ok7 c h
  · exact List.all_eq_true.mp ok8 c h
  · exact List.all_eq_true.mp ok9 c h
  · exact List.all_eq_true.mp ok10 c h

/-- Teeth: with the all-zero rank, every certificate fails. -/
theorem certs_teeth : certs.all (fun c => !certOK (c.1, c.2.1, 0)) = true := by decide +kernel

/-- `r` is a closed word set: every member has a member successor and a member predecessor. -/
def closedB (r : ℕ) : Bool := (List.range 16).all fun v => !r.testBit v ||
  ((r.testBit (2 * v % 16) || r.testBit ((2 * v + 1) % 16)) &&
   (r.testBit (v / 2) || r.testBit (v / 2 + 8)))

/-- The number of words in a 16-bit set. -/
def cnt (r : ℕ) : ℕ := ((List.range 16).filter fun v => r.testBit v).length

/-- `r ⊆ a` as bit sets. -/
def subB (r a : ℕ) : Bool := r &&& a == r

/-- The closed-set cover on one block of `4096` sets. -/
def coverBlock (b : ℕ) : Bool := (List.range 4096).all fun i =>
  let r := 4096 * b + i
  !(closedB r && decide (cnt r ≤ 6)) || masks.any (subB r)

theorem cb0 : coverBlock 0 = true := by decide +kernel
theorem cb1 : coverBlock 1 = true := by decide +kernel
theorem cb2 : coverBlock 2 = true := by decide +kernel
theorem cb3 : coverBlock 3 = true := by decide +kernel
theorem cb4 : coverBlock 4 = true := by decide +kernel
theorem cb5 : coverBlock 5 = true := by decide +kernel
theorem cb6 : coverBlock 6 = true := by decide +kernel
theorem cb7 : coverBlock 7 = true := by decide +kernel
theorem cb8 : coverBlock 8 = true := by decide +kernel
theorem cb9 : coverBlock 9 = true := by decide +kernel
theorem cb10 : coverBlock 10 = true := by decide +kernel
theorem cb11 : coverBlock 11 = true := by decide +kernel
theorem cb12 : coverBlock 12 = true := by decide +kernel
theorem cb13 : coverBlock 13 = true := by decide +kernel
theorem cb14 : coverBlock 14 = true := by decide +kernel
theorem cb15 : coverBlock 15 = true := by decide +kernel

theorem all_cb : ∀ b < 16, coverBlock b = true := by
  intro b hb
  interval_cases b
  exacts [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7, cb8, cb9, cb10, cb11, cb12, cb13, cb14, cb15]

/-- **Closed-set cover.**  Every closed set of at most six four-bit words lies in a listed mask. -/
theorem cover_closed {r : ℕ} (hr : r < 2 ^ 16) (hc : closedB r = true) (hn : cnt r ≤ 6) :
    ∃ a ∈ masks, subB r a = true := by
  have hb : coverBlock (r / 4096) = true := all_cb _ (by omega)
  have := List.all_eq_true.mp hb (r % 4096) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  simp only [show 4096 * (r / 4096) + r % 4096 = r by omega, hc, Bool.true_and,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
  rcases this with h | h
  · exact absurd hn h
  · exact List.any_eq_true.mp h

/-- **Rectangle cover.**  Every pair of masks lies in a certificate rectangle. -/
theorem rect_cover_bool : (masks.all fun a => masks.all fun b =>
    certs.any fun c => subB a c.1 && subB b c.2.1) = true := by decide +kernel

theorem rect_cover {a b : ℕ} (ha : a ∈ masks) (hb : b ∈ masks) :
    ∃ c ∈ certs, subB a c.1 = true ∧ subB b c.2.1 = true := by
  have := List.all_eq_true.mp (List.all_eq_true.mp rect_cover_bool a ha) b hb
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true] at h
  exact ⟨c, hc, h⟩

theorem testBit_of_subB {r a v : ℕ} (h : subB r a = true) (hv : r.testBit v = true) :
    a.testBit v = true := by
  unfold subB at h
  have h' : r &&& a = r := by simpa using h
  rw [← h', Nat.testBit_and] at hv
  simp only [Bool.and_eq_true] at hv
  exact hv.2

/-! ## Soundness along a cell path -/

theorem nodeOK_spec {A B r v : ℕ} (h : nodeOK A B r v = true) (hv : inC A B v = true) :
    (inC A B (2 * v % 1456) = true → rk r (2 * v % 1456) ≤ rk r v) ∧
    (inC A B ((2 * v + 1) % 1456) = true → rk r ((2 * v + 1) % 1456) ≤ rk r v) ∧
    ¬ (inC A B (2 * v % 1456) = true ∧ inC A B ((2 * v + 1) % 1456) = true ∧
      rk r (2 * v % 1456) = rk r v ∧ rk r ((2 * v + 1) % 1456) = rk r v) := by
  unfold nodeOK at h
  rw [hv] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun e => ?_, fun e => ?_, ?_⟩
  · rcases h1 with h1 | h1
    · rw [e] at h1; exact absurd h1 (by decide)
    · exact h1
  · rcases h2 with h2 | h2
    · rw [e] at h2; exact absurd h2 (by decide)
    · exact h2
  · rintro ⟨e0, e1, e2, e3⟩
    rw [e0, e1] at h3
    simp [e2, e3] at h3

/-- **Path soundness.**  A cell path that eventually stays in the allowed set of a checked
certificate is eventually periodic. -/
theorem path_sound {c : ℕ → ℕ} {A B r N : ℕ}
    (hok : certOK (A, B, r) = true)
    (hlt : ∀ n, c n < 1456)
    (hstep : ∀ n, c (n + 1) = 2 * c n % 1456 ∨ c (n + 1) = (2 * c n + 1) % 1456)
    (hA : ∀ n ≥ N, inC A B (c n) = true) :
    ∃ a p, 0 < p ∧ ∀ n ≥ a, c (n + p) = c n := by
  have hnode : ∀ n, nodeOK A B r (c n) = true := fun n => by
    unfold certOK at hok
    rw [List.all_eq_true] at hok
    exact hok _ (List.mem_range.mpr (hlt n))
  have hspec := fun n (hn : n ≥ N) => nodeOK_spec (hnode n) (hA n hn)
  have hmono : ∀ n ≥ N, rk r (c (n + 1)) ≤ rk r (c n) := by
    intro n hn
    have s := hspec n hn
    have A1 := hA (n + 1) (by omega)
    rcases hstep n with e | e <;> rw [e] at A1 ⊢
    · exact s.1 A1
    · exact s.2.1 A1
  obtain ⟨n₀, hn₀, hconst⟩ :=
    TripleCountSix.eventually_const (R := fun n => rk r (c n)) hmono
  refine PowThreeCert.eventually_periodic_of_det (q := 1456) (N := n₀) (fun n _ => hlt n) ?_
  intro n hn n' hn' he
  by_contra hne
  have s := hspec n (by omega)
  have R0 := hconst n hn
  have A1 := hA (n + 1) (by omega)
  have A2 := hA (n' + 1) (by omega)
  have R1 := hconst (n + 1) (by omega)
  have R2 := hconst (n' + 1) (by omega)
  rw [← R0] at R1 R2
  have s3 := s.2.2
  rcases hstep n with e1 | e1 <;> rcases hstep n' with e2 | e2 <;> rw [← he] at e2
  · exact hne (e1.trans e2.symm)
  · rw [e1] at A1 R1; rw [e2] at A2 R2; exact s3 ⟨A1, A2, R1, R2⟩
  · rw [e1] at A1 R1; rw [e2] at A2 R2; exact s3 ⟨A2, A1, R2, R1⟩
  · exact hne (e1.trans e2.symm)

/-! ## Four-bit words of the orbit -/

/-- The four-bit word of `z` at digit `n`, as a number. -/
noncomputable def q4 (z : ℝ) (n : ℕ) : ℕ := (⌊(2 : ℝ) ^ 4 * orb z n⌋).toNat

/-- The four-bit word value `v` recurs in `z`. -/
def RecQ (z : ℝ) (v : ℕ) : Prop := ∀ N, ∃ n ≥ N, q4 z n = v

/-- The recurrent four-bit word values of `z`. -/
noncomputable def recQuads (z : ℝ) : Finset ℕ := by
  classical exact (Finset.range 16).filter (RecQ z)

theorem mem_recQuads {z : ℝ} {v : ℕ} : v ∈ recQuads z ↔ v < 16 ∧ RecQ z v := by
  classical
  unfold recQuads
  simp only [Finset.mem_filter, Finset.mem_range]

theorem q4_cast (z : ℝ) (n : ℕ) : ((q4 z n : ℕ) : ℤ) = ⌊(2 : ℝ) ^ 4 * orb z n⌋ :=
  Int.toNat_of_nonneg (EightBridge.floor_pow_nonneg z n 4)

theorem q4_lt (z : ℝ) (n : ℕ) : q4 z n < 16 := by
  have h := EightBridge.floor_pow_lt z n 4
  rw [← q4_cast] at h
  norm_num at h
  exact_mod_cast h

/-- **The four digits of a word.** -/
theorem q4_digits (z : ℝ) (n : ℕ) :
    q4 z n = 8 * dg z n + 4 * dg z (n + 1) + 2 * dg z (n + 2) + dg z (n + 3) := by
  have h := EightBridge.floor_pow_orb z n 4
  rw [← q4_cast] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  omega

/-- A word occurrence is four digit equations: `q4 z n = v` iff `word4 v` occurs at `n`. -/
theorem q4_eq_iff {z : ℝ} {v n : ℕ} (hv : v < 16) :
    q4 z n = v ↔ OccursAt 2 z (FourBitWords.word4 v) n := by
  have e := q4_digits z n
  have d0 := dg_le z n
  have d1 := dg_le z (n + 1)
  have d2 := dg_le z (n + 2)
  have d3 := dg_le z (n + 3)
  constructor
  · intro h j hj
    simp only [FourBitWords.word4, List.length_cons, List.length_nil] at hj
    change dg z (n + j) = _
    interval_cases j <;> simp [FourBitWords.word4] <;> omega
  · intro h
    have h0 : dg z n = v / 8 % 2 := h 0 (by simp [FourBitWords.word4])
    have h1 : dg z (n + 1) = v / 4 % 2 := h 1 (by simp [FourBitWords.word4])
    have h2 : dg z (n + 2) = v / 2 % 2 := h 2 (by simp [FourBitWords.word4])
    have h3 : dg z (n + 3) = v % 2 := h 3 (by simp [FourBitWords.word4])
    omega

/-- Recurrent values are exactly the recurring four-bit words. -/
theorem mem_recQuads_iff {z : ℝ} {v : ℕ} :
    v ∈ recQuads z ↔ v < 16 ∧ TripleCountFive.Recurs z (FourBitWords.word4 v) := by
  rw [mem_recQuads]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun N => ?_⟩
    obtain ⟨n, hn, e⟩ := h N
    exact ⟨n, hn, (q4_eq_iff hv).mp e⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun N => ?_⟩
    obtain ⟨n, hn, e⟩ := h N
    exact ⟨n, hn, (q4_eq_iff hv).mpr e⟩

/-- One doubling shifts the word: the next word is `2v` or `2v + 1` modulo `16`. -/
theorem q4_succ (z : ℝ) (n : ℕ) :
    q4 z (n + 1) = 2 * q4 z n % 16 ∨ q4 z (n + 1) = (2 * q4 z n + 1) % 16 := by
  have e0 := q4_digits z n
  have e1 := q4_digits z (n + 1)
  have d0 := dg_le z n
  have d1 := dg_le z (n + 1)
  have d2 := dg_le z (n + 2)
  have d3 := dg_le z (n + 3)
  have d4 := dg_le z (n + 4)
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
    show n + 1 + 3 = n + 4 by omega] at e1
  omega

theorem not_recQ {z : ℝ} {v : ℕ} (h : ¬ RecQ z v) : ∃ N, ∀ n ≥ N, q4 z n ≠ v := by
  unfold RecQ at h
  push Not at h
  exact h

/-- **Late words are recurrent.** -/
theorem late_in (z : ℝ) : ∃ N, ∀ n ≥ N, q4 z n ∈ recQuads z := by
  classical
  have h : ∀ v ∈ Finset.range 16, ∃ N, ∀ n ≥ N, q4 z n = v → v ∈ recQuads z := by
    intro v hv
    by_cases hr : RecQ z v
    · exact ⟨0, fun _ _ _ => mem_recQuads.mpr ⟨Finset.mem_range.mp hv, hr⟩⟩
    · obtain ⟨N, hN⟩ := not_recQ hr
      exact ⟨N, fun n hn he => absurd he (hN n hn)⟩
  choose! Nf hNf using h
  refine ⟨(Finset.range 16).sup Nf, fun n hn => ?_⟩
  have hv : q4 z n ∈ Finset.range 16 := Finset.mem_range.mpr (q4_lt z n)
  exact hNf _ hv n (le_trans (Finset.le_sup hv) hn) rfl

/-- **The recurrent set is closed**: a recurrent word has a recurrent successor and a recurrent
predecessor. -/
theorem closed {z : ℝ} {v : ℕ} (hv : v ∈ recQuads z) :
    (2 * v % 16 ∈ recQuads z ∨ (2 * v + 1) % 16 ∈ recQuads z) ∧
    (v / 2 ∈ recQuads z ∨ v / 2 + 8 ∈ recQuads z) := by
  obtain ⟨hv16, hr⟩ := mem_recQuads.mp hv
  constructor
  · by_contra hno
    push Not at hno
    have n1 : ¬ RecQ z (2 * v % 16) := fun h => hno.1 (mem_recQuads.mpr ⟨by omega, h⟩)
    have n2 : ¬ RecQ z ((2 * v + 1) % 16) := fun h => hno.2 (mem_recQuads.mpr ⟨by omega, h⟩)
    obtain ⟨N1, h1⟩ := not_recQ n1
    obtain ⟨N2, h2⟩ := not_recQ n2
    obtain ⟨n, hn, e⟩ := hr (N1 + N2)
    rcases q4_succ z n with s | s <;> rw [e] at s
    · exact h1 (n + 1) (by omega) s
    · exact h2 (n + 1) (by omega) s
  · by_contra hno
    push Not at hno
    have n1 : ¬ RecQ z (v / 2) := fun h => hno.1 (mem_recQuads.mpr ⟨by omega, h⟩)
    have n2 : ¬ RecQ z (v / 2 + 8) := fun h => hno.2 (mem_recQuads.mpr ⟨by omega, h⟩)
    obtain ⟨N1, h1⟩ := not_recQ n1
    obtain ⟨N2, h2⟩ := not_recQ n2
    obtain ⟨n, hn, e⟩ := hr (N1 + N2 + 1)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk := q4_lt z k
    have s := q4_succ z k
    rw [e] at s
    rcases (by omega : q4 z k = v / 2 ∨ q4 z k = v / 2 + 8) with t | t
    · exact h1 k (by omega) t
    · exact h2 k (by omega) t

/-! ## Bit encoding of word sets -/

/-- A finite set of naturals as a bit set. -/
def enc (R : Finset ℕ) : ℕ := ∑ v ∈ R, 2 ^ v

theorem testBit_enc (R : Finset ℕ) (v : ℕ) : (enc R).testBit v = true ↔ v ∈ R := by
  rw [← Nat.mem_bitIndices]
  conv_rhs => rw [← Finset.toFinset_bitIndices_sum_two_pow R]
  rw [List.mem_toFinset]
  rfl

theorem enc_lt {R : Finset ℕ} (hR : R ⊆ Finset.range 16) : enc R < 2 ^ 16 := by
  have h : enc R ≤ ∑ v ∈ Finset.range 16, 2 ^ v :=
    Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => Nat.zero_le _)
  have e : ∑ v ∈ Finset.range 16, 2 ^ v = 2 ^ 16 - 1 := by decide
  omega

theorem cnt_enc {R : Finset ℕ} (hR : R ⊆ Finset.range 16) : cnt (enc R) = R.card := by
  classical
  have hf : (List.range 16).filter (fun v => (enc R).testBit v) =
      (List.range 16).filter (fun v => decide (v ∈ R)) := by
    apply List.filter_congr
    intro v _
    by_cases h : v ∈ R
    · simp [h, (testBit_enc R v).mpr h]
    · have : (enc R).testBit v = false := by
        by_contra h'
        exact h ((testBit_enc R v).mp (by simpa using h'))
      simp [h, this]
  unfold cnt
  rw [hf, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.toFinset_filter,
    List.toFinset_range]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hR h), h⟩⟩

theorem closedB_enc {z : ℝ} : closedB (enc (recQuads z)) = true := by
  unfold closedB
  rw [List.all_eq_true]
  intro v _
  by_cases h : (enc (recQuads z)).testBit v = true
  · obtain ⟨c1, c2⟩ := closed ((testBit_enc _ v).mp h)
    simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true]
    simp only [testBit_enc]
    exact ⟨c1, c2⟩
  · simp only [Bool.not_eq_true] at h
    simp [h]

theorem recQuads_sub (z : ℝ) : recQuads z ⊆ Finset.range 16 := fun _ hv =>
  Finset.mem_range.mpr (mem_recQuads.mp hv).1

/-! ## From real orbits to the cell path -/

/-- **Exact four-bit words from level-`1456` cells.**  If `16 m k = 1456`, the four-bit word of
`m y` at `n` is `c n / k mod 16`. -/
theorem q4_cell (y : ℝ) {m k : ℕ} (hmk : 16 * m * k = 1456) (n : ℕ) :
    q4 ((m : ℝ) * y) n = cellQ 1456 y n / k % 16 := by
  have hk : 0 < k := by rcases Nat.eq_zero_or_pos k with h | h <;> [simp [h] at hmk; exact h]
  have h3 := q4_cast ((m : ℝ) * y) n
  rw [WindowedBlock.orb_mul, EightBridge.floor_pow_fract] at h3
  have hb := cellQ_bounds 1456 y n
  set c := cellQ 1456 y n
  set t := orb y n
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmkr : (16 : ℝ) * m * k = 1456 := by exact_mod_cast hmk
  have e16 : (2 : ℝ) ^ 4 * ((m : ℝ) * t) = 1456 * t / k := by
    rw [eq_div_iff hkr.ne', ← hmkr]; ring
  have hq' := Nat.div_mul_le_self c k
  have hq2' : c + 1 ≤ (c / k + 1) * k := by
    have := Nat.lt_mul_div_succ c hk; rw [mul_comm]; omega
  generalize c / k = q at hq' hq2' ⊢
  have hq : (q : ℝ) * k ≤ c := by exact_mod_cast hq'
  have hq2 : (c : ℝ) + 1 ≤ ((q : ℝ) + 1) * k := by exact_mod_cast hq2'
  push_cast at hb
  have hfl : ⌊(2 : ℝ) ^ 4 * ((m : ℝ) * t)⌋ = ((q : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, e16, le_div_iff₀ hkr, div_lt_iff₀ hkr, Int.cast_natCast]
    constructor <;> nlinarith
  rw [hfl] at h3
  have : ((q % 16 : ℕ) : ℤ) = ((q : ℕ) : ℤ) % 2 ^ 4 := by push_cast; rfl
  omega

/-! ## The main theorems -/

/-- **Seven recurrent four-bit words, menu `{7, 13}`.**  For every irrational `x`, one of
`7x, 13x` has at least seven of the sixteen four-bit words recurring. -/
theorem seven_quads (x : ℝ) (hx : Irrational x) :
    ∃ m ∈ ({7, 13} : Finset ℕ), 7 ≤ (recQuads ((m : ℝ) * x)).card := by
  by_contra hno
  push Not at hno
  have c7 : cnt (enc (recQuads ((7 : ℕ) * x))) ≤ 6 := by
    have := hno 7 (by simp); rw [cnt_enc (recQuads_sub _)]; omega
  have c13 : cnt (enc (recQuads ((13 : ℕ) * x))) ≤ 6 := by
    have := hno 13 (by simp); rw [cnt_enc (recQuads_sub _)]; omega
  obtain ⟨a, ha, hsa⟩ := cover_closed (enc_lt (recQuads_sub _)) closedB_enc c7
  obtain ⟨b, hb, hsb⟩ := cover_closed (enc_lt (recQuads_sub _)) closedB_enc c13
  obtain ⟨⟨A, B, r⟩, hc, hA, hB⟩ := rect_cover ha hb
  obtain ⟨N7, hN7⟩ := late_in ((7 : ℕ) * x)
  obtain ⟨N13, hN13⟩ := late_in ((13 : ℕ) * x)
  obtain ⟨p0, p, hp, hper⟩ := path_sound (c := cellQ 1456 x) (N := N7 + N13) (certs_ok _ hc)
    (cellQ_lt (by norm_num) x) (cellQ_step (by norm_num) x)
    (fun n hn => by
      have i7 := hN7 n (by omega)
      have i13 := hN13 n (by omega)
      rw [q4_cell x (m := 7) (k := 13) (by norm_num)] at i7
      rw [q4_cell x (m := 13) (k := 7) (by norm_num)] at i13
      unfold inC
      rw [testBit_of_subB hA (testBit_of_subB hsa ((testBit_enc _ _).mpr i7)),
        testBit_of_subB hB (testBit_of_subB hsb ((testBit_enc _ _).mpr i13))]
      rfl)
  exact not_irrational_of_cell_periodic (by norm_num) hp hper hx

/-- **The `√2` instance**: one of `7√2, 13√2` has at least seven recurrent four-bit words. -/
theorem sqrtTwo_seven_quads :
    ∃ m ∈ ({7, 13} : Finset ℕ), 7 ≤ (recQuads ((m : ℝ) * Real.sqrt 2)).card :=
  seven_quads _ irrational_sqrt_two

end NormalNumbers.SqrtTwoRoutes.PairQuads
