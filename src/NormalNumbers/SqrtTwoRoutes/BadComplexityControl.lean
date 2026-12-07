/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SmallTripleFloors
import NormalNumbers.SqrtTwoRoutes.BadAlternating
import NormalNumbers.SqrtTwoRoutes.BadEight
import NormalNumbers.SqrtTwoRoutes.RecurrentComplexity

/-!
# A badly approximable real with exponential recurrent complexity and five recurring triples

A joint control.  `bad_complex_control`:
one real `x` such that

* `x ∈ Bad` (so `x` is irrational);
* each of `x, 3x, 5x, 7x` has at most five recurring three-bit words, and the maximum over
  `x, 3x, 5x` is exactly five (with `TripleCountFive.five_recurrent`);
* some three-bit word never occurs in `x` at all, so `x` is not disjunctive (no full coverage);
* yet for every `n`, at least `2^n` distinct `56n`-bit words recur in `x`
  (`2^n ≤ #RecurrentComplexity.recK x (56 n)`): recurrent complexity at least `2^(L/56)`.

Construction.  The two 28-bit return words of `SmallTripleFloors.six_floor` (`U = 143795272`,
`U' = 152183880`, modulus `Q = 2^12`, start cell `j₀ = 1096`) are the two children of the block
tree of `BlockTreeGeometry`.  Even physical blocks take `BadEscape`'s farther-child move against
rationals and odd physical blocks are free (`BadAlternating.enc`), so the point is badly
approximable (`BadAlternating.xpt_enc_bad`).  The triple exclusions hold on every path of the
tree (`BadEight.avoid8_sel`), with the exact finite count of `six_floor`.  The free path is
`freeW m = bit (m − ⌊√m⌋²) of ⌊√m⌋`: at `m = J²` it starts with the low `n` bits of `J`, so every
`n`-bit word appears at arbitrarily late free positions (`freeW_word`).  `Q = 2^12` prepends a
12-bit prefix, so the free word at free position `k` sits in the odd 28-bit chunks of the
`56n`-bit word of `x` at digit `12 + 56k` (`qk_odd_chunk`), and distinct free words give distinct
values.  Each such value is recurrent once the position is late (`RecurrentComplexity.late_in`), so
no pigeonhole over the even (threat) chunks is needed.

The free path differs from listing all words in length order; any path in which every
finite word occurs arbitrarily late works the same way.

**Weight.**  A control of a proposed route, not a `√2` result.  Bad approximability (with a generic
constant, not `√2`'s Pell constants) and exponential recurrent factor complexity of `x` together
do not force a sixth recurring triple into `x, 3x, 5x` or `7x`.  The complexity is scoped to `x`
itself; nothing is claimed about the complexity of `3x, 5x, 7x`.  Every ingredient is in-repo; the
constants (`56`, the five) are those of this construction, not optimized.
-/

namespace NormalNumbers.SqrtTwoRoutes.BadComplexityControl

open NormalNumbers SchmidtGames TriplePin TwoFrequency PeriodicSound TripleCountFive
  RecurrentComplexity

/-! ## Words of a shifted block real -/

/-- A `2^q` denominator with an integer numerator part just shifts the orbit by `q`. -/
theorem orb_prefix (j₀ q m : ℕ) (t : ℝ) :
    orb (((j₀ : ℝ) + t) / 2 ^ q) (q + m) = orb t m := by
  unfold orb
  have h : (2 : ℝ) ^ (q + m) * ((j₀ + t) / 2 ^ q) = ((2 ^ m * j₀ : ℕ) : ℝ) + 2 ^ m * t := by
    rw [pow_add]; push_cast; field_simp
  rw [h, add_comm, Int.fract_add_natCast]

/-- The orbit of a block real at a block boundary is the shifted block real. -/
theorem orb_block {p : ℕ} {B : ℕ → ℕ} (hp : 1 ≤ p) (hB : ∀ j, B j + 2 ≤ 2 ^ p) (j : ℕ) :
    orb (blockReal p B) (p * j) = blockReal p (fun i => B (i + j)) := by
  obtain ⟨F, hF⟩ := blockReal_tail hp hB j
  unfold orb
  rw [pow_mul, hF, add_comm, Int.fract_add_natCast, Int.fract_eq_self]
  exact ⟨blockReal_nonneg, blockReal_lt_one hp (fun i => hB _)⟩

/-- The `p`-bit word at a block boundary is the block. -/
theorem qk_block {p : ℕ} {B : ℕ → ℕ} (hp : 1 ≤ p) (hB : ∀ j, B j + 2 ≤ 2 ^ p) (j₀ q j : ℕ) :
    qk (((j₀ : ℝ) + blockReal p B) / 2 ^ q) p (q + p * j) = B j := by
  unfold qk
  rw [orb_prefix, orb_block hp hB, Int.floor_toNat,
    floor_block hp (B := fun i => B (i + j)) (fun i => hB _), zero_add]

/-- **A middle chunk of a word**: the `b`-bit word at `n + a` is read off the `(a + b + c)`-bit
word at `n`. -/
theorem qk_mid (z : ℝ) (n a b c : ℕ) :
    qk z b (n + a) = qk z (a + b + c) n % 2 ^ (b + c) / 2 ^ c := by
  have e1 := EightBridge.floor_pow_split z n a (b + c)
  have e2 := EightBridge.floor_pow_split z (n + a) b c
  rw [← qk_cast, ← qk_cast, ← qk_cast] at e1 e2
  have e1' : qk z (a + (b + c)) n = 2 ^ (b + c) * qk z a n + qk z (b + c) (n + a) := by
    exact_mod_cast e1
  have e2' : qk z (b + c) (n + a) = 2 ^ c * qk z b (n + a) + qk z c (n + a + b) := by
    exact_mod_cast e2
  have l1 := qk_lt z (b + c) (n + a)
  have l2 := qk_lt z c (n + a + b)
  rw [show a + b + c = a + (b + c) by ring, e1', Nat.mul_add_mod, Nat.mod_eq_of_lt l1, e2',
    Nat.mul_add_div (by positivity), Nat.div_eq_of_lt l2, add_zero]

/-! ## A free path in which every finite word recurs -/

/-- Free bit `m`: bit `m − ⌊√m⌋²` of `⌊√m⌋`. -/
def freeW (m : ℕ) : Bool := Nat.testBit (Nat.sqrt m) (m - Nat.sqrt m * Nat.sqrt m)

/-- **Every `n`-bit word (the low bits of `c`) occurs in `freeW` at arbitrarily late
positions.** -/
theorem freeW_word (n c N : ℕ) : ∃ k ≥ N, ∀ i < n, freeW (k + i) = Nat.testBit c i := by
  set J := c + 2 ^ n * (N + n + 1)
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hJ : N + n + 1 ≤ J := by
    have : N + n + 1 ≤ 2 ^ n * (N + n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  refine ⟨J * J, le_trans (by omega) (Nat.le_mul_self J), fun i hi => ?_⟩
  have hs : Nat.sqrt (J * J + i) = J := Nat.sqrt_add_eq J (by omega)
  unfold freeW
  rw [hs, Nat.add_sub_cancel_left]
  have hm : J % 2 ^ n = c % 2 ^ n := by
    simp only [J]; rw [Nat.add_mul_mod_self_left]
  have h1 := Nat.testBit_mod_two_pow J n i
  have h2 := Nat.testBit_mod_two_pow c n i
  rw [hm] at h1
  simp only [hi, decide_true, Bool.true_and] at h1 h2
  rw [← h1, h2]

/-! ## The point -/

/-- The smaller of the two 28-bit return words of `six_floor`. -/
def U₀ : ℕ := 143795272
/-- The larger of the two 28-bit return words of `six_floor`. -/
def U₁ : ℕ := 152183880

/-- The physical blocks of the encoded free path. -/
noncomputable def blocks : ℕ → ℕ :=
  BlockTreeGeometry.blk U₀ U₁ (BadAlternating.enc (2 ^ 28) freeW)

/-- **The control point** `x = (1096 + t)/2^12`, `t` the block real of the encoded free path. -/
noncomputable def xC : ℝ := ((1096 : ℝ) + blockReal 28 blocks) / 2 ^ 12

theorem blocks_cases (k : ℕ) : blocks k = U₀ ∨ blocks k = U₁ := by
  unfold blocks BlockTreeGeometry.blk
  split_ifs <;> simp

theorem blocks_le (k : ℕ) : blocks k + 2 ≤ 2 ^ 28 := by
  rcases blocks_cases k with h | h <;> rw [h] <;> norm_num [U₀, U₁]

/-- Odd physical blocks carry the free bits. -/
theorem blocks_odd (k : ℕ) : blocks (2 * k + 1) = if freeW k then U₁ else U₀ := by
  unfold blocks BlockTreeGeometry.blk
  rw [BadAlternating.enc_odd]

theorem xC_bad : xC ∈ Bad := by
  have h := BadAlternating.xpt_enc_bad (p := 28) (U := U₀) (U' := U₁) (Q := 4096) (j₀ := 1096)
    (by norm_num) (by norm_num [U₀, U₁]) (by norm_num [U₁]) (by norm_num) freeW
  have h2 : (2 : ℝ) ^ 12 = 4096 := by norm_num
  unfold xC blocks
  rw [h2]
  simpa [BlockTreeGeometry.val] using h

/-- The 28-bit word of `xC` at the start of odd block `2(k + i) + 1`, as a chunk of the
`56n`-bit word at `12 + 56k`. -/
theorem qk_odd_chunk (n k i : ℕ) (hi : i < n) :
    (if freeW (k + i) then U₁ else U₀) =
      qk xC (56 * n) (12 + 56 * k) % 2 ^ (28 + 28 * (2 * n - 2 * i - 2)) /
        2 ^ (28 * (2 * n - 2 * i - 2)) := by
  have e := qk_mid xC (12 + 56 * k) (28 * (2 * i + 1)) 28 (28 * (2 * n - 2 * i - 2))
  rw [show 28 * (2 * i + 1) + 28 + 28 * (2 * n - 2 * i - 2) = 56 * n by omega,
    show 12 + 56 * k + 28 * (2 * i + 1) = 12 + 28 * (2 * (k + i) + 1) by ring] at e
  rw [← e, ← blocks_odd]
  have hq := qk_block (B := blocks) (by norm_num) blocks_le 1096 12 (2 * (k + i) + 1)
  rw [Nat.cast_ofNat] at hq
  exact hq.symm

/-- **Exponential recurrent complexity**: at least `2^n` distinct `56n`-bit words recur in
`xC`. -/
theorem complexity (n : ℕ) : 2 ^ n ≤ (recK xC (56 * n)).card := by
  classical
  obtain ⟨N, hN⟩ := late_in xC (56 * n)
  choose kf hkN hkw using fun c => freeW_word n c N
  set g : ℕ → ℕ := fun c => qk xC (56 * n) (12 + 56 * kf c)
  have hmaps : ∀ c ∈ Finset.range (2 ^ n), g c ∈ recK xC (56 * n) :=
    fun c _ => hN _ (by have := hkN c; omega)
  have hinj : Set.InjOn g (Finset.range (2 ^ n) : Set ℕ) := by
    intro c hc c' hc' hg
    have hc2 : c < 2 ^ n := Finset.mem_range.mp hc
    have hc2' : c' < 2 ^ n := Finset.mem_range.mp hc'
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · have e := qk_odd_chunk n (kf c) i hi
      have e' := qk_odd_chunk n (kf c') i hi
      have hgc : qk xC (56 * n) (12 + 56 * kf c) = qk xC (56 * n) (12 + 56 * kf c') := hg
      rw [hgc, ← e', hkw c i hi, hkw c' i hi] at e
      have hne : U₀ ≠ U₁ := by norm_num [U₀, U₁]
      cases h1 : Nat.testBit c i <;> cases h2 : Nat.testBit c' i <;> simp_all
    · have h1 : c < 2 ^ i := lt_of_lt_of_le hc2 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : c' < 2 ^ i := lt_of_lt_of_le hc2' (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have := Finset.card_le_card_of_injOn g hmaps hinj
  simpa using this

/-! ## The triple counts -/

/-- `six_floor`'s finite count: for `m ∈ {1,3,5,7}` at most five triples survive both walks. -/
theorem excluded_count : ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ),
    (triples.filter (fun w =>
      SmallTripleFloors.excluded 4096 1096 28 U₁ U₀ m w = false)).card ≤ 5 := by
  unfold U₀ U₁
  decide

/-- A triple excluded by both walks never occurs in `m xC`. -/
theorem never_of_excluded {m : ℕ} (hm : 0 < m) {w : List ℕ}
    (hw : SmallTripleFloors.excluded 4096 1096 28 U₁ U₀ m w = true) :
    ∀ n, ¬ OccursAt 2 ((m : ℝ) * xC) w n := by
  have hav := BadEight.avoid8_sel (Q := 4096) (j₀ := 1096) (p := 28) (U := U₀) (U' := U₁)
    (by norm_num) (by norm_num) blocks blocks_cases (by norm_num [U₀]) (by norm_num [U₁])
  have hx : xC = ((1096 : ℝ) + blockReal 28 blocks) / (4096 : ℕ) := by
    unfold xC; norm_num
  rw [hx]
  match w with
  | [a, b, c] =>
    obtain ⟨h1, h0⟩ := Bool.and_eq_true_iff.mp hw
    exact hav m _ hm h0 h1 a b c rfl
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact absurd hw (by simp [SmallTripleFloors.excluded])

theorem triples_le_five : ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), (recTriples ((m : ℝ) * xC)).card ≤ 5 := by
  intro m hM
  have hm : 0 < m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM; omega
  refine le_trans (Finset.card_le_card ?_) (excluded_count m hM)
  intro w hw
  obtain ⟨hw, hr⟩ := mem_recTriples.mp hw
  refine Finset.mem_filter.mpr ⟨hw, ?_⟩
  obtain ⟨n, _, hn⟩ := hr 0
  cases h : SmallTripleFloors.excluded 4096 1096 28 U₁ U₀ m w with
  | false => rfl
  | true => exact absurd hn (never_of_excluded hm h n)

/-- Some triple never occurs in `xC`: `xC` is not disjunctive. -/
theorem missing_triple : ∃ w ∈ triples, ∀ n, ¬ OccursAt 2 xC w n := by
  by_contra hno
  push Not at hno
  have hall : triples.filter (fun w =>
      SmallTripleFloors.excluded 4096 1096 28 U₁ U₀ 1 w = false) = triples := by
    refine Finset.filter_true_of_mem fun w hw => ?_
    cases h : SmallTripleFloors.excluded 4096 1096 28 U₁ U₀ 1 w with
    | false => rfl
    | true =>
      obtain ⟨n, hn⟩ := hno w hw
      exact absurd (by simpa using hn) (never_of_excluded one_pos h n)
  have h5 := excluded_count 1 (by simp)
  rw [hall] at h5
  have h8 : triples.card = 8 := by decide
  omega

/-! ## The control -/

/-- **Bad approximability and exponential recurrent complexity do not force a sixth recurring
triple.**  One `x ∈ Bad` such that each of `x, 3x, 5x, 7x` has at most five recurring triples (the
maximum over `x, 3x, 5x` being exactly five), some triple never occurs in `x`, and at least `2^n`
distinct `56n`-bit words recur in `x` for every `n`.  A control of a proposed route; nothing about
`√2`, and nothing about the complexity of `3x, 5x, 7x`. -/
theorem bad_complex_control : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧
    (∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), (recTriples ((m : ℝ) * x)).card ≤ 5) ∧
    (∃ m ∈ ({1, 3, 5} : Finset ℕ), (recTriples ((m : ℝ) * x)).card = 5) ∧
    (∃ w ∈ triples, ∀ n, ¬ OccursAt 2 x w n) ∧
    ∀ n, 2 ^ n ≤ (recK x (56 * n)).card := by
  have hirr := BadEscape.irrational_of_bad xC_bad
  refine ⟨xC, xC_bad, hirr, triples_le_five, ?_, missing_triple, complexity⟩
  obtain ⟨m, hm, h5⟩ := five_recurrent xC hirr
  have hm' : m ∈ ({1, 3, 5, 7} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
  exact ⟨m, hm, le_antisymm (triples_le_five m hm') h5⟩

end NormalNumbers.SqrtTwoRoutes.BadComplexityControl
