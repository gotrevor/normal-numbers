/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BadEight
import NormalNumbers.SqrtTwoRoutes.MultPhase

/-!
# Every core word is individually necessary, even among badly approximable numbers

`FourPalindromes.core_iff` says: all `2^K` words of width `K >= 3` recur in a number iff the
`2^K - 4` CORE words recur (all words except `1`, `2^(K-1) - 1`, `2^(K-1)`, `2^K - 2`, the four ways
of entering and leaving the constant states).  Here each core word is shown to be individually
NEEDED: for every `K` in `{3, 4, 5}` and every core word `w` there is a BADLY APPROXIMABLE `x` whose
recurring width-`K` words are exactly all words except `w`.

* Construction: in the de Bruijn graph on `(K-1)`-bit states delete the edge `w`; from a constant
  root `rho` whose loop survives, two closed walks of the same length `p` traverse every
  surviving edge (cover then loop, loop then cover).  Their bits `U`, `U'` are the two blocks of
  `BadEight.badSelP p U U'`, and `x = blockReal p (badSelP p U U')`.
* `okB` (decidable): the block ends with `rho`; no window of `rho ++ U` spells `w`; every other
  word occurs in `rho ++ U`.
* **`single_word`**: from `okB` for both blocks, `x` is badly approximable, `w` never occurs at
  any start `n >= p`, and every other width-`K` word occurs at arbitrarily late starts.
* `table_ok`, `table_complete` (kernel): 44 instances, one for each core word at `K = 3, 4, 5`.
* **`exact_missing`**: the resulting statement for every core word.

Generator and teeth: `experiments/trio_components/single_word_gen.py` (all 44 constructions pass
an independent string check; the twelve excluded transition words all fail the construction, as
`core_iff` requires).

Weight.  The core list of `core_iff` is minimal word by word: no proper sub-list forces full
width-`K` coverage of one number, even with bad approximability.  Scope: single words on a single
number; no claim about joint implications across the trio.  Nothing about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SingleWordBA

open NormalNumbers TriplePin PeriodicSound PowThreeCells MultPhase BadEscape BadEight SchmidtGames

/-- Bit `s` of `rho ++ U` (`rho` has `K - 1` bits, `U` has `p`). -/
def e (p K ρ U s : ℕ) : ℕ := if s < K - 1 then bitP (K - 1) ρ s else bitP p U (s - (K - 1))

/-- The block check. -/
def okB (p K ρ U w : ℕ) : Bool :=
  (List.range (K - 1)).all (fun i => bitP p U (p - (K - 1) + i) == bitP (K - 1) ρ i) &&
  (List.range p).all (fun s => (List.range K).any (fun i => e p K ρ U (s + i) != wk K w i)) &&
  (List.range (2 ^ K)).all (fun v => v == w ||
    (List.range p).any (fun s => (List.range K).all (fun i => e p K ρ U (s + i) == wk K v i)))

theorem okB_spec {p K ρ U w : ℕ} (h : okB p K ρ U w = true) :
    (∀ i < K - 1, bitP p U (p - (K - 1) + i) = bitP (K - 1) ρ i) ∧
    (∀ s < p, ∃ i < K, e p K ρ U (s + i) ≠ wk K w i) ∧
    (∀ v < 2 ^ K, v ≠ w → ∃ s < p, ∀ i < K, e p K ρ U (s + i) = wk K v i) := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun s hs => ?_, fun v hv hvw => ?_⟩
  · obtain ⟨i, hi, hne⟩ := h2 s hs
    exact ⟨i, hi, hne⟩
  · rcases h3 v hv with h | ⟨s, hs, hall⟩
    · exact absurd h hvw
    · exact ⟨s, hs, hall⟩

section
variable {p K ρ U U' w : ℕ}

/-- **One badly approximable number missing exactly the word `w`.** -/
theorem single_word (hK : 1 ≤ K) (hp : K ≤ p) (hp2 : 2 ≤ p) (hU : U + 2 ≤ 2 ^ p)
    (hU' : U' + 2 ≤ 2 ^ p) (hne : U ≠ U') (okU : okB p K ρ U w = true)
    (okU' : okB p K ρ U' w = true) :
    blockReal p (badSelP p U U') ∈ Bad ∧
    (∀ n ≥ p, ¬ ∀ i < K, dg (blockReal p (badSelP p U U')) (n + i) = wk K w i) ∧
    (∀ v < 2 ^ K, v ≠ w → ∀ N, ∃ n ≥ N,
      ∀ i < K, dg (blockReal p (badSelP p U U')) (n + i) = wk K v i) := by
  set B := badSelP p U U' with hBd
  set x := blockReal p B
  have hB : ∀ k, B k + 2 ≤ 2 ^ p := fun k => by
    rcases badSelP_cases p U U' k with h | h <;> rw [hBd, h] <;> assumption
  have hok : ∀ k, okB p K ρ (B k) w = true := fun k => by
    rcases badSelP_cases p U U' k with h | h <;> rw [hBd, h] <;> assumption
  have hdig : ∀ k r, r < p → dg x (p * k + r) = bitP p (B k) r := fun k r hr => by
    rw [dg_blockReal (by omega) hB k r hr]; rfl
  -- the digits around block `k >= 1` are `rho ++ B k`
  have hE : ∀ k, 1 ≤ k → ∀ s < p + (K - 1), dg x (p * k + s - (K - 1)) = e p K ρ (B k) s := by
    intro k hk s hs
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold e
    by_cases hsK : s < K - 1
    · rw [if_pos hsK, show p * (k' + 1) + s - (K - 1) = p * k' + (p - (K - 1) + s) by
        rw [Nat.mul_succ]; omega, hdig k' _ (by omega)]
      exact (okB_spec (hok k')).1 s hsK
    · rw [if_neg hsK, show p * (k' + 1) + s - (K - 1) = p * (k' + 1) + (s - (K - 1)) by omega,
        hdig _ _ (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · have := bad_point (Q := 1) (j₀ := 0) (p := p) (U := U) (U' := U') (by norm_num) hp2 hne
    simpa using this
  · intro n hn hall
    set m := n + (K - 1)
    have hm := Nat.div_add_mod m p
    have hk : 1 ≤ m / p := (Nat.one_le_div_iff (by omega)).2 (by omega)
    have hs : m % p < p := Nat.mod_lt _ (by omega)
    obtain ⟨i, hi, hne⟩ := (okB_spec (hok (m / p))).2.1 (m % p) hs
    apply hne
    rw [← hE (m / p) hk (m % p + i) (by omega), ← hall i hi]
    congr 1
    omega
  · intro v hv hvw N
    obtain ⟨s, hs, hall⟩ := (okB_spec (hok (N + 1))).2.2 v hv hvw
    have hpN : N ≤ p * N := Nat.le_mul_of_pos_left N (by omega)
    have hpk : p * (N + 1) = p * N + p := by ring
    refine ⟨p * (N + 1) + s - (K - 1), by omega, fun i hi => ?_⟩
    rw [← hall i hi, ← hE (N + 1) (by omega) (s + i) (by omega)]
    congr 1
    omega

end

/-! ## The 44 instances -/

/-- `(K, w, p, rho, U, U')`. -/
def table : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3,0,7,3,39,83),(3,2,9,0,472,236),(3,5,9,0,312,156),(3,7,7,0,88,44),(4,0,21,7,931119,1514135),
   (4,2,24,0,16135472,8067736),(4,3,22,0,3097776,1548888),(4,4,24,0,16132912,8066456),
   (4,5,21,0,2016464,1008232),(4,6,21,0,2024080,1012040),(4,9,17,0,126032,63016),
   (4,10,21,0,2016656,1008328),(4,11,20,0,1003824,501912),(4,12,22,0,4040848,2020424),
   (4,13,23,0,7909968,3954984),(4,15,19,0,483984,241992),(5,0,39,15,246563150175,398159482031),
   (5,2,44,0,16464360985376,8232180492688),(5,3,44,0,12868350960224,6434175480112),
   (5,4,40,0,804297985120,402148992560),(5,5,50,0,595876930573984,297938465286992),
   (5,6,41,0,1608595916128,804297958064),(5,7,40,0,804285459424,402142729712),
   (5,8,44,0,12870392792416,6435196396208),(5,9,45,0,25737533609568,12868766804784),
   (5,10,41,0,1608595901792,804297950896),(5,11,45,0,22247474750304,11123737375152),
   (5,12,41,0,1608595908832,804297954416),(5,13,44,0,12859653870240,6429826935120),
   (5,14,40,0,819549332128,409774666064),(5,17,40,0,804297949856,402148974928),
   (5,18,40,0,804298040992,402149020496),(5,19,40,0,804297944160,402148972080),
   (5,20,48,0,205985699436832,102992849718416),(5,21,37,0,100537243808,50268621904),
   (5,22,44,0,12911805018784,6455902509392),(5,23,43,0,6262552130208,3131276065104),
   (5,24,42,0,3217191807520,1608595903760),(5,25,47,0,102950117251680,51475058625840),
   (5,26,53,0,6596592542044832,3298296271022416),(5,27,44,0,12790184685920,6395092342960),
   (5,28,40,0,804298311264,402149155632),(5,29,43,0,6358639104672,3179319552336),
   (5,31,38,0,201074041504,100537020752)]

def rowOK (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (K, w, p, ρ, U, U') := d
  decide (1 ≤ K) && decide (K ≤ p) && decide (2 ≤ p) && decide (U + 2 ≤ 2 ^ p) &&
    decide (U' + 2 ≤ 2 ^ p) && decide (U ≠ U') && okB p K ρ U w && okB p K ρ U' w

theorem table_ok : table.all rowOK = true := by decide +kernel

/-- The core words of width `K`: all but the four transition words. -/
def core (K : ℕ) : List ℕ :=
  (List.range (2 ^ K)).filter fun w => !([1, 2 ^ (K - 1) - 1, 2 ^ (K - 1), 2 ^ K - 2].contains w)

theorem core_card : (core 3).length = 4 ∧ (core 4).length = 12 ∧ (core 5).length = 28 := by
  decide

theorem table_complete : ∀ K ∈ [3, 4, 5], ∀ w ∈ core K, ∃ d ∈ table, d.1 = K ∧ d.2.1 = w := by
  decide +kernel

/-- **Each core word is individually necessary** (`K = 3, 4, 5`): a badly approximable `x`
whose recurring width-`K` words are exactly all words except `w`. -/
theorem exact_missing (K : ℕ) (hK : K ∈ [3, 4, 5]) (w : ℕ) (hw : w ∈ core K) :
    ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧ (∃ M, ∀ n ≥ M, ¬ ∀ i < K, dg x (n + i) = wk K w i) ∧
      ∀ v < 2 ^ K, v ≠ w → ∀ N, ∃ n ≥ N, ∀ i < K, dg x (n + i) = wk K v i := by
  obtain ⟨⟨K', w', p, ρ, U, U'⟩, hd, rfl, rfl⟩ := table_complete K hK w hw
  have hr := List.all_eq_true.1 table_ok _ hd
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hr
  obtain ⟨hb, hav, hrec⟩ := single_word h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨_, hb, irrational_of_bad hb, ⟨p, hav⟩, hrec⟩

end NormalNumbers.SqrtTwoRoutes.SingleWordBA
