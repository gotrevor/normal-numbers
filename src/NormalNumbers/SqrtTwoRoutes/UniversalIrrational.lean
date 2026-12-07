/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.UniversalEscapeWord
import NormalNumbers.SqrtTwoRoutes.PowThreeCells
import NormalNumbers.SqrtTwoRoutes.BadAlternating

/-!
# Irrational controls: no word of length at most 7 forces the trio, even for irrational `x`

`UniversalEscapeWord.no_short_real` uses rational witnesses `a / 255`.  Here every witness is
irrational (the sharpness statement, kept separate).

For each 7-bit word `u` (`ctls`, kernel-checked by `ctl_ok`, `ctl_cover`): a start cell `j₀`, a key
`w`, and two distinct closed walks `U ≠ U'` of the same length `p ∈ {8, 16}` from `j₀` in the
allowed graph of `w`; `U` is the `a / 255` cycle of `u` repeated.  The powers-of-two selector
(`DiophantineControl.pow2_aperiodic`) between `U` and `U'` gives `t = blockReal p (sel …)`,
irrational by `PowThreeCells.sel_irrational_p`, and `x = (j₀ + t) / 120` follows the walks cell by
cell (`cell_eq_path`, `PowThreeCells.orb_eq_pathQ`; `walk_blocks`).  So `x` never hits `w`
(`¬ FullRecurrent x`), and every `U` block reads `u` (`u_recurs`).

* **`no_seven_irrational`**, **`no_short_irrational`**: for every `L ≤ 7` and every `L`-bit word
  there is an IRRATIONAL `x` in which the word recurs and `FullRecurrent x` fails.  With
  `UniversalEscapeWord.universal_word`, length 8 is sharp for the universal implication under an
  irrational-only premise as well.

* **`no_short_bad`**: the same with a BADLY APPROXIMABLE witness (`SchmidtGames.Bad`).  Per word
  (`bctls`, `bctl_ok`, `bctl_cover`): two closed walks `U < U'` of length 16 whose first 7 cells
  agree, so BOTH blocks read `u` at their start and any block sequence works
  (`bad_control`); the sequence is `BadAlternating.enc`, and `xpt_enc_bad` makes
  `(j₀ + val) / 120` badly approximable.  (A frame route reaches the same
  conclusion with blocks of length 8 to 10 and no walks.)

**Weight.**  A sharpness statement about the trio reduction; nothing about `√2`.  The length-8
threshold cannot be lowered using only bounded partial quotients, a property `√2` shares with
every quadratic irrational.
-/

namespace NormalNumbers.SqrtTwoRoutes.UniversalIrrational

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock DiophantineControl
  PowThreeCells
open DepthOneKeys (allowed cell_bounds)
open TrioMaximalComponents (Key FullRecurrent not_hit_of_allowed)
open UniversalEscapeWord (bits prefix_ok occurs_prefix)

/-- The walk of `W` returns to `j₀` and visits only cells allowed by `w`. -/
def walkOK (j₀ p W : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  walkQ 120 j₀ p W p == j₀ && (List.range p).all fun r => allowed w (walkQ 120 j₀ p W r)

theorem walkOK_spec {j₀ p W : ℕ} {w : ℕ × ℕ × ℕ} (h : walkOK j₀ p W w = true) :
    walkQ 120 j₀ p W p = j₀ ∧ ∀ r < p, allowed w (walkQ 120 j₀ p W r) = true := by
  unfold walkOK at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun r hr => h.2 r (List.mem_range.2 hr)⟩

/-- The cells of `(j₀ + t) / 120` are the digit path of `t`. -/
theorem cell_eq_path {j₀ : ℕ} (hj : j₀ < 120) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    DepthOneKeys.cell ((j₀ + t) / 120) n = pathQ 120 j₀ t n := by
  have key := orb_eq_pathQ (Q := 120) hj ht0 ht1 n
  push_cast at key
  unfold DepthOneKeys.cell
  have e : (120 : ℝ) * Int.fract (2 ^ n * ((j₀ + t) / 120)) = pathQ 120 j₀ t n + orb t n := key
  rw [e, add_comm, Nat.floor_add_natCast (orb_nonneg t n),
    Nat.floor_eq_zero.mpr (orb_lt_one t n), zero_add]

/-- Along the block sequence the path is the block walks. -/
theorem walk_blocks {j₀ p : ℕ} (hp : 1 ≤ p) {B : ℕ → ℕ} (hB : ∀ k, B k + 2 ≤ 2 ^ p)
    {w : ℕ × ℕ × ℕ} (hc : ∀ k, walkOK j₀ p (B k) w = true) :
    ∀ k, (∀ r, r ≤ p → pathQ 120 j₀ (blockReal p B) (p * k + r) = walkQ 120 j₀ p (B k) r) ∧
      pathQ 120 j₀ (blockReal p B) (p * k) = j₀ := by
  set t := blockReal p B
  have hdig : ∀ k r, r < p → dg t (p * k + r) = bitP p (B k) r := by
    intro k r hr
    rw [dg_blockReal hp hB k r hr]; rfl
  intro k
  induction k with
  | zero =>
    have h0 : pathQ 120 j₀ t 0 = j₀ := rfl
    refine ⟨fun r hr => ?_, h0⟩
    induction r with
    | zero => show pathQ 120 j₀ t (p * 0 + 0) = j₀; simpa using h0
    | succ r ihr =>
      show stepQ 120 (pathQ 120 j₀ t (p * 0 + r)) (dg t (p * 0 + r)) =
        stepQ 120 (walkQ 120 j₀ p (B 0) r) _
      rw [ihr (by omega), hdig 0 r (by omega)]
  | succ k ih =>
    have hstart : pathQ 120 j₀ t (p * (k + 1)) = j₀ := by
      have := ih.1 p le_rfl
      rw [show p * k + p = p * (k + 1) by ring] at this
      rw [this]
      exact (walkOK_spec (hc k)).1
    refine ⟨fun r hr => ?_, hstart⟩
    induction r with
    | zero => show pathQ 120 j₀ t (p * (k + 1) + 0) = j₀; simpa using hstart
    | succ r ihr =>
      show stepQ 120 (pathQ 120 j₀ t (p * (k + 1) + r)) (dg t (p * (k + 1) + r))
        = stepQ 120 (walkQ 120 j₀ p (B (k + 1)) r) _
      rw [ihr (by omega), hdig (k + 1) r (by omega)]

theorem not_pow2 (N : ℕ) : ¬ IsPow2 (2 * N + 3) := by
  rintro ⟨i, hi⟩
  cases i with
  | zero => simp at hi
  | succ i => rw [pow_succ] at hi; omega

/-- **An irrational avoider from two return blocks**, reading the first block's cells at every
non-power-of-two block. -/
theorem escape_irrational {j₀ p U U' : ℕ} {w : ℕ × ℕ × ℕ} (hk : Key w) (hj : j₀ < 120)
    (hp : 1 ≤ p) (hne : U ≠ U') (hU : U + 2 ≤ 2 ^ p) (hU' : U' + 2 ≤ 2 ^ p)
    (cU : walkOK j₀ p U w = true) (cU' : walkOK j₀ p U' w = true) :
    ∃ x : ℝ, Irrational x ∧ ¬ FullRecurrent x ∧
      ∀ N, ∀ r ≤ p, DepthOneKeys.cell x (p * (2 * N + 3) + r) = walkQ 120 j₀ p U r := by
  set B : ℕ → ℕ := sel IsPow2 U U' with hBdef
  have hB : ∀ k, B k + 2 ≤ 2 ^ p := fun k => by
    rcases sel_cases IsPow2 U U' k with h | h <;> rw [hBdef, h] <;> omega
  have hcB : ∀ k, walkOK j₀ p (B k) w = true := fun k => by
    rcases sel_cases IsPow2 U U' k with h | h <;> rw [hBdef, h] <;> assumption
  set t := blockReal p B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one hp hB
  have hirr : Irrational t := sel_irrational_p hp pow2_aperiodic hne hU hU'
  have hwalk := walk_blocks hp hB hcB
  refine ⟨(j₀ + t) / 120, ?_, ?_, ?_⟩
  · have h1 : Irrational ((j₀ : ℝ) + t) := by simpa [add_comm] using hirr.add_natCast j₀
    simpa using h1.div_natCast (m := 120) (by norm_num)
  · intro hf
    obtain ⟨n, -, hhit⟩ := hf w hk 0
    apply not_hit_of_allowed hk _ hhit
    rw [cell_eq_path hj ht0 ht1]
    have hn : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    rw [hn, (hwalk (n / p)).1 (n % p) (Nat.mod_lt _ (by omega)).le]
    exact (walkOK_spec (hcB (n / p))).2 (n % p) (Nat.mod_lt _ (by omega))
  · intro N r hr
    rw [cell_eq_path hj ht0 ht1, (hwalk _).1 r hr]
    simp only [B, sel, if_neg (not_pow2 N)]

/-- One irrational control. -/
structure Ctl where
  u : ℕ
  j₀ : ℕ
  p : ℕ
  w : ℕ × ℕ × ℕ
  U : ℕ
  U' : ℕ

/-- The 128 controls. -/
def ctls : List Ctl := [
  ⟨0, 0, 8, (3, 2, 3), 120, 240⟩,
  ⟨1, 0, 8, (3, 2, 3), 240, 0⟩,
  ⟨2, 1, 16, (3, 2, 3), 57825, 57345⟩,
  ⟨3, 3, 8, (5, 7, 7), 75, 195⟩,
  ⟨4, 3, 8, (5, 7, 7), 195, 75⟩,
  ⟨5, 5, 8, (7, 3, 2), 45, 165⟩,
  ⟨6, 6, 16, (7, 0, 3), 7710, 30⟩,
  ⟨7, 6, 16, (2, 3, 5), 38550, 36870⟩,
  ⟨8, 7, 8, (5, 7, 7), 135, 15⟩,
  ⟨9, 8, 8, (5, 0, 0), 240, 0⟩,
  ⟨10, 9, 8, (3, 2, 7), 225, 105⟩,
  ⟨11, 10, 16, (7, 3, 0), 23130, 90⟩,
  ⟨12, 11, 16, (5, 0, 0), 50115, 32835⟩,
  ⟨13, 12, 16, (7, 0, 3), 15420, 60⟩,
  ⟨14, 13, 16, (2, 3, 5), 11565, 8205⟩,
  ⟨15, 14, 8, (2, 0, 0), 150, 30⟩,
  ⟨16, 15, 8, (3, 2, 7), 15, 135⟩,
  ⟨17, 16, 8, (5, 0, 0), 120, 0⟩,
  ⟨18, 17, 8, (7, 0, 0), 105, 225⟩,
  ⟨19, 17, 8, (7, 0, 0), 225, 105⟩,
  ⟨20, 19, 8, (3, 0, 0), 75, 195⟩,
  ⟨21, 19, 8, (3, 0, 0), 195, 75⟩,
  ⟨22, 20, 8, (7, 5, 0), 180, 60⟩,
  ⟨23, 22, 16, (0, 2, 0), 7710, 30⟩,
  ⟨24, 23, 8, (5, 0, 0), 15, 135⟩,
  ⟨25, 23, 8, (5, 0, 0), 135, 15⟩,
  ⟨26, 24, 8, (7, 0, 3), 120, 240⟩,
  ⟨27, 25, 16, (0, 0, 3), 57825, 47025⟩,
  ⟨28, 26, 16, (2, 3, 5), 23130, 42330⟩,
  ⟨29, 27, 16, (0, 2, 3), 50115, 49155⟩,
  ⟨30, 28, 16, (0, 0, 5), 46260, 32820⟩,
  ⟨31, 29, 8, (2, 0, 2), 45, 165⟩,
  ⟨32, 30, 8, (3, 2, 7), 30, 150⟩,
  ⟨33, 31, 16, (7, 0, 3), 34695, 32775⟩,
  ⟨34, 32, 8, (3, 0, 0), 120, 0⟩,
  ⟨35, 32, 8, (5, 0, 0), 240, 0⟩,
  ⟨36, 34, 8, (0, 0, 0), 90, 210⟩,
  ⟨37, 34, 8, (0, 0, 0), 210, 90⟩,
  ⟨38, 35, 16, (5, 0, 0), 50115, 46995⟩,
  ⟨39, 37, 16, (0, 0, 5), 11565, 8205⟩,
  ⟨40, 38, 8, (3, 0, 0), 30, 150⟩,
  ⟨41, 38, 8, (3, 0, 0), 150, 30⟩,
  ⟨42, 39, 8, (7, 0, 7), 135, 15⟩,
  ⟨43, 40, 8, (0, 2, 0), 240, 0⟩,
  ⟨44, 41, 8, (7, 5, 0), 105, 225⟩,
  ⟨45, 42, 8, (0, 5, 5), 210, 90⟩,
  ⟨46, 43, 16, (0, 2, 0), 50115, 49155⟩,
  ⟨47, 44, 8, (0, 2, 0), 60, 180⟩,
  ⟨48, 45, 8, (7, 3, 2), 165, 45⟩,
  ⟨49, 46, 16, (5, 0, 0), 7710, 50190⟩,
  ⟨50, 47, 8, (7, 7, 0), 15, 135⟩,
  ⟨51, 48, 8, (0, 2, 3), 120, 0⟩,
  ⟨52, 48, 8, (7, 0, 3), 240, 0⟩,
  ⟨53, 50, 8, (7, 3, 5), 90, 210⟩,
  ⟨54, 51, 8, (0, 7, 7), 75, 195⟩,
  ⟨55, 51, 8, (0, 7, 7), 195, 75⟩,
  ⟨56, 52, 16, (2, 3, 5), 46260, 32820⟩,
  ⟨57, 54, 16, (0, 0, 3), 7710, 49350⟩,
  ⟨58, 55, 8, (0, 2, 7), 15, 135⟩,
  ⟨59, 55, 8, (0, 2, 7), 135, 15⟩,
  ⟨60, 56, 8, (0, 2, 0), 240, 0⟩,
  ⟨61, 57, 8, (0, 0, 7), 105, 225⟩,
  ⟨62, 58, 16, (2, 0, 0), 23130, 60930⟩,
  ⟨63, 59, 16, (0, 0, 0), 50115, 32835⟩,
  ⟨64, 60, 16, (3, 2, 3), 15420, 61500⟩,
  ⟨65, 61, 16, (2, 3, 5), 42405, 38325⟩,
  ⟨66, 62, 8, (7, 7, 0), 150, 30⟩,
  ⟨67, 63, 16, (7, 0, 3), 3855, 61455⟩,
  ⟨68, 64, 8, (5, 0, 0), 120, 0⟩,
  ⟨69, 64, 8, (3, 0, 0), 240, 0⟩,
  ⟨70, 65, 16, (5, 0, 0), 57825, 46905⟩,
  ⟨71, 67, 16, (2, 0, 0), 19275, 75⟩,
  ⟨72, 68, 8, (7, 0, 0), 60, 180⟩,
  ⟨73, 68, 8, (7, 0, 0), 180, 60⟩,
  ⟨74, 69, 8, (0, 0, 2), 165, 45⟩,
  ⟨75, 71, 16, (0, 2, 0), 3855, 57375⟩,
  ⟨76, 71, 16, (5, 0, 0), 34695, 32775⟩,
  ⟨77, 72, 8, (0, 0, 3), 240, 0⟩,
  ⟨78, 73, 16, (0, 2, 3), 57825, 57345⟩,
  ⟨79, 74, 8, (0, 0, 5), 90, 210⟩,
  ⟨80, 75, 8, (7, 5, 7), 195, 75⟩,
  ⟨81, 76, 16, (3, 0, 0), 15420, 60⟩,
  ⟨82, 77, 8, (0, 2, 2), 45, 165⟩,
  ⟨83, 78, 8, (0, 0, 7), 150, 30⟩,
  ⟨84, 79, 8, (7, 0, 7), 15, 135⟩,
  ⟨85, 80, 8, (0, 2, 0), 120, 240⟩,
  ⟨86, 81, 8, (0, 5, 7), 105, 225⟩,
  ⟨87, 81, 8, (0, 5, 7), 225, 105⟩,
  ⟨88, 82, 16, (7, 3, 0), 53970, 53250⟩,
  ⟨89, 84, 16, (0, 2, 3), 15420, 49980⟩,
  ⟨90, 85, 8, (0, 3, 5), 45, 165⟩,
  ⟨91, 85, 8, (0, 3, 5), 165, 45⟩,
  ⟨92, 87, 8, (0, 7, 7), 15, 135⟩,
  ⟨93, 87, 8, (0, 7, 7), 135, 15⟩,
  ⟨94, 88, 8, (0, 2, 0), 120, 0⟩,
  ⟨95, 89, 8, (0, 2, 0), 225, 105⟩,
  ⟨96, 90, 8, (2, 3, 5), 210, 90⟩,
  ⟨97, 91, 16, (7, 3, 0), 19275, 16395⟩,
  ⟨98, 92, 16, (5, 0, 0), 15420, 56220⟩,
  ⟨99, 93, 16, (2, 0, 0), 42405, 32805⟩,
  ⟨100, 94, 16, (5, 0, 0), 7710, 30⟩,
  ⟨101, 95, 8, (0, 2, 0), 135, 15⟩,
  ⟨102, 96, 8, (0, 0, 3), 120, 0⟩,
  ⟨103, 96, 8, (0, 2, 3), 240, 0⟩,
  ⟨104, 97, 16, (7, 0, 3), 57825, 57345⟩,
  ⟨105, 99, 8, (0, 0, 7), 75, 195⟩,
  ⟨106, 100, 8, (0, 5, 7), 60, 180⟩,
  ⟨107, 100, 8, (0, 5, 7), 180, 60⟩,
  ⟨108, 102, 8, (0, 7, 7), 30, 150⟩,
  ⟨109, 102, 8, (0, 7, 7), 150, 30⟩,
  ⟨110, 103, 8, (0, 0, 7), 135, 15⟩,
  ⟨111, 104, 8, (0, 0, 0), 240, 0⟩,
  ⟨112, 105, 8, (2, 7, 7), 105, 225⟩,
  ⟨113, 106, 16, (2, 0, 0), 53970, 48570⟩,
  ⟨114, 107, 16, (0, 2, 0), 50115, 32835⟩,
  ⟨115, 108, 16, (0, 0, 3), 15420, 60⟩,
  ⟨116, 109, 16, (0, 0, 5), 42405, 32805⟩,
  ⟨117, 110, 8, (0, 2, 0), 30, 150⟩,
  ⟨118, 111, 16, (0, 2, 3), 3855, 61455⟩,
  ⟨119, 112, 8, (0, 0, 0), 120, 0⟩,
  ⟨120, 113, 16, (2, 0, 0), 26985, 61185⟩,
  ⟨121, 113, 16, (0, 2, 0), 57825, 49185⟩,
  ⟨122, 114, 8, (0, 0, 5), 210, 90⟩,
  ⟨123, 116, 8, (2, 0, 0), 60, 180⟩,
  ⟨124, 116, 8, (2, 0, 0), 180, 60⟩,
  ⟨125, 118, 16, (0, 0, 0), 7710, 60870⟩,
  ⟨126, 119, 8, (0, 0, 0), 15, 135⟩,
  ⟨127, 119, 8, (0, 0, 0), 135, 15⟩]

/-- One control checks out. -/
def ctlOK (q : Ctl) : Bool :=
  decide (q.j₀ < 120) && decide (7 ≤ q.p) && decide (q.w.1 < 8) && decide (q.w.2.1 < 8) &&
    decide (q.w.2.2 < 8) && q.U != q.U' && decide (q.U + 2 ≤ 2 ^ q.p) &&
    decide (q.U' + 2 ≤ 2 ^ q.p) && walkOK q.j₀ q.p q.U q.w && walkOK q.j₀ q.p q.U' q.w &&
    (List.range 7).all fun r => walkQ 120 q.j₀ q.p q.U r / 60 == (bits q.u 7).getD r 0

theorem ctl_ok : ctls.all ctlOK = true := by decide +kernel

theorem ctl_cover : (List.range 128).all (fun u => ctls.any (·.u == u)) = true := by
  decide +kernel

/-- **No 7-bit word forces the full trio, even for irrational `x`.** -/
theorem no_seven_irrational (u : ℕ) (hu : u < 128) : ∃ x : ℝ, Irrational x ∧
    (∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x (bits u 7) n) ∧ ¬ FullRecurrent x := by
  obtain ⟨q, hq, hqu⟩ :=
    List.any_eq_true.1 (List.all_eq_true.1 ctl_cover u (List.mem_range.2 hu))
  have hok := List.all_eq_true.1 ctl_ok q hq
  simp only [ctlOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hj, hp7⟩, h1⟩, h3⟩, h5⟩, hne⟩, hU⟩, hU'⟩, cU⟩, cU'⟩, hdig⟩ := hok
  have hqu' : q.u = u := by simpa using hqu
  obtain ⟨x, hirr, hnf, hcell⟩ :=
    escape_irrational ⟨h1, h3, h5⟩ hj (by omega) hne hU hU' cU cU'
  refine ⟨x, hirr, fun N => ⟨q.p * (2 * N + 3), by nlinarith, fun j hj7 => ?_⟩, hnf⟩
  have hj' : j < 7 := by simpa [bits] using hj7
  show dg x (q.p * (2 * N + 3) + j) = _
  subst hqu'
  rw [DepthOneKeys.dg_cell, hcell N j (by omega)]
  have := List.all_eq_true.1 hdig j (List.mem_range.2 hj')
  rw [beq_iff_eq] at this
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj7, Option.getD_some]

/-- **No word of length at most 7 forces the full trio, even for irrational `x`.** -/
theorem no_short_irrational (L u : ℕ) (hL : L ≤ 7) (hu : u < 2 ^ L) : ∃ x : ℝ, Irrational x ∧
    (∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x (bits u L) n) ∧ ¬ FullRecurrent x := by
  have hpre := List.all_eq_true.1 (List.all_eq_true.1 prefix_ok L (List.mem_range.2 (by omega)))
    u (List.mem_range.2 hu)
  have hu7 : u * 2 ^ (7 - L) < 128 := by
    calc u * 2 ^ (7 - L) < 2 ^ L * 2 ^ (7 - L) := Nat.mul_lt_mul_of_pos_right hu (by positivity)
      _ = 128 := by rw [← pow_add, show L + (7 - L) = 7 by omega]; norm_num
  obtain ⟨x, hirr, hrec, hnf⟩ := no_seven_irrational _ hu7
  refine ⟨x, hirr, fun N => ?_, hnf⟩
  obtain ⟨n, hn, ho⟩ := hrec N
  exact ⟨n, hn, occurs_prefix (List.isPrefixOf_iff_prefix.1 hpre) ho⟩

/-! ## Badly approximable controls -/

/-- **A badly approximable avoider reading `u` at every block**: two closed walks `U < U'` of length
`p` whose first `7` cells agree. -/
theorem bad_control {j₀ p U U' : ℕ} {w : ℕ × ℕ × ℕ} (hk : Key w) (hj : j₀ < 120) (hp : 8 ≤ p)
    (hlt : U < U') (hU' : U' + 2 ≤ 2 ^ p) (cU : walkOK j₀ p U w = true)
    (cU' : walkOK j₀ p U' w = true)
    (hpre : ∀ r < 7, walkQ 120 j₀ p U' r / 60 = walkQ 120 j₀ p U r / 60) :
    ∃ x ∈ SchmidtGames.Bad, ¬ FullRecurrent x ∧
      ∀ N, ∀ r < 7, DepthOneKeys.cell x (p * N + r) / 60 = walkQ 120 j₀ p U r / 60 := by
  set f : ℕ → Bool := BadAlternating.enc (2 ^ p) (fun _ => false)
  set B : ℕ → ℕ := BlockTreeGeometry.blk U U' f with hBdef
  have hBc : ∀ k, B k = U ∨ B k = U' := fun k => by
    simp only [hBdef, BlockTreeGeometry.blk]; split_ifs <;> simp
  have hB : ∀ k, B k + 2 ≤ 2 ^ p := fun k => by rcases hBc k with h | h <;> rw [h] <;> omega
  have hcB : ∀ k, walkOK j₀ p (B k) w = true := fun k => by
    rcases hBc k with h | h <;> rw [h] <;> assumption
  have hp1 : 1 ≤ p := by omega
  set t := blockReal p B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one hp1 hB
  have hwalk := walk_blocks hp1 hB hcB
  refine ⟨(j₀ + t) / 120, ?_, ?_, ?_⟩
  · have := BadAlternating.xpt_enc_bad (Q := 120) (j₀ := j₀) (by omega) hlt hU' (by norm_num)
      (fun _ => false)
    simpa [BlockTreeGeometry.val] using this
  · intro hf
    obtain ⟨n, -, hhit⟩ := hf w hk 0
    apply not_hit_of_allowed hk _ hhit
    rw [cell_eq_path hj ht0 ht1]
    have hn : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    rw [hn, (hwalk (n / p)).1 (n % p) (Nat.mod_lt _ (by omega)).le]
    exact (walkOK_spec (hcB (n / p))).2 (n % p) (Nat.mod_lt _ (by omega))
  · intro N r hr
    rw [cell_eq_path hj ht0 ht1, (hwalk N).1 r (by omega)]
    rcases hBc N with h | h <;> rw [h]
    exact hpre r hr

/-- The 128 badly approximable controls (`U < U'`, length 16). -/
def bctls : List Ctl := [
  ⟨0, 0, 16, (3, 2, 3), 30720, 30840⟩,
  ⟨1, 0, 16, (3, 2, 3), 61440, 61680⟩,
  ⟨2, 1, 16, (3, 2, 3), 57345, 57825⟩,
  ⟨3, 3, 16, (2, 3, 5), 18435, 19275⟩,
  ⟨4, 3, 16, (3, 2, 3), 49155, 50115⟩,
  ⟨5, 5, 16, (7, 3, 2), 11565, 11685⟩,
  ⟨6, 6, 16, (7, 0, 3), 7710, 8190⟩,
  ⟨7, 6, 16, (2, 3, 5), 38310, 38550⟩,
  ⟨8, 7, 16, (3, 2, 3), 34695, 34815⟩,
  ⟨9, 8, 16, (5, 0, 0), 61440, 61680⟩,
  ⟨10, 9, 16, (3, 0, 0), 57345, 57825⟩,
  ⟨11, 10, 16, (7, 3, 2), 23130, 23370⟩,
  ⟨12, 11, 16, (5, 0, 0), 49155, 50115⟩,
  ⟨13, 12, 16, (7, 0, 3), 15420, 16380⟩,
  ⟨14, 13, 16, (2, 3, 5), 11445, 11565⟩,
  ⟨15, 14, 16, (2, 0, 0), 38430, 38550⟩,
  ⟨16, 15, 16, (3, 2, 3), 3855, 4095⟩,
  ⟨17, 16, 16, (5, 0, 0), 30720, 30840⟩,
  ⟨18, 17, 16, (0, 0, 0), 26985, 27465⟩,
  ⟨19, 17, 16, (5, 0, 0), 57345, 57825⟩,
  ⟨20, 19, 16, (0, 0, 0), 18795, 19275⟩,
  ⟨21, 19, 16, (3, 0, 0), 49155, 50115⟩,
  ⟨22, 20, 16, (7, 3, 2), 46260, 46740⟩,
  ⟨23, 22, 16, (0, 2, 0), 7230, 7710⟩,
  ⟨24, 23, 16, (5, 0, 0), 3855, 3975⟩,
  ⟨25, 23, 16, (5, 0, 0), 34575, 34695⟩,
  ⟨26, 24, 16, (7, 0, 3), 30720, 30840⟩,
  ⟨27, 25, 16, (0, 0, 3), 57345, 57825⟩,
  ⟨28, 26, 16, (2, 3, 5), 22890, 23130⟩,
  ⟨29, 27, 16, (0, 2, 3), 49155, 50115⟩,
  ⟨30, 28, 16, (0, 0, 5), 46260, 46500⟩,
  ⟨31, 29, 16, (2, 0, 0), 11325, 11565⟩,
  ⟨32, 30, 16, (3, 2, 3), 7710, 8190⟩,
  ⟨33, 31, 16, (7, 0, 3), 34695, 34815⟩,
  ⟨34, 32, 16, (3, 0, 0), 30720, 30840⟩,
  ⟨35, 32, 16, (5, 0, 0), 61440, 61680⟩,
  ⟨36, 34, 16, (0, 0, 0), 23130, 23250⟩,
  ⟨37, 34, 16, (0, 0, 0), 53850, 53970⟩,
  ⟨38, 35, 16, (5, 0, 0), 49155, 50115⟩,
  ⟨39, 37, 16, (0, 0, 5), 11445, 11565⟩,
  ⟨40, 38, 16, (3, 0, 0), 7710, 7830⟩,
  ⟨41, 38, 16, (0, 0, 0), 38550, 38910⟩,
  ⟨42, 39, 16, (3, 0, 0), 34335, 34695⟩,
  ⟨43, 40, 16, (0, 2, 0), 61440, 61680⟩,
  ⟨44, 41, 16, (7, 3, 0), 26625, 26985⟩,
  ⟨45, 42, 16, (0, 3, 7), 53250, 53970⟩,
  ⟨46, 43, 16, (0, 2, 0), 49155, 50115⟩,
  ⟨47, 44, 16, (0, 2, 0), 15420, 15540⟩,
  ⟨48, 45, 16, (7, 3, 2), 42285, 42405⟩,
  ⟨49, 46, 16, (5, 0, 0), 7710, 7950⟩,
  ⟨50, 47, 16, (5, 0, 0), 3615, 3855⟩,
  ⟨51, 48, 16, (0, 2, 3), 30720, 30840⟩,
  ⟨52, 48, 16, (7, 0, 3), 61440, 61680⟩,
  ⟨53, 50, 16, (0, 3, 5), 23130, 23370⟩,
  ⟨54, 51, 16, (0, 3, 5), 19035, 19275⟩,
  ⟨55, 51, 16, (0, 0, 3), 49155, 50115⟩,
  ⟨56, 52, 16, (2, 7, 5), 46260, 46620⟩,
  ⟨57, 54, 16, (0, 0, 3), 7710, 8190⟩,
  ⟨58, 55, 16, (0, 2, 0), 3855, 4095⟩,
  ⟨59, 55, 16, (0, 2, 3), 34695, 34815⟩,
  ⟨60, 56, 16, (0, 2, 0), 61440, 61680⟩,
  ⟨61, 57, 16, (0, 0, 5), 26985, 27465⟩,
  ⟨62, 58, 16, (2, 0, 0), 22530, 23130⟩,
  ⟨63, 59, 16, (0, 0, 0), 49155, 50115⟩,
  ⟨64, 60, 16, (3, 2, 3), 15420, 16380⟩,
  ⟨65, 61, 16, (2, 3, 5), 42165, 42405⟩,
  ⟨66, 62, 16, (7, 3, 2), 38070, 38550⟩,
  ⟨67, 63, 16, (7, 0, 3), 3855, 4095⟩,
  ⟨68, 64, 16, (5, 0, 0), 30720, 30840⟩,
  ⟨69, 64, 16, (3, 0, 0), 61440, 61680⟩,
  ⟨70, 65, 16, (5, 0, 0), 57345, 57825⟩,
  ⟨71, 67, 16, (5, 0, 0), 18435, 19275⟩,
  ⟨72, 68, 16, (5, 0, 0), 15420, 16260⟩,
  ⟨73, 68, 16, (0, 0, 0), 46260, 46500⟩,
  ⟨74, 69, 16, (0, 0, 0), 42165, 42405⟩,
  ⟨75, 71, 16, (0, 2, 0), 3615, 3855⟩,
  ⟨76, 71, 16, (5, 0, 0), 33855, 34695⟩,
  ⟨77, 72, 16, (0, 0, 3), 61440, 61680⟩,
  ⟨78, 73, 16, (0, 2, 3), 57345, 57825⟩,
  ⟨79, 74, 16, (0, 0, 5), 22530, 23130⟩,
  ⟨80, 75, 16, (7, 0, 3), 49155, 50115⟩,
  ⟨81, 76, 16, (3, 0, 0), 15420, 15660⟩,
  ⟨82, 77, 16, (0, 0, 0), 11565, 12285⟩,
  ⟨83, 78, 16, (0, 0, 7), 38430, 38550⟩,
  ⟨84, 79, 16, (3, 0, 0), 3135, 3855⟩,
  ⟨85, 80, 16, (0, 2, 0), 30720, 30840⟩,
  ⟨86, 81, 16, (0, 3, 7), 26625, 26985⟩,
  ⟨87, 81, 16, (0, 2, 0), 57345, 57825⟩,
  ⟨88, 82, 16, (7, 3, 0), 53250, 53970⟩,
  ⟨89, 84, 16, (0, 2, 3), 15420, 16380⟩,
  ⟨90, 85, 16, (0, 3, 5), 11565, 11685⟩,
  ⟨91, 85, 16, (0, 3, 5), 42285, 42405⟩,
  ⟨92, 87, 16, (0, 0, 3), 3855, 4095⟩,
  ⟨93, 87, 16, (0, 2, 0), 34695, 34815⟩,
  ⟨94, 88, 16, (0, 2, 0), 30720, 30840⟩,
  ⟨95, 89, 16, (0, 0, 0), 57345, 57825⟩,
  ⟨96, 90, 16, (2, 3, 5), 53850, 53970⟩,
  ⟨97, 91, 16, (7, 3, 2), 19035, 19275⟩,
  ⟨98, 92, 16, (5, 0, 0), 15420, 15780⟩,
  ⟨99, 93, 16, (2, 0, 0), 42405, 43005⟩,
  ⟨100, 94, 16, (5, 0, 0), 7230, 7710⟩,
  ⟨101, 95, 16, (0, 2, 0), 34575, 34695⟩,
  ⟨102, 96, 16, (0, 0, 3), 30720, 30840⟩,
  ⟨103, 96, 16, (0, 2, 3), 61440, 61680⟩,
  ⟨104, 97, 16, (7, 0, 3), 57345, 57825⟩,
  ⟨105, 99, 16, (0, 0, 5), 18435, 19275⟩,
  ⟨106, 100, 16, (0, 2, 0), 15420, 15660⟩,
  ⟨107, 100, 16, (0, 3, 5), 46260, 46740⟩,
  ⟨108, 102, 16, (0, 2, 3), 7710, 8190⟩,
  ⟨109, 102, 16, (0, 3, 5), 38070, 38550⟩,
  ⟨110, 103, 16, (0, 0, 3), 34695, 34815⟩,
  ⟨111, 104, 16, (0, 0, 0), 61440, 61680⟩,
  ⟨112, 105, 16, (2, 7, 7), 26625, 26985⟩,
  ⟨113, 106, 16, (2, 0, 0), 53250, 53970⟩,
  ⟨114, 107, 16, (0, 2, 0), 49155, 50115⟩,
  ⟨115, 108, 16, (0, 0, 3), 15420, 16380⟩,
  ⟨116, 109, 16, (0, 0, 5), 42165, 42405⟩,
  ⟨117, 110, 16, (0, 2, 0), 7710, 7830⟩,
  ⟨118, 111, 16, (0, 2, 3), 3855, 4095⟩,
  ⟨119, 112, 16, (0, 0, 0), 30720, 30840⟩,
  ⟨120, 113, 16, (2, 0, 0), 26625, 26985⟩,
  ⟨121, 113, 16, (0, 2, 0), 57345, 57825⟩,
  ⟨122, 114, 16, (0, 0, 5), 53850, 53970⟩,
  ⟨123, 116, 16, (0, 0, 0), 15420, 15900⟩,
  ⟨124, 116, 16, (2, 0, 0), 46140, 46260⟩,
  ⟨125, 118, 16, (0, 0, 0), 7230, 7710⟩,
  ⟨126, 119, 16, (0, 0, 0), 3135, 3855⟩,
  ⟨127, 119, 16, (0, 0, 0), 33855, 34695⟩]

/-- One badly approximable control checks out. -/
def bctlOK (q : Ctl) : Bool :=
  decide (q.j₀ < 120) && decide (8 ≤ q.p) && decide (q.w.1 < 8) && decide (q.w.2.1 < 8) &&
    decide (q.w.2.2 < 8) && decide (q.U < q.U') && decide (q.U' + 2 ≤ 2 ^ q.p) &&
    walkOK q.j₀ q.p q.U q.w && walkOK q.j₀ q.p q.U' q.w &&
    ((List.range 7).all fun r => walkQ 120 q.j₀ q.p q.U' r / 60 == walkQ 120 q.j₀ q.p q.U r / 60) &&
    (List.range 7).all fun r => walkQ 120 q.j₀ q.p q.U r / 60 == (bits q.u 7).getD r 0

theorem bctl_ok : bctls.all bctlOK = true := by decide +kernel

theorem bctl_cover : (List.range 128).all (fun u => bctls.any (·.u == u)) = true := by
  decide +kernel

/-- **No 7-bit word forces the full trio, even for badly approximable `x`.** -/
theorem no_seven_bad (u : ℕ) (hu : u < 128) : ∃ x ∈ SchmidtGames.Bad,
    (∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x (bits u 7) n) ∧ ¬ FullRecurrent x := by
  obtain ⟨q, hq, hqu⟩ :=
    List.any_eq_true.1 (List.all_eq_true.1 bctl_cover u (List.mem_range.2 hu))
  have hok := List.all_eq_true.1 bctl_ok q hq
  simp only [bctlOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hj, hp8⟩, h1⟩, h3⟩, h5⟩, hlt⟩, hU'⟩, cU⟩, cU'⟩, hpre⟩, hdig⟩ := hok
  have hqu' : q.u = u := by simpa using hqu
  subst hqu'
  obtain ⟨x, hbad, hnf, hcell⟩ := bad_control ⟨h1, h3, h5⟩ hj hp8 hlt hU' cU cU' fun r hr => by
    have := List.all_eq_true.1 hpre r (List.mem_range.2 hr)
    simpa using this
  refine ⟨x, hbad, fun N => ⟨q.p * N, by nlinarith, fun j hj7 => ?_⟩, hnf⟩
  have hj' : j < 7 := by simpa [bits] using hj7
  show dg x (q.p * N + j) = _
  rw [DepthOneKeys.dg_cell, hcell N j hj']
  have := List.all_eq_true.1 hdig j (List.mem_range.2 hj')
  rw [beq_iff_eq] at this
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj7, Option.getD_some]

/-- **No word of length at most 7 forces the full trio, even for badly approximable `x`.** -/
theorem no_short_bad (L u : ℕ) (hL : L ≤ 7) (hu : u < 2 ^ L) : ∃ x ∈ SchmidtGames.Bad,
    (∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x (bits u L) n) ∧ ¬ FullRecurrent x := by
  have hpre := List.all_eq_true.1 (List.all_eq_true.1 prefix_ok L (List.mem_range.2 (by omega)))
    u (List.mem_range.2 hu)
  have hu7 : u * 2 ^ (7 - L) < 128 := by
    calc u * 2 ^ (7 - L) < 2 ^ L * 2 ^ (7 - L) := Nat.mul_lt_mul_of_pos_right hu (by positivity)
      _ = 128 := by rw [← pow_add, show L + (7 - L) = 7 by omega]; norm_num
  obtain ⟨x, hbad, hrec, hnf⟩ := no_seven_bad _ hu7
  refine ⟨x, hbad, fun N => ?_, hnf⟩
  obtain ⟨n, hn, ho⟩ := hrec N
  exact ⟨n, hn, occurs_prefix (List.isPrefixOf_iff_prefix.1 hpre) ho⟩

end NormalNumbers.SqrtTwoRoutes.UniversalIrrational
