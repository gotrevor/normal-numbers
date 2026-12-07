/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SquareEscape
import NormalNumbers.SqrtTwoRoutes.RidoutShell

/-!
# Long-shell density with a resonant / non-resonant L1 split

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

`LongShell.shell_mass_l1` needs only the SUMMED normalized L1 mass of the modes `1 ≤ d < 2n`,
`n = 16·2^m P`, to be at most `1/4`.  The two classes of modes get separate budgets `1/8`:

* resonant `d = kP`, `1 ≤ k < J = 32·2^m`: `θ = k/√2` does not depend on `P`, so
  `EscapeBlocks.coef_bound` with `P = 1` gives `(15/16)^t₀` on `[0, blk 0 C₀ t₀)` with `C₀`
  depending only on `m` (`res_prod`);
* non-resonant `P ∤ d` (`P` odd): `SquareEscape.escapes_ge` puts `t₁` escapes in a window
  polynomial in `t₁, log d, log P`, and `prod_le_escapes` turns the count into `(15/16)^t₁`
  (`nonres_prod`).

`l1_split` sums the two, `shell_mass_split` feeds `shell_mass_l1`, and `shell_mass_explicit`
instantiates `t₀ = 11(m + 8)`, `C₀ = m + 3`, `t₁ = 11(8 + m + L)`, `e = m + L + 5`,
`L = log₂ P + 1`: every top-bit shell of length above
`max(blk 0 (m+3) (11(m+8)), e + 2 + (L + 1)(8 (t₁ (e + 3) + t₁²) + 1))` carries the LongShell
density `φ(P)/(256·2^m P)` of Good-at-`m` numerators prime to `P`.  `shell_density_split` takes
`P = oddPrimorial t` (`oddPrimorial_odd`).

**POSITIVE (kernel), unconditional; scope.**  Same density as `LongShell.shell_density_rough`, with
threshold `2^(O(m))` (resonant, independent of `P`) plus `poly(m, log P)` (non-resonant), against
the old `P^(O(1)) 2^(O(m))`-size `blk 0 C t`.  For `P = oddPrimorial t`, `log P` grows like `4^t`,
so the threshold is NOT polynomial in `t`.  The resonant `2^(O(m))` term remains: still far longer
than the shells `2Rm + 2` of `RoughHeads.RoughCount`; no all-cut consequence.  For `P = 1` only the
resonant class exists: the `P = 1` single-number problem is the isolated crux.
-/

namespace NormalNumbers.SqrtTwoRoutes.SplitShell

open Finset EscapeBlocks LongShell RidoutCount RidoutShell SquareEscape

open Classical in
/-- **Product by escape count**: each escape factor is at most `15/8`, every factor at most
`2`. -/
theorem prod_le_escapes (I : Finset ℕ) (θ : ℕ → ℝ) :
    ∏ j ∈ I, ‖1 + ee (θ j)‖ ≤
      2 ^ I.card * (15 / 16) ^ (I.filter fun j => 1 / 8 ≤ dn (θ j)).card := by
  rw [← prod_filter_mul_prod_filter_not I (fun j => 1 / 8 ≤ dn (θ j))]
  have h1 : ∏ j ∈ I.filter (fun j => 1 / 8 ≤ dn (θ j)), ‖1 + ee (θ j)‖ ≤
      (15 / 8) ^ (I.filter fun j => 1 / 8 ≤ dn (θ j)).card := by
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun j hj => one_add_bound _ (mem_filter.1 hj).2).trans (le_of_eq ?_)
    rw [prod_const]
  have h2 : ∏ j ∈ I.filter (fun j => ¬ 1 / 8 ≤ dn (θ j)), ‖1 + ee (θ j)‖ ≤
      2 ^ (I.filter fun j => ¬ 1 / 8 ≤ dn (θ j)).card := by
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun j _ => norm_one_add_le_two _).trans (le_of_eq ?_)
    rw [prod_const]
  have hc := card_filter_add_card_filter_not (s := I) (p := fun j => 1 / 8 ≤ dn (θ j))
  calc (∏ j ∈ I.filter (fun j => 1 / 8 ≤ dn (θ j)), ‖1 + ee (θ j)‖) *
        ∏ j ∈ I.filter (fun j => ¬ 1 / 8 ≤ dn (θ j)), ‖1 + ee (θ j)‖
      ≤ (15 / 8) ^ (I.filter fun j => 1 / 8 ≤ dn (θ j)).card *
          2 ^ (I.filter fun j => ¬ 1 / 8 ≤ dn (θ j)).card :=
        mul_le_mul h1 h2 (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = 2 ^ I.card * (15 / 16) ^ (I.filter fun j => 1 / 8 ≤ dn (θ j)).card := by
        rw [← hc, pow_add, show (15 / 8 : ℝ) = 2 * (15 / 16) by norm_num, mul_pow]; ring

/-- The low-block coefficient is the product of the factor norms. -/
theorem coef_eq_prod (P d U : ℕ) :
    ‖∑ S ∈ (Ico 0 U).powerset, ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ =
      ∏ j ∈ Ico 0 U, ‖1 + ee (((d * 4 ^ j : ℕ) : ℝ) / (P * √2))‖ := by
  have e0 : ∀ S : Finset ℕ, (d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) =
      ∑ j ∈ S, ((d * 4 ^ j : ℕ) : ℝ) / (P * √2) := fun S => by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; ring
  simp only [e0]
  rw [prod_formula, norm_prod]

/-- **Resonant modes** `d = kP`: `θ = k/√2`, so the `P = 1` escape blocks apply, with a block
constant `C` depending only on `k`. -/
theorem res_prod (P k C t U : ℕ) (hP : 0 < P) (hk : 0 < k) (hC : k + 1 ≤ 2 * 4 ^ C)
    (hU : blk 0 C t ≤ U) :
    ∏ j ∈ Ico 0 U, ‖1 + ee ((((k * P) * 4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤ 2 ^ U * (15 / 16) ^ t := by
  have hP' : (P : ℝ) ≠ 0 := by positivity
  have e : ∀ j, (((k * P) * 4 ^ j : ℕ) : ℝ) / (P * √2) =
      ((k * 4 ^ j : ℕ) : ℝ) / ((1 : ℕ) * √2) := by
    intro j; push_cast; field_simp
  simp only [e]
  have hb := coef_bound 1 k 0 C one_pos hk (by simpa using hC) t
  rw [prod_formula, norm_prod] at hb
  rw [← prod_Ico_consecutive _ (Nat.zero_le _) hU]
  have hhi := block_trivial 1 k (blk 0 C t) U
  calc (∏ j ∈ Ico 0 (blk 0 C t), ‖1 + ee (((k * 4 ^ j : ℕ) : ℝ) / ((1 : ℕ) * √2))‖) *
        ∏ j ∈ Ico (blk 0 C t) U, ‖1 + ee (((k * 4 ^ j : ℕ) : ℝ) / ((1 : ℕ) * √2))‖
      ≤ (2 ^ (blk 0 C t - 0) * (15 / 16) ^ t) * 2 ^ (U - blk 0 C t) :=
        mul_le_mul hb hhi (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = 2 ^ U * (15 / 16) ^ t := by
        rw [Nat.sub_zero, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hU]

open Classical in
/-- **Non-resonant modes** `P ∤ d`, `P` odd: `t` escapes in a polynomial window. -/
theorem nonres_prod (P d e L t U : ℕ) (hP : 0 < P) (hPodd : Odd P) (hPd : ¬ P ∣ d)
    (he : d ≤ 4 ^ e) (hL : P < 2 ^ L)
    (hU : e + 2 + (L + 1) * (8 * (t * (e + 3) + t ^ 2) + 1) ≤ U) :
    ∏ j ∈ Ico 0 U, ‖1 + ee (((d * 4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤ 2 ^ U * (15 / 16) ^ t := by
  have hcnt := escapes_ge P d 0 e L t U hP hPodd hPd he hL (by simpa using hU)
  have hpe := prod_le_escapes (Ico 0 U) (fun j => ((d * 4 ^ j : ℕ) : ℝ) / (P * √2))
  have hfil : (range U).filter (fun j => 1 / 8 ≤ dn (4 ^ j * (4 ^ 0 * ((d : ℝ) / (P * √2))))) =
      (Ico 0 U).filter (fun j => 1 / 8 ≤ dn (((d * 4 ^ j : ℕ) : ℝ) / (P * √2))) := by
    rw [range_eq_Ico]
    refine filter_congr fun j _ => ?_
    rw [show (4 : ℝ) ^ j * (4 ^ 0 * ((d : ℝ) / (P * √2))) = ((d * 4 ^ j : ℕ) : ℝ) / (P * √2) by
      push_cast; ring]
  rw [hfil] at hcnt
  rw [Nat.card_Ico, Nat.sub_zero] at hpe
  exact hpe.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcnt) (by positivity))

open Classical in
/-- **Split L1 budget**: `J = 32·2^m` resonant modes at `(15/16)^t₀` and fewer than `2n`
non-resonant modes at `(15/16)^t₁`, each class within `1/8`. -/
theorem l1_split (P m U t₀ t₁ : ℕ)
    (hres : ∀ k, 1 ≤ k → k < 32 * 2 ^ m →
      ∏ j ∈ Ico 0 U, ‖1 + ee ((((k * P) * 4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤ 2 ^ U * (15 / 16) ^ t₀)
    (hnon : ∀ d, 1 ≤ d → d < 2 * (16 * 2 ^ m * P) → ¬ P ∣ d →
      ∏ j ∈ Ico 0 U, ‖1 + ee (((d * 4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤ 2 ^ U * (15 / 16) ^ t₁)
    (ht₀ : (32 * 2 ^ m : ℝ) * (15 / 16) ^ t₀ ≤ 1 / 8)
    (ht₁ : (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ t₁ ≤ 1 / 8) :
    ∑ d ∈ Ico 1 (2 * (16 * 2 ^ m * P)),
        ‖∑ S ∈ (Ico 0 U).powerset, ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
      2 ^ U * (1 / 4) := by
  simp only [coef_eq_prod]
  set D := Ico 1 (2 * (16 * 2 ^ m * P)) with hD
  set f : ℕ → ℝ := fun d => ∏ j ∈ Ico 0 U, ‖1 + ee (((d * 4 ^ j : ℕ) : ℝ) / (P * √2))‖ with hf
  set A : ℝ := 2 ^ U * (15 / 16) ^ t₀ with hA
  set B : ℝ := 2 ^ U * (15 / 16) ^ t₁ with hB
  change ∑ d ∈ D, f d ≤ _
  rw [← sum_filter_add_sum_filter_not D (fun d => P ∣ d)]
  -- resonant class
  have hsub : D.filter (fun d => P ∣ d) ⊆ (Ico 1 (32 * 2 ^ m)).image (· * P) := by
    intro d hd
    obtain ⟨hdD, c, rfl⟩ := mem_filter.1 hd
    obtain ⟨h1, h2⟩ := mem_Ico.1 hdD
    refine mem_image.2 ⟨c, mem_Ico.2 ⟨?_, ?_⟩, mul_comm _ _⟩
    · rcases Nat.eq_zero_or_pos c with h | h
      · subst h; omega
      · exact h
    · have : P * c < P * (32 * 2 ^ m) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
  have hcardR : ((D.filter fun d => P ∣ d).card : ℝ) ≤ 32 * 2 ^ m := by
    have := (card_le_card hsub).trans card_image_le
    rw [Nat.card_Ico] at this
    have h' : (D.filter fun d => P ∣ d).card ≤ 32 * 2 ^ m := by omega
    exact_mod_cast h'
  have hR : ∑ d ∈ D.filter (fun d => P ∣ d), f d ≤ (32 * 2 ^ m : ℝ) * A := by
    have hterm : ∀ d ∈ D.filter (fun d => P ∣ d), f d ≤ A := by
      intro d hd
      obtain ⟨hdD, c, rfl⟩ := mem_filter.1 hd
      obtain ⟨h1, h2⟩ := mem_Ico.1 hdD
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; omega
        · exact h
      have hc2 : c < 32 * 2 ^ m := by
        have : P * c < P * (32 * 2 ^ m) := by nlinarith
        exact Nat.lt_of_mul_lt_mul_left this
      have := hres c hc1 hc2
      simp only [hf, hA]
      rwa [mul_comm P c]
    calc ∑ d ∈ D.filter (fun d => P ∣ d), f d
        ≤ ∑ _d ∈ D.filter (fun d => P ∣ d), A := sum_le_sum hterm
      _ = ((D.filter fun d => P ∣ d).card : ℝ) * A := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (32 * 2 ^ m : ℝ) * A := mul_le_mul_of_nonneg_right hcardR (by positivity)
  -- non-resonant class
  have hcardN : ((D.filter fun d => ¬ P ∣ d).card : ℝ) ≤ 2 * (16 * 2 ^ m * P) := by
    have := (card_filter_le D (fun d => ¬ P ∣ d)).trans (le_of_eq (Nat.card_Ico _ _))
    have h' : (D.filter fun d => ¬ P ∣ d).card ≤ 2 * (16 * 2 ^ m * P) := by omega
    exact_mod_cast h'
  have hN : ∑ d ∈ D.filter (fun d => ¬ P ∣ d), f d ≤ (2 * (16 * 2 ^ m * P) : ℝ) * B := by
    have hterm : ∀ d ∈ D.filter (fun d => ¬ P ∣ d), f d ≤ B := by
      intro d hd
      obtain ⟨hdD, hnd⟩ := mem_filter.1 hd
      obtain ⟨h1, h2⟩ := mem_Ico.1 hdD
      exact hnon d h1 h2 hnd
    calc ∑ d ∈ D.filter (fun d => ¬ P ∣ d), f d
        ≤ ∑ _d ∈ D.filter (fun d => ¬ P ∣ d), B := sum_le_sum hterm
      _ = ((D.filter fun d => ¬ P ∣ d).card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (16 * 2 ^ m * P) : ℝ) * B := mul_le_mul_of_nonneg_right hcardN (by positivity)
  have h2U : (0 : ℝ) ≤ 2 ^ U := by positivity
  have eA : (32 * 2 ^ m : ℝ) * A = 2 ^ U * ((32 * 2 ^ m : ℝ) * (15 / 16) ^ t₀) := by
    rw [hA]; ring
  have eB : (2 * (16 * 2 ^ m * P) : ℝ) * B =
      2 ^ U * ((2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ t₁) := by
    rw [hB]; ring
  have a1 := mul_le_mul_of_nonneg_left ht₀ h2U
  have a2 := mul_le_mul_of_nonneg_left ht₁ h2U
  linarith

open scoped Classical in
/-- **Shell mass under the split budget, unconditional.** -/
theorem shell_mass_split (P m U t₀ t₁ Lsh : ℕ) (hP : 0 < P)
    (hres : ∀ k, 1 ≤ k → k < 32 * 2 ^ m →
      ∏ j ∈ Ico 0 U, ‖1 + ee ((((k * P) * 4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤ 2 ^ U * (15 / 16) ^ t₀)
    (hnon : ∀ d, 1 ≤ d → d < 2 * (16 * 2 ^ m * P) → ¬ P ∣ d →
      ∏ j ∈ Ico 0 U, ‖1 + ee (((d * 4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤ 2 ^ U * (15 / 16) ^ t₁)
    (ht₀ : (32 * 2 ^ m : ℝ) * (15 / 16) ^ t₀ ≤ 1 / 8)
    (ht₁ : (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ t₁ ≤ 1 / 8) (hL : U + 1 ≤ Lsh) :
    (((Icc 1 P).filter (Nat.Coprime · P)).card : ℝ) * (RoughHeads.fam Lsh).card ≤
      16 * (16 * 2 ^ m * P : ℕ) * ((RoughHeads.fam Lsh).filter (GoodCop m P)).card :=
  shell_mass_l1 P m U Lsh hP (l1_split P m U t₀ t₁ hres hnon ht₀ ht₁) hL

/-- `(15/16)^11 ≤ 1/2`, so `11 s` factors give `2^(-s)`. -/
theorem pow_eleven (s : ℕ) : (15 / 16 : ℝ) ^ (11 * s) ≤ (1 / 2) ^ s := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem aux_t₀ (m : ℕ) : (32 * 2 ^ m : ℝ) * (15 / 16) ^ (11 * (m + 8)) ≤ 1 / 8 := by
  have h := mul_le_mul_of_nonneg_left (pow_eleven (m + 8)) (by positivity : (0 : ℝ) ≤ 32 * 2 ^ m)
  refine h.trans (le_of_eq ?_)
  rw [one_div_pow, pow_add]; field_simp; norm_num

theorem aux_t₁ (P m L : ℕ) (hPL : P < 2 ^ L) :
    (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ (11 * (8 + m + L)) ≤ 1 / 8 := by
  have hPL' : (P : ℝ) ≤ 2 ^ L := by exact_mod_cast hPL.le
  have h := mul_le_mul_of_nonneg_left (pow_eleven (8 + m + L))
    (by positivity : (0 : ℝ) ≤ 2 * (16 * 2 ^ m * P))
  refine h.trans ?_
  have e : (2 * (16 * 2 ^ m * P) : ℝ) * (1 / 2) ^ (8 + m + L) = P / (8 * 2 ^ L) := by
    rw [one_div_pow, pow_add, pow_add]; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]; linarith

open scoped Classical in
/-- **Explicit unconditional shell threshold** for odd `P`: resonant part `blk 0 (m+3) (11(m+8))`
(independent of `P`), non-resonant part polynomial in `m` and `L = log₂ P + 1`. -/
theorem shell_mass_explicit (P m : ℕ) (hP : 0 < P) (hPodd : Odd P) (Lsh : ℕ)
    (hL : max (blk 0 (m + 3) (11 * (m + 8)))
      ((m + (Nat.log 2 P + 1) + 5) + 2 + ((Nat.log 2 P + 1) + 1) *
        (8 * (11 * (8 + m + (Nat.log 2 P + 1)) * ((m + (Nat.log 2 P + 1) + 5) + 3) +
          (11 * (8 + m + (Nat.log 2 P + 1))) ^ 2) + 1)) + 1 ≤ Lsh) :
    (((Icc 1 P).filter (Nat.Coprime · P)).card : ℝ) * (RoughHeads.fam Lsh).card ≤
      16 * (16 * 2 ^ m * P : ℕ) * ((RoughHeads.fam Lsh).filter (GoodCop m P)).card := by
  set L := Nat.log 2 P + 1 with hLdef
  set e := m + L + 5 with hedef
  set t₁ := 11 * (8 + m + L) with ht₁def
  set U₀ := blk 0 (m + 3) (11 * (m + 8)) with hU₀
  set U₁ := e + 2 + (L + 1) * (8 * (t₁ * (e + 3) + t₁ ^ 2) + 1) with hU₁
  have hPL : P < 2 ^ L := EffectiveWitness.lt_two_pow_logL P
  have h2m4 : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  refine shell_mass_split P m (max U₀ U₁) (11 * (m + 8)) t₁ Lsh hP ?_ ?_ (aux_t₀ m)
    (aux_t₁ P m L hPL) hL
  · intro k hk1 hk2
    refine res_prod P k (m + 3) _ _ hP hk1 ?_ (le_max_left _ _)
    have e4 : 4 ^ (m + 3) = 64 * 4 ^ m := by rw [pow_add]; ring
    rw [e4]; omega
  · intro d hd1 hd2 hnd
    refine nonres_prod P d e L t₁ _ hP hPodd hnd ?_ hPL (le_max_right _ _)
    have h1 : 2 * (16 * 2 ^ m * P) ≤ 2 ^ (m + L + 5) := by
      rw [pow_add, pow_add]
      have := Nat.mul_le_mul_left (32 * 2 ^ m) hPL.le
      nlinarith
    have h2 : 2 ^ (m + L + 5) ≤ 4 ^ (m + L + 5) := Nat.pow_le_pow_left (by norm_num) _
    show d ≤ 4 ^ (m + L + 5)
    omega

theorem oddPrimorial_odd (t : ℕ) : Odd (oddPrimorial t) := by
  unfold oddPrimorial
  refine prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one fun p hp => ?_
  obtain ⟨-, hpp, hp2⟩ := mem_filter.1 hp
  exact hpp.odd_of_ne_two hp2

open scoped Classical in
/-- **Unconditional rough density with the split threshold** (`P = oddPrimorial t`). -/
theorem shell_density_split (m t Lsh : ℕ)
    (hL : max (blk 0 (m + 3) (11 * (m + 8)))
      ((m + (Nat.log 2 (oddPrimorial t) + 1) + 5) + 2 + ((Nat.log 2 (oddPrimorial t) + 1) + 1) *
        (8 * (11 * (8 + m + (Nat.log 2 (oddPrimorial t) + 1)) *
            ((m + (Nat.log 2 (oddPrimorial t) + 1) + 5) + 3) +
          (11 * (8 + m + (Nat.log 2 (oddPrimorial t) + 1))) ^ 2) + 1)) + 1 ≤ Lsh) :
    (((Icc 1 (oddPrimorial t)).filter (Nat.Coprime · (oddPrimorial t))).card : ℝ) *
        (RoughHeads.fam Lsh).card ≤
      16 * (16 * 2 ^ m * oddPrimorial t : ℕ) *
        ((RoughHeads.fam Lsh).filter (RoughHeads.RGood m t)).card := by
  have hm := shell_mass_explicit (oddPrimorial t) m (oddPrimorial_pos t) (oddPrimorial_odd t)
    Lsh hL
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsub : (RoughHeads.fam Lsh).filter (GoodCop m (oddPrimorial t)) ⊆
      (RoughHeads.fam Lsh).filter (RoughHeads.RGood m t) := by
    intro S hS
    rw [mem_filter] at hS ⊢
    exact ⟨hS.1, rgood_of_goodCop m t S hS.2⟩
  exact_mod_cast card_le_card hsub

end NormalNumbers.SqrtTwoRoutes.SplitShell
