/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RoughHeads

/-!
# A positive proportion of Good numerators prime to `P` in every long shell

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").
The argument is unconditional.

* `hit_residue`: with `η = 1/(4·2^m √2)`, a point `F/(P√2)` whose fractional part lies in the
  residue arc `((r - η)/P, r/P)`, `1 ≤ r ≤ P`, has numerator `⌊F/√2⌋ + 1 ≡ r (mod P)`, Good at `m`.
* `FejerGeneral.fejerMassGen`: under the short L1 hypothesis at least a `1/(16n)` fraction of any
  finite support lies within `δ` of every center.
* `head_mass`: the escape-block bound `EscapeBlocks.coef_bound_fejer` on the low block
  `[0, U)`, `U = blk 0 C t`, gives that hypothesis at `n = 16·2^m P`, uniformly in the center; a
  fixed head `H ⊆ [U, ∞)` only translates the phases.  One arc per reduced residue `r`, disjoint,
  so for EVERY head at least `#{1 ≤ r ≤ P : (r, P) = 1}/(16 n)` of the low blocks make `S ∪ H`
  Good at `m` with numerator prime to `P`.
* `fam_decomp`, `shell_mass`: summed over the heads of the top-bit family `RoughHeads.fam L`,
  for every `L ≥ U + 1`.
* `shell_density_rough`: with `P = oddPrimorial t` (odd primes below `4^t`), prime to `P` means
  `RoughHeads.RGood m t`, so for every `m, t` there is `U` with
  `#{S ∈ fam L : RGood m t S} / #fam L ≥ φ(P)/(256·2^m P)` for all `L ≥ U + 1`.
  `one_le_reduced`: the numerator count is at least `1`.

**POSITIVE (kernel), unconditional; scope.**  A positive density of the SAME Good-and-rough
predicate as `RoughHeads.RoughCount`, but only in shells far longer than that hypothesis needs:
`U = blk 0 C t` grows exponentially with the block count, against `L = 2Rm + 2` there.  It does not
imply `RoughCount` and is not a step toward an all-cut endpoint; the quantifiers are separate.
-/

namespace NormalNumbers.SqrtTwoRoutes.LongShell

open Finset EscapeBlocks EffectiveWitness FejerGeneral
open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase
  NormalNumbers.SqrtTwoRoutes.AllPhasePell NormalNumbers.SqrtTwoRoutes.PrimeAvgDecay

/-- **A hit in the residue arc `((r - η)/P, r/P)`** (`η = 1/(4·2^m √2)`, `1 ≤ r ≤ P`) gives a
numerator `⌊F/√2⌋ + 1 ≡ r (mod P)` that is Good at `m`. -/
theorem hit_residue (P m r F : ℕ) (hP : 0 < P) (hr1 : 1 ≤ r)
    (hfr : Int.fract ((F : ℝ) / (P * √2)) ∈
      Set.Ioo ((r - 1 / (4 * 2 ^ m * √2)) / P) (r / P)) :
    (⌊(F : ℝ) / √2⌋₊ + 1) % P = r % P ∧ (F : ℝ) < (⌊(F : ℝ) / √2⌋₊ + 1 : ℕ) * √2 ∧
      (2 : ℝ) ^ m * ((⌊(F : ℝ) / √2⌋₊ + 1 : ℕ) * √2 - F) < 1 / 4 := by
  set η : ℝ := 1 / (4 * 2 ^ m * √2) with hη
  have hs : (0 : ℝ) < √2 := by positivity
  have hs1 := sqrt_two_gt
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [hη, div_lt_one (by positivity)]; nlinarith
  set X : ℝ := (F : ℝ) / (P * √2) with hX
  have hX0 : 0 ≤ X := by positivity
  set k := ⌊X⌋₊ with hk
  have hke : (k : ℝ) = X - Int.fract X := by
    rw [hk, show ((⌊X⌋₊ : ℕ) : ℝ) = ((⌊X⌋ : ℤ) : ℝ) from natCast_floor_eq_intCast_floor hX0,
      Int.fract]; ring
  obtain ⟨hlo, hhi⟩ := hfr
  rw [div_lt_iff₀ hP'] at hlo
  rw [lt_div_iff₀ hP'] at hhi
  have hFX : (F : ℝ) / √2 = P * X := by rw [hX]; field_simp
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  -- ⌊F/√2⌋ = P k + r - 1
  have hfl : ⌊(F : ℝ) / √2⌋₊ = P * k + (r - 1) := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast [Nat.cast_sub hr1]
    rw [hFX, hke]
    constructor <;> nlinarith
  have hy : ⌊(F : ℝ) / √2⌋₊ + 1 = P * k + r := by rw [hfl]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hy, Nat.mul_add_mod]
  · rw [hy]; push_cast
    have : (F : ℝ) = (P * X) * √2 := by rw [← hFX]; field_simp
    rw [this, hke]; nlinarith
  · rw [hy]; push_cast
    have : (F : ℝ) = (P * X) * √2 := by rw [← hFX]; field_simp
    rw [this, hke]
    have hgap : ((P : ℝ) * (X - Int.fract X) + r) * √2 - P * X * √2 =
        (r - P * Int.fract X) * √2 := by ring
    rw [hgap]
    have hη4 : (2 : ℝ) ^ m * (η * √2) = 1 / 4 := by rw [hη]; field_simp
    calc (2 : ℝ) ^ m * ((r - P * Int.fract X) * √2) < 2 ^ m * (η * √2) := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          exact mul_lt_mul_of_pos_right (by nlinarith) hs
      _ = 1 / 4 := hη4

/-- Good at `m` with numerator prime to `P`. -/
def GoodCop (m P : ℕ) (S : Finset ℕ) : Prop :=
  (Fv S : ℝ) < yOf S * √2 ∧ (2 : ℝ) ^ m * (yOf S * √2 - Fv S) < 1 / 4 ∧ Nat.Coprime (yOf S) P

theorem Fv_union {S H : Finset ℕ} (h : Disjoint S H) : Fv (S ∪ H) = Fv S + Fv H := by
  unfold Fv; exact sum_union h

/-- A uniform per-mode bound `2^U (15/16)^t` with `2n (15/16)^t ≤ 1/4` gives the summed L1
hypothesis of `head_mass_l1`. -/
theorem l1_of_uniform (P m U t : ℕ)
    (hcoef : ∀ d : ℕ, 1 ≤ d → d < 2 * (16 * 2 ^ m * P) →
      ‖∑ S ∈ (Ico 0 U).powerset, ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
        2 ^ U * (15 / 16) ^ t)
    (ht : (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ t ≤ 1 / 4) :
    ∑ d ∈ Ico 1 (2 * (16 * 2 ^ m * P)),
        ‖∑ S ∈ (Ico 0 U).powerset, ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
      2 ^ U * (1 / 4) := by
  set n := 16 * 2 ^ m * P with hn
  calc ∑ d ∈ Ico 1 (2 * n),
        ‖∑ S ∈ (Ico 0 U).powerset, ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖
      ≤ ∑ d ∈ Ico 1 (2 * n), (2 : ℝ) ^ U * (15 / 16) ^ t :=
        sum_le_sum fun d hd => hcoef d (mem_Ico.1 hd).1 (mem_Ico.1 hd).2
    _ = ((2 * n - 1 : ℕ) : ℝ) * (2 ^ U * (15 / 16) ^ t) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (2 * n : ℝ) * (2 ^ U * (15 / 16) ^ t) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : ((2 * n - 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        simpa using this
    _ = 2 ^ U * ((2 * n : ℝ) * (15 / 16) ^ t) := by ring
    _ ≤ 2 ^ U * (1 / 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (2 * n : ℝ) = (2 * (16 * 2 ^ m * P) : ℝ) := by rw [hn]; push_cast; ring
        rw [this]; exact ht

open scoped Classical in
/-- **Per-head mass from the summed L1 bound, unconditional**.
With `n = 16·2^m P`, any low-block length `U` whose normalized coefficients for
`1 ≤ d < 2n` have total L1 mass at most `1/4` (`hL1`), for EVERY head `H ⊆ [U, ∞)` at least
`#{1 ≤ r ≤ P : (r, P) = 1} / (16 n)` of the low blocks `S ⊆ [0, U)` make `S ∪ H` Good at `m` with
numerator prime to `P`.  `head_mass_gen` is the uniform-per-mode special case. -/
theorem head_mass_l1 (P m U : ℕ) (hP : 0 < P)
    (hL1 : ∑ d ∈ Ico 1 (2 * (16 * 2 ^ m * P)),
        ‖∑ S ∈ (Ico 0 U).powerset, ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
      2 ^ U * (1 / 4)) (H : Finset ℕ)
    (hH : ∀ j ∈ H, U ≤ j) :
    (((Icc 1 P).filter (Nat.Coprime · P)).card : ℝ) * 2 ^ U ≤
      16 * (16 * 2 ^ m * P : ℕ) *
        ((Ico 0 U).powerset.filter fun S => GoodCop m P (S ∪ H)).card := by
  set n := 16 * 2 ^ m * P with hn
  set η : ℝ := 1 / (4 * 2 ^ m * √2) with hη
  set δ : ℝ := η / (2 * P) with hδ
  set c : ℝ := (Fv H : ℝ) / (P * √2) with hc
  set x : Finset ℕ → ℝ := fun S => ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) with hx
  set R := (Icc 1 P).filter (Nat.Coprime · P) with hR
  set D := (Ico 0 U).powerset with hD
  have hs : (0 : ℝ) < √2 := by positivity
  have hs1 := sqrt_two_gt
  have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by rw [hη, div_lt_one (by positivity)]; nlinarith
  have hδ0 : 0 < δ := by positivity
  have hn0 : 0 < n := by positivity
  have hnδ : (1 : ℝ) ≤ n * δ := by
    rw [hn, hδ, hη]; push_cast
    rw [show (16 : ℝ) * 2 ^ m * P * (1 / (4 * 2 ^ m * √2) / (2 * P)) = 2 / √2 by
      field_simp; ring, le_div_iff₀ hs]
    linarith
  have hcardD : (D.card : ℝ) = 2 ^ U := by
    rw [hD, card_powerset, Nat.card_Ico, Nat.sub_zero]; push_cast; ring
  -- the summed L1 bound
  have havg : ∑ d ∈ Ico 1 (2 * n), ‖∑ S ∈ D, ee ((d : ℝ) * x S)‖ ≤ D.card * (1 / 4) := by
    rw [hcardD]; exact hL1
  -- one arc per reduced residue
  set Hit : ℕ → Finset (Finset ℕ) := fun r =>
    D.filter fun S => dn (x S - (((r : ℝ) - η / 2) / P - c)) < δ with hHit
  have hmass : ∀ r ∈ R, (D.card : ℝ) ≤ 16 * n * (Hit r).card := fun r _ =>
    fejerMassGen D x n (1 / 4) δ _ hn0 hδ0 hnδ havg le_rfl
  have hxS : ∀ S ∈ D, x S + c = (Fv (S ∪ H) : ℝ) / (P * √2) := fun S hS => by
    have hdis : Disjoint S H := by
      rw [Finset.disjoint_left]; intro j hjS hjH
      have := mem_Ico.1 (mem_powerset.1 hS hjS); have := hH j hjH; omega
    have hxv : x S = (Fv S : ℝ) / (P * √2) := by simp only [hx, Fv]; push_cast; rw [sum_div]
    rw [hxv, hc, Fv_union hdis]; push_cast; rw [add_div]
  have harc : ∀ r ∈ R, ∀ S ∈ Hit r, Int.fract ((Fv (S ∪ H) : ℝ) / (P * √2)) ∈
      Set.Ioo ((r - η) / P) (r / P) := by
    intro r hr S hS
    obtain ⟨hSD, hdn⟩ := mem_filter.1 hS
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hr).1).1
    have hrP : (r : ℝ) ≤ P := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hr).1).2
    rw [← hxS S hSD]
    have hdn' : dn ((x S + c) - ((r : ℝ) - η / 2) / P) < δ := by
      rw [show x S + c - ((r : ℝ) - η / 2) / P = x S - (((r : ℝ) - η / 2) / P - c) by ring]
      exact hdn
    have e1 : ((r : ℝ) - η / 2) / P - δ = (r - η) / P := by rw [hδ]; field_simp; ring
    have e2 : ((r : ℝ) - η / 2) / P + δ = r / P := by rw [hδ]; field_simp; ring
    have hm := fract_mem_of_dn hdn' (by rw [e1]; exact div_nonneg (by linarith) hP'.le)
      (by rw [e2]; exact (div_le_one hP').2 hrP)
    rwa [e1, e2] at hm
  set Tgt := D.filter fun S => GoodCop m P (S ∪ H) with hTgt
  have hsub : R.biUnion Hit ⊆ Tgt := by
    intro S hS
    obtain ⟨r, hr, hSr⟩ := mem_biUnion.1 hS
    have hr1 : 1 ≤ r := (mem_Icc.1 (mem_filter.1 hr).1).1
    have hcop : Nat.Coprime r P := (mem_filter.1 hr).2
    obtain ⟨hmod, g1, g2⟩ := hit_residue P m r (Fv (S ∪ H)) hP hr1 (harc r hr S hSr)
    have hy : yOf (S ∪ H) = ⌊(Fv (S ∪ H) : ℝ) / √2⌋₊ + 1 := rfl
    refine mem_filter.2 ⟨(mem_filter.1 hSr).1, ?_, ?_, ?_⟩
    · rw [hy]; exact g1
    · rw [hy]; exact g2
    · rw [hy]
      have hME : Nat.ModEq P (⌊(Fv (S ∪ H) : ℝ) / √2⌋₊ + 1) r := hmod
      show Nat.gcd _ P = 1
      rw [hME.gcd_eq]; exact hcop
  have hdisj : (R : Set ℕ).PairwiseDisjoint Hit := by
    intro r hr r' hr' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS hS'
    have a := harc r hr S hS
    have b := harc r' hr' S hS'
    rcases lt_or_gt_of_ne hne with h | h
    · have : (r : ℝ) + 1 ≤ r' := by exact_mod_cast h
      have : (r : ℝ) / P < (r' - η) / P := div_lt_div_of_pos_right (by linarith) hP'
      linarith [a.2, b.1]
    · have : (r' : ℝ) + 1 ≤ r := by exact_mod_cast h
      have : (r' : ℝ) / P < (r - η) / P := div_lt_div_of_pos_right (by linarith) hP'
      linarith [a.1, b.2]
  have hcardU := card_biUnion hdisj
  have hle : ((R.biUnion Hit).card : ℝ) ≤ Tgt.card := by exact_mod_cast card_le_card hsub
  have hsum : (R.card : ℝ) * D.card ≤ 16 * n * ∑ r ∈ R, ((Hit r).card : ℝ) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hmass
  rw [hcardD] at hsum
  have : (∑ r ∈ R, ((Hit r).card : ℝ)) = (R.biUnion Hit).card := by
    rw [hcardU]; push_cast; rfl
  rw [this] at hsum
  have hn16 : (0 : ℝ) ≤ 16 * n := by positivity
  calc (R.card : ℝ) * 2 ^ U ≤ 16 * n * (R.biUnion Hit).card := hsum
    _ ≤ 16 * n * Tgt.card := mul_le_mul_of_nonneg_left hle hn16

open scoped Classical in
/-- **Per-head mass, unconditional**: `head_mass_l1` under a uniform per-mode bound
`2^U (15/16)^t` (`hcoef`; `head_mass` takes the escape blocks `U = blk 0 C t`) with
`2n (15/16)^t ≤ 1/4`. -/
theorem head_mass_gen (P m U t : ℕ) (hP : 0 < P)
    (hcoef : ∀ d : ℕ, 1 ≤ d → d < 2 * (16 * 2 ^ m * P) →
      ‖∑ S ∈ (Ico 0 U).powerset, ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
        2 ^ U * (15 / 16) ^ t)
    (ht : (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ t ≤ 1 / 4) (H : Finset ℕ)
    (hH : ∀ j ∈ H, U ≤ j) :
    (((Icc 1 P).filter (Nat.Coprime · P)).card : ℝ) * 2 ^ U ≤
      16 * (16 * 2 ^ m * P : ℕ) *
        ((Ico 0 U).powerset.filter fun S => GoodCop m P (S ∪ H)).card :=
  head_mass_l1 P m U hP (l1_of_uniform P m U t hcoef ht) H hH

open scoped Classical in
/-- `head_mass_gen` on the escape-block length `U = blk 0 C t`. -/
theorem head_mass (P m C t : ℕ) (hP : 0 < P) (hC : P * (2 * (16 * 2 ^ m * P) + P) ≤ 2 * 4 ^ C)
    (ht : (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ t ≤ 1 / 4) (H : Finset ℕ)
    (hH : ∀ j ∈ H, blk 0 C t ≤ j) :
    (((Icc 1 P).filter (Nat.Coprime · P)).card : ℝ) * 2 ^ blk 0 C t ≤
      16 * (16 * 2 ^ m * P : ℕ) *
        ((Ico 0 (blk 0 C t)).powerset.filter fun S => GoodCop m P (S ∪ H)).card :=
  head_mass_gen P m (blk 0 C t) t hP (fun d h1 h2 => by
    have hC' : P * (d + P) ≤ 2 * 4 ^ C := le_trans (Nat.mul_le_mul_left _ (by omega)) hC
    have := coef_bound_fejer P d 0 C hP (by omega) hC' t
    rw [Nat.card_Ico, Nat.sub_zero] at this
    exact this) ht H hH

theorem split_low_high (S : Finset ℕ) (U : ℕ) : S.filter (· < U) ∪ S.filter (U ≤ ·) = S := by
  ext j; simp only [mem_union, mem_filter]; constructor
  · rintro (h | h) <;> exact h.1
  · intro h; by_cases hj : j < U
    · exact Or.inl ⟨h, hj⟩
    · exact Or.inr ⟨h, by omega⟩

open scoped Classical in
/-- The heads of `fam L` above `U`: subsets of `[U, L)` containing `L - 1`. -/
noncomputable def heads (U L : ℕ) : Finset (Finset ℕ) := (Ico U L).powerset.filter (L - 1 ∈ ·)

open scoped Classical in
/-- **Decomposition of the top-bit family** by the digits below and above `U`. -/
theorem fam_decomp (U L : ℕ) (hUL : U + 1 ≤ L) (Q : Finset ℕ → Prop) :
    ((RoughHeads.fam L).filter Q).card =
      ∑ H ∈ heads U L, ((Ico 0 U).powerset.filter fun lo => Q (lo ∪ H)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun S => S.filter (U ≤ ·)) (t := heads U L)]
  · refine sum_congr rfl fun H hH => ?_
    obtain ⟨hHsub, hHtop⟩ := mem_filter.1 hH
    have hHsub' := mem_powerset.1 hHsub
    refine card_nbij' (fun S => S.filter (· < U)) (fun lo => lo ∪ H) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at hS ⊢
      obtain ⟨⟨hfam, hQ⟩, hhd⟩ := hS
      refine ⟨mem_powerset.2 fun j hj => mem_Ico.2 ⟨Nat.zero_le _, (mem_filter.1 hj).2⟩, ?_⟩
      rw [← hhd, split_low_high]; exact hQ
    · intro lo hlo
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at hlo ⊢
      obtain ⟨hlo1, hQ⟩ := hlo
      have hlo1' := mem_powerset.1 hlo1
      refine ⟨⟨?_, hQ⟩, ?_⟩
      · simp only [RoughHeads.fam, mem_filter, mem_powerset]
        refine ⟨fun j hj => ?_, mem_union_right _ hHtop⟩
        rcases mem_union.1 hj with h | h
        · exact mem_range.2 (by have := mem_Ico.1 (hlo1' h); omega)
        · exact mem_range.2 (mem_Ico.1 (hHsub' h)).2
      · ext j
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h | h, hj⟩
          · have := mem_Ico.1 (hlo1' h); omega
          · exact h
        · intro h; exact ⟨Or.inr h, (mem_Ico.1 (hHsub' h)).1⟩
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at hS
      show S.filter (· < U) ∪ H = S
      rw [← hS.2, split_low_high]
    · intro lo hlo
      simp only [coe_filter, Set.mem_ofPred_eq] at hlo
      have hlo1' := mem_powerset.1 hlo.1
      show (lo ∪ H).filter (· < U) = lo
      ext j
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hj⟩
        · exact h
        · have := mem_Ico.1 (hHsub' h); omega
      · intro h; exact ⟨Or.inl h, (mem_Ico.1 (hlo1' h)).2⟩
  · intro S hS
    obtain ⟨hfam, -⟩ := mem_filter.1 hS
    simp only [RoughHeads.fam, mem_filter, mem_powerset] at hfam
    refine mem_filter.2 ⟨mem_powerset.2 fun j hj => ?_, mem_filter.2 ⟨hfam.2, by omega⟩⟩
    obtain ⟨hjS, hUj⟩ := mem_filter.1 hj
    exact mem_Ico.2 ⟨hUj, mem_range.1 (hfam.1 hjS)⟩

open scoped Classical in
/-- **Shell mass from the summed L1 bound, unconditional.**  In every top-bit shell of length
`L ≥ U + 1` (any `U` with the L1 hypothesis `hL1` of `head_mass_l1`), at least a
`#{1 ≤ r ≤ P : (r, P) = 1}/(16 n)` fraction of `fam L` is Good at `m` with numerator prime to
`P`, `n = 16·2^m P`. -/
theorem shell_mass_l1 (P m U L : ℕ) (hP : 0 < P)
    (hL1 : ∑ d ∈ Ico 1 (2 * (16 * 2 ^ m * P)),
        ‖∑ S ∈ (Ico 0 U).powerset, ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
      2 ^ U * (1 / 4)) (hL : U + 1 ≤ L) :
    (((Icc 1 P).filter (Nat.Coprime · P)).card : ℝ) * (RoughHeads.fam L).card ≤
      16 * (16 * 2 ^ m * P : ℕ) * ((RoughHeads.fam L).filter (GoodCop m P)).card := by
  have hall := fam_decomp U L hL (fun _ => True)
  have hgood := fam_decomp U L hL (GoodCop m P)
  simp only [filter_true, card_powerset, Nat.card_Ico, Nat.sub_zero] at hall
  rw [hall, hgood]
  push_cast
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun H hH => ?_
  have hHsub := mem_powerset.1 (mem_filter.1 hH).1
  have := head_mass_l1 P m U hP hL1 H fun j hj => (mem_Ico.1 (hHsub hj)).1
  push_cast at this
  exact this

open scoped Classical in
/-- **Shell mass, unconditional**: `shell_mass_l1` under a uniform per-mode bound (`hcoef`;
`shell_mass` takes `U = blk 0 C t`). -/
theorem shell_mass_gen (P m U t L : ℕ) (hP : 0 < P)
    (hcoef : ∀ d : ℕ, 1 ≤ d → d < 2 * (16 * 2 ^ m * P) →
      ‖∑ S ∈ (Ico 0 U).powerset, ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
        2 ^ U * (15 / 16) ^ t)
    (ht : (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ t ≤ 1 / 4) (hL : U + 1 ≤ L) :
    (((Icc 1 P).filter (Nat.Coprime · P)).card : ℝ) * (RoughHeads.fam L).card ≤
      16 * (16 * 2 ^ m * P : ℕ) * ((RoughHeads.fam L).filter (GoodCop m P)).card :=
  shell_mass_l1 P m U L hP (l1_of_uniform P m U t hcoef ht) hL

open scoped Classical in
/-- `shell_mass_gen` on `U = blk 0 C t`. -/
theorem shell_mass (P m C t L : ℕ) (hP : 0 < P) (hC : P * (2 * (16 * 2 ^ m * P) + P) ≤ 2 * 4 ^ C)
    (ht : (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ t ≤ 1 / 4) (hL : blk 0 C t + 1 ≤ L) :
    (((Icc 1 P).filter (Nat.Coprime · P)).card : ℝ) * (RoughHeads.fam L).card ≤
      16 * (16 * 2 ^ m * P : ℕ) * ((RoughHeads.fam L).filter (GoodCop m P)).card :=
  shell_mass_gen P m (blk 0 C t) t L hP (fun d h1 h2 => by
    have hC' : P * (d + P) ≤ 2 * 4 ^ C := le_trans (Nat.mul_le_mul_left _ (by omega)) hC
    have := coef_bound_fejer P d 0 C hP (by omega) hC' t
    rw [Nat.card_Ico, Nat.sub_zero] at this
    exact this) ht hL

open scoped Classical in
/-- The product of the odd primes below `4^t`. -/
noncomputable def oddPrimorial (t : ℕ) : ℕ :=
  ∏ p ∈ (range (4 ^ t)).filter (fun p => p.Prime ∧ p ≠ 2), p

theorem oddPrimorial_pos (t : ℕ) : 0 < oddPrimorial t :=
  prod_pos fun _ hp => (mem_filter.1 hp).2.1.pos

theorem rgood_of_goodCop (m t : ℕ) (S : Finset ℕ) (h : GoodCop m (oddPrimorial t) S) :
    RoughHeads.RGood m t S := by
  classical
  obtain ⟨g1, g2, hcop⟩ := h
  refine ⟨g1, g2, fun p hp hpy hp2 => ?_⟩
  by_contra hlt
  push Not at hlt
  have hpP : p ∣ oddPrimorial t :=
    dvd_prod_of_mem _ (mem_filter.2 ⟨mem_range.2 hlt, hp, hp2⟩)
  exact (Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hpy, hpP⟩) hcop

open scoped Classical in
/-- **Unconditional rough density in every long shell**.  For every `m` and `t`,
with `P = oddPrimorial t` and `n = 16·2^m P`, there is `U` such that in every top-bit shell of
length `L ≥ U + 1` at least a `#{1 ≤ r ≤ P : (r, P) = 1}/(16 n)` fraction of `fam L` is Good at `m`
with every odd prime factor of the numerator at least `4^t` (`RoughHeads.RGood`). -/
theorem shell_density_rough (m t : ℕ) : ∃ U, ∀ L, U + 1 ≤ L →
    (((Icc 1 (oddPrimorial t)).filter (Nat.Coprime · (oddPrimorial t))).card : ℝ) *
        (RoughHeads.fam L).card ≤
      16 * (16 * 2 ^ m * oddPrimorial t : ℕ) *
        ((RoughHeads.fam L).filter (RoughHeads.RGood m t)).card := by
  set P := oddPrimorial t with hPdef
  have hP := oddPrimorial_pos t
  set n := 16 * 2 ^ m * P with hn
  set C := P * (2 * n + P) with hCdef
  have hC : P * (2 * n + P) ≤ 2 * 4 ^ C := by
    have := Nat.lt_pow_self (show 1 < 4 by norm_num) (n := C)
    omega
  have hn0 : (0 : ℝ) < 8 * n := by positivity
  obtain ⟨t', ht'⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (8 * n) by positivity)
    (show (15 / 16 : ℝ) < 1 by norm_num)
  have ht : (2 * (16 * 2 ^ m * P) : ℝ) * (15 / 16) ^ t' ≤ 1 / 4 := by
    have e : (2 * (16 * 2 ^ m * P) : ℝ) = 2 * n := by rw [hn]; push_cast; ring
    rw [e]
    have : (15 / 16 : ℝ) ^ t' * (8 * n) < 1 := by rwa [lt_div_iff₀ hn0] at ht'
    nlinarith
  refine ⟨blk 0 C t', fun L hL => ?_⟩
  have hm := shell_mass P m C t' L hP hC ht hL
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsub : (RoughHeads.fam L).filter (GoodCop m P) ⊆
      (RoughHeads.fam L).filter (RoughHeads.RGood m t) := by
    intro S hS
    rw [mem_filter] at hS ⊢
    exact ⟨hS.1, rgood_of_goodCop m t S hS.2⟩
  exact_mod_cast card_le_card hsub

open scoped Classical in
/-- The bound is nontrivial: `r = 1` is a reduced residue. -/
theorem one_le_reduced (P : ℕ) (hP : 0 < P) : 1 ≤ ((Icc 1 P).filter (Nat.Coprime · P)).card :=
  card_pos.2 ⟨1, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hP⟩, Nat.coprime_one_left P⟩⟩

end NormalNumbers.SqrtTwoRoutes.LongShell
