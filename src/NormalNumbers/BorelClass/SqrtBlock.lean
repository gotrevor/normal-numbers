/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.QuadTail
import NormalNumbers.SqrtTwoRoutes.MenuCoverEleven

/-!
# Square roots on average: the first `log₂ m` binary digits of `√(m² + j)`

For `0 ≤ j ≤ 2m` the fractional part of `√(m² + j)` is `√(m² + j) - m`, which is monotone in
`j`, so the `j` whose fractional part lies in `[a, c)` are the integers in
`[2 m a + a², 2 m c + c²)`.  Each dyadic cell of width `2^-ℓ` therefore holds at most
`2m / 2^ℓ + 2` of them (`block_cell_le`).  Summing over the `fib (ℓ + 2)` cells with no `11`
gives `block_free_le`, and summing over `m < M` gives `sqrt_free_le`: all but
`fib (ℓ + 2) (M² / 2^ℓ + 2M)` of the `D < M²` have an `11` among the first `ℓ` fractional binary
digits of `√D`.  At `ℓ ≈ log₂ M` that is about `X^0.847` exceptions among `D < X`.

**Weight.**  Elementary and unconditional; a statement about the family, with the family
member as the averaging variable.  It says nothing about any single `D`, and nothing beyond
depth about `1.44 log₂ m`, where the count bound becomes trivial.  `DeepPrefix` names the open
extension to depth `A log₂ X` (van der Corput territory).
-/

namespace NormalNumbers.BorelClass.SqrtBlock

open NormalNumbers
open NormalNumbers.SqrtTwoRoutes.MenuCount
open NormalNumbers.SqrtTwoRoutes.MenuCoverEleven

/-- The first `ℓ` fractional binary digits of `x` contain no `11`. -/
def PrefixFree (ℓ : ℕ) (x : ℝ) : Prop :=
  ∀ n, n + 1 < ℓ → ¬ OccursAt 2 x [1, 1] n

/-- **FROZEN.**  At most `2m / 2^ℓ + 2` of the `j ≤ 2m` put `fract √(m² + j)` in the dyadic
cell `[k / 2^ℓ, (k + 1) / 2^ℓ)`. -/
theorem block_cell_le (m ℓ k : ℕ) (hm : 0 < m) (hℓ : 0 < ℓ) :
    ((Finset.range (2 * m + 1)).filter fun j : ℕ =>
        ⌊(2 : ℝ) ^ ℓ * Int.fract (Real.sqrt ((m : ℝ) ^ 2 + j))⌋ = (k : ℤ)).card
      ≤ 2 * m / 2 ^ ℓ + 2 := by
  classical
  let S := (Finset.range (2 * m + 1)).filter fun j : ℕ =>
    ⌊(2 : ℝ) ^ ℓ * Int.fract (Real.sqrt ((m : ℝ) ^ 2 + j))⌋ = (k : ℤ)
  change S.card ≤ 2 * m / 2 ^ ℓ + 2
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have haS : a ∈ S := S.min'_mem hS
    have hroot : ∀ {j : ℕ}, j ∈ S →
        (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2 + j) ∧
          Real.sqrt ((m : ℝ) ^ 2 + j) < (m : ℝ) + 1 := by
      intro j hj
      have hjle : j ≤ 2 * m := by
        have := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
        omega
      have hlo : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 + j :=
        le_add_of_nonneg_right (Nat.cast_nonneg j)
      have hhi : (m : ℝ) ^ 2 + j < ((m : ℝ) + 1) ^ 2 := by
        exact_mod_cast (show m ^ 2 + j < (m + 1) ^ 2 by nlinarith)
      constructor
      · simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ m)] using Real.sqrt_le_sqrt hlo
      · simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ m + 1)] using
          Real.sqrt_lt_sqrt (by positivity) hhi
    have hfloor : ∀ {j : ℕ}, j ∈ S →
        ⌊Real.sqrt ((m : ℝ) ^ 2 + j)⌋ = (m : ℤ) := by
      intro j hj
      rw [Int.floor_eq_iff]
      exact hroot hj
    have hclose : ∀ {j : ℕ}, j ∈ S → a ≤ j →
        ((j - a : ℕ) : ℝ) < ((2 * m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ := by
      intro j hj haj
      have hjcell := (Finset.mem_filter.1 hj).2
      have hacell := (Finset.mem_filter.1 haS).2
      have hjbounds := Int.floor_eq_iff.1 hjcell
      have habounds := Int.floor_eq_iff.1 hacell
      have hpow : (0 : ℝ) < 2 ^ ℓ := by positivity
      have hfract : Int.fract (Real.sqrt ((m : ℝ) ^ 2 + j)) -
            Int.fract (Real.sqrt ((m : ℝ) ^ 2 + a)) < 1 / (2 : ℝ) ^ ℓ := by
        rw [lt_div_iff₀ hpow]
        nlinarith
      have hdiff : Real.sqrt ((m : ℝ) ^ 2 + j) -
            Real.sqrt ((m : ℝ) ^ 2 + a) < 1 / (2 : ℝ) ^ ℓ := by
        rw [Int.fract, Int.fract, hfloor hj, hfloor haS] at hfract
        push_cast at hfract
        linarith
      have hsqrtmono : Real.sqrt ((m : ℝ) ^ 2 + a) ≤
          Real.sqrt ((m : ℝ) ^ 2 + j) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (Nat.add_le_add_left haj (m ^ 2)))
      have hsumpos : 0 < Real.sqrt ((m : ℝ) ^ 2 + j) +
          Real.sqrt ((m : ℝ) ^ 2 + a) := by
        have ha := (hroot haS).1
        positivity
      have hsum : Real.sqrt ((m : ℝ) ^ 2 + j) +
          Real.sqrt ((m : ℝ) ^ 2 + a) < (2 * m + 2 : ℕ) := by
        have hjr := (hroot hj).2
        have har := (hroot haS).2
        push_cast
        linarith
      have hsqj := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 + j)
      have hsqa := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 + a)
      calc
        ((j - a : ℕ) : ℝ) =
            (Real.sqrt ((m : ℝ) ^ 2 + j) - Real.sqrt ((m : ℝ) ^ 2 + a)) *
              (Real.sqrt ((m : ℝ) ^ 2 + j) + Real.sqrt ((m : ℝ) ^ 2 + a)) := by
                rw [Nat.cast_sub haj]
                push_cast
                nlinarith
        _ < (1 / (2 : ℝ) ^ ℓ) *
              (Real.sqrt ((m : ℝ) ^ 2 + j) + Real.sqrt ((m : ℝ) ^ 2 + a)) :=
            mul_lt_mul_of_pos_right hdiff hsumpos
        _ < (1 / (2 : ℝ) ^ ℓ) * (2 * m + 2 : ℕ) :=
            mul_lt_mul_of_pos_left hsum (by positivity)
        _ = ((2 * m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ := by ring
    have hB : 0 < 2 ^ ℓ := by positivity
    have hB2 : 2 ≤ 2 ^ ℓ := by
      simpa using (Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ ℓ by omega))
    have hquot : 2 * m + 2 ≤ 2 ^ ℓ * (2 * m / 2 ^ ℓ + 2) := by
      have hdiv := Nat.lt_mul_div_succ (2 * m) hB
      nlinarith
    have hle : (((2 * m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) ≤
        (2 * m / 2 ^ ℓ + 2 : ℕ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)]
      rw [mul_comm]
      have hquot' : 2 * m + 2 ≤ (2 * m / 2 ^ ℓ + 2) * 2 ^ ℓ := by
        simpa [mul_comm] using hquot
      have hquotR : (((2 * m + 2 : ℕ) : ℝ)) ≤
          (((2 * m / 2 ^ ℓ + 2) * 2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast hquot'
      simpa [mul_comm] using hquotR
    calc
      S.card ≤ (Finset.range (2 * m / 2 ^ ℓ + 2)).card := by
        refine Finset.card_le_card_of_injOn (fun j => j - a) (fun j hj => ?_) ?_
        · have haj := S.min'_le j hj
          have hreal := hclose hj haj
          exact Finset.mem_range.2 (by exact_mod_cast hreal.trans_le hle)
        · intro i hi j hj hij
          have hai := S.min'_le i hi
          have haj := S.min'_le j hj
          dsimp only at hij
          omega
      _ = 2 * m / 2 ^ ℓ + 2 := Finset.card_range _
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.zero_le]

open Classical in
/-- **DRAFT (a bound of the shape `fib (ℓ + 2) * (2m / 2^ℓ + C)`).** -/
theorem block_free_le (m ℓ : ℕ) (hm : 0 < m) (hℓ : 0 < ℓ) :
    ((Finset.range (2 * m + 1)).filter fun j : ℕ =>
        PrefixFree ℓ (Real.sqrt ((m : ℝ) ^ 2 + j))).card
      ≤ Nat.fib (ℓ + 2) * (2 * m / 2 ^ ℓ + 2) := by
  let S := (Finset.range (2 * m + 1)).filter fun j : ℕ =>
    PrefixFree ℓ (Real.sqrt ((m : ℝ) ^ 2 + j))
  let A := (free11 ℓ).image Int.toNat
  let cell := fun k : ℕ => (Finset.range (2 * m + 1)).filter fun j : ℕ =>
    ⌊(2 : ℝ) ^ ℓ * Int.fract (Real.sqrt ((m : ℝ) ^ 2 + j))⌋ = (k : ℤ)
  change S.card ≤ Nat.fib (ℓ + 2) * (2 * m / 2 ^ ℓ + 2)
  have hsub : S ⊆ A.biUnion cell := by
    intro j hj
    obtain ⟨hjrange, hjfree⟩ := Finset.mem_filter.1 hj
    let z := Real.sqrt ((m : ℝ) ^ 2 + j)
    let c := code ℓ z
    have hcfree : c ∈ free11 ℓ := by
      apply code_mem_free11
      intro i hi hp
      apply hjfree i hi
      intro q hq
      simp only [List.length_cons, List.length_nil] at hq
      interval_cases q
      · simpa [z] using hp.1
      · simpa [z] using hp.2
    have hc0 : 0 ≤ c := code_nonneg ℓ z
    refine Finset.mem_biUnion.2 ⟨c.toNat, Finset.mem_image.2 ⟨c, hcfree, rfl⟩, ?_⟩
    refine Finset.mem_filter.2 ⟨hjrange, ?_⟩
    change code ℓ z = (c.toNat : ℤ)
    rw [Int.toNat_of_nonneg hc0]
  have hA : A.card ≤ Nat.fib (ℓ + 2) :=
    Finset.card_image_le.trans (card_free11 ℓ)
  calc
    S.card ≤ (A.biUnion cell).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ A, (cell k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ A, (2 * m / 2 ^ ℓ + 2) :=
      Finset.sum_le_sum fun k _ => block_cell_le m ℓ k hm hℓ
    _ = A.card * (2 * m / 2 ^ ℓ + 2) := by simp
    _ ≤ Nat.fib (ℓ + 2) * (2 * m / 2 ^ ℓ + 2) := Nat.mul_le_mul_right _ hA

open Classical in
/-- **DRAFT (a bound of the shape `fib (ℓ + 2) * (M² / 2^ℓ + C M)`).**
Among `D < M²`, few square roots avoid `11` in their first `ℓ` fractional digits. -/
theorem sqrt_free_le (M ℓ : ℕ) (hM : 0 < M) (hℓ : 0 < ℓ) :
    ((Finset.range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card
      ≤ Nat.fib (ℓ + 2) * (M ^ 2 / 2 ^ ℓ + 2 * M) := by
  let T := (Finset.range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)
  let block := fun m : ℕ => (Finset.range (2 * m + 1)).filter fun j : ℕ =>
    PrefixFree ℓ (Real.sqrt ((m : ℝ) ^ 2 + j))
  let shifted := fun m : ℕ => (block m).image fun j => m ^ 2 + j
  change T.card ≤ Nat.fib (ℓ + 2) * (M ^ 2 / 2 ^ ℓ + 2 * M)
  have hsub : T ⊆ (Finset.range M).biUnion shifted := by
    intro D hD
    obtain ⟨hDrange, hDfree⟩ := Finset.mem_filter.1 hD
    let m := Nat.sqrt D
    have hm2 : m ^ 2 ≤ D := by simpa [pow_two] using Nat.sqrt_le D
    have hmM : m < M := by
      rw [Nat.sqrt_lt]
      simpa [pow_two] using Finset.mem_range.1 hDrange
    have hj : D - m ^ 2 < 2 * m + 1 := by
      have hs := Nat.lt_succ_sqrt D
      change D < (m + 1) * (m + 1) at hs
      have hdecomp : m ^ 2 + (D - m ^ 2) = D := Nat.add_sub_of_le hm2
      rw [← hdecomp] at hs
      nlinarith
    refine Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hmM, Finset.mem_image.2 ⟨D - m ^ 2, ?_, ?_⟩⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_⟩
      have harg : (m : ℝ) ^ 2 + (D - m ^ 2 : ℕ) = (D : ℝ) := by
        rw [Nat.cast_sub hm2]
        push_cast
        ring
      simpa [harg] using hDfree
    · omega
  have hblock : ∀ m ∈ Finset.range M,
      (block m).card ≤ Nat.fib (ℓ + 2) * (2 * m / 2 ^ ℓ + 2) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst m
      calc
        (block 0).card ≤ (Finset.range (2 * 0 + 1)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := by simp
        _ ≤ Nat.fib (ℓ + 2) * (2 * 0 / 2 ^ ℓ + 2) := by
          have hfib : 0 < Nat.fib (ℓ + 2) := Nat.fib_pos.2 (by omega)
          have hone : 1 ≤ Nat.fib (ℓ + 2) * 2 := by
            calc
            1 ≤ 1 * 2 := by norm_num
            _ ≤ Nat.fib (ℓ + 2) * 2 := Nat.mul_le_mul_right 2 hfib
          simpa using hone
    · exact block_free_le m ℓ (Nat.pos_of_ne_zero hm0) hℓ
  have hsumdiv : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, 2 * m / 2 ^ ℓ) ≤
        (∑ m ∈ Finset.range N, 2 * m) / 2 ^ ℓ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (Nat.add_le_add_right ih _).trans (Nat.add_div_le_add_div _ _ _)
  have htwosum : (∑ m ∈ Finset.range M, 2 * m) = M * (M - 1) := by
    rw [← Finset.mul_sum]
    simpa [mul_comm] using Finset.sum_range_id_mul_two M
  have hinner : (∑ m ∈ Finset.range M, (2 * m / 2 ^ ℓ + 2)) ≤
      M ^ 2 / 2 ^ ℓ + 2 * M := by
    rw [Finset.sum_add_distrib]
    have hdiv := hsumdiv M
    rw [htwosum] at hdiv
    have hprod : M * (M - 1) ≤ M ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_left M (Nat.sub_le M 1)
    have hmain := hdiv.trans (Nat.div_le_div_right hprod)
    simpa [Finset.sum_const, pow_two, mul_comm] using Nat.add_le_add_right hmain (2 * M)
  calc
    T.card ≤ ((Finset.range M).biUnion shifted).card := Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Finset.range M, (shifted m).card := Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.range M, (block m).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ m ∈ Finset.range M, Nat.fib (ℓ + 2) * (2 * m / 2 ^ ℓ + 2) :=
      Finset.sum_le_sum hblock
    _ = Nat.fib (ℓ + 2) * ∑ m ∈ Finset.range M, (2 * m / 2 ^ ℓ + 2) := by
      rw [Finset.mul_sum]
    _ ≤ Nat.fib (ℓ + 2) * (M ^ 2 / 2 ^ ℓ + 2 * M) := Nat.mul_le_mul_left _ hinner

open Classical in
/-- **Open node.**  Power saving at depth `A log₂ X`: the number of `D < X` whose `√D` avoids
`11` through digit `A * Nat.log 2 X` is `O(X^θ)`. -/
def DeepPrefix (A : ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ X : ℕ,
    (((Finset.range X).filter fun D : ℕ =>
        PrefixFree (A * Nat.log 2 X) (Real.sqrt D)).card : ℝ) ≤ C * (X : ℝ) ^ θ

end NormalNumbers.BorelClass.SqrtBlock
