/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BadComplexityControl
import NormalNumbers.SqrtTwoRoutes.BadEight
import NormalNumbers.SqrtTwoRoutes.KempnerWidthProfile

/-!
# A badly approximable point with exactly the Kempner four-bit dictionaries

Read `KempnerWidthProfile.lean`, `BadEight.lean` and `SixQuadPools.lean`.

`x` is the `BadEight` selector reading radix-`2048` digits `0` / `1` (`bad`: `x ∈ Bad`).  The two
symbols recur by irrationality, the multiplication has no cross-block carries, and an aligned
22-bit word gives the readout.

* **`exact`**: for every `m < 256` (even and zero included), `m x` has exactly the recurrent
  width-four dictionary of `m K`.  `twelve_cap`: at most twelve words.
* **`twelve_iff`**: exactly `167, 189, 215, 229, 235` reach twelve on this `x`.
* **`trial_winner`**: on a proposed twenty-member menu (`trial`), `215` is the
  sole winner for this input, checked without assuming the proposed universal lower certificate.

**Weight.**  Twelve is a sharp upper bound for a universal guarantee over badly approximable
irrationals.  One explicit control input; silent on `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.BadKempnerQuads
open NormalNumbers TriplePin PeriodicSound DiophantineControl RecurrentComplexity
open DyadicLevels KempnerWidthProfile SchmidtGames

private noncomputable def B := BadEight.badSelP 11 0 1
noncomputable def x := blockReal 11 B
theorem bad : x ∈ Bad := by
  simpa [x,B] using BadEight.bad_point (Q:=1) (j₀:=0) (p:=11) (U:=0) (U':=1)
    (by decide) (by decide) (by decide)
private theorem bit (j : ℕ) : B j = 0 ∨ B j = 1 := BadEight.badSelP_cases _ _ _ j
private theorem fit (j : ℕ) : B j+2 ≤ 2^11 := by have := bit j; omega

/-- Eventual constancy would turn the tail into a rational geometric series. -/
private theorem late {u : ℕ} (hu : u<2) (N : ℕ) : ∃ j ≥ N, B j = u := by
  by_contra! absent
  have const (j : ℕ) : B (j+N) = 1-u := by
    have h := absent (j+N) (by omega)
    have := bit (j+N)
    omega
  obtain ⟨F,hF⟩ := blockReal_tail (by decide : 1 ≤ 11) fit N
  have eq : blockReal 11 (fun j => B (j+N)) = ((1-u:ℕ):ℝ)/2047 := by
    unfold blockReal
    simp_rw [const]
    rw [tsum_geom_c (by decide)]
    norm_num
  rw [eq] at hF
  have irr := (BadEscape.irrational_of_bad bad).natCast_mul (m:=(2^11)^N) (by positivity)
  apply irr.ne_rat ((F:ℚ) + (1-u:ℕ)/2047)
  push_cast
  norm_num [x] at hF ⊢
  exact hF

private def readWord (m u r : ℕ) := (m*u*2048 / 2^(18-r)) % 16
private def words (m : ℕ) := (Finset.range 2).biUnion fun u =>
  (Finset.range 11).image (fun r => readWord m u r)

private theorem no_carry : ∀ m : Fin 256, ∀ u v : Fin 2, ∀ r : Fin 11,
    (2^11*(m.val*u.val)+m.val*v.val)/2^(18-r.val)%16 = readWord m.val u.val r.val := by
  decide +kernel

private theorem same_dictionary : ∀ m : Fin 256, words m = dictionary m 8 4 := by decide +kernel

private theorem reading {m : ℕ} (hm : m<256) (j r : ℕ) (hr : r<11) :
    qk ((m:ℝ)*x) 4 (11*j+r) = readWord m (B j) r := by
  let C := fun i => m * B i
  have fits (i : ℕ) : C i+2 ≤ 2^11 := by
    rcases bit i with h|h <;> simp [C,h]; omega
  have product : (m:ℝ)*x = blockReal 11 C := by
    simpa [x] using mul_blockReal (B:=B) (by decide : 1 ≤ 11) fits m 0 (fun i => by simp [C])
  have block (i : ℕ) : qk ((m:ℝ)*x) 11 (11*i) = C i := by
    rw [product]
    simpa using BadComplexityControl.qk_block (by decide : 1 ≤ 11) fits 0 0 i
  have split := EightBridge.floor_pow_split ((m:ℝ)*x) (11*j) 11 11
  rw [←qk_cast,←qk_cast,←qk_cast] at split
  have joined : qk ((m:ℝ)*x) 22 (11*j) = 2^11 * C j + C (j+1) := by
    rw [block,show 11*j+11=11*(j+1) by ring,block] at split
    exact_mod_cast split
  have mid := BadComplexityControl.qk_mid ((m:ℝ)*x) (11*j) r 4 (18-r)
  rw [show r+4+(18-r)=22 by omega,joined,pow_add,mul_comm (2^4),Nat.mod_mul_right_div_self] at mid
  rw [mid]
  exact no_carry ⟨m,hm⟩ ⟨B j,by rcases bit j with h|h <;> omega⟩
    ⟨B (j+1),by rcases bit (j+1) with h|h <;> omega⟩ ⟨r,hr⟩

/-- A single badly approximable point has exactly the Kempner recurrent four-bit
dictionary simultaneously for every multiplier below 256. -/
theorem exact {m : ℕ} (hm : m<256) : recK ((m:ℝ)*x) 4 = recK ((m:ℝ)*K) 4 := by
  rw [exact_dictionary (b:=8) hm (by decide),
    ←show words m = dictionary m 8 4 from same_dictionary ⟨m,hm⟩]
  ext w
  simp only [words, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, mem_recK]
  constructor
  · rintro ⟨_,recur⟩
    obtain ⟨n,_,h⟩ := recur 0
    let j := n/11
    let r := n%11
    have hr : r < 11 := Nat.mod_lt _ (by decide)
    refine ⟨B j,by rcases bit j with b|b <;> omega,r,hr,?_⟩
    rw [← reading hm j r hr, Nat.div_add_mod]
    exact h
  · rintro ⟨u,hu,r,hr,rfl⟩
    refine ⟨Nat.mod_lt _ (by decide),fun N => ?_⟩
    obtain ⟨j,hj,hB⟩ := late hu N
    exact ⟨11*j+r,by omega,by rw [reading hm j r hr,hB]⟩

theorem twelve_cap {m : ℕ} (hm : m<256) : (recK ((m:ℝ)*x) 4).card ≤ 12 := by
  rw [exact hm]
  exact uniform_cap (m:=m) (b:=8) (k:=4) hm (by decide)

private theorem counts : ∀ m : Fin 256,
    decide ((words m).card = 12) = ([167,189,215,229,235] : List ℕ).contains m.val := by
  decide +kernel

/-- The five possible multipliers attain twelve on this explicit badly approximable input. -/
theorem twelve_iff {m : ℕ} (hm : m<256) :
    (recK ((m:ℝ)*x) 4).card = 12 ↔ m ∈ ([167,189,215,229,235] : List ℕ) := by
  rw [exact hm,exact_dictionary (b:=8) hm (by decide),
    ←show words m = dictionary m 8 4 from same_dictionary ⟨m,hm⟩]
  have h := counts ⟨m,hm⟩
  simpa using congrArg (fun b : Bool => b = true) h

def trial := KempnerWidthProfile.menu ++ [139,157,191,209,215,241]

/-- In the proposed twenty-member menu this input has a unique winner, 215,
regardless of whether the universal positive certificate succeeds. -/
theorem trial_winner {m : ℕ} (hm : m ∈ trial) :
    12 ≤ (recK ((m:ℝ)*x) 4).card ↔ m=215 := by
  have range : ∀ m ∈ trial, m<256 := by decide
  have pool : ∀ m ∈ trial, m ∈ ([167,189,215,229,235] : List ℕ) ↔ m=215 := by decide
  have h := twelve_iff (range m hm)
  have lim := twelve_cap (range m hm)
  exact (show 12 ≤ (recK ((m:ℝ)*x) 4).card ↔ (recK ((m:ℝ)*x) 4).card = 12 by omega).trans
    (h.trans (pool m hm))

end NormalNumbers.SqrtTwoRoutes.BadKempnerQuads
