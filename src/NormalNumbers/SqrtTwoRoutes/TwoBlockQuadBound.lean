/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrioMaskWords
import NormalNumbers.SqrtTwoRoutes.BadComplexityControl
import NormalNumbers.SqrtTwoRoutes.BadEight

/-!
# Recurrent four-bit words in multiples of a two-block badly approximable point

Read `BadEight.lean` and `BadComplexityControl.lean`.

For any two distinct blocks at a common width `≥ 4`, an explicit selector concatenating them gives
a badly approximable point `y s` (`bad_y`).  **`bound`**: a checked two-endpoint carry and
word-mask certificate (`check s m mask = true`) bounds the recurrent four-bit words of `m · y s` by
the mask.  This is the reusable reader behind `FiveQuadPools` and `SixQuadPools`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TwoBlockQuadBound
open NormalNumbers RecurrentComplexity TriplePin TwoFrequency PeriodicSound WindowedBlock
  FiveBitEscape
open DiophantineControl PowThreeCells PowThreeBridge SchmidtGames

structure Blocks where
  width : ℕ
  first : ℕ
  second : ℕ
  different : first ≠ second
  bounds : 4 ≤ width ∧ first+2 ≤ 2^width ∧ second+2 ≤ 2^width

def Blocks.choices (s : Blocks) := [s.first,s.second]
private def pack (p u v w : ℕ) := 2^(2*p)*u+2^p*v+w

def wordSet (mask : ℕ) := (Finset.range 16).filter fun z => mask.testBit z

def check (s : Blocks) (m mask : ℕ) :=
  let p := s.width
  (s.choices).all fun u => (s.choices).all fun v => (s.choices).all fun w =>
  (List.range p).all fun r =>
    let a := m*pack p u v w
    let d := 2^(3*p-4-r)
    decide (a/d=(a+(m-1))/d) && mask.testBit (a/d%16)

private noncomputable def B (s : Blocks) := BadEight.badSelP (s.width) (s.first) (s.second)
noncomputable def y (s : Blocks) := blockReal (s.width) (B s)

private theorem pick (s : Blocks) (j : ℕ) : B s j ∈ s.choices := by
  simpa [Blocks.choices,B] using BadEight.badSelP_cases (s.width) (s.first) (s.second) j

theorem bad_y (s : Blocks) : y s ∈ Bad := by
  have hp := (s.bounds).1
  simpa [y,B] using BadEight.bad_point (Q:=1) (j₀:=0) (p:=s.width) (U:=s.first) (U':=s.second)
    (by decide) (by omega) s.different

private theorem splitWord (x : ℝ) (a b n : ℕ) :
    qk x (a+b) n = 2^b*qk x a n + qk x b (n+a) := by
  have e := EightBridge.floor_pow_split x n a b
  rw [← qk_cast,← qk_cast,← qk_cast] at e
  exact_mod_cast e

private theorem packed (s : Blocks) (j : ℕ) :
    qk (y s) (3*s.width) (s.width*j) = pack (s.width) (B s j) (B s (j+1)) (B s (j+2)) := by
  let p := s.width
  have ⟨hp,hs⟩ := s.bounds
  have fit (i : ℕ) : B s i+2 ≤ 2^p := by
    have h := pick s i
    simp only [Blocks.choices,List.mem_cons,List.not_mem_nil,or_false] at h
    dsimp [p]; omega
  have block (i : ℕ) : qk (y s) p (p*i) = B s i := by
    simpa [y,p] using BadComplexityControl.qk_block (show 1 ≤ p by dsimp [p]; omega) fit 0 0 i
  change qk (y s) (3*p) (p*j) = pack p _ _ _
  rw [show 3*p=p+2*p by omega,splitWord,block,show 2*p=p+p by omega,
    splitWord, show p*j+p=p*(j+1) by ring,block,show p*(j+1)+p=p*(j+2) by ring,block]
  unfold pack
  rw [show 2*p=p+p by omega]
  omega

theorem bound {s : Blocks} {m mask : ℕ} (pos : 0 < m) (chk : check s m mask=true) :
    (recK ((m:ℝ)*y s) 4).card ≤ (wordSet mask).card := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨small,recur⟩ := mem_recK.mp hz
  obtain ⟨n,_,rfl⟩ := recur 0
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr small,?_⟩
  let p := s.width
  have hp : 4 ≤ p := (s.bounds).1
  let j := n/p
  let r := n%p
  have hr : r < p := Nat.mod_lt _ (by omega)
  let a := m*pack p (B s j) (B s (j+1)) (B s (j+2))
  let d := 2^(3*p-4-r)
  have h₁ := List.all_eq_true.mp chk _ (pick s j)
  have h₂ := List.all_eq_true.mp h₁ _ (pick s (j+1))
  have h₃ := List.all_eq_true.mp h₂ _ (pick s (j+2))
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₃ r (List.mem_range.mpr hr))
  have he : a/d = (a+(m-1))/d := of_decide_eq_true h.1
  let c := cellQ m (y s) (p*j+3*p)
  have hc : c < m := cellQ_lt pos _ _
  have eq : (a+c)/d = a/d := le_antisymm
    ((Nat.div_le_div_right (show a+c ≤ a+(m-1) by omega)).trans he.ge)
    (Nat.div_le_div_right (by omega))
  have word := TrioMaskWords.qk_mul m (y s) (3*p) (p*j)
  rw [show qk (y s) (3*p) (p*j) = _ from packed s j] at word
  change qk ((m:ℝ)*y s) (3*p) (p*j) = (a+c)%2^(3*p) at word
  have mid := BadComplexityControl.qk_mid ((m:ℝ)*y s) (p*j) r 4 (3*p-4-r)
  rw [show r+4+(3*p-4-r)=3*p by omega,word] at mid
  have dv : 2^(4+(3*p-4-r)) ∣ (2:ℕ)^(3*p) := Nat.pow_dvd_pow _ (by omega)
  rw [Nat.mod_mod_of_dvd _ dv,pow_add,mul_comm (2^4),Nat.mod_mul_right_div_self] at mid
  change qk ((m:ℝ)*y s) 4 (p*j+r) = (a+c)/d%16 at mid
  rw [Nat.div_add_mod] at mid
  rw [mid,eq]
  exact h.2

end NormalNumbers.SqrtTwoRoutes.TwoBlockQuadBound
