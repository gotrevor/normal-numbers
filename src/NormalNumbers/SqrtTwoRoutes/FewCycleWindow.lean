/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DictionaryWindow
import NormalNumbers.SqrtTwoRoutes.RecurrentComplexity

/-!
# Few periodic segments give a linear deadline

`Segments digits P G r a b`: `[a, b)` splits into at most
`r` periodic blocks of period `<= P`, each after a gap `<= G`, and a final gap `<= G`.  For `x`
with `Sep x C e`, **`bound`**: `b <= (e+1)^r a + overhead e L P G r`.  For `sqrt 2` (`e = 1`):
**`sqrt_two_bound`** (`r = 3`, slope 8) and **`sqrt_two_menu`**.
-/

namespace NormalNumbers.SqrtTwoRoutes.FewCycleWindow
open DictionaryWindow PeriodicBlocks TwoFrequencyDivergence RecurrentComplexity

/-- A short gap before each periodic segment and a final short gap.
Unused periodic-segment budget is allowed. Endpoints are half-open. -/
inductive Segments (digits : ℕ → ℕ) (P G : ℕ) : ℕ → ℕ → ℕ → Prop
  | short {r a b : ℕ} (bound : b ≤ a+G) : Segments digits P G r a b
  | run {r a c t b p : ℕ} (gap : c ≤ a+G) (hp : 1 ≤ p) (hP : p ≤ P)
      (periodic : PerSeq digits p c t) (rest : Segments digits P G r t b) :
      Segments digits P G (r+1) a b

/-- The additive allowance when there are at most r long segments. -/
def overhead (e L P G : ℕ) : ℕ → ℕ
  | 0 => G
  | r+1 => (e+1)^r*((e+1)*(G+P)+L) + overhead e L P G r

private theorem overhead_ge (e L P G r : ℕ) : G ≤ overhead e L P G r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih => simp only [overhead]; omega

theorem bound {x C : ℝ} {e L P G r a b : ℕ} (hC : 0 < C) (hL : 1 ≤ (2:ℝ)^L*C)
    (sep : Sep x C e) (h : Segments (dig x) P G r a b) :
    b ≤ (e+1)^r*a + overhead e L P G r := by
  induction h with
  | @short r a b hb =>
    have ha : a ≤ (e+1)^r*a := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    exact hb.trans (Nat.add_le_add ha (overhead_ge ..))
  | @run r a c t b p gap hp hP periodic rest ih =>
    have h := block_bound hC hL sep hp periodic
    have cp : c+p ≤ a+G+P := by omega
    have scale := Nat.mul_le_mul_right e cp
    have ht : t ≤ (e+1)*a + ((e+1)*(G+P)+L) := by nlinarith
    calc
      _ ≤ (e+1)^r*t + overhead e L P G r := ih
      _ ≤ (e+1)^r*((e+1)*a+((e+1)*(G+P)+L)) + overhead e L P G r := by gcongr
      _ = _ := by simp only [overhead,pow_succ]; ring

theorem sqrt_two_bound {P G N E : ℕ} (h : Segments (dig (Real.sqrt 2)) P G 3 N E) :
    E ≤ 8*N + (15*G+14*P+14) := by
  have sep : Sep (Real.sqrt 2) (1/4) 1 := by
    intro q hq p
    simpa [pow_one,div_eq_mul_inv,mul_comm] using sep_sqrt_two hq p
  have hb := bound (by norm_num : 0 < (1/4:ℝ)) (by norm_num : 1 ≤ (2:ℝ)^2*(1/4)) sep h
  simpa only [overhead] using (show E ≤ 8*N+(15*G+14*P+14) by simp only [overhead] at hb; omega)

/-- A graph certificate supplies the decomposition when all menu members omit
a word in [N,E).  The arithmetic then supplies one complete member in [N,8N+B). -/
theorem sqrt_two_menu {M P G : ℕ} (m : Fin M → ℕ)
    (graph : ∀ N E : ℕ, N < E → ∀ f : Fin M → Fin 8,
      (∀ j i, N ≤ i → i < E → qk ((m j:ℝ)*Real.sqrt 2) 3 i ≠ (f j).val) →
      Segments (dig (Real.sqrt 2)) P G 3 N E) (N : ℕ) :
    ∃ j, ∀ w : Fin 8, ∃ i, N ≤ i ∧ i < 8*N+(15*G+14*P+15) ∧
      qk ((m j:ℝ)*Real.sqrt 2) 3 i = w.val := by
  classical
  by_contra! bad
  choose f hf using bad
  have h := sqrt_two_bound (graph N (8*N+(15*G+14*P+15)) (by omega) f hf)
  omega

#print axioms sqrt_two_bound
#print axioms sqrt_two_menu
end NormalNumbers.SqrtTwoRoutes.FewCycleWindow
