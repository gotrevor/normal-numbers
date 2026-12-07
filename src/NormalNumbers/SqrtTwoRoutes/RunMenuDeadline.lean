/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FewCycleWindow
import NormalNumbers.SqrtTwoRoutes.RunBudgetSegments
import NormalNumbers.SqrtTwoRoutes.MenuGridWalk
import NormalNumbers.SqrtTwoRoutes.MenuGrid14
import NormalNumbers.SqrtTwoRoutes.FullDictWords
import NormalNumbers.SqrtTwoRoutes.TrioLanguageWords

/-!
# A run-budget certificate gives a deadline of slope `2 ^ r`

The itinerary is `MenuGridWalk`, and D14's grid is `MenuGrid14`.  `Paths d P G r`: every path of
grid cells that avoids one omitted label per multiplier at every vertex and follows the doubling
successor ranges reads `RunSegments` with at most `r` runs.  **`deadline`**: some menu member shows
all eight triples in `[N, 2^r N + overhead + 1)`; **`two`** (`4N + 7G + 6P + 7`); **`fourteen`**
(`8N + 91995`).
-/

namespace NormalNumbers.SqrtTwoRoutes.RunMenuDeadline
open NormalNumbers MenuCert RecurrentComplexity TwoFrequencyDivergence
open DictionaryWindow RunBudgetSegments FewCycleWindow

/-- The certificate interface, including a legality check at isolated vertices. -/
def Paths (d : Data) (P G r : ℕ) : Prop :=
  ∀ (f : Fin d.menu.length → Fin 8) (s g : ℕ → ℕ) (N E : ℕ), N < E →
    (∀ i, N ≤ i → i < E → s i < d.K ∧ ∀ k : Fin d.menu.length, d.lab k (s i) ≠ (f k).val) →
    (∀ i, N ≤ i → i+1 < E → d.A (s i) ≤ s (i+1) ∧ s (i+1) < d.B (s i)) →
    RunSegments (fun i => g (s i)) P G r N E

private theorem segments {digits : ℕ → ℕ} {P G r N E : ℕ}
    (h : RunSegments digits P G r N E) : Segments digits P G r N E := by
  induction h with
  | short bound => exact .short bound
  | run gap hp hP periodic _ ih => exact .run gap hp hP periodic ih

/-- A certificate with r runs gives slope 2^r for the actual multiples of sqrt two. -/
theorem deadline (d : Data) (hg : d.globalOK = true) (hD : 0 < d.D)
    (one : Fin d.menu.length) (hone : d.mul one = 1)
    {P G r : ℕ} (paths : Paths d P G r) (N : ℕ) :
    ∃ m ∈ d.menu, ∀ w < 8, ∃ i, N ≤ i ∧ i < 2^r*N + overhead 1 2 P G r + 1 ∧
      qk ((m:ℝ)*Real.sqrt 2) 3 i = w := by
  classical
  obtain ⟨s,small,step,read,_⟩ := MenuGridWalk.itinerary d hg hD (Real.sqrt 2)
  let g := fun j => d.lab one (j : ℕ) / 4 % 2
  have digits : dig (Real.sqrt 2) = fun i => g (s i) := by
    funext i
    have h := FullDictWords.qk_sub (Real.sqrt 2) (w:=1) (k:=3) (s:=2) (by decide) i
    have hit := read one i
    rw [hone] at hit
    change TriplePin.dg (Real.sqrt 2) i = _
    simpa [g,TrioLanguageWords.qk_one,Nat.shiftRight_eq_div_pow,
      show qk (Real.sqrt 2) 3 i = d.lab one (s i) by simpa using hit] using h
  let E := 2^r*N+overhead 1 2 P G r+1
  have lower : N ≤ 2^r*N := Nat.le_mul_of_pos_left _ (by positivity)
  have wide : N < E := by dsimp [E]; omega
  by_contra! bad
  have missing (k : Fin d.menu.length) : ∃ w : Fin 8, ∀ i, N ≤ i → i < E → d.lab k (s i) ≠ w.val := by
    have mem : d.mul k ∈ d.menu := by simp [Data.mul]
    obtain ⟨w,hw,skip⟩ := bad _ mem
    exact ⟨⟨w,hw⟩,fun i hi he => by rw [←read]; exact skip i hi he⟩
  choose f missed using missing
  have h := segments (paths f s g N E wide (fun i lo hi => ⟨small i,fun k => missed k i lo hi⟩)
    (fun i _ _ => (step i).2.2))
  rw [←digits] at h
  have sep : Sep (Real.sqrt 2) (1/4) 1 := by
    intro q hq p
    simpa [pow_one,div_eq_mul_inv,mul_comm] using sep_sqrt_two hq p
  have impossible := bound (by norm_num : 0 < (1/4:ℝ)) (by norm_num : 1 ≤ (2:ℝ)^2*(1/4)) sep h
  change 2^r*N+overhead 1 2 P G r+1 ≤ 2^r*N+overhead 1 2 P G r at impossible
  omega

theorem two (d : Data) (hg : d.globalOK = true) (hD : 0 < d.D)
    (one : Fin d.menu.length) (hone : d.mul one = 1) {P G : ℕ} (paths : Paths d P G 2) (N : ℕ) :
    ∃ m ∈ d.menu, ∀ w < 8, ∃ i, N ≤ i ∧ i < 4*N+7*G+6*P+7 ∧
      qk ((m:ℝ)*Real.sqrt 2) 3 i = w := by
  have eq : 2^2*N + overhead 1 2 P G 2 + 1 = 4*N+7*G+6*P+7 := by
    simp only [overhead]; ring
  rw [←eq]
  exact deadline d hg hD one hone paths N

theorem fourteen (paths : Paths D14.grid 30 6104 3) (N : ℕ) :
    ∃ m ∈ D14.grid.menu, ∀ w < 8, ∃ i, N ≤ i ∧ i < 8*N+91995 ∧
      qk ((m:ℝ)*Real.sqrt 2) 3 i = w := by
  have h := deadline D14.grid D14.grid_global_ok (by decide) ⟨0,by decide⟩ (by decide) paths N
  rw [show overhead 1 2 30 6104 3 = 91994 by decide, Nat.add_assoc] at h
  exact h

end NormalNumbers.SqrtTwoRoutes.RunMenuDeadline
