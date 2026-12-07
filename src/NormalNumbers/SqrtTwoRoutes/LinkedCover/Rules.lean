/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-! Linked 15-bit cover (edge E5): shared definitions and the sound segment checker.
See `../LinkedFifteen.lean`. -/
namespace NormalNumbers.SqrtTwoRoutes.LinkedCover

/-- All interval endpoints are integers in units of 1/den. -/
def den : ℕ := 50331648000
def slope : ℕ := 64992990000
def lower : ℕ := 2013265920
def margin : ℕ := 301989888
def upper (i j : ℕ) : ℕ := (slope*(2-i)+den*(2-j))/3-lower

/-- An 15-bit word with no adjacent ones, compatible with the preceding bit. -/
def allowed (i a : ℕ) : Prop := a<32768 ∧ a &&& (a/2)=0 ∧ (i=0 ∨ a<16384)

def leftEnd (a b : ℕ) := slope*a+den*b+lower+margin
def rightEnd (a b : ℕ) := slope*a+den*b+upper (a%2) (b%2)-margin

def usable (i j a b : ℕ) (u : ℝ) : Prop :=
  allowed i a ∧ allowed j b ∧ a%2=(b/2)%2 ∧ (leftEnd a b : ℝ) ≤ u ∧ u ≤ (rightEnd a b : ℝ)

/-- Two distinct next x words work at every point in a closed interval. -/
def Covers (i j l h : ℕ) : Prop :=
  ∀ u : ℝ, l ≤ u → u ≤ h →
    ∃ a b c d : ℕ, a ≠ c ∧ usable i j a b u ∧ usable i j c d u

theorem join {i j l m h : ℕ} (first : Covers i j l m)
    (second : Covers i j m h) : Covers i j l h := by
  intro u hl hh
  by_cases he : u ≤ m
  · exact first u hl he
  · exact second u (le_of_not_ge he) hh

-- Each row stores four 15-bit words, least significant field first.
def aWord (g : ℕ) := g%32768
def bWord (g : ℕ) := (g/32768)%32768
def cWord (g : ℕ) := (g/1073741824)%32768
def dWord (g : ℕ) := g/35184372088832
def reach (g : ℕ) :=
  min (rightEnd (aWord g) (bWord g)) (rightEnd (cWord g) (dWord g))
def Good (i j l g : ℕ) : Prop :=
  aWord g ≠ cWord g ∧ allowed i (aWord g) ∧ allowed j (bWord g) ∧ aWord g%2=(bWord g/2)%2 ∧
    allowed i (cWord g) ∧ allowed j (dWord g) ∧ cWord g%2=(dWord g/2)%2 ∧
    leftEnd (aWord g) (bWord g) ≤ l ∧ leftEnd (cWord g) (dWord g) ≤ l

instance (i a : ℕ) : Decidable (allowed i a) := by unfold allowed; infer_instance
instance (i j l g : ℕ) : Decidable (Good i j l g) := by unfold Good; infer_instance

def check (i j : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | g::gs, l, h => decide (Good i j l g) && (decide (h ≤ reach g) || check i j gs (reach g) h)

theorem check_sound (i j : ℕ) (gs : List ℕ) (l h : ℕ)
    (ok : check i j gs l h = true) : Covers i j l h := by
  induction gs generalizing l with
  | nil =>
    simp [check] at ok
  | cons g gs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok.1 with ⟨hac, ha, hb, hab, hc, hd, hcd, hleft, hleft'⟩
    intro u hl hh
    by_cases hu : u ≤ reach g
    · refine ⟨_, _, _, _, hac, ⟨ha,hb,hab,?_,?_⟩, ⟨hc,hd,hcd,?_,?_⟩⟩
      · exact (Nat.cast_le.mpr hleft).trans hl
      · exact hu.trans (Nat.cast_le.mpr (min_le_left _ _))
      · exact (Nat.cast_le.mpr hleft').trans hl
      · exact hu.trans (Nat.cast_le.mpr (min_le_right _ _))
    · have hlt : reach g < h := by exact_mod_cast (lt_of_lt_of_le (lt_of_not_ge hu) hh)
      have hrest : check i j gs (reach g) h = true := by
        simpa [not_le.mpr hlt] using ok.2
      exact ih (reach g) hrest u (le_of_not_ge hu) hh



set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
end NormalNumbers.SqrtTwoRoutes.LinkedCover
