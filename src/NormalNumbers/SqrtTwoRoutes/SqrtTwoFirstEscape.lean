/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveDrift

/-!
# `√2` meets `SubwindowEscape` on `[0, 67]`, and not before

Exact cells of `√2` at `n < 67` come from integer square
roots (`cell_correct`).

* **`escape67`**: `SubwindowEscape (√2) 0 67`: every one of the 718 `FiveWindow` certificates
  loses its drift on one of the two subwindows `[20, 67)` (centered counts `(3, 3, 1, 13, 9)`) or
  `[40, 67)` (`(-3, -3, 9, -7, 13)`).  So by `member_of_subwindows` one member of `√2, 3√2, 5√2`
  has all eight triples starting in `[0, 67]` (a finite check, not a recurrence statement).
* **`no_escape_through_66`**: for `T ≤ 66` the first certificate of key `323` drifts on every
  subwindow (explicit potential along the actual cells), so `SubwindowEscape (√2) 0 T` fails.

**Weight.**  A finite computation on one window.  It says nothing about arbitrarily late or
prescribed growing windows, which remain OPEN for `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveWindow.SqrtExample
open DepthOneKeys (cell)
open BalanceDrift (centered)
open LocalWindow (pairM)

def scale (n : ℕ) := 2 ^ n
def lower (n : ℕ) := (2 * (scale n)^2).sqrt
def upperCell (n : ℕ) := (2 * (120 * scale n)^2).sqrt
def digitCell (n : ℕ) := upperCell n - 120 * lower n

private theorem checks : ∀ n : Fin 67,
    (lower n)^2 ≤ 2 * (scale n)^2 ∧ 2 * (scale n)^2 < (lower n+1)^2 ∧
    (upperCell n)^2 ≤ 2 * (120 * scale n)^2 ∧ 2 * (120 * scale n)^2 < (upperCell n+1)^2 ∧
    120 * lower n ≤ upperCell n := by decide +kernel

private theorem bounds (a b : ℕ) (h : a^2 ≤ 2*b^2) (hh : 2*b^2 < (a+1)^2) :
    (a:ℝ) ≤ b*Real.sqrt 2 ∧ (b:ℝ)*Real.sqrt 2 < (a:ℝ)+1 := by
  have he : ((b:ℝ)*Real.sqrt 2)^2=2*(b:ℝ)^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num)]; ring
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [he]; exact_mod_cast h
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [he]; exact_mod_cast hh

theorem cell_correct {n : ℕ} (hn : n < 67) : cell (Real.sqrt 2) n = digitCell n := by
  obtain ⟨a,b,c,d,e⟩ := checks ⟨n,hn⟩
  have h1 := bounds (lower n) (scale n) a b
  have h2 := bounds (upperCell n) (120*scale n) c d
  push_cast at h2
  have sf : ((scale n : ℕ):ℝ) = 2^n := by simp [scale]
  have floor : ⌊(scale n:ℝ)*Real.sqrt 2⌋ = ((lower n:ℕ):ℤ) :=
    Int.floor_eq_iff.mpr (by exact_mod_cast h1)
  have cc : ((digitCell n : ℕ):ℝ) = (upperCell n:ℝ)-120*(lower n:ℝ) := by
    simp [digitCell,Nat.cast_sub e]
  unfold cell
  rw [← sf,Int.fract, floor]
  apply Nat.floor_eq_iff (by push_cast; linarith [h1.1]) |>.mpr
  rw [cc]; push_cast; constructor <;> linarith [h2.1,h2.2]

def linear (c : FCert) (a b d e f : ℤ) := c.w1*a+c.w3*b+c.w5*d+c.p1*e+c.p5*f

def valSum (f : ℕ → ℤ) (N L : ℕ) := ∑ i ∈ Finset.range L, f (digitCell (N+i))
def projection (c : FCert) (N L : ℕ) := linear c
  (valSum (centered 1) N L) (valSum (centered 3) N L) (valSum (centered 5) N L)
  (valSum (pairM 1) N L) (valSum (pairM 5) N L)

theorem projection_eq (c : FCert) (N L : ℕ) (h : N+L ≤ 67) :
    signed c (Real.sqrt 2) N L = projection c N L := by
  rw [signed_eq]
  calc
    _ = ∑ i ∈ Finset.range L, c.score (digitCell (N+i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [cell_correct (by omega)]
    _ = _ := by
      simp [FCert.score, projection, linear, valSum, Finset.sum_add_distrib, Finset.mul_sum]

def wins (c : FCert) (N L : ℕ) := decide (projection c N L < (c.slope:ℤ)*L-c.span)

private theorem proj20 (c : FCert) : projection c 20 47 = linear c 3 3 1 13 9 := by
  unfold projection
  congr 1 <;> decide +kernel
private theorem proj40 (c : FCert) : projection c 40 27 = linear c (-3) (-3) 9 (-7) 13 := by
  unfold projection
  congr 1 <;> decide +kernel

private theorem cover : ∀ i : Fin 512,
    (keyData i.val).certs.all (fun c => wins c 20 47 || wins c 40 27) = true := by
  simp only [wins, proj20, proj40]
  decide +kernel

theorem escape67 : SubwindowEscape (Real.sqrt 2) 0 67 := by
  intro i hi c hc
  have hh := (List.all_eq_true.mp (cover ⟨i,hi⟩)) c hc
  simp only [Bool.or_eq_true,wins,decide_eq_true_eq] at hh
  rcases hh with h|h
  · refine ⟨20,67,by decide,by decide,?_⟩
    simpa only [zero_add,show 67-20=47 by decide, projection_eq c 20 47 (by decide)] using h
  · refine ⟨40,67,by decide,by decide,?_⟩
    simpa only [zero_add,show 67-40=27 by decide, projection_eq c 40 27 (by decide)] using h


private def lastCert := (keyData 323).certs.getD 0 default
private theorem lastMem : lastCert ∈ (keyData 323).certs := by
  have h : 0 < (keyData 323).certs.length := by decide +kernel
  rw [lastCert,List.getD_eq_getElem _ _ h]
  exact List.getElem_mem _
private def pot (i : ℕ) : ℤ := ([
  32, 28, 16, 20, 28, 32, 32, 32, 28, 24, 20, 16, 24, 28, 32, 28, 32, 32, 20, 24, 32, 28,
  16, 20, 32, 28, 16, 20, 32, 28, 32, 32, 32, 32, 32, 20, 24, 32, 28, 28, 32, 16, 12, 12,
  16, 4, 8, 20, 16, 4, 8, 0, 12, 16, 8, 20, 20, 16, 12, 4, 16, 16, 12, 24, 16, 4,
  0] : List ℤ).getD i 0
private theorem pot_bnd : ∀ i : Fin 67, 0 ≤ pot i ∧ pot i ≤ (lastCert.span : ℤ) := by decide +kernel
private theorem pot_step : ∀ i : Fin 66, pot (i.val+1)-pot i.val ≤
    lastCert.score (digitCell i.val) - (lastCert.slope:ℤ) := by decide +kernel

theorem no_escape_through_66 {T : ℕ} (hT : T ≤ 66) : ¬ SubwindowEscape (Real.sqrt 2) 0 T := by
  intro h
  obtain ⟨u,v,huv,hv,bad⟩ := h 323 (by decide) lastCert lastMem
  let f (i : ℕ) := lastCert.score (cell (Real.sqrt 2) (u+i))
  have hs (i : ℕ) (hi : i < v-u) : pot (u+(i+1)) - pot (u+i) ≤ f i - lastCert.slope := by
    have e := pot_step ⟨u+i,by omega⟩
    simpa only [f,cell_correct (show u+i<67 by omega), Nat.add_assoc] using e
  have tel := LocalWindow.telescope_lt f (fun i => pot (u+i)) lastCert.slope (v-u) hs
  have hu := (pot_bnd ⟨u,by omega⟩).2
  have he := (pot_bnd ⟨v,by omega⟩).1
  simp only [Nat.add_zero,show u+(v-u)=v by omega] at tel
  rw [Nat.zero_add,signed_eq] at bad
  change (∑ i ∈ Finset.range (v-u), f i) < _ at bad
  change pot u ≤ _ at hu
  change 0 ≤ pot v at he
  linarith

end NormalNumbers.SqrtTwoRoutes.FiveWindow.SqrtExample
