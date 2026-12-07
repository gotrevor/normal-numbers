/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.OneThirtyoneThirtythreeWindow
import NormalNumbers.SqrtTwoRoutes.QuadraticOnes

/-!
# The value of a complete `{1, 31, 33}` live path

Read `OneThirtyoneThirtythreeWindow.lean`.

* `label`, `edgeTable` (kernel): on the `16` live states, `186` times the periodic tail value and
  the stage; along every live edge `186 y₀ + F(t) − 2F(s)` vanishes except at the three stage
  crossings.
* `crossing`, `pulse`, `tail`: the three crossing indices of a monotone stage map, and the pulse
  sums they produce.
* **`path_value`**: a complete live path from zero has value `2^(−a)/124 + 2^(−b)/124 + 2^(−c)/372`,
  with the three stage-threshold characterizations.
* `factor_error`, `prefix_value`, **`window_value`**: for a window where `y`, `31y`, `33y` avoid
  `11` with `n = hi − 9 − (lo + 3) > 0`, some `0 ≤ k < 2048` puts `(k + fract(2^(lo+3) y))/2048`
  within `2^(−n−11)` of such a three-term rational.

**Weight.**  The arithmetic bridge from windows to three-term dyadic rationals.  An approximation to
the padded phase of the real, not a height bound by itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStagePathValue
open NormalNumbers TriplePin RigidCert OneThirtyoneThirtythreeWindow

/-- The periodic tail value times 186, and the stage entered from the shallow side. -/
def label : PS → ℕ × ℕ
  | ⟨0,0,0,0,0,0,0⟩ => (0,0)
  | ⟨0,0,0,0,0,1,1⟩ => (3,1)
  | ⟨1,1,0,0,0,0,0⟩ => (6,1)
  | ⟨2,2,0,0,0,0,0⟩ => (12,1)
  | ⟨2,2,0,0,0,1,1⟩ => (15,2)
  | ⟨4,4,0,0,1,0,0⟩ => (24,1)
  | ⟨5,5,0,0,1,0,0⟩ => (30,2)
  | ⟨5,5,0,0,1,0,1⟩ => (31,3)
  | ⟨8,8,0,1,0,0,1⟩ => (48,1)
  | ⟨9,9,0,1,0,0,1⟩ => (54,2)
  | ⟨10,10,0,1,0,0,1⟩ => (60,2)
  | ⟨10,11,0,1,0,0,0⟩ => (62,3)
  | ⟨16,17,1,0,0,0,0⟩ => (96,1)
  | ⟨18,19,1,0,0,0,0⟩ => (108,2)
  | ⟨20,21,1,0,1,0,0⟩ => (120,2)
  | ⟨20,22,1,0,1,1,0⟩ => (124,3)
  | _ => (0,0)

def crossed (a b k : ℕ) : ℕ := if a < k ∧ k ≤ b then 1 else 0

theorem edgeTable : (liveA 6 3).all (fun s => decide ((label s).1 ≤ 124) &&
    (liveA 6 3).all (fun t => decide (s ∈ succsE t →
      (label s).2 ≤ (label t).2 ∧ (label t).2 ≤ (label s).2 + 1 ∧
      186*s.y0 + (label t).1 = 2*(label s).1 +
      3*crossed (label s).2 (label t).2 1 + 3*crossed (label s).2 (label t).2 2 +
      crossed (label s).2 (label t).2 3))) = true := by decide +kernel

theorem level_terminal {s : PS} (hs : s ∈ tenC) : (label s).2 = 3 := by
  simp only [tenC,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl <;> decide

/-- Each stage threshold is crossed exactly once. -/
theorem crossing {L : ℕ → ℕ} (mono : Monotone L) (start : L 0 = 0) {k m : ℕ}
    (hk : 0 < k) (hm : k ≤ L m) :
    ∃ j, ∀ i, (L i < k ∧ k ≤ L (i+1)) ↔ i = j := by
  have ex : ∃ i, k ≤ L (i+1) := ⟨m, le_trans hm (mono (Nat.le_succ m))⟩
  let j := Nat.find ex
  have top : k ≤ L (j+1) := Nat.find_spec ex
  have bot : L j < k := by
    by_cases h : j = 0
    · simpa [h,start] using hk
    · have prev := Nat.find_min ex (m := j-1) (by change j-1 < j; omega)
      rwa [show j-1+1=j by omega,not_le] at prev
  refine ⟨j,fun i => ⟨fun h => ?_,fun eq => eq ▸ ⟨bot,top⟩⟩⟩
  have low : j ≤ i := Nat.find_min' ex h.2
  by_contra fail
  have := mono (show j+1 ≤ i by omega)
  omega

/-- A unit contribution at position j, viewed from digit i. -/
noncomputable def pulse (j i : ℕ) : ℝ := if i ≤ j then 2^(i:ℕ)/(2:ℝ)^j else 0

theorem pulse_bounds (j i : ℕ) : 0 ≤ pulse j i ∧ pulse j i ≤ 1 := by
  unfold pulse
  split_ifs with h
  · refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    exact pow_le_pow_right₀ (by norm_num) h
  · norm_num

theorem pulse_step (j i : ℕ) :
    2*pulse j i = 2*(if i=j then (1:ℝ) else 0) + pulse j (i+1) := by
  unfold pulse
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h.ne,h.le,show i + 1 ≤ j by omega,pow_succ]; ring
  · simp [show ¬ (i + 1 ≤ i) by omega]
  · simp [h.ne',Nat.not_le_of_gt h,show ¬ (i + 1 ≤ j) by omega]

noncomputable def tail (π : ℕ → PS) (a b c i : ℕ) : ℝ :=
  ((label (π i)).1:ℝ)/186 + pulse a i/124 + pulse b i/124 + pulse c i/372

theorem path_value (π : ℕ → PS) (live : ∀ i, π i ∈ liveA 6 3)
    (edge : ∀ i, π i ∈ succsE (π (i+1))) (start : π 0 = zeroS)
    {m : ℕ} (finish : π m ∈ tenC) :
    ∃ a b c, (∀ i, ((label (π i)).2 < 1 ∧ 1 ≤ (label (π (i+1))).2) ↔ i=a) ∧
      (∀ i, ((label (π i)).2 < 2 ∧ 2 ≤ (label (π (i+1))).2) ↔ i=b) ∧
      (∀ i, ((label (π i)).2 < 3 ∧ 3 ≤ (label (π (i+1))).2) ↔ i=c) ∧
      (∀ i, 0 ≤ tail π a b c i ∧ tail π a b c i < 1) ∧
      (∀ i, 2*tail π a b c i = (π i).y0 + tail π a b c (i+1)) ∧
      tail π a b c 0 = 1/(124*2^a) + 1/(124*2^b) + 1/(372*2^c) := by
  have ok := edgeTable
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  let L (i : ℕ) := (label (π i)).2
  have steps (i : ℕ) := (ok _ (live i)).2 _ (live (i+1)) (edge i)
  have mono : Monotone L := monotone_nat_of_le_succ (fun i => (steps i).1)
  have s : L 0 = 0 := by simp [L,start,zeroS,label]
  have f : L m = 3 := level_terminal finish
  obtain ⟨a,ha⟩ := crossing mono s (k:=1) (by decide) (show 1≤L m by omega)
  obtain ⟨b,hb⟩ := crossing mono s (k:=2) (by decide) (show 2≤L m by omega)
  obtain ⟨c,hc⟩ := crossing mono s (k:=3) (by decide) (show 3≤L m by omega)
  refine ⟨a,b,c,ha,hb,hc,?_,?_,?_⟩
  · intro i
    have cap : ((label (π i)).1:ℝ) ≤ 124 := by exact_mod_cast (ok _ (live i)).1
    have fa := pulse_bounds a i
    have fb := pulse_bounds b i
    have fc := pulse_bounds c i
    dsimp only [tail]
    constructor <;> linarith [show 0 ≤ ((label (π i)).1:ℝ) by positivity]
  · intro i
    have eq := (steps i).2.2
    change 186*(π i).y0 + _ = 2*_ + 3*crossed (L i) (L (i+1)) 1 +
      3*crossed (L i) (L (i+1)) 2 + crossed (L i) (L (i+1)) 3 at eq
    simp only [crossed,ha i,hb i,hc i] at eq
    have eqR := congrArg (Nat.cast : ℕ → ℝ) eq
    push_cast at eqR
    unfold tail
    linarith only [eqR,pulse_step a i,pulse_step b i,pulse_step c i]
  · simp [tail,pulse,start,zeroS,label,div_eq_mul_inv,mul_comm]

open TwoFrequency

/-- Two valid binary tails sharing n digits differ by less than 2^(-n). -/
theorem factor_error (y : ℝ) (w : ℕ → ℝ) (r u n : ℕ)
    (bound : ∀ i, 0 ≤ w i ∧ w i < 1)
    (same : ∀ i < n, 2*w (u+i) = dg y (r+i) + w (u+(i+1))) :
    |orb y r - w u| < 1/(2:ℝ)^n := by
  have eq (k : ℕ) (hk : k ≤ n) :
      2^k*(orb y r-w u) = orb y (r+k) - w (u+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,mul_right_comm,ih (by omega)]
      have d := QuadraticOnes.theta_succ y (r+k)
      rw [Nat.add_assoc] at d
      linarith only [d,same k (by omega)]
  have e := congrArg abs (eq n le_rfl)
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^n)] at e
  have h := bound (u+n)
  have o0 : 0 ≤ orb y (r+n) := Int.fract_nonneg _
  have o1 : orb y (r+n) < 1 := Int.fract_lt_one _
  apply (lt_div_iff₀ (by positivity)).2
  rw [mul_comm,e]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem prefix_value (π : ℕ → PS) (w : ℕ → ℝ)
    (step : ∀ i, 2*w i = (π i).y0 + w (i+1)) (i : ℕ) :
    ∃ k : ℕ, (2:ℝ)^i*w 0 = k + w i := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨2*k+(π i).y0,?_⟩
    rw [pow_succ,mul_right_comm,hk]
    push_cast
    linarith only [step i]

/-- A finite legal window gives a padded binary tail within one cylinder width
of a rational with exactly three dyadic terms. -/
theorem window_value (y : ℝ) (lo hi : ℕ) (hw : lo+3 < hi-9)
    (legal : ∀ j, lo ≤ j → j < hi → Legal13 y j) :
    ∃ a b c k : ℕ, k < 2^11 ∧
      |((k:ℝ)+orb y (lo+3))/2^11 -
        (1/(124*2^a)+1/(124*2^b)+1/(372*2^c))| <
        1/(2:ℝ)^(hi-9-(lo+3)+11) := by
  let r := lo+3
  let n := hi-9-r
  obtain ⟨π,live,edge,start,finish,matchW⟩ := window_factor13133 y lo hi hw legal
  obtain ⟨a,b,c,_,_,_,bound,step,val⟩ := path_value π live edge start (finish (n+22) le_rfl)
  let w := tail π a b c
  obtain ⟨k,hk⟩ := prefix_value π w step 11
  have b0 := bound 0
  have b11 := bound 11
  change (2:ℝ)^11*w 0 = k+w 11 at hk
  change 0≤w 0 ∧ w 0<1 at b0
  change 0≤w 11 ∧ w 11<1 at b11
  refine ⟨a,b,c,k,?_,?_⟩
  · have small : (k:ℝ) < 2048 := by norm_num at hk; linarith [b0.2,b11.1]
    have kn : k < 2048 := by exact_mod_cast small
    exact kn
  have same (i : ℕ) (lt : i<n) : 2*w (11+i) = dg y (r+i) + w (11+(i+1)) := by
    have matchS := matchW (r+i) (by dsimp [r]; omega) (by dsimp [n,r] at lt ⊢; omega)
    have bit := congrArg PS.y0 matchS
    change dg y (r+i) = (π (r+i-(lo+3)+11)).y0 at bit
    rw [show r+i-(lo+3)+11 = 11+i by dsimp [r]; omega] at bit
    rw [bit]
    exact step (11+i)
  have err := factor_error y w r 11 n bound same
  change |((k:ℝ)+orb y r)/2^11 - _| < 1/(2:ℝ)^(n+11)
  rw [←val]
  change |((k:ℝ)+orb y r)/2^11 - w 0| < _
  rw [show ((k:ℝ)+orb y r)/2^11 - w 0 = (orb y r-w 11)/2^11 by
    norm_num at hk ⊢; linarith, abs_div,abs_of_pos (by positivity : (0:ℝ)<2^11),pow_add]
  simpa only [div_div] using div_lt_div_of_pos_right err (show 0<(2:ℝ)^11 by positivity)

end NormalNumbers.SqrtTwoRoutes.FourStagePathValue
