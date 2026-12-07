/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairTwelfth

/-!
# Sharp pair-window constants: `C(d) = 2d` for every `d ≤ 11`

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

The method, the digit certificate (`cert`: integer Newton in the kernel, both bounding squares
and the last two bits checked), `chain_sound`, `necessary` and `all_sharp_iff` are those of
`SharpSeven.lean`, with only the namespace, the witness list and the tail changed.  That file
proved `d ≤ 7` from the `17/8` tail; the `25/12` tail
(`PairTwelfth.pairWindowBound_twelfth`, slope below `2 + 1/11`) and a 20-hit chain below
`N = 1938035` give `d ≤ 11`.  `N = 0` gives necessity, since neither expansion starts with `11`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SharpPair
open NormalNumbers NormalNumbers.SqrtTwoRoutes
open TriplePin MultiImageRigidity PairPadeWindow

abbrev pairHit (i : ℕ) := OccursAt 2 (Real.sqrt 2-1) [1,1] i ∨
  OccursAt 2 (3*(Real.sqrt 2-1)) [1,1] i

theorem pair_floor (x : ℝ) (n : ℕ) :
    OccursAt 2 x [1,1] n ↔ ⌊x*2^(n+2)⌋ % 4=3 := by
  have f := dg_eq x n
  have g := dg_eq x (n+1)
  unfold Adder.rdigit at f g
  have a := dg_le x n
  have b := dg_le x (n+1)
  change (dg x (n+1) : ℤ) = ⌊x*2^(n+2)⌋-2*⌊x*2^(n+1)⌋ at g
  rw [occursAt_pair_iff]
  constructor
  · rintro ⟨i,j⟩
    rw [i] at f
    rw [j] at g
    omega
  · intro h; constructor <;> omega

private def newton (a : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => newton a k ((x+a/x)/2)

private def cert (i c : ℕ) : Prop :=
  let s := c*2^(i+2)
  let a := 2*s^2
  let q := newton a 24 (2*s)
  q^2 ≤ a ∧ a < (q+1)^2 ∧ q%4=3

private instance (i c : ℕ) : Decidable (cert i c) := by unfold cert; infer_instance

theorem floor_from_squares (i c q : ℕ) (lo : q^2 ≤ 2*(c*2^(i+2))^2)
    (hi : 2*(c*2^(i+2))^2 < (q+1)^2) :
    ⌊((c:ℝ)*(Real.sqrt 2-1))*2^(i+2)⌋ =
      (q:ℤ)-((c:ℤ)*2^(i+2)) := by
  have root := Nat.eq_sqrt'.mpr (And.intro lo hi)
  have fl : ⌊Real.sqrt 2*((c:ℝ)*2^(i+2))⌋=(q:ℤ) := by
    rw [root,← Real.floor_real_sqrt_eq_nat_sqrt]
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2), Real.sqrt_sq (by positivity)]
  rw [show (c:ℝ)*(Real.sqrt 2-1)*2^(i+2) =
      Real.sqrt 2*((c:ℝ)*2^(i+2))-(((c:ℤ)*2^(i+2):ℤ):ℝ) by push_cast; ring,
    Int.floor_sub_intCast,fl]

private theorem hit_of_cert (i c : ℕ) (h : cert i c) :
    OccursAt 2 ((c:ℝ)*(Real.sqrt 2-1)) [1,1] i := by
  obtain ⟨lo,hi,res⟩ := h
  rw [pair_floor, floor_from_squares i c _ lo hi]
  have hmul : (c:ℤ)*2^(i+2) = 4*((c:ℤ)*2^i) := by rw [pow_add]; ring
  rw [hmul]
  omega

private def witnesses : List (ℕ × ℕ) :=
  [(1,1),(5,3),(12,3),(26,3),(54,3),(116,1),(245,3),(513,3),(1075,1),(2250,3),(4705,3),
   (9840,1),(20577,1),(43027,1),(89968,1),(188118,3),(393340,1),(822441,3),(1719651,3),
   (1938429,1)]

private def checkGroup (ws : List (ℕ × ℕ)) : Bool := ws.all fun w =>
  decide ((w.2=1 ∨ w.2=3) ∧ cert w.1 w.2)

set_option maxRecDepth 4096 in
private theorem checked : checkGroup witnesses = true := by decide +kernel

def chain (cut p d c : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | start, [] => decide (cut ≤ start)
  | start, w::ws => decide (start ≤ w.1 ∧ w.1 < (p*start+c)/d) && chain cut p d c (w.1+1) ws

theorem chain_sound {cut p d c start N : ℕ} {ws : List (ℕ × ℕ)}
    (hs : chain cut p d c start ws = true) (valid : ∀ w∈ws, pairHit w.1)
    (hlo : start ≤ N) (hhi : N < cut) :
    ∃ i, N ≤ i ∧ i < (p*N+c)/d ∧ pairHit i := by
  induction ws generalizing start with
  | nil => simp [chain] at hs; omega
  | cons w ws ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at hs
    by_cases z : N ≤ w.1
    · exact ⟨w.1,z,hs.1.2.trans_le (Nat.div_le_div_right (by gcongr)),valid w (by simp)⟩
    · exact ih hs.2 (fun t ht => valid t (List.mem_cons_of_mem _ ht)) (by omega)

/-- **`PairWindowBound 11 22`**: below `N = 1938035` a chain of 20 kernel-checked pair hits, above it
the `25/12` theorem `pairWindowBound_twelfth`. -/
theorem eleven : PairWindowBound 11 22 := by
  intro N
  by_cases small : N < 1938035
  · have g := checked
    simp only [checkGroup, List.all_eq_true, decide_eq_true_eq] at g
    have valid (w : ℕ × ℕ) (hw : w ∈ witnesses) : pairHit w.1 := by
      obtain ⟨tag,hh⟩ := g w hw
      have hit := hit_of_cert w.1 w.2 hh
      rcases tag with h|h
      · left; simpa [h] using hit
      · right; simpa [h] using hit
    exact chain_sound (ws:=witnesses) (cut:=1938035) (p:=23) (d:=11) (c:=22) (start:=0)
      (by decide) valid (Nat.zero_le _) small
  · obtain ⟨i,hi,hb,occ⟩ := pairWindowBound_twelfth N
    exact ⟨i,hi,by omega,occ⟩

theorem no_initial_pair : ¬ pairHit 0 := by
  have a := floor_from_squares 0 1 5 (by decide) (by decide)
  have b := floor_from_squares 0 3 16 (by decide) (by decide)
  norm_num at a b
  rintro (ha|hb)
  · rw [pair_floor] at ha
    norm_num at ha
    omega
  · rw [pair_floor] at hb
    norm_num at hb
    omega

/-- This lower bound on C follows already from the window starting at zero. -/
theorem necessary {d C : ℕ} (hd : 0 < d) (H : PairWindowBound d C) : 2*d ≤ C := by
  obtain ⟨i,_,hi,hit⟩ := H 0
  simp only [Nat.mul_zero,Nat.zero_add] at hi
  have pos : 0 < i := by
    by_contra! z
    have e : i=0 := by omega
    exact no_initial_pair (e ▸ hit)
  exact (Nat.le_div_iff_mul_le hd).mp (by omega)

/-- **The optimal numerator constant is exactly `2d` for every `d` from one through eleven**
(the earlier `sharp_constants` was `d ≤ 7`, with the `17/8` tail). -/
theorem sharp_constants {d C : ℕ} (hd : 0 < d) (h11 : d ≤ 11) :
    PairWindowBound d C ↔ 2*d ≤ C := by
  refine ⟨necessary hd, ?_⟩
  intro hc N
  obtain ⟨i,hi,hu,hit⟩ := eleven N
  refine ⟨i,hi,?_,hit⟩
  interval_cases d <;> omega

/-- A linear optimal constant for every d would be equivalent to this
single concrete endpoint window. -/
theorem all_sharp_iff :
    (∀ d : ℕ, 0<d → PairWindowBound d (2*d)) ↔
    (∀ N : ℕ, ∃ i, N ≤ i ∧ i < 2*N+2 ∧ pairHit i) := by
  constructor
  · intro h N
    obtain ⟨i,hi,hu,hit⟩ := h (N+1) (by omega) N
    refine ⟨i,hi,?_,hit⟩
    have eq : (2*(N+1)+1)*N+2*(N+1) = N+(2*N+2)*(N+1) := by ring
    rw [eq, Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega)] at hu
    omega
  · intro h d hd N
    obtain ⟨i,hi,hu,hit⟩ := h N
    refine ⟨i,hi,?_,hit⟩
    have eq : (2*d+1)*N+2*d=N+(2*N+2)*d := by ring
    calc
      i < 2*N+2 := hu
      _ ≤ N/d+(2*N+2) := Nat.le_add_left _ _
      _ = ((2*d+1)*N+2*d)/d := by
        rw [eq, Nat.add_mul_div_right _ _ hd]

end NormalNumbers.SqrtTwoRoutes.SharpPair
