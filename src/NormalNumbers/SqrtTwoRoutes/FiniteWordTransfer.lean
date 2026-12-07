/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Disjunctive
import NormalNumbers.WallRational

/-!
# A finite trigger word moves pair coverage to single-stream coverage

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

For an `L`-byte word `w` with
big-endian value `A`, let `F` be the `(L+1)`-byte representation of `3A + 1` and
`T = w ++ F ++ F ++ F` (`trigger`).  If `T` occurs in `x` or in `3x` (bytes, `trigger_forces`;
bits at any starting offset, `bit_trigger_forces`), then `w` occurs in `x` within that window:
in `3x`, division by 3 through a complete `F` advances the residue by 1 (`256 ≡ 1 mod 3`), so
one of the three copies starts at remainder 0 and its quotient is a zero byte followed by `w`.
`coverage_to_depth`: pair coverage through `4L + 3` bytes gives single-stream coverage through
`L` bytes.  Weight: a finite, constructive reduction of the single-stream question to a pair
statement; by `PairWordIntermediary` such a pair statement fails for every `x` avoiding `w`, so it
is no easier.  It establishes no digit occurrence in √2.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiniteWordTransfer
open NormalNumbers NormalNumbers.WallRational

private theorem split_hit {x : ℝ} {n : ℕ} {s t : List ℕ}
    (h : OccursAt 256 x (s++t) n) :
    OccursAt 256 x s n ∧ OccursAt 256 x t (n+s.length) := by
  constructor
  · intro i hi
    have H := h i (by simp; omega)
    rwa [List.getElem_append_left hi] at H
  · intro i hi
    have H := h (s.length+i) (by simp; omega)
    simpa [List.getElem_append_right,Nat.add_assoc] using H

/-- The lifted word can be computed from the target alone. Its repeated
block has one extra byte, so leading zeros of the target are preserved. -/
def frame (w : List ℕ) := padWord 256 (w.length+1) (3*blockNatVal 256 w+1)
def trigger (w : List ℕ) := w ++ (frame w ++ (frame w ++ frame w))

private theorem frame_length {w : List ℕ} (valid : ∀ d ∈ w, d < 256) :
    (frame w).length = w.length+1 := by
  apply length_padWord (by decide)
  rw [pow_succ]
  have := blockNatVal_lt 256 w valid
  omega

theorem trigger_length {w : List ℕ} (valid : ∀ d ∈ w, d < 256) :
    (trigger w).length = 4*w.length+3 := by
  simp only [trigger,List.length_append,frame_length valid]; omega

private theorem value_of_hit {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) {s : List ℕ}
    (valid : ∀ d ∈ s, d < 256) {n : ℕ} (hit : OccursAt 256 y s n) :
    blockVal 256 y n s.length = blockNatVal 256 s := by
  have h := (occursAt_iff_orbit_mem 256 (by decide) y s valid n).mp hit
  have h' := (mem_Ico_div_pow_iff_floor_eq 256 (by decide) _ s.length (blockNatVal 256 s)).mp
    (by simpa using h)
  rw [floor_orbit_mul_pow 256 (by decide) y hy] at h'
  exact_mod_cast h'

/-- A run of three frames in 3x passes through all three division
remainders, and therefore produces the target in x in one of the frames. -/
theorem from_frames (x : ℝ) (w : List ℕ) (valid : ∀ d ∈ w, d < 256) (n : ℕ)
    (hit : OccursAt 256 (3*x) (frame w ++ (frame w ++ frame w)) n) :
    ∃ j < 3, OccursAt 256 x w (n+j*(w.length+1)+1) := by
  let y := Int.fract (3*x)
  let M := ⌊3*x⌋
  have hy : y ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have rep : (y+(M:ℝ))/3 = x := by change (3*x-(⌊3*x⌋:ℝ)+(⌊3*x⌋:ℝ))/3=x; ring
  let L := w.length+1
  let A := blockNatVal 256 w
  let r := fun k => (divState 256 3 y M k : ℤ)
  have len : (frame w).length = L := frame_length valid
  have input : OccursAt 256 y (frame w ++ (frame w ++ frame w)) n := by
    simpa [OccursAt,y] using hit
  obtain ⟨f0,tail⟩ := split_hit input
  obtain ⟨f1,f2⟩ := split_hit tail
  rw [len] at f1 f2
  have val (k : ℕ) (f : OccursAt 256 y (frame w) k) :
      blockVal 256 y k L = 3*A+1 := by
    have hvalid : ∀ d ∈ frame w, d < 256 := padWord_digits_lt (by decide) _ _
    rw [← len,value_of_hit hy hvalid f,frame,blockNatVal_padWord (by decide)]
  have modB : (256:ℤ)^L ≡ 1 [ZMOD 3] := by
    simpa using (show (256:ℤ) ≡ 1 [ZMOD 3] by decide).pow L
  have step (k : ℕ) (f : OccursAt 256 y (frame w) k) :
      r (k+L) ≡ r k + 1 [ZMOD 3] := by
    have H := divState_shift 256 3 (by decide) (by decide) y hy M k L
    rw [val k f] at H
    apply H.trans
    push_cast
    calc
      _ ≡ 1 * r k + (3*(A:ℤ)+1) [ZMOD 3] := (modB.mul_right _).add_right _
      _ ≡ r k+1 [ZMOD 3] := by unfold Int.ModEq; omega
  have bounds (k : ℕ) : 0 ≤ r k ∧ r k < 3 :=
    ⟨by dsimp [r]; positivity,by dsimp only [r]; exact_mod_cast divState_lt 256 3 (by decide) y M k⟩
  have zero_at (k : ℕ) (f : OccursAt 256 y (frame w) k) (hr : r k = 0) :
      OccursAt 256 x w (k+1) := by
    have orb := orbit_add_div 256 3 (by decide) y hy M k
    have zero : divState 256 3 y M k = 0 := by dsimp only [r] at hr; exact_mod_cast hr
    push_cast at orb
    rw [rep,zero] at orb
    simp only [Nat.cast_zero,zero_add] at orb
    have hfl := floor_orbit_mul_pow 256 (by decide) y hy k L
    rw [val k f] at hfl
    push_cast at hfl
    have hlow := Int.floor_le (orbit 256 y k*(256:ℝ)^L)
    have hhigh := Int.lt_floor_add_one (orbit 256 y k*(256:ℝ)^L)
    rw [hfl] at hlow hhigh
    push_cast at hlow hhigh
    have out : OccursAt 256 x ([0]++w) k := by
      apply (occursAt_iff_orbit_mem 256 (by decide) _ _ (by simpa using valid) _).mpr
      have hval : blockNatVal 256 ([0]++w) = A := by simp [A,blockNatVal]
      have hl : (([0] : List ℕ)++w).length = L := by simp [L]
      rw [hval,hl]
      apply (mem_Ico_div_pow_iff_floor_eq 256 (by decide) _ L A).mpr
      apply Int.floor_eq_iff.mpr
      rw [orb]
      push_cast
      constructor <;> linarith
    exact (split_hit out).2
  have s0 := step n f0
  have s1 := step (n+L) f1
  change _ % 3 = _ % 3 at s0 s1
  have b0 := bounds n
  have b1 := bounds (n+L)
  have b2 := bounds (n+L+L)
  by_cases z0 : r n = 0
  · exact ⟨0,by decide,by simpa using zero_at n f0 z0⟩
  by_cases z1 : r (n+L) = 0
  · exact ⟨1,by decide,by simpa [L] using zero_at _ f1 z1⟩
  have h := zero_at _ f2 (by omega)
  exact ⟨2,by decide,by simpa [L,two_mul,Nat.add_assoc] using h⟩

/-- One occurrence in either member of the pair suffices, at any position. -/
theorem trigger_forces (x : ℝ) (w : List ℕ) (valid : ∀ d ∈ w, d < 256) (n : ℕ)
    (hit : OccursAt 256 x (trigger w) n ∨ OccursAt 256 (3*x) (trigger w) n) :
    ∃ k, n ≤ k ∧ k+w.length ≤ n+(trigger w).length ∧ OccursAt 256 x w k := by
  rw [trigger_length valid]
  rcases hit with h | h
  · exact ⟨n,by omega,by omega,(split_hit h).1⟩
  · obtain ⟨j,hj,h⟩ := from_frames x w valid (n+w.length) (split_hit h).2
    interval_cases j <;> exact ⟨_,by omega,by omega,h⟩

/-- A pair covering all words up to 4L+3 bytes gives individual coverage
of all words up to L bytes. -/
theorem coverage_to_depth (x : ℝ) (L : ℕ)
    (cover : ∀ t : List ℕ, (∀ d ∈ t, d < 256) → t.length ≤ 4*L+3 →
      ∃ n, OccursAt 256 x t n ∨ OccursAt 256 (3*x) t n)
    (w : List ℕ) (valid : ∀ d ∈ w, d < 256) (short : w.length ≤ L) :
    ∃ k, OccursAt 256 x w k := by
  have fh : ∀ d ∈ frame w, d < 256 := padWord_digits_lt (by decide) _ _
  have ok : ∀ d ∈ trigger w, d < 256 := by
    intro d hd
    simp only [trigger,List.mem_append] at hd
    rcases hd with h | h | h | h
    · exact valid _ h
    all_goals exact fh _ h
  obtain ⟨n,h⟩ := cover (trigger w) ok (by rw [trigger_length valid]; omega)
  obtain ⟨k,_,_,hk⟩ := trigger_forces x w valid n h
  exact ⟨k,hk⟩

/-- The most-significant-bit-first serialization, including leading zero bytes. -/
def asBits (w : List ℕ) := padWord 2 (8*w.length) (blockNatVal 256 w)

private theorem bit_bridge (x : ℝ) (w : List ℕ) (valid : ∀ d ∈ w, d < 256) (n j : ℕ) :
    OccursAt 256 ((2:ℝ)^n*x) w j ↔ OccursAt 2 x (asBits w) (n+8*j) := by
  have fit := blockNatVal_lt 256 w valid
  have len : (asBits w).length = 8*w.length := by
    apply length_padWord (by decide)
    rwa [pow_mul, show (2:ℕ)^8 = 256 by decide]
  have orbit_eq : orbit 256 ((2:ℝ)^n*x) j = orbit 2 x (n+8*j) := by
    unfold orbit
    congr 1
    push_cast
    rw [pow_add,pow_mul, show (2:ℝ)^8=256 by norm_num]
    ring
  have vb : ∀ d ∈ asBits w, d < 2 := padWord_digits_lt (by decide) _ _
  rw [occursAt_iff_orbit_mem 256 (by decide) _ _ valid,
    occursAt_iff_orbit_mem 2 (by decide) _ _ vb,
    orbit_eq,len,asBits,blockNatVal_padWord (by decide)]
  push_cast
  rw [pow_mul, show (2:ℝ)^8=256 by norm_num]

/-- A binary trigger occurrence can start at any bit, even unaligned. -/
theorem bit_trigger_forces (x : ℝ) (w : List ℕ) (valid : ∀ d ∈ w, d < 256) (n : ℕ)
    (hit : OccursAt 2 x (asBits (trigger w)) n ∨ OccursAt 2 (3*x) (asBits (trigger w)) n) :
    ∃ j, j+w.length ≤ 4*w.length+3 ∧ OccursAt 2 x (asBits w) (n+8*j) := by
  have vf : ∀ d ∈ frame w, d < 256 := padWord_digits_lt (by decide) _ _
  have vt : ∀ d ∈ trigger w, d < 256 := by
    intro d hd
    simp only [trigger,List.mem_append] at hd
    exact hd.elim (valid d) (fun h => h.elim (vf d) (fun u => u.elim (vf d) (vf d)))
  have h : OccursAt 256 (2^n*x) (trigger w) 0 ∨ OccursAt 256 (3*(2^n*x)) (trigger w) 0 := by
    rcases hit with h | h
    · exact Or.inl ((bit_bridge x _ vt n 0).mpr (by simpa using h))
    · right
      rw [show 3*((2:ℝ)^n*x)=2^n*(3*x) by ring]
      apply (bit_bridge (3*x) _ vt n 0).mpr
      simpa using h
  obtain ⟨j,_,bound,hw⟩ := trigger_forces _ w valid 0 h
  exact ⟨j,by simpa [trigger_length valid] using bound,(bit_bridge _ _ valid _ _).mp hw⟩

end NormalNumbers.SqrtTwoRoutes.FiniteWordTransfer
