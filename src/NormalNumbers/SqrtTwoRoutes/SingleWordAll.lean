/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WordBlockEncoding

/-!
# Every core word of every width is individually necessary

This removes the width bound from `SingleWordBA.exact_missing`.  For EVERY `K >= 3` and every core
word `w` of width `K` there is a badly approximable `x` whose recurring width-`K` words are exactly
all words except `w`.

* Explicit tour, no graph search.  Let `a`, `b` be the first and last bits of `w`; the root is
  `(1-a)^(K-1)`.  `gadget v = bits v ++ (1-b)^(K-1) ++ bridge`: entering windows start with
  `1 - a`, the window at the last bit of `v` is `v`, leaving windows end with `1 - b`.  `bridge`
  is empty when `a = b`; otherwise it runs from `a^(K-1)` back to the root `b^(K-1)`, through
  `[b, a]` first when `w = a^m b^(K-m)` with `2 <= m <= K-2` (`Mono`), so that every window has a
  `ba` or is a transition word.  `tour` visits every `v != w` in increasing order.
* `Avoid st L`: no window of `st ++ L` starting before `L.length` spells `w`.  `avoid_append`
  splits at a state; `avoid_visit`, `avoid_mono`, `avoid_nonmono` are the gadget pieces.  The
  four transition words enter only in `avoid_nonmono`.
* The two blocks are `tour ++ [1-a]` and `(1-a) :: tour`; `WordBlockEncoding.checked_block`
  turns the list facts into `SingleWordBA.okB`, and `SingleWordBA.single_word` finishes.
* **`exact_missing_all`**: the statement for every `K >= 3` and every core word.

Python check of the same construction: `experiments/trio_components/single_word_gadget.py`
(`K = 3..9`; the transition words fail it).  The Lean theorem covers every `K >= 3`.

Weight.  With `FourPalindromes.core_iff`, the core list is the least word set forcing full
width-`K` coverage, at every width, even among badly approximable numbers.  Scope: single
words on a single number; nothing about the trio or about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SingleWordAll

open NormalNumbers TriplePin PeriodicSound PowThreeCells MultPhase WordBlockEncoding BadEscape
  SchmidtGames

/-! ## Windows of a list -/

/-- The `K` bits of `v`, most significant first. -/
def bitsL (K v : ℕ) : List ℕ := (List.range K).map (wk K v)

theorem length_bitsL (K v : ℕ) : (bitsL K v).length = K := by simp [bitsL]

theorem getD_bitsL {K v i : ℕ} (hi : i < K) : (bitsL K v).getD i 0 = wk K v i := by
  rw [List.getD_eq_getElem _ _ (by simp [bitsL]; omega)]
  simp [bitsL]

theorem getD_rep_append (n c : ℕ) (L : List ℕ) (j : ℕ) :
    (List.replicate n c ++ L).getD j 0 = if j < n then c else L.getD (j - n) 0 := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_replicate _ h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]

/-- Every window of `st ++ L` starting before `L.length` differs from `w` somewhere. -/
def Avoid (K w : ℕ) (st L : List ℕ) : Prop :=
  ∀ t < L.length, ∃ i < K, (st ++ L).getD (t + i) 0 ≠ wk K w i

section
variable {K w : ℕ}

theorem avoid_nil (st : List ℕ) : Avoid K w st [] := fun t ht => absurd ht (by simp)

/-- Split a walk at an intermediate state `st'` (the last `K - 1` bits so far). -/
theorem avoid_append {st L1 L2 P st' : List ℕ} (hst : st.length = K - 1)
    (hst' : st'.length = K - 1) (h : st ++ L1 = P ++ st') (h1 : Avoid K w st L1)
    (h2 : Avoid K w st' L2) : Avoid K w st (L1 ++ L2) := by
  have hP : P.length = L1.length := by
    have := congrArg List.length h
    simp only [List.length_append] at this
    omega
  intro t ht
  rw [List.length_append] at ht
  by_cases htl : t < L1.length
  · obtain ⟨i, hi, hne⟩ := h1 t htl
    refine ⟨i, hi, ?_⟩
    rwa [← List.append_assoc, List.getD_append _ _ _ _ (by simp; omega)]
  · obtain ⟨i, hi, hne⟩ := h2 (t - L1.length) (by omega)
    refine ⟨i, hi, ?_⟩
    rw [← List.append_assoc, h, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    rwa [show t + i - P.length = t - L1.length + i by omega]

/-- Two distinct words of width `K` differ at some bit. -/
theorem exists_ne_bit {v : ℕ} (hv : v < 2 ^ K) (hw : w < 2 ^ K) (hvw : v ≠ w) :
    ∃ i < K, wk K v i ≠ wk K w i := by
  by_contra h
  push Not at h
  apply hvw
  rw [← valk K v hv, ← valk K w hw]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

/-- Entering from a constant state, reading `v`, leaving with a run of `q`. -/
theorem avoid_visit {r q v : ℕ} (hK : 2 ≤ K) (hr : r ≠ wk K w 0) (hq : q ≠ wk K w (K - 1))
    (hv : v < 2 ^ K) (hw : w < 2 ^ K) (hvw : v ≠ w) :
    Avoid K w (List.replicate (K - 1) r) (bitsL K v ++ List.replicate (K - 1) q) := by
  intro t ht
  simp only [List.length_append, length_bitsL, List.length_replicate] at ht
  rcases lt_trichotomy t (K - 1) with h | rfl | h
  · refine ⟨0, by omega, ?_⟩
    rw [getD_rep_append, if_pos (by omega)]
    exact hr
  · obtain ⟨i, hi, hne⟩ := exists_ne_bit hv hw hvw
    refine ⟨i, hi, ?_⟩
    rw [getD_rep_append, if_neg (by omega), show K - 1 + i - (K - 1) = i by omega,
      List.getD_append _ _ _ _ (by rw [length_bitsL]; omega), getD_bitsL hi]
    exact hne
  · refine ⟨K - 1, by omega, ?_⟩
    rw [getD_rep_append, if_neg (by omega),
      List.getD_append_right _ _ _ _ (by rw [length_bitsL]; omega), length_bitsL,
      List.getD_replicate _ (by omega)]
    exact hq

/-! ## The bridge between the two constant states -/

/-- `w = a^m b^(K-m)` with both runs of length at least two. -/
def Mono (K w : ℕ) : Prop :=
  ∃ m < K, 2 ≤ m ∧ m + 2 ≤ K ∧ ∀ i < K, wk K w i = if i < m then wk K w 0 else wk K w (K - 1)

instance (K w : ℕ) : Decidable (Mono K w) := by unfold Mono; infer_instance

theorem avoid_mono (hK : 3 ≤ K) (hab : wk K w 0 ≠ wk K w (K - 1)) (hm : Mono K w) :
    Avoid K w (List.replicate (K - 1) (wk K w 0))
      ([wk K w (K - 1), wk K w 0] ++ List.replicate (K - 1) (wk K w (K - 1))) := by
  obtain ⟨m, -, hm2, hmK, hwm⟩ := hm
  set a := wk K w 0
  set b := wk K w (K - 1)
  set S := List.replicate (K - 1) a ++ ([b, a] ++ List.replicate (K - 1) b)
  have hS1 : ∀ j < K - 1, S.getD j 0 = a := fun j hj => by
    rw [getD_rep_append, if_pos hj]
  have hS2 : S.getD (K - 1) 0 = b := by
    rw [getD_rep_append, if_neg (by omega), Nat.sub_self]; rfl
  have hS3 : S.getD K 0 = a := by
    rw [getD_rep_append, if_neg (by omega), show K - (K - 1) = 1 by omega]; rfl
  have hS4 : S.getD (K + 1) 0 = b := by
    rw [getD_rep_append, if_neg (by omega), show K + 1 - (K - 1) = 0 + 1 + 1 by omega,
      List.cons_append, List.getD_cons_succ, List.cons_append, List.getD_cons_succ,
      List.nil_append, List.getD_replicate _ (by omega)]
  intro t ht
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at ht
  by_cases h0 : t = 0
  · subst h0
    refine ⟨K - 2, by omega, ?_⟩
    rw [Nat.zero_add, hS1 _ (by omega), hwm _ (by omega), if_neg (by omega)]
    exact hab
  by_cases hK' : t = K
  · subst hK'
    refine ⟨1, by omega, ?_⟩
    rw [hS4, hwm _ (by omega), if_pos (by omega)]
    exact Ne.symm hab
  by_cases hlt : K - 1 - t < m
  · refine ⟨K - 1 - t, by omega, ?_⟩
    rw [show t + (K - 1 - t) = K - 1 by omega, hS2, hwm _ (by omega), if_pos hlt]
    exact Ne.symm hab
  · refine ⟨K - t, by omega, ?_⟩
    rw [show t + (K - t) = K by omega, hS3, hwm _ (by omega), if_neg (by omega)]
    exact hab

/-- `ofBits` of a constant run. -/
theorem ofBits_rep (n c : ℕ) (hc : c < 2) : ofBits (List.replicate n c) = (2 ^ n - 1) * c := by
  induction n with
  | zero => simp [ofBits]
  | succ n ih =>
    rw [List.replicate_succ, ofBits, ih, List.length_replicate]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · simp
    · rw [pow_succ]; omega

/-- A width-`K` word is the value of any binary list of length `K` with the same bits. -/
theorem eq_ofBits {T : List ℕ} (hw : w < 2 ^ K) (hT : T.length = K) (hb : Binary T)
    (h : ∀ i < K, wk K w i = T.getD i 0) : w = ofBits T := by
  subst hT
  rw [← valk _ w hw, ← valk _ (ofBits T) (value_lt hb)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [h i hi, List.getD_eq_getElem _ _ hi]
  exact congrArg _ (read_bit hb i hi).symm

/-- The four transition words. -/
def Trans (K w : ℕ) : Prop := w = 1 ∨ w = 2 ^ (K - 1) - 1 ∨ w = 2 ^ (K - 1) ∨ w = 2 ^ K - 2

theorem avoid_nonmono (hK : 3 ≤ K) (hw : w < 2 ^ K) (hab : wk K w 0 ≠ wk K w (K - 1))
    (hm : ¬ Mono K w) (hT : ¬ Trans K w) :
    Avoid K w (List.replicate (K - 1) (wk K w 0)) (List.replicate (K - 1) (wk K w (K - 1))) := by
  set a := wk K w 0 with ha
  set b := wk K w (K - 1) with hb
  have ha2 : a < 2 := wk_lt _ _ _
  have hb2 : b < 2 := wk_lt _ _ _
  intro t ht
  rw [List.length_replicate] at ht
  by_contra hc
  push Not at hc
  set m := K - 1 - t with hmd
  have hpat : ∀ i < K, wk K w i = if i < m then a else b := fun i hi => by
    rw [← hc i hi, getD_rep_append]
    by_cases h : t + i < K - 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), List.getD_replicate _ (by omega)]
  by_cases hmid : 2 ≤ m ∧ m + 2 ≤ K
  · exact hm ⟨m, by omega, hmid.1, hmid.2, hpat⟩
  have hm1 : m = 1 ∨ m = K - 1 := by omega
  have hbin : Binary (List.replicate m a ++ List.replicate (K - m) b) := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx <;> rw [(List.mem_replicate.1 hx).2] <;> assumption
  have hval := eq_ofBits hw (by simp; omega) hbin fun i hi => by
    rw [hpat i hi, getD_rep_append]
    split_ifs
    · rfl
    · rw [List.getD_replicate _ (by omega)]
  rw [value_append, ofBits_rep _ _ ha2, ofBits_rep _ _ hb2, List.length_replicate] at hval
  have hK2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp1 : 2 ≤ 2 ^ (K - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  apply hT
  rcases hm1 with h1 | h1 <;> rw [h1] at hval <;>
    rcases (show (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h3, h4] at hval
  · right; left; rw [hval, show K - 1 = K - 1 by rfl]; simp
  · right; right; left; rw [hval, show K - 1 = K - 1 by rfl]; simp
  · left; rw [hval, show K - (K - 1) = 1 by omega]; simp
  · right; right; right; rw [hval, show K - (K - 1) = 1 by omega]; simp; omega

end

/-! ## The tour and the two blocks -/

/-- From `a^(K-1)` back to the root `b^(K-1)` (empty when `a = b`). -/
def bridge (K w : ℕ) : List ℕ :=
  if wk K w 0 = wk K w (K - 1) then [] else
    (if Mono K w then [wk K w (K - 1), wk K w 0] else []) ++
      List.replicate (K - 1) (wk K w (K - 1))

/-- Enter `v` from the root, leave with `1 - b`, return to the root. -/
def gadget (K w v : ℕ) : List ℕ :=
  bitsL K v ++ List.replicate (K - 1) (1 - wk K w (K - 1)) ++ bridge K w

def root (K w : ℕ) : List ℕ := List.replicate (K - 1) (1 - wk K w 0)

def others (K w : ℕ) : List ℕ := (List.range (2 ^ K)).filter (· ≠ w)

def tour (K w : ℕ) : List ℕ := (others K w).flatMap (gadget K w)

/-- The two blocks fed to `BadEight.badSelP`. -/
def blockA (K w : ℕ) : List ℕ := tour K w ++ [1 - wk K w 0]

def blockB (K w : ℕ) : List ℕ := (1 - wk K w 0) :: tour K w

section
variable {K w : ℕ}

theorem length_root : (root K w).length = K - 1 := by simp [root]

theorem gadget_ok (hK : 3 ≤ K) (hw : w < 2 ^ K) (hT : ¬ Trans K w) {v : ℕ} (hv : v < 2 ^ K)
    (hvw : v ≠ w) :
    Avoid K w (root K w) (gadget K w v) ∧ ∃ P, root K w ++ gadget K w v = P ++ root K w := by
  have ha2 := wk_lt K w 0
  have hb2 := wk_lt K w (K - 1)
  unfold gadget root bridge
  by_cases hab : wk K w 0 = wk K w (K - 1)
  · rw [if_pos hab, List.append_nil]
    refine ⟨avoid_visit (by omega) (by omega) (by omega) hv hw hvw,
      List.replicate (K - 1) (1 - wk K w 0) ++ bitsL K v, ?_⟩
    simp only [hab, List.append_assoc]
  · rw [if_neg hab]
    have hq : 1 - wk K w (K - 1) = wk K w 0 := by omega
    have hr : 1 - wk K w 0 = wk K w (K - 1) := by omega
    rw [hq, hr]
    refine ⟨avoid_append (P := List.replicate (K - 1) (wk K w (K - 1)) ++ bitsL K v)
      (st' := List.replicate (K - 1) (wk K w 0)) (by simp) (by simp) (by simp)
      (avoid_visit (by omega) (by omega) (by omega) hv hw hvw) ?_, ?_⟩
    · split_ifs with hm
      · exact avoid_mono hK hab hm
      · simpa using avoid_nonmono hK hw hab hm hT
    · exact ⟨List.replicate (K - 1) (wk K w (K - 1)) ++ bitsL K v ++
        List.replicate (K - 1) (wk K w 0) ++
        (if Mono K w then [wk K w (K - 1), wk K w 0] else []), by simp⟩

theorem flat_ok {g : ℕ → List ℕ} (vs : List ℕ)
    (h : ∀ v ∈ vs, Avoid K w (root K w) (g v) ∧ ∃ P, root K w ++ g v = P ++ root K w) :
    Avoid K w (root K w) (vs.flatMap g) ∧ ∃ P, root K w ++ vs.flatMap g = P ++ root K w := by
  induction vs with
  | nil => exact ⟨avoid_nil _, [], by simp⟩
  | cons v vs ih =>
    obtain ⟨ih1, P2, hP2⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    obtain ⟨h1, P1, hP1⟩ := h v (by simp)
    rw [List.flatMap_cons]
    refine ⟨avoid_append length_root length_root hP1 h1 ih1, P1 ++ P2, ?_⟩
    rw [← List.append_assoc, hP1, List.append_assoc, hP2, List.append_assoc]

theorem tour_ok (hK : 3 ≤ K) (hw : w < 2 ^ K) (hT : ¬ Trans K w) :
    Avoid K w (root K w) (tour K w) ∧ ∃ P, root K w ++ tour K w = P ++ root K w :=
  flat_ok _ fun v hv => by
    simp only [others, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    exact gadget_ok hK hw hT hv.1 hv.2

theorem loop_comm : root K w ++ [1 - wk K w 0] = [1 - wk K w 0] ++ root K w := by
  rw [root, ← List.replicate_succ', List.replicate_succ]
  rfl

theorem avoid_loop (hK : 2 ≤ K) : Avoid K w (root K w) [1 - wk K w 0] := by
  intro t ht
  obtain rfl : t = 0 := by simpa using ht
  refine ⟨0, by omega, ?_⟩
  have := wk_lt K w 0
  rw [root, getD_rep_append, if_pos (by omega)]
  omega

theorem blockA_ok (hK : 3 ≤ K) (hw : w < 2 ^ K) (hT : ¬ Trans K w) :
    Avoid K w (root K w) (blockA K w) ∧ ∃ P, root K w ++ blockA K w = P ++ root K w := by
  obtain ⟨h1, P, hP⟩ := tour_ok hK hw hT
  refine ⟨avoid_append length_root length_root hP h1 (avoid_loop (by omega)),
    P ++ [1 - wk K w 0], ?_⟩
  rw [blockA, ← List.append_assoc, hP, List.append_assoc, loop_comm, List.append_assoc]

theorem blockB_ok (hK : 3 ≤ K) (hw : w < 2 ^ K) (hT : ¬ Trans K w) :
    Avoid K w (root K w) (blockB K w) ∧ ∃ P, root K w ++ blockB K w = P ++ root K w := by
  obtain ⟨h1, P, hP⟩ := tour_ok hK hw hT
  change Avoid K w (root K w) ([1 - wk K w 0] ++ tour K w) ∧
    ∃ P, root K w ++ ([1 - wk K w 0] ++ tour K w) = P ++ root K w
  refine ⟨avoid_append length_root length_root loop_comm (avoid_loop (by omega)) h1,
    [1 - wk K w 0] ++ P, ?_⟩
  rw [← List.append_assoc, loop_comm, List.append_assoc, hP, List.append_assoc]

theorem tour_covers {v : ℕ} (hv : v < 2 ^ K) (hvw : v ≠ w) :
    ∃ A B, tour K w = A ++ (bitsL K v ++ B) := by
  have hm : v ∈ others K w := by simp [others, hv, hvw]
  obtain ⟨s, t, hst⟩ := List.append_of_mem hm
  refine ⟨s.flatMap (gadget K w),
    List.replicate (K - 1) (1 - wk K w (K - 1)) ++ bridge K w ++ t.flatMap (gadget K w), ?_⟩
  rw [tour, hst, List.flatMap_append, List.flatMap_cons, gadget]
  simp [List.append_assoc]

theorem covers_of {xs A B : List ℕ} {v : ℕ} (h : xs = A ++ (bitsL K v ++ B)) (hK : 1 ≤ K) :
    ∃ s < xs.length, ∀ i < K, (root K w ++ xs).getD (s + i) 0 = wk K v i := by
  subst h
  refine ⟨K - 1 + A.length, by simp [length_bitsL]; omega, fun i hi => ?_⟩
  rw [← List.append_assoc, List.getD_append_right _ _ _ _ (by simp [length_root]),
    show K - 1 + A.length + i - (root K w ++ A).length = i by simp [length_root],
    List.getD_append _ _ _ _ (by rw [length_bitsL]; exact hi), getD_bitsL hi]

theorem closes_of {xs P : List ℕ} (hP : root K w ++ xs = P ++ root K w)
    (hx : K - 1 ≤ xs.length) :
    ∀ i < K - 1, xs.getD (xs.length - (K - 1) + i) 0 = (root K w).getD i 0 := by
  have hl : P.length = xs.length := by
    have := congrArg List.length hP
    simp only [List.length_append, length_root] at this
    omega
  intro i hi
  have e1 := congrArg (fun l => l.getD (xs.length + i) 0) hP
  rw [List.getD_append_right _ _ _ _ (by rw [length_root]; omega),
    List.getD_append_right _ _ _ _ (by omega), length_root, hl,
    show xs.length + i - (K - 1) = xs.length - (K - 1) + i by omega,
    Nat.add_sub_cancel_left] at e1
  exact e1

theorem binary_gadget (v : ℕ) : Binary (gadget K w v) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact wk_lt _ _ _
    · rw [(List.mem_replicate.1 hx).2]
      omega
  · have h0 := wk_lt K w 0
    have h1 := wk_lt K w (K - 1)
    unfold bridge at hx
    split_ifs at hx
    · simp at hx
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_replicate] at hx
      omega
    · simp only [List.nil_append, List.mem_replicate] at hx
      omega

theorem binary_tour : Binary (tour K w) := by
  intro x hx
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hx
  exact binary_gadget v x hv

theorem binary_root : Binary (root K w) := by
  intro x hx
  rw [(List.mem_replicate.1 hx).2]
  omega

theorem binary_blockA : Binary (blockA K w) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact binary_tour x hx
  · rw [List.mem_singleton.1 hx]; omega

theorem binary_blockB : Binary (blockB K w) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · omega
  · exact binary_tour x hx

end

/-! ## Every width -/

/-- **Each core word of every width `K >= 3` is individually necessary**: a badly approximable
`x` whose recurring width-`K` words are exactly all words except `w`. -/
theorem exact_missing_all (K : ℕ) (hK : 3 ≤ K) (w : ℕ) (hw : w ∈ SingleWordBA.core K) :
    ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧ (∃ M, ∀ n ≥ M, ¬ ∀ i < K, dg x (n + i) = wk K w i) ∧
      ∀ v < 2 ^ K, v ≠ w → ∀ N, ∃ n ≥ N, ∀ i < K, dg x (n + i) = wk K v i := by
  simp only [SingleWordBA.core, List.mem_filter, List.mem_range, Bool.not_eq_true',
    List.contains_eq_any_beq, List.any_cons, List.any_nil, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne] at hw
  obtain ⟨hw2, h1, h2, h3, h4, -⟩ := hw
  have hT : ¬ Trans K w := by
    rintro (h | h | h | h) <;> [exact h1 h; exact h2 h; exact h3 h; exact h4 h]
  have hr2 : 1 - wk K w 0 < 2 := by omega
  have hlen : (blockB K w).length = (blockA K w).length := by simp [blockA, blockB]
  obtain ⟨A, B, hAB⟩ := tour_covers (K := K) (w := w) (v := 1)
    (Nat.one_lt_two_pow (by omega)) (Ne.symm h1)
  have hmem : ∀ i < K, wk K 1 i ∈ tour K w := fun i hi => by
    rw [hAB]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, by simpa, rfl⟩))
  have hp1 : 2 ≤ 2 ^ (K - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hz : 0 ∈ tour K w := by
    have := hmem 0 (by omega)
    rwa [wk, Nat.sub_zero, Nat.div_eq_of_lt (by omega)] at this
  have ho : 1 ∈ tour K w := by
    have := hmem (K - 1) (by omega)
    rwa [wk, show K - 1 - (K - 1) = 0 by omega, pow_zero, Nat.div_one] at this
  have hmix : ∃ a ∈ tour K w, a ≠ 1 - wk K w 0 := by
    rcases (show 1 - wk K w 0 = 0 ∨ 1 - wk K w 0 = 1 by omega) with h | h <;> rw [h]
    exacts [⟨1, ho, by norm_num⟩, ⟨0, hz, by norm_num⟩]
  have htK : K ≤ (tour K w).length := by rw [hAB]; simp [length_bitsL]; omega
  have hKA : K ≤ (blockA K w).length := by simp [blockA]; omega
  have hKB : K ≤ (blockB K w).length := by rw [hlen]; exact hKA
  obtain ⟨avA, PA, hPA⟩ := blockA_ok hK hw2 hT
  obtain ⟨avB, PB, hPB⟩ := blockB_ok hK hw2 hT
  have okA := checked_block (w := w) length_root hKA binary_root binary_blockA
    (closes_of hPA (by omega)) avA fun v hv hvw => by
      obtain ⟨A, B, h⟩ := tour_covers (K := K) (w := w) hv hvw
      exact covers_of (A := A) (B := B ++ [1 - wk K w 0]) (by rw [blockA, h]; simp) (by omega)
  have okB := checked_block (w := w) length_root hKB binary_root binary_blockB
    (closes_of hPB (by omega)) avB fun v hv hvw => by
      obtain ⟨A, B, h⟩ := tour_covers (K := K) (w := w) hv hvw
      exact covers_of (A := (1 - wk K w 0) :: A) (B := B) (by rw [blockB, h]; simp) (by omega)
  rw [hlen] at okB
  have hne : ofBits (blockA K w) ≠ ofBits (blockB K w) :=
    distinct_loops binary_tour hr2 hmix
  have hroomB := value_room binary_blockB (List.mem_cons_of_mem _ hz)
  rw [hlen] at hroomB
  obtain ⟨hb, hav, hrec⟩ := SingleWordBA.single_word (by omega) hKA (by omega)
    (value_room binary_blockA (List.mem_append_left _ hz)) hroomB hne okA okB
  exact ⟨_, hb, irrational_of_bad hb, ⟨_, hav⟩, hrec⟩

end NormalNumbers.SqrtTwoRoutes.SingleWordAll
