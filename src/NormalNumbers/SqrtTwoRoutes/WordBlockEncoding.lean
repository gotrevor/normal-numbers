/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SingleWordBA

/-!
# Binary blocks as lists of digits

Kernel-checked; ported with only this header, the docstring, the
namespace, re-wrapped long lines and no `#print`.  `ofBits` encodes a `List ℕ` most significant
digit first.

* `read_bit`: `bitP` reads the list back; `value_lt`, `value_room` (a zero digit leaves room for
  `+ 2`), `value_injective`, `value_append`.
* `distinct_loops`: `xs ++ [c]` and `c :: xs` encode differently once some digit of `xs` is not `c`.
* `read_join`: `SingleWordBA.e` reads `(root ++ xs).getD j 0`.
* **`checked_block`**: list-level closure, avoidance and covering give `SingleWordBA.okB = true`.
-/

namespace NormalNumbers.SqrtTwoRoutes.WordBlockEncoding
open PowThreeCells

/-- Encode a list of binary digits, most significant first. -/
def ofBits : List ℕ → ℕ
  | [] => 0
  | b :: bs => ofBits bs + 2 ^ bs.length * b

def Binary (bs : List ℕ) : Prop := ∀ b ∈ bs, b < 2

private theorem cons_binary {b : ℕ} {bs : List ℕ} (h : Binary (b::bs)) :
    b < 2 ∧ Binary bs := ⟨h _ (by simp), fun a ha => h _ (by simp [ha])⟩

theorem value_lt {bs : List ℕ} (h : Binary bs) : ofBits bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := cons_binary h
    have hl := ih ht
    simp only [ofBits,List.length_cons,pow_succ]
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> simp <;> omega

theorem value_room {bs : List ℕ} (h : Binary bs) (hz : 0 ∈ bs) :
    ofBits bs + 2 ≤ 2^bs.length := by
  induction bs with
  | nil => simp at hz
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := cons_binary h
    have hl := value_lt ht
    simp only [ofBits,List.length_cons,pow_succ]
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    · simp; omega
    · have hh := ih ht (by simpa using hz)
      simp; omega

theorem read_bit {bs : List ℕ} (h : Binary bs) (i : ℕ) (hi : i < bs.length) :
    bitP bs.length (ofBits bs) i = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := cons_binary h
    have hpos : 0 < 2^bs.length := by positivity
    cases i with
    | zero =>
      simp only [bitP,ofBits,List.length_cons,Nat.add_sub_cancel,Nat.sub_zero,
        List.getElem_cons_zero]
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (value_lt ht), Nat.zero_add,
        Nat.mod_eq_of_lt hb]
    | succ j =>
      have hj : j < bs.length := by simpa using hi
      have hsplit : 2^bs.length * b = 2^(bs.length-1-j) * (2*(2^j*b)) := by
        nth_rewrite 1 [show bs.length = (bs.length-1-j)+(j+1) by omega]
        rw [pow_add,pow_succ]; ring
      have he : (b::bs).length-1-(j+1) = bs.length-1-j := by simp; omega
      change (ofBits bs + 2^bs.length*b) / 2^((b::bs).length-1-(j+1)) % 2 = bs[j]
      rw [he,hsplit,Nat.add_mul_div_left _ _ (by positivity)]
      rw [Nat.add_mul_mod_self_left]
      exact ih ht j hj

theorem value_injective {xs ys : List ℕ} (hx : Binary xs) (hy : Binary ys)
    (hlen : xs.length = ys.length) (he : ofBits xs = ofBits ys) : xs = ys := by
  apply List.ext_getElem hlen
  intro i hi hj
  rw [← read_bit hx i hi, ← read_bit hy i hj, hlen, he]

theorem value_append (xs ys : List ℕ) :
    ofBits (xs ++ ys) = ofBits ys + 2^ys.length * ofBits xs := by
  induction xs with
  | nil => simp [ofBits]
  | cons b xs ih => simp only [List.cons_append,ofBits,List.length_append,ih,pow_add]; ring

/-- Commuting with a single bit forces every element of the word to be that bit. -/
theorem commute_singleton {xs : List ℕ} {c : ℕ} (h : xs ++ [c] = c :: xs) :
    ∀ a ∈ xs, a = c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,tail⟩ := h
    simpa using ih tail

theorem distinct_loops {xs : List ℕ} {c : ℕ} (hx : Binary xs) (hc : c < 2)
    (mixed : ∃ a ∈ xs, a ≠ c) : ofBits (xs++[c]) ≠ ofBits (c::xs) := by
  intro eq
  have h1 : Binary (xs++[c]) := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact hx a ha
    · simpa [List.mem_singleton.mp ha] using hc
  have h2 : Binary (c::xs) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    exacts [hc,hx _ ha]
  have h := value_injective h1 h2 (by simp) eq
  obtain ⟨a,ha,ne⟩ := mixed
  exact ne (commute_singleton h a ha)

/-- Reading the numeric prefix-plus-block address agrees with reading the concatenated list. -/
theorem read_join {root xs : List ℕ} {K j : ℕ} (hr : root.length = K-1)
    (hb : Binary root) (hx : Binary xs) (hj : j < root.length + xs.length) :
    SingleWordBA.e xs.length K (ofBits root) (ofBits xs) j = (root++xs).getD j 0 := by
  have hlen : j < (root++xs).length := by simpa using hj
  rw [List.getD_eq_getElem _ _ hlen]
  unfold SingleWordBA.e
  split_ifs with h
  · have h' : j < root.length := by omega
    rw [←hr, read_bit hb _ h', List.getElem_append_left h']
  · have h' : root.length ≤ j := by omega
    rw [←hr, read_bit hx _ (by omega), List.getElem_append_right h']

/-- Transfer the list-level closing, avoidance and covering properties directly to okB. -/
theorem checked_block {root xs : List ℕ} {K w : ℕ} (hr : root.length = K-1)
    (hp : K ≤ xs.length) (hb : Binary root) (hx : Binary xs)
    (closes : ∀ i < K-1, xs.getD (xs.length-(K-1)+i) 0 = root.getD i 0)
    (avoids : ∀ s < xs.length, ∃ i < K, (root++xs).getD (s+i) 0 ≠ MultPhase.wk K w i)
    (covers : ∀ v < 2^K, v ≠ w → ∃ s < xs.length, ∀ i < K,
      (root++xs).getD (s+i) 0 = MultPhase.wk K v i) :
    SingleWordBA.okB xs.length K (ofBits root) (ofBits xs) w = true := by
  simp only [SingleWordBA.okB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    simpa only [←hr,read_bit hx _ (by omega : xs.length-root.length+i < xs.length),
      read_bit hb _ (by omega : i < root.length),
      List.getD_eq_getElem xs 0 (by omega : xs.length-root.length+i < xs.length),
      List.getD_eq_getElem root 0 (by omega : i < root.length)] using closes i hi
  · intro s hs
    obtain ⟨i,hi,ne⟩ := avoids s hs
    exact ⟨i,hi,by rwa [read_join hr hb hx (by omega)]⟩
  · intro v hv
    by_cases e : v=w
    · exact Or.inl e
    · obtain ⟨s,hs,all⟩ := covers v hv e
      exact Or.inr ⟨s,hs,fun i hi => by rw [read_join hr hb hx (by omega)]; exact all i hi⟩

end NormalNumbers.SqrtTwoRoutes.WordBlockEncoding
