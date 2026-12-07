/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudgetCert

/-!
# Soundness of the run-budget certificate

From `nodeOK` at every node and `rootOK`: for every omission vector `f`
(values `< 8`) and every path of kept cells on `[N, E)`, the digits read through `g` split into
`RunSegments` with at most `V 0` periodic runs of period `<= 30` and gaps of length `<= K`
(**`segments`**).  The node-by-node invariants are `node_sound`; `segments` applies
`RunBudgetSegments.segments_of_potential` at the root, where local and global ids agree.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunBudgetCert

open RunBudgetSegments

variable {G : Graph} {C : Cert}

namespace Cert

/-! ## Unfolding -/

section unfold
variable {f : ℕ → ℕ} {j i l : ℕ}

theorem phi_P (h : C.st j (C.ch f j) i = 1) : C.phi f j i = [C.V j, 2, C.v1 j (C.ch f j) i] := by
  rw [phi]; simp [h]

theorem phi_S (h : C.st j (C.ch f j) i = 2) : C.phi f j i = [0, 0, C.v1 j (C.ch f j) i] := by
  rw [phi]; simp [h]

theorem phi_N (h : C.st j (C.ch f j) i = 3) :
    C.phi f j i = [C.v1 j (C.ch f j) i, 1, C.v2 j (C.ch f j) i] := by
  rw [phi]; simp [h]

theorem phi_Y (h : C.st j (C.ch f j) i = 4) (hg : C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) = 0) :
    C.phi f j i = [C.gb j (C.ch f j) (C.v1 j (C.ch f j) i), 1,
      C.gt j (C.ch f j) (C.v1 j (C.ch f j) i)] := by
  rw [phi]; simp [h, hg]

theorem phi_X (h : C.st j (C.ch f j) i = 4) (hg : C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) ≠ 0)
    (hb : j < C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) ∧
      C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) < C.T) :
    C.phi f j i =
      (C.gb j (C.ch f j) (C.v1 j (C.ch f j) i) - C.V (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) +
        (C.phi f (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) (C.v2 j (C.ch f j) i)).headD 0) ::
      1 :: C.gt j (C.ch f j) (C.v1 j (C.ch f j) i) ::
      C.phi f (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) (C.v2 j (C.ch f j) i) := by
  rw [phi]; simp [h, hg, hb]

theorem run_iff : C.run f j i l ↔
    l < C.size j ∧ C.st j (C.ch f j) i = 4 ∧ C.st j (C.ch f j) l = 4 ∧
      C.v1 j (C.ch f j) l = C.v1 j (C.ch f j) i ∧
      (if C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) = 0 then l = C.v2 j (C.ch f j) i
       else if _h : j < C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) ∧
          C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) < C.T then
        C.run f (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) (C.v2 j (C.ch f j) i)
          (C.v2 j (C.ch f j) l)
       else False) := by
  rw [run]

theorem cyc_iff : C.cyc f j i ↔ C.st j (C.ch f j) i = 4 ∧
    (if C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) = 0 then True
     else if _h : j < C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) ∧
        C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) < C.T then
      C.cyc f (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) (C.v2 j (C.ch f j) i)
     else False) := by
  rw [cyc]

theorem per_eq : C.per f j i =
    (if C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) = 0 then C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)
     else if _h : j < C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) ∧
        C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) < C.T then
      C.per f (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) (C.v2 j (C.ch f j) i)
     else 0) := by
  rw [per]

theorem per_Y (hg : C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) = 0) :
    C.per f j i = C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) := by
  rw [per]; simp [hg]

theorem per_X (hg : C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) ≠ 0)
    (hb : j < C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) ∧
      C.gr j (C.ch f j) (C.v1 j (C.ch f j) i) < C.T) :
    C.per f j i = C.per f (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) (C.v2 j (C.ch f j) i) := by
  rw [per]; simp [hg, hb]

theorem iter_eq (j c : ℕ) : ∀ n i, C.iter j c n i = (C.v2 j c)^[n] i
  | 0, _ => rfl
  | n + 1, i => by rw [iter, iter_eq j c n, Function.iterate_succ_apply]

end unfold

/-! ## Local successor ranges -/

theorem gid_lt {j : ℕ} (hrow : ∀ i < C.size j, C.rowOK G j i = true) {a b : ℕ} (hab : a < b)
    (hb : b < C.size j) : C.gid j a < C.gid j b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h := hrow b (by omega)
    simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hstep : C.gid j b < C.gid j (b + 1) := by
      rcases h.1.1.1.1.1.1.2 with h' | h'
      · omega
      · exact h'
    rcases Nat.lt_or_ge a b with h1 | h1
    · exact (ih h1 (by omega)).trans hstep
    · rw [show a = b by omega]; exact hstep

theorem gid_le {j : ℕ} (hrow : ∀ i < C.size j, C.rowOK G j i = true) {a b : ℕ} (hab : a ≤ b)
    (hb : b < C.size j) : C.gid j a ≤ C.gid j b := by
  rcases Nat.eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact (gid_lt hrow h hb).le

theorem gid_inj {j : ℕ} (hrow : ∀ i < C.size j, C.rowOK G j i = true) {a b : ℕ}
    (ha : a < C.size j) (hb : b < C.size j) (h : C.gid j a = C.gid j b) : a = b := by
  rcases Nat.lt_trichotomy a b with h' | h' | h'
  · exact absurd h (gid_lt hrow h' hb).ne
  · exact h'
  · exact absurd h (gid_lt hrow h' ha).ne'

theorem succ_iff {j : ℕ} (hrow : ∀ i < C.size j, C.rowOK G j i = true) {i l : ℕ}
    (hi : i < C.size j) (hl : l < C.size j) :
    (C.lo j i ≤ l ∧ l < C.hi j i) ↔
      (G.A (C.gid j i) ≤ C.gid j l ∧ C.gid j l < G.B (C.gid j i)) := by
  have h := hrow i hi
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hlohi⟩, hhi⟩, hlo1⟩, hlo2⟩, hhi1⟩, hhi2⟩ := h
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases hlo2 with h | h
      · omega
      · exact h.trans (gid_le hrow h1 hl)
    · rcases hhi1 with h | h
      · omega
      · exact lt_of_le_of_lt (gid_le hrow (by omega) (by omega)) h
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hc
      rcases hlo1 with h | h
      · omega
      · have := gid_le hrow (a := l) (b := C.lo j i - 1) (by omega) (by omega)
        omega
    · by_contra hc
      rcases hhi2 with h | h
      · omega
      · have := gid_le hrow (a := C.hi j i) (b := l) (by omega) hl
        omega

/-! ## List comparisons -/

theorem lt3 {a b x y t s : ℕ} {l m : List ℕ} :
    a :: x :: t :: l < b :: y :: s :: m ↔
      a < b ∨ a = b ∧ (x < y ∨ x = y ∧ (t < s ∨ t = s ∧ l < m)) := by
  simp only [List.cons_lt_cons_iff]

theorem head_mono : ∀ {l m : List ℕ}, l ≤ m → l.headD 0 ≤ m.headD 0
  | [], _, _ => by simp
  | a :: l, [], h => absurd h (by simp)
  | a :: l, b :: m, h => by
    simp only [List.headD_cons]
    rcases lt_or_eq_of_le h with h | h
    · rw [List.cons_lt_cons_iff] at h; omega
    · simp at h; omega

/-! ## The edge invariant -/

/-- The three facts `segments_of_potential` needs along a kept local edge `i -> l`. -/
def EdgeGood (C : Cert) (f : ℕ → ℕ) (j i l : ℕ) : Prop :=
  C.phi f j l ≤ C.phi f j i ∧ (C.phi f j l = C.phi f j i → C.run f j i l) ∧
    (C.cyc f j i → ¬ C.run f j i l → (C.phi f j l).headD 0 < (C.phi f j i).headD 0)

theorem good_of_lt {f : ℕ → ℕ} {j i l : ℕ} (hlt : C.phi f j l < C.phi f j i)
    (hh : C.cyc f j i → (C.phi f j l).headD 0 < (C.phi f j i).headD 0) :
    C.EdgeGood f j i l :=
  ⟨hlt.le, fun h => absurd h hlt.ne, fun h _ => hh h⟩

/-! ## Reading the checks -/

/-- Cells kept by `f`. -/
def alive (G : Graph) (f : ℕ → ℕ) (u : ℕ) : Prop := ∀ k < G.M, G.lab k u ≠ f k

section checks
variable {j c i l : ℕ}

theorem cell_kind (h : C.cellOK G j c i = true) : C.st j c i ≤ 4 := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1

theorem cell_R (h : C.cellOK G j c i = true) (hx : C.st j c i = 0) :
    C.free j = false ∧ G.lab (C.mul j) (C.gid j i) = c := by
  simp only [cellOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, hx,
    not_true_eq_false, false_or, Bool.not_eq_true', beq_iff_eq] at h
  exact h.1.1.1.2

theorem cell_edge (h : C.cellOK G j c i = true) (hx : C.st j c i ≠ 0) (hl1 : C.lo j i ≤ l)
    (hl2 : l < C.hi j i) (hl : C.st j c l ≠ 0) : C.edgeOK j c i l = true := by
  simp only [cellOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hx, false_or,
    List.all_eq_true, List.mem_range'_1] at h
  rcases h.1.1.2 l ⟨hl1, by omega⟩ with h' | h'
  · exact absurd h' hl
  · exact h'

theorem cell_N (h : C.cellOK G j c i = true) (hx : C.st j c i = 3) : C.v1 j c i ≤ C.V j := by
  simp only [cellOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, hx,
    decide_eq_true_eq] at h
  exact h.1.2.resolve_left (by simp)

theorem cell_G (h : C.cellOK G j c i = true) (hx : C.st j c i = 4) : C.groupOK j c i = true := by
  simp only [cellOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, hx] at h
  exact h.2.resolve_left (by simp)

theorem group_val (h : C.groupOK j c i = true) :
    C.valOf j c i ≤ C.gb j c (C.v1 j c i) ∧ C.gb j c (C.v1 j c i) ≤ C.V j := by
  simp only [groupOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem group_X (h : C.groupOK j c i = true) (hg : C.gk j c (C.v1 j c i) ≠ 0) :
    j < C.gr j c (C.v1 j c i) ∧ C.gr j c (C.v1 j c i) < C.T ∧
      C.v2 j c i < C.size (C.gr j c (C.v1 j c i)) ∧
      C.gid (C.gr j c (C.v1 j c i)) (C.v2 j c i) = C.gid j i := by
  simp only [groupOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := h.2
  split_ifs at h2 with h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    exact absurd h2.1.1.1.1.1.1.1 hg

theorem group_Y (h : C.groupOK j c i = true) (hg : C.gk j c (C.v1 j c i) = 0) :
    C.lo j i ≤ C.v2 j c i ∧ C.v2 j c i < C.hi j i ∧ C.st j c (C.v2 j c i) = 4 ∧
      C.v1 j c (C.v2 j c i) = C.v1 j c i ∧ 1 ≤ C.gr j c (C.v1 j c i) ∧
      C.gr j c (C.v1 j c i) ≤ 30 ∧ C.iter j c (C.gr j c (C.v1 j c i)) i = i := by
  simp only [groupOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := h.2
  rw [if_neg (by omega)] at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨_, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩ := h2
  exact ⟨h3, h4, h5, h6, h7, h8, h10⟩

theorem edge_P (h : C.edgeOK j c i l = true) (hl : C.st j c l = 1) :
    C.st j c i = 1 ∧ C.v1 j c l < C.v1 j c i := by
  simp only [edgeOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, hl,
    not_true_eq_false, false_or, beq_iff_eq, decide_eq_true_eq] at h
  exact h.1.1

theorem edge_S (h : C.edgeOK j c i l = true) (hi : C.st j c i = 2) :
    C.st j c l = 2 ∧ C.v1 j c l < C.v1 j c i := by
  simp only [edgeOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, hi,
    not_true_eq_false, false_or, beq_iff_eq, decide_eq_true_eq] at h
  exact h.1.2

theorem edge_core (h : C.edgeOK j c i l = true) (hi : C.st j c i = 3 ∨ C.st j c i = 4)
    (hl : C.st j c l = 3 ∨ C.st j c l = 4) :
    (C.st j c i = 4 ∧ C.st j c l = 4 ∧ C.v1 j c i = C.v1 j c l ∧ C.gk j c (C.v1 j c i) = 1) ∨
    (C.st j c i = 4 ∧ C.gk j c (C.v1 j c i) = 0 ∧ l = C.v2 j c i) ∨
    C.bOf j c l + C.valOf j c i < C.bOf j c i ∨
    (C.bOf j c l + C.valOf j c i = C.bOf j c i ∧ C.tOf j c l < C.tOf j c i) := by
  have hc : C.isCore j c i = true ∧ C.isCore j c l = true := by
    simp only [isCore, Bool.or_eq_true, beq_iff_eq]; exact ⟨hi, hl⟩
  simp only [edgeOK, Bool.and_eq_true, hc, Bool.and_self, Bool.not_true, Bool.false_or] at h
  simp only [coreEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h.2 with ((h | h) | h) | h
  · exact Or.inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · exact Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end checks

/-! ## The invariants -/

section sound
variable {f : ℕ → ℕ} {j i : ℕ} (hf : ∀ k < G.M, f k < 8)
  (hnodes : ∀ j < C.T, C.nodeOK G j = true)
include hf hnodes

omit hf in
theorem rows (hj : j < C.T) : ∀ i < C.size j, C.rowOK G j i = true := by
  have h := hnodes j hj
  simp only [nodeOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.1

theorem cells (hj : j < C.T) (hi : i < C.size j) : C.cellOK G j (C.ch f j) i = true := by
  have h := hnodes j hj
  simp only [nodeOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  unfold ch
  split_ifs at h ⊢ with hfr
  · simp only [choiceOK, List.all_eq_true, List.mem_range] at h
    exact h.2 i hi
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    simp only [choiceOK, List.all_eq_true, List.mem_range] at h
    exact h.2.2 _ (hf _ h.2.1) i hi

theorem kept (hj : j < C.T) (hi : i < C.size j) (ha : alive G f (C.gid j i)) :
    C.st j (C.ch f j) i ≠ 0 := by
  intro h0
  have hc := cells hf hnodes hj hi
  obtain ⟨hfr, hlab⟩ := cell_R hc h0
  have h := hnodes j hj
  simp only [nodeOK, Bool.and_eq_true, hfr, Bool.false_eq_true, if_false,
    decide_eq_true_eq] at h
  unfold ch at hlab
  rw [hfr] at hlab
  exact ha _ h.2.1 hlab

omit hf hnodes in
theorem phi_0 {j i : ℕ} (h : C.st j (C.ch f j) i = 0) : C.phi f j i = [] := by
  rw [phi]; simp [h]

omit hf hnodes in
theorem not_cyc {j i : ℕ} (h : C.st j (C.ch f j) i ≠ 4) : ¬ C.cyc f j i := by
  rw [cyc_iff]; exact fun h' => h h'.1

omit hf hnodes in
/-- Run steps stay among `cyc` cells and keep the period. -/
theorem run_props : ∀ n j, C.T - j = n → ∀ i l, C.run f j i l →
    C.cyc f j i ∧ C.cyc f j l ∧ C.per f j l = C.per f j i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hn i l h
  rw [run_iff] at h
  obtain ⟨-, hsi, hsl, hv, hrest⟩ := h
  by_cases hg : C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) = 0
  · refine ⟨?_, ?_, ?_⟩
    · rw [cyc_iff]; exact ⟨hsi, by simp [hg]⟩
    · rw [cyc_iff, hv]; exact ⟨hsl, by simp [hg]⟩
    · rw [per_Y (i := l) (by rw [hv]; exact hg), per_Y hg, hv]
  · rw [if_neg hg] at hrest
    split_ifs at hrest with hb
    obtain ⟨h1, h2, h3⟩ := ih _ (by omega) _ rfl _ _ hrest
    refine ⟨?_, ?_, ?_⟩
    · rw [cyc_iff]; refine ⟨hsi, ?_⟩; rw [if_neg hg, dif_pos hb]; exact h1
    · rw [cyc_iff, hv]; refine ⟨hsl, ?_⟩; rw [if_neg hg, dif_pos hb]; exact h2
    · rw [per_X (i := l) (by rw [hv]; exact hg) (by rw [hv]; exact hb), per_X hg hb, hv]; exact h3

/-- Heads are at most `V`, and at least one on `cyc` cells. -/
theorem bounds : ∀ n j, C.T - j = n → j < C.T → ∀ i < C.size j,
    (C.phi f j i).headD 0 ≤ C.V j ∧ (C.cyc f j i → 1 ≤ (C.phi f j i).headD 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hn hj i hi
  have hc := cells hf hnodes hj hi
  have hk := cell_kind hc
  rcases (show C.st j (C.ch f j) i = 0 ∨ C.st j (C.ch f j) i = 1 ∨ C.st j (C.ch f j) i = 2 ∨
      C.st j (C.ch f j) i = 3 ∨ C.st j (C.ch f j) i = 4 by omega) with h | h | h | h | h
  · rw [phi_0 h]; exact ⟨by simp, fun hcy => absurd hcy (not_cyc (by omega))⟩
  · rw [phi_P h]; exact ⟨by simp, fun hcy => absurd hcy (not_cyc (by omega))⟩
  · rw [phi_S h]; exact ⟨by simp, fun hcy => absurd hcy (not_cyc (by omega))⟩
  · rw [phi_N h]; exact ⟨by simpa using cell_N hc h, fun hcy => absurd hcy (not_cyc (by omega))⟩
  · have hgr := cell_G hc h
    have hv := group_val hgr
    by_cases hg : C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) = 0
    · rw [phi_Y h hg]
      have : C.valOf j (C.ch f j) i = 1 := by simp [valOf, h, hg]
      simp only [List.headD_cons]
      exact ⟨hv.2, fun _ => by omega⟩
    · obtain ⟨hb1, hb2, hsz, -⟩ := group_X hgr hg
      obtain ⟨ih1, ih2⟩ := ih _ (by omega) _ rfl hb2 _ hsz
      have hval : C.valOf j (C.ch f j) i = C.V (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) := by
        simp [valOf, h, hg]
      rw [phi_X h hg ⟨hb1, hb2⟩]
      simp only [List.headD_cons]
      refine ⟨by omega, fun hcy => ?_⟩
      rw [cyc_iff, if_neg hg, dif_pos ⟨hb1, hb2⟩] at hcy
      have := ih2 hcy.2
      omega

/-- Shape of the potential on a core cell. -/
theorem core_shape {j i : ℕ} (hj : j < C.T) (hi : i < C.size j)
    (hs : C.st j (C.ch f j) i = 3 ∨ C.st j (C.ch f j) i = 4) :
    ∃ h r, C.phi f j i = h :: 1 :: C.tOf j (C.ch f j) i :: r ∧ h ≤ C.bOf j (C.ch f j) i ∧
      C.valOf j (C.ch f j) i ≤ C.bOf j (C.ch f j) i ∧
      C.bOf j (C.ch f j) i - C.valOf j (C.ch f j) i ≤ h ∧
      (C.cyc f j i → C.bOf j (C.ch f j) i - C.valOf j (C.ch f j) i + 1 ≤ h) ∧
      C.bOf j (C.ch f j) i ≤ C.V j := by
  have hc := cells hf hnodes hj hi
  rcases hs with h | h
  · refine ⟨C.v1 j (C.ch f j) i, [], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [phi_N h]; simp [tOf, h]
    · simp [bOf, h]
    · simp [valOf, h]
    · simp [bOf, valOf, h]
    · exact fun hcy => absurd hcy (not_cyc (by omega))
    · simpa [bOf, h] using cell_N hc h
  · have hgr := cell_G hc h
    have hv := group_val hgr
    have hb : C.bOf j (C.ch f j) i = C.gb j (C.ch f j) (C.v1 j (C.ch f j) i) := by
      simp [bOf, h]
    have ht : C.tOf j (C.ch f j) i = C.gt j (C.ch f j) (C.v1 j (C.ch f j) i) := by
      simp [tOf, h]
    rw [hb, ht]
    by_cases hg : C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) = 0
    · have hval : C.valOf j (C.ch f j) i = 1 := by simp [valOf, h, hg]
      rw [hval] at hv ⊢
      exact ⟨_, [], phi_Y h hg, le_rfl, hv.1, by omega, fun _ => by omega, hv.2⟩
    · obtain ⟨hb1, hb2, hsz, -⟩ := group_X hgr hg
      obtain ⟨ih1, ih2⟩ := bounds hf hnodes _ _ rfl hb2 _ hsz
      have hval : C.valOf j (C.ch f j) i = C.V (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) := by
        simp [valOf, h, hg]
      rw [hval] at hv ⊢
      refine ⟨_, _, phi_X h hg ⟨hb1, hb2⟩, by omega, hv.1, by omega, fun hcy => ?_, hv.2⟩
      rw [cyc_iff, if_neg hg, dif_pos ⟨hb1, hb2⟩] at hcy
      have := ih2 hcy.2
      omega

/-- Run walks from a `cyc` cell return after the period. -/
theorem returns : ∀ n j, C.T - j = n → j < C.T → ∀ i < C.size j, C.cyc f j i →
    1 ≤ C.per f j i ∧ C.per f j i ≤ 30 ∧ Returns (C.run f j) (C.per f j) i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hn hj i hi hcy
  have hc := cells hf hnodes hj hi
  have hcy' := hcy
  rw [cyc_iff] at hcy'
  obtain ⟨h, hrest⟩ := hcy'
  have hgr := cell_G hc h
  set c := C.ch f j with hcdef
  set g := C.v1 j c i with hgdef
  -- along a run walk every cell is in group `g`
  have walk_group : ∀ w : ℕ → ℕ, w 0 = i → ∀ p, (∀ m < p, C.run f j (w m) (w (m + 1))) →
      ∀ m ≤ p, C.st j c (w m) = 4 ∧ C.v1 j c (w m) = g ∧ (0 < m → w m < C.size j) := by
    intro w hw0 p hsteps m
    induction m with
    | zero => intro; rw [hw0]; exact ⟨h, rfl, by omega⟩
    | succ m ihm =>
      intro hm
      obtain ⟨-, h2, -⟩ := ihm (by omega)
      have hr := hsteps m (by omega)
      rw [run_iff] at hr
      obtain ⟨hl, -, hsl, hv, -⟩ := hr
      exact ⟨hsl, hv.trans h2, fun _ => hl⟩
  by_cases hg : C.gk j c g = 0
  · obtain ⟨-, -, -, -, hp1, hp2, hit⟩ := group_Y hgr hg
    have hper : C.per f j i = C.gr j c g := per_Y hg
    refine ⟨by rw [hper]; omega, by rw [hper]; omega, fun w hw0 hsteps => ?_⟩
    rw [hper] at hsteps ⊢
    have hfol : ∀ m ≤ C.gr j c g, w m = (C.v2 j c)^[m] i := by
      intro m
      induction m with
      | zero => intro; simpa using hw0
      | succ m ihm =>
        intro hm
        have hr := hsteps m (by omega)
        obtain ⟨-, h2, -⟩ := walk_group w hw0 _ hsteps m (by omega)
        rw [run_iff] at hr
        obtain ⟨-, -, -, -, hlast⟩ := hr
        rw [h2, if_pos hg] at hlast
        rw [hlast, ihm (by omega), Function.iterate_succ_apply']
    rw [hfol _ le_rfl, ← iter_eq]
    exact hit
  · obtain ⟨hb1, hb2, hsz, hgid⟩ := group_X hgr hg
    rw [if_neg hg, dif_pos ⟨hb1, hb2⟩] at hrest
    obtain ⟨hp1, hp2, hret⟩ := ih _ (by omega) _ rfl hb2 _ hsz hrest
    have hper : C.per f j i = C.per f (C.gr j c g) (C.v2 j c i) := per_X hg ⟨hb1, hb2⟩
    refine ⟨by rw [hper]; omega, by rw [hper]; omega, fun w hw0 hsteps => ?_⟩
    rw [hper] at hsteps ⊢
    have hw' := hret (fun m => C.v2 j c (w m)) (by simp [hw0]) fun m hm => by
      have hr := hsteps m hm
      obtain ⟨-, h2, -⟩ := walk_group w hw0 _ hsteps m hm.le
      rw [run_iff] at hr
      obtain ⟨-, -, -, -, hlast⟩ := hr
      rw [h2, if_neg hg, dif_pos ⟨hb1, hb2⟩] at hlast
      exact hlast
    set p := C.per f (C.gr j c g) (C.v2 j c i)
    obtain ⟨hsp, hvp, hszp⟩ := walk_group w hw0 p hsteps p le_rfl
    have hszp := hszp (by omega)
    have hcp := cells hf hnodes hj hszp
    have hgrp := cell_G hcp hsp
    have hgp := (group_X hgrp (by rw [hvp]; exact hg)).2.2.2
    rw [hvp] at hgp
    have : C.gid j (w p) = C.gid j i := by
      rw [← hgp, hw', hgid]
    exact gid_inj (rows hnodes hj) hszp hi this

/-- **Along every kept local edge the potential does not increase**; an equal step is a `run`
step, and leaving a `cyc` cell by a non-run step drops the head. -/
theorem edges : ∀ n j, C.T - j = n → j < C.T → ∀ i l, i < C.size j → l < C.size j →
    alive G f (C.gid j i) → alive G f (C.gid j l) → C.lo j i ≤ l → l < C.hi j i →
    C.EdgeGood f j i l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hn hj i l hi hl hai hal hl1 hl2
  have hci := cells hf hnodes hj hi
  have hcl := cells hf hnodes hj hl
  have hki := kept hf hnodes hj hi hai
  have hkl := kept hf hnodes hj hl hal
  have hei := cell_edge hci hki hl1 hl2 hkl
  have hti := cell_kind hci
  have htl := cell_kind hcl
  -- a Pre target: the source is Pre with a larger potential
  by_cases hPl : C.st j (C.ch f j) l = 1
  · obtain ⟨hPi, hlt⟩ := edge_P hei hPl
    refine good_of_lt ?_ (fun hcy => absurd hcy (not_cyc (by omega)))
    rw [phi_P hPl, phi_P hPi, lt3]
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hlt⟩⟩
  -- a Pre source, non-Pre target: the second entry drops from 2
  by_cases hPi : C.st j (C.ch f j) i = 1
  · refine good_of_lt ?_ (fun hcy => absurd hcy (not_cyc (by omega)))
    rw [phi_P hPi]
    by_cases hSl : C.st j (C.ch f j) l = 2
    · rw [phi_S hSl, lt3]
      rcases Nat.eq_zero_or_pos (C.V j) with h | h
      · exact Or.inr ⟨h.symm, Or.inl (by norm_num)⟩
      · exact Or.inl h
    · obtain ⟨h0, r, hphi, hle, -, -, -, hV⟩ := core_shape hf hnodes hj hl (by omega)
      rw [hphi, lt3]
      rcases Nat.lt_or_ge h0 (C.V j) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, Or.inl (by norm_num)⟩
  -- a Suf source: the target is Suf with a smaller potential
  by_cases hSi : C.st j (C.ch f j) i = 2
  · obtain ⟨hSl, hlt⟩ := edge_S hei hSi
    refine good_of_lt ?_ (fun hcy => absurd hcy (not_cyc (by omega)))
    rw [phi_S hSl, phi_S hSi, lt3]
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hlt⟩⟩
  have hcore_i : C.st j (C.ch f j) i = 3 ∨ C.st j (C.ch f j) i = 4 := by omega
  obtain ⟨hhi, ri, hphii, hlei, hvi, hbvi, hcyi, hVi⟩ := core_shape hf hnodes hj hi hcore_i
  -- a core source, Suf target: the first entry drops to 0, strictly on a `cyc` cell
  by_cases hSl : C.st j (C.ch f j) l = 2
  · refine good_of_lt ?_ (fun hcy => ?_)
    · rw [phi_S hSl, hphii, lt3]
      rcases Nat.eq_zero_or_pos hhi with h | h
      · exact Or.inr ⟨h.symm, Or.inl (by norm_num)⟩
      · exact Or.inl h
    · rw [phi_S hSl, hphii]
      have := hcyi hcy
      simp only [List.headD_cons]
      omega
  have hcore_l : C.st j (C.ch f j) l = 3 ∨ C.st j (C.ch f j) l = 4 := by omega
  rcases edge_core hei hcore_i hcore_l with ⟨h4i, h4l, hv, hg1⟩ | ⟨h4i, hg0, hlv⟩ | hcmp | hcmp
  · -- a step inside one child group: the child decides
    have hg : C.gk j (C.ch f j) (C.v1 j (C.ch f j) i) ≠ 0 := by omega
    obtain ⟨hb1, hb2, hszi, hgidi⟩ := group_X (cell_G hci h4i) hg
    have hg' : C.gk j (C.ch f j) (C.v1 j (C.ch f j) l) ≠ 0 := by rw [← hv]; exact hg
    have hgl := group_X (cell_G hcl h4l) hg'
    rw [← hv] at hgl
    obtain ⟨-, -, hszl, hgidl⟩ := hgl
    have hsucc := (succ_iff (rows hnodes hb2) hszi hszl).2
      (by rw [hgidi, hgidl]; exact (succ_iff (rows hnodes hj) hi hl).1 ⟨hl1, hl2⟩)
    obtain ⟨g1, g2, g3⟩ := ih _ (by omega) _ rfl hb2 _ _ hszi hszl (by rw [hgidi]; exact hai)
      (by rw [hgidl]; exact hal) hsucc.1 hsucc.2
    have hpi := phi_X h4i hg ⟨hb1, hb2⟩
    have hpl := phi_X h4l hg' (by rw [← hv]; exact ⟨hb1, hb2⟩)
    rw [← hv] at hpl
    have hrun_of : C.run f (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) (C.v2 j (C.ch f j) i)
        (C.v2 j (C.ch f j) l) → C.run f j i l := fun h => by
      rw [run_iff]
      exact ⟨hl, h4i, h4l, hv.symm, by rw [if_neg hg, dif_pos ⟨hb1, hb2⟩]; exact h⟩
    have hcyc_of : C.cyc f j i →
        C.cyc f (C.gr j (C.ch f j) (C.v1 j (C.ch f j) i)) (C.v2 j (C.ch f j) i) := fun h => by
      rw [cyc_iff, if_neg hg, dif_pos ⟨hb1, hb2⟩] at h
      exact h.2
    unfold EdgeGood
    rw [hpi, hpl]
    refine ⟨?_, fun he => hrun_of (g2 ?_), fun hcy hnr => ?_⟩
    · rcases lt_or_eq_of_le g1 with hlt | heq
      · have hh := head_mono g1
        refine le_of_lt ((lt3).2 ?_)
        rcases Nat.lt_or_ge _ _ with h | h
        · exact Or.inl (Nat.add_lt_add_left h _)
        · exact Or.inr ⟨by omega, Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩⟩
      · rw [heq]
    · simp only [List.cons.injEq] at he
      exact he.2.2.2
    · simp only [List.headD_cons]
      have := g3 (hcyc_of hcy) (fun h => hnr (hrun_of h))
      omega
  · -- a cycle step: equal potentials, and it is a run step
    obtain ⟨-, -, hst, hv1, -⟩ := group_Y (cell_G hci h4i) hg0
    rw [← hlv] at hst hv1
    have hpl := phi_Y hst (by rw [hv1]; exact hg0)
    rw [hv1] at hpl
    have hrun : C.run f j i l := by
      rw [run_iff]
      exact ⟨hl, h4i, hst, hv1, by rw [if_pos hg0]; exact hlv⟩
    refine ⟨by rw [hpl, phi_Y h4i hg0], fun _ => hrun, fun _ h => absurd hrun h⟩
  all_goals
    obtain ⟨hhl, rl, hphil, hlel, -, -, -, -⟩ := core_shape hf hnodes hj hl hcore_l
    refine good_of_lt ?_ (fun hcy => ?_)
  · rw [hphil, hphii, lt3]; exact Or.inl (by omega)
  · rw [hphil, hphii]; simp only [List.headD_cons]; omega
  · rw [hphil, hphii, lt3]
    rcases Nat.lt_or_ge hhl hhi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, Or.inr ⟨rfl, Or.inl hcmp.2⟩⟩
  · rw [hphil, hphii]; simp only [List.headD_cons]; have := hcyi hcy; omega

end sound

/-! ## The root -/

theorem root_facts (hroot : C.rootOK G = true) :
    0 < C.T ∧ C.size 0 = G.K ∧ ∀ u < G.K, C.gid 0 u = u := by
  simp only [rootOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hroot
  exact ⟨hroot.1.1.1, hroot.1.2, hroot.2⟩

/-- **Soundness at the root**: a path of kept cells along graph edges reads digits that split
into at most `V 0` runs of period `<= 30` and gaps of length `<= K`. -/
theorem segments {f : ℕ → ℕ} (hf : ∀ k < G.M, f k < 8) (hnodes : ∀ j < C.T, C.nodeOK G j = true)
    (hroot : C.rootOK G = true) {N E : ℕ} {s d g : ℕ → ℕ}
    (hvert : ∀ i, N ≤ i → i < E → s i < G.K ∧ alive G f (s i) ∧ d i = g (s i))
    (hstep : ∀ i, N ≤ i → i + 1 < E → G.A (s i) ≤ s (i + 1) ∧ s (i + 1) < G.B (s i)) :
    RunSegments d 30 G.K (C.V 0) N E := by
  obtain ⟨hT, hsz, hgid⟩ := root_facts hroot
  have hloc : ∀ i, N ≤ i → i < E → s i < C.size 0 := fun i h1 h2 => by
    rw [hsz]; exact (hvert i h1 h2).1
  have hedge : ∀ i, N ≤ i → i + 1 < E → C.EdgeGood f 0 (s i) (s (i + 1)) := by
    intro i h1 h2
    obtain ⟨hu, hau, -⟩ := hvert i h1 (by omega)
    obtain ⟨hv, hav, -⟩ := hvert (i + 1) (by omega) h2
    have hsucc := (succ_iff (rows hnodes hT) (hloc i h1 (by omega)) (hloc (i + 1) (by omega) h2)).2
      (by rw [hgid _ hu, hgid _ hv]; exact hstep i h1 h2)
    exact edges hf hnodes _ 0 rfl hT _ _ (hloc i h1 (by omega)) (hloc (i + 1) (by omega) h2)
      (by rw [hgid _ hu]; exact hau) (by rw [hgid _ hv]; exact hav) hsucc.1 hsucc.2
  exact segments_of_potential (Φ := C.phi f 0) (β := fun u => (C.phi f 0 u).headD 0)
    (run := C.run f 0) (cyc := C.cyc f 0) (per := C.per f 0)
    (fun i h1 h2 => (hvert i h1 h2).1) (fun i h1 h2 => (hvert i h1 h2).2.2)
    (fun i h1 h2 => (hedge i h1 h2).1) (fun i h1 h2 => (hedge i h1 h2).2.1)
    (fun _ _ h => head_mono h) (fun u v h => run_props _ 0 rfl u v h)
    (fun i h1 h2 hc hnr => (hedge i h1 h2).2.2 hc hnr)
    (fun i h1 h2 hc => (bounds hf hnodes _ 0 rfl hT _ (hloc i h1 h2)).2 hc)
    (fun i h1 h2 hc => returns hf hnodes _ 0 rfl hT _ (hloc i h1 h2) hc)
    (C.V 0) N le_rfl (fun h => (bounds hf hnodes _ 0 rfl hT _ (hloc N le_rfl h)).1)

end Cert

/-- Enlarging the period cap, the gap cap and the run allowance. -/
theorem RunSegments.mono {d : ℕ → ℕ} {P P' K K' : ℕ} (hP : P ≤ P') (hK : K ≤ K') :
    ∀ {r r' a b : ℕ}, r ≤ r' → RunSegments d P K r a b → RunSegments d P' K' r' a b := by
  intro r r' a b hr h
  induction h generalizing r' with
  | short hb => exact .short (by omega)
  | run gap hp hpP hper _ ih =>
    obtain ⟨r'', rfl⟩ : ∃ r'', r' = r'' + 1 := ⟨r' - 1, by omega⟩
    exact .run (by omega) hp (by omega) hper (ih (by omega))

/-- **The checked certificate in the `Paths` shape** (omissions `Fin M -> Fin 8`,
vertexwise legality, graph steps on internal edges; `RunSegments` is
`FewCycleWindow.Segments` constructor for constructor). -/
theorem paths (hnodes : ∀ j < C.T, C.nodeOK G j = true) (hroot : C.rootOK G = true)
    {P K r : ℕ} (hP : 30 ≤ P) (hK : G.K ≤ K) (hV : C.V 0 ≤ r) :
    ∀ (f : Fin G.M → Fin 8) (s g : ℕ → ℕ) (N E : ℕ), N < E →
      (∀ i, N ≤ i → i < E → s i < G.K ∧ ∀ k : Fin G.M, G.lab k.val (s i) ≠ (f k).val) →
      (∀ i, N ≤ i → i + 1 < E → G.A (s i) ≤ s (i + 1) ∧ s (i + 1) < G.B (s i)) →
      RunSegments (fun i => g (s i)) P K r N E := by
  intro f s g N E _ hvert hstep
  let f' : ℕ → ℕ := fun k => if h : k < G.M then (f ⟨k, h⟩).val else 0
  have hf : ∀ k < G.M, f' k < 8 := fun k hk => by simp [f', hk]
  refine RunSegments.mono hP hK hV (Cert.segments hf hnodes hroot (g := g) ?_ hstep)
  intro i h1 h2
  refine ⟨(hvert i h1 h2).1, fun k hk => ?_, rfl⟩
  have := (hvert i h1 h2).2 ⟨k, hk⟩
  simpa [f', hk] using this

end NormalNumbers.SqrtTwoRoutes.RunBudgetCert
