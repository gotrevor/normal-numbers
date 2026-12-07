/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlockCert3

/-!
# Periodic-piece extraction from the 840-cell certificate (3-bit block)

Read `WindowedBlockCert3.lean`; this is `WindowedBlockPath.lean` with 840 cells, 16 keys, `T ≤ 16`, periods `≤ 4`.  For a cell sequence `s` (values `< 840`, each step `2s` or
`2s + 1` mod `840`) that stays alive under one profile on `[N, N + L)`, `pieces` gives two ordered
intervals `[a₁, b₁) ≤ [a₂, b₂)` inside the window.  They miss at most `7` positions, and on each
the cell sequence has period `pᵢ ∈ [1, 3]`.  The proof is an induction that peels one position.
Its invariant: at most `kb(s N)` pieces, uncovered length at most `tb(s N)`, each piece follows
`nxt`, and a piece starts at `N` when the first cell is cyclic.
-/

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlockCert3

theorem facts {key j : ℕ} (hk : key < 16) (hj : j < 840) :
    vertOK key j = true ∧ edgeOK key j (2 * j % 840) = true ∧
      edgeOK key j ((2 * j + 1) % 840) = true := by
  have h := cert_ok
  unfold allOK at h
  rw [List.all_eq_true] at h
  have h2 := h key (List.mem_range.mpr hk)
  rw [List.all_eq_true] at h2
  have h3 := h2 j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at h3
  exact ⟨h3.1.1, h3.1.2, h3.2⟩

theorem edge {key j j' : ℕ} (hk : key < 16) (hj : j < 840)
    (hs : j' = 2 * j % 840 ∨ j' = (2 * j + 1) % 840) (ha : alive key j = true)
    (ha' : alive key j' = true) :
    (cyc key j = true ∧ j' = nxt key j ∧ kb key j' = kb key j ∧ tb key j' = tb key j) ∨
    (kb key j' + (if cyc key j then 1 else 0) ≤ kb key j ∧
      tb key j' + (if cyc key j then 0 else 1) ≤ tb key j) := by
  have hE : edgeOK key j j' = true := by
    obtain ⟨-, h1, h2⟩ := facts hk hj
    rcases hs with rfl | rfl <;> assumption
  unfold edgeOK at hE
  rw [ha, ha'] at hE
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hE
  by_cases hc : cls key j' = cls key j
  · rw [if_pos hc] at hE
    left
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    exact ⟨hE.1.1.1, hE.1.1.2, hE.1.2, hE.2⟩
  · rw [if_neg hc] at hE
    right
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hE
    exact ⟨hE.1.2, hE.2⟩

theorem vert {key j : ℕ} (hk : key < 16) (hj : j < 840) (ha : alive key j = true) :
    kb key j ≤ 2 ∧ tb key j ≤ 16 ∧
    (cyc key j = true → 1 ≤ kb key j ∧ cyc key (nxt key j) = true ∧
       (nxt key)^[per key j] j = j ∧ per key (nxt key j) = per key j) ∧
    (cyc key j = false → 1 ≤ tb key j) := by
  have hV := (facts hk hj).1
  unfold vertOK at hV
  rw [ha] at hV
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hV
  obtain ⟨⟨h1, h2⟩, h3⟩ := hV
  refine ⟨h1, h2, fun hc => ?_, fun hc => ?_⟩
  · rw [hc] at h3
    simp only [if_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at h3
    exact ⟨h3.1.1.1.1, h3.1.1.1.2, h3.1.2, h3.2⟩
  · rw [hc] at h3
    simpa using h3

theorem per_bounds (key j : ℕ) : 1 ≤ per key j ∧ per key j ≤ 4 := by
  unfold per; split_ifs <;> omega

/-- `s` follows `nxt` on `[a, b)`. -/
def Chain (key : ℕ) (s : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i + 1 < b → s (i + 1) = nxt key (s i)

/-- Hypotheses on the cell sequence. -/
structure Hyp (key : ℕ) (s : ℕ → ℕ) : Prop where
  key_lt : key < 16
  lt : ∀ n, s n < 840
  step : ∀ n, s (n + 1) = 2 * s n % 840 ∨ s (n + 1) = (2 * s n + 1) % 840

/-- The induction invariant. -/
def Inv (key : ℕ) (s : ℕ → ℕ) (N L a1 b1 a2 b2 : ℕ) : Prop :=
  N ≤ a1 ∧ a1 ≤ b1 ∧ b1 ≤ a2 ∧ a2 ≤ b2 ∧ b2 ≤ N + L ∧
  L ≤ (b1 - a1) + (b2 - a2) + tb key (s N) ∧
  (kb key (s N) = 0 → a1 = b1) ∧ (kb key (s N) ≤ 1 → a2 = b2) ∧
  (cyc key (s N) = true → 1 ≤ L → a1 = N ∧ N < b1) ∧
  Chain key s a1 b1 ∧ Chain key s a2 b2 ∧
  (a1 < b1 → cyc key (s a1) = true) ∧ (a2 < b2 → cyc key (s a2) = true)

theorem extract {key : ℕ} {s : ℕ → ℕ} (H : Hyp key s) : ∀ L N : ℕ,
    (∀ n, N ≤ n → n < N + L → alive key (s n) = true) →
    ∃ a1 b1 a2 b2, Inv key s N L a1 b1 a2 b2 := by
  intro L
  induction L with
  | zero =>
    intro N _
    refine ⟨N, N, N, N, ?_⟩
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, by omega, by omega, fun _ => rfl, fun _ => rfl,
      fun _ h => by omega, fun i h1 h2 => by omega, fun i h1 h2 => by omega,
      fun h => by omega, fun h => by omega⟩
  | succ L ih =>
    intro N hal
    have haN := hal N le_rfl (by omega)
    obtain ⟨hk2, ht7, hcy, htr⟩ := vert H.key_lt (H.lt N) haN
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · -- a window of length one
      cases hc : cyc key (s N)
      · have := htr hc
        refine ⟨N + 1, N + 1, N + 1, N + 1, by omega, le_rfl, le_rfl, le_rfl, by omega,
          by omega, fun _ => rfl, fun _ => rfl, fun h => by simp [hc] at h,
          fun i h1 h2 => by omega, fun i h1 h2 => by omega, fun h => by omega, fun h => by omega⟩
      · have := (hcy hc).1
        refine ⟨N, N + 1, N + 1, N + 1, le_rfl, by omega, le_rfl, le_rfl, by omega,
          by omega, fun h => by omega, fun _ => rfl, fun _ _ => ⟨rfl, by omega⟩,
          fun i h1 h2 => by omega, fun i h1 h2 => by omega, fun _ => hc, fun h => by omega⟩
    · obtain ⟨a1, b1, a2, b2, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13⟩ :=
        ih (N + 1) (fun n h1 h2 => hal n (by omega) (by omega))
      have haN1 := hal (N + 1) (by omega) (by omega)
      rcases edge H.key_lt (H.lt N) (H.step N) haN haN1 with
        ⟨hc, hnx, hkb, htb⟩ | ⟨hkb, htb⟩
      · -- same cyclic class: extend the first piece to start at `N`
        obtain ⟨hk1, hcn, -, -⟩ := hcy hc
        have hc1 : cyc key (s (N + 1)) = true := by rw [hnx]; exact hcn
        obtain ⟨rfl, hb1⟩ := i9 hc1 hL
        refine ⟨N, b1, a2, b2, le_rfl, by omega, i3, i4, by omega, ?_, fun h => by omega,
          fun h => i8 (by omega), fun _ _ => ⟨rfl, by omega⟩, ?_, i11, fun _ => hc, i13⟩
        · rw [htb] at i6; omega
        · intro i h1 h2
          rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · exact hnx
          · exact i10 i h1 h2
      · cases hc : cyc key (s N)
        · -- a transient position: it is uncovered
          simp only [hc, Bool.false_eq_true, if_false] at hkb htb
          refine ⟨a1, b1, a2, b2, by omega, i2, i3, i4, by omega, by omega,
            fun h => i7 (by omega), fun h => i8 (by omega), fun h => by simp [hc] at h, i10, i11,
            i12, i13⟩
        · -- leaving a cyclic class: `[N, N + 1)` becomes the first piece
          simp only [hc, if_true] at hkb htb
          have hb : a2 = b2 := i8 (by omega)
          refine ⟨N, N + 1, a1, b1, le_rfl, by omega, i1, i2, by omega, by omega,
            fun h => by omega, fun h => i7 (by omega), fun _ _ => ⟨rfl, by omega⟩,
            fun i h1 h2 => by omega, i10, fun _ => hc, i12⟩

/-- Inside a chain that starts cyclic, the period is constant and `nxt^[per]` returns. -/
theorem chain_periodic {key : ℕ} {s : ℕ → ℕ} (H : Hyp key s) {a b : ℕ}
    (hal : ∀ n, a ≤ n → n < b → alive key (s n) = true) (hch : Chain key s a b)
    (hcy : a < b → cyc key (s a) = true) :
    ∀ i, a ≤ i → i + per key (s a) < b → s (i + per key (s a)) = s i := by
  have inv : ∀ i, a ≤ i → i < b → cyc key (s i) = true ∧ per key (s i) = per key (s a) := by
    intro i hi hib
    induction i, hi using Nat.le_induction with
    | base => exact ⟨hcy hib, rfl⟩
    | succ i hai ih =>
      obtain ⟨hc, hp⟩ := ih (by omega)
      obtain ⟨-, -, hv, -⟩ := vert H.key_lt (H.lt i) (hal i hai (by omega))
      obtain ⟨-, hcn, -, hpn⟩ := hv hc
      rw [hch i hai hib]
      exact ⟨hcn, hpn.trans hp⟩
  have iter : ∀ i, a ≤ i → ∀ k, i + k < b → s (i + k) = (nxt key)^[k] (s i) := by
    intro i hi k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ← ih (by omega), ← add_assoc]
      exact hch (i + k) (by omega) hk
  intro i hi hip
  have hib : i < b := by have := (per_bounds key (s a)).1; omega
  obtain ⟨hc, hp⟩ := inv i hi hib
  obtain ⟨-, -, hv, -⟩ := vert H.key_lt (H.lt i) (hal i hi hib)
  obtain ⟨-, -, hret, -⟩ := hv hc
  rw [iter i hi _ hip, ← hp]
  exact hret

/-- **Periodic-piece extraction.** -/
theorem pieces {key : ℕ} {s : ℕ → ℕ} (H : Hyp key s) {N L : ℕ}
    (hal : ∀ n, N ≤ n → n < N + L → alive key (s n) = true) :
    ∃ a1 b1 a2 b2 p1 p2 : ℕ, N ≤ a1 ∧ a1 ≤ b1 ∧ b1 ≤ a2 ∧ a2 ≤ b2 ∧ b2 ≤ N + L ∧
      L ≤ (b1 - a1) + (b2 - a2) + 16 ∧ 1 ≤ p1 ∧ p1 ≤ 4 ∧ 1 ≤ p2 ∧ p2 ≤ 4 ∧
      (∀ i, a1 ≤ i → i + p1 < b1 → s (i + p1) = s i) ∧
      (∀ i, a2 ≤ i → i + p2 < b2 → s (i + p2) = s i) := by
  obtain ⟨a1, b1, a2, b2, i1, i2, i3, i4, i5, i6, -, -, -, i10, i11, i12, i13⟩ :=
    extract H L N hal
  have ht : L ≤ (b1 - a1) + (b2 - a2) + 16 := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · omega
    · have := (vert H.key_lt (H.lt N) (hal N le_rfl (by omega))).2.1
      omega
  refine ⟨a1, b1, a2, b2, per key (s a1), per key (s a2), i1, i2, i3, i4, i5, ht,
    (per_bounds _ _).1, (per_bounds _ _).2, (per_bounds _ _).1, (per_bounds _ _).2,
    chain_periodic H (fun n h1 h2 => hal n (by omega) (by omega)) i10 i12,
    chain_periodic H (fun n h1 h2 => hal n (by omega) (by omega)) i11 i13⟩

end NormalNumbers.SqrtTwoRoutes.WindowedBlockCert3
