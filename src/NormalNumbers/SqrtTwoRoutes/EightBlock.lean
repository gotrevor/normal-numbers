/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EightBlockData
import NormalNumbers.SqrtTwoRoutes.EightCeiling

/-!
# All eight triples in one `12`-bit block, with the same odd ceiling `101`

A same-window strengthening of `EightCeiling.ceiling_eight`.

* `eight_block_101`: every irrational `x` has **one** odd `m ≤ 101` such that, arbitrarily late,
  a single `12`-bit block of `m x` (digits `n` to `n + 11`) contains all eight binary triples: each
  triple starts at an offset in `[n, n + 10)`.
* `fixed_block_101`: moreover one fixed `12`-bit word `V` containing all eight triples recurs as
  the window of `m x` arbitrarily late (pigeonhole over the `4096` windows).
* `ceiling_block`: the cap `101` is still sharp, since a block version at `99` would give the
  plain all-eight version at `99`, which `EightFloor.not_eight_forced_99` refutes.

The proof is `EightCeiling.eight_forced_101` with a stronger mask: a `13`-bit word is good when its
first `12` bits already contain all eight triples (`block12`).  Same grid `Q = 2^18`, same checker,
new data `EightBlockData` (`28176` kept cells, matching the width-`12` screen).

**Weight.**  An exact finite-menu constant for every irrational number, with a bounded window.  It
says nothing about how often such a block occurs in `√2`; that needs a separate waiting-time
estimate.
-/

namespace NormalNumbers.SqrtTwoRoutes.EightBlock

open NormalNumbers TwoFrequency PowThreeBridge EightChecker EightBlockData EightBridge Filter

/-- The first `12` bits of the `13`-bit word `j` contain all eight triples. -/
def block12 (j : ℕ) : Bool :=
  (List.range 8).all fun c => (List.range 10).any fun p => (j >>> (p + 1)) % 8 == c

/-- Every chunk passes. -/
theorem all_chunks : ∀ c < 256, chunkOK (2 ^ 18) 13 G 101 Wd wW Rd wR c = true := by
  intro c hc
  have key : ∀ b < 16, (List.range 16).all
      (fun k => chunkOK (2 ^ 18) 13 G 101 Wd wW Rd wR (16 * b + k)) = true := by
    intro b hb
    interval_cases b
    exacts [ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15]
  have h := key (c / 16) (by omega)
  rw [List.all_eq_true] at h
  have := h (c % 16) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod] at this

/-- Every cell passes. -/
theorem all_cells : ∀ i < 2 ^ 18, cellOK (2 ^ 18) 13 G 101 Wd wW Rd wR i = true :=
  EightCert.cellOK_of_chunks (nc := 256) (by norm_num) all_chunks

/-- The mask below `2^13`, checked word by word. -/
theorem G_spec_lt : (List.range 8192).all (fun j => !G.testBit j || block12 j) = true := by
  decide +kernel

/-- `G` has no set bits at positions `≥ 8192`. -/
theorem G_hi : G >>> 8192 = 0 := by decide +kernel

/-- **Every good word has all eight triples in its first `12` bits.** -/
theorem G_spec (j : ℕ) (h : G.testBit j = true) : block12 j = true := by
  by_cases hj : j < 8192
  · have := List.all_eq_true.1 G_spec_lt j (List.mem_range.2 hj)
    simpa [h] using this
  · exfalso
    have : G.testBit j = false := by
      obtain ⟨k, rfl⟩ : ∃ k, j = 8192 + k := ⟨j - 8192, by omega⟩
      rw [← Nat.testBit_shiftRight, G_hi, Nat.zero_testBit]
    rw [this] at h
    exact Bool.noConfusion h

/-- A three-digit word is the word of its code. -/
theorem word_eq_code {T : List ℕ} (hT : T.length = 3) (hd : ∀ d ∈ T, d < 2) :
    ∃ c < 8, T = [c / 4 % 2, c / 2 % 2, c % 2] := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩ := T <;> simp at hT
  have ha : a < 2 := hd a (by simp)
  have hb : b < 2 := hd b (by simp)
  have hc : d < 2 := hd d (by simp)
  refine ⟨4 * a + 2 * b + d, by omega, ?_⟩
  simp only [List.cons.injEq, and_true]
  omega

/-- **A `block12` window has all eight triples starting in `[n, n + 10)`.** -/
theorem block_of_window {y : ℝ} {n : ℕ}
    (h : block12 ⌊(2 : ℝ) ^ 13 * orb y n⌋.toNat = true) :
    ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) → ∃ k < 10, OccursAt 2 y T (n + k) := by
  intro T hT hd
  obtain ⟨c, hc, rfl⟩ := word_eq_code hT hd
  unfold block12 at h
  rw [List.all_eq_true] at h
  obtain ⟨p, hp, hpc⟩ := List.any_eq_true.mp (h c (List.mem_range.2 hc))
  rw [List.mem_range] at hp
  have := occurs_of_window (y := y) (n := n) (w := 13) (p := p + 1) (by omega) hc
    (beq_iff_eq.mp hpc)
  exact ⟨13 - 3 - (p + 1), by omega, this⟩

/-- The top `12` bits of the `13`-bit window are the `12`-bit window. -/
theorem window_shift (y : ℝ) (n : ℕ) :
    ⌊(2 : ℝ) ^ 13 * orb y n⌋.toNat >>> 1 = ⌊(2 : ℝ) ^ 12 * orb y n⌋.toNat := by
  have e := floor_pow_split y n 12 1
  obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le (floor_pow_nonneg y n 12)
  obtain ⟨R, hR⟩ := Int.eq_ofNat_of_zero_le (floor_pow_nonneg y (n + 12) 1)
  have hR2 : R < 2 := by
    have := floor_pow_lt y (n + 12) 1
    rw [hR] at this
    exact_mod_cast this
  rw [hA, hR] at e
  rw [show ⌊(2 : ℝ) ^ 13 * orb y n⌋ = ((2 * A + R : ℕ) : ℤ) by rw [e]; push_cast; ring, hA,
    Int.toNat_natCast, Int.toNat_natCast, Nat.shiftRight_one]
  omega

/-- The shared removed-cell core: one odd `m ≤ 101` whose good windows recur. -/
theorem good_recurs (x : ℝ) (hx : Irrational x) :
    ∃ m : ℕ, Odd m ∧ m ≤ 101 ∧ ∀ N, ∃ n ≥ N,
      block12 ⌊(2 : ℝ) ^ 13 * orb ((m : ℝ) * x) n⌋.toNat = true := by
  classical
  have hQ : (0 : ℕ) < 2 ^ 18 := by norm_num
  set c : ℕ → ℕ := fun n => cellQ (2 ^ 18) x n
  have hlate := EightCert.cover_sound all_cells c (fun n => cellQ_lt hQ x n)
    (fun n => cellQ_step hQ x n)
  have hrem : ∀ N, ∃ n ≥ N, getC Wd wW (c n) ≠ 0 := by
    rcases hlate with h | ⟨a, p, hp, hper⟩
    · exact h
    · exact absurd hx (not_irrational_of_cell_periodic (by norm_num) hp hper)
  have hpig : ∃ m ∈ Finset.range 102, ∃ᶠ n in atTop, getC Wd wW (c n) ≠ 0 ∧
      getC Wd wW (c n) = m := by
    by_contra hno
    push Not at hno
    have hev : ∀ᶠ n in atTop, ∀ m ∈ Finset.range 102,
        ¬ (getC Wd wW (c n) ≠ 0 ∧ getC Wd wW (c n) = m) :=
      (eventually_all_finset _).2 fun m hm =>
        (hno m hm).mono fun _ h hc => h hc.1 hc.2
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨n, hn, hne⟩ := hrem N
    have hsp := EightCert.removed_spec (all_cells (c n) (cellQ_lt hQ x n)) hne
    exact hN n hn _ (Finset.mem_range.2 (by omega)) ⟨hne, rfl⟩
  obtain ⟨m, -, hfreq⟩ := hpig
  obtain ⟨n₀, -, hne₀, hm₀⟩ := (frequently_atTop.1 hfreq) 0
  obtain ⟨hodd, hcap, -⟩ := EightCert.removed_spec (all_cells (c n₀) (cellQ_lt hQ x n₀)) hne₀
  rw [hm₀] at hodd hcap
  refine ⟨m, Nat.odd_iff.2 hodd, hcap, fun N => ?_⟩
  obtain ⟨n, hn, hne, hmn⟩ := (frequently_atTop.1 hfreq) N
  obtain ⟨-, -, hcov⟩ := EightCert.removed_spec (all_cells (c n) (cellQ_lt hQ x n)) hne
  rw [hmn] at hcov
  exact ⟨n, hn, G_spec _ (good_window hx hQ (by omega) hcov rfl)⟩

/-- **All eight triples in one `12`-bit block**: every irrational `x` has one odd `m ≤ 101` such
that, arbitrarily late, every binary triple starts in `m x` at an offset in `[n, n + 10)`. -/
theorem eight_block_101 (x : ℝ) (hx : Irrational x) :
    ∃ m : ℕ, Odd m ∧ m ≤ 101 ∧ ∀ N, ∃ n ≥ N, ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
      ∃ k < 10, OccursAt 2 ((m : ℝ) * x) T (n + k) := by
  obtain ⟨m, hodd, hcap, h⟩ := good_recurs x hx
  refine ⟨m, hodd, hcap, fun N => ?_⟩
  obtain ⟨n, hn, hb⟩ := h N
  exact ⟨n, hn, block_of_window hb⟩

/-- `V` is a `12`-bit word whose bits contain all eight triples. -/
def allEight12 (V : ℕ) : Bool :=
  (List.range 8).all fun c => (List.range 10).any fun p => (V >>> p) % 8 == c

/-- Known answers: the de Bruijn word `0001011100` padded to `000101110000` passes, `0` fails. -/
theorem allEight12_teeth : allEight12 0b000101110000 = true ∧ allEight12 0 = false := by
  decide

/-- **One fixed `12`-bit word recurs**: every irrational `x` has one odd `m ≤ 101` and one word
`V < 2^12` containing all eight triples with `⌊2^12 frac(2^n m x)⌋ = V` arbitrarily late. -/
theorem fixed_block_101 (x : ℝ) (hx : Irrational x) :
    ∃ m : ℕ, Odd m ∧ m ≤ 101 ∧ ∃ V < 2 ^ 12, allEight12 V = true ∧
      ∀ N, ∃ n ≥ N, ⌊(2 : ℝ) ^ 12 * orb ((m : ℝ) * x) n⌋.toNat = V := by
  classical
  obtain ⟨m, hodd, hcap, h⟩ := good_recurs x hx
  refine ⟨m, hodd, hcap, ?_⟩
  set y : ℝ := (m : ℝ) * x
  set f : ℕ → ℕ := fun n => ⌊(2 : ℝ) ^ 12 * orb y n⌋.toNat
  have hf : ∀ n, f n < 2 ^ 12 := fun n => by
    have h1 := floor_pow_lt y n 12
    have h0 := floor_pow_nonneg y n 12
    show ⌊(2 : ℝ) ^ 12 * orb y n⌋.toNat < 2 ^ 12
    omega
  have hgood : ∀ n, block12 ⌊(2 : ℝ) ^ 13 * orb y n⌋.toNat = true → allEight12 (f n) = true := by
    intro n hb
    show allEight12 (⌊(2 : ℝ) ^ 12 * orb y n⌋.toNat) = true
    rw [← window_shift]
    unfold block12 at hb
    unfold allEight12
    simpa only [← Nat.shiftRight_add, Nat.add_comm 1] using hb
  have hpig : ∃ V ∈ Finset.range (2 ^ 12), ∃ᶠ n in atTop,
      block12 ⌊(2 : ℝ) ^ 13 * orb y n⌋.toNat = true ∧ f n = V := by
    by_contra hno
    push Not at hno
    have hev : ∀ᶠ n in atTop, ∀ V ∈ Finset.range (2 ^ 12),
        ¬ (block12 ⌊(2 : ℝ) ^ 13 * orb y n⌋.toNat = true ∧ f n = V) :=
      (eventually_all_finset _).2 fun V hV =>
        (hno V hV).mono fun _ h hc => h hc.1 hc.2
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨n, hn, hb⟩ := h N
    exact hN n hn (f n) (Finset.mem_range.2 (hf n)) ⟨hb, rfl⟩
  obtain ⟨V, hV, hfreq⟩ := hpig
  obtain ⟨n₀, -, hb₀, hV₀⟩ := (frequently_atTop.1 hfreq) 0
  refine ⟨V, Finset.mem_range.1 hV, hV₀ ▸ hgood n₀ hb₀, fun N => ?_⟩
  obtain ⟨n, hn, -, hVn⟩ := (frequently_atTop.1 hfreq) N
  exact ⟨n, hn, hVn⟩

/-- **The block ceiling is exactly `101`**: the upper half here, and the lower half because a block
version at `99` would give the plain all-eight version at `99`. -/
theorem ceiling_block :
    (∀ x : ℝ, Irrational x → ∃ m : ℕ, Odd m ∧ m ≤ 101 ∧ ∀ N, ∃ n ≥ N, ∀ T : List ℕ,
      T.length = 3 → (∀ d ∈ T, d < 2) → ∃ k < 10, OccursAt 2 ((m : ℝ) * x) T (n + k)) ∧
    ¬ ∀ x : ℝ, Irrational x → ∃ m : ℕ, Odd m ∧ m ≤ 99 ∧ ∀ N, ∃ n ≥ N, ∀ T : List ℕ,
      T.length = 3 → (∀ d ∈ T, d < 2) → ∃ k < 10, OccursAt 2 ((m : ℝ) * x) T (n + k) := by
  refine ⟨eight_block_101, fun h => EightFloor.not_eight_forced_99 fun x hx => ?_⟩
  obtain ⟨m, hodd, hcap, hb⟩ := h x hx
  obtain ⟨n, -, hT⟩ := hb 0
  exact ⟨m, hodd, hcap, fun T hl hd => by
    obtain ⟨k, -, hk⟩ := hT T hl hd
    exact ⟨n + k, hk⟩⟩

/-- The instance `x = √2` (a corollary of the universal statement). -/
theorem sqrtTwo_block :
    ∃ m : ℕ, Odd m ∧ m ≤ 101 ∧ ∀ N, ∃ n ≥ N, ∀ T : List ℕ, T.length = 3 → (∀ d ∈ T, d < 2) →
      ∃ k < 10, OccursAt 2 ((m : ℝ) * Real.sqrt 2) T (n + k) :=
  eight_block_101 _ irrational_sqrt_two

end NormalNumbers.SqrtTwoRoutes.EightBlock
