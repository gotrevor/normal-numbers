/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistShift
import NormalNumbers.ConjecturePoolTwistQuestionE

/-!
# The history of a reset: the backward triangle of an integer

Companion to `docs/conjecture-pool/strips.md`, E7.4 (Question (e)).  A twist `c` that resets to an
integer `q` at row `k`, `c 2^k ≡ q (mod 3^height N)`, has three parts (`TwistShift`): the *history*
(rows `< k`), the strip (the zero zone) and the copy of the `q`-triangle.  The history does not
depend on `c`: in row `n < k` the residue is `q 2^(-(k-n))`, the **backward orbit** of `q`.

* `backSites q k r`: the backward triangle of `q` through `k` rows, the near sites `(n, j)`, `n ≤ k`,
  of the residues `w` with `w 2^(k+1-n) ≡ q (mod 3^j)`.  For `q = 1` the residue is the inverse of
  `2^(k+1-n)` modulo `3^j`.
* `nearSites_eq_backSites`: the history of a reset to `q` at row `k+1` is `backSites q k r`.
* `backSites_card_mono`: the backward triangle grows with `k`.
* `reset_card_ge`: the lower count `history + zero zone + copy ≤ near`, the three parts disjoint.
  With `TwistShift.nearSites_card_le_reset` the near count of an exact reset is
  `history + strip + copy` up to `(N+1-k)(M+r+2)`.
* `exists_twist_of_reset_step`: the nested-reset construction, for any one-step lemma.
* `exists_twist_of_back_atom_sharp`: **the backward amplification**.  If the backward triangle of an
  integer `q`, `3 ∤ q`, has near share `> β` at every scale along cutoffs, some unit twist has near
  share `> 1/(2 - β) - δ` at every scale along cutoffs.  The reset is cut at `T = (1 - β) k`: the
  history has share `β/(2-β)²` and the zero zone `2(1-β)/(2-β)²`.
* `BackwardShareLe β` (named Prop family) and `backwardShareLe_of_twistShareLe`:
  **`TwistShareLe α → BackwardShareLe (2 - 1/α)`**, the mirror of
  `TwistQuestionE.intTwistShareLe_of_twistShareLe`.  At `α = 1/2`: `HalfAtom → BackwardShareLe 0`
  (`backwardShareLe_zero_of_halfAtom`).
* `forwardControlsBackward_of_optimal`: `AmplificationOptimal` (Question (e) as stated in
  `TwistQuestionE`) implies `ForwardControlsBackward`: a bound `β` on the forward atoms of all
  integer twists bounds their backward atoms by `β`.  So Question (e) hides a second arithmetic
  input: the backward orbits `q 2^(-m) mod 3^j`, which no forward statement is known to control.

Nothing here bounds a backward share: `BackwardShareLe β` for any `β < 1` is open, as is its forward
counterpart.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistHistory

open TwistReset TwistZones TwistAmplify TwistAmplifySharp TwistShift TwistQuestionE Filter

/-! ### The backward triangle -/

/-- The backward triangle of `q` through `k` rows: the sites `(n, j)` of the triangle through row
`k` whose residue `w`, defined by `w 2^(k+1-n) ≡ q (mod 3^j)`, is within `3^(-r)` of `0` on the
circle.  It is the history of every twist that resets to `q` at row `k+1`
(`nearSites_eq_backSites`). -/
noncomputable def backSites (q k r : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 k Set.univ).filter fun p => ∃ w, w < 3^p.2 ∧ w * 2^(k+1-p.1) ≡ q [MOD 3^p.2] ∧
    (3^r * w < 3^p.2 ∨ 3^r * (3^p.2 - w) ≤ 3^p.2)

theorem mem_backSites_iff {q k r n j : ℕ} :
    (n, j) ∈ backSites q k r ↔ (1 ≤ n ∧ n ≤ k ∧ 1 ≤ j ∧ 3^j ≤ 2^n) ∧
      ∃ w, w < 3^j ∧ w * 2^(k+1-n) ≡ q [MOD 3^j] ∧ (3^r * w < 3^j ∨ 3^r * (3^j - w) ≤ 3^j) := by
  classical
  simp only [backSites, Finset.mem_filter]
  rw [mem_sites (by decide : 2 ≤ 3)]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, -⟩, h5⟩
    exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨⟨h1, h2, h3, h4, Set.mem_univ _⟩, h5⟩

theorem backSites_subset (q k r : ℕ) : backSites q k r ⊆ sites 2 3 k Set.univ := by
  classical
  intro p hp
  simp only [backSites, Finset.mem_filter] at hp
  exact hp.1

/-- The history of a reset: if `c 2^(k+1) ≡ q` to the depth of row `k`, the near sites of `c`
through row `k` are the backward triangle of `q`. -/
theorem nearSites_eq_backSites {c q k r : ℕ} (hc : c * 2^(k+1) ≡ q [MOD 3^height k]) :
    nearSites c k r = backSites q k r := by
  ext ⟨n, j⟩
  rw [mem_nearSites_iff, mem_backSites_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    have hj : j ≤ height k := (Nat.le_log_of_pow_le (by decide) h4).trans (hmono' h2)
    refine ⟨⟨h1, h2, h3, h4⟩, (c * 2^n) % 3^j, Nat.mod_lt _ (by positivity), ?_, h5⟩
    have e : c * 2^n * 2^(k+1-n) = c * 2^(k+1) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : n ≤ k+1)]
    have h6 : (c * 2^n) % 3^j * 2^(k+1-n) ≡ c * 2^n * 2^(k+1-n) [MOD 3^j] :=
      (Nat.mod_modEq _ _).mul_right _
    rw [e] at h6
    exact h6.trans (Nat.ModEq.of_dvd (pow_dvd_pow 3 hj) hc)
  · rintro ⟨⟨h1, h2, h3, h4⟩, w, hw, hmod, h5⟩
    have hj : j ≤ height k := (Nat.le_log_of_pow_le (by decide) h4).trans (hmono' h2)
    have e : c * 2^n * 2^(k+1-n) = c * 2^(k+1) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : n ≤ k+1)]
    have h6 : w * 2^(k+1-n) ≡ c * 2^n * 2^(k+1-n) [MOD 3^j] := by
      rw [e]
      exact hmod.trans (Nat.ModEq.of_dvd (pow_dvd_pow 3 hj) hc).symm
    have h7 : w ≡ c * 2^n [MOD 3^j] :=
      Nat.ModEq.cancel_right_of_coprime
        (Nat.Coprime.pow j (k+1-n) (by norm_num : Nat.Coprime 3 2)) h6
    have h8 : (c * 2^n) % 3^j = w := by
      have h9 : w % 3^j = (c * 2^n) % 3^j := h7
      rw [← h9, Nat.mod_eq_of_lt hw]
    rw [h8]
    exact ⟨⟨h1, h2, h3, h4⟩, h5⟩

/-- The backward triangle grows with the number of rows: the site `(n, j)` of the triangle through
`k` rows is the site `(n + (k' - k), j)` of the triangle through `k'` rows, with the same residue. -/
theorem backSites_card_mono (q r : ℕ) {k k' : ℕ} (h : k ≤ k') :
    (backSites q k r).card ≤ (backSites q k' r).card := by
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 + (k' - k), p.2))
  · rintro ⟨n, j⟩ hp
    rw [Finset.mem_coe, mem_backSites_iff] at hp
    obtain ⟨⟨h1, h2, h3, h4⟩, w, hw, hmod, h5⟩ := hp
    show (n + (k' - k), j) ∈ (backSites q k' r : Set (ℕ × ℕ))
    rw [Finset.mem_coe, mem_backSites_iff]
    have e : k' + 1 - (n + (k' - k)) = k + 1 - n := by omega
    rw [e]
    exact ⟨⟨by omega, by omega, h3,
      h4.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩, w, hw, hmod, h5⟩
  · rintro ⟨n, j⟩ _ ⟨n', j'⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨ha, hb⟩ := he
    exact Prod.ext (show n = n' by omega) hb

/-- A finer scale has fewer backward near sites. -/
theorem backSites_anti (q k : ℕ) {r r' : ℕ} (h : r ≤ r') : backSites q k r' ⊆ backSites q k r := by
  have hpw : 3^r ≤ 3^r' := Nat.pow_le_pow_right (by decide) h
  rintro ⟨n, j⟩ hp
  rw [mem_backSites_iff] at hp ⊢
  obtain ⟨hs, w, hw, hmod, h5⟩ := hp
  refine ⟨hs, w, hw, hmod, ?_⟩
  rcases h5 with h5 | h5
  · exact Or.inl (lt_of_le_of_lt (Nat.mul_le_mul_right _ hpw) h5)
  · exact Or.inr (le_trans (Nat.mul_le_mul_right _ hpw) h5)

/-! ### The lower count of an exact reset -/

/-- The zero zone of a reset to `q ≤ 3^M`: in row `k + t` the columns above
`M + height t + r` are near `0`. -/
theorem strip_mem {q c k T M r t i : ℕ} (hq : q ≤ 3^M) (hc : c * 2^k ≡ q [MOD 3^height (k+T)])
    (ht1 : 1 ≤ t) (htT : t ≤ T) (hi1 : 1 ≤ i) (hi : i ≤ height k - (M+r)) :
    (k+t, M + height t + r + i) ∈ nearSites c (k+T) r := by
  obtain ⟨j, hjdef⟩ : ∃ j, j = M + height t + r + i := ⟨_, rfl⟩
  rw [← hjdef]
  have hj : j ≤ height (k+t) := by
    have := hadd' k t
    omega
  have hkt : k+t ≤ k+T := by omega
  have hmod := (Nat.ModEq.of_dvd (pow_dvd_pow 3 (hj.trans (hmono' hkt))) hc).mul_right (2^t)
  have ht : q*2^t < 3^(M+(height t+1)) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ hq).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^t))
        (by positivity))
  have hsmall : q*2^t < 3^j := ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hres : c*2^(k+t) % 3^j = q*2^t := by
    have h1 : c*2^(k+t) = c*2^k*2^t := by rw [pow_add, mul_assoc]
    have h2 : c*2^k*2^t % 3^j = q*2^t % 3^j := hmod
    rw [h1, h2, Nat.mod_eq_of_lt hsmall]
  rw [mem_nearSites_iff, hres]
  refine ⟨⟨by omega, hkt, by omega, Nat.pow_le_of_le_log (by positivity) hj⟩, Or.inl ?_⟩
  calc 3^r * (q*2^t) < 3^r * 3^(M+(height t+1)) := Nat.mul_lt_mul_of_pos_left ht (by positivity)
    _ = 3^(r+(M+(height t+1))) := (pow_add ..).symm
    _ ≤ 3^j := Nat.pow_le_pow_right (by decide) (by omega)

/-- The copy of a reset: the near sites of the `q`-triangle, shifted down by `k` rows. -/
theorem copy_mem {q c k T r t j : ℕ} (hc : c * 2^k ≡ q [MOD 3^height (k+T)])
    (hp : (t, j) ∈ nearSites q T r) : (k+t, j) ∈ nearSites c (k+T) r := by
  rw [mem_nearSites_iff] at hp
  obtain ⟨⟨ht1, htT, hj1, hpow⟩, hnear⟩ := hp
  have hjt : j ≤ height t := Nat.le_log_of_pow_le (by decide) hpow
  have hjle : j ≤ height (k+T) := hjt.trans (hmono' (by omega))
  have hmod := (Nat.ModEq.of_dvd (pow_dvd_pow 3 hjle) hc).mul_right (2^t)
  have hres : c*2^(k+t) % 3^j = q*2^t % 3^j := by
    have h1 : c*2^(k+t) = c*2^k*2^t := by rw [pow_add, mul_assoc]
    rw [h1]
    exact hmod
  rw [mem_nearSites_iff, hres]
  exact ⟨⟨by omega, by omega, hj1,
    hpow.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩, hnear⟩

/-- **The lower count of an exact reset.**  A reset `c 2^k ≡ q` to an integer `q ≤ 3^M`, valid
through row `k + T`, carries three disjoint families of near sites: the history (rows `< k`), the
zero zone and the copy of the `q`-triangle.  The matching upper count is
`TwistShift.nearSites_card_le_reset`. -/
theorem reset_card_ge {q c k T M r : ℕ} (hq : q ≤ 3^M)
    (hc : c * 2^k ≡ q [MOD 3^height (k+T)]) :
    (nearSites c (k-1) r).card + T * (height k - (M+r)) + (nearSites q T r).card ≤
      (nearSites c (k+T) r).card := by
  classical
  let box := Finset.Icc 1 T ×ˢ Finset.Icc 1 (height k-(M+r))
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (k+p.1, M+height p.1+r+p.2)
  let g : ℕ × ℕ → ℕ × ℕ := fun p => (k+p.1, p.2)
  have hA : ∀ p ∈ nearSites c (k-1) r, p ∈ nearSites c (k+T) r ∧ p.1 < k := by
    rintro ⟨n, j⟩ hp
    rw [mem_nearSites_iff] at hp
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hp
    refine ⟨?_, show n < k by omega⟩
    rw [mem_nearSites_iff]
    exact ⟨⟨h1, by omega, h3, h4⟩, h5⟩
  have hf : ∀ p ∈ box, f p ∈ nearSites c (k+T) r := by
    rintro ⟨t, i⟩ hp
    change (t,i) ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 (height k-(M+r)) at hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    exact strip_mem hq hc hp.1.1 hp.1.2 hp.2.1 hp.2.2
  have hg : ∀ p ∈ nearSites q T r, g p ∈ nearSites c (k+T) r := by
    rintro ⟨t, j⟩ hp
    exact copy_mem hc hp
  have hfinj : Set.InjOn f box := by
    rintro ⟨t,i⟩ _ ⟨s,l⟩ _ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have : t = s := by omega
    subst this
    have : i = l := by omega
    subst this
    rfl
  have hginj : Set.InjOn g (nearSites q T r) := by
    rintro ⟨t,j⟩ _ ⟨s,l⟩ _ he
    simp only [g, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have : t = s := by omega
    subst this
    subst h2
    rfl
  -- in row `k + t` the zone sits above column `height t`, the copy at or below it
  have hdisj : Disjoint (box.image f) ((nearSites q T r).image g) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨⟨t,i⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨s,j⟩, hp', he⟩ := Finset.mem_image.mp hx'
    change (t,i) ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 (height k-(M+r)) at hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    rw [mem_nearSites_iff] at hp'
    obtain ⟨⟨-, -, -, hpow⟩, -⟩ := hp'
    have hjs : j ≤ height s := Nat.le_log_of_pow_le (by decide) hpow
    simp only [f, g, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have : s = t := by omega
    subst this
    omega
  -- the history lies in rows `< k`, the zone and the copy in rows `> k`
  have hdisjA : Disjoint (nearSites c (k-1) r) (box.image f ∪ (nearSites q T r).image g) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hlt := (hA x hx).2
    rcases Finset.mem_union.mp hx' with h | h
    · obtain ⟨⟨t,i⟩, -, rfl⟩ := Finset.mem_image.mp h
      have hlt' : k + t < k := hlt
      omega
    · obtain ⟨⟨t,j⟩, -, rfl⟩ := Finset.mem_image.mp h
      have hlt' : k + t < k := hlt
      omega
  have hcardB : (box.image f).card = T * (height k - (M+r)) := by
    rw [Finset.card_image_of_injOn hfinj]
    simp [box, Finset.card_product, Nat.card_Icc]
  calc (nearSites c (k-1) r).card + T * (height k - (M+r)) + (nearSites q T r).card
      = (nearSites c (k-1) r).card +
          ((box.image f).card + ((nearSites q T r).image g).card) := by
        rw [hcardB, Finset.card_image_of_injOn hginj, Nat.add_assoc]
    _ = (nearSites c (k-1) r ∪ (box.image f ∪ (nearSites q T r).image g)).card := by
        rw [Finset.card_union_of_disjoint hdisjA, Finset.card_union_of_disjoint hdisj]
    _ ≤ (nearSites c (k+T) r).card := by
        apply Finset.card_le_card
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact (hA x h).1
        · rcases Finset.mem_union.mp h with h | h
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
            exact hf p hp
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
            exact hg p hp

/-! ### Nested resets from a one-step lemma -/

private abbrev GoodR (q : ℕ) (s : ℕ × ℕ × ℕ) : Prop :=
  s.2.2 * 2^s.1 ≡ q [MOD 3^height (s.1 + s.2.1)]

private abbrev NextR (g : ℝ) (i : ℕ) (a b : ℕ × ℕ × ℕ) : Prop :=
  height (a.1 + a.2.1) < height (b.1 + b.2.1) ∧
  b.2.2 ≡ a.2.2 [MOD 3^height (a.1 + a.2.1)] ∧
  b.2.2 < 3^height (b.1 + b.2.1) ∧
  g * ((sites 2 3 (b.1 + b.2.1) Set.univ).card : ℝ) <
    ((nearSites b.2.2 (b.1 + b.2.1) (i+1)).card : ℝ)

/-- **Nested resets.**  Suppose every reset to `q` known modulo `3^B₀` can be refined, at every
scale `r`, to a deeper reset `c 2^k ≡ q (mod 3^height (k+T))` whose near share through row `k + T`
exceeds `g`.  Then one unit twist has near share `> g` at every scale along cutoffs.  (The
construction of `TwistAmplifySharp.exists_twist_of_nat_atom_shape`, for an arbitrary step.) -/
theorem exists_twist_of_reset_step {q : ℕ} (hq : ¬ 3 ∣ q) (g : ℝ)
    (hstep : ∀ r, 1 ≤ r → ∀ k₀ c₀ B₀ : ℕ, c₀ * 2^k₀ ≡ q [MOD 3^B₀] →
      ∃ k T c, B₀ < height (k+T) ∧ c ≡ c₀ [MOD 3^B₀] ∧ c * 2^k ≡ q [MOD 3^height (k+T)] ∧
        c < 3^height (k+T) ∧
        g * ((sites 2 3 (k+T) Set.univ).card : ℝ) < ((nearSites c (k+T) r).card : ℝ)) :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      g * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N r).card : ℝ) := by
  classical
  have hG0 : GoodR q (0, 0, 0) := by
    show 0 * 2^0 ≡ q [MOD 3^height (0 + 0)]
    simp [height, Nat.ModEq, Nat.mod_one]
  obtain ⟨f, hf⟩ := exists_seq' (GoodR q) (NextR g) (0, 0, 0) hG0 (by
    rintro i ⟨k₀, T₀, c₀⟩ hG
    obtain ⟨k, T, c, h1, h2, h3, h4, h5⟩ :=
      hstep (i+1) (by omega) k₀ c₀ (height (k₀ + T₀)) hG
    exact ⟨(k, T, c), h3, h1, h2, h4, h5⟩)
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = (f i).1 + (f i).2.1 :=
    ⟨fun i => (f i).1 + (f i).2.1, fun _ => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ i, K i = (f i).1 := ⟨fun i => (f i).1, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ i, c i = (f i).2.2 := ⟨fun i => (f i).2.2, fun _ => rfl⟩
  have hgood : ∀ i, c i * 2^(K i) ≡ q [MOD 3^height (N i)] := by
    intro i; rw [hc, hK, hN]; exact (hf i).1
  have hgrow : ∀ i, height (N i) < height (N (i+1)) := by
    intro i; rw [hN, hN]; exact (hf i).2.1
  have hnest1 : ∀ i, c (i+1) ≡ c i [MOD 3^height (N i)] := by
    intro i; rw [hc, hc, hN]; exact (hf i).2.2.1
  have hlt : ∀ i, c (i+1) < 3^height (N (i+1)) := by
    intro i; rw [hc, hN]; exact (hf i).2.2.2.1
  have hcount : ∀ i, g * ((sites 2 3 (N (i+1)) Set.univ).card : ℝ) <
      ((nearSites (c (i+1)) (N (i+1)) (i+1)).card : ℝ) := by
    intro i; rw [hc, hN]; exact (hf i).2.2.2.2
  have hBmono : Monotone fun i => height (N i) :=
    monotone_nat_of_le_succ fun i => (hgrow i).le
  have hBge : ∀ i, i ≤ height (N i) := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := hgrow i; omega
  have hnest : ∀ i j, i ≤ j → c j ≡ c i [MOD 3^height (N i)] := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ j hij ih =>
      exact (Nat.ModEq.of_dvd (pow_dvd_pow 3 (hBmono hij)) (hnest1 j)).trans ih
  have hval : ∀ i, 1 ≤ i →
      digitsVal (fun p => (⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
        (height (N i)) = c i := by
    intro i hi
    have h := digitsVal_eq_mod
      (fun p => (⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) (c i) (height (N i)) (by
        intro p hp
        show c (p+1) / 3^p % 3 = c i / 3^p % 3
        rcases le_total (p+1) i with hle | hle
        · exact (digit_congr' (hnest (p+1) i hle)
            (lt_of_lt_of_le (Nat.lt_succ_self p) (hBge (p+1)))).symm
        · exact digit_congr' (hnest i (p+1) hle) hp)
    rw [h]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact Nat.mod_eq_of_lt (hlt i')
  refine ⟨fun p => ⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · intro h0
    have hv0 : c (0+1) / 3^0 % 3 = 0 := congrArg Fin.val h0
    rw [pow_zero, Nat.div_one] at hv0
    have h3 : 3 ∣ c 1 := Nat.dvd_of_mod_eq_zero hv0
    have hB1 : 1 ≤ height (N 1) := hBge 1
    have hm : c 1 * 2^(K 1) ≡ q [MOD 3] :=
      Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) (hgood 1)
    exact hq ((hm.dvd_iff (dvd_refl 3)).mp (Dvd.dvd.mul_right h3 _))
  · intro r hr
    rw [frequently_atTop]
    intro a
    refine ⟨N (a + r + 1), ?_, ?_⟩
    · have h1 := hBge (a + r + 1)
      have h2 := height_le (N (a + r + 1))
      omega
    · rw [hval (a + r + 1) (by omega)]
      have h1 := hcount (a + r)
      have h2 := Finset.card_le_card
        (nearSites_anti (c (a + r + 1)) (N (a + r + 1)) (show r ≤ a + r + 1 by omega))
      exact lt_of_lt_of_le h1 (by exact_mod_cast h2)

/-! ### One backward reset step -/

/-- One reset step whose gain is the history.  The reset row `k` is taken just after a cutoff `K`
of the backward triangle of `q` (in `(K, K + P]`, in the residue class that nests), and the reset
is cut at `T ≈ (u/v) K`. -/
private theorem back_step_shape {q : ℕ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) {u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hfreq : ∀ r, 1 ≤ r → ∃ᶠ K in atTop,
      β * ((sites 2 3 K Set.univ).card : ℝ) < ((backSites q K r).card : ℝ))
    {r : ℕ} (hr : 1 ≤ r) (k₀ c₀ B₀ : ℕ) (h₀ : c₀ * 2^k₀ ≡ q [MOD 3^B₀]) :
    ∃ k T c, B₀ < height (k+T) ∧ c ≡ c₀ [MOD 3^B₀] ∧ c * 2^k ≡ q [MOD 3^height (k+T)] ∧
      c < 3^height (k+T) ∧
      ((2*(u:ℝ)*v + β*(v:ℝ)^2) / ((u:ℝ)+v)^2 - δ) * ((sites 2 3 (k+T) Set.univ).card : ℝ) <
        ((nearSites c (k+T) r).card : ℝ) := by
  -- the period of 2 modulo `3^B₀`
  obtain ⟨P, hPdef⟩ : ∃ P, P = Nat.totient (3^B₀) := ⟨_, rfl⟩
  have hP : 0 < P := by rw [hPdef]; exact Nat.totient_pos.mpr (by positivity)
  have h2P : 2^P ≡ 1 [MOD 3^B₀] := by
    rw [hPdef]; exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right B₀ (by norm_num))
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = u * (q + r) + P := ⟨_, rfl⟩
  have hur : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hvr : (1:ℝ) ≤ v := by exact_mod_cast hv
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 8 * (2*(u:ℝ)*v + β*(v:ℝ)^2) + 2*(v:ℝ)*C + β*v + β + 1 :=
    ⟨_, rfl⟩
  have hDpos : 0 < δ * ((u:ℝ)+v)^2 := by positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ,
      Λ = ⌈K₁ / (δ * ((u:ℝ)+v)^2)⌉₊ + (q + r + P) + k₀ + B₀ + 1 := ⟨_, rfl⟩
  have hΛK : ∀ y : ℝ, (Λ:ℝ) ≤ y → K₁ ≤ δ * ((u:ℝ)+v)^2 * y := by
    intro y hy
    have h1 : K₁ / (δ * ((u:ℝ)+v)^2) ≤ (⌈K₁ / (δ * ((u:ℝ)+v)^2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : ⌈K₁ / (δ * ((u:ℝ)+v)^2)⌉₊ ≤ Λ := by omega
    have h2 : (⌈K₁ / (δ * ((u:ℝ)+v)^2)⌉₊ : ℝ) ≤ Λ := by exact_mod_cast h2'
    have h3 : K₁ / (δ * ((u:ℝ)+v)^2) ≤ y := h1.trans (h2.trans hy)
    rw [div_le_iff₀ hDpos] at h3
    linarith
  -- a cutoff `K` of the backward triangle, far out
  obtain ⟨K, hK, hKnear⟩ := (frequently_atTop.mp (hfreq r hr)) (v * (2*Λ + 2))
  obtain ⟨L, hLdef⟩ : ∃ L, L = K / v := ⟨_, rfl⟩
  have hKL : v * L ≤ K := by rw [hLdef]; exact Nat.mul_div_le K v
  have hKL' : K < v * (L + 1) := by
    have h1 := Nat.div_add_mod K v
    have h2 : K % v < v := Nat.mod_lt _ (by omega)
    rw [← hLdef] at h1
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hL : 2*Λ + 2 ≤ L := by
    rw [hLdef]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm (2*Λ+2) v]; exact hK)
  have hLK : L ≤ K := le_trans (Nat.le_mul_of_pos_left L (by omega)) hKL
  have hhL : Λ ≤ height L := le_trans (by omega) (half_le_height L)
  -- the reset row `k ∈ (K, K + P]`, congruent to `k₀` modulo the period
  have hk₀ : k₀ ≤ K := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = (K + P - k₀) / P := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₀ + P * m := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (K + P - k₀) P
  have hmod' : (K + P - k₀) % P < P := Nat.mod_lt _ hP
  rw [← hm] at hdm
  have hk1 : K < k := by omega
  have hk2 : k ≤ K + P := by omega
  have h2k : 2^k ≡ 2^k₀ [MOD 3^B₀] := by
    have h := (h2P.pow m).mul_left (2^k₀)
    rw [one_pow, mul_one] at h
    rw [hk, pow_add, pow_mul]
    exact h
  -- the cut `T = u (L+1) - P`
  obtain ⟨T, hT⟩ : ∃ T, T = u * (L + 1) - P := ⟨_, rfl⟩
  have huL : u * (L + 1) = u * L + u := by ring
  have hPL : P ≤ L := by omega
  have hLuL : L ≤ u * L := Nat.le_mul_of_pos_left L (by omega)
  have hT1 : u * L - P ≤ T := by omega
  have hT2 : T + P ≤ u * L + u := by omega
  -- heights
  have hKv : v * height L ≤ height K := (mul_height_le v L).trans (hmono' hKL)
  have hkv : v * height L ≤ height k := hKv.trans (hmono' hk1.le)
  have hNk : k + T ≤ (u+v) * (L+1) := by
    have h1 : (u+v) * (L+1) = u * L + u + v * (L+1) := by ring
    omega
  have hNh : height (k+T) ≤ (u+v) * (height L + 2) := by
    have h2 := height_mul_le (u+v) (L+1)
    have h3 := height_succ_le L
    have h4 : height (k+T) ≤ height ((u+v) * (L+1)) := hmono' hNk
    have h5 : (u+v) * height (L+1) ≤ (u+v) * (height L + 1) := Nat.mul_le_mul_left _ h3
    rw [Nat.mul_add] at h5 ⊢
    omega
  have hB : B₀ < height (k+T) := by
    have h1 : height k ≤ height (k+T) := hmono' (by omega)
    have h2 : height L ≤ v * height L := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- the twist: `c ≡ q * 2^(-k)` modulo `3^height (k+T)`
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Nat.totient (3^height (k+T)) := ⟨_, rfl⟩
  have hφpos : 0 < φ := by rw [hφ]; exact Nat.totient_pos.mpr (by positivity)
  have h2φ : 2^φ ≡ 1 [MOD 3^height (k+T)] := by
    rw [hφ]; exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by norm_num))
  obtain ⟨c, hcdef⟩ : ∃ c, c = (q * (2^(φ-1))^k) % 3^height (k+T) := ⟨_, rfl⟩
  have hclt : c < 3^height (k+T) := by rw [hcdef]; exact Nat.mod_lt _ (by positivity)
  have hc : c * 2^k ≡ q [MOD 3^height (k+T)] := by
    have h1 : c ≡ q * (2^(φ-1))^k [MOD 3^height (k+T)] := by
      rw [hcdef]; exact Nat.mod_modEq _ _
    have h2 := h1.mul_right (2^k)
    have e : q * (2^(φ-1))^k * 2^k = q * (2^φ)^k := by
      rw [mul_assoc, ← mul_pow, ← pow_succ, Nat.sub_add_cancel hφpos]
    rw [e] at h2
    have h3 := (h2φ.pow k).mul_left q
    rw [one_pow, mul_one] at h3
    exact h2.trans h3
  have hcc : c ≡ c₀ [MOD 3^B₀] := by
    have h1 : c * 2^k ≡ q [MOD 3^B₀] := Nat.ModEq.of_dvd (pow_dvd_pow 3 hB.le) hc
    have h2 : c₀ * 2^k ≡ q [MOD 3^B₀] := (h2k.mul_left c₀).trans h₀
    exact Nat.ModEq.cancel_right_of_coprime
      (Nat.Coprime.pow B₀ k (by norm_num : Nat.Coprime 3 2)) (h1.trans h2.symm)
  -- the count: history, zero zone, copy
  have hq3 : q ≤ 3^q := (Nat.lt_pow_self (by decide : 1 < 3)).le
  have hamp := reset_card_ge (M := q) (r := r) hq3 hc
  have hhist : nearSites c (k-1) r = backSites q (k-1) r := by
    apply nearSites_eq_backSites
    have e : k - 1 + 1 = k := by omega
    rw [e]
    exact Nat.ModEq.of_dvd (pow_dvd_pow 3 (hmono' (by omega))) hc
  have hback : (backSites q K r).card ≤ (backSites q (k-1) r).card :=
    backSites_card_mono q r (by omega)
  have hS1 := le_two_mul_card_sites K
  have hS2 := two_mul_card_sites_le (k+T)
  -- the zone, in naturals
  have hqrL : q + r ≤ height L := by omega
  have hqrv : q + r ≤ v * height L := le_trans hqrL (Nat.le_mul_of_pos_left _ (by omega))
  have hPuL : P ≤ u * L := le_trans hPL hLuL
  have hZn : (u * L - P) * (v * height L - (q + r)) ≤ T * (height k - (q + r)) :=
    Nat.mul_le_mul hT1 (Nat.sub_le_sub_right hkv _)
  -- to the reals
  have hCr : (C:ℝ) = (u:ℝ) * ((q:ℝ) + r) + P := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hC
    push_cast at h
    linarith
  have hyx : (height L : ℝ) ≤ L := by exact_mod_cast height_le L
  have hZr : (v:ℝ) * L * ((u:ℝ) * height L - C) ≤ ((T * (height k - (q + r)) : ℕ) : ℝ) := by
    have e1 : ((u * L - P : ℕ) : ℝ) = (u:ℝ) * L - P := by
      rw [Nat.cast_sub hPuL, Nat.cast_mul]
    have e2 : ((v * height L - (q + r) : ℕ) : ℝ) = (v:ℝ) * height L - ((q:ℝ) + r) := by
      rw [Nat.cast_sub hqrv, Nat.cast_mul, Nat.cast_add]
    have h : ((u:ℝ) * L - P) * ((v:ℝ) * height L - ((q:ℝ) + r)) ≤
        ((T * (height k - (q + r)) : ℕ) : ℝ) := by
      rw [← e1, ← e2, ← Nat.cast_mul]
      exact Nat.cast_le.mpr hZn
    have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
    have hP0 : (0:ℝ) ≤ P := Nat.cast_nonneg _
    have hqr0 : (0:ℝ) ≤ (q:ℝ) + r := by positivity
    have t1 : 0 ≤ (u:ℝ) * L * ((q:ℝ) + r) * ((v:ℝ) - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hL0) hqr0) (by linarith)
    have t2 : 0 ≤ (v:ℝ) * P * ((L:ℝ) - height L) :=
      mul_nonneg (mul_nonneg (by linarith) hP0) (by linarith)
    have t3 : 0 ≤ (P:ℝ) * ((q:ℝ) + r) := mul_nonneg hP0 hqr0
    have hid : ((u:ℝ) * L - P) * ((v:ℝ) * height L - ((q:ℝ) + r)) -
        (v:ℝ) * L * ((u:ℝ) * height L - C) =
        (u:ℝ) * L * ((q:ℝ) + r) * ((v:ℝ) - 1) + (v:ℝ) * P * ((L:ℝ) - height L) +
          (P:ℝ) * ((q:ℝ) + r) := by
      rw [hCr]; ring
    linarith
  have hST : ((v:ℝ) * L + 1) * ((v:ℝ) * height L - 1) ≤
      2 * ((sites 2 3 K Set.univ).card : ℝ) := by
    have h : ((K:ℝ) + 1) * (height K : ℝ) ≤
        2 * ((sites 2 3 K Set.univ).card : ℝ) + ((K:ℝ) + 1) := by
      exact_mod_cast hS1
    have hK1 : (v:ℝ) * L ≤ K := by exact_mod_cast hKL
    have hK2 : (v:ℝ) * height L ≤ height K := by exact_mod_cast hKv
    have hy1 : (1:ℝ) ≤ (v:ℝ) * height L := by
      have : 1 ≤ v * height L := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      exact_mod_cast this
    have hprod : ((v:ℝ) * L + 1) * ((v:ℝ) * height L - 1) ≤
        ((K:ℝ) + 1) * ((height K : ℝ) - 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    linarith
  have hSN : 2 * ((sites 2 3 (k+T) Set.univ).card : ℝ) ≤
      (((u:ℝ)+v) * ((L:ℝ)+1) + 1) * (((u:ℝ)+v) * ((height L : ℝ) + 2)) := by
    have h1 : k + T + 1 ≤ (u+v) * (L+1) + 1 := by omega
    have h : 2 * (sites 2 3 (k+T) Set.univ).card ≤
        ((u+v) * (L+1) + 1) * ((u+v) * (height L + 2)) :=
      hS2.trans (Nat.mul_le_mul h1 hNh)
    exact_mod_cast h
  have hampr : ((backSites q (k-1) r).card : ℝ) + ((T * (height k - (q + r)) : ℕ) : ℝ) +
      ((nearSites q T r).card : ℝ) ≤ ((nearSites c (k+T) r).card : ℝ) := by
    rw [hhist] at hamp
    exact_mod_cast hamp
  have hbackr : ((backSites q K r).card : ℝ) ≤ ((backSites q (k-1) r).card : ℝ) := by
    exact_mod_cast hback
  have hcopy0 : (0:ℝ) ≤ ((nearSites q T r).card : ℝ) := Nat.cast_nonneg _
  have hy1 : (1:ℝ) ≤ height L := by exact_mod_cast (le_trans (by omega) hhL : 1 ≤ height L)
  have hCL : C ≤ u * height L := by
    have h1 : u * (q + r + P) ≤ u * height L := Nat.mul_le_mul_left u (by omega)
    have h2 : u * (q + r + P) = u * (q + r) + u * P := by ring
    have h3 : P ≤ u * P := Nat.le_mul_of_pos_left P (by omega)
    omega
  have hCy : (C:ℝ) ≤ u * height L := by exact_mod_cast hCL
  have hbig : 8 * (2*(u:ℝ)*v + β*(v:ℝ)^2) + 2*(v:ℝ)*C + β*v + β + 1 ≤
      δ * ((u:ℝ)+v)^2 * height L := by
    rw [← hK₁]
    exact hΛK _ (by exact_mod_cast hhL)
  have key := sharp_arith hur hvr hβ hδ (Nat.cast_nonneg C) hy1 hyx hCy hbig hZr hST hSN
    (Nat.cast_nonneg _) hKnear
  exact ⟨k, T, c, hB, hcc, hc, hclt, by linarith⟩

/-! ### The backward amplification -/

/-- **Backward amplification with a prescribed shape.**  If the backward triangle of the integer
`q`, prime to 3, has near share `> β` at every scale along cutoffs, then for every `u, v ≥ 1` and
`δ > 0` some unit twist has near share `> (2uv + βv²)/(u+v)² - δ` at every scale along cutoffs
(history `v`, cut `u`). -/
theorem exists_twist_of_back_atom_shape {q : ℕ} (hq : ¬ 3 ∣ q) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hfreq : ∀ r, 1 ≤ r → ∃ᶠ K in atTop,
      β * ((sites 2 3 K Set.univ).card : ℝ) < ((backSites q K r).card : ℝ)) :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      ((2*(u:ℝ)*v + β*(v:ℝ)^2) / ((u:ℝ)+v)^2 - δ) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N r).card : ℝ) :=
  exists_twist_of_reset_step hq _
    (fun _ hr k₀ c₀ B₀ h₀ => back_step_shape hβ hδ hu hv hfreq hr k₀ c₀ B₀ h₀)

/-- **The backward amplification** (`α* ≥ 1/(2 - β_h)`).  If the backward triangle of the integer
`q`, prime to 3, has near share `> β` at every scale along cutoffs, `0 ≤ β ≤ 1`, then for every
`δ > 0` some unit twist has near share `> 1/(2 - β) - δ` at every scale along cutoffs. -/
@[blueprint (title := "Backward amplification: a backward-orbit atom β of an integer gives a twist with atom 1/(2-β)")]
theorem exists_twist_of_back_atom_sharp {q : ℕ} (hq : ¬ 3 ∣ q) {β δ : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hδ : 0 < δ)
    (hfreq : ∀ r, 1 ≤ r → ∃ᶠ K in atTop,
      β * ((sites 2 3 K Set.univ).card : ℝ) < ((backSites q K r).card : ℝ)) :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      (1 / (2 - β) - δ) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N r).card : ℝ) := by
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ, v = ⌈8 / δ⌉₊ + 1 := ⟨_, rfl⟩
  have hv : 1 ≤ v := by omega
  have hv8 : 8 / δ ≤ (v:ℝ) := by
    have h1 := Nat.le_ceil (8 / δ)
    have h2 : (v:ℝ) = (⌈8 / δ⌉₊ : ℝ) + 1 := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hvdef
      push_cast at h
      linarith
    linarith
  have h4v : 4 / (v:ℝ) ≤ δ / 2 := by
    have hvpos : (0:ℝ) < v := by exact_mod_cast hv
    rw [div_le_iff₀ hvpos]
    have : 8 ≤ δ * v := by rwa [div_le_iff₀ hδ, mul_comm] at hv8
    linarith
  have hshape := shape_near_sharp hβ0 hβ1 hv
  obtain ⟨d, hd0, hd⟩ := exists_twist_of_back_atom_shape hq hβ0 (half_pos hδ)
    (u := ⌈(1-β)*v⌉₊ + 1) (by omega) hv hfreq
  refine ⟨d, hd0, fun r hr => (hd r hr).mono fun N hN => ?_⟩
  have hS : (0:ℝ) ≤ ((sites 2 3 N Set.univ).card : ℝ) := Nat.cast_nonneg _
  have hle : 1 / (2 - β) - δ ≤
      (2*((⌈(1-β)*v⌉₊ + 1 : ℕ) : ℝ)*v + β*(v:ℝ)^2) / (((⌈(1-β)*v⌉₊ + 1 : ℕ) : ℝ) + v)^2 - δ/2 := by
    linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hS) hN

/-! ### Share statements -/

/-- The backward triangle of every integer `q`, `3 ∤ q`, has eventual near share at most `β + ε` at
some fine scale.  Open for every `β < 1`. -/
def BackwardShareLe (β : ℝ) : Prop :=
  ∀ q : ℕ, ¬ 3 ∣ q → ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ k in atTop,
    ((backSites q k r).card : ℝ) ≤ (β + ε) * (sites 2 3 k Set.univ).card

/-- From an amplification to a share bound: if a count `cnt r N ≤ #sites` amplifies (a share `> β`
along cutoffs at every scale gives a unit twist of share `> 1/(2 - β) - δ` along cutoffs at every
scale), then a bound `α` on the atoms of all twists bounds the count's share by `2 - 1/α`. -/
theorem shareLe_of_amplify {cnt : ℕ → ℕ → ℕ}
    (hsub : ∀ r N, cnt r N ≤ (sites 2 3 N Set.univ).card)
    (hamp : ∀ β δ : ℝ, 0 ≤ β → β ≤ 1 → 0 < δ →
      (∀ r, 1 ≤ r → ∃ᶠ N in atTop, β * ((sites 2 3 N Set.univ).card : ℝ) < (cnt r N : ℝ)) →
      ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
        (1 / (2 - β) - δ) * ((sites 2 3 N Set.univ).card : ℝ) <
          ((nearSites (digitsVal d (height N)) N r).card : ℝ))
    {α : ℝ} (hα0 : 1/2 ≤ α) (hα1 : α ≤ 1) (h : TwistShareLe α) :
    ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
      (cnt r N : ℝ) ≤ ((2 - 1/α) + ε) * (sites 2 3 N Set.univ).card := by
  intro ε hε
  have hαpos : 0 < α := by linarith
  have hβ0 : 0 ≤ 2 - 1/α := by
    have : 1/α ≤ 2 := by rw [div_le_iff₀ hαpos]; linarith
    linarith
  -- if `β + ε ≥ 1` the bound is trivial
  by_cases hbig : 1 ≤ (2 - 1/α) + ε
  · refine ⟨1, le_refl 1, Eventually.of_forall fun N => ?_⟩
    have hS : (0:ℝ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
    have hsub' : (cnt 1 N : ℝ) ≤ (sites 2 3 N Set.univ).card := by exact_mod_cast hsub 1 N
    have h1 := mul_le_mul_of_nonneg_right hbig hS
    linarith
  push_neg at hbig
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = (2 - 1/α) + ε := ⟨_, rfl⟩
  rw [← hβ'] at hbig ⊢
  have hβ'0 : 0 ≤ β' := by linarith
  have hβ'1 : β' ≤ 1 := hbig.le
  -- `1/(2 - β') > α`
  have h2β : 0 < 2 - β' := by linarith
  have hgap : α < 1 / (2 - β') := by
    rw [lt_div_iff₀ h2β]
    have h1 : α * (2 - β') = 1 - α * ε := by
      rw [hβ']
      field_simp
      ring
    have h2 : 0 < α * ε := mul_pos hαpos hε
    linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 / (2 - β') - α := ⟨_, rfl⟩
  have hγpos : 0 < γ := by linarith
  by_contra hne
  have hfreq : ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      β' * ((sites 2 3 N Set.univ).card : ℝ) < (cnt r N : ℝ) := by
    intro r hr
    by_contra hfr
    apply hne
    exact ⟨r, hr, (Filter.not_frequently.mp hfr).mono fun N hN => not_lt.mp hN⟩
  obtain ⟨d, hd0, hd⟩ := hamp β' (γ/3) hβ'0 hβ'1 (by linarith) hfreq
  obtain ⟨r, hr, hev⟩ := h d hd0 (γ/3) (by linarith)
  obtain ⟨N, h1, h2⟩ := ((hd r hr).and_eventually hev).exists
  have hS : (0:ℝ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
  have h3 : (α + γ/3) * ((sites 2 3 N Set.univ).card : ℝ) ≤
      (1 / (2 - β') - γ/3) * ((sites 2 3 N Set.univ).card : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

/-- **A bound `α` on all twist atoms bounds the backward atoms of the integers by `2 - 1/α`.**  The
mirror of `TwistQuestionE.intTwistShareLe_of_twistShareLe`. -/
@[blueprint (title := "A bound α on all twist atoms bounds backward-orbit atoms of integers by 2 - 1/α")]
theorem backwardShareLe_of_twistShareLe {α : ℝ} (hα0 : 1/2 ≤ α) (hα1 : α ≤ 1)
    (h : TwistShareLe α) : BackwardShareLe (2 - 1/α) := by
  intro q hq
  exact shareLe_of_amplify (cnt := fun r N => (backSites q N r).card)
    (fun r N => Finset.card_le_card (backSites_subset q N r))
    (fun β δ hβ0 hβ1 hδ hfreq => exists_twist_of_back_atom_sharp hq hβ0 hβ1 hδ hfreq) hα0 hα1 h

/-- **Half-Atom forces the backward orbits of the integers to carry no atom.** -/
@[blueprint (title := "Half-Atom implies that no backward orbit of an integer has an atom at 0")]
theorem backwardShareLe_zero_of_halfAtom (h : HalfAtom) : BackwardShareLe 0 := by
  have h' := backwardShareLe_of_twistShareLe (α := 1/2) (le_refl _) (by norm_num)
    (halfAtom_iff.mp h)
  have e : (2:ℝ) - 1/(1/2) = 0 := by norm_num
  rw [e] at h'
  exact h'

/-- **Forward controls backward** (named Prop, open, no mechanism known): a bound `β` on the forward
atoms of all integer twists bounds their backward atoms by `β`.  It is a consequence of
`AmplificationOptimal` (`forwardControlsBackward_of_optimal`), so a proof of Question (e) as stated
must relate the backward orbit `q 2^(-m) mod 3^j` to forward orbits. -/
def ForwardControlsBackward : Prop :=
  ∀ β : ℝ, 0 ≤ β → β ≤ 1 → IntTwistShareLe β → BackwardShareLe β

/-- **Question (e) hides a backward input**: if the amplification is optimal, forward atoms of the
integer twists dominate their backward atoms. -/
@[blueprint (title := "AmplificationOptimal implies that forward integer atoms dominate backward ones")]
theorem forwardControlsBackward_of_optimal (h : AmplificationOptimal) : ForwardControlsBackward := by
  intro β hβ0 hβ1 hf
  have h1 := h β hβ0 hβ1 hf
  have h2b : 0 < 2 - β := by linarith
  have ha0 : (1:ℝ)/2 ≤ 1 / (2 - β) := by
    rw [div_le_div_iff₀ (by norm_num) h2b]
    linarith
  have ha1 : 1 / (2 - β) ≤ 1 := by
    rw [div_le_one h2b]
    linarith
  have h2 := backwardShareLe_of_twistShareLe ha0 ha1 h1
  have e : 2 - 1 / (1 / (2 - β)) = β := by
    rw [one_div_one_div]
    ring
  rw [e] at h2
  exact h2

/-- The qualitative form: if `NatTwistNoAtom → HalfAtom` (Question (e)), then forward no-atom for
the integer twists implies backward no-atom. -/
theorem backwardShareLe_zero_of_converse (h : AmplificationConverse) (hN : NatTwistNoAtom) :
    BackwardShareLe 0 :=
  backwardShareLe_zero_of_halfAtom (h hN)

end NormalNumbers.ConjecturePoolDigits.TwistHistory
