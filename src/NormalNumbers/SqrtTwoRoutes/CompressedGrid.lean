/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CoarseGrid

/-!
# The compressed modular grid (difference-set expansion)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

`ModGrid.mod_grid` reaches every residue modulo an odd `h ≤ 2^b` with a block of `b (b+3)` bits.
Here the block shrinks to `2 (b+3) t` bits for any `t` with `b < 2^t`:

* `naf_pair`: every `d < 2^b` is `g - l` with `l, g` legal below `2^(b+2)`.
* `sq_card` (any finite additive group): if `A - A` is everything, `|G| |S| ≤ |S + A|^2`, by the
  injection `(g, s) ↦ (s + a_g, s + a'_g)`.
* `iterate_card`: `t` such slots grow `{0}` to `|S_t|^(2^t) ≥ |G|^(2^t - 1)`; `half_of_pow`:
  then `|S_t| > |G|/2` once `|G| ≤ 2^b < 2^(2^t)`; `sum_cover`: two sets above half cover
  everything.
* `packet`, `slot`, `slot_diff`, `packet_step`, `packet_big`: residues `p g` of legal `g` with
  `2 g < 2^((b+3) t)`, built slot by slot with a guard bit.
* `compressed_grid`: every residue is `p G` with `G` legal below `2^(2 (b+3) t)`.
* `refineQW`: `CoarseGrid.refineQ` over ANY grid of width `W`, so the refinement charge is
  `2^W |e| / P`.

POSITIVE (kernel).  Scope: residues modulo `h` only; no claim about which `h` occur.
-/

namespace NormalNumbers.SqrtTwoRoutes.CompressedGrid

open Finset FibCover ModGrid Pointwise

/-- **NAF pairs**: every `d < 2^b` is a difference of two legal labels below `2^(b+2)`. -/
theorem naf_pair (b d : ℕ) (hd : d < 2 ^ b) :
    ∃ l g : ℕ, Fib l ∧ Fib g ∧ g = l + d ∧ l < 2 ^ (b + 2) ∧ g < 2 ^ (b + 2) := by
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · exact ⟨0, 0, by decide, by decide, by omega, by positivity, by positivity⟩
  · obtain ⟨P, M, hPM, hP, hM, hS, hbd⟩ := NafTriple.naf d hpos
    refine ⟨2 * M, P + M, fib_two_mul _ hM, hS, by omega, ?_, ?_⟩
    all_goals rw [pow_add]; omega

section Additive

variable {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]

/-- **Squared-cardinality injection.**  If every element is a difference in `A`, then
`|α| |S| ≤ |S + A|^2`. -/
theorem sq_card (A S : Finset α) (hA : ∀ g : α, ∃ a ∈ A, ∃ a' ∈ A, a - a' = g) :
    Fintype.card α * S.card ≤ (S + A).card ^ 2 := by
  choose a ha a' ha' hd using hA
  set f : α × α → α × α := fun x => (x.2 + a x.1, x.2 + a' x.1) with hf
  have hinj : Set.InjOn f ((univ ×ˢ S : Finset (α × α)) : Set (α × α)) := by
    rintro ⟨g, s⟩ - ⟨g2, s2⟩ - h
    simp only [hf, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hg : g = g2 := by
      have e1 : (s + a g) - (s + a' g) = g := by
        calc (s + a g) - (s + a' g) = a g - a' g := by abel
          _ = g := hd g
      have e2 : (s2 + a g2) - (s2 + a' g2) = g2 := by
        calc (s2 + a g2) - (s2 + a' g2) = a g2 - a' g2 := by abel
          _ = g2 := hd g2
      rw [← e1, ← e2, h1, h2]
    subst hg
    rw [add_right_cancel h1]
  have hmaps : Set.MapsTo f ((univ ×ˢ S : Finset (α × α)) : Set (α × α))
      (((S + A) ×ˢ (S + A) : Finset (α × α)) : Set (α × α)) := by
    rintro ⟨g, s⟩ hx
    simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, true_and] at hx ⊢
    exact ⟨add_mem_add hx (ha g), add_mem_add hx (ha' g)⟩
  have := card_le_card_of_injOn f hmaps hinj
  rw [card_product, card_product, card_univ] at this
  rw [sq]; exact this

/-- **Iteration.**  Slots with full difference sets grow a nonempty start to
`|S_t|^(2^t) ≥ |α|^(2^t - 1)`. -/
theorem iterate_card (A S : ℕ → Finset α) (hA : ∀ i g, ∃ a ∈ A i, ∃ a' ∈ A i, a - a' = g)
    (h0 : (S 0).Nonempty) (hS : ∀ i, S i + A i ⊆ S (i + 1)) :
    ∀ t, Fintype.card α ^ (2 ^ t - 1) ≤ (S t).card ^ (2 ^ t) := by
  intro t
  induction t with
  | zero => simp only [pow_zero, Nat.sub_self, pow_one]; exact h0.card_pos
  | succ t ih =>
    have h1 := sq_card (A t) (S t) (hA t)
    have h2 : (S t + A t).card ≤ (S (t + 1)).card := card_le_card (hS t)
    have h3 : Fintype.card α * (S t).card ≤ (S (t + 1)).card ^ 2 :=
      le_trans h1 (Nat.pow_le_pow_left h2 2)
    have e : 2 ^ (t + 1) - 1 = 2 ^ t + (2 ^ t - 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := t); omega
    rw [e, pow_add, show 2 ^ (t + 1) = 2 * 2 ^ t by ring, pow_mul]
    calc Fintype.card α ^ 2 ^ t * Fintype.card α ^ (2 ^ t - 1) ≤
          Fintype.card α ^ 2 ^ t * (S t).card ^ 2 ^ t := Nat.mul_le_mul_left _ ih
      _ = (Fintype.card α * (S t).card) ^ 2 ^ t := (mul_pow _ _ _).symm
      _ ≤ ((S (t + 1)).card ^ 2) ^ 2 ^ t := Nat.pow_le_pow_left h3 _

/-- **Two sets above half cover everything.** -/
theorem sum_cover (S S' : Finset α) (hS : Fintype.card α < 2 * S.card)
    (hS' : Fintype.card α < 2 * S'.card) (x : α) : ∃ s ∈ S, ∃ s' ∈ S', s + s' = x := by
  have hT : (S'.image (fun s' => x - s')).card = S'.card :=
    card_image_of_injective _ sub_right_injective
  have hne : (S ∩ S'.image (fun s' => x - s')).Nonempty := by
    apply inter_nonempty_of_card_lt_card_add_card (subset_univ _) (subset_univ _)
    rw [card_univ, hT]; omega
  obtain ⟨y, hy⟩ := hne
  rw [mem_inter, mem_image] at hy
  obtain ⟨hyS, s', hs', rfl⟩ := hy
  exact ⟨x - s', hyS, s', hs', by abel⟩

end Additive

/-- **Above half.**  `N ≤ 2^b < 2^(2^t)` and `c^(2^t) ≥ N^(2^t - 1)` force `N < 2 c`. -/
theorem half_of_pow {N c b t : ℕ} (hN : N ≤ 2 ^ b) (hbt : b < 2 ^ t)
    (h : N ^ (2 ^ t - 1) ≤ c ^ (2 ^ t)) (hN1 : 1 ≤ N) : N < 2 * c := by
  by_contra hc
  push Not at hc
  have h1 : (2 * c) ^ (2 ^ t) ≤ N ^ (2 ^ t) := Nat.pow_le_pow_left hc _
  rw [mul_pow] at h1
  have e : N ^ (2 ^ t) = N * N ^ (2 ^ t - 1) := by
    rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := t); omega
  have h2 : 2 ^ (2 ^ t) * N ^ (2 ^ t - 1) ≤ N * N ^ (2 ^ t - 1) := by
    calc 2 ^ (2 ^ t) * N ^ (2 ^ t - 1) ≤ 2 ^ (2 ^ t) * c ^ (2 ^ t) := Nat.mul_le_mul_left _ h
      _ ≤ N ^ (2 ^ t) := h1
      _ = _ := e
  have h3 : 2 ^ (2 ^ t) ≤ N := Nat.le_of_mul_le_mul_right h2 (pow_pos hN1 _)
  have h4 : 2 ^ b < 2 ^ (2 ^ t) := Nat.pow_lt_pow_right (by norm_num) hbt
  omega

section Packets

variable (h p b : ℕ) [NeZero h]

open Classical in
/-- Residues `p g` of legal labels `g` with `2 g < 2^((b+3) t)`. -/
noncomputable def packet (t : ℕ) : Finset (ZMod h) :=
  univ.filter fun x => ∃ g : ℕ, Fib g ∧ 2 * g < 2 ^ ((b + 3) * t) ∧ ((p * g : ℕ) : ZMod h) = x

/-- Residues of the legal labels below `2^(b+2)` placed at slot `t`. -/
def slot (t : ℕ) : Finset (ZMod h) :=
  ((range (2 ^ (b + 2))).filter Fib).image fun a => ((p * 2 ^ ((b + 3) * t) * a : ℕ) : ZMod h)

theorem slot_diff (hh : Odd h) (hp : Nat.Coprime p h) (hb : h ≤ 2 ^ b) (t : ℕ) (g : ZMod h) :
    ∃ a ∈ slot h p b t, ∃ a' ∈ slot h p b t, a - a' = g := by
  have h2 : Nat.Coprime 2 h := Nat.coprime_two_left.mpr hh
  set c : ℕ := p * 2 ^ ((b + 3) * t)
  have hc : Nat.Coprime c h := Nat.Coprime.mul_left hp (Nat.Coprime.pow_left _ h2)
  set d : ℕ := (g * ((c : ℕ) : ZMod h)⁻¹).val
  have hdh : d < 2 ^ b := lt_of_lt_of_le (ZMod.val_lt _) hb
  obtain ⟨l, l', hl, hl', he, hlb, hl'b⟩ := naf_pair b d hdh
  refine ⟨((c * l' : ℕ) : ZMod h), ?_, ((c * l : ℕ) : ZMod h), ?_, ?_⟩
  · exact mem_image.mpr ⟨l', mem_filter.mpr ⟨mem_range.mpr hl'b, hl'⟩, rfl⟩
  · exact mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_range.mpr hlb, hl⟩, rfl⟩
  · rw [he]
    push_cast
    have hd : ((d : ℕ) : ZMod h) = g * ((c : ℕ) : ZMod h)⁻¹ := ZMod.natCast_zmod_val _
    rw [mul_add, add_sub_cancel_left, hd, mul_comm g, ← mul_assoc,
      ZMod.coe_mul_inv_eq_one _ hc, one_mul]

theorem packet_zero : (0 : ZMod h) ∈ packet h p b 0 := by
  classical
  simp only [packet, mem_filter, mem_univ, true_and]
  exact ⟨0, by decide, by norm_num, by simp⟩

theorem packet_step (t : ℕ) : packet h p b t + slot h p b t ⊆ packet h p b (t + 1) := by
  classical
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  simp only [packet, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨g, hgf, hgb, rfl⟩ := hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  obtain ⟨har, haf⟩ := mem_filter.mp ha
  have hab := mem_range.mp har
  refine ⟨2 ^ ((b + 3) * t) * a + g, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      have : g = 0 := by simp at hgb; omega
      subst this
      simpa using haf
    · obtain ⟨j, hj⟩ : ∃ j, (b + 3) * t = j + 1 := ⟨(b + 3) * t - 1, by
        have : 1 ≤ (b + 3) * t := Nat.one_le_iff_ne_zero.mpr (by positivity); omega⟩
      rw [hj]
      exact SwitchGrid.concat hgf haf (by rw [hj, pow_succ] at hgb; omega)
  · have h1 : 2 ^ ((b + 3) * t) * a + 2 ^ ((b + 3) * t) ≤ 2 ^ ((b + 3) * t) * 2 ^ (b + 2) := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hab
    have h2 : (b + 3) * (t + 1) = (b + 3) * t + (b + 2) + 1 := by ring
    rw [h2, pow_succ, pow_add]
    omega
  · push_cast; ring

theorem packet_big (hh : Odd h) (hp : Nat.Coprime p h) (hb : h ≤ 2 ^ b) (t : ℕ)
    (ht : b < 2 ^ t) : h < 2 * (packet h p b t).card := by
  have hit := iterate_card (fun i => slot h p b i) (fun i => packet h p b i)
    (fun i g => slot_diff h p b hh hp hb i g) ⟨0, packet_zero h p b⟩ (packet_step h p b) t
  rw [ZMod.card] at hit
  exact half_of_pow hb ht hit hh.pos

end Packets

/-- **The compressed modular grid.**  For odd `h ≤ 2^b`, `p` coprime to `h` and `b < 2^t`,
every residue is `p G` with `G` legal below `2^(2 (b+3) t)`. -/
theorem compressed_grid (h p b t : ℕ) (hh : Odd h) (hp : Nat.Coprime p h) (hb : h ≤ 2 ^ b)
    (ht : b < 2 ^ t) (r : ZMod h) :
    ∃ G : ℕ, Fib G ∧ G < 2 ^ (2 * ((b + 3) * t)) ∧ ((p * G : ℕ) : ZMod h) = r := by
  classical
  have : NeZero h := ⟨hh.pos.ne'⟩
  set k := (b + 3) * t with hk
  have h2 : Nat.Coprime 2 h := Nat.coprime_two_left.mpr hh
  have hp' : Nat.Coprime (p * 2 ^ k) h := Nat.Coprime.mul_left hp (Nat.Coprime.pow_left _ h2)
  have hS := packet_big h p b hh hp hb t ht
  have hS' := packet_big h (p * 2 ^ k) b hh hp' hb t ht
  have hS2 : Fintype.card (ZMod h) < 2 * (packet h p b t).card := by rw [ZMod.card]; exact hS
  have hS2' : Fintype.card (ZMod h) < 2 * (packet h (p * 2 ^ k) b t).card := by
    rw [ZMod.card]; exact hS'
  obtain ⟨s, hs, s', hs', hsum⟩ := sum_cover _ _ hS2 hS2' r
  simp only [packet, mem_filter, mem_univ, true_and] at hs hs'
  obtain ⟨g, hgf, hgb, rfl⟩ := hs
  obtain ⟨g', hg'f, hg'b, rfl⟩ := hs'
  rw [← hk] at hgb hg'b
  refine ⟨2 ^ k * g' + g, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0] at hgb; have : g = 0 := by omega
      subst this; rw [h0]; simpa using hg'f
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hj]
      exact SwitchGrid.concat hgf hg'f (by rw [hj, pow_succ] at hgb; omega)
  · have h1 : 2 ^ k * g' + 2 ^ k ≤ 2 ^ k * 2 ^ k := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
    rw [two_mul, pow_add]; omega
  · rw [← hsum]; push_cast; ring

/-- **Refinement over an abstract grid of width `W`** (`CoarseGrid.refineQ` with the grid
abstracted; any phase denominator `σ > 0`): the charge is `2^W |e| / P`. -/
theorem refineQW {σ : ℝ} {P N u' W h p : ℕ} (hσ : 0 < σ) (hP : 0 < P) {E e : ℝ} (n : ℤ)
    {Q0 Q' : ℕ → Prop}
    (hC : CoarseGrid.CoarseQ σ P E N Q0)
    (hcl : ∀ C g, C < 2 ^ N → g < 2 ^ W → Q0 C → Q' (2 ^ u' * g + C))
    (hNu : N + 1 ≤ u') (hh : Odd h)
    (hgrid : ∀ r : ZMod h, ∃ g : ℕ, Fib g ∧ g < 2 ^ W ∧ ((p * g : ℕ) : ZMod h) = r)
    (hrat : (P : ℝ) * (2 ^ u' / σ) = (p + e) / h + n) :
    CoarseGrid.CoarseQ σ (P * h) (E + 2 ^ W * |e| / P) (u' + W) Q' := by
  intro r
  have hh0 : 0 < h := hh.pos
  obtain ⟨g, hgf, hgb, hS⟩ := hgrid (r : ZMod h)
  have hdvd : (h : ℤ) ∣ (p * g : ℕ) - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hS ⊢; rw [hS]; ring
  obtain ⟨j, hj⟩ := hdvd
  obtain ⟨C, hCN, hCf, hCQ, k', hk'⟩ := hC (-(j + g * n))
  refine ⟨2 ^ u' * g + C, ?_, ?_, hcl C g hCN hgb hCQ, k', ?_⟩
  · have : 2 ^ u' * g + 2 ^ u' ≤ 2 ^ u' * 2 ^ W := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hgb
    have : C < 2 ^ u' := lt_of_lt_of_le hCN (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_add]; omega
  · obtain ⟨w, hw⟩ : ∃ w, u' = w + 1 := ⟨u' - 1, by omega⟩
    rw [hw]
    exact SwitchGrid.concat hCf hgf
      (lt_of_lt_of_le hCN (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · have hσ0 : σ ≠ 0 := hσ.ne'
    have hPr : (0 : ℝ) < P := by exact_mod_cast hP
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh0
    have hjr : ((p * g : ℕ) : ℝ) = r + h * j := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hj; push_cast at this ⊢; linarith
    have hphase : ((2 ^ u' * g : ℕ) : ℝ) / σ =
        r / (P * h) + (j + g * n) / P + g * e / (h * P) := by
      have : ((2 ^ u' * g : ℕ) : ℝ) / σ = g * ((P : ℝ) * (2 ^ u' / σ)) / P := by
        push_cast; field_simp
      rw [this, hrat]
      have hpg : (g : ℝ) * p = r + h * j := by rw [← hjr]; push_cast; ring
      field_simp
      linear_combination hpg
    have e1 : ((2 ^ u' * g + C : ℕ) : ℝ) / σ = ((2 ^ u' * g : ℕ) : ℝ) / σ + (C : ℝ) / σ := by
      push_cast; ring
    rw [e1, hphase]
    push_cast
    have key : r / (P * h) + (j + g * n) / P + g * e / (h * P) + (C : ℝ) / σ -
        r / ((P : ℝ) * h) - k' =
        g * e / (h * P) + ((C : ℝ) / σ - ((-(j + g * n) : ℤ) : ℝ) / P - k') := by
      push_cast; ring
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [add_comm E]
    refine add_le_add ?_ hk'
    have hg2 : (g : ℝ) ≤ 2 ^ W := by exact_mod_cast hgb.le
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ g),
      abs_of_pos (by positivity : (0 : ℝ) < h * P)]
    rw [div_le_div_iff₀ (by positivity) hPr]
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh0
    have h0 : (0 : ℝ) ≤ 2 ^ W * |e| := by positivity
    calc (g : ℝ) * |e| * P ≤ 2 ^ W * |e| * P := by gcongr
      _ ≤ 2 ^ W * |e| * (h * P) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hPr.le h1) h0

/-- The old `ModGrid` block as an abstract grid of width `b (b+3)`. -/
theorem grid_of_modGrid (h p b : ℕ) (hh : Odd h) (hp : Nat.Coprime p h) (hb : h ≤ 2 ^ b)
    (r : ZMod h) : ∃ g : ℕ, Fib g ∧ g < 2 ^ (b * (b + 3)) ∧ ((p * g : ℕ) : ZMod h) = r := by
  obtain ⟨lo, hi, hlh, hgrid⟩ := mod_grid h p b hh hp hb
  obtain ⟨S, -, hS⟩ := hgrid r
  obtain ⟨hgf, hgb⟩ := gval_legal lo hi b hlh S
  exact ⟨_, hgf, hgb, hS⟩

end NormalNumbers.SqrtTwoRoutes.CompressedGrid
