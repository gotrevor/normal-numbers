/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SeedGrid
import NormalNumbers.SqrtTwoRoutes.PlusOneGrid

/-!
# The `(u, v)` seed: an `O(K)` grid whenever `h ∣ u 2^K - v` with `u`, `v` small and odd

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

Let `A`, `B` range over the `2^s` numbers with `s` base-4 digits in `{0,1}` (`Qs s`).  The
labels `A + 2^(K+1) B` are legal (`2s ≤ K`).  If `h ∣ u 2^K - v` then
`u (A + 2^(K+1) B) ≡ u A + 2 v B (mod h)`.

* `Y_inj`: for odd `u`, `v` the map `(A, B) ↦ u A + 2 v B` is injective on `Qs s × Qs s`
  (the column contributions `0, u, 2v, u + 2v` are distinct mod 4).
* `fiber_card`: `N` distinct integers in `[-M, M]` meet at least `N / (2M/h + 1)` residues.
* `seed_card`: `4^s ≤ (2M/h + 1) · #{u A + 2 v B mod h}` with `M = (|u| + 2|v|) G s`.
* `cover_uv`: with the seed at packet `t0` (`K + 2 + 2s ≤ (b+3) t0`), `h ≤ 4 · 4^s` and
  `4 (2M/h + 1) < 2^(2^i)`, every residue is `p G` with `G` legal below `2^(2 (b+3)(t0+i))`.

**POSITIVE (kernel), elementary.**  For fixed odd `u`, `v` (`u` a unit mod `h`) this is an
`O(K)` grid; in particular `h = 2^K - r` for every fixed odd `r` (`u = 1`, `v = r`).  Scope:
moduli with a small resonance `u 2^K ≡ v`; every odd `h` at linear width stays OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.UVSeed

open Finset FibCover ModGrid PlusOneGrid

/-- Numbers with `s` base-4 digits in `{0,1}`. -/
def Qs : ℕ → Finset ℕ
  | 0 => {0}
  | s + 1 => (Qs s).image (fun x => 4 * x) ∪ (Qs s).image (fun x => 4 * x + 1)

theorem mem_Qs_succ {s x : ℕ} : x ∈ Qs (s + 1) ↔ ∃ y ∈ Qs s, ∃ d ≤ 1, x = 4 * y + d := by
  simp only [Qs, mem_union, mem_image]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨y, hy, 0, by omega, by omega⟩
    · exact ⟨y, hy, 1, le_rfl, rfl⟩
  · rintro ⟨y, hy, d, hd, rfl⟩
    interval_cases d
    · exact Or.inl ⟨y, hy, by omega⟩
    · exact Or.inr ⟨y, hy, rfl⟩

theorem Qs_q4 : ∀ s, ∀ x ∈ Qs s, Q4 x ∧ x ≤ G s := by
  intro s
  induction s with
  | zero => intro x hx; simp [Qs] at hx; subst hx; exact ⟨.zero, le_rfl⟩
  | succ s ih =>
    intro x hx
    obtain ⟨y, hy, d, hd, rfl⟩ := mem_Qs_succ.mp hx
    obtain ⟨h1, h2⟩ := ih y hy
    exact ⟨q4_step h1 hd, by simp only [G]; omega⟩

theorem Qs_card : ∀ s, (Qs s).card = 2 ^ s := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [Qs]
    rw [card_union_of_disjoint, card_image_of_injective _ (fun a b h => by simpa using h),
      card_image_of_injective _ (fun a b h => by simpa using h), ih, pow_succ]
    · ring
    · rw [disjoint_left]
      rintro a ha hb
      obtain ⟨x, -, rfl⟩ := mem_image.mp ha
      obtain ⟨y, -, hy⟩ := mem_image.mp hb
      omega

/-- **Injectivity** of `(A, B) ↦ u A + 2 v B` for odd `u`, `v`. -/
theorem Y_inj (u v : ℤ) (hu : Odd u) (hv : Odd v) : ∀ s, ∀ A₁ ∈ Qs s, ∀ B₁ ∈ Qs s,
    ∀ A₂ ∈ Qs s, ∀ B₂ ∈ Qs s, u * A₁ + 2 * v * B₁ = u * A₂ + 2 * v * B₂ → A₁ = A₂ ∧ B₁ = B₂ := by
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨l, rfl⟩ := hv
  intro s
  induction s with
  | zero =>
    intro A₁ h1 B₁ h2 A₂ h3 B₂ h4 _
    simp [Qs] at h1 h2 h3 h4; subst h1 h2 h3 h4; exact ⟨rfl, rfl⟩
  | succ s ih =>
    intro A₁ h1 B₁ h2 A₂ h3 B₂ h4 he
    obtain ⟨a₁, ha₁, d₁, hd₁, rfl⟩ := mem_Qs_succ.mp h1
    obtain ⟨b₁, hb₁, e₁, he₁, rfl⟩ := mem_Qs_succ.mp h2
    obtain ⟨a₂, ha₂, d₂, hd₂, rfl⟩ := mem_Qs_succ.mp h3
    obtain ⟨b₂, hb₂, e₂, he₂, rfl⟩ := mem_Qs_succ.mp h4
    have key : (2 * k + 1) * (a₁ : ℤ) + 2 * (2 * l + 1) * b₁ =
        (2 * k + 1) * a₂ + 2 * (2 * l + 1) * b₂ ∧ d₁ = d₂ ∧ e₁ = e₂ := by
      generalize hZ₁ : (2 * k + 1) * (a₁ : ℤ) + 2 * (2 * l + 1) * b₁ = Z₁
      generalize hZ₂ : (2 * k + 1) * (a₂ : ℤ) + 2 * (2 * l + 1) * b₂ = Z₂
      have he' : 4 * Z₁ + (2 * k + 1) * (d₁ : ℤ) + 2 * (2 * l + 1) * e₁ =
          4 * Z₂ + (2 * k + 1) * (d₂ : ℤ) + 2 * (2 * l + 1) * e₂ := by
        rw [← hZ₁, ← hZ₂]; push_cast at he; linear_combination he
      interval_cases d₁ <;> interval_cases d₂ <;> interval_cases e₁ <;> interval_cases e₂ <;>
        simp at he' ⊢ <;> omega
    obtain ⟨hk, rfl, rfl⟩ := key
    obtain ⟨rfl, rfl⟩ := ih a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hk
    exact ⟨rfl, rfl⟩

/-- **Fibers over `h`-spaced points.**  Integers in `[-M, M]` meet at least
`N / (2M/h + 1)` residues. -/
theorem fiber_card (h M : ℕ) (hh : 0 < h) (X : Finset ℤ) (hX : ∀ y ∈ X, |y| ≤ M) :
    X.card ≤ (2 * M / h + 1) * (X.image (fun y => ((y : ℤ) : ZMod h))).card := by
  classical
  apply card_le_mul_card_image
  intro ρ _
  set Fb := X.filter (fun y => ((y : ℤ) : ZMod h) = ρ)
  have hmap : ∀ y ∈ Fb, ((y + M) / h).toNat ∈ range (2 * M / h + 1) := by
    intro y hy
    have hy' := hX y (mem_filter.mp hy).1
    rw [abs_le] at hy'
    rw [mem_range, Nat.lt_succ_iff, Int.toNat_le]
    have h1 : (y + M) / h ≤ (2 * M : ℤ) / h :=
      Int.ediv_le_ediv (by exact_mod_cast hh) (by linarith)
    push_cast; exact h1
  have hinj : Set.InjOn (fun y : ℤ => ((y + M) / h).toNat) Fb := by
    intro y₁ hy₁ y₂ hy₂ heq
    have m₁ := (mem_filter.mp hy₁).2
    have m₂ := (mem_filter.mp hy₂).2
    have hmod : y₁ % h = y₂ % h := by
      rw [← ZMod.intCast_eq_intCast_iff']; rw [m₁, m₂]
    have b₁ := hX y₁ (mem_filter.mp hy₁).1
    have b₂ := hX y₂ (mem_filter.mp hy₂).1
    rw [abs_le] at b₁ b₂
    have q₁ : 0 ≤ (y₁ + M) / h := Int.ediv_nonneg (by linarith) (by positivity)
    have q₂ : 0 ≤ (y₂ + M) / h := Int.ediv_nonneg (by linarith) (by positivity)
    have hq : (y₁ + M) / h = (y₂ + M) / h := by
      simp only at heq; omega
    have hr : (y₁ + M) % h = (y₂ + M) % h := by
      rw [Int.add_emod, hmod, ← Int.add_emod]
    have e₁ := Int.emod_add_mul_ediv (y₁ + M) h
    have e₂ := Int.emod_add_mul_ediv (y₂ + M) h
    rw [hq, hr] at e₁
    linarith
  calc Fb.card = (Fb.image (fun y : ℤ => ((y + M) / h).toNat)).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (range (2 * M / h + 1)).card := card_le_card (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; exact hmap y hy)
    _ = 2 * M / h + 1 := card_range _

/-- The seed's diameter bound `M = (|u| + 2|v|) G s`. -/
def Mb (u v : ℤ) (s : ℕ) : ℕ := (u.natAbs + 2 * v.natAbs) * G s

/-- **Seed size.**  `4^s ≤ (2M/h + 1) · #{u A + 2 v B mod h}`. -/
theorem seed_card (u v : ℤ) (hu : Odd u) (hv : Odd v) (h s : ℕ) (hh : 0 < h) :
    4 ^ s ≤ (2 * Mb u v s / h + 1) *
      (((Qs s ×ˢ Qs s).image (fun x : ℕ × ℕ => u * x.1 + 2 * v * x.2)).image
        (fun y => ((y : ℤ) : ZMod h))).card := by
  classical
  set P := Qs s ×ˢ Qs s
  set X := P.image (fun x : ℕ × ℕ => u * x.1 + 2 * v * x.2)
  have hX : X.card = 4 ^ s := by
    have hinj : Set.InjOn (fun x : ℕ × ℕ => u * x.1 + 2 * v * x.2) (P : Set (ℕ × ℕ)) := by
      rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 he
      rw [coe_product, Set.mem_prod] at h1 h2
      obtain ⟨rfl, rfl⟩ := Y_inj u v hu hv s A₁ h1.1 B₁ h1.2 A₂ h2.1 B₂ h2.2 he
      rfl
    rw [card_image_of_injOn hinj, card_product, Qs_card, ← mul_pow]; norm_num
  rw [← hX]
  apply fiber_card h _ hh
  intro y hy
  obtain ⟨⟨A, B⟩, hAB, rfl⟩ := mem_image.mp hy
  rw [mem_product] at hAB
  have hA := (Qs_q4 s A hAB.1).2
  have hB := (Qs_q4 s B hAB.2).2
  simp only [Mb]; push_cast
  calc |u * (A : ℤ) + 2 * v * B| ≤ |u * (A : ℤ)| + |2 * v * B| := abs_add_le _ _
    _ = |u| * A + 2 * |v| * B := by
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]; norm_num
    _ ≤ |u| * G s + 2 * |v| * G s := by
        have : (A : ℤ) ≤ G s := by exact_mod_cast hA
        have : (B : ℤ) ≤ G s := by exact_mod_cast hB
        have : 0 ≤ |u| := abs_nonneg _
        have : 0 ≤ |v| := abs_nonneg _
        nlinarith
    _ = (|u| + 2 * |v|) * G s := by ring

/-- **The `(u, v)` grid.** -/
theorem cover_uv (h p b K s t0 i : ℕ) (u v : ℤ) (hh : Odd h) (hp : Nat.Coprime p h)
    (hb : h ≤ 2 ^ b) (huo : Odd u) (hvo : Odd v) (hu : IsUnit (u : ZMod h))
    (hd : (h : ℤ) ∣ u * 2 ^ K - v) (hs : 2 * s ≤ K) (ht0 : K + 2 + 2 * s ≤ (b + 3) * t0)
    (h4 : h ≤ 4 * 4 ^ s) (hC : 4 * (2 * Mb u v s / h + 1) < 2 ^ (2 ^ i)) (r : ZMod h) :
    ∃ G : ℕ, Fib G ∧ G < 2 ^ (2 * ((b + 3) * (t0 + i))) ∧ ((p * G : ℕ) : ZMod h) = r := by
  classical
  have : NeZero h := ⟨hh.pos.ne'⟩
  set P := Qs s ×ˢ Qs s
  set G0 := P.image (fun x : ℕ × ℕ => 2 ^ (K + 1) * x.2 + x.1)
  have h4s : 4 ^ s ≤ 2 ^ K := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) hs
  have hG0 : ∀ g ∈ G0, Fib g ∧ 2 * g < 2 ^ ((b + 3) * t0) := by
    intro g hg
    obtain ⟨⟨A, B⟩, hAB, rfl⟩ := mem_image.mp hg
    rw [mem_product] at hAB
    dsimp only
    obtain ⟨hAq, hA⟩ := Qs_q4 s A hAB.1
    obtain ⟨hBq, hB⟩ := Qs_q4 s B hAB.2
    have hGs := G_lt s
    refine ⟨SwitchGrid.concat hAq.fib hBq.fib (by omega), ?_⟩
    have h1 : 2 ^ (K + 1) * B + A < 2 ^ (K + 1) * 4 ^ s := by
      have : 2 ^ (K + 1) * (B + 1) ≤ 2 ^ (K + 1) * 4 ^ s := Nat.mul_le_mul_left _ (by omega)
      have : A < 2 ^ (K + 1) := by rw [pow_succ]; omega
      nlinarith
    have h2 : 2 * (2 ^ (K + 1) * 4 ^ s) = 2 ^ (K + 2 + 2 * s) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show K + 2 + 2 * s = 1 + (K + 1) + 2 * s
        by ring, pow_add, pow_add]; ring
    have h3 : 2 ^ (K + 2 + 2 * s) ≤ 2 ^ ((b + 3) * t0) := Nat.pow_le_pow_right (by norm_num) ht0
    omega
  -- residues of the labels are a unit multiple of the residues of `u A + 2 v B`
  have hrel : (u : ZMod h) * 2 ^ K = v := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ h).mpr hd
    push_cast at this; linear_combination this
  have hpu : IsUnit (p : ZMod h) := (ZMod.isUnit_iff_coprime p h).mpr hp
  set c : ZMod h := (p : ZMod h) * ↑(hu.unit⁻¹)
  have hc : IsUnit c := hpu.mul (Units.isUnit _)
  have himg : G0.image (fun g => ((p * g : ℕ) : ZMod h)) =
      ((P.image (fun x : ℕ × ℕ => u * x.1 + 2 * v * x.2)).image
        (fun y => ((y : ℤ) : ZMod h))).image (fun z => c * z) := by
    rw [image_image, image_image, image_image]
    apply image_congr
    rintro ⟨A, B⟩ -
    simp only [Function.comp]
    push_cast
    have hinv : (u : ZMod h) * ↑(hu.unit⁻¹) = 1 := by
      exact hu.mul_val_inv
    have : (u : ZMod h) * (2 ^ (K + 1) * B + A) = u * A + 2 * v * B := by
      rw [← hrel]; ring
    calc (p : ZMod h) * (2 ^ (K + 1) * B + A)
        = (p : ZMod h) * ((u * ↑(hu.unit⁻¹)) * (2 ^ (K + 1) * B + A)) := by rw [hinv, one_mul]
      _ = c * ((u : ZMod h) * (2 ^ (K + 1) * B + A)) := by ring
      _ = c * (u * A + 2 * v * B) := by rw [this]
  have hcard := seed_card u v huo hvo h s hh.pos
  have hC' : h ≤ 4 * (2 * Mb u v s / h + 1) *
      (G0.image (fun g => ((p * g : ℕ) : ZMod h))).card := by
    rw [himg, card_image_of_injective _ hc.mul_right_injective]
    calc h ≤ 4 * 4 ^ s := h4
      _ ≤ 4 * ((2 * Mb u v s / h + 1) * _) := Nat.mul_le_mul_left _ hcard
      _ = _ := by ring
  exact SeedGrid.seeded_grid h p b hh hp hb t0 i _ G0 hG0 hC' hC r

end NormalNumbers.SqrtTwoRoutes.UVSeed
