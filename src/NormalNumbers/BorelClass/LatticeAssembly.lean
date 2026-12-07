/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.LatticeMark

/-!
# The lattice mark `7/3`: the assembly (lap 32, statements first)

Lane E, lap 32.  `LatticeMark.lean` holds the per-cell geometry (slopes, rank three); this file states
every step from the cells to the node `LatticeMark.SevenThirdsMark` and proves the glue.

* `exceptions_ncard_le_sum`: the exceptions number at most `2 Σ_{k free} s(k)`, `s(k)` the
  primitive polynomials (`0 < a ≤ H`, height `≤ H`) with an irrational root in the cell `k`.
* `cell_trichotomy`: for `16 H² ≤ 2^n` a cell has `s ≤ 1`, or `s ≤ 768 H³ 2^-n` (rank three), or
  its polynomials lie in one plane with primitive normal `(p₁, p₂, q)`, `q > 0`,
  `D' = p₂² − p₁ q ≠ 0` (`PlaneCell`).
* plane bounds: `plane_cell_q` (`s q ≤ 2 q + 12 H²`), `plane_cell_near`
  (`s ≤ 3 + 69 H² q / (2^n |D'|)`, every plane cell), `plane_cell_far`
  (`(s − 2) q³ d² ≤ H² |D'| 2^-n`, `d` the distance from `p₂/q` to the cell).
* `big_cell_normal`: a cell with `s ≥ E ≥ E₁ = ⌊768 H³ 2^-n⌋ + 7` has a normal with
  `q ≤ 12 H²/(E − 2)`, `|D'| ≤ 69 H² q 2^-n/(E − 3)`, and `p₂/q` within
  `9 H² 2^-n/(q (E − 3))` of the cell.
* `normal_sum_le`: `Σ 1/q` over the triples `(q, p₂, D)` with `q ≤ Q`, `|p₂| ≤ 2q`,
  `1 ≤ |D| ≤ c q`, `q ∣ p₂² − D` is at most `8 (9T + 1) c Q` (`T` a divisor bound; dyadic in `q`).
* `bigCells_card_le`: the cells with `s ≥ E` number at most `2^22 (9T + 1) H⁶ / (2^n E³)`.
* `layer_cake`, `sum_inv_cube_le`, `exceptions_le_lattice`, and `sevenThirdsMark` at depth
  `n = ⌈9h/4⌉ + 4`.
-/

namespace NormalNumbers.BorelClass.LatticeAssembly

open NormalNumbers
open NormalNumbers.SqrtTwoRoutes
open NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.ExceptionCount
open NormalNumbers.BorelClass.LatticeMark
open NormalNumbers.BorelClass.ExceptionCountTwo

/-! ## The polynomials of a cell -/

/-- A primitive polynomial `(a, b, c)`, `0 < a ≤ H`, `|b|, |c| ≤ H`, with an irrational root in
`(0, 1)` in the dyadic cell `k` of depth `n`. -/
def IsCellPoly (H n k : ℕ) (f : ℤ × ℤ × ℤ) : Prop :=
  0 < f.1 ∧ f.1 ≤ H ∧ |f.2.1| ≤ H ∧ |f.2.2| ≤ H ∧ Int.gcd f.1 (Int.gcd f.2.1 f.2.2) = 1 ∧
    ∃ x : ℝ, Irrational x ∧ 0 < x ∧ x < 1 ∧ ⌊(2 : ℝ) ^ n * x⌋₊ = k ∧
      (f.1 : ℝ) * x ^ 2 + f.2.1 * x + f.2.2 = 0

open Classical in
/-- The polynomials of the cell `k`. -/
noncomputable def cellPolys (H n k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (QuadTail.box H).filter (IsCellPoly H n k)

theorem mem_cellPolys {H n k : ℕ} {f : ℤ × ℤ × ℤ} :
    f ∈ cellPolys H n k ↔ IsCellPoly H n k f := by
  classical
  unfold cellPolys
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨ha, haH, hb, hc, -⟩ := h
  rw [abs_le] at hb hc
  simp only [QuadTail.box, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨by omega, haH⟩, hb, hc⟩

theorem cellPolys_card_le (H n k : ℕ) : (cellPolys H n k).card ≤ (2 * H + 1) ^ 3 := by
  classical
  unfold cellPolys
  refine (Finset.card_filter_le _ _).trans ?_
  simp only [QuadTail.box, Finset.card_product, Int.card_Icc]
  have : (H : ℤ) + 1 - -(H : ℤ) = ((2 * H + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]
  ring_nf
  exact le_refl _

theorem cell_bounds {n k : ℕ} {x : ℝ} (hx0 : 0 < x) (hk : ⌊(2 : ℝ) ^ n * x⌋₊ = k) :
    (k : ℝ) / 2 ^ n ≤ x ∧ x < ((k : ℝ) + 1) / 2 ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * x by positivity)
  have h2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * x)
  rw [hk] at h1 h2
  constructor
  · rw [div_le_iff₀ hp]; linarith
  · rw [lt_div_iff₀ hp]; linarith

/-- A root of each polynomial of a cell. -/
theorem cell_root (H n k : ℕ) : ∃ root : ℤ × ℤ × ℤ → ℝ, ∀ f ∈ cellPolys H n k,
    Irrational (root f) ∧ 0 < root f ∧ root f < 1 ∧ ⌊(2 : ℝ) ^ n * root f⌋₊ = k ∧
      (f.1 : ℝ) * root f ^ 2 + f.2.1 * root f + f.2.2 = 0 := by
  have h : ∀ f ∈ cellPolys H n k, ∃ x : ℝ, Irrational x ∧ 0 < x ∧ x < 1 ∧
      ⌊(2 : ℝ) ^ n * x⌋₊ = k ∧ (f.1 : ℝ) * x ^ 2 + f.2.1 * x + f.2.2 = 0 :=
    fun f hf => (mem_cellPolys.mp hf).2.2.2.2.2
  choose! root hroot using h
  exact ⟨root, hroot⟩

/-- An exception is a root of a polynomial of its cell. -/
theorem exists_cellPoly {H n : ℕ} {x : ℝ} (hx : IsException H x) :
    ∃ f ∈ cellPolys H n ⌊(2 : ℝ) ^ n * x⌋₊, (f.1 : ℝ) * x ^ 2 + f.2.1 * x + f.2.2 = 0 := by
  obtain ⟨hirr, hx0, hx1, -, a, b, c, ha0, ha, hb, hc, hroot⟩ := hx
  have hg : Int.gcd a (Int.gcd b c) ≠ 0 := by
    intro h0; exact ha0 (Int.gcd_eq_zero_iff.mp h0).1
  obtain ⟨g, p₁, p₂, p₃, hg0, e₁, e₂, e₃, hprim⟩ := PlaneCentre.exists_primitive a b c hg
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hroot' : (p₁ : ℝ) * x ^ 2 + p₂ * x + p₃ = 0 := by
    rw [e₁, e₂, e₃] at hroot
    push_cast at hroot
    have h' : (g : ℝ) * ((p₁ : ℝ) * x ^ 2 + p₂ * x + p₃) = 0 := by linear_combination hroot
    exact (mul_eq_zero.mp h').resolve_left hgR.ne'
  have hle : ∀ z p : ℤ, z = (g : ℤ) * p → |p| ≤ |z| := by
    intro z p hz
    rw [hz, abs_mul]
    have : (1 : ℤ) ≤ |(g : ℤ)| := by rw [Nat.abs_cast]; exact_mod_cast hg0
    nlinarith [abs_nonneg p]
  have h1 := (hle a p₁ e₁).trans ha
  have h2 := (hle b p₂ e₂).trans hb
  have h3 := (hle c p₃ e₃).trans hc
  have hp1 : p₁ ≠ 0 := by rintro rfl; apply ha0; rw [e₁, mul_zero]
  rcases lt_or_gt_of_ne hp1 with hneg | hpos
  · refine ⟨(-p₁, -p₂, -p₃), mem_cellPolys.mpr ⟨by simp only; omega, ?_, ?_, ?_, ?_, x, hirr, hx0,
      hx1, rfl, ?_⟩, ?_⟩
    · simp only; rw [abs_of_neg hneg] at h1; exact h1
    · simp only; rw [abs_neg]; exact h2
    · simp only; rw [abs_neg]; exact h3
    · simp only [Int.neg_gcd, Int.gcd_neg]; exact hprim
    · simp only; push_cast; linear_combination -hroot'
    · simp only; push_cast; linear_combination -hroot'
  · refine ⟨(p₁, p₂, p₃), mem_cellPolys.mpr ⟨hpos, ?_, h2, h3, hprim, x, hirr, hx0, hx1, rfl,
      hroot'⟩, hroot'⟩
    simp only; rw [abs_of_pos hpos] at h1; exact h1

/-- **Leaf A.**  Every exception is a root of a primitive polynomial of its free cell. -/
theorem exceptions_ncard_le_sum (H n : ℕ) :
    (exceptions H).ncard ≤ 2 * ∑ k ∈ F n, (cellPolys H n k).card := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Finset ℝ, E = (exceptions_finite H).toFinset := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ E ↔ IsException H x := fun x => by
    rw [hE, Set.Finite.mem_toFinset]; rfl
  let T : Finset (Σ _ : ℕ, ℤ × ℤ × ℤ) := (F n).sigma fun k => cellPolys H n k
  let R : (Σ _ : ℕ, ℤ × ℤ × ℤ) → Finset ℝ := fun p =>
    {QuadTail.rootP p.2.1 p.2.2.1 p.2.2.2, QuadTail.rootM p.2.1 p.2.2.1 p.2.2.2}
  have hsub : E ⊆ T.biUnion R := by
    intro x hx
    have hx' := (hmem x).1 hx
    obtain ⟨f, hf, hfx⟩ := exists_cellPoly (n := n) hx'
    have hf1 : f.1 ≠ 0 := (mem_cellPolys.mp hf).1.ne'
    refine Finset.mem_biUnion.2 ⟨⟨⌊(2 : ℝ) ^ n * x⌋₊, f⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]; exact ⟨cell_mem_F hx' n, hf⟩
    · show x ∈ ({QuadTail.rootP f.1 f.2.1 f.2.2, QuadTail.rootM f.1 f.2.1 f.2.2} : Finset ℝ)
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact QuadTail.root_cases f.1 f.2.1 f.2.2 hf1 x hfx
  calc (exceptions H).ncard = E.card := by rw [hE]; exact Set.ncard_eq_toFinset_card _ _
    _ ≤ (T.biUnion R).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ T, (R p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ T, 2 := Finset.sum_le_sum fun p _ => Finset.card_le_two
    _ = 2 * T.card := by simp [mul_comm]
    _ = 2 * ∑ k ∈ F n, (cellPolys H n k).card := by rw [Finset.card_sigma]

/-! ## One cell: the trichotomy and the plane bounds -/

/-- Two primitive triples with positive first entries and proportional entries are equal. -/
theorem prim_eq_of_cross {a b c a' b' c' : ℤ} (ha : 0 < a) (ha' : 0 < a')
    (hp : Int.gcd a (Int.gcd b c) = 1) (hp' : Int.gcd a' (Int.gcd b' c') = 1)
    (hb : b * a' = b' * a) (hc : c * a' = c' * a) : (a, b, c) = (a', b', c') := by
  obtain ⟨α, β, γ, hbz⟩ := CrowdedK.bezout3' hp
  obtain ⟨α', β', γ', hbz'⟩ := CrowdedK.bezout3' hp'
  have d1 : a ∣ a' := ⟨α * a' + β * b' + γ * c', by
    linear_combination (-a') * hbz + β * hb + γ * hc⟩
  have d2 : a' ∣ a := ⟨α' * a + β' * b + γ' * c, by
    linear_combination (-a) * hbz' - β' * hb - γ' * hc⟩
  have e3 : a = a' := Int.dvd_antisymm ha.le ha'.le d1 d2
  subst e3
  have e1 : b = b' := by
    have : (b - b') * a = 0 := by linear_combination hb
    have := (mul_eq_zero.mp this).resolve_right ha.ne'; linarith
  have e2 : c = c' := by
    have : (c - c') * a = 0 := by linear_combination hc
    have := (mul_eq_zero.mp this).resolve_right ha.ne'; linarith
  rw [e1, e2]

/-- The polynomials of the cell `k` lie in the plane with primitive normal `(p₁, p₂, q)`,
`q > 0`, `D' = p₂² − p₁ q ≠ 0`. -/
def PlaneCell (H n k : ℕ) (p₁ p₂ : ℤ) (q : ℕ) : Prop :=
  0 < q ∧ Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) = 1 ∧ p₂ ^ 2 - p₁ * q ≠ 0 ∧
    ∀ f ∈ cellPolys H n k, f.1 * p₁ + f.2.1 * p₂ + f.2.2 * (q : ℤ) = 0

/-- **Leaf B: the trichotomy.**  Rank one (`s ≤ 1`), rank three (`rank3_card_le`), or a plane
with `q ≠ 0` (`16 H² ≤ 2^n`: a constant `a' f − a g` is a nonzero integer below `1`) and
`D' ≠ 0` (else every member vanishes at the rational `p₂/q`). -/
theorem cell_trichotomy {H n k : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) :
    (cellPolys H n k).card ≤ 1 ∨
      ((cellPolys H n k).card : ℝ) ≤ 768 * (H : ℝ) ^ 3 / 2 ^ n ∨
      ∃ (p₁ p₂ : ℤ) (q : ℕ), PlaneCell H n k p₁ p₂ q := by
  classical
  by_cases h1 : (cellPolys H n k).card ≤ 1
  · exact Or.inl h1
  right
  obtain ⟨root, hroot⟩ := cell_root H n k
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  obtain ⟨f₀, hf₀⟩ : (cellPolys H n k).Nonempty := Finset.card_pos.mp (by omega)
  have hH1 : (1 : ℝ) ≤ H := by
    obtain ⟨ha, haH, -⟩ := mem_cellPolys.mp hf₀
    exact_mod_cast (show (1 : ℤ) ≤ H by omega)
  -- the body around the centre of the cell
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((k : ℝ) + 1 / 2) / 2 ^ n := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 3 * H / (2 * 2 ^ n) := ⟨_, rfl⟩
  have hbody : ∀ f ∈ cellPolys H n k, f ∈ bodyPoints H t η := by
    intro f hf
    obtain ⟨ha, haH, hb, hc, -, -⟩ := mem_cellPolys.mp hf
    obtain ⟨-, hx0, hx1, hxk, hx⟩ := hroot f hf
    have k1 := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * root f by positivity)
    have k2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * root f)
    rw [hxk] at k1 k2
    have hkn : (k : ℝ) + 1 ≤ 2 ^ n := by
      have : (k : ℝ) < 2 ^ n := by nlinarith
      have : k < 2 ^ n := by exact_mod_cast this
      exact_mod_cast this
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hp]; linarith
    have hd : |root f - t| ≤ 1 / (2 * 2 ^ n) := by
      have e : root f - t = ((2 : ℝ) ^ n * root f - (k + 1 / 2)) / 2 ^ n := by
        rw [ht]; field_simp
      rw [e, abs_div, abs_of_pos hp, div_le_div_iff₀ hp (by positivity)]
      have : |(2 : ℝ) ^ n * root f - (k + 1 / 2)| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    have hv := CubicCell.value_bound (H := H) (a := f.1) (b := f.2.1) (c := f.2.2)
      (by rw [abs_of_pos ha]; exact haH) hb ht0 ht1 hx0.le hx1.le hx hd
    refine ⟨by rw [abs_of_pos ha]; exact haH, hb, hc, ?_⟩
    calc |(f.1 : ℝ) * t ^ 2 + f.2.1 * t + f.2.2| ≤ 1 / (2 * 2 ^ n) * (3 * H) := hv
      _ = η := by rw [hη]; ring
  by_cases h3 : ∃ f ∈ cellPolys H n k, ∃ g ∈ cellPolys H n k, ∃ m ∈ cellPolys H n k,
      det3 f g m ≠ 0
  · left
    obtain ⟨f, hf, g, hg, m, hm, hdet⟩ := h3
    have hη0 : 0 < η := by rw [hη]; positivity
    have := rank3_card_le H t η hη0 (cellPolys H n k) hbody
      ⟨f, hbody f hf, g, hbody g hg, m, hbody m hm, hdet⟩
    calc ((cellPolys H n k).card : ℝ) ≤ 512 * (H : ℝ) ^ 2 * η := this
      _ = 768 * (H : ℝ) ^ 3 / 2 ^ n := by rw [hη]; ring
  right
  push Not at h3
  obtain ⟨f, hf, g, hg, hfg⟩ := Finset.one_lt_card.mp (by omega : 1 < (cellPolys H n k).card)
  obtain ⟨ha, haH, hb, hc, hpf, -⟩ := mem_cellPolys.mp hf
  obtain ⟨ha', haH', hb', hc', hpg, -⟩ := mem_cellPolys.mp hg
  obtain ⟨hxi, hx0, hx1, hxk, hx⟩ := hroot f hf
  obtain ⟨-, hy0, hy1, hyk, hy⟩ := hroot g hg
  -- the third cross-product entry is nonzero
  have hN₃ : f.1 * g.2.1 - f.2.1 * g.1 ≠ 0 := by
    intro h0
    have hconst : g.1 * f.2.2 - f.1 * g.2.2 ≠ 0 := by
      intro hc0
      apply hfg
      have := prim_eq_of_cross ha ha' hpf hpg (by linarith [h0]) (by linarith [hc0])
      simpa using this
    have hval : (g.1 : ℝ) * 0 - f.1 * ((g.1 : ℝ) * root f ^ 2 + g.2.1 * root f + g.2.2) =
        ((g.1 * f.2.2 - f.1 * g.2.2 : ℤ) : ℝ) := by
      have h0R : ((f.1 * g.2.1 - f.2.1 * g.1 : ℤ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at h0R ⊢
      linear_combination (-(g.1 : ℝ)) * hx - root f * h0R
    have hgx : |(g.1 : ℝ) * root f ^ 2 + g.2.1 * root f + g.2.2| ≤ 1 / 2 ^ n * (3 * H) :=
      CubicCell.value_bound (H := H) (by rw [abs_of_pos ha']; exact haH') hb' hx0.le hx1.le
        hy0.le hy1.le hy (CubicCell.abs_sub_le_of_same_cell hx0.le hy0.le (hxk.trans hyk.symm))
    have hone : (1 : ℝ) ≤ |((g.1 * f.2.2 - f.1 * g.2.2 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hconst
    rw [← hval, mul_zero, zero_sub, abs_neg, abs_mul] at hone
    have hfa : |(f.1 : ℝ)| ≤ H := by
      rw [abs_of_pos (by exact_mod_cast ha)]; exact_mod_cast haH
    have hprod := mul_le_mul hfa hgx (abs_nonneg _) (by positivity)
    have : (H : ℝ) * (1 / 2 ^ n * (3 * H)) ≤ 3 / 16 := by
      rw [show (H : ℝ) * (1 / 2 ^ n * (3 * H)) = 3 * H ^ 2 / 2 ^ n by ring,
        div_le_div_iff₀ hp (by norm_num)]
      linarith
    linarith
  have hg0 : Int.gcd (f.2.1 * g.2.2 - f.2.2 * g.2.1)
      (Int.gcd (f.2.2 * g.1 - f.1 * g.2.2) (f.1 * g.2.1 - f.2.1 * g.1)) ≠ 0 := by
    intro h0
    obtain ⟨-, h2⟩ := Int.gcd_eq_zero_iff.mp h0
    have h2' : Int.gcd (f.2.2 * g.1 - f.1 * g.2.2) (f.1 * g.2.1 - f.2.1 * g.1) = 0 := by
      exact_mod_cast h2
    exact hN₃ (Int.gcd_eq_zero_iff.mp h2').2
  obtain ⟨g₀, r₁, r₂, r₃, hg₀, e₁, e₂, e₃, hprim⟩ := PlaneCentre.exists_primitive _ _ _ hg0
  have hperpN : ∀ m ∈ cellPolys H n k, m.1 * r₁ + m.2.1 * r₂ + m.2.2 * r₃ = 0 := by
    intro m hm
    have hd := h3 f hf g hg m hm
    have e : det3 f g m = (g₀ : ℤ) * (m.1 * r₁ + m.2.1 * r₂ + m.2.2 * r₃) := by
      have : (g₀ : ℤ) * (m.1 * r₁ + m.2.1 * r₂ + m.2.2 * r₃) =
          m.1 * ((g₀ : ℤ) * r₁) + m.2.1 * ((g₀ : ℤ) * r₂) + m.2.2 * ((g₀ : ℤ) * r₃) := by ring
      rw [this, ← e₁, ← e₂, ← e₃]
      simp only [det3]; ring
    rw [e] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by exact_mod_cast hg₀.ne')
  have hr₃ : r₃ ≠ 0 := by rintro rfl; apply hN₃; rw [e₃, mul_zero]
  obtain ⟨s₁, s₂, s₃, hs₃, hsprim, hsperp⟩ : ∃ s₁ s₂ s₃ : ℤ, 0 < s₃ ∧
      Int.gcd s₁ (Int.gcd s₂ s₃) = 1 ∧
      ∀ m ∈ cellPolys H n k, m.1 * s₁ + m.2.1 * s₂ + m.2.2 * s₃ = 0 := by
    rcases lt_or_gt_of_ne hr₃ with hneg | hpos
    · refine ⟨-r₁, -r₂, -r₃, by omega, by simpa using hprim, fun m hm => ?_⟩
      linear_combination -(hperpN m hm)
    · exact ⟨r₁, r₂, r₃, hpos, hprim, hperpN⟩
  have hq : ((s₃.toNat : ℕ) : ℤ) = s₃ := Int.toNat_of_nonneg hs₃.le
  refine ⟨s₁, s₂, s₃.toNat, by omega, by rw [hq]; exact hsprim, ?_,
    fun m hm => by rw [hq]; exact hsperp m hm⟩
  rw [hq]
  intro hD0
  have hs₃R : (s₃ : ℝ) ≠ 0 := by exact_mod_cast hs₃.ne'
  have hint : f.1 * s₂ ^ 2 + f.2.1 * s₂ * s₃ + f.2.2 * s₃ ^ 2 = 0 := by
    linear_combination f.1 * hD0 + s₃ * (hsperp f hf)
  have hintR : (f.1 : ℝ) * s₂ ^ 2 + f.2.1 * s₂ * s₃ + f.2.2 * s₃ ^ 2 = 0 := by
    exact_mod_cast hint
  have hprod : ((s₃ : ℝ) * root f - s₂) * ((f.1 : ℝ) * (s₃ * root f + s₂) + f.2.1 * s₃) = 0 := by
    linear_combination (s₃ : ℝ) ^ 2 * hx - hintR
  rcases mul_eq_zero.mp hprod with h | h
  · apply hxi
    refine ⟨(s₂ : ℚ) / s₃, ?_⟩
    push_cast
    rw [div_eq_iff hs₃R]; linarith
  · apply hxi
    have hf1 : (f.1 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    refine ⟨(-(f.2.1 * s₃ + f.1 * s₂) : ℚ) / (f.1 * s₃), ?_⟩
    push_cast
    rw [div_eq_iff (mul_ne_zero hf1 hs₃R)]; linarith

/-- **Plane bound (P1)**, from `PlaneCentre.planePolys_ncard_le`: `s q ≤ 2 q + 12 H²`. -/
theorem plane_cell_q {H n k : ℕ} {p₁ p₂ : ℤ} {q : ℕ} (hP : PlaneCell H n k p₁ p₂ q) :
    (cellPolys H n k).card * q ≤ 2 * q + 12 * H ^ 2 := by
  obtain ⟨hq, hprim, -, hperp⟩ := hP
  have hsub : (↑(cellPolys H n k) : Set (ℤ × ℤ × ℤ)) ⊆ PlaneCentre.planePolys H p₁ p₂ q := by
    intro f hf
    have hf' := Finset.mem_coe.mp hf
    obtain ⟨ha, haH, hb, -, hg, -⟩ := mem_cellPolys.mp hf'
    exact ⟨by rw [abs_of_pos ha]; exact haH, hb, hperp f hf', hg⟩
  have h1 : (cellPolys H n k).card ≤ (PlaneCentre.planePolys H p₁ p₂ q).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (PlaneCentre.planePolys_finite H p₁ p₂ hq)
  calc (cellPolys H n k).card * q ≤ (PlaneCentre.planePolys H p₁ p₂ q).ncard * q :=
        Nat.mul_le_mul_right _ h1
    _ ≤ 2 * q + 12 * H ^ 2 := PlaneCentre.planePolys_ncard_le H p₁ p₂ hq hprim

/-- Reals pairwise at most `L` and at least `δ` apart number at most `L/δ + 1`. -/
theorem card_le_of_diam {ι : Type*} (S : Finset ι) (σ : ι → ℝ) {L δ : ℝ} (hδ : 0 < δ)
    (hL0 : 0 ≤ L) (hdiff : ∀ i ∈ S, ∀ j ∈ S, |σ i - σ j| ≤ L)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |σ i - σ j|) :
    (S.card : ℝ) ≤ L / δ + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨g, hg, hmin⟩ := S.exists_min_image σ hne
  refine card_le_of_gap S σ (s := σ g) hδ hL0 (fun i hi => ⟨hmin i hi, ?_⟩) hsep
  have := hdiff i hi g hg
  rw [abs_le] at this
  linarith

/-- **Inverse slopes of distinct members of a primitive plane are `q/H²` apart.** -/
theorem slope_sep_inv {H : ℕ} {a b c a' b' c' p₁ p₂ q : ℤ} (hq : 0 < q) (ha : 0 < a)
    (ha' : 0 < a') (hb : b ≠ 0) (hb' : b' ≠ 0) (hbH : |b| ≤ H) (hbH' : |b'| ≤ H)
    (hprim : Int.gcd p₁ (Int.gcd p₂ q) = 1)
    (hp : Int.gcd a (Int.gcd b c) = 1) (hp' : Int.gcd a' (Int.gcd b' c') = 1)
    (h : a * p₁ + b * p₂ + c * q = 0) (h' : a' * p₁ + b' * p₂ + c' * q = 0)
    (hne : (a, b, c) ≠ (a', b', c')) :
    (q : ℝ) / (H : ℝ) ^ 2 ≤ |(a : ℝ) / b - (a' : ℝ) / b'| := by
  have hd := plane_cross_dvd hprim h h'
  have hn := plane_cross_ne hq.ne' ha ha' hp hp' h h' hne
  have hqle : q ≤ |a * b' - a' * b| := by
    obtain ⟨m, hm⟩ := hd
    rw [hm, abs_mul, abs_of_pos hq]
    have : m ≠ 0 := by rintro rfl; simp at hm; exact hn hm
    have : 1 ≤ |m| := Int.one_le_abs this
    nlinarith
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hbR' : (b' : ℝ) ≠ 0 := by exact_mod_cast hb'
  have hqR : (q : ℝ) ≤ |(a : ℝ) * b' - a' * b| := by exact_mod_cast hqle
  have hbb : |(b : ℝ) * b'| ≤ (H : ℝ) ^ 2 := by
    have h1 : |(b : ℝ)| ≤ H := by rw [← Int.cast_abs]; exact_mod_cast hbH
    have h2 : |(b' : ℝ)| ≤ H := by rw [← Int.cast_abs]; exact_mod_cast hbH'
    rw [abs_mul, sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hbb0 : 0 < |(b : ℝ) * b'| := abs_pos.mpr (mul_ne_zero hbR hbR')
  have eq : (a : ℝ) / b - (a' : ℝ) / b' = ((a : ℝ) * b' - a' * b) / (b * b') := by
    rw [div_sub_div _ _ hbR hbR']; ring
  rw [eq, abs_div]
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
  calc (q : ℝ) / (H : ℝ) ^ 2 ≤ (q : ℝ) / |(b : ℝ) * b'| :=
        div_le_div_of_nonneg_left hq0 hbb0 hbb
    _ ≤ |(a : ℝ) * b' - a' * b| / |(b : ℝ) * b'| := div_le_div_of_nonneg_right hqR hbb0.le

/-- The inverse-slope identity: `A'B − AB' = (x − x') (AA' − D')`, `A = q x − p₂`,
`B = q x² − p₁`. -/
theorem inner_slope_identity (p₁ p₂ q x x' : ℝ) :
    (q * x' - p₂) * (q * x ^ 2 - p₁) - (q * x - p₂) * (q * x' ^ 2 - p₁) =
      (x - x') * ((q * x - p₂) * (q * x' - p₂) - (p₂ ^ 2 - p₁ * q)) := by ring

/-- **The rank-two count near `p₂/q`.**  Members with `|q x − p₂| ≤ α` and
`|q x² − p₁| ≥ β > 0`, roots pairwise within `w`: at most `(H²/q) w (α² + |D'|)/β² + 1`
(inverse slopes `a/b`, `slope_sep_inv`, `inner_slope_identity`). -/
theorem plane_card_le_inner {H : ℕ} {p₁ p₂ q : ℤ} (hq : 0 < q)
    (hprim : Int.gcd p₁ (Int.gcd p₂ q) = 1) (S : Finset (ℤ × ℤ × ℤ)) (root : ℤ × ℤ × ℤ → ℝ)
    {w α β : ℝ} (hw : 0 ≤ w) (hα : 0 ≤ α) (hβ : 0 < β)
    (hS : ∀ f ∈ S, 0 < f.1 ∧ |f.2.1| ≤ H ∧ Int.gcd f.1 (Int.gcd f.2.1 f.2.2) = 1 ∧
      f.1 * p₁ + f.2.1 * p₂ + f.2.2 * q = 0 ∧
      (f.1 : ℝ) * root f ^ 2 + f.2.1 * root f + f.2.2 = 0 ∧
      |(q : ℝ) * root f - p₂| ≤ α ∧ β ≤ |(q : ℝ) * root f ^ 2 - p₁|)
    (hdiam : ∀ f ∈ S, ∀ g ∈ S, |root f - root g| ≤ w) :
    (S.card : ℝ) ≤ (H : ℝ) ^ 2 / q * (w * (α ^ 2 + |(p₂ : ℝ) ^ 2 - p₁ * q|) / β ^ 2) + 1 := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = w * (α ^ 2 + |(p₂ : ℝ) ^ 2 - p₁ * q|) / β ^ 2 := ⟨_, rfl⟩
  rw [← hL]
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hmem : ∀ f ∈ S, f.2.1 ≠ 0 ∧
      (f.1 : ℝ) / f.2.1 = -((q : ℝ) * root f - p₂) / ((q : ℝ) * root f ^ 2 - p₁) := by
    intro f hf
    obtain ⟨ha, -, -, hν, hx, -, hB⟩ := hS f hf
    have o := plane_root_orth hν hx
    have hB0 : (q : ℝ) * root f ^ 2 - p₁ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hB; linarith
    have haR : (f.1 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb : f.2.1 ≠ 0 := by
      intro hb0
      have hb0R : (f.2.1 : ℝ) = 0 := by exact_mod_cast hb0
      have : (f.1 : ℝ) * ((q : ℝ) * root f ^ 2 - p₁) = 0 := by
        linear_combination o - ((q : ℝ) * root f - p₂) * hb0R
      rcases mul_eq_zero.mp this with h | h
      · exact haR h
      · exact hB0 h
    refine ⟨hb, ?_⟩
    have hbR : (f.2.1 : ℝ) ≠ 0 := by exact_mod_cast hb
    rw [div_eq_div_iff hbR hB0]
    linear_combination o
  rcases S.eq_empty_or_nonempty with hSe | ⟨f₀, hf₀⟩
  · rw [hSe]
    simp only [Finset.card_empty, Nat.cast_zero]
    have := mul_nonneg (div_nonneg (sq_nonneg (H : ℝ)) hqR.le) hL0
    linarith
  have hH : (0 : ℝ) < H := by
    obtain ⟨hb0, -⟩ := hmem f₀ hf₀
    obtain ⟨-, hbH, -⟩ := hS f₀ hf₀
    have : (1 : ℤ) ≤ H := le_trans (Int.one_le_abs hb0) hbH
    exact_mod_cast (show (0 : ℤ) < H by omega)
  let τ : ℤ × ℤ × ℤ → ℝ := fun f => (f.1 : ℝ) / f.2.1
  have hdiff : ∀ f ∈ S, ∀ g ∈ S, |τ f - τ g| ≤ L := by
    intro f hf g hg
    obtain ⟨-, -, -, -, -, hAf, hBf⟩ := hS f hf
    obtain ⟨-, -, -, -, -, hAg, hBg⟩ := hS g hg
    have hBf0 : (q : ℝ) * root f ^ 2 - p₁ ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hBf; linarith
    have hBg0 : (q : ℝ) * root g ^ 2 - p₁ ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hBg; linarith
    show |(f.1 : ℝ) / f.2.1 - (g.1 : ℝ) / g.2.1| ≤ L
    rw [(hmem f hf).2, (hmem g hg).2]
    have key : -((q : ℝ) * root f - p₂) / ((q : ℝ) * root f ^ 2 - p₁) -
        -((q : ℝ) * root g - p₂) / ((q : ℝ) * root g ^ 2 - p₁) =
        (root f - root g) * (((q : ℝ) * root f - p₂) * ((q : ℝ) * root g - p₂) -
          ((p₂ : ℝ) ^ 2 - p₁ * q)) / (((q : ℝ) * root f ^ 2 - p₁) * ((q : ℝ) * root g ^ 2 - p₁)) := by
      rw [div_sub_div _ _ hBf0 hBg0, ← inner_slope_identity]
      ring
    rw [key, abs_div, abs_mul, abs_mul]
    have h1 : |root f - root g| ≤ w := hdiam f hf g hg
    have h2 : |((q : ℝ) * root f - p₂) * ((q : ℝ) * root g - p₂) - ((p₂ : ℝ) ^ 2 - p₁ * q)| ≤
        α ^ 2 + |(p₂ : ℝ) ^ 2 - p₁ * q| := by
      calc _ ≤ |((q : ℝ) * root f - p₂) * ((q : ℝ) * root g - p₂)| +
            |(p₂ : ℝ) ^ 2 - p₁ * q| := abs_sub _ _
        _ ≤ α ^ 2 + |(p₂ : ℝ) ^ 2 - p₁ * q| := by
          rw [abs_mul, sq]
          have := mul_le_mul hAf hAg (abs_nonneg _) hα
          linarith
    have h3 : β ^ 2 ≤ |(q : ℝ) * root f ^ 2 - p₁| * |(q : ℝ) * root g ^ 2 - p₁| := by
      rw [sq]; exact mul_le_mul hBf hBg hβ.le (abs_nonneg _)
    have hβ2 : 0 < β ^ 2 := by positivity
    rw [hL]
    exact div_le_div₀ (by positivity) (mul_le_mul h1 h2 (abs_nonneg _) hw) hβ2 h3
  have hsep : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → (q : ℝ) / (H : ℝ) ^ 2 ≤ |τ f - τ g| := by
    intro f hf g hg hfg
    obtain ⟨ha, hbH, hp, hν, -⟩ := hS f hf
    obtain ⟨ha', hbH', hp', hν', -⟩ := hS g hg
    exact slope_sep_inv hq ha ha' (hmem f hf).1 (hmem g hg).1 hbH hbH' hprim hp hp' hν hν'
      (by simpa using hfg)
  have hδ : (0 : ℝ) < q / (H : ℝ) ^ 2 := by positivity
  have hc := card_le_of_diam S τ hδ hL0 hdiff hsep
  rw [div_div_eq_mul_div] at hc
  calc (S.card : ℝ) ≤ L * (H : ℝ) ^ 2 / q + 1 := hc
    _ = (H : ℝ) ^ 2 / q * L + 1 := by ring

/-- **Leaf C: the uniform plane bound (P2).**  Every plane cell holds at most
`3 + 69 H² q / (2^n |D'|)` polynomials.  Split the members by `|A| < α` or `≥ α`,
`A = q x − p₂`, `α = min (√|D'|/2) (|D'|/(8q))`: on the first group the slopes `b/a`
(`slope_diff_le`), on the second the slopes `a/b` (`A'B − AB' = (x − x')(AA' − D')`,
`B = q x² − p₁`, `|qB| ≥ |D'|/2`); both are `q/H²` apart. -/
theorem plane_cell_near {H n k : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) {p₁ p₂ : ℤ} {q : ℕ}
    (hP : PlaneCell H n k p₁ p₂ q) :
    ((cellPolys H n k).card : ℝ) ≤
      3 + 69 * (H : ℝ) ^ 2 * q / (2 ^ n * |(p₂ : ℝ) ^ 2 - p₁ * q|) := by
  classical
  obtain ⟨hq, hprim, hD, hperp⟩ := hP
  obtain ⟨root, hroot⟩ := cell_root H n k
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hqR.ne'
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  obtain ⟨AD, hAD⟩ : ∃ AD : ℝ, AD = |(p₂ : ℝ) ^ 2 - p₁ * q| := ⟨_, rfl⟩
  have hAD0 : 0 < AD := by
    rw [hAD]; apply abs_pos.mpr
    have : ((p₂ ^ 2 - p₁ * q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    push_cast at this; exact this
  rw [← hAD]
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min (Real.sqrt AD / 2) (AD / (8 * q)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]; apply lt_min
    · have := Real.sqrt_pos.mpr hAD0; positivity
    · positivity
  have hα1 : α ≤ Real.sqrt AD / 2 := by rw [hα]; exact min_le_left _ _
  have hα2 : α ≤ AD / (8 * q) := by rw [hα]; exact min_le_right _ _
  have hαsq : α ^ 2 ≤ AD / 4 := by
    have h := pow_le_pow_left₀ hα0.le hα1 2
    rw [div_pow, Real.sq_sqrt hAD0.le] at h; linarith
  have hqα : 2 * q * α ≤ AD / 4 := by
    have := mul_le_mul_of_nonneg_left hα2 (show (0 : ℝ) ≤ 2 * q by positivity)
    have e : (2 * q : ℝ) * (AD / (8 * q)) = AD / 4 := by field_simp; ring
    linarith
  have hratio : AD / α ^ 2 ≤ 4 + 64 * (q : ℝ) ^ 2 / AD := by
    rcases min_cases (Real.sqrt AD / 2) (AD / (8 * q)) with ⟨hm, -⟩ | ⟨hm, -⟩
    · rw [← hα] at hm
      rw [hm, div_pow, Real.sq_sqrt hAD0.le]
      have e : AD / (AD / 2 ^ 2) = 4 := by
        rw [eq_comm, eq_div_iff (by positivity)]; ring
      rw [e]
      have : 0 ≤ 64 * (q : ℝ) ^ 2 / AD := by positivity
      linarith
    · rw [← hα] at hm
      rw [hm]
      have e : AD / (AD / (8 * q)) ^ 2 = 64 * (q : ℝ) ^ 2 / AD := by field_simp; ring
      rw [e]; linarith
  have hdiam : ∀ f ∈ cellPolys H n k, ∀ g ∈ cellPolys H n k, |root f - root g| ≤ 1 / 2 ^ n := by
    intro f hf g hg
    obtain ⟨-, hf0, -, hfk, -⟩ := hroot f hf
    obtain ⟨-, hg0, -, hgk, -⟩ := hroot g hg
    exact CubicCell.abs_sub_le_of_same_cell hg0.le hf0.le (hgk.trans hfk.symm)
  have hsplit := Finset.card_filter_add_card_filter_not (s := cellPolys H n k)
    (fun f => α ≤ |(q : ℝ) * root f - p₂|)
  -- far group: slopes `b/a`
  have hG1 : (((cellPolys H n k).filter fun f => α ≤ |(q : ℝ) * root f - p₂|).card : ℝ) ≤
      (H : ℝ) ^ 2 / q * (1 / 2 ^ n * (1 + AD / ((q : ℝ) ^ 2 * (α / q) ^ 2))) + 1 := by
    have h := plane_card_le_far (H := H) (p₁ := p₁) (p₂ := p₂) (q := (q : ℤ)) hqZ hprim
      ((cellPolys H n k).filter fun f => α ≤ |(q : ℝ) * root f - p₂|) root
      (lo := (k : ℝ) / 2 ^ n) (w := 1 / 2 ^ n) (d := α / q) (by positivity) (by positivity) ?_
    · simp only [Int.cast_natCast] at h
      rw [← hAD] at h
      exact h
    · intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨hfS, hfα⟩ := hf
      obtain ⟨ha, haH, -, -, hg, -⟩ := mem_cellPolys.mp hfS
      obtain ⟨-, hx0, -, hxk, hx⟩ := hroot f hfS
      obtain ⟨b1, b2⟩ := cell_bounds hx0 hxk
      refine ⟨ha, haH, hg, hperp f hfS, hx, b1, ?_, ?_⟩
      · have : ((k : ℝ) + 1) / 2 ^ n = (k : ℝ) / 2 ^ n + 1 / 2 ^ n := by ring
        linarith
      · simp only [Int.cast_natCast]
        rw [show (q : ℝ) * (α / q) = α by field_simp]
        exact hfα
  -- near group: slopes `a/b`
  have hG2 : (((cellPolys H n k).filter fun f => ¬ α ≤ |(q : ℝ) * root f - p₂|).card : ℝ) ≤
      (H : ℝ) ^ 2 / q * (1 / 2 ^ n * (α ^ 2 + AD) / (AD / (2 * q)) ^ 2) + 1 := by
    have h := plane_card_le_inner (H := H) (p₁ := p₁) (p₂ := p₂) (q := (q : ℤ)) hqZ hprim
      ((cellPolys H n k).filter fun f => ¬ α ≤ |(q : ℝ) * root f - p₂|) root
      (w := 1 / 2 ^ n) (α := α) (β := AD / (2 * q)) (by positivity) hα0.le (by positivity) ?_ ?_
    · simp only [Int.cast_natCast] at h
      rw [← hAD] at h
      exact h
    · intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨hfS, hfα⟩ := hf
      obtain ⟨ha, -, hb, -, hg, -⟩ := mem_cellPolys.mp hfS
      obtain ⟨-, hx0, hx1, -, hx⟩ := hroot f hfS
      have hA : |(q : ℝ) * root f - p₂| ≤ α := (not_le.mp hfα).le
      refine ⟨ha, hb, hg, hperp f hfS, hx, ?_, ?_⟩
      · simp only [Int.cast_natCast]; exact hA
      · simp only [Int.cast_natCast]
        have e : ((p₂ : ℝ) ^ 2 - p₁ * q) = (q : ℝ) * ((q : ℝ) * root f ^ 2 - p₁) +
            (((q : ℝ) * root f - p₂) ^ 2 - 2 * q * root f * ((q : ℝ) * root f - p₂)) := by ring
        have t1 : AD ≤ |(q : ℝ) * ((q : ℝ) * root f ^ 2 - p₁)| +
            |((q : ℝ) * root f - p₂) ^ 2 - 2 * q * root f * ((q : ℝ) * root f - p₂)| := by
          rw [hAD, e]; exact abs_add_le _ _
        have t2 : |((q : ℝ) * root f - p₂) ^ 2 - 2 * q * root f * ((q : ℝ) * root f - p₂)| ≤
            α ^ 2 + 2 * q * α := by
          have hx1' : root f ≤ 1 := hx1.le
          calc _ ≤ |((q : ℝ) * root f - p₂) ^ 2| + |2 * q * root f * ((q : ℝ) * root f - p₂)| :=
                abs_sub _ _
            _ = |(q : ℝ) * root f - p₂| ^ 2 + 2 * q * root f * |(q : ℝ) * root f - p₂| := by
                rw [abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * q * root f)]
            _ ≤ α ^ 2 + 2 * q * 1 * α := by gcongr
            _ = α ^ 2 + 2 * q * α := by ring
        have t3 : AD / 2 ≤ |(q : ℝ) * ((q : ℝ) * root f ^ 2 - p₁)| := by linarith
        rw [abs_mul, abs_of_pos hqR] at t3
        rw [div_le_iff₀ (by positivity)]
        linarith
    · intro f hf g hg
      exact hdiam f (Finset.mem_filter.mp hf).1 g (Finset.mem_filter.mp hg).1
  have hb1 : (H : ℝ) ^ 2 / q * (1 / 2 ^ n * (1 + AD / ((q : ℝ) ^ 2 * (α / q) ^ 2))) ≤
      5 * (H : ℝ) ^ 2 / (q * 2 ^ n) + 64 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) := by
    have e1 : (q : ℝ) ^ 2 * (α / q) ^ 2 = α ^ 2 := by field_simp
    rw [e1]
    calc (H : ℝ) ^ 2 / q * (1 / 2 ^ n * (1 + AD / α ^ 2)) ≤
          (H : ℝ) ^ 2 / q * (1 / 2 ^ n * (1 + (4 + 64 * (q : ℝ) ^ 2 / AD))) := by gcongr
      _ = 5 * (H : ℝ) ^ 2 / (q * 2 ^ n) + 64 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) := by
          field_simp; ring
  have hb2 : (H : ℝ) ^ 2 / q * (1 / 2 ^ n * (α ^ 2 + AD) / (AD / (2 * q)) ^ 2) ≤
      5 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) := by
    have hnum : α ^ 2 + AD ≤ 5 * AD / 4 := by linarith
    calc (H : ℝ) ^ 2 / q * (1 / 2 ^ n * (α ^ 2 + AD) / (AD / (2 * q)) ^ 2) ≤
          (H : ℝ) ^ 2 / q * (1 / 2 ^ n * (5 * AD / 4) / (AD / (2 * q)) ^ 2) := by gcongr
      _ = 5 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) := by field_simp; ring
  have hb3 : 5 * (H : ℝ) ^ 2 / (q * 2 ^ n) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hsum : ((cellPolys H n k).card : ℝ) =
      (((cellPolys H n k).filter fun f => α ≤ |(q : ℝ) * root f - p₂|).card : ℝ) +
      (((cellPolys H n k).filter fun f => ¬ α ≤ |(q : ℝ) * root f - p₂|).card : ℝ) := by
    exact_mod_cast hsplit.symm
  have e69 : 64 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) + 5 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) =
      69 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) := by ring
  linarith

/-- **Plane bound (P3), far form**, from `plane_card_le_far`: if every point of the cell is at
distance `≥ d > 0` from `p₂/q`, then `(s − 2) q³ d² ≤ H² |D'| 2^-n`. -/
theorem plane_cell_far {H n k : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) {p₁ p₂ : ℤ} {q : ℕ}
    (hP : PlaneCell H n k p₁ p₂ q) {v : ℝ} (hv : 0 < v)
    (hfar : ∀ x : ℝ, 0 < x → ⌊(2 : ℝ) ^ n * x⌋₊ = k →
      v ≤ |(q : ℝ) * (2 ^ n * x) - 2 ^ n * p₂|) :
    (((cellPolys H n k).card : ℝ) - 2) * q * v ^ 2 ≤
      (H : ℝ) ^ 2 * |(p₂ : ℝ) ^ 2 - p₁ * q| * 2 ^ n := by
  classical
  obtain ⟨hq, hprim, hD, hperp⟩ := hP
  obtain ⟨root, hroot⟩ := cell_root H n k
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hqR.ne'
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hpne : (2 : ℝ) ^ n ≠ 0 := hp.ne'
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = v / (q * 2 ^ n) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have h := plane_card_le_far (H := H) (p₁ := p₁) (p₂ := p₂) (q := (q : ℤ)) hqZ hprim
    (cellPolys H n k) root (lo := (k : ℝ) / 2 ^ n) (w := 1 / 2 ^ n) (d := d) (by positivity) hd0 ?_
  · simp only [Int.cast_natCast] at h
    obtain ⟨AD, hAD⟩ : ∃ AD : ℝ, AD = |(p₂ : ℝ) ^ 2 - p₁ * q| := ⟨_, rfl⟩
    rw [← hAD] at h ⊢
    have hH1 : (H : ℝ) ^ 2 / q * (1 / 2 ^ n) ≤ 1 := by
      rw [div_mul_div_comm, mul_one, div_le_one (by positivity)]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    have e : (H : ℝ) ^ 2 / q * (1 / 2 ^ n * (1 + AD / ((q : ℝ) ^ 2 * d ^ 2))) =
        (H : ℝ) ^ 2 / q * (1 / 2 ^ n) + (H : ℝ) ^ 2 * AD * 2 ^ n / (q * v ^ 2) := by
      rw [hd]; field_simp
    rw [e] at h
    have h2 : ((cellPolys H n k).card : ℝ) - 2 ≤ (H : ℝ) ^ 2 * AD * 2 ^ n / (q * v ^ 2) := by
      linarith
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  · intro f hf
    obtain ⟨ha, haH, -, -, hg, -⟩ := mem_cellPolys.mp hf
    obtain ⟨-, hx0, -, hxk, hx⟩ := hroot f hf
    obtain ⟨b1, b2⟩ := cell_bounds hx0 hxk
    refine ⟨ha, haH, hg, hperp f hf, hx, b1, ?_, ?_⟩
    · have : ((k : ℝ) + 1) / 2 ^ n = (k : ℝ) / 2 ^ n + 1 / 2 ^ n := by ring
      linarith
    · simp only [Int.cast_natCast]
      have hv' := hfar _ hx0 hxk
      have e2 : (q : ℝ) * (2 ^ n * root f) - 2 ^ n * p₂ = 2 ^ n * ((q : ℝ) * root f - p₂) := by
        ring
      rw [e2, abs_mul, abs_of_pos hp] at hv'
      have e1 : (q : ℝ) * d = v / 2 ^ n := by rw [hd]; field_simp
      rw [e1, div_le_iff₀ hp]
      linarith

/-! ## A crowded cell has a normal -/

/-- The threshold `E₁ = ⌊768 H³ / 2^n⌋ + 7`: above it a cell is a plane cell. -/
def E₁ (H n : ℕ) : ℕ := 768 * H ^ 3 / 2 ^ n + 7

theorem E₁_gt (H n : ℕ) : 768 * (H : ℝ) ^ 3 / 2 ^ n + 6 < E₁ H n := by
  unfold E₁
  have h := Nat.lt_div_mul_add (a := 768 * H ^ 3) (b := 2 ^ n) (by positivity)
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h' : (768 * (H : ℝ) ^ 3) < ((768 * H ^ 3 / 2 ^ n : ℕ) : ℝ) * 2 ^ n + 2 ^ n := by
    exact_mod_cast h
  have key : 768 * (H : ℝ) ^ 3 / 2 ^ n < ((768 * H ^ 3 / 2 ^ n : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hp]; linarith
  push_cast
  linarith

/-- **A crowded cell has a normal.**  For `E ≥ E₁` a cell with `s ≥ E` polynomials has a
normal `(q, p₂, D)`, `D = p₂² − p₁ q`, with `q (E − 2) ≤ 12 H²`, `|p₂| ≤ 2 q`,
`(E − 3) |D| 2^n ≤ 69 H² q`, and the cell within `1/2 + 9 H²/(q (E − 3))` of `2^n p₂/q`. -/
theorem big_cell_normal {H n k E : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hk : k < 2 ^ n)
    (hE : E₁ H n ≤ E) (hs : E ≤ (cellPolys H n k).card) :
    ∃ (q : ℕ) (p₂ D : ℤ), 0 < q ∧ ((E : ℝ) - 2) * q ≤ 12 * (H : ℝ) ^ 2 ∧
      |p₂| ≤ 2 * (q : ℤ) ∧ D ≠ 0 ∧
      ((E : ℝ) - 3) * |(D : ℝ)| * 2 ^ n ≤ 69 * (H : ℝ) ^ 2 * q ∧ (q : ℤ) ∣ p₂ ^ 2 - D ∧
      |(q : ℝ) * ((k : ℝ) + 1 / 2) - 2 ^ n * p₂| ≤ q / 2 + 9 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) := by
  have hE7 : 7 ≤ E := le_trans (Nat.le_add_left 7 _) hE
  have hE7R : (7 : ℝ) ≤ E := by exact_mod_cast hE7
  have hE1 := E₁_gt H n
  have hER : (E₁ H n : ℝ) ≤ E := by exact_mod_cast hE
  have hsR : (E : ℝ) ≤ (cellPolys H n k).card := by exact_mod_cast hs
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hHn : (16 * H ^ 2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hn
  have hE3 : (0 : ℝ) < (E : ℝ) - 3 := by linarith
  rcases cell_trichotomy (k := k) hn with h1 | h3 | ⟨p₁, p₂, q, hP⟩
  · omega
  · have : (0 : ℝ) ≤ 768 * (H : ℝ) ^ 3 / 2 ^ n := by positivity
    linarith
  have hPc := hP
  obtain ⟨hq, hprim, hD, hperp⟩ := hPc
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  -- (P1)
  have hP1R : ((cellPolys H n k).card : ℝ) * q ≤ 2 * q + 12 * (H : ℝ) ^ 2 := by
    exact_mod_cast plane_cell_q hP
  have hq12 : ((E : ℝ) - 2) * q ≤ 12 * (H : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsR hqR.le
    linarith
  -- (P2)
  obtain ⟨AD, hAD⟩ : ∃ AD : ℝ, AD = |(p₂ : ℝ) ^ 2 - p₁ * q| := ⟨_, rfl⟩
  have hAD0 : 0 < AD := by
    rw [hAD]; apply abs_pos.mpr
    have : ((p₂ ^ 2 - p₁ * q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    push_cast at this; exact this
  have hP2 := plane_cell_near hn hP
  rw [← hAD] at hP2
  have hDE : ((E : ℝ) - 3) * AD * 2 ^ n ≤ 69 * (H : ℝ) ^ 2 * q := by
    have h1 : (E : ℝ) - 3 ≤ 69 * (H : ℝ) ^ 2 * q / (2 ^ n * AD) := by linarith
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- (P3): the distance to the cell
  have hfar_bound : ∀ v : ℝ, 0 < v → (∀ x : ℝ, 0 < x → ⌊(2 : ℝ) ^ n * x⌋₊ = k →
      v ≤ |(q : ℝ) * (2 ^ n * x) - 2 ^ n * p₂|) → v ≤ 9 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) := by
    intro v hv hfar
    have hf := plane_cell_far hn hP hv hfar
    rw [← hAD] at hf
    have hc2 : (E : ℝ) - 3 ≤ ((cellPolys H n k).card : ℝ) - 2 := by linarith
    have k1 : ((E : ℝ) - 3) * q * v ^ 2 ≤ (H : ℝ) ^ 2 * AD * 2 ^ n := by
      have := mul_le_mul_of_nonneg_right hc2 (show (0 : ℝ) ≤ q * v ^ 2 by positivity)
      nlinarith
    have k2 : ((E : ℝ) - 3) ^ 2 * q * v ^ 2 ≤ 69 * (H : ℝ) ^ 4 * q := by
      have h2 := mul_le_mul_of_nonneg_left k1 hE3.le
      have h3 := mul_le_mul_of_nonneg_left hDE (sq_nonneg (H : ℝ))
      nlinarith
    have k3 : (((E : ℝ) - 3) * v) ^ 2 ≤ 69 * (H : ℝ) ^ 4 := by
      have : (((E : ℝ) - 3) * v) ^ 2 * q ≤ 69 * (H : ℝ) ^ 4 * q := by nlinarith
      exact le_of_mul_le_mul_right this hqR
    rw [le_div_iff₀ hE3]
    by_contra hcon
    push Not at hcon
    have h9 : 0 ≤ 9 * (H : ℝ) ^ 2 := by positivity
    nlinarith [mul_pos (sub_pos.mpr hcon) (sub_pos.mpr hcon), mul_nonneg h9 (sub_pos.mpr hcon).le,
      pow_nonneg (Nat.cast_nonneg H : (0 : ℝ) ≤ H) 4]
  have hR0 : 0 ≤ 9 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) := by positivity
  have hpos : |(q : ℝ) * ((k : ℝ) + 1 / 2) - 2 ^ n * p₂| ≤
      q / 2 + 9 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) := by
    rcases lt_or_ge ((2 : ℝ) ^ n * p₂) ((q : ℝ) * k) with hlt | hge
    · have hv := hfar_bound ((q : ℝ) * k - 2 ^ n * p₂) (by linarith) (fun x hx0 hxk => by
        have hb := (cell_bounds hx0 hxk).1
        have h1 : (k : ℝ) ≤ 2 ^ n * x := by rw [div_le_iff₀ hp] at hb; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hqR.le
        rw [abs_of_nonneg (by linarith)]
        linarith)
      rw [abs_le]; constructor <;> linarith
    · rcases le_or_gt ((2 : ℝ) ^ n * p₂) ((q : ℝ) * (k + 1)) with hle | hgt
      · rw [abs_le]; constructor <;> linarith
      · have hv := hfar_bound (2 ^ n * p₂ - (q : ℝ) * (k + 1)) (by linarith) (fun x hx0 hxk => by
          have hb := (cell_bounds hx0 hxk).2
          have h1 : 2 ^ n * x ≤ (k : ℝ) + 1 := by rw [lt_div_iff₀ hp] at hb; linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hqR.le
          rw [abs_of_nonpos (by linarith)]
          linarith)
        rw [abs_le]; constructor <;> linarith
  -- `|p₂| ≤ 2 q`
  have hR : 9 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) ≤ 9 / 64 * 2 ^ n := by
    rw [div_le_iff₀ hE3]; nlinarith
  have hk1 : (k : ℝ) + 1 ≤ 2 ^ n := by
    have : k + 1 ≤ 2 ^ n := hk
    exact_mod_cast this
  have hpos' := abs_le.mp hpos
  have hp2lo : (-1 : ℝ) < p₂ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hqR.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
      mul_le_mul_of_nonneg_left hc hp.le]
  have hp2hi : (p₂ : ℝ) < q + 1 := by
    by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hp.le, mul_le_mul_of_nonneg_left hk1 hqR.le]
  have hp2lo' : -1 < p₂ := by exact_mod_cast hp2lo
  have hp2hi' : p₂ < (q : ℤ) + 1 := by exact_mod_cast hp2hi
  refine ⟨q, p₂, p₂ ^ 2 - p₁ * q, hq, hq12, ?_, hD, ?_, ⟨p₁, by ring⟩, hpos⟩
  · rw [abs_le]; constructor <;> omega
  · push_cast; rw [← hAD]; exact hDE

/-! ## The count of normals -/

open Classical in
/-- The triples `(q, p₂, D)` with `1 ≤ q ≤ Q`, `|p₂| ≤ 2 q`, `1 ≤ |D| ≤ c q`, `q ∣ p₂² − D`. -/
noncomputable def normalSet (Q : ℕ) (c : ℝ) : Finset (ℕ × ℤ × ℤ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.Icc (-(2 * Q : ℤ)) (2 * Q)) ×ˢ
      (Finset.Icc (-⌊c * Q⌋) ⌊c * Q⌋)).filter
    fun ν => |ν.2.1| ≤ 2 * (ν.1 : ℤ) ∧ 1 ≤ |ν.2.2| ∧ (|ν.2.2| : ℝ) ≤ c * ν.1 ∧
      (ν.1 : ℤ) ∣ ν.2.1 ^ 2 - ν.2.2

/-- **Leaf D: the count of normals.**  Dyadic in `q`: for `q ∈ [2^j, 2^(j+1))` there are at most
`9·2^j` values of `p₂` and `c 2^(j+2)` of `D`; each pair has at most `T` divisors `q` unless
`D = p₂²` (then at most `2^j`).  So the block weighs `≤ c 2^(j+2) (9T + 1)`, and the sum over
`j` is `≤ 8 (9T + 1) c Q`. -/
theorem normal_sum_le (Q T M : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hM : 4 * (Q : ℝ) ^ 2 + c * Q ≤ M)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ M → m.divisors.card ≤ T) :
    ∑ ν ∈ normalSet Q c, (1 : ℝ) / ν.1 ≤ 8 * (9 * T + 1) * c * Q := by
  classical
  have hmemN : ∀ ν ∈ normalSet Q c, (1 ≤ ν.1 ∧ ν.1 ≤ Q) ∧ |ν.2.1| ≤ 2 * (ν.1 : ℤ) ∧
      1 ≤ |ν.2.2| ∧ |(ν.2.2 : ℝ)| ≤ c * ν.1 ∧ (ν.1 : ℤ) ∣ ν.2.1 ^ 2 - ν.2.2 := by
    intro ν hν
    unfold normalSet at hν
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hν
    exact ⟨hν.1.1, hν.2⟩
  rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
  · have he : normalSet Q c = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro ν hν
      have := (hmemN ν hν).1
      omega
    rw [he, Finset.sum_empty]
    positivity
  -- one dyadic block of `q`
  have hblock : ∀ j : ℕ, (((normalSet Q c).filter fun ν => Nat.log 2 ν.1 = j).card : ℝ) ≤
      c * 2 ^ (2 * j + 2) * (9 * T + 1) := by
    intro j
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = c * 2 ^ (j + 1) := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    have hfl : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
    obtain ⟨Ds, hDs⟩ : ∃ Ds : Finset ℤ, Ds = (Finset.Icc (-⌊y⌋) ⌊y⌋).filter (· ≠ 0) :=
      ⟨_, rfl⟩
    obtain ⟨Ps, hPs⟩ : ∃ Ps : Finset ℤ, Ps = Finset.Icc (-(2 ^ (j + 2) : ℤ)) (2 ^ (j + 2)) :=
      ⟨_, rfl⟩
    obtain ⟨Nj, hNj⟩ : ∃ Nj : Finset (ℕ × ℤ × ℤ),
        Nj = (normalSet Q c).filter fun ν => Nat.log 2 ν.1 = j := ⟨_, rfl⟩
    rw [← hNj]
    have hNjS : ∀ ν ∈ Nj, ν ∈ normalSet Q c := by
      intro ν hν; rw [hNj, Finset.mem_filter] at hν; exact hν.1
    have hfact : ∀ ν ∈ Nj, 2 ^ j ≤ ν.1 ∧ ν.1 < 2 ^ (j + 1) ∧ ν.2.1 ∈ Ps ∧ ν.2.2 ∈ Ds := by
      intro ν hν
      rw [hNj, Finset.mem_filter] at hν
      obtain ⟨hνN, hlog⟩ := hν
      obtain ⟨⟨h1, -⟩, h2, h3, h4, -⟩ := hmemN ν hνN
      have hq0 : ν.1 ≠ 0 := by omega
      have hlo : 2 ^ j ≤ ν.1 := by rw [← hlog]; exact Nat.pow_log_le_self 2 hq0
      have hhi : ν.1 < 2 ^ (j + 1) := by
        rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      refine ⟨hlo, hhi, ?_, ?_⟩
      · rw [hPs, Finset.mem_Icc, ← abs_le]
        have : (ν.1 : ℤ) < 2 ^ (j + 1) := by exact_mod_cast hhi
        calc |ν.2.1| ≤ 2 * (ν.1 : ℤ) := h2
          _ ≤ 2 ^ (j + 2) := by rw [pow_succ]; linarith
      · rw [hDs, Finset.mem_filter, Finset.mem_Icc, ← abs_le]
        refine ⟨Int.le_floor.mpr ?_, fun h0 => by rw [h0] at h3; simp at h3⟩
        have : (ν.1 : ℝ) < 2 ^ (j + 1) := by exact_mod_cast hhi
        rw [Int.cast_abs, hy]
        calc |(ν.2.2 : ℝ)| ≤ c * ν.1 := h4
          _ ≤ c * 2 ^ (j + 1) := mul_le_mul_of_nonneg_left this.le hc
    have hcardNj : Nj.card = ∑ pd ∈ Ps ×ˢ Ds, (Nj.filter fun ν => (ν.2.1, ν.2.2) = pd).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro ν hν
      have := hfact ν (Finset.mem_coe.mp hν)
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨this.2.2.1, this.2.2.2⟩)
    have hfib : ∀ pd ∈ Ps ×ˢ Ds, (Nj.filter fun ν => (ν.2.1, ν.2.2) = pd).card ≤
        if pd.1 ^ 2 = pd.2 then 2 ^ j else T := by
      intro pd _
      have hinj : Set.InjOn (fun ν : ℕ × ℤ × ℤ => ν.1)
          ↑(Nj.filter fun ν => (ν.2.1, ν.2.2) = pd) := by
        intro ν hν μ hμ he
        rw [Finset.mem_coe, Finset.mem_filter] at hν hμ
        have e := hν.2.trans hμ.2.symm
        obtain ⟨a, b, d⟩ := ν
        obtain ⟨a', b', d'⟩ := μ
        simp only [Prod.mk.injEq] at e he
        simp only [Prod.mk.injEq]
        exact ⟨he, e.1, e.2⟩
      rw [← Finset.card_image_of_injOn hinj]
      split_ifs with hsq
      · calc _ ≤ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card := by
              apply Finset.card_le_card
              intro q hq
              obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hq
              have := hfact ν (Finset.mem_filter.mp hν).1
              exact Finset.mem_Ico.mpr ⟨this.1, this.2.1⟩
          _ = 2 ^ j := by rw [Nat.card_Ico, pow_succ]; omega
      · rcases (Nj.filter fun ν => (ν.2.1, ν.2.2) = pd).eq_empty_or_nonempty with he | ⟨ν₀, hν₀⟩
        · rw [he, Finset.image_empty, Finset.card_empty]; exact Nat.zero_le _
        obtain ⟨hν₀N, hν₀pd⟩ := Finset.mem_filter.mp hν₀
        obtain ⟨⟨-, hQ⟩, h2, -, h4, -⟩ := hmemN ν₀ (hNjS ν₀ hν₀N)
        have hp2 : ν₀.2.1 = pd.1 := by rw [← hν₀pd]
        have hd2 : ν₀.2.2 = pd.2 := by rw [← hν₀pd]
        have hne : pd.1 ^ 2 - pd.2 ≠ 0 := sub_ne_zero.mpr hsq
        have hm1 : 1 ≤ (pd.1 ^ 2 - pd.2).natAbs := Int.natAbs_pos.mpr hne
        have hmM : (pd.1 ^ 2 - pd.2).natAbs ≤ M := by
          have hqQR : (ν₀.1 : ℝ) ≤ Q := by exact_mod_cast hQ
          have hpR : |(ν₀.2.1 : ℝ)| ≤ 2 * Q := by
            have : ((|ν₀.2.1| : ℤ) : ℝ) ≤ ((2 * (ν₀.1 : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
            push_cast at this
            linarith
          have hDR : |(ν₀.2.2 : ℝ)| ≤ c * Q := h4.trans (mul_le_mul_of_nonneg_left hqQR hc)
          have key : |(ν₀.2.1 : ℝ) ^ 2 - ν₀.2.2| ≤ M := by
            calc _ ≤ |(ν₀.2.1 : ℝ) ^ 2| + |(ν₀.2.2 : ℝ)| := abs_sub _ _
              _ ≤ 4 * (Q : ℝ) ^ 2 + c * Q := by
                rw [abs_pow]
                have : |(ν₀.2.1 : ℝ)| ^ 2 ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpR 2
                nlinarith
              _ ≤ M := hM
          have : (((pd.1 ^ 2 - pd.2).natAbs : ℤ) : ℝ) ≤ M := by
            rw [Int.natCast_natAbs, Int.cast_abs, ← hp2, ← hd2]
            push_cast
            exact key
          exact_mod_cast this
        calc _ ≤ (pd.1 ^ 2 - pd.2).natAbs.divisors.card := by
              apply Finset.card_le_card
              intro q hq
              obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hq
              obtain ⟨hνN, hνpd⟩ := Finset.mem_filter.mp hν
              obtain ⟨-, -, -, -, h5⟩ := hmemN ν (hNjS ν hνN)
              rw [Nat.mem_divisors]
              refine ⟨?_, Nat.one_le_iff_ne_zero.mp hm1⟩
              have h6 : (ν.1 : ℤ) ∣ pd.1 ^ 2 - pd.2 := by rw [← hνpd]; exact h5
              exact Int.natCast_dvd.mp h6
          _ ≤ T := hT _ hm1 hmM
    have hsq : ((Ps ×ˢ Ds).filter fun pd => pd.1 ^ 2 = pd.2).card ≤ Ds.card := by
      apply Finset.card_le_card_of_injOn (fun pd => pd.1)
      · intro pd hpd
        dsimp only
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpd
        obtain ⟨⟨-, hD⟩, hsq⟩ := hpd
        rw [hDs, Finset.mem_filter, Finset.mem_Icc, ← abs_le] at hD
        rw [Finset.mem_coe, hDs, Finset.mem_filter, Finset.mem_Icc, ← abs_le]
        obtain ⟨hD1, hne⟩ := hD
        have hp0 : pd.1 ≠ 0 := by
          intro h0; apply hne; rw [← hsq, h0]; simp
        have habs : |pd.1| ≤ |pd.2| := by
          rw [← hsq, abs_pow]
          have := Int.one_le_abs hp0
          nlinarith
        exact ⟨habs.trans hD1, hp0⟩
      · intro pd hpd pd' hpd' he
        rw [Finset.mem_coe, Finset.mem_filter] at hpd hpd'
        have e1 := hpd.2
        have e2 := hpd'.2
        obtain ⟨a, b⟩ := pd
        obtain ⟨a', b'⟩ := pd'
        simp only at e1 e2 he
        subst he
        rw [← e1, ← e2]
    have hS : (Nj.card : ℝ) ≤ T * (Ps.card * Ds.card) + 2 ^ j * Ds.card := by
      have h1 : Nj.card ≤ ∑ pd ∈ Ps ×ˢ Ds, (if pd.1 ^ 2 = pd.2 then 2 ^ j else T) := by
        rw [hcardNj]; exact Finset.sum_le_sum hfib
      have h2 : ∑ pd ∈ Ps ×ˢ Ds, (if pd.1 ^ 2 = pd.2 then 2 ^ j else T) ≤
          T * (Ps ×ˢ Ds).card + 2 ^ j * ((Ps ×ˢ Ds).filter fun pd => pd.1 ^ 2 = pd.2).card := by
        calc _ ≤ ∑ pd ∈ Ps ×ˢ Ds, (T + if pd.1 ^ 2 = pd.2 then 2 ^ j else 0) :=
              Finset.sum_le_sum fun pd _ => by split_ifs <;> simp
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter,
                Finset.sum_const, smul_eq_mul]
              ring
      have h4 : Nj.card ≤ T * (Ps.card * Ds.card) + 2 ^ j * Ds.card := by
        refine h1.trans (h2.trans ?_)
        rw [Finset.card_product]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hsq) _
      exact_mod_cast h4
    have hDcard : (Ds.card : ℝ) ≤ 2 * y := by
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-⌊y⌋) ⌊y⌋ := Finset.mem_Icc.mpr ⟨by omega, hfl⟩
      have e1 : Ds = (Finset.Icc (-⌊y⌋) ⌊y⌋).erase 0 := by rw [hDs]; exact Finset.filter_ne' _ _
      have e2 : Ds.card + 1 = (Finset.Icc (-⌊y⌋) ⌊y⌋).card := by
        rw [e1]; exact Finset.card_erase_add_one h0mem
      rw [Int.card_Icc] at e2
      have e3 : ((Ds.card : ℕ) : ℤ) = 2 * ⌊y⌋ := by omega
      have e4 : (Ds.card : ℝ) = 2 * (⌊y⌋ : ℝ) := by exact_mod_cast e3
      rw [e4]
      linarith [Int.floor_le y]
    have hPcard : (Ps.card : ℝ) ≤ 9 * 2 ^ j := by
      have e : ((Ps.card : ℕ) : ℤ) = 2 * 2 ^ (j + 2) + 1 := by
        rw [hPs, Int.card_Icc]
        have h4 : (0 : ℤ) < 2 ^ (j + 2) := by positivity
        omega
      have e' : (Ps.card : ℝ) = 2 * 2 ^ (j + 2) + 1 := by exact_mod_cast e
      rw [e']
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have e2 : (2 : ℝ) ^ (j + 2) = 4 * 2 ^ j := by ring
      linarith
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    calc (Nj.card : ℝ) ≤ T * (Ps.card * Ds.card) + 2 ^ j * Ds.card := hS
      _ ≤ T * (9 * 2 ^ j * (2 * y)) + 2 ^ j * (2 * y) := by gcongr
      _ = c * 2 ^ (2 * j + 2) * (9 * T + 1) := by rw [hy]; ring
  -- the dyadic sum
  have hsplit : ∑ ν ∈ normalSet Q c, (1 : ℝ) / ν.1 =
      ∑ j ∈ Finset.range (Nat.log 2 Q + 1),
        ∑ ν ∈ (normalSet Q c).filter (fun ν => Nat.log 2 ν.1 = j), (1 : ℝ) / ν.1 := by
    refine (Finset.sum_fiberwise_of_maps_to (g := fun ν : ℕ × ℤ × ℤ => Nat.log 2 ν.1)
      (fun ν hν => ?_) _).symm
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (hmemN ν hν).1.2
  have hblk : ∀ j, ∑ ν ∈ (normalSet Q c).filter (fun ν => Nat.log 2 ν.1 = j), (1 : ℝ) / ν.1 ≤
      c * 2 ^ (j + 2) * (9 * T + 1) := by
    intro j
    have h1 : ∀ ν ∈ (normalSet Q c).filter (fun ν => Nat.log 2 ν.1 = j),
        (1 : ℝ) / ν.1 ≤ 1 / 2 ^ j := by
      intro ν hν
      rw [Finset.mem_filter] at hν
      have hq0 : ν.1 ≠ 0 := by have := (hmemN ν hν.1).1.1; omega
      have h2 : 2 ^ j ≤ ν.1 := by rw [← hν.2]; exact Nat.pow_log_le_self 2 hq0
      have h3 : (2 : ℝ) ^ j ≤ ν.1 := by exact_mod_cast h2
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
    calc _ ≤ ∑ ν ∈ (normalSet Q c).filter (fun ν => Nat.log 2 ν.1 = j), (1 : ℝ) / 2 ^ j :=
          Finset.sum_le_sum h1
      _ = (((normalSet Q c).filter (fun ν => Nat.log 2 ν.1 = j)).card : ℝ) / 2 ^ j := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ c * 2 ^ (2 * j + 2) * (9 * T + 1) / 2 ^ j :=
          div_le_div_of_nonneg_right (hblock j) (by positivity)
      _ = c * 2 ^ (j + 2) * (9 * T + 1) := by
          rw [div_eq_iff (by positivity)]; ring
  have hJ : 2 ^ Nat.log 2 Q ≤ Q := Nat.pow_log_le_self 2 (by omega)
  have hJR : (2 : ℝ) ^ Nat.log 2 Q ≤ Q := by exact_mod_cast hJ
  rw [hsplit]
  calc _ ≤ ∑ j ∈ Finset.range (Nat.log 2 Q + 1), c * 2 ^ (j + 2) * (9 * T + 1) :=
        Finset.sum_le_sum fun j _ => hblk j
    _ = 4 * c * (9 * T + 1) * ∑ j ∈ Finset.range (Nat.log 2 Q + 1), (2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ = 4 * c * (9 * T + 1) * (2 ^ (Nat.log 2 Q + 1) - 1) := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
    _ ≤ 8 * (9 * T + 1) * c * Q := by
        have hc9 : 0 ≤ c * (9 * T + 1) := by positivity
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left hJR hc9]

open Classical in
/-- The cells of depth `n` holding at least `E` polynomials. -/
noncomputable def bigCells (H n E : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n)).filter fun k => E ≤ (cellPolys H n k).card

/-- **The union count.**  The cells with `s ≥ E ≥ E₁` number at most
`2^22 (9T + 1) H⁶ / (2^n E³)`, no count near the Cantor set. -/
theorem bigCells_card_le {H n E T : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hE : E₁ H n ≤ E)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 577 * H ^ 4 → m.divisors.card ≤ T) :
    ((bigCells H n E).card : ℝ) ≤ 2 ^ 22 * (9 * T + 1) * (H : ℝ) ^ 6 / (2 ^ n * (E : ℝ) ^ 3) := by
  classical
  have hE7 : 7 ≤ E := le_trans (Nat.le_add_left 7 _) hE
  have hE7R : (7 : ℝ) ≤ E := by exact_mod_cast hE7
  have hE3 : (0 : ℝ) < (E : ℝ) - 3 := by linarith
  have hE2 : (0 : ℝ) < (E : ℝ) - 2 := by linarith
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hp1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hnorm : ∀ k ∈ bigCells H n E, ∃ ν : ℕ × ℤ × ℤ, 0 < ν.1 ∧
      ((E : ℝ) - 2) * ν.1 ≤ 12 * (H : ℝ) ^ 2 ∧ |ν.2.1| ≤ 2 * (ν.1 : ℤ) ∧ ν.2.2 ≠ 0 ∧
      ((E : ℝ) - 3) * |(ν.2.2 : ℝ)| * 2 ^ n ≤ 69 * (H : ℝ) ^ 2 * ν.1 ∧
      (ν.1 : ℤ) ∣ ν.2.1 ^ 2 - ν.2.2 ∧
      |(ν.1 : ℝ) * ((k : ℝ) + 1 / 2) - 2 ^ n * ν.2.1| ≤
        ν.1 / 2 + 9 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) := by
    intro k hk
    rw [bigCells, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨q, p₂, D, h1, h2, h3, h4, h5, h6, h7⟩ := big_cell_normal hn hk.1 hE hk.2
    exact ⟨(q, p₂, D), h1, h2, h3, h4, h5, h6, h7⟩
  choose! ν hν using hnorm
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌊12 * (H : ℝ) ^ 2 / ((E : ℝ) - 2)⌋₊ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 69 * (H : ℝ) ^ 2 / (2 ^ n * ((E : ℝ) - 3)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hQR : (Q : ℝ) ≤ 12 * (H : ℝ) ^ 2 / ((E : ℝ) - 2) := by
    rw [hQ]; exact Nat.floor_le (by positivity)
  have hmaps : ∀ k ∈ bigCells H n E, ν k ∈ normalSet Q c := by
    intro k hk
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hν k hk
    have hqR : (0 : ℝ) < (ν k).1 := by exact_mod_cast h1
    have hqQ : (ν k).1 ≤ Q := by
      rw [hQ]; apply Nat.le_floor
      rw [le_div_iff₀ hE2]; linarith
    have hqQR : ((ν k).1 : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hDc : |((ν k).2.2 : ℝ)| ≤ c * (ν k).1 := by
      rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hDQ : |(ν k).2.2| ≤ ⌊c * Q⌋ := by
      apply Int.le_floor.mpr
      rw [Int.cast_abs]
      exact hDc.trans (mul_le_mul_of_nonneg_left hqQR hc0)
    have hpQ : |(ν k).2.1| ≤ 2 * (Q : ℤ) := by
      have : ((ν k).1 : ℤ) ≤ Q := by exact_mod_cast hqQ
      linarith
    unfold normalSet
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨h1, hqQ⟩, abs_le.mp hpQ, abs_le.mp hDQ⟩, h3, Int.one_le_abs h4, hDc, h6⟩
  -- the fibres
  have hfib : ∀ μ ∈ normalSet Q c, (((bigCells H n E).filter fun k => ν k = μ).card : ℝ) ≤
      42 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) * (1 / μ.1) := by
    intro μ _
    rcases ((bigCells H n E).filter fun k => ν k = μ).eq_empty_or_nonempty with he | ⟨k₀, hk₀⟩
    · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨hk₀B, hk₀μ⟩ := Finset.mem_filter.mp hk₀
    obtain ⟨h1, h2, -⟩ := hν k₀ hk₀B
    rw [hk₀μ] at h1 h2
    have hqR : (0 : ℝ) < μ.1 := by exact_mod_cast h1
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 9 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := by rw [hR]; positivity
    have hmem : ∀ k ∈ (bigCells H n E).filter (fun k => ν k = μ),
        (2 ^ n * μ.2.1 - μ.1 - R) / μ.1 ≤ (k : ℝ) ∧
          (k : ℝ) ≤ (2 ^ n * μ.2.1 - μ.1 - R) / μ.1 + (μ.1 + 2 * R) / μ.1 := by
      intro k hk
      obtain ⟨hkB, hkμ⟩ := Finset.mem_filter.mp hk
      obtain ⟨-, -, -, -, -, -, h7⟩ := hν k hkB
      rw [hkμ, ← hR, abs_le] at h7
      constructor
      · rw [div_le_iff₀ hqR]; linarith
      · rw [← add_div, le_div_iff₀ hqR]; linarith
    have hsep : ∀ i ∈ (bigCells H n E).filter (fun k => ν k = μ),
        ∀ j ∈ (bigCells H n E).filter (fun k => ν k = μ), i ≠ j → (1 : ℝ) ≤ |(i : ℝ) - j| := by
      intro i _ j _ hij
      have h0 : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
      have h1 : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs h0
      have h2 : (1 : ℝ) ≤ ((|(i : ℤ) - j| : ℤ) : ℝ) := by exact_mod_cast h1
      rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h2
      exact h2
    have hcard := card_le_of_gap ((bigCells H n E).filter fun k => ν k = μ) (fun k => (k : ℝ))
      one_pos (by positivity) hmem hsep
    have e : ((μ.1 : ℝ) + 2 * R) / μ.1 / 1 + 1 = 2 + 2 * R / μ.1 := by
      field_simp; ring
    rw [e] at hcard
    have h2' : 2 ≤ 24 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) * (1 / μ.1) := by
      rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
      nlinarith
    have h3' : 2 * R / μ.1 = 18 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) * (1 / μ.1) := by
      rw [hR]; field_simp; ring
    calc _ ≤ 2 + 2 * R / μ.1 := hcard
      _ ≤ 24 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) * (1 / μ.1) +
          18 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) * (1 / μ.1) := by rw [h3']; linarith
      _ = 42 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) * (1 / μ.1) := by ring
  -- the sum over normals
  have hcardsum : ((bigCells H n E).card : ℝ) =
      ∑ μ ∈ normalSet Q c, (((bigCells H n E).filter fun k => ν k = μ).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ν) (t := normalSet Q c)
      (fun k hk => Finset.mem_coe.mpr (hmaps k (Finset.mem_coe.mp hk)))]
    push_cast
    rfl
  have hsum1 := Finset.sum_le_sum hfib
  rw [← Finset.mul_sum] at hsum1
  have hQ5 : (Q : ℝ) ≤ 12 * (H : ℝ) ^ 2 / 5 :=
    hQR.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  have hc' : c ≤ 69 * (H : ℝ) ^ 2 / 4 := by
    rw [hc]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    nlinarith
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hM : 4 * (Q : ℝ) ^ 2 + c * Q ≤ ((577 * H ^ 4 : ℕ) : ℝ) := by
    have a1 : (Q : ℝ) ^ 2 ≤ (12 * (H : ℝ) ^ 2 / 5) ^ 2 := pow_le_pow_left₀ hQ0 hQ5 2
    have a2 : c * Q ≤ (69 * (H : ℝ) ^ 2 / 4) * (12 * (H : ℝ) ^ 2 / 5) :=
      mul_le_mul hc' hQ5 hQ0 (by positivity)
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg H : (0 : ℝ) ≤ H) 4]
  have hns := normal_sum_le Q T (577 * H ^ 4) hc0 hM hT
  have hcQ : c * Q ≤ 69 * (H : ℝ) ^ 2 / (2 ^ n * ((E : ℝ) - 3)) * (12 * (H : ℝ) ^ 2 / ((E : ℝ) - 2)) := by
    rw [hc]; exact mul_le_mul_of_nonneg_left hQR (by positivity)
  have hcube : (E : ℝ) ^ 3 ≤ 8 * (((E : ℝ) - 3) ^ 2 * ((E : ℝ) - 2)) := by
    have h1 : (E : ℝ) / 2 ≤ (E : ℝ) - 3 := by linarith
    have h2 : (E : ℝ) / 2 ≤ (E : ℝ) - 2 := by linarith
    have h3 : ((E : ℝ) / 2) ^ 2 ≤ ((E : ℝ) - 3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 := mul_le_mul h3 h2 (by positivity) (by positivity)
    nlinarith
  have hT0 : (0 : ℝ) ≤ 9 * T + 1 := by positivity
  have step1 : ((bigCells H n E).card : ℝ) ≤
      42 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) * (8 * (9 * T + 1) * (69 * (H : ℝ) ^ 2 /
        (2 ^ n * ((E : ℝ) - 3)) * (12 * (H : ℝ) ^ 2 / ((E : ℝ) - 2)))) := by
    rw [hcardsum]
    refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc _ ≤ 8 * (9 * T + 1) * c * Q := hns
      _ = 8 * (9 * T + 1) * (c * Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcQ (by positivity)
  have eL : 42 * (H : ℝ) ^ 2 / ((E : ℝ) - 3) * (8 * (9 * T + 1) * (69 * (H : ℝ) ^ 2 /
        (2 ^ n * ((E : ℝ) - 3)) * (12 * (H : ℝ) ^ 2 / ((E : ℝ) - 2)))) =
      278208 * ((9 * T + 1) * (H : ℝ) ^ 6) / (2 ^ n * (((E : ℝ) - 3) ^ 2 * ((E : ℝ) - 2))) := by
    field_simp; ring
  rw [eL] at step1
  refine step1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hX : 0 ≤ (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * 2 ^ n := by positivity
  have hY : 0 ≤ (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 * 2 ^ n * (((E : ℝ) - 3) ^ 2 * ((E : ℝ) - 2)) := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hcube hX]

/-! ## Summing over the free cells -/

/-- **Layer cake.** -/
theorem layer_cake (S : Finset ℕ) (s : ℕ → ℕ) (E₀ B : ℕ) (hB : ∀ k ∈ S, s k ≤ B) :
    ∑ k ∈ S, s k ≤ E₀ * S.card + ∑ E ∈ Finset.Ioc E₀ B, (S.filter fun k => E ≤ s k).card := by
  have h1 : ∀ k ∈ S, s k ≤ E₀ + ((Finset.Ioc E₀ B).filter fun E => E ≤ s k).card := by
    intro k hk
    have : (Finset.Ioc E₀ B).filter (fun E => E ≤ s k) = Finset.Ioc E₀ (s k) := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans (hB k hk)⟩, h3⟩
    rw [this, Nat.card_Ioc]
    omega
  calc ∑ k ∈ S, s k ≤ ∑ k ∈ S, (E₀ + ((Finset.Ioc E₀ B).filter fun E => E ≤ s k).card) :=
        Finset.sum_le_sum h1
    _ = E₀ * S.card + ∑ k ∈ S, ((Finset.Ioc E₀ B).filter fun E => E ≤ s k).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = E₀ * S.card + ∑ E ∈ Finset.Ioc E₀ B, (S.filter fun k => E ≤ s k).card := by
        congr 1
        simp only [Finset.card_filter]
        exact Finset.sum_comm

theorem inv_cube_step {y : ℝ} (hy : 1 ≤ y) :
    1 / (y + 1) ^ 3 ≤ 1 / (2 * y ^ 2) - 1 / (2 * (y + 1) ^ 2) := by
  have hy0 : 0 < y := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (y + 1)) (show (0 : ℝ) ≤ 6 * y + 2 by linarith)]

theorem sum_inv_cube_le (E₀ B : ℕ) (h : 1 ≤ E₀) :
    ∑ E ∈ Finset.Ioc E₀ B, (1 : ℝ) / (E : ℝ) ^ 3 ≤ 1 / (E₀ : ℝ) ^ 2 := by
  have hE : (1 : ℝ) ≤ E₀ := by exact_mod_cast h
  have key : ∀ m : ℕ, ∑ E ∈ Finset.Ioc E₀ (E₀ + m), (1 : ℝ) / (E : ℝ) ^ 3 ≤
      1 / (2 * (E₀ : ℝ) ^ 2) - 1 / (2 * ((E₀ + m : ℕ) : ℝ) ^ 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega : E₀ ≤ E₀ + m)]
      have e : ((E₀ + m + 1 : ℕ) : ℝ) = ((E₀ + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e]
      have hy : (1 : ℝ) ≤ ((E₀ + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ E₀ + m by omega)
      have st := inv_cube_step hy
      linarith
  rcases le_or_gt B E₀ with hB | hB
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    positivity
  · obtain ⟨m, rfl⟩ : ∃ m, B = E₀ + m := ⟨B - E₀, by omega⟩
    have h1 := key m
    have h2 : 0 ≤ 1 / (2 * ((E₀ + m : ℕ) : ℝ) ^ 2) := by positivity
    have h3 : 1 / (2 * (E₀ : ℝ) ^ 2) ≤ 1 / (E₀ : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    linarith

/-- **The lattice count.**  For `16 H² ≤ 2^n`, a divisor bound `T` up to `577 H⁴` and
`E₀ ≥ E₁`: at most `2 (E₀ fib (n + 2) + 2^22 (9T + 1) H⁶ / (2^n E₀²))` exceptions. -/
theorem exceptions_le_lattice {H n T : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 577 * H ^ 4 → m.divisors.card ≤ T) {E₀ : ℕ} (hE₀ : E₁ H n ≤ E₀) :
    ((exceptions H).ncard : ℝ) ≤
      2 * (E₀ * Nat.fib (n + 2) + 2 ^ 22 * (9 * T + 1) * (H : ℝ) ^ 6 / (2 ^ n * (E₀ : ℝ) ^ 2)) := by
  classical
  have hA := exceptions_ncard_le_sum H n
  have hL := layer_cake (F n) (fun k => (cellPolys H n k).card) E₀ ((2 * H + 1) ^ 3)
    (fun k _ => cellPolys_card_le H n k)
  have hF : (F n).card = Nat.fib (n + 2) := TopFloor.card_F_eq n
  have hE1 : 1 ≤ E₀ :=
    le_trans (le_trans (by norm_num) (Nat.le_add_left 7 (768 * H ^ 3 / 2 ^ n))) hE₀
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hsum : (∑ E ∈ Finset.Ioc E₀ ((2 * H + 1) ^ 3),
      (((F n).filter fun k => E ≤ (cellPolys H n k).card).card : ℝ)) ≤
      2 ^ 22 * (9 * T + 1) * (H : ℝ) ^ 6 / (2 ^ n * (E₀ : ℝ) ^ 2) := by
    calc _ ≤ ∑ E ∈ Finset.Ioc E₀ ((2 * H + 1) ^ 3),
          (2 ^ 22 * (9 * T + 1) * (H : ℝ) ^ 6 / 2 ^ n) * (1 / (E : ℝ) ^ 3) := by
          apply Finset.sum_le_sum
          intro E hE
          have hE' : E₁ H n ≤ E := le_trans hE₀ (Finset.mem_Ioc.mp hE).1.le
          have hsub : ((F n).filter fun k => E ≤ (cellPolys H n k).card) ⊆ bigCells H n E := by
            intro k hk
            rw [Finset.mem_filter] at hk
            rw [bigCells, Finset.mem_filter, Finset.mem_range]
            exact ⟨(mem_F.mp hk.1).1, hk.2⟩
          have h1 : (((F n).filter fun k => E ≤ (cellPolys H n k).card).card : ℝ) ≤
              (bigCells H n E).card := by exact_mod_cast Finset.card_le_card hsub
          have h2 := bigCells_card_le hn hE' hT
          calc _ ≤ _ := h1
            _ ≤ _ := h2
            _ = _ := by rw [div_mul_div_comm, mul_one]
      _ = (2 ^ 22 * (9 * T + 1) * (H : ℝ) ^ 6 / 2 ^ n) *
          ∑ E ∈ Finset.Ioc E₀ ((2 * H + 1) ^ 3), (1 / (E : ℝ) ^ 3) := by rw [Finset.mul_sum]
      _ ≤ (2 ^ 22 * (9 * T + 1) * (H : ℝ) ^ 6 / 2 ^ n) * (1 / (E₀ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_inv_cube_le _ _ hE1) (by positivity)
      _ = _ := by rw [div_mul_div_comm, mul_one]
  have hnat : (exceptions H).ncard ≤ 2 * (E₀ * (F n).card + ∑ E ∈ Finset.Ioc E₀ ((2 * H + 1) ^ 3),
      ((F n).filter fun k => E ≤ (cellPolys H n k).card).card) :=
    hA.trans (Nat.mul_le_mul_left 2 hL)
  have hreal : ((exceptions H).ncard : ℝ) ≤ 2 * ((E₀ : ℝ) * (F n).card +
      ∑ E ∈ Finset.Ioc E₀ ((2 * H + 1) ^ 3),
        (((F n).filter fun k => E ≤ (cellPolys H n k).card).card : ℝ)) := by
    exact_mod_cast hnat
  rw [hF] at hreal
  linarith [hsum]

/-! ## The exponent -/

theorem pow40_le {a b : ℕ} (h : a ^ 40 ≤ b ^ 40) : a ≤ b :=
  (Nat.pow_le_pow_iff_left (by norm_num)).mp h

theorem cube_add_le (a b : ℕ) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have h : (0 : ℤ) ≤ 3 * ((a : ℤ) + b) * ((a : ℤ) - b) ^ 2 := by positivity
  have : ((a + b : ℕ) : ℤ) ^ 3 ≤ ((4 * (a ^ 3 + b ^ 3) : ℕ) : ℤ) := by push_cast; nlinarith
  exact_mod_cast this

set_option exponentiation.threshold 2000 in
/-- `F³ ≤ 2^18 H⁷` at depth `n` with `2^(4n) ≤ 2^28 H⁹`. -/
theorem expo_A4 {H n F : ℕ} (hH : 1 ≤ H) (hP1 : 2 ^ (4 * n) ≤ 2 ^ 28 * H ^ 9)
    (hP3 : F ^ 40 ≤ 2 ^ 40 * 2 ^ (28 * n)) : F ^ 3 ≤ 2 ^ 18 * H ^ 7 := by
  apply pow40_le
  calc (F ^ 3) ^ 40 = (F ^ 40) ^ 3 := by ring
    _ ≤ (2 ^ 40 * 2 ^ (28 * n)) ^ 3 := Nat.pow_le_pow_left hP3 3
    _ = 2 ^ 120 * (2 ^ (4 * n)) ^ 21 := by ring
    _ ≤ 2 ^ 120 * (2 ^ 28 * H ^ 9) ^ 21 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP1 21)
    _ = 2 ^ 708 * H ^ 189 := by ring
    _ ≤ 2 ^ 720 * H ^ 280 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
          (Nat.pow_le_pow_right hH (by norm_num))
    _ = (2 ^ 18 * H ^ 7) ^ 40 := by ring

set_option exponentiation.threshold 2000 in
/-- `H² F³ ≤ 2^(3n)` at depth `n` with `2^144 H^81 ≤ 2^(36n)`. -/
theorem expo_A5 {H n F : ℕ} (hH : 1 ≤ H) (hP2 : 2 ^ 144 * H ^ 81 ≤ 2 ^ (36 * n))
    (hP3 : F ^ 40 ≤ 2 ^ 40 * 2 ^ (28 * n)) : H ^ 2 * F ^ 3 ≤ 2 ^ (3 * n) := by
  apply pow40_le
  calc (H ^ 2 * F ^ 3) ^ 40 = H ^ 80 * (F ^ 40) ^ 3 := by ring
    _ ≤ H ^ 80 * (2 ^ 40 * 2 ^ (28 * n)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP3 3)
    _ = 2 ^ (84 * n) * (2 ^ 120 * H ^ 80) := by ring
    _ ≤ 2 ^ (84 * n) * (2 ^ 144 * H ^ 81) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
          (Nat.pow_le_pow_right hH (by norm_num)))
    _ ≤ 2 ^ (84 * n) * 2 ^ (36 * n) := Nat.mul_le_mul_left _ hP2
    _ = (2 ^ (3 * n)) ^ 40 := by ring

set_option exponentiation.threshold 2000 in
/-- The divisor term: `(9T + 1) F² ≤ 320 (C + 1) 577 H 2^n` once `T^40 ≤ (C + 1) 577 H⁴`. -/
theorem expo_A3 {H n F T C : ℕ} (hT1 : 1 ≤ T)
    (hTpow : T ^ 40 ≤ (C + 1) * (577 * H ^ 4))
    (hP1 : 2 ^ (4 * n) ≤ 2 ^ 28 * H ^ 9) (hP3 : F ^ 40 ≤ 2 ^ 40 * 2 ^ (28 * n)) :
    (9 * T + 1) * F ^ 2 ≤ 320 * ((C + 1) * 577) * H * 2 ^ n := by
  apply pow40_le
  have hA40 : (C + 1) * 577 ≤ ((C + 1) * 577) ^ 40 := Nat.le_self_pow (by norm_num) _
  have hc : 10 ^ 40 * 2 ^ 192 * ((C + 1) * 577) ≤ 10 ^ 40 * 2 ^ 200 * ((C + 1) * 577) ^ 40 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))) hA40
  calc ((9 * T + 1) * F ^ 2) ^ 40 = (9 * T + 1) ^ 40 * (F ^ 40) ^ 2 := by ring
    _ ≤ (10 * T) ^ 40 * (2 ^ 40 * 2 ^ (28 * n)) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 40) (Nat.pow_le_pow_left hP3 2)
    _ = 10 ^ 40 * 2 ^ 80 * T ^ 40 * 2 ^ (56 * n) := by ring
    _ ≤ 10 ^ 40 * 2 ^ 80 * ((C + 1) * (577 * H ^ 4)) * 2 ^ (56 * n) := by gcongr
    _ = 10 ^ 40 * 2 ^ 80 * ((C + 1) * 577) * H ^ 4 * (2 ^ (4 * n)) ^ 4 * 2 ^ (40 * n) := by ring
    _ ≤ 10 ^ 40 * 2 ^ 80 * ((C + 1) * 577) * H ^ 4 * (2 ^ 28 * H ^ 9) ^ 4 * 2 ^ (40 * n) := by
        gcongr
    _ = 10 ^ 40 * 2 ^ 192 * ((C + 1) * 577) * H ^ 40 * 2 ^ (40 * n) := by ring
    _ ≤ 10 ^ 40 * 2 ^ 200 * ((C + 1) * 577) ^ 40 * H ^ 40 * 2 ^ (40 * n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = (320 * ((C + 1) * 577) * H * 2 ^ n) ^ 40 := by ring

set_option exponentiation.threshold 2000 in
/-- The rank-three term: `(E₁ F)³ ≤ 4 (768³ + 343·2^18) H⁷`. -/
theorem expo_A1 {H n F : ℕ} (hA4 : F ^ 3 ≤ 2 ^ 18 * H ^ 7)
    (hA5 : H ^ 2 * F ^ 3 ≤ 2 ^ (3 * n)) :
    (E₁ H n * F) ^ 3 ≤ 4 * (768 ^ 3 + 343 * 2 ^ 18) * H ^ 7 := by
  have hE : E₁ H n * 2 ^ n ≤ 768 * H ^ 3 + 7 * 2 ^ n := by
    unfold E₁; rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have key : (E₁ H n * F) ^ 3 * 2 ^ (3 * n) ≤
      4 * (768 ^ 3 + 343 * 2 ^ 18) * H ^ 7 * 2 ^ (3 * n) := by
    calc (E₁ H n * F) ^ 3 * 2 ^ (3 * n) = (E₁ H n * 2 ^ n) ^ 3 * F ^ 3 := by ring
      _ ≤ (768 * H ^ 3 + 7 * 2 ^ n) ^ 3 * F ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hE 3)
      _ ≤ 4 * ((768 * H ^ 3) ^ 3 + (7 * 2 ^ n) ^ 3) * F ^ 3 :=
          Nat.mul_le_mul_right _ (cube_add_le _ _)
      _ = 4 * 768 ^ 3 * H ^ 7 * (H ^ 2 * F ^ 3) + 4 * 343 * 2 ^ (3 * n) * F ^ 3 := by ring
      _ ≤ 4 * 768 ^ 3 * H ^ 7 * 2 ^ (3 * n) + 4 * 343 * 2 ^ (3 * n) * (2 ^ 18 * H ^ 7) := by
          gcongr
      _ = 4 * (768 ^ 3 + 343 * 2 ^ 18) * H ^ 7 * 2 ^ (3 * n) := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

set_option exponentiation.threshold 2000 in
/-- **The lattice mark `7/3`.**  The exceptions of height `≤ H` number `O(H^(7/3))`: depth
`n = ⌈9h/4⌉ + 4`, the threshold `E₀ = E₁ + R` with `R` the least `r` with
`2^22 (9T + 1) H⁶ ≤ r³ fib (n + 2) 2^n`, and `exceptions_le_lattice`. -/
@[blueprint (title := "The exception count of the ruler is O(H^(7/3))")]
theorem sevenThirdsMark : SevenThirdsMark := by
  classical
  obtain ⟨C₄₀, hC₄₀⟩ := card_divisors_pow_le 40
  refine ⟨32 * (4 * (768 ^ 3 + 343 * 2 ^ 18)) +
    256 * (2 ^ 18 + 2 ^ 25 * (320 * ((C₄₀ + 1) * 577))), fun H => ?_⟩
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [exceptions_zero]; simp
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = Nat.log 2 H + 1 := ⟨_, rfl⟩
  have h1 : H ≤ 2 ^ h := by rw [hh]; exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have h2 : 2 ^ h ≤ 2 * H := by
    have := Nat.pow_log_le_self 2 (show H ≠ 0 by omega)
    rw [hh, pow_succ]; omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (9 * h + 3) / 4 + 4 := ⟨_, rfl⟩
  have hlo : 9 * h + 16 ≤ 4 * n := by omega
  have hhi : 4 * n ≤ 9 * h + 19 := by omega
  have hnH : 16 * H ^ 2 ≤ 2 ^ n := by
    calc 16 * H ^ 2 ≤ 16 * (2 ^ h) ^ 2 := by gcongr
      _ = 2 ^ (2 * h + 4) := by ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP1 : 2 ^ (4 * n) ≤ 2 ^ 28 * H ^ 9 := by
    calc 2 ^ (4 * n) ≤ 2 ^ (9 * h + 19) := Nat.pow_le_pow_right (by norm_num) hhi
      _ = 2 ^ 19 * (2 ^ h) ^ 9 := by ring
      _ ≤ 2 ^ 19 * (2 * H) ^ 9 := by gcongr
      _ = 2 ^ 28 * H ^ 9 := by ring
  have hP2 : 2 ^ 144 * H ^ 81 ≤ 2 ^ (36 * n) := by
    calc 2 ^ 144 * H ^ 81 ≤ 2 ^ 144 * (2 ^ h) ^ 81 := by gcongr
      _ = (2 ^ (9 * h + 16)) ^ 9 := by ring
      _ ≤ (2 ^ (4 * n)) ^ 9 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hlo) 9
      _ = 2 ^ (36 * n) := by ring
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = Nat.fib (n + 2) := ⟨_, rfl⟩
  have hP3 : F ^ 40 ≤ 2 ^ 40 * 2 ^ (28 * n) := by
    have h10 := fib_pow_ten_le n
    rw [← hF] at h10
    calc F ^ 40 = (F ^ 10) ^ 4 := by ring
      _ ≤ (1024 * 128 ^ n) ^ 4 := Nat.pow_le_pow_left h10 4
      _ = 2 ^ 40 * 2 ^ (28 * n) := by
        rw [mul_pow, ← pow_mul, show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul,
          show 7 * (n * 4) = 28 * n by ring]
        norm_num
  have hF1 : 1 ≤ F := by rw [hF]; exact Nat.fib_pos.mpr (by omega)
  -- the divisor bound up to `577 H⁴`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 577 * H ^ 4 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]; have : 1 ≤ H ^ 4 := Nat.one_le_pow _ _ hH; omega
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (Finset.Icc 1 M).sup fun m => m.divisors.card := ⟨_, rfl⟩
  have hTb : ∀ m : ℕ, 1 ≤ m → m ≤ 577 * H ^ 4 → m.divisors.card ≤ T := by
    intro m hm1 hm2
    have hmem : m ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hm1, by rw [hM]; exact hm2⟩
    rw [hT]
    exact Finset.le_sup (f := fun m => m.divisors.card) hmem
  have hT1 : 1 ≤ T := by
    have := hTb 1 le_rfl (by rw [← hM]; exact hM1)
    simpa using this
  have hTpow : T ^ 40 ≤ (C₄₀ + 1) * (577 * H ^ 4) := by
    obtain ⟨m, hm, hmT⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 M)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩ (fun m => m.divisors.card)
    rw [hT, hmT]
    have hm' := Finset.mem_Icc.mp hm
    calc m.divisors.card ^ 40 ≤ C₄₀ * m := hC₄₀ m (by omega)
      _ ≤ (C₄₀ + 1) * (577 * H ^ 4) := by rw [← hM]; exact Nat.mul_le_mul (by omega) hm'.2
  -- the threshold
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = 2 ^ 22 * (9 * T + 1) * H ^ 6 := ⟨_, rfl⟩
  have hex : ∃ r : ℕ, 1 ≤ r ∧ X ≤ r ^ 3 * F * 2 ^ n := by
    refine ⟨X + 1, by omega, ?_⟩
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    calc X ≤ X + 1 := by omega
      _ ≤ (X + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      _ = (X + 1) ^ 3 * 1 * 1 := by ring
      _ ≤ (X + 1) ^ 3 * F * 2 ^ n := by gcongr
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = Nat.find hex := ⟨_, rfl⟩
  have hRspec := Nat.find_spec hex
  rw [← hRdef] at hRspec
  obtain ⟨hR1, hRX⟩ := hRspec
  have hRmin : 2 ≤ R → (R - 1) ^ 3 * F * 2 ^ n < X := by
    intro h2R
    have := Nat.find_min hex (show R - 1 < Nat.find hex by omega)
    push Not at this
    exact this (by omega)
  have hE₀ : E₁ H n ≤ E₁ H n + R := Nat.le_add_right _ _
  have hcount := exceptions_le_lattice hnH hTb hE₀
  rw [← hF] at hcount
  have hXR : 2 ^ 22 * (9 * (T : ℝ) + 1) * (H : ℝ) ^ 6 / (2 ^ n * ((E₁ H n + R : ℕ) : ℝ) ^ 2) ≤
      (R : ℝ) * F := by
    have hXR' : (X : ℝ) ≤ (R : ℝ) ^ 3 * F * 2 ^ n := by exact_mod_cast hRX
    rw [hX] at hXR'
    push_cast at hXR'
    have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    have hRE : (R : ℝ) ≤ ((E₁ H n + R : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left R (E₁ H n)
    rw [div_le_iff₀ (by positivity)]
    have hsq : (R : ℝ) ^ 2 ≤ ((E₁ H n + R : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hRE 2
    have hRF : 0 ≤ (R : ℝ) * F * 2 ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq hRF]
  have hreal : ((exceptions H).ncard : ℝ) ≤ 2 * (E₁ H n : ℝ) * F + 4 * (R : ℝ) * F := by
    have e : ((E₁ H n + R : ℕ) : ℝ) * F = (E₁ H n : ℝ) * F + (R : ℝ) * F := by push_cast; ring
    linarith [hcount, hXR, e]
  have hnat : (exceptions H).ncard ≤ 2 * E₁ H n * F + 4 * R * F := by exact_mod_cast hreal
  have hA4 := expo_A4 hH hP1 hP3
  have hA5 := expo_A5 hH hP2 hP3
  have hA1 := expo_A1 (n := n) hA4 hA5
  have hA3 := expo_A3 (C := C₄₀) hT1 hTpow hP1 hP3
  have hRF : (R * F) ^ 3 ≤ (2 ^ 18 + 2 ^ 25 * (320 * ((C₄₀ + 1) * 577))) * H ^ 7 := by
    have key : (R * F) ^ 3 * 2 ^ n ≤ F ^ 3 * 2 ^ n + 8 * X * F ^ 2 := by
      rcases Nat.lt_or_ge R 2 with hR2 | hR2
      · have : R = 1 := by omega
        rw [this, one_mul]; exact Nat.le_add_right _ _
      · have h1' := (hRmin hR2).le
        have h8 : R ^ 3 ≤ 8 * (R - 1) ^ 3 := by
          have : R ≤ 2 * (R - 1) := by omega
          calc R ^ 3 ≤ (2 * (R - 1)) ^ 3 := Nat.pow_le_pow_left this 3
            _ = 8 * (R - 1) ^ 3 := by ring
        calc (R * F) ^ 3 * 2 ^ n = R ^ 3 * F * 2 ^ n * F ^ 2 := by ring
          _ ≤ 8 * (R - 1) ^ 3 * F * 2 ^ n * F ^ 2 := by gcongr
          _ = 8 * ((R - 1) ^ 3 * F * 2 ^ n) * F ^ 2 := by ring
          _ ≤ 8 * X * F ^ 2 := by gcongr
          _ ≤ F ^ 3 * 2 ^ n + 8 * X * F ^ 2 := Nat.le_add_left _ _
    have hXF : 8 * X * F ^ 2 ≤ 2 ^ 25 * (320 * ((C₄₀ + 1) * 577)) * H ^ 7 * 2 ^ n := by
      rw [hX]
      calc 8 * (2 ^ 22 * (9 * T + 1) * H ^ 6) * F ^ 2 =
            2 ^ 25 * H ^ 6 * ((9 * T + 1) * F ^ 2) := by ring
        _ ≤ 2 ^ 25 * H ^ 6 * (320 * ((C₄₀ + 1) * 577) * H * 2 ^ n) :=
            Nat.mul_le_mul_left _ hA3
        _ = 2 ^ 25 * (320 * ((C₄₀ + 1) * 577)) * H ^ 7 * 2 ^ n := by ring
    have hF3 : F ^ 3 * 2 ^ n ≤ 2 ^ 18 * H ^ 7 * 2 ^ n := Nat.mul_le_mul_right _ hA4
    have hall : (R * F) ^ 3 * 2 ^ n ≤
        (2 ^ 18 + 2 ^ 25 * (320 * ((C₄₀ + 1) * 577))) * H ^ 7 * 2 ^ n := by
      calc _ ≤ F ^ 3 * 2 ^ n + 8 * X * F ^ 2 := key
        _ ≤ 2 ^ 18 * H ^ 7 * 2 ^ n + 2 ^ 25 * (320 * ((C₄₀ + 1) * 577)) * H ^ 7 * 2 ^ n :=
            Nat.add_le_add hF3 hXF
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hall (by positivity)
  calc (exceptions H).ncard ^ 3 ≤ (2 * E₁ H n * F + 4 * R * F) ^ 3 := Nat.pow_le_pow_left hnat 3
    _ ≤ 4 * ((2 * E₁ H n * F) ^ 3 + (4 * R * F) ^ 3) := cube_add_le _ _
    _ = 32 * (E₁ H n * F) ^ 3 + 256 * (R * F) ^ 3 := by ring
    _ ≤ 32 * (4 * (768 ^ 3 + 343 * 2 ^ 18) * H ^ 7) +
        256 * ((2 ^ 18 + 2 ^ 25 * (320 * ((C₄₀ + 1) * 577))) * H ^ 7) := by gcongr
    _ = _ := by ring

end NormalNumbers.BorelClass.LatticeAssembly
