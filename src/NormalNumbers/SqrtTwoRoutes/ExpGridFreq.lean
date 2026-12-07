/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpDyadicFreq

/-!
# Abstract grid frequency: a doubling orbit whose shadow is a complete translated grid

Read `../../../MAZE.md` (row "Dyadic roots of e: word frequencies on contiguous digit windows").

The counting half of `ExpDyadicFreq`, stated for any real `x`, base position `B₀`, step `E`,
grid size `G`, modulus `d` and numerator `P` with two hypotheses:

* `hgrid`: for every offset `u` and grid index `i < G` some `t < G` has
  `2^(u + E t) P ≡ (2^u P mod d) + i d (mod G d)`;
* `hshadow`: for `v < V`, `x 2^(B₀ + v) = 2^v P / (G d) + err` with `0 ≤ err ≤ 1/G`.

`grid_count` bounds the hits along one progression, `grid_block` on `K E G ≤ V` consecutive
positions.  Instances: the cutoff `3^H` (`ExpDyadicFreq`, proved directly) and every cutoff `j`
(`ExpPrefix`).
-/

namespace NormalNumbers.SqrtTwoRoutes.ExpGridFreq

open Finset NormalNumbers.SqrtTwoRoutes.ExpDyadic

/-- The orbit point at a grid sample: `fract U` with `U ∈ [i/G, (i+2)/G)`. -/
theorem grid_point (x : ℝ) (B₀ E G d P : ℕ) (hG : 0 < G) (hd : 0 < d) (u t i : ℕ)
    (hres : 2 ^ (u + E * t) * P % (G * d) = 2 ^ u * P % d + i * d) (err : ℝ) (he0 : 0 ≤ err)
    (he1 : err ≤ 1 / G)
    (hsh : x * 2 ^ (B₀ + (u + E * t)) = ((2 ^ (u + E * t) * P : ℕ) : ℝ) / (G * d) + err) :
    ∃ U : ℝ, (i : ℝ) / G ≤ U ∧ U < ((i : ℝ) + 2) / G ∧
      orbit 2 x (B₀ + u + E * t) = Int.fract U := by
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set r0 := 2 ^ u * P % d
  have hr0 : r0 < d := Nat.mod_lt _ hd
  set A := 2 ^ (u + E * t) * P
  have hr : (r0 : ℝ) / (G * d) < 1 / G := by
    rw [div_lt_div_iff₀ (by positivity) hG0]
    have : (r0 : ℝ) < d := by exact_mod_cast hr0
    nlinarith
  refine ⟨r0 / (G * d) + i / G + err, ?_, ?_, ?_⟩
  · have : (0 : ℝ) ≤ r0 / (G * d) := by positivity
    linarith
  · have : ((i : ℝ) + 2) / G = 1 / G + i / G + 1 / G := by ring
    linarith
  · rw [orbit, show B₀ + u + E * t = B₀ + (u + E * t) by ring]
    push_cast
    rw [hsh]
    have hdm : A = G * d * (A / (G * d)) + (r0 + i * d) := by
      rw [← hres]; exact (Nat.div_add_mod A (G * d)).symm
    have hcast : (A : ℝ) = (G : ℝ) * d * ((A / (G * d) : ℕ) : ℝ) + ((r0 + i * d : ℕ) : ℝ) := by
      exact_mod_cast hdm
    have hGd : (G : ℝ) * d ≠ 0 := by positivity
    have key : ((r0 + i * d : ℕ) : ℝ) / (G * d) = r0 / (G * d) + i / G := by
      push_cast; field_simp
    rw [hcast, add_div, mul_div_cancel_left₀ _ hGd, key, add_assoc, add_assoc,
      Int.fract_natCast_add, ← add_assoc]

open Classical in
/-- **Count along one progression** `B₀ + u + E t`, `t < G`: `G ≤ 2^|w| (k + 3)` and
`2^|w| k ≤ G + 4 · 2^|w|`. -/
theorem grid_count (x : ℝ) (B₀ E G d P V : ℕ) (hG : 0 < G) (hd : 0 < d)
    (hgrid : ∀ u i, i < G → ∃ t, t < G ∧ 2 ^ (u + E * t) * P % (G * d) = 2 ^ u * P % d + i * d)
    (hshadow : ∀ v, v < V → ∃ err : ℝ, 0 ≤ err ∧ err ≤ 1 / G ∧
      x * 2 ^ (B₀ + v) = ((2 ^ v * P : ℕ) : ℝ) / (G * d) + err)
    (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (u : ℕ) (hu : u + E * (G - 1) < V) :
    G ≤ 2 ^ w.length * (((range G).filter fun t => OccursAt 2 x w (B₀ + u + E * t)).card + 3) ∧
    2 ^ w.length * ((range G).filter fun t => OccursAt 2 x w (B₀ + u + E * t)).card
      ≤ G + 4 * 2 ^ w.length := by
  set p := 2 ^ w.length with hpdef
  set c := blockNatVal 2 w
  have hc : c < p := blockNatVal_lt 2 w hw
  have hp : 0 < p := by positivity
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  set occ := fun t => OccursAt 2 x w (B₀ + u + E * t)
  let τ : ℕ → ℕ := fun i => if h : i < G then Classical.choose (hgrid u i h) else 0
  have hτ : ∀ i, i < G → τ i < G ∧ 2 ^ (u + E * τ i) * P % (G * d) = 2 ^ u * P % d + i * d := by
    intro i hi
    simp only [τ, dif_pos hi]
    exact Classical.choose_spec (hgrid u i hi)
  have hinj : Set.InjOn τ (range G) := by
    intro i hi j hj hij
    have hi' := (hτ i (mem_range.1 hi)).2
    have hj' := (hτ j (mem_range.1 hj)).2
    rw [hij] at hi'
    have : i * d = j * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd this
  have himg : (range G).image τ = range G :=
    eq_of_subset_of_card_le (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        exact mem_range.2 (hτ i (mem_range.1 hi)).1)
      (by rw [card_image_of_injOn hinj])
  have hocc : ∀ i, i < G → ∃ U : ℝ, (i : ℝ) / G ≤ U ∧ U < ((i : ℝ) + 2) / G ∧
      (occ (τ i) ↔ Int.fract U ∈ Set.Ico ((c : ℝ) / p) (((c : ℝ) + 1) / p)) := by
    intro i hi
    obtain ⟨ht, hres⟩ := hτ i hi
    have hv : u + E * τ i < V := by
      have := Nat.mul_le_mul_left E (show τ i ≤ G - 1 by omega); omega
    obtain ⟨err, he0, he1, hsh⟩ := hshadow _ hv
    obtain ⟨U, hu1, hu2, horb⟩ := grid_point x B₀ E G d P hG hd u (τ i) i hres err he0 he1 hsh
    refine ⟨U, hu1, hu2, ?_⟩
    simp only [occ]
    rw [occursAt_iff_orbit_mem 2 le_rfl _ w hw, horb]
    simp only [p, c, Nat.cast_pow, Nat.cast_ofNat]
  have hcR : (c : ℝ) + 1 ≤ p := by exact_mod_cast hc
  constructor
  · -- lower bound
    set S := (range G).filter fun i => c * G ≤ i * p ∧ (i + 2) * p ≤ (c + 1) * G
    have hS : S.card ≤ ((range G).filter occ).card := by
      refine card_le_card_of_injOn τ (fun i hi => ?_) (hinj.mono (by
        intro i hi; exact (mem_filter.1 (mem_coe.1 hi)).1))
      obtain ⟨hiG, h1, h2⟩ := mem_filter.1 (mem_coe.1 hi)
      have hiG := mem_range.1 hiG
      refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (hτ i hiG).1, ?_⟩)
      obtain ⟨U, hu1, hu2, hiff⟩ := hocc i hiG
      have h1R : (c : ℝ) / p ≤ i / G := by
        rw [div_le_div_iff₀ hpR hGR]; exact_mod_cast h1
      have h2R : ((i : ℝ) + 2) / G ≤ ((c : ℝ) + 1) / p := by
        rw [div_le_div_iff₀ hGR hpR]; exact_mod_cast h2
      have hle1 : ((c : ℝ) + 1) / p ≤ 1 := by rw [div_le_one hpR]; exact hcR
      have hu0 : 0 ≤ U := le_trans (by positivity) hu1
      rw [hiff, Int.fract_eq_self.2 ⟨hu0, by linarith⟩]
      exact ⟨by linarith, by linarith⟩
    have hwin : (c + 1) * G ≤ c * G + p * (S.card + 3) :=
      window_lower G p (c * G) ((c + 1) * G) hp (by nlinarith)
    have e : (c + 1) * G = c * G + G := by ring
    have hm : p * (S.card + 3) ≤ p * (((range G).filter occ).card + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    show G ≤ p * (((range G).filter occ).card + 3)
    omega
  · -- upper bound
    set W := (range G).filter fun i => i * p < (c + 1) * G ∧ c * G < (i + 2) * p
    set Z := (range G).filter fun i => G ≤ i + 1
    have hZ : Z.card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      have := mem_filter.1 ha; have := mem_filter.1 hb
      have := mem_range.1 (mem_filter.1 ha).1; have := mem_range.1 (mem_filter.1 hb).1
      omega
    have hk : ((range G).filter occ).card ≤ W.card + Z.card := by
      calc ((range G).filter occ).card = (((range G).image τ).filter occ).card := by rw [himg]
        _ = (((range G).filter fun i => occ (τ i)).image τ).card := by rw [filter_image]
        _ ≤ ((range G).filter fun i => occ (τ i)).card := card_image_le
        _ ≤ (W ∪ Z).card := card_le_card (fun i hi => by
            obtain ⟨hiG, hoc⟩ := mem_filter.1 hi
            have hiG' := mem_range.1 hiG
            obtain ⟨U, hu1, hu2, hiff⟩ := hocc i hiG'
            have hu0 : 0 ≤ U := le_trans (by positivity) hu1
            by_cases hu : U < 1
            · rw [hiff, Int.fract_eq_self.2 ⟨hu0, hu⟩] at hoc
              obtain ⟨hc1, hc2⟩ := hoc
              refine mem_union_left _ (mem_filter.2 ⟨hiG, ?_, ?_⟩)
              · have : (i : ℝ) / G < ((c : ℝ) + 1) / p := by linarith
                rw [div_lt_div_iff₀ hGR hpR] at this; exact_mod_cast this
              · have : (c : ℝ) / p < ((i : ℝ) + 2) / G := by linarith
                rw [div_lt_div_iff₀ hpR hGR] at this; exact_mod_cast this
            · refine mem_union_right _ (mem_filter.2 ⟨hiG, ?_⟩)
              have : (1 : ℝ) < ((i : ℝ) + 2) / G := by linarith
              rw [one_lt_div hGR] at this
              have : G < i + 2 := by exact_mod_cast this
              omega)
        _ ≤ W.card + Z.card := card_union_le _ _
    have hwin : p * W.card + c * G ≤ (c + 1) * G + 3 * p :=
      window_upper G p (c * G) ((c + 1) * G) hp (by nlinarith)
    have e : (c + 1) * G = c * G + G := by ring
    have hm : p * ((range G).filter occ).card ≤ p * W.card + p :=
      by nlinarith
    show p * ((range G).filter occ).card ≤ G + 4 * p
    omega

open Classical in
/-- **Count on `K E G` consecutive positions** `B₀ + v`, `v < K E G ≤ V`:
`K E G ≤ 2^|w| (k + 3 K E)` and `2^|w| k ≤ K E (G + 4 · 2^|w|)`. -/
theorem grid_block (x : ℝ) (B₀ E G d P V : ℕ) (hG : 0 < G) (hd : 0 < d)
    (hgrid : ∀ u i, i < G → ∃ t, t < G ∧ 2 ^ (u + E * t) * P % (G * d) = 2 ^ u * P % d + i * d)
    (hshadow : ∀ v, v < V → ∃ err : ℝ, 0 ≤ err ∧ err ≤ 1 / G ∧
      x * 2 ^ (B₀ + v) = ((2 ^ v * P : ℕ) : ℝ) / (G * d) + err)
    (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (K : ℕ) (hK : K * (E * G) ≤ V) :
    K * (E * G) ≤ 2 ^ w.length *
        (((range (K * (E * G))).filter fun v => OccursAt 2 x w (B₀ + v)).card + 3 * (K * E)) ∧
    2 ^ w.length * ((range (K * (E * G))).filter fun v => OccursAt 2 x w (B₀ + v)).card
      ≤ K * E * (G + 4 * 2 ^ w.length) := by
  set p := 2 ^ w.length
  set occ := fun v => OccursAt 2 x w (B₀ + v)
  set g := fun k u => ((range G).filter fun t =>
    OccursAt 2 x w (B₀ + (u + k * (E * G)) + E * t)).card
  have htile : ((range (K * (E * G))).filter occ).card = ∑ k ∈ range K, ∑ u ∈ range E, g k u := by
    rw [card_filter, sum_range_mul_blocks]
    refine sum_congr rfl fun k _ => ?_
    rw [show E * G = G * E by ring, sum_range_mul_blocks, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp only [g, card_filter]
    refine sum_congr rfl fun t _ => ?_
    have e : B₀ + (k * (G * E) + (t * E + u)) = B₀ + (u + k * (E * G)) + E * t := by ring
    simp only [occ, e]
  have hone : ∀ k ∈ range K, ∀ u ∈ range E, G ≤ p * (g k u + 3) ∧ p * g k u ≤ G + 4 * p := by
    intro k hk u hu
    have hk := mem_range.1 hk; have hu := mem_range.1 hu
    refine grid_count x B₀ E G d P V hG hd hgrid hshadow w hw (u + k * (E * G)) ?_
    have h1 : E * (G - 1) + E = E * G := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hG]
    have h2 : (k + 1) * (E * G) ≤ K * (E * G) := Nat.mul_le_mul_right _ hk
    have h3 : (k + 1) * (E * G) = k * (E * G) + E * G := by ring
    omega
  rw [htile]
  constructor
  · have := sum_le_sum fun k hk => sum_le_sum fun u hu => (hone k hk u hu).1
    simp only [sum_const, card_range, smul_eq_mul, mul_add, ← mul_sum, sum_add_distrib] at this
    nlinarith [this]
  · have := sum_le_sum fun k hk => sum_le_sum fun u hu => (hone k hk u hu).2
    simp only [sum_const, card_range, smul_eq_mul, ← mul_sum] at this
    nlinarith [this]

end NormalNumbers.SqrtTwoRoutes.ExpGridFreq
