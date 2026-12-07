/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveQuadPools
import NormalNumbers.SqrtTwoRoutes.TwoBlockQuadBound

/-!
# Six additions to E14 are necessary below `256`; the sharp ceiling is twelve

Read `FiveQuadPools.lean` and `TwoBlockQuadBound.lean`.

Nine more two-block witnesses rule out covering the five pools of `FiveQuadPools` with one
representative from each.

* **`any_menu`**, **`six_extra_bad`**, **`six_extra`**: if every multiplier is below `256`, a
  universal guarantee of twelve recurrent four-bit words in one multiple needs at least SIX
  distinct multipliers outside E14, even over badly approximable irrationals.  Zeros, even
  multipliers and repeats are included.
* `twelve_ceiling`: the existing Kempner bound specialized to the whole range `m < 256`: some
  irrational has at most twelve recurrent four-bit words in every such multiple.

**Weight.**  A lower bound on the uniform method only; no positive menu is built here, and nothing
here concerns `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SixQuadPools
open NormalNumbers RecurrentComplexity SchmidtGames TwoBlockQuadBound
open FiveQuadPools (pool forcesBad)
private abbrev menu := KempnerWidthProfile.menu

private def layout : Fin 9 → Blocks
  | 0 => ⟨19,1025,1026,by decide,by decide⟩
  | 1 => ⟨17,513,514,by decide,by decide⟩
  | 2 => ⟨18,76105,76106,by decide,by decide⟩
  | 3 => ⟨23,12291,12294,by decide,by decide⟩
  | 4 => ⟨17,3591,3598,by decide,by decide⟩
  | 5 => ⟨20,348841,348842,by decide,by decide⟩
  | 6 => ⟨15,257,258,by decide,by decide⟩
  | 7 => ⟨16,65019,65022,by decide,by decide⟩
  | _ => ⟨21,366171,366283,by decide,by decide⟩

private def masks : ℕ → Array ℕ
  | 1 => #[279,279,1588,4427,20875,1588,279,59520,14948]
  | 3 => #[4427,4427,59584,791,1335,59520,4427,53896,4447]
  | 5 => #[1335,1335,31432,53643,4958,26296,1335,60576,63882]
  | 43 => #[7527,8038,61080,279,31718,22462,15972,26300,1335]
  | 53 => #[9595,10106,6511,54175,32666,26043,11896,24244,20895]
  | 61 => #[58779,59290,32488,31207,65252,7796,61112,23991,32472]
  | 67 => #[4959,14175,23470,4959,60640,1846,30171,64458,31468]
  | 69 => #[1846,1846,4447,54219,54174,58778,7542,28408,14175]
  | 75 => #[7030,15988,53707,20895,53643,64200,32500,12122,15215]
  | 81 => #[1846,1846,4447,54219,21407,53916,9598,32484,14964]
  | 85 => #[1846,1588,11360,53643,1335,22462,11360,11892,0]
  | 93 => #[28598,28340,53896,23478,14686,53643,27872,12150,54154]
  | 101 => #[6014,7804,59068,56246,23038,30424,24292,16250,54718]
  | 103 => #[21450,31432,54154,10110,59100,1335,64200,4939,60576]
  | 113 => #[21406,23486,24300,6014,13663,65204,55726,31179,64938]
  | 117 => #[26554,28344,64136,57254,16222,63946,60576,7543,60640]
  | 121 => #[54174,55996,26527,16230,1847,1847,55980,14667,4447]
  | 123 => #[64458,64200,15722,23478,0,60640,59584,4959,64136]
  | 125 => #[59290,61112,6014,31654,31468,32436,60576,6519,10111]
  | 134 => #[4959,14175,23470,4959,60640,1846,30171,64458,31468]
  | 137 => #[1846,6014,20939,15178,23023,63132,6015,60640,32484]
  | 139 => #[16246,0,15972,10079,0,54175,23023,0,21951]
  | 141 => #[10110,15738,60576,30682,64200,58779,31179,0,0]
  | 149 => #[1588,7796,0,64458,23991,30622,8038,28408,4447]
  | 151 => #[32436,65204,28154,22462,6014,54175,0,0,64938]
  | 157 => #[26300,32504,0,32682,59100,0,64458,0,61176]
  | 162 => #[1846,1846,4447,54219,21407,53916,9598,32484,14964]
  | 167 => #[30396,59064,64200,59322,15996,32218,0,0,60854]
  | 169 => #[1588,9852,6519,64458,26047,21406,9852,11360,4447]
  | 170 => #[1846,1588,11360,53643,1335,22462,11360,11892,0]
  | 175 => #[65188,60576,21470,10111,31468,21407,0,0,0]
  | 181 => #[11892,11360,13659,0,60576,0,15976,5756,32472]
  | 187 => #[32484,27872,1846,6014,54175,15199,63882,0,13948]
  | 189 => #[61108,60640,63946,0,15215,53643,64200,5503,1335]
  | 191 => #[65188,60576,32488,0,64394,15734,0,0,0]
  | 197 => #[8062,24038,8046,63132,0,30622,0,32444,0]
  | 202 => #[6014,7804,59068,56246,23038,30424,24292,16250,54718]
  | 209 => #[12158,0,11896,30428,64172,62875,26558,28404,63947]
  | 213 => #[11896,27872,65256,63132,0,63946,27872,1588,31691]
  | 215 => #[32488,60640,0,1847,64458,15707,0,26558,10110]
  | 221 => #[28408,27872,1846,32436,20895,0,60576,1847,15980]
  | 227 => #[31690,63946,64200,1588,31691,14175,54238,0,16246]
  | 229 => #[24252,56996,60826,65188,6014,56246,64236,14206,63882]
  | 233 => #[28348,61116,28412,32484,8062,62875,61176,12150,0]
  | 235 => #[32488,60640,21470,8055,31691,23479,65256,6014,15223]
  | 237 => #[28408,60640,31690,0,0,63947,59584,1846,14175]
  | 241 => #[0,55726,59520,15996,32476,12150,56238,26075,60854]
  | 246 => #[64458,64200,15722,23478,0,60640,59584,4959,64136]
  | 253 => #[61112,60576,32488,65188,64394,8054,59520,1335,15215]
  | _ => #[]

private def flags : ℕ → ℕ
  | 1 => 511
  | 3 => 511
  | 5 => 511
  | 43 => 511
  | 53 => 511
  | 61 => 511
  | 67 => 511
  | 69 => 511
  | 75 => 511
  | 81 => 511
  | 85 => 255
  | 93 => 511
  | 101 => 511
  | 103 => 511
  | 113 => 511
  | 117 => 511
  | 121 => 511
  | 123 => 495
  | 125 => 511
  | 134 => 511
  | 137 => 511
  | 139 => 365
  | 141 => 127
  | 149 => 507
  | 151 => 319
  | 157 => 347
  | 162 => 511
  | 167 => 319
  | 169 => 511
  | 170 => 255
  | 175 => 63
  | 181 => 471
  | 187 => 383
  | 189 => 503
  | 191 => 55
  | 197 => 175
  | 202 => 511
  | 209 => 509
  | 213 => 495
  | 215 => 443
  | 221 => 479
  | 227 => 383
  | 229 => 511
  | 233 => 255
  | 235 => 511
  | 237 => 487
  | 241 => 510
  | 246 => 495
  | 253 => 511
  | _ => 0

private def mask (m : ℕ) (s : Fin 9) := (masks m)[s.val]?.getD 0
private def safe (s : Fin 9) (m : ℕ) := (flags m).testBit s.val
private def audit (m : ℕ) (s : Fin 9) : Bool :=
  !safe s m ||
    (decide (0 < m) && check (layout s) m (mask m s) && decide ((wordSet (mask m s)).card ≤ 11))

private theorem checked : ∀ m : Fin 256, ∀ s : Fin 9, audit m.val s = true := by decide +kernel
private theorem base : ∀ s : Fin 9, ∀ m ∈ menu, safe s m = true := by decide

private theorem capped (s : Fin 9) {m : ℕ} (hm : m<256) (hs : safe s m=true) :
    (recK ((m:ℝ)*y (layout s)) 4).card ≤ 11 := by
  have cert := checked ⟨m,hm⟩ s
  change audit m s=true at cert
  simp only [audit,hs,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at cert
  exact (bound cert.1.1 cert.1.2).trans cert.2

set_option maxRecDepth 4000 in
private theorem exhausted : ∀ a ∈ pool 0, ∀ b ∈ pool 1, ∀ c ∈ pool 2, ∀ d ∈ pool 3, ∀ e ∈ pool 4,
    (flags a &&& flags b &&& flags c &&& flags d &&& flags e) % 512 ≠ 0 := by decide +kernel

private theorem chooseBit : ∀ v : Fin 512, v.val ≠ 0 → ∃ s : Fin 9, v.val.testBit s.val = true := by
  decide +kernel

private theorem joint (f : Fin 5 → ℕ) (inPool : ∀ i, f i ∈ pool i) :
    ∃ s : Fin 9, ∀ i, safe s (f i)=true := by
  let v := flags (f 0) &&& flags (f 1) &&& flags (f 2) &&& flags (f 3) &&& flags (f 4)
  have nz : v%512 ≠ 0 := exhausted _ (inPool 0) _ (inPool 1) _ (inPool 2) _ (inPool 3) _ (inPool 4)
  obtain ⟨s,hs⟩ := chooseBit ⟨v%512,Nat.mod_lt _ (by decide)⟩ nz
  change (v % 2^9).testBit s.val = true at hs
  rw [Nat.testBit_mod_two_pow] at hs
  simp [v,Nat.testBit_and,s.isLt] at hs
  refine ⟨s,fun i => ?_⟩
  fin_cases i <;> simp only [safe] <;> tauto

/-- Below 256, even a guarantee restricted to badly approximable irrational inputs needs
six distinct multipliers outside the original E14 menu. -/
theorem six_extra_bad {A : List ℕ} (lim : ∀ m ∈ A, m<256) (force : forcesBad (A++menu)) :
    6 ≤ (A.toFinset \ menu.toFinset).card := by
  classical
  by_contra small
  have lim0 : ∀ m ∈ menu, m<256 := by decide
  have full : ∀ m ∈ A++menu, m<256 := by
    intro m h
    exact (List.mem_append.mp h).elim (lim m) (lim0 m)
  choose f hmem hp using FiveQuadPools.must_hit full force
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact Finset.disjoint_left.mp (FiveQuadPools.disjoint_pools i j ne) (hp i) (eq.symm ▸ hp j)
  have inc : Finset.univ.image f ⊆ A.toFinset \ menu.toFinset := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    have out : f i ∉ menu := fun h => FiveQuadPools.base_misses i _ h (hp i)
    exact Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr ((List.mem_append.mp (hmem i)).resolve_right out),
      fun h => out (List.mem_toFinset.mp h)⟩
  have card : (Finset.univ.image f).card = 5 := by simp [Finset.card_image_of_injective _ inj]
  have eq := Finset.eq_of_subset_of_card_le inc (by omega)
  obtain ⟨s,hs⟩ := joint f hp
  have bad := bad_y (layout s)
  obtain ⟨m,hm,large⟩ := force _ bad (BadEscape.irrational_of_bad bad)
  have safeM : safe s m=true := by
    by_cases h : m ∈ menu
    · exact base s m h
    · have extra : m ∈ A.toFinset \ menu.toFinset :=
        Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ((List.mem_append.mp hm).resolve_right h),
          fun mem => h (List.mem_toFinset.mp mem)⟩
      rw [←eq] at extra
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp extra
      exact hs i
  have bound' := capped s (full m hm) safeM
  omega

theorem six_extra {A : List ℕ} (lim : ∀ m ∈ A, m<256)
    (force : QuadExtensionControls.ForcesTwelve (A++KempnerWidthProfile.menu)) :
    6 ≤ (A.toFinset \ KempnerWidthProfile.menu.toFinset).card :=
  six_extra_bad lim (fun x _ hx => force x hx)

/-- The same six multipliers outside E14 are necessary even if E14 itself is omitted. -/
theorem any_menu {A : List ℕ} (lim : ∀ m ∈ A, m<256) (force : forcesBad A) :
    6 ≤ (A.toFinset \ KempnerWidthProfile.menu.toFinset).card := by
  apply six_extra_bad lim
  intro x bad hx
  obtain ⟨m,hm,hit⟩ := force x bad hx
  exact ⟨m,List.mem_append_left _ hm,hit⟩

/-- Any positive width-four certificate at twelve below 256 is automatically sharp. -/
theorem twelve_ceiling :
    ∃ x : ℝ, Irrational x ∧ ∀ (m : ℕ), m < 256 → (recK ((m:ℝ)*x) 4).card ≤ 12 := by
  refine ⟨DyadicLevels.K,KempnerWidthProfile.irrational_K,fun m hm => ?_⟩
  exact KempnerWidthProfile.uniform_cap (m:=m) (b:=8) (k:=4) hm (by decide)

end NormalNumbers.SqrtTwoRoutes.SixQuadPools
