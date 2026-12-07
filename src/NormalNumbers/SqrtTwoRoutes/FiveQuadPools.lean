/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.QuadExtensionControls

/-!
# Five disjoint multiplier pools below `256` that every twelve-word menu must hit

Read `QuadExtensionControls.lean`.

Five explicit badly approximable points, each built from adjacent equal-width blocks, give five
disjoint pools of multipliers `m < 256` (`witness`, `disjoint_pools`).  The witnesses include two
cycles from a second search, grouped into the consecutive width-17 blocks `88789` / `88790`.

* **`must_hit`**: a menu of multipliers below `256` that forces twelve recurrent four-bit words in
  one multiple for every badly approximable irrational hits all five pools.
* `base_misses`: the fourteen-multiple menu E14 misses all five.  **`five_extra_bad`**,
  **`five_extra`**: such a menu therefore needs at least five distinct multipliers outside E14.

**Weight.**  A lower bound on the uniform method.  It does not assume the positive E14 theorem and
does not refute twelve words on algebraic irrationals; each witness may depend on the missed pool.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveQuadPools
open NormalNumbers RecurrentComplexity DyadicLevels KempnerWidthProfile
open TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape
open DiophantineControl PowThreeCells PowThreeBridge SchmidtGames
open QuadExtensionControls (ForcesTwelve)

private def width (s : Fin 5) :=
  if s=0 then 11 else if s=1 then 13 else if s=2 then 13 else if s=3 then 17 else 15
private def first (s : Fin 5) :=
  if s=0 then 0 else if s=1 then 2729 else if s=2 then 1169 else if s=3 then 88789 else 4369
private def blocks (s : Fin 5) := [first s, first s+1]
private def pack (p u v w : ℕ) := 2^(2*p)*u+2^p*v+w
private def table0 : Array ℕ := #[
  1,279,279,4427,279,1335,4427,20875,279,791,1335,6503,4427,9563,20875,53643,
  279,279,791,4959,1335,1335,6503,22951,4427,4959,9563,14667,20875,26011,53643,53643,
  279,279,279,4447,791,1847,4959,21407,1335,1847,1335,7527,6503,11639,22951,55719,
  4427,4447,4959,4939,9563,9595,14667,31179,20875,21407,26011,31179,53643,58779,53643,53643,
  279,279,279,4447,279,1335,4447,20895,791,791,1847,7031,4959,10079,21407,54175,
  1335,1335,1847,6015,1335,1335,7527,23975,6503,7031,11639,14695,22951,28087,55719,55719,
  4427,4447,4447,4427,4959,6015,4939,21451,9563,10079,9595,15723,14667,11611,31179,63947,
  20875,20895,21407,21451,26011,26043,31179,31115,53643,54175,58779,63947,53643,58779,53643,53643,
  279,279,279,4447,279,1335,4447,20895,279,791,1335,6519,4447,9567,20895,53663,
  791,791,791,4959,1847,1847,7031,23479,4959,4959,10079,15199,21407,26527,54175,54175,
  1335,1335,1335,5503,1847,1847,6015,22463,1335,1847,1335,7527,7527,11639,23975,56743,
  6503,6519,7031,7023,11639,11639,14695,31207,22951,23479,28087,31207,55719,60855,55719,55719,
  4427,4447,4447,4427,4447,5503,4427,20939,4959,4959,6015,7023,4939,14171,21451,54219,
  9563,9567,10079,14171,9595,9595,15723,32235,14667,15199,11611,14667,31179,28123,63947,63947,
  20875,20895,20895,20939,21407,22463,21451,21387,26011,26527,26043,32235,31179,28123,31115,63883,
  53643,53663,54175,54219,58779,58811,63947,63883,53643,54175,58779,63947,53643,58779,53643,53643]
private def table1 : Array ℕ := #[
  1,1588,1588,59520,1588,26296,59520,1335,1588,53896,26296,9594,59520,5756,1335,60576,
  1588,59064,53896,1846,26296,53642,9594,11896,59520,1846,5756,59584,1335,28340,60576,1335,
  1588,59032,59064,9852,53896,54972,1846,55972,26296,58810,53642,22462,9594,53643,11896,11638,
  59520,9852,1846,59520,5756,26043,59584,6015,1335,64200,28340,9595,60576,7796,1335,60576,
  1588,59064,59032,1846,59064,58778,9852,61176,53896,1588,54972,64200,1846,28344,55972,1847,
  26296,53916,58810,30456,53642,22462,22462,55718,9594,61176,53643,5502,11896,53643,11638,11896,
  59520,1846,9852,59520,1846,30456,59520,1335,5756,64136,26043,14202,59584,6015,6015,60640,
  1335,61108,64200,1335,28340,63946,9595,11892,60576,1847,7796,60640,1335,28340,60576,1335,
  1588,59064,59064,9852,59032,54972,1846,61108,59064,59068,58778,55230,9852,58779,61176,11892,
  53896,59068,1588,64136,54972,26558,64200,55231,1846,53960,28344,10111,55972,32508,1847,56996,
  26296,58810,53916,26558,58810,54174,30456,28154,53642,22204,22462,63946,22462,28154,55718,22463,
  9594,54174,61176,14202,53643,32508,5502,55719,11896,60854,53643,16254,11638,53643,11896,11638,
  59520,9852,1846,59520,9852,26558,59520,10111,1846,64136,30456,9598,59520,5756,1335,60576,
  5756,58811,64136,6014,26043,63882,14202,11643,59584,6014,6015,59584,6015,28087,60640,6015,
  1335,61144,61108,10111,64200,57012,1335,64228,28340,58811,63946,24502,9595,63947,11892,11639,
  60576,11892,1847,60576,7796,26043,60640,8055,1335,65256,28340,9595,60576,7796,1335,60576]
private def table2 : Array ℕ := #[
  1,790,790,14920,790,11360,14920,59520,790,10078,11360,54174,14920,60640,59520,791,
  790,11610,10078,14694,11360,53896,54174,1847,14920,7030,60640,28376,59520,21406,791,14940,
  790,11360,11610,60576,10078,59294,14694,21407,11360,64200,53896,4959,54174,14667,1847,11892,
  14920,53642,7030,26558,60640,4959,28376,31460,59520,1846,21406,32488,791,11892,14940,59584,
  790,12126,11360,54174,11610,63946,60576,791,10078,15722,59294,11639,14694,59032,21407,6014,
  11360,64478,64200,31179,53896,4959,4959,11896,54174,32488,14667,55972,1847,28598,11892,31646,
  14920,60640,53642,791,7030,11643,26558,14956,60640,53643,4959,1846,28376,21470,31460,27872,
  59520,791,1846,15960,21406,15972,32488,59520,791,10078,11892,64478,14940,60640,59584,791,
  790,12126,12126,15222,11360,64200,54174,1846,11610,16254,63946,32488,60576,54175,791,12126,
  10078,15722,15722,60576,59294,59295,11639,21470,14694,60640,59032,54175,21407,11611,6014,15222,
  11360,58778,64478,10111,64200,4958,31179,27872,53896,59295,4959,64200,4959,15719,11896,64200,
  54174,12151,32488,56246,14667,61176,55972,54175,1847,31690,28598,14695,11892,53916,31646,1847,
  14920,15222,60640,28154,53642,31711,791,15960,7030,60640,11643,55718,26558,26527,14956,24502,
  60640,61144,53643,26527,4959,15179,1846,65252,28376,53643,21470,1847,31460,6014,27872,28376,
  59520,21407,791,14956,1846,27872,15960,59520,21406,10079,15972,54174,32488,61172,59520,21407,
  791,16254,10078,32230,11892,64136,64478,1847,14940,7030,60640,28380,59584,31711,791,14940]
private def table3 : Array ℕ := #[
  1,11360,11360,279,11360,6510,279,60576,11360,4427,6510,23212,279,31432,60576,1847,
  11360,4447,4427,59584,6510,21387,23212,5756,279,59584,31432,1846,60576,10110,1847,59520,
  11360,15718,4447,15976,4427,20895,59584,11642,6510,20939,21387,54175,23212,63882,5756,28408,
  279,23534,59584,4958,31432,54154,1846,58783,60576,21212,10110,64136,1847,26300,59520,11892,
  11360,279,15718,63982,4447,64164,15976,5503,4427,31432,20895,21212,59584,1846,11642,53663,
  6510,64200,20939,30682,21387,55230,54175,61080,23212,1846,63882,59068,5756,53896,28408,11892,
  279,60640,23534,1335,59584,15996,4958,55790,31432,10079,54154,61080,1846,65256,58783,6014,
  60576,5503,21212,64200,10110,26047,64136,22204,1847,59520,26300,1588,59520,11892,11892,279,
  11360,15726,279,60640,15718,4447,63982,32488,4447,23534,64164,1847,15976,63967,5503,60640,
  4427,21451,31432,8054,20895,64164,21212,1847,59584,11900,1846,60576,11642,11639,53663,11360,
  6510,4447,64200,15723,20939,31214,30682,7031,21387,63883,55230,32484,54175,4958,61080,4447,
  23212,64200,1846,11615,63882,21406,59068,60576,5756,10110,53896,11639,28408,53663,11892,15726,
  279,63974,60640,4427,23534,31432,1335,21451,59584,22462,15996,31135,4958,60890,55790,23534,
  31432,22463,10079,63883,54154,54972,61080,28340,1846,53642,65256,15996,58783,28408,6014,279,
  60576,32488,5503,63982,21212,791,64200,64200,10110,65002,26047,4958,64136,65022,22204,65256,
  1847,6015,59520,30682,26300,64136,1588,1847,59520,32488,11892,53663,11892,8062,279,60640]
private def table4 : Array ℕ := #[
  1,790,790,14920,790,11360,14920,59520,790,14170,11360,63882,14920,60576,59520,279,
  790,9566,14170,6518,11360,53960,63882,1335,14920,7526,60576,30424,59520,63947,279,4958,
  790,15976,9566,60576,14170,64136,6518,21451,11360,64136,53960,63911,63882,4427,1335,1846,
  14920,53662,7526,30424,60576,4447,30424,24228,59520,14175,63947,64228,279,1846,4958,31432,
  790,15976,15976,59520,9566,54218,60576,63883,14170,64934,64136,1335,6518,26526,21451,4958,
  11360,65256,64136,20895,53960,7527,63911,13948,63882,61144,4427,23478,1335,23276,1846,27872,
  14920,59520,53662,14171,7526,64415,30424,64180,60576,20875,4447,1846,30424,23478,24228,31432,
  59520,791,14175,7796,63947,13948,64228,59584,279,4958,1846,31432,4958,27872,31432,59520,
  790,14174,15976,63902,15976,65256,59520,791,9566,11638,54218,15198,60576,64200,63883,791,
  14170,11638,64934,15992,64136,63946,1335,15198,6518,65256,26526,60576,21451,63883,4958,14175,
  11360,64458,65256,60854,64136,6503,20895,11638,53960,54174,7527,21450,63911,1847,13948,15972,
  63882,15198,61144,60640,4427,26526,23478,64200,1335,15723,23276,63883,1846,14170,27872,64415,
  14920,60576,59520,9563,53662,60854,14171,5502,7526,53960,64415,7031,30424,23975,64180,15992,
  60576,64200,20875,54174,4447,16255,1846,32234,30424,63911,23478,14203,24228,65212,31432,64228,
  59520,53643,791,5502,14175,22462,7796,32488,63947,4959,13948,28340,64228,31452,59584,59584,
  279,791,4958,16219,1846,15972,31432,63883,4958,14202,27872,64458,31432,60576,59520,279]
private def table (s : Fin 5) :=
  if s=0 then table0 else if s=1 then table1 else if s=2 then table2 else if s=3 then table3
  else table4
private def mask (s : Fin 5) (m : ℕ) := (table s)[m]?.getD 0

/-- Membership is necessary to escape the corresponding badly approximable control.
Even multipliers are included; a single multiplier cannot belong to two pools. -/
def pool (s : Fin 5) : Finset ℕ :=
  if s=0 then {167,189,215,229,235}
  else if s=1 then {139,151,157,175,181,187}
  else if s=2 then {81,123,137,149,162,169,197,241,246,253}
  else if s=3 then {67,85,134,141,170,209,227,233,237}
  else {101,191,202,213,221}
private def wordSet (s : Fin 5) (m : ℕ) := (Finset.range 16).filter fun z => (mask s m).testBit z

private def check (s : Fin 5) (m : ℕ) :=
  let p := width s
  (blocks s).all fun u => (blocks s).all fun v => (blocks s).all fun w =>
  (List.range p).all fun r =>
    let a := m*pack p u v w
    let d := 2^(3*p-4-r)
    decide (a/d=(a+(m-1))/d) && (mask s m).testBit (a/d%16)

private noncomputable def B (s : Fin 5) := BadEight.badSelP (width s) (first s) (first s+1)
private noncomputable def y (s : Fin 5) := blockReal (width s) (B s)

private theorem pick (s : Fin 5) (j : ℕ) : B s j ∈ blocks s := by
  simpa [blocks,B] using BadEight.badSelP_cases (width s) (first s) (first s+1) j

private theorem sizes : ∀ s : Fin 5, 4 ≤ width s ∧ first s+3 ≤ 2^width s := by decide

private theorem bad_y (s : Fin 5) : y s ∈ Bad := by
  have hp := (sizes s).1
  simpa [y,B] using BadEight.bad_point (Q:=1) (j₀:=0) (p:=width s) (U:=first s) (U':=first s+1)
    (by decide) (by omega) (by omega)

private theorem splitWord (x : ℝ) (a b n : ℕ) :
    qk x (a+b) n = 2^b*qk x a n + qk x b (n+a) := by
  have e := EightBridge.floor_pow_split x n a b
  rw [← qk_cast,← qk_cast,← qk_cast] at e
  exact_mod_cast e

private theorem packed (s : Fin 5) (j : ℕ) :
    qk (y s) (3*width s) (width s*j) = pack (width s) (B s j) (B s (j+1)) (B s (j+2)) := by
  let p := width s
  have ⟨hp,hs⟩ := sizes s
  have fit (i : ℕ) : B s i+2 ≤ 2^p := by
    have h := pick s i
    simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at h
    dsimp [p]; omega
  have block (i : ℕ) : qk (y s) p (p*i) = B s i := by
    simpa [y,p] using BadComplexityControl.qk_block (show 1 ≤ p by dsimp [p]; omega) fit 0 0 i
  change qk (y s) (3*p) (p*j) = pack p _ _ _
  rw [show 3*p=p+2*p by omega,splitWord,block,show 2*p=p+p by omega,
    splitWord, show p*j+p=p*(j+1) by ring,block,show p*(j+1)+p=p*(j+2) by ring,block]
  unfold pack
  rw [show 2*p=p+p by omega]
  omega

private theorem block_bound {s : Fin 5} {m : ℕ} (pos : 0 < m) (chk : check s m=true) :
    (recK ((m:ℝ)*y s) 4).card ≤ (wordSet s m).card := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨small,recur⟩ := mem_recK.mp hz
  obtain ⟨n,_,rfl⟩ := recur 0
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr small,?_⟩
  let p := width s
  have hp : 4 ≤ p := (sizes s).1
  let j := n/p
  let r := n%p
  have hr : r < p := Nat.mod_lt _ (by omega)
  let a := m*pack p (B s j) (B s (j+1)) (B s (j+2))
  let d := 2^(3*p-4-r)
  have h₁ := List.all_eq_true.mp chk _ (pick s j)
  have h₂ := List.all_eq_true.mp h₁ _ (pick s (j+1))
  have h₃ := List.all_eq_true.mp h₂ _ (pick s (j+2))
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₃ r (List.mem_range.mpr hr))
  have he : a/d = (a+(m-1))/d := of_decide_eq_true h.1
  let c := cellQ m (y s) (p*j+3*p)
  have hc : c < m := cellQ_lt pos _ _
  have eq : (a+c)/d = a/d := le_antisymm
    ((Nat.div_le_div_right (show a+c ≤ a+(m-1) by omega)).trans he.ge)
    (Nat.div_le_div_right (by omega))
  have word := TrioMaskWords.qk_mul m (y s) (3*p) (p*j)
  rw [show qk (y s) (3*p) (p*j) = _ from packed s j] at word
  change qk ((m:ℝ)*y s) (3*p) (p*j) = (a+c)%2^(3*p) at word
  have mid := BadComplexityControl.qk_mid ((m:ℝ)*y s) (p*j) r 4 (3*p-4-r)
  rw [show r+4+(3*p-4-r)=3*p by omega,word] at mid
  have dv : 2^(4+(3*p-4-r)) ∣ (2:ℕ)^(3*p) := Nat.pow_dvd_pow _ (by omega)
  rw [Nat.mod_mod_of_dvd _ dv,pow_add,mul_comm (2^4),Nat.mod_mul_right_div_self] at mid
  change qk ((m:ℝ)*y s) 4 (p*j+r) = (a+c)/d%16 at mid
  rw [Nat.div_add_mod] at mid
  rw [mid,eq]
  exact h.2

private def audit (s : Fin 5) (m : ℕ) : Bool :=
  decide (m ∈ pool s) || (check s m && decide ((wordSet s m).card ≤ 11))

set_option maxRecDepth 4000 in
private theorem audit_ok : ∀ s : Fin 5, ∀ m : Fin 256, audit s m = true := by decide +kernel
private theorem zero_ok : (recK 0 4).card ≤ 11 := by
  have eq := exact_dictionary (m:=0) (b:=8) (by decide) (by decide : 0<4)
  have eq' : recK 0 4 = dictionary 0 8 4 := by simpa using eq
  rw [eq']; decide

/-- The five witnesses have bounded continued-fraction partial quotients. -/
theorem witness (s : Fin 5) : ∃ x : ℝ, x ∈ Bad ∧ Irrational x ∧ ∀ m < 256,
    m ∉ pool s → (recK ((m:ℝ)*x) 4).card ≤ 11 := by
  refine ⟨y s,bad_y s,BadEscape.irrational_of_bad (bad_y s),fun m hm outside => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · simpa using zero_ok
  have ok := audit_ok s ⟨m,hm⟩
  simp only [audit,decide_eq_false outside,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (block_bound pos ok.1).trans ok.2

def forcesBad (A : List ℕ) : Prop := ∀ x : ℝ, x ∈ Bad → Irrational x →
  ∃ m ∈ A, 12 ≤ (recK ((m:ℝ)*x) 4).card

/-- A menu confined to multipliers below 256 must hit all five disjoint pools. -/
theorem must_hit {A : List ℕ} (limit : ∀ m ∈ A, m<256) (force : forcesBad A)
    (i : Fin 5) : ∃ m ∈ A, m ∈ pool i := by
  obtain ⟨x,bad,hx,h⟩ := witness i
  obtain ⟨m,hm,hit⟩ := force x bad hx
  refine ⟨m,hm,?_⟩
  by_contra outside
  have := h m (limit m hm) outside
  omega

theorem disjoint_pools : ∀ i j : Fin 5, i≠j → Disjoint (pool i) (pool j) := by decide
theorem base_misses : ∀ i : Fin 5, ∀ m ∈ KempnerWidthProfile.menu, m ∉ pool i := by decide

/-- At least five distinct additions to E14 below 256 are necessary. -/
theorem five_extra_bad {A : List ℕ} (limit : ∀ m ∈ A, m<256)
    (force : forcesBad (A++KempnerWidthProfile.menu)) :
    5 ≤ (A.toFinset \ KempnerWidthProfile.menu.toFinset).card := by
  classical
  have baseLimit : ∀ m ∈ KempnerWidthProfile.menu, m<256 := by decide
  have fullLimit : ∀ m ∈ A++KempnerWidthProfile.menu, m<256 := by
    intro m h
    exact (List.mem_append.mp h).elim (limit m) (baseLimit m)
  choose f hmem hpool using must_hit fullLimit force
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact Finset.disjoint_left.mp (disjoint_pools i j ne) (hpool i) (eq.symm ▸ hpool j)
  have inc : Finset.univ.image f ⊆ A.toFinset \ KempnerWidthProfile.menu.toFinset := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    have out : f i ∉ KempnerWidthProfile.menu := fun h => base_misses i _ h (hpool i)
    exact Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr ((List.mem_append.mp (hmem i)).resolve_right out),
      fun h => out (List.mem_toFinset.mp h)⟩
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card inc

theorem five_extra {A : List ℕ} (limit : ∀ m ∈ A, m<256)
    (force : ForcesTwelve (A++KempnerWidthProfile.menu)) :
    5 ≤ (A.toFinset \ KempnerWidthProfile.menu.toFinset).card :=
  five_extra_bad limit (fun x _ hx => force x hx)

end NormalNumbers.SqrtTwoRoutes.FiveQuadPools
