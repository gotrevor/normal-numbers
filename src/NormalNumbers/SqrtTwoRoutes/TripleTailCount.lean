/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TripleTailForcing

/-!
# Exactly `15323` inheriting classes modulo `951855`

Read `TripleTailForcing.lean`.

* `r15`, `r31`, `r2047`, `good`: local phase residues and local tests.
* **`crt_test`**: `test m` splits into independent tests modulo `15`, `31`, `2047`.
* `pack`, `unpack`, `bij`: the explicit CRT bijection.
* **`local_counts`** `= (7, 11, 199)` and **`class_count`**: `15323` residue classes of multipliers
  inherit eventual avoidance.

**Weight.**  The density of inheriting multipliers is `15323/951855`; counting only.
-/

namespace NormalNumbers.SqrtTwoRoutes.TripleTailCount
open TripleTailCatalog TripleTailForcing

def r15 : List ℕ := [1,2,4,5,8,10]
def r31 : List ℕ := [7,14,19,25,28]
def r2047 : List ℕ := [87,174,348,696,737,901,1067,1392,1474,1557,1802]

def good (q : ℕ) (rs : List ℕ) (m : ℕ) : Prop := ∀ r ∈ rs, 4*(m*r%q)<3*q
instance (q : ℕ) (rs : List ℕ) (m : ℕ) : Decidable (good q rs m) :=
  inferInstanceAs (Decidable (∀ r ∈ rs, _))

private theorem scale_good (q k m : ℕ) (rs : List ℕ) (hk : 0 < k) :
    good (q*k) (rs.map (·*k)) m ↔ good q rs (m%q) := by
  unfold good; simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  have one (r : ℕ) : (4*(m*(r*k)%(q*k)) < 3*(q*k)) ↔ 4*((m%q)*r%q)<3*q := by
    rw [←Nat.mul_assoc,Nat.mul_mod_mul_right,Nat.mul_mod (m%q) r,Nat.mod_mod,
      ←Nat.mul_mod m r,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_right hk
  exact forall_congr' fun r => imp_congr_right fun _ => one r

theorem crt_test (m : ℕ) : test m ↔
    good 15 r15 (m%15) ∧ good 31 r31 (m%31) ∧ good 2047 r2047 (m%2047) := by
  let l := [0]++r15.map (·*63457)++r31.map (·*30705)++r2047.map (·*465)
  have e : phases.Perm l := by decide +kernel
  have eq : test m ↔ good den l m :=
    ⟨fun h r hr => h r (e.mem_iff.mpr hr),fun h r hr => h r (e.mem_iff.mp hr)⟩
  rw [eq]
  have parts (q : ℕ) (a b : List ℕ) : good q (a++b) m ↔ good q a m ∧ good q b m := by
    simp [good,List.mem_append,or_imp,forall_and]
  dsimp only [l]
  simp only [parts]
  have z : good den [0] m := by norm_num [good,den]
  rw [and_iff_right z,show den=15*63457 by decide,scale_good 15 63457 _ _ (by decide),
    show 15*63457=31*30705 by decide,scale_good 31 30705 _ _ (by decide),
    show 31*30705=2047*465 by decide,scale_good 2047 465 _ _ (by decide)]
  exact and_assoc

private def unpack (s : Fin den) : Fin 15 × Fin 31 × Fin 2047 :=
  (⟨s.val%15,by omega⟩,⟨s.val%31,by omega⟩,⟨s.val%2047,by omega⟩)
private def pack (s : Fin 15 × Fin 31 × Fin 2047) : Fin den :=
  ⟨(824941*s.1.val+890445*s.2.1.val+188325*s.2.2.val)%den,Nat.mod_lt _ (by decide)⟩

private theorem inverse (s : Fin 15 × Fin 31 × Fin 2047) : unpack (pack s)=s := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := s
  apply Prod.ext
  · apply Fin.ext
    change ((824941*a+890445*b+188325*c)%951855)%15=a
    rw [Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 951855)]
    omega
  · apply Prod.ext
    · apply Fin.ext
      change ((824941*a+890445*b+188325*c)%951855)%31=b
      rw [Nat.mod_mod_of_dvd _ (by decide : 31 ∣ 951855)]
      omega
    · apply Fin.ext
      change ((824941*a+890445*b+188325*c)%951855)%2047=c
      rw [Nat.mod_mod_of_dvd _ (by decide : 2047 ∣ 951855)]
      omega

private theorem injective : Function.Injective unpack := by
  intro a b h
  have x : a.val ≡ b.val [MOD 15] := congrArg (fun v : Fin 15 × Fin 31 × Fin 2047 => v.1.val) h
  have y : a.val ≡ b.val [MOD 31] := congrArg (fun v : Fin 15 × Fin 31 × Fin 2047 => v.2.1.val) h
  have z : a.val ≡ b.val [MOD 2047] := congrArg (fun v : Fin 15 × Fin 31 × Fin 2047 => v.2.2.val) h
  have t := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 31)).mp ⟨x,y⟩
  have u := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (15*31) 2047)).mp ⟨t,z⟩
  change a.val%den=b.val%den at u
  exact Fin.ext (by simpa only [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using u)

private abbrev Small (q : ℕ) (rs : List ℕ) := {s : Fin q // good q rs s.val}

private def bij : {s : Fin den // test s.val} ≃ Small 15 r15 × Small 31 r31 × Small 2047 r2047 where
  toFun s := let h := (crt_test s.1.val).mp s.2
             (⟨(unpack s.1).1,h.1⟩,⟨(unpack s.1).2.1,h.2.1⟩,⟨(unpack s.1).2.2,h.2.2⟩)
  invFun s := by
    let t := (s.1.1,s.2.1.1,s.2.2.1)
    refine ⟨pack t,(crt_test _).mpr ?_⟩
    change good 15 r15 (unpack (pack t)).1.val ∧ good 31 r31 (unpack (pack t)).2.1.val ∧
      good 2047 r2047 (unpack (pack t)).2.2.val
    rw [inverse]; exact ⟨s.1.2,s.2.1.2,s.2.2.2⟩
  left_inv s := Subtype.ext (injective (inverse (unpack s.1)))
  right_inv s := by
    let t := (s.1.1,s.2.1.1,s.2.2.1)
    have e := inverse t
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst e)
    · apply Prod.ext
      · exact Subtype.ext (congrArg (fun z => z.2.1) e)
      · exact Subtype.ext (congrArg (fun z => z.2.2) e)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem local_counts : Fintype.card (Small 15 r15)=7 ∧ Fintype.card (Small 31 r31)=11 ∧
    Fintype.card (Small 2047 r2047)=199 := by decide +kernel

theorem class_count : Fintype.card {s : Fin den // test s.val}=15323 := by
  rw [Fintype.card_congr bij,Fintype.card_prod,Fintype.card_prod,
    local_counts.1,local_counts.2.1,local_counts.2.2]

end NormalNumbers.SqrtTwoRoutes.TripleTailCount
