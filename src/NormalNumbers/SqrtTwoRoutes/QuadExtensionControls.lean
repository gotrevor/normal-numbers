/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.KempnerWidthProfile
import NormalNumbers.SqrtTwoRoutes.BadEight
import NormalNumbers.SqrtTwoRoutes.BadComplexityControl

/-!
# Extending the fourteen Kempner multiples by one or two more never forces twelve words

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples") and `KempnerWidthProfile`.

* **`no_single`**: for every `a < 467` (even, zero and repeated inputs included), the menu
  `a :: menu` (`menu` = `KempnerWidthProfile.menu`, the fourteen multiples) does not force twelve
  recurrent four-bit words in one multiple for every irrational `x`.
* **`pair_options`**, **`no_two`**: the same for every `a, b < 256`.  Four sparse controls leave
  only `(151, 189)` and `(181, 189)`; a fifth control, blocks `1169, 1170` at width `13`, removes
  both.

The irrational witnesses may depend on the added multipliers; five explicit witnesses suffice.
**Weight.**  A control on the uniform method: the fourteen-multiple certificate cannot be pushed
to "one stream" by adding one or two small multipliers.  It says nothing about `√2` itself and is
independent of the positive E14 build.
-/

namespace NormalNumbers.SqrtTwoRoutes.QuadExtensionControls
open NormalNumbers RecurrentComplexity DyadicLevels KempnerWidthProfile
open TriplePin TwoFrequency PeriodicSound WindowedBlock FiveBitEscape
open DiophantineControl PowThreeCells PowThreeBridge SchmidtGames

abbrev menu := KempnerWidthProfile.menu

private def quad (m : ℕ) (e : ℤ) :=
  8*(bitZ m e).toNat + 4*(bitZ m (e-1)).toNat +
  2*(bitZ m (e-2)).toNat + (bitZ m (e-3)).toNat

private theorem decode : ∀ w : Fin 16,
    8*(bits 4 w.val 0).toNat+4*(bits 4 w.val 1).toNat+
    2*(bits 4 w.val 2).toNat+(bits 4 w.val 3).toNat = w.val := by decide

private def sparseWords (f m : ℕ) := (Finset.range 17).image (fun e : ℕ => quad (m*f) e)

private theorem sparse_bound {m f : ℕ} (h : m*f<2^13) :
    (recK ((m:ℝ)*((f:ℝ)*K)) 4).card ≤ (sparseWords f m).card := by
  rw [←mul_assoc,←Nat.cast_mul,exact_dictionary h (by decide : 0<4)]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hw,off⟩ := Finset.mem_filter.mp hw
  obtain ⟨e,he,ok⟩ := List.any_eq_true.mp off
  have get := List.all_eq_true.mp (show (List.range 4).all
    (fun j => bits 4 w j == bitZ (m*f) ((e:ℤ)-j)) = true from ok)
  have eqb (j : ℕ) (hj : j<4) : bits 4 w j = bitZ (m*f) ((e:ℤ)-j) :=
    beq_iff_eq.mp (get j (List.mem_range.mpr hj))
  apply Finset.mem_image.mpr
  refine ⟨e,Finset.mem_range.mpr (List.mem_range.mp he),?_⟩
  have d := decode ⟨w, Finset.mem_range.mp hw⟩
  dsimp only [Fin.val_mk] at d
  rw [eqb 0 (by decide),eqb 1 (by decide),eqb 2 (by decide),eqb 3 (by decide)] at d
  simpa [quad] using d

private def first (extra : Bool) : ℕ := if extra then 1169 else 2729
private def blocks (extra : Bool) : List ℕ := [first extra, first extra + 1]
private def pack (u v w : ℕ) := 2^26*u+2^13*v+w
private def blockMask (m : ℕ) : ℕ := match m with
  | 1 => 1588
  | 3 => 59520
  | 5 => 26296
  | 21 => 53642
  | 35 => 9852
  | 42 => 53642
  | 43 => 22462
  | 47 => 11638
  | 49 => 9852
  | 51 => 59520
  | 53 => 26043
  | 61 => 7796
  | 63 => 60576
  | 69 => 58778
  | 70 => 9852
  | 75 => 64200
  | 83 => 30456
  | 84 => 53642
  | 85 => 22462
  | 93 => 53643
  | 94 => 11638
  | 95 => 11896
  | 98 => 9852
  | 102 => 59520
  | 103 => 1335
  | 105 => 64136
  | 113 => 61108
  | 117 => 63946
  | 121 => 1847
  | 125 => 28340
  | 126 => 60576
  | 135 => 61108
  | 140 => 9852
  | 141 => 58779
  | 149 => 26558
  | 155 => 10111
  | 165 => 54174
  | 166 => 30456
  | 167 => 28154
  | 168 => 53642
  | 170 => 22462
  | 183 => 55719
  | 188 => 11638
  | 189 => 53643
  | 190 => 11896
  | 191 => 11638
  | 196 => 9852
  | 204 => 59520
  | 205 => 5756
  | 209 => 58811
  | 210 => 64136
  | 211 => 6014
  | 215 => 11643
  | 219 => 59584
  | 221 => 28087
  | 223 => 6015
  | 225 => 61144
  | 229 => 57012
  | 235 => 24502
  | 247 => 8055
  | 252 => 60576
  | 253 => 7796
  | 255 => 60576
  | 311 => 32504
  | 445 => 8055
  | _ => 0
private def extraMask : ℕ → ℕ
  | 1 => 790
  | 3 => 14920
  | 5 => 11360
  | 43 => 4959
  | 53 => 4959
  | 61 => 11892
  | 69 => 63946
  | 75 => 11639
  | 93 => 28598
  | 103 => 14956
  | 113 => 791
  | 117 => 15972
  | 121 => 10078
  | 125 => 60640
  | 151 => 21470
  | 181 => 61176
  | 189 => 53916
  | _ => 0
private def mask (extra : Bool) := if extra then extraMask else blockMask
private def blockCheck (extra : Bool) (m : ℕ) : Bool :=
  (blocks extra).all fun u => (blocks extra).all fun v => (blocks extra).all fun w =>
  (List.range 13).all fun r =>
    let a := m*pack u v w
    let d := 2^(35-r)
    decide (a/d=(a+(m-1))/d) && (mask extra m).testBit (a/d%16)

private def blocked (i : Fin 4) (m : ℕ) : Bool :=
  (match i.val with
   | 0 => 372885613151421666858219389922802646910004686715839064043666945662546035545679359881281468229978788527295139895119699771253641845461330427903
   | 1 => 89290035906509632308955261982438436775678136813952179012479123227439645372022592152031418205091709749008139467678590831838029585539280142335
   | 2 => 381046347099408706883062264419637862466368621591984183694029217740654998051309644472293263839650778658928599846792745100664021749671789592575
   | _ => 90854840536950861318665475986000566794209341935594290562770785948273079856855556897231266258995889248027350253472840885498450714558506 : ℕ).testBit m

private def fmul (i : Fin 4) : ℕ := if i=0 then 1 else if i=1 then 3 else 9
private def maskSet (extra : Bool) (m : ℕ) :=
  (Finset.range 16).filter (fun w => (mask extra m).testBit w)
private def audit (i : Fin 4) (m : ℕ) : Bool :=
  !blocked i m || (if i=3 then
    decide (0 < m) && blockCheck false m && decide ((maskSet false m).card ≤ 11)
    else decide (m*fmul i < 2^13 ∧ (sparseWords (fmul i) m).card ≤ 11))

private theorem audits : ∀ i : Fin 4, ∀ m : Fin 467, audit i m = true := by decide +kernel
private theorem audit_ok (i : Fin 4) (m : ℕ) (hm : m<467) : audit i m = true :=
  audits i ⟨m,hm⟩

private theorem splitWord (x : ℝ) (a b n : ℕ) :
    qk x (a+b) n = 2^b*qk x a n + qk x b (n+a) := by
  have e := EightBridge.floor_pow_split x n a b
  rw [← qk_cast,← qk_cast,← qk_cast] at e
  exact_mod_cast e

private noncomputable def selector (extra : Bool) :=
  BadEight.badSelP 13 (first extra) (first extra + 1)
private noncomputable def y (extra : Bool) := blockReal 13 (selector extra)
private theorem pick (extra : Bool) (j : ℕ) : selector extra j ∈ blocks extra := by
  simpa [blocks,selector] using BadEight.badSelP_cases 13 (first extra) (first extra + 1) j

private theorem packed (extra : Bool) (j : ℕ) :
    qk (y extra) 39 (13*j) =
      pack (selector extra j) (selector extra (j+1)) (selector extra (j+2)) := by
  have fit (i : ℕ) : selector extra i+2 ≤ 2^13 := by
    have h := pick extra i
    cases extra <;> simp [blocks,first] at h <;> omega
  have block (i : ℕ) : qk (y extra) 13 (13*i) = selector extra i := by
    simpa [y] using BadComplexityControl.qk_block (by decide : 1 ≤ 13) fit 0 0 i
  rw [show 39 = 13+26 by decide, splitWord, block, show 26 = 13+13 by decide,
    splitWord, show 13*j+13=13*(j+1) by ring,block,show 13*(j+1)+13=13*(j+2) by ring,block]
  unfold pack
  omega

private theorem block_bound {extra : Bool} {m : ℕ} (pos : 0 < m) (chk : blockCheck extra m=true) :
    (recK ((m:ℝ)*y extra) 4).card ≤ (maskSet extra m).card := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hsmall,recurs⟩ := mem_recK.mp hz
  obtain ⟨n,_,rfl⟩ := recurs 0
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hsmall,?_⟩
  let j := n/13
  let r := n%13
  have hr : r < 13 := Nat.mod_lt _ (by decide)
  let a := m*pack (selector extra j) (selector extra (j+1)) (selector extra (j+2))
  let d := 2^(35-r)
  have h₁ := List.all_eq_true.mp chk _ (pick extra j)
  have h₂ := List.all_eq_true.mp h₁ _ (pick extra (j+1))
  have h₃ := List.all_eq_true.mp h₂ _ (pick extra (j+2))
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₃ r (List.mem_range.mpr hr))
  have he : a/d = (a+(m-1))/d := of_decide_eq_true h.1
  let c := cellQ m (y extra) (13*j+39)
  have hlt : c < m := cellQ_lt pos _ _
  have eq : (a+c)/d = a/d := le_antisymm
    ((Nat.div_le_div_right (show a+c ≤ a+(m-1) by omega)).trans he.ge)
    (Nat.div_le_div_right (by omega))
  have word := TrioMaskWords.qk_mul m (y extra) 39 (13*j)
  rw [packed extra] at word
  change qk ((m:ℝ)*y extra) 39 (13*j) = (a+c)%2^39 at word
  have mid := BadComplexityControl.qk_mid ((m:ℝ)*y extra) (13*j) r 4 (35-r)
  rw [show r+4+(35-r)=39 by omega, word] at mid
  have dv : 2^(4+(35-r)) ∣ (2:ℕ)^39 := Nat.pow_dvd_pow _ (by omega)
  rw [Nat.mod_mod_of_dvd _ dv, pow_add, mul_comm (2^4), Nat.mod_mul_right_div_self] at mid
  change qk ((m:ℝ)*y extra) 4 (13*j+r) = (a+c)/d % 16 at mid
  rw [Nat.div_add_mod] at mid
  rw [mid,eq]
  exact h.2

private theorem irr_y (extra : Bool) : Irrational (y extra) := by
  apply BadEscape.irrational_of_bad
  simpa [y,selector] using BadEight.bad_point (Q:=1) (j₀:=0) (p:=13)
    (U:=first extra) (U':=first extra + 1) (by decide) (by decide) (by omega)

/-- A checked obstruction from any one of the four explicit irrational witnesses. -/
private theorem control (i : Fin 4) : ∃ x : ℝ, Irrational x ∧ ∀ m < 467,
    blocked i m = true → (recK ((m:ℝ)*x) 4).card ≤ 11 := by
  have valid (m : ℕ) (hm : m<467) (_hit : blocked i m=true) : audit i m=true := audit_ok i m hm
  by_cases hi : i=3
  · subst i
    refine ⟨y false,irr_y false,fun m hm h => ?_⟩
    have v := valid m hm h
    simp only [audit,h,Bool.not_true,Bool.false_or,if_true,Bool.and_eq_true,
      decide_eq_true_eq] at v
    exact (block_bound v.1.1 v.1.2).trans v.2
  · have hf : 0 < fmul i := by simp [fmul]; split_ifs <;> decide
    refine ⟨(fmul i:ℝ)*K,irrational_K.natCast_mul hf.ne',fun m hm h => ?_⟩
    have v := valid m hm h
    simp only [audit,h,Bool.not_true,Bool.false_or,if_neg hi,decide_eq_true_eq] at v
    exact (sparse_bound v.1).trans v.2

def ForcesTwelve (A : List ℕ) : Prop := ∀ x : ℝ, Irrational x →
  ∃ m ∈ A, 12 ≤ (recK ((m:ℝ)*x) 4).card

private theorem base_checked :
    ∀ i : Fin 4, menu.all (fun m => decide (m<467) && blocked i m) = true := by decide

private theorem defeat {A : List ℕ} (i : Fin 4)
    (all : ∀ m ∈ A, m<467 ∧ blocked i m=true) : ¬ ForcesTwelve A := by
  intro force
  obtain ⟨x,hx,h⟩ := control i
  obtain ⟨m,hm,hit⟩ := force x hx
  have := h m (all m hm).1 (all m hm).2
  omega

private theorem base_valid (i : Fin 4) {m : ℕ} (hm : m∈menu) :
    m<467 ∧ blocked i m=true := by
  simpa using List.all_eq_true.mp (base_checked i) m hm

private theorem one_check : ∀ a : Fin 467, ∃ i : Fin 4, blocked i a = true := by decide +kernel

theorem no_single {a : ℕ} (ha : a<467) : ¬ ForcesTwelve (a::menu) := by
  obtain ⟨i,hi⟩ := one_check ⟨a,ha⟩
  apply defeat i
  intro m hm
  rcases List.mem_cons.mp hm with rfl|h
  · exact ⟨ha,hi⟩
  · exact base_valid i h

private def candidates : List ℕ := [167,189,215,229,235]
private def allowed (a b : ℕ) : Prop :=
  (a=189 ∧ (b=151 ∨ b=181)) ∨ (b=189 ∧ (a=151 ∨ a=181))
private instance (a b : ℕ) : Decidable (allowed a b) := by unfold allowed; infer_instance

private theorem shortlist : ∀ a : Fin 256, blocked 0 a = true ∨ a.val ∈ candidates := by
  decide +kernel
private theorem pair_check : ∀ a : Fin candidates.length, ∀ b : Fin 256,
    allowed candidates[a] b ∨ ∃ i : Fin 4, blocked i candidates[a] = true ∧ blocked i b = true := by
  decide +kernel

private theorem classified {a b : ℕ} (ha : a ∈ candidates) (hb : b<256) :
    allowed a b ∨ ∃ i : Fin 4, blocked i a = true ∧ blocked i b = true := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem ha
  simpa [e] using pair_check ⟨j,hj⟩ ⟨b,hb⟩

/-- Only these two pairs survive the four irrational witnesses; neither is
asserted sufficient. Inputs may be even, odd, repeated or zero. -/
theorem pair_options {a b : ℕ} (hab : a≤b) (hb : b<256) (force : ForcesTwelve (a::b::menu)) :
    (a=151 ∨ a=181) ∧ b=189 := by
  have ha : a<256 := by omega
  have no (i : Fin 4) (h₁ : blocked i a=true) (h₂ : blocked i b=true) : False := by
    apply defeat i ?_ force
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨by omega,h₁⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨by omega,h₂⟩
    exact base_valid i hm
  rcases shortlist ⟨a,ha⟩ with h₁|h₁
  · rcases shortlist ⟨b,hb⟩ with h₂|h₂
    · exact (no 0 h₁ h₂).elim
    · rcases classified h₂ ha with ok | ⟨i,hi,hj⟩
      · rcases ok with ⟨rfl,h|h⟩ | ⟨rfl,h|h⟩ <;> subst_vars <;> norm_num at *
      · exact (no i hj hi).elim
  · rcases classified h₁ hb with ok | ⟨i,hi,hj⟩
    · rcases ok with ⟨rfl,h|h⟩ | ⟨rfl,h|h⟩ <;> subst_vars <;> norm_num at *
    · exact (no i hi hj).elim

private def lastMenu := 151::181::189::menu
private theorem last_checked : lastMenu.all (fun m =>
    decide (0 < m) && blockCheck true m && decide ((maskSet true m).card ≤ 11)) = true := by
  decide +kernel

/-- No two additions smaller than 256 can force twelve recurrent width-four words for E14. -/
theorem no_two {a b : ℕ} (ha : a<256) (hb : b<256) : ¬ ForcesTwelve (a::b::menu) := by
  intro force
  have opts : (a=151 ∨ a=181) ∧ b=189 ∨ (b=151 ∨ b=181) ∧ a=189 := by
    by_cases h : a ≤ b
    · exact Or.inl (pair_options h hb force)
    · apply Or.inr
      apply pair_options (by omega) ha
      simpa [ForcesTwelve, List.mem_cons, or_left_comm, or_assoc, or_comm] using force
  obtain ⟨m, hm, hit⟩ := force (y true) (irr_y true)
  have mem : m ∈ lastMenu := by
    simp only [lastMenu, List.mem_cons] at hm ⊢
    grind
  have h := List.all_eq_true.mp last_checked m mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have upper := (block_bound h.1.1 h.1.2).trans h.2
  omega

end NormalNumbers.SqrtTwoRoutes.QuadExtensionControls
