/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HeightMenu
import NormalNumbers.SqrtTwoRoutes.FamilyFloor

/-!
# Zero-start bounds are enough: the slope comes for free at the same coefficient

Read `HeightMenu.lean`.

* `AtZero P β γ`: every irrational `3x` of height `H` has a `P`-hit at some `i < β log₂ H + γ`
  (the height convention of `HeightMenu.Uniform`).
* `log_scale`, **`uniform_iff_zero`**: if `P` shifts (`P (2^N x) i → P x (i + N)`), then
  `Uniform P (1 + 2β) β γ ↔ AtZero P β γ`, with no extra constant and no sign condition on `β`:
  scaling by `2^N` multiplies the height by at most `4^N`.
* `shift_word`, **`menu_uniform_iff`**: every finite binary word over every finite multiplier menu
  shifts, so the equivalence holds for the menu hit predicates.
* `translate`, `fract_height`: moving to a nearby integer translate costs a constant factor in
  height (`H, 9H, 18H` for `3 fract x` from `3x`), even with a large integer part.

**Weight.**  A transfer, not an upper bound: a zero-start `5` would give slope `11` at coefficient
`5`, a zero-start `19/2` slope `20`.  Neither zero-start upper is proved for `{1, 31, 33}`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ZeroStartTransfer
open NormalNumbers TriplePin HeightMenu FamilyFloor

/-- A first-occurrence bound at start zero, with the same height convention as Uniform. -/
def AtZero (P : ℝ → ℕ → Prop) (β γ : ℝ) : Prop :=
  ∀ (x : ℝ) (a b c : ℤ) (H : ℕ), Irrational (3*x) → a≠0 →
    (a:ℝ)*(3*x)^2+b*(3*x)+c=0 → 1≤H →
    |(a:ℝ)|≤H → |(b:ℝ)|≤H → |(c:ℝ)|≤H →
    ∃ i : ℕ, (i:ℝ)<β*Nat.log 2 H+γ ∧ P x i

theorem log_scale {H : ℕ} (h : 0<H) (k : ℕ) :
    Nat.log 2 (H*2^k)=Nat.log 2 H+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,←mul_assoc,Nat.log_mul_base (by decide) (by positivity),ih]; omega

theorem uniform_iff_zero {P : ℝ → ℕ → Prop} {β γ : ℝ}
    (shift : ∀ x N i, P ((2:ℝ)^N*x) i → P x (i+N)) :
    Uniform P (1+2*β) β γ ↔ AtZero P β γ := by
  constructor
  · intro all x a b c H irr an root hH ha hb hc
    obtain ⟨i,_,bound,hit⟩ := all x a b c H irr an root hH ha hb hc 0
    exact ⟨i,by simpa using bound,hit⟩
  · intro zero x a b c H irr an root hH ha hb hc N
    let q : ℕ := 2^N
    have q1 : 1≤q := Nat.one_le_two_pow
    have qr : (1:ℝ)≤q := by exact_mod_cast q1
    have qp : (0:ℝ)<q := by linarith
    have H0 : (0:ℝ)≤H := Nat.cast_nonneg _
    have zi : Irrational (3*((q:ℝ)*x)) := by
      rintro ⟨r,hr⟩
      apply irr
      refine ⟨r/(q:ℚ),?_⟩
      push_cast; apply (div_eq_iff qp.ne').mpr; linarith only [hr]
    have eq : (a:ℝ)*(3*((q:ℝ)*x))^2+((b*(q:ℤ):ℤ):ℝ)*(3*((q:ℝ)*x))+
        ((c*(q:ℤ)^2:ℤ):ℝ)=0 := by push_cast; linear_combination (q:ℝ)^2*root
    have hqH : (H:ℝ)≤(H:ℝ)*q^2 := by
      nlinarith only [mul_nonneg H0 (sq_nonneg ((q:ℝ)-1)),mul_nonneg H0 (sub_nonneg.mpr qr)]
    have bqH : |(b:ℝ)| *(q:ℝ)≤(H:ℝ)*q^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hb qp.le,
        mul_nonneg (mul_nonneg H0 qp.le) (sub_nonneg.mpr qr)]
    obtain ⟨i,bd,hit⟩ := zero ((q:ℝ)*x) a (b*q) (c*(q:ℤ)^2) (H*q^2) zi an eq
      (by
        have := Nat.mul_le_mul hH
          (show 1≤q^2 by simpa [pow_two] using Nat.mul_self_le_mul_self q1)
        simpa using this)
      (by push_cast; exact ha.trans hqH)
      (by push_cast; rw [abs_mul,abs_of_pos qp]; exact bqH)
      (by
        push_cast; rw [abs_mul,abs_of_nonneg (sq_nonneg (q:ℝ))]
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    have hl : Nat.log 2 (H*q^2)=Nat.log 2 H+2*N := by
      dsimp [q]; rw [←pow_mul,log_scale (by omega)]; omega
    rw [hl] at bd; push_cast at bd
    refine ⟨i+N,by omega,?_,shift x N i (by simpa [q] using hit)⟩
    push_cast; linarith only [bd]

/-- The same reduction works for every specified finite binary word. -/
theorem shift_word (M : Finset ℕ) (word : List ℕ) (x : ℝ) (N i : ℕ) :
    (∃ m∈M, OccursAt 2 ((m:ℝ)*(2^N*x)) word i) ↔
      ∃ m∈M, OccursAt 2 ((m:ℝ)*x) word (i+N) := by
  have one (m : ℕ) : OccursAt 2 ((m:ℝ)*(2^N*x)) word i ↔
      OccursAt 2 ((m:ℝ)*x) word (i+N) := by
    rw [show (m:ℝ)*(2^N*x)=2^N*((m:ℝ)*x) by ring]
    change (∀ j (hj : j<word.length), dg (2^N*((m:ℝ)*x)) (i+j)=word[j]) ↔
      (∀ j (hj : j<word.length), dg ((m:ℝ)*x) (i+N+j)=word[j])
    simp only [dg_two_pow_mul,add_right_comm i _ N]
  exact exists_congr (fun m => and_congr_right fun _ => one m)

theorem menu_uniform_iff (M : Finset ℕ) (word : List ℕ) (β γ : ℝ) :
    let P := fun x i => ∃ m∈M, OccursAt 2 ((m:ℝ)*x) word i
    Uniform P (1+2*β) β γ ↔ AtZero P β γ :=
  uniform_iff_zero (fun x N i => (shift_word M word x N i).mp)

/-- Translating the variable by a nearby integer costs only a constant times the height,
even if the root and the integer part are very large. -/
theorem translate {a b c k : ℤ} {z H M : ℝ}
    (root : (a:ℝ)*z^2+b*z+c=0) (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H)
    (hc : |(c:ℝ)|≤H) (dist : |(k:ℝ)-z|≤M) :
    (a:ℝ)*(z-k)^2+((b+2*a*k:ℤ):ℝ)*(z-k)+((a*k^2+b*k+c:ℤ):ℝ)=0 ∧
    |((b+2*a*k:ℤ):ℝ)|≤(3+2*M)*H ∧ |((a*k^2+b*k+c:ℤ):ℝ)|≤M*(3+M)*H := by
  have H0 := (abs_nonneg _).trans ha
  have M0 := (abs_nonneg _).trans dist
  let v := 2*(a:ℝ)*z+b
  have disc : v^2=(b:ℝ)^2-4*a*c := by dsimp [v]; linear_combination 4*(a:ℝ)*root
  have dv : |v|≤3*H := by
    have sq := mul_le_mul hb hb (abs_nonneg _) H0
    have ac := mul_le_mul ha hc (abs_nonneg _) H0
    rw [←abs_mul,abs_of_nonneg (mul_self_nonneg _)] at sq
    rw [←abs_mul] at ac
    have low := (abs_le.mp ac).1
    by_contra! bad
    have t := mul_self_lt_mul_self (show 0≤3*H by positivity) bad
    rw [←abs_mul,abs_of_nonneg (mul_self_nonneg _)] at t
    nlinarith only [sq,disc,low,t,sq_nonneg H]
  have edge := mul_le_mul ha dist (abs_nonneg _) H0
  rw [←abs_mul] at edge
  refine ⟨by push_cast; linear_combination root,?_,?_⟩
  · push_cast
    have id : (b:ℝ)+2*a*k=v+2*((a:ℝ)*(k-z)) := by dsimp [v]; ring
    rw [id]; apply (abs_add_le _ _).trans
    rw [abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only [dv,edge]
  · push_cast
    have id : (a:ℝ)*k^2+b*k+c=((k:ℝ)-z)*(v+(a:ℝ)*(k-z)) := by
      dsimp [v]; linear_combination root
    rw [id,abs_mul]
    have bound := (abs_add_le v ((a:ℝ)*(k-z))).trans (add_le_add dv edge)
    nlinarith only [mul_le_mul dist bound (abs_nonneg _) M0]

/-- Concrete cost of normalizing x to its fractional part in the 3x convention. -/
theorem fract_height {x H : ℝ} {a b c : ℤ} (root : (a:ℝ)*(3*x)^2+b*(3*x)+c=0)
    (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (hc : |(c:ℝ)|≤H) :
    ∃ b' c' : ℤ, (a:ℝ)*(3*Int.fract x)^2+b'*(3*Int.fract x)+c'=0 ∧
      |(b':ℝ)|≤9*H ∧ |(c':ℝ)|≤18*H := by
  let k : ℤ := 3*⌊x⌋
  have e : 3*Int.fract x=3*x-(k:ℝ) := by dsimp only [k,Int.fract]; push_cast; ring
  have z0 := Int.fract_nonneg x
  have z1 := Int.fract_lt_one x
  have dist : |(k:ℝ)-3*x|≤3 := by
    rw [abs_sub_comm,←e,abs_of_nonneg (by positivity)]
    linarith only [z1]
  obtain ⟨rr,bb,cc⟩ := translate root ha hb hc dist
  exact ⟨_,_,by rwa [e],by linarith only [bb],by linarith only [cc]⟩

end NormalNumbers.SqrtTwoRoutes.ZeroStartTransfer
