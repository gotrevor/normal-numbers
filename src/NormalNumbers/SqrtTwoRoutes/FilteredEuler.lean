/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairCertPoly

/-!
# The filtered Euler substitution: removing positive face roots at resonant rays

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` ("Resonant band cells").

In adic coordinates, `(u, Y) ↦ (v u, v² Y)` with
`v = 1 + t` multiplies each `u^α Y^β` coefficient at order `t^k` by `binom(α + 2β, k)`, so every
order keeps the adic floor (`adic_coeff`, `jet_dvd`).  At a resonant ray `p/q` the order-`k` jet,
rescaled, is exactly the `t^k` coefficient of the face at `X + 2jWt` (`scaledJet_zero`,
`scaledJet_scale`).  `facePoly_ne_zero` and `face_width` bound the positive-root multiplicity, so
`nonzero_scaledJet`: some order with `k p q ≤ M` has a nonzero face at every positive `x`, even
where every original top face vanishes.  This is the large-denominator half of the resonant-ray
question; small denominators are the census (`experiments/pair_resonant_commonroot.py`).

Weight: algebra of the faces only.  The neighbourhood estimates, the slack in the dimension count,
and the assembly into a uniform pair theorem are separate.
-/

namespace NormalNumbers.SqrtTwoRoutes.FilteredEuler
open Polynomial
open scoped Polynomial
open NormalNumbers.SqrtTwoRoutes.PairCert

abbrev RawTerm := ℕ × ℕ × ℕ × ℕ × ℤ

variable {R S : Type*} [CommRing R] [CommRing S]

def term (m : RawTerm) (x y w j : R) : R :=
  (m.2.2.2.2:R)*x^m.1*y^m.2.1*w^m.2.2.1*j^m.2.2.2.1

def raw (f : Form) (x y w j : R) : R := (f.map fun m => term m x y w j).sum

theorem raw_map (h : R →+* S) (f : Form) (x y w j : R) :
    h (raw f x y w j) = raw f (h x) (h y) (h w) (h j) := by
  induction f with
  | nil => simp [raw]
  | cons m f ih => simpa [raw,term] using ih

/-- Simultaneously scales u and Y by 1+t and (1+t)^2 in adic coordinates. -/
def flow (f : Form) (t x y w j : R) : R :=
  let v := 1+t
  raw f (v^2*x+2*j*t*v*(w-j)) (v^2*y) (v*w-j*t) j

theorem adic_substitution (f : Form) (t u y j : R) :
    flow f t (y-2*j*u-u^2) y (j+u) j =
      raw f ((1+t)^2*y-2*j*((1+t)*u)-((1+t)*u)^2)
        ((1+t)^2*y) (j+(1+t)*u) j := by
  dsimp only [flow]; congr 1 <;> ring

def weight (p q : ℕ) (m : RawTerm) := p*m.1+q*(2*m.2.1+m.2.2.1)

/-- Polynomial clearing of the scale denominator z^(M+k(q-p)) at order k. -/
def lift (f : Form) (p q M : ℕ) (z t x y w j : R) : R :=
  let v := 1+t*z^(q-p)
  let Xs := v^2*x+2*j*t*v*(w-j*z^q)
  let Ys := v^2*y
  let Ws := v*w-j*t*z^(q-p)*z^q
  (f.map fun m => z^(M-weight p q m)*term m Xs Ys Ws j).sum

/-- At z=0 the entire face is translated in X by 2jWt. -/
theorem lift_zero (f : Form) (p q M : ℕ) (hpq : p<q)
    (bound : ∀ m ∈ f, weight p q m ≤ M) (t x y w j : R) :
    lift f p q M 0 t x y w j =
      raw (f.filter fun m => weight p q m = M) (x+2*j*w*t) y w j := by
  have d : q-p ≠ 0 := by omega
  have q0 : q ≠ 0 := by omega
  induction f with
  | nil => simp [lift,raw]
  | cons m f ih =>
    have tail := ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))
    have cap := bound m List.mem_cons_self
    by_cases top : weight p q m = M
    · simpa [lift,raw,d,q0,top,mul_comm t w,mul_assoc,mul_left_comm,mul_comm] using
        congrArg (fun v => term m (x+2*j*w*t) y w j + v) tail
    · have nz : M - weight p q m ≠ 0 := by omega
      simpa [lift,raw,d,q0,top,nz] using tail

private theorem term_scale (m : RawTerm) (p q : ℕ) (z x y w j : R) :
    term m (z^p*x) (z^(2*q)*y) (z^q*w) j = z^(weight p q m)*term m x y w j := by
  simp only [term,weight,mul_pow, ←pow_mul, pow_add]
  rw [show q*(2*m.2.1+m.2.2.1) = (2*q)*m.2.1+q*m.2.2.1 by ring,pow_add]
  ring

/-- Exact polynomial identity before passing to the limiting face. -/
theorem lift_scale (f : Form) (p q M : ℕ) (hpq : p≤q)
    (bound : ∀ m ∈ f, weight p q m ≤ M) (z t x y w j : R) :
    lift f p q M z t (z^p*x) (z^(2*q)*y) (z^q*w) j =
      z^M*flow f (t*z^(q-p)) x y w j := by
  have powq : z^q=z^p*z^(q-p) := by rw [← pow_add, Nat.add_sub_of_le hpq]
  let v := 1+t*z^(q-p)
  let x' := v^2*x+2*j*(t*z^(q-p))*v*(w-j)
  have xe : v^2*(z^p*x)+2*j*t*v*(z^q*w-j*z^q)=z^p*x' := by
    dsimp only [x']; rw [powq]; ring
  have ye : v^2*(z^(2*q)*y)=z^(2*q)*(v^2*y) := by ring
  have we : v*(z^q*w)-j*t*z^(q-p)*z^q=z^q*(v*w-j*(t*z^(q-p))) := by ring
  induction f with
  | nil => simp [lift,flow,raw]
  | cons m f ih =>
    have tail := ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))
    change z^(M-weight p q m)*term m _ _ _ j + lift f _ _ _ _ _ _ _ _ _ =
      z^M*(term m _ _ _ j + flow f _ _ _ _ _)
    conv_rhs => rw [mul_add]
    rw [tail,xe,ye,we,term_scale,← mul_assoc,← pow_add,
      Nat.sub_add_cancel (bound m List.mem_cons_self)]

theorem flow_map (h : R →+* S) (f : Form) (t x y w j : R) :
    h (flow f t x y w j) = flow f (h t) (h x) (h y) (h w) (h j) := by
  have two : h (2:R) = 2 := by simpa only [one_add_one_eq_two,map_one] using h.map_add 1 1
  simp [flow,raw_map,two]

noncomputable def flowPoly (f : Form) (x y w j : R) : R[X] := flow f X (C x) (C y) (C w) (C j)

private noncomputable def adicPoly (P : Poly) (u y j : ℤ) : ℤ[X] :=
  (P.map fun m => C (m.2.2.2*u^m.1*y^m.2.1*j^m.2.2.1) * (1+X)^(m.1+2*m.2.1)).sum

private theorem adic_eval (P : Poly) (t u y j : ℤ) :
    (adicPoly P u y j).eval t = P.eval ((1+t)*u) ((1+t)^2*y) j := by
  induction P with
  | nil => simp [adicPoly,Poly.eval]
  | cons m P ih =>
    rw [eval_cons]
    change (C _ * (1+X)^_ + adicPoly P u y j).eval t = _
    rw [eval_add,ih,Polynomial.eval_mul,eval_C,Polynomial.eval_pow,eval_add,Polynomial.eval_one,
      eval_X,pow_add,pow_mul]
    simp only [mul_pow]
    ring

theorem expand_flow (f : Form) (u y j : ℤ) :
    flowPoly f (y-2*j*u-u^2) y (j+u) j = adicPoly (expandForm f) u y j := by
  apply Polynomial.funext
  intro t
  rw [adic_eval,eval_expandForm]
  change (evalRingHom t) (flowPoly f _ _ _ _) = _
  rw [flowPoly,flow_map]
  simp only [coe_evalRingHom,eval_C,eval_X,adic_substitution,raw,term,Form.eval,Int.cast_id]

/-- Every coefficient of the expanded form is multiplied by an integer
binomial coefficient. This is also valid after specializing the data. -/
theorem adic_coeff (f : Form) (k : ℕ) (u y j : ℤ) :
    (flowPoly f (y-2*j*u-u^2) y (j+u) j).coeff k =
      ((expandForm f).map fun m =>
        (m.1+2*m.2.1).choose k * (m.2.2.2*u^m.1*y^m.2.1*j^m.2.2.1 : ℤ)).sum := by
  rw [expand_flow]
  generalize expandForm f = P
  induction P with
  | nil => simp [adicPoly]
  | cons m P ih =>
    simp only [List.map_cons,List.sum_cons]
    change (C _ * (1+X)^_ + adicPoly P u y j).coeff k = _ + _
    rw [coeff_add,ih,coeff_C_mul,coeff_one_add_X_pow,mul_comm]

private def adicJet (P : Poly) (k : ℕ) : Poly :=
  P.map fun m => (m.1,m.2.1,m.2.2.1,((m.1+2*m.2.1).choose k : ℤ)*m.2.2.2)

theorem jet_eval (f : Form) (k : ℕ) (u y j : ℤ) :
    (flowPoly f (y-2*j*u-u^2) y (j+u) j).coeff k = (adicJet (expandForm f) k).eval u y j := by
  rw [adic_coeff]
  unfold adicJet Poly.eval
  simp only [List.map_map,Function.comp_def,mul_assoc]

/-- The same monomial divisibility certificate applies simultaneously to all orders k. -/
theorem jet_dvd (f : Form) (h t E k : ℕ) (U V j : ℤ)
    (hf : ∀ m ∈ expandForm f, m.2.2.2 ≠ 0 → E ≤ h*m.1+(2*t+1)*m.2.1) :
    let u := (2:ℤ)^h*U
    let y := (2:ℤ)^(2*t+1)*V
    (2:ℤ)^E ∣ (flowPoly f (y-2*j*u-u^2) y (j+u) j).coeff k := by
  dsimp only
  rw [jet_eval]
  apply dvd_of_support
  intro m hm hn
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact hf b hb (fun bad => hn (by simp [bad]))

noncomputable def scaledJet (f : Form) (p q M k : ℕ) (z x y w j : R) : R :=
  (lift f p q M (C z) X (C x) (C y) (C w) (C j)).coeff k

theorem scaledJet_zero (f : Form) (p q M k : ℕ) (hpq : p<q)
    (bound : ∀ m ∈ f, weight p q m ≤ M) (x y w j : R) :
    scaledJet f p q M k 0 x y w j =
      (raw (f.filter fun m => weight p q m = M)
        (C x + 2*C j*C w*X) (C y) (C w) (C j)).coeff k := by
  simp only [scaledJet,map_zero,lift_zero f p q M hpq bound]

theorem scaledJet_scale (f : Form) (p q M k : ℕ) (hpq : p≤q)
    (bound : ∀ m ∈ f, weight p q m ≤ M) (z x y w j : R) :
    scaledJet f p q M k z (z^p*x) (z^(2*q)*y) (z^q*w) j =
      z^(M+(q-p)*k)*(flowPoly f x y w j).coeff k := by
  simp only [scaledJet,map_mul,map_pow,lift_scale f p q M hpq bound]
  let b : R[X] := C (z^(q-p))*X
  have sub := flow_map (compRingHom b) f (X:R[X]) (C x) (C y) (C w) (C j)
  simp only [coe_compRingHom_apply,X_comp,C_comp] at sub
  change (flowPoly f x y w j).comp b = flow f b _ _ _ _ at sub
  rw [show X*(C z)^(q-p) = b by dsimp [b]; rw [map_pow,mul_comm], ← sub, ← map_pow,
    coeff_C_mul]
  dsimp [b]
  rw [comp_C_mul_X_coeff,pow_add,pow_mul]; ring

/-- A positive root has multiplicity strictly smaller than the number of
nonzero coefficients.  Descartes counts positive roots with multiplicity. -/
private theorem variations_lt (P : ℝ[X]) (hP : P ≠ 0) :
    P.signVariations < P.support.card := by
  by_cases zero : P.eraseLead = 0
  · have eh := P.eraseLead_add_monomial_natDegree_leadingCoeff
    rw [zero,zero_add] at eh
    rw [← eh, signVariations_monomial]
    exact Finset.card_pos.mpr (by simpa only [eh,Finset.nonempty_iff_ne_empty,
      ne_eq, support_eq_empty] using hP)
  · have prev := variations_lt P.eraseLead zero
    have card := card_support_eraseLead_add_one hP
    have le := signVariations_le_eraseLead_succ P
    omega
termination_by P.support.card
decreasing_by exact eraseLead_support_card_lt hP

theorem translated_sparse (P : ℝ[X]) (hP : P ≠ 0) (x h : ℝ) (hx : 0 < x) (hh : h ≠ 0) :
    ∃ k < P.support.card, (P.comp (C x + C h * X)).coeff k ≠ 0 := by
  let Q := P.comp (X+C x)
  have nz : Q ≠ 0 := comp_X_add_C_eq_zero_iff.not.mpr hP
  refine ⟨Q.natTrailingDegree,?_,?_⟩
  · change (P.comp (X+C x)).natTrailingDegree < _
    rw [← rootMultiplicity_eq_natTrailingDegree,← P.count_roots]
    have le := Multiset.count_le_card x (P.roots.filter (fun t => 0 < t))
    rw [Multiset.count_filter,if_pos hx,← Multiset.countP_eq_card_filter] at le
    exact (le.trans P.roots_countP_pos_le_signVariations).trans_lt (variations_lt P hP)
  · have eq : Q.comp (C h*X)=P.comp (C x+C h*X) := by
      rw [show Q = P.comp (X+C x) from rfl, comp_assoc,add_comp,X_comp,C_comp,add_comm]
    rw [← eq,comp_C_mul_X_coeff]
    exact mul_ne_zero (coeff_natTrailingDegree_ne_zero.mpr nz) (pow_ne_zero _ hh)

noncomputable def facePoly (f : Form) (p q M : ℕ) (y w j : ℝ) : ℝ[X] :=
  raw (f.filter fun m => weight p q m = M) X (C y) (C w) (C j)

private theorem raw_coeff_absent (f : Form) (a : ℕ) (y w j : ℝ) (ha : ∀ m ∈ f, m.1 ≠ a) :
    (raw f X (C y) (C w) (C j)).coeff a = 0 := by
  induction f with
  | nil => simp [raw]
  | cons m f ih =>
    have tail := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    change (term m X (C y) (C w) (C j) + raw f X (C y) (C w) (C j)).coeff a = _
    rw [coeff_add,tail,add_zero]
    have eq : term m X (C y) (C w) (C j) =
        C ((m.2.2.2.2:ℝ)*y^m.2.1*w^m.2.2.1*j^m.2.2.2.1)*X^m.1 := by
      simp only [term,map_mul,map_intCast,map_pow]; ring
    rw [eq,coeff_C_mul_X_pow,if_neg (Ne.symm (ha m List.mem_cons_self))]

/-- A reduced normal form with nonempty top face has a nonzero univariate
face after any nonzero specialization of y,w,j. -/
theorem facePoly_ne_zero (f : Form) (p q M : ℕ) (hq : 0 < q)
    (reduced : f.Pairwise fun a b => (a.1,a.2.1,a.2.2.1) ≠ (b.1,b.2.1,b.2.2.1))
    (normal : ∀ m ∈ f, m.2.2.1 ≤ 1 ∧ m.2.2.2.2 ≠ 0)
    (active : ∃ m ∈ f, weight p q m = M)
    (y w j : ℝ) (hy : y ≠ 0) (hw : w ≠ 0) (hj : j ≠ 0) :
    facePoly f p q M y w j ≠ 0 := by
  classical
  let top := f.filter fun m => weight p q m = M
  have unique : top.Pairwise _ := reduced.filter _
  have data (m : RawTerm) (hm : m ∈ top) :
      weight p q m = M ∧ m.2.2.1 ≤ 1 ∧ m.2.2.2.2 ≠ 0 := by
    obtain ⟨m1,m2⟩ := List.mem_filter.mp hm
    exact ⟨of_decide_eq_true m2,normal _ m1⟩
  obtain ⟨b,hb,cap⟩ := active
  have inTop : b ∈ top := List.mem_filter.mpr ⟨hb,by simpa using cap⟩
  cases eq : top with
  | nil => simp [eq] at inTop
  | cons m rest =>
    have hm : m ∈ top := by rw [eq]; exact List.mem_cons_self
    obtain ⟨mc,me,mv⟩ := data m hm
    rw [eq,List.pairwise_cons] at unique
    have tail : ∀ t ∈ rest, t.1 ≠ m.1 := by
      intro t ht ae
      obtain ⟨tc,te,_⟩ := data t (by rw [eq]; exact List.mem_cons_of_mem _ ht)
      have total := tc.trans mc.symm
      simp only [weight,ae,Nat.add_right_inj] at total
      have be := Nat.eq_of_mul_eq_mul_left hq total
      have c : m.2.1=t.2.1 := by omega
      have e : m.2.2.1=t.2.2.1 := by omega
      exact unique.1 t ht (by rw [ae,c,e])
    have tail0 := raw_coeff_absent rest m.1 y w j tail
    intro bad
    have coeff0 := congrArg (fun P : ℝ[X] => P.coeff m.1) bad
    change (raw top X (C y) (C w) (C j)).coeff m.1 = _ at coeff0
    rw [eq] at coeff0
    change (term m X (C y) (C w) (C j) + raw rest X (C y) (C w) (C j)).coeff m.1 = _ at coeff0
    rw [coeff_add,tail0,add_zero,coeff_zero] at coeff0
    have t : term m X (C y) (C w) (C j) =
        C ((m.2.2.2.2:ℝ)*y^m.2.1*w^m.2.2.1*j^m.2.2.2.1)*X^m.1 := by
      simp only [term,map_mul,map_intCast,map_pow]; ring
    rw [t,coeff_C_mul_X_pow,if_pos rfl] at coeff0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast mv) (pow_ne_zero _ hy))
      (pow_ne_zero _ hw)) (pow_ne_zero _ hj)) coeff0

theorem face_width (f : Form) (p q M : ℕ) (cop : p.Coprime q) (hq : 0 < q) (hp : 0 < p)
    (y w j : ℝ) : (facePoly f p q M y w j).support.card ≤ M/(p*q)+1 := by
  let P := facePoly f p q M y w j
  have member (a : ℕ) (ha : a ∈ P.support) : ∃ b, p*a + q*b = M := by
    by_contra! no
    have bad : P.coeff a = 0 := raw_coeff_absent _ a y w j (by
      intro m hm eq
      have h := (List.mem_filter.mp hm).2
      simp only [decide_eq_true_eq] at h
      exact no (2*m.2.1+m.2.2.1) (eq ▸ h))
    exact (mem_support_iff.mp ha) bad
  change P.support.card ≤ _
  rw [← Finset.card_range (M/(p*q)+1)]
  apply Finset.card_le_card_of_injOn (fun a => a/q)
  · intro a ha
    obtain ⟨b,hb⟩ := member a ha
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp hq)).mpr
    calc a/q * (p*q) = p*((a/q)*q) := by ring
         _ ≤ p*a := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
         _ ≤ M := by omega
  · intro a ha b hb eq
    obtain ⟨i,hi⟩ := member a ha
    obtain ⟨k,hk⟩ := member b hb
    have rem : p*a ≡ p*b [MOD q] := by
      change p*a%q = p*b%q
      have hh := congrArg (fun v => v % q) (hi.trans hk.symm)
      simpa only [Nat.add_mul_mod_self_left] using hh
    have same := Nat.ModEq.cancel_left_of_coprime cop.symm rem
    change a%q=b%q at same
    change a/q=b/q at eq
    have va := Nat.mod_add_div a q
    have vb := Nat.mod_add_div b q
    rw [same,eq] at va
    omega

/-- At every positive real X, some integral coefficient order k has a
nonzero limiting value, with k*p*q ≤ M (where M/q is the raw weight). -/
theorem nonzero_scaledJet (f : Form) (p q M : ℕ) (hp : 0 < p) (hpq : p<q)
    (cop : p.Coprime q) (bound : ∀ m ∈ f, weight p q m ≤ M)
    (x y w j : ℝ) (hx : 0 < x) (hw : w ≠ 0) (hj : j ≠ 0)
    (hface : facePoly f p q M y w j ≠ 0) :
    ∃ k, k*(p*q) ≤ M ∧ scaledJet f p q M k 0 x y w j ≠ 0 := by
  obtain ⟨k,hk,nonzero⟩ := translated_sparse _ hface x (2*j*w) hx (by positivity)
  have width := face_width f p q M cop (by omega) hp y w j
  refine ⟨k,(Nat.le_div_iff_mul_le (Nat.mul_pos hp (by omega))).mp (by omega),?_⟩
  rw [scaledJet_zero f p q M k hpq bound]
  let b := C x+C (2*j*w)*X
  have e := raw_map (compRingHom b) (f.filter fun m => weight p q m = M) X (C y) (C w) (C j)
  simp only [coe_compRingHom_apply,X_comp,C_comp] at e
  change ((facePoly f p q M y w j).comp b).coeff k ≠ 0 at nonzero
  unfold facePoly at nonzero
  rw [e] at nonzero
  simpa [b,map_ofNat] using nonzero

end NormalNumbers.SqrtTwoRoutes.FilteredEuler
