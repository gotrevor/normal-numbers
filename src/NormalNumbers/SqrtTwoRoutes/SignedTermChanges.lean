/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Signed dictionary terms change few adjacent bits (B1, dictionary half)

* `changes N a`: adjacent changes among the low `N + 1` bits of the signed integer `a` (floor
  division, so negative partial sums are two's-complement residues).
* `unit`: adding `2^e`, any `e`, changes `changes N` by at most two.
* `coefficient`: adding `d 2^e` changes it by at most twice the unsigned popcount of `|d|`.
* **`count`**: for any list of signed shifted terms with every `popcount |d| <= C`,
  `changes N (value terms) <= 2 C (number of terms)`.  No exponent truncation, normal form,
  entropy or dictionary closure.

Weight.  The dictionary half of B1; the failure-language half and the composition are
`RunFloor`.  Nothing about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SignedTermChanges


/-- Change between the two lowest bits of a signed integer, including negative integers. -/
def edge (a : ℤ) : ℕ := if a%2 = (a/2)%2 then 0 else 1

/-- Number of adjacent changes among the low N+1 bits. -/
def changes : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1,a => edge a + changes n (a/2)

private theorem small (a : ℤ) : edge a ≤ 1 := by unfold edge; split <;> decide

private theorem add_one (N : ℕ) (a : ℤ) :
    changes N (a+1) ≤ changes N a+1 ∧ changes N a ≤ changes N (a+1)+1 := by
  induction N generalizing a with
  | zero => simp [changes]
  | succ n ih =>
    simp only [changes]
    by_cases h : a%2=0
    · rw [show (a+1)/2 = a/2 by omega]
      have := small a; have := small (a+1); omega
    · have he : edge (a+1) = edge a := by unfold edge; split_ifs <;> omega
      rw [he,show (a+1)/2=a/2+1 by omega]
      obtain ⟨_,_⟩ := ih (a/2)
      omega

theorem unit (N e : ℕ) (a : ℤ) :
    changes N (a+2^e) ≤ changes N a+2 ∧ changes N a ≤ changes N (a+2^e)+2 := by
  induction N generalizing a e with
  | zero => simp [changes]
  | succ n ih =>
    cases e with
    | zero =>
      simp only [pow_zero]
      obtain ⟨_,_⟩ := add_one (n+1) a
      omega
    | succ e =>
      have hh : (a + 2^(e+1))/2 = a/2 + 2^e := by rw [pow_succ]; omega
      simp only [changes,hh]
      cases e with
      | zero =>
        simp only [pow_zero]
        obtain ⟨_,_⟩ := add_one n (a/2)
        have := small a; have := small (a+2^(0+1)); omega
      | succ e =>
        have he : edge (a+2^(e+1+1))=edge a := by
          unfold edge
          rw [pow_succ (2:ℤ) (e+1),pow_succ (2:ℤ) e]
          have e1 : (a+2^e*2*2)%2=a%2 := by simp
          have e2 : (a+2^e*2*2)/2=a/2+2^e*2 := by omega
          rw [e1,e2]
          simp
        rw [he]
        obtain ⟨_,_⟩ := ih (e+1) (a/2)
        omega

private theorem add_list (N e : ℕ) (a : ℤ) (L : List ℕ) :
    let b : ℤ := ((L.map (fun i => (2:ℕ)^i)).sum:ℕ)*2^e
    changes N (a+b) ≤ changes N a + 2*L.length ∧
      changes N a ≤ changes N (a+b) + 2*L.length := by
  induction L generalizing a with
  | nil => simp
  | cons i L ih =>
    dsimp only
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
      add_mul,List.length_cons]
    rw [← pow_add,← add_assoc]
    obtain ⟨h1,h2⟩ := unit N (i+e) a
    obtain ⟨h3,h4⟩ := ih (a+2^(i+e))
    omega

/-- A shifted signed dictionary coefficient changes at most twice its ordinary unsigned
popcount many adjacent-bit comparisons. Applies to arbitrary offsets and partial sums. -/
theorem coefficient (N e : ℕ) (a d : ℤ) :
    changes N (a+d*2^e) ≤ changes N a + 2*d.natAbs.bitIndices.length := by
  by_cases h : 0≤d
  · have h1 := (add_list N e a d.natAbs.bitIndices).1
    simpa [Int.natCast_natAbs,abs_of_nonneg h] using h1
  · have h1 := (add_list N e (a+d*2^e) d.natAbs.bitIndices).2
    simpa [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h)] using h1

def value (terms : List (ℤ × ℕ)) : ℤ := (terms.map fun t => t.1*2^t.2).sum

theorem count (N C : ℕ) (terms : List (ℤ × ℕ))
    (h : ∀ t ∈ terms, t.1.natAbs.bitIndices.length ≤ C) :
    changes N (value terms) ≤ 2*C*terms.length := by
  induction terms with
  | nil =>
    have hz (n : ℕ) : changes n 0 = 0 := by induction n <;> simp_all [changes,edge]
    simp [value,hz]
  | cons t ts ih =>
    have hd := h t (by simp)
    have ht := ih (fun u hu => h u (by simp [hu]))
    have hc := coefficient N t.2 (value ts) t.1
    rw [show value (t::ts)=value ts+t.1*2^t.2 by simp [value,add_comm],List.length_cons]
    rw [Nat.mul_succ]
    omega

end NormalNumbers.SqrtTwoRoutes.SignedTermChanges
