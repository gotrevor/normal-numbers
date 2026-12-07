/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SlackPair

/-!
# Protected slack pair (kernel-checked)

* `protected_pair`: for odd `M`, `M 2^s + M ≤ 2^(h+s)`, `s < m + h`, `W < 2^m`, at code width
  `K = m + h + s` two direct all-carry codes `v`, `v + 2^s` for `W` differ ONLY at position
  `k - 1` (`k = m + h`), which lies in every length-`k` window `[j, j + k)`, `j ≤ s`.
* `uniform_fit`: the slack `s = h` always fits.
* `one_extra_insufficient` (kernel): `M = 3`, `W = 38`, `K = 9`: every direct code has sign `+1`
  on its leading eight bits, so one extra bit is not enough there.
Consumer: `ExemptCancel.hole_freq`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ProtectedSlackPair
open CarrySound MultPhase MultObstruction

private theorem add_eq_flip (u s l : ℕ) (hs : s < l) :
    2^l*u+2^s = (2^l*u) ^^^ 2^s := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hb : 2^s < 2^l := Nat.pow_lt_pow_right (by decide) hs
  have hzero := Nat.testBit_two_pow_mul_add u (by positivity : 0<2^l) j
  simp only [Nat.add_zero,Nat.zero_testBit] at hzero
  rw [Nat.testBit_two_pow_mul_add u hb j,Nat.testBit_xor,hzero]
  by_cases hj : j < l
  · simp [hj]
  · have hn : s ≠ j := by omega
    simp [hj,hn]

/-- One pair of direct codes disagrees only at position k-1, which lies in
every length-k window inside a length-(k+s) input. -/
theorem protected_pair {M h m s W : ℕ} (ho : Odd M) (hh : 0 < h) (hm : 0 < m)
    (hfit : M*2^s + M ≤ 2^(h+s)) (hs : s < m+h) (hW : W < 2^m) :
    let K := m+(h+s)
    ∃ v < 2^K, v+2^s < 2^K ∧ SendsG M v K m W ∧ SendsG M (v+2^s) K m W ∧
      (∀ i < K, wk K (v+2^s) i = if i=m+h-1 then 1-wk K v i else wk K v i) ∧
      (∀ j ≤ s, m+h-1 ∈ Finset.Ico j (j+(m+h))) := by
  intro K
  let R := 2^m
  let C := 2^(h+s)
  have hQ : 2^K = C*R := by dsimp [K,C,R]; rw [pow_add]; ring
  have hcop : Nat.Coprime M R := Nat.Coprime.pow_right _ (Nat.coprime_two_left.mpr ho).symm
  obtain ⟨u,hu,hur⟩ := Nat.exists_mul_mod_eq_of_coprime W hcop (by dsimp [R]; positivity)
  rw [Nat.mod_eq_of_lt hW] at hur
  have hC : 2^s < C := Nat.pow_lt_pow_right (by decide) (by omega : s < h+s)
  have corner (j : ℕ) (hj : j < R) : C*j+C ≤ C*R := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left C (show j+1 ≤ R from hj)
  have hvm : M*(C*u) % (C*R)=C*W := by
    rw [show M*(C*u)=C*(M*u) by ring, Nat.mul_mod_mul_left, hur]
  have hM : 0 < M := by obtain ⟨d,hd⟩ := ho; omega
  have hsafe : M*2^s < C := by change M*2^s+M ≤ C at hfit; omega
  have hv' : C*u+2^s < 2^K := by rw [hQ]; have := corner u hu; omega
  have hvm' : M*(C*u+2^s)%(C*R) = C*W + M*2^s := by
    have bound := corner W hW
    have h1 : C*W+M*2^s < C*R := by omega
    have h2 : M*2^s < C*R := by omega
    rw [Nat.mul_add,Nat.add_mod,hvm,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h1]
  refine ⟨C*u,lt_of_le_of_lt (Nat.le_add_right _ _) hv',hv',?_,?_,?_,?_⟩
  · apply direct_sound (h:=h+s) (m:=m) (t:=0) hW
    · change M*(C*u)%2^K = C*W + 0
      rwa [hQ,Nat.add_zero]
    · omega
  · apply direct_sound (h:=h+s) (m:=m) (t:=M*2^s) hW
    · change M*(C*u+2^s)%2^K = C*W + M*2^s
      rwa [hQ]
    · exact hfit
  · intro i hi
    have hp : m+h-1<K := by dsimp [K]; omega
    have he : K-1-(m+h-1)=s := by dsimp [K]; omega
    have e := wk_flip (v:=C*u) hi hp
    rw [he] at e
    rw [add_eq_flip u s (h+s) (by omega)]
    exact e
  · intro j hj
    rw [Finset.mem_Ico]
    omega

/-- The single slack choice s=h works for every positive target width. -/
theorem uniform_fit {M h : ℕ} (hM : M < 2^h) : M*2^h+M ≤ 2^(h+h) := by
  rw [pow_add]
  have := Nat.mul_le_mul_right (2^h) (show M+1 ≤ 2^h by omega)
  rw [Nat.succ_mul] at this
  omega

/-- For the target 100110 under multiplication by three, every nine-bit
direct code has positive parity on its leading eight bits. -/
theorem one_extra_insufficient {v : ℕ} (hv : v < 512) (h : SendsG 3 v 9 6 38) :
    sgnk 8 (v/2) = 1 := by
  have hc := h 0 (by decide)
  have hd := h 2 (by decide)
  have cert : ∀ a : Fin 512, (3*a.val+0)%512/8=38 → (3*a.val+2)%512/8=38 →
      a.val=102 ∨ a.val=103 ∨ a.val=272 ∨ a.val=273 ∨ a.val=443 ∨ a.val=444 := by decide +kernel
  have codes : v=102 ∨ v=103 ∨ v=272 ∨ v=273 ∨ v=443 ∨ v=444 := cert ⟨v,hv⟩ hc hd
  rcases codes with h|h|h|h|h|h <;> subst v <;> decide

end NormalNumbers.SqrtTwoRoutes.ProtectedSlackPair
