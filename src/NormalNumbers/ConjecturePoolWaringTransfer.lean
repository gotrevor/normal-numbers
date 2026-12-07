/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolBaseTransfer
import NormalNumbers.ConjecturePoolMahlerWaring

namespace NormalNumbers.ConjecturePoolMahlerWaring

open ConjecturePoolDigits Filter

/-- Normality of the binary concatenation of powers of three implies that
the classical arithmetic criterion for ideal Waring holds eventually. -/
theorem eventually_not_waringFails_of_normal (hn : IsNormal 2 (concatenation 3 2)) :
    ∀ᶠ k : ℕ in atTop, ¬ WaringFails k := by
  filter_upwards [eventually_no_mahler_near_miss_of_normal hn] with k hk
  intro hf
  have htwo : (0 : ℚ) < 2^k := by positivity
  have hgap : ((m k : ℚ) - (3/2 : ℚ)^k)*2^k = u k := by
    have hid : (3 : ℚ)^k + u k = 2^k*(m k : ℚ) := by exact_mod_cast three_pow_add_u k
    rw [sub_mul, div_pow, div_mul_cancel₀ _ htwo.ne']
    linarith
  have hpos : 0 < (m k : ℚ) - (3/2 : ℚ)^k := by
    apply pos_of_mul_pos_left (b := (2 : ℚ)^k) _ htwo.le
    rw [hgap]
    exact_mod_cast (u_pos_le k).1
  have hnear := mul_lt_mul_of_pos_right (hk (m k) hpos) htwo
  rw [hgap, ← mul_pow] at hnear
  norm_num at hnear
  have hfloor : (q k : ℚ) ≤ (3/2 : ℚ)^k := by
    rw [div_pow, le_div_iff₀ htwo]
    exact_mod_cast Nat.div_mul_le_self (3^k) (2^k)
  have hfail : (u k : ℚ) < q k := by exact_mod_cast (waringFails_iff k).mp hf
  linarith

end NormalNumbers.ConjecturePoolMahlerWaring
