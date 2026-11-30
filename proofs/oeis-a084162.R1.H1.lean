import OMAReductions.R_oeis_a084162_R1
import Mathlib

/-!
# Proof of `oeis-a084162.R1.H1`

Bridge: `Nat.log 3 p ≤ logb 3 p = log p / log 3 ≤ log p` because `log 3 > 1` and `log p ≥ 0`,
so the integer bound with `Nat.log 3` gives the bound with the natural logarithm.
-/

open OMA.S_oeis_a084162 in
theorem OMA.solution : OMA.R_oeis_a084162_R1.H1 := by
  rintro ⟨h1, h2⟩
  refine ⟨fun n => ?_, h2⟩
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have key : ((Nat.log 3 (endPrime n) : ℕ) : ℝ) ≤ Real.log (endPrime n) := by
    have h := Real.natLog_le_logb (endPrime n) 3
    have hl : 0 ≤ Real.log (endPrime n) := Real.log_natCast_nonneg _
    rw [Real.logb] at h
    push_cast at h
    exact h.trans (div_le_self hl hlog3.le)
  have hc : ((a n : ℕ) : ℝ) < ((2 * Nat.log 3 (endPrime n) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h1 n
  push_cast at hc
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) key 2
  linarith
