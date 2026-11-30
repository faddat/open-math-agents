import OMAReductions.R_Erdos89_erdos_89_R3
import Mathlib

/-!
# Proof of `Erdos89.erdos_89.R3.H1`

Bridge: `Nat.log 2 n ≤ logb 2 n = log n / log 2 ≤ 2 log n` because `log 2 > 1/2`. So
`n^2 ≤ C^2 g^2 ⌊log₂ n⌋ ≤ (2 C g)^2 log n`, which for `n ≥ 2` gives `n / √(log n) ≤ 2 C g`.
-/

open Filter EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3.H1 := by
  rintro ⟨C, N₀, h⟩
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hc := h n hnN
  generalize minimalDistinctDistances ℝ² n = g at hc ⊢
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have key : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
    have h := Real.natLog_le_logb n 2
    rw [Real.logb] at h
    push_cast at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hcR : ((n ^ 2 : ℕ) : ℝ) ≤ ((C ^ 2 * g ^ 2 * Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at hcR
  have hs := Real.sqrt_pos.mpr hL
  have hsq := Real.sq_sqrt hL.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ hs]
  have hCg : (0 : ℝ) ≤ (C : ℝ) ^ 2 * (g : ℝ) ^ 2 := by positivity
  have h4 : (n : ℝ) ^ 2 ≤ (2 * C * g * Real.sqrt (Real.log n)) ^ 2 := by
    rw [mul_pow, hsq]
    nlinarith [mul_le_mul_of_nonneg_left key hCg]
  have h0 : (0 : ℝ) ≤ 2 * C * g * Real.sqrt (Real.log n) := by positivity
  have := (pow_le_pow_iff_left₀ (Nat.cast_nonneg n) h0 (by norm_num : (2 : ℕ) ≠ 0)).mp h4
  linarith
