import OMAReductions.R_oeis_a306220_R1
import Mathlib

open OMA.S_oeis_a306220

theorem OMA.solution : OMA.R_oeis_a306220_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h (k + 1) (by omega))
  refine ⟨max N 2, fun n hn => ?_⟩
  have hpow := hN n (le_of_max_le_left hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hl0 : 0 ≤ Real.log (a n) := Real.log_natCast_nonneg _
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkl : ((k : ℝ) + 1) * Real.log (a n) ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos (a n) with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero, mul_zero]
      exact hlogn.le
    · have h1 : ((a n : ℝ)) ^ (k + 1) ≤ n := by exact_mod_cast hpow
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hl0 hlogn.le), div_lt_iff₀ hlogn]
  nlinarith [mul_lt_mul_of_pos_right hk' hlogn]
