import OMAReductions.R_oeis_a306224_R1
import Mathlib

open Filter OMA.S_oeis_a306224

theorem OMA.solution : OMA.R_oeis_a306224_R1.H1 := by
  intro h
  rw [tendsto_order]
  refine ⟨fun b hb => Filter.Eventually.of_forall (fun n => lt_of_lt_of_le hb
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / b)
  have hk0 : 0 < k := by
    have : (0 : ℝ) < 1 / b := by positivity
    exact_mod_cast this.trans hk
  filter_upwards [h k hk0, eventually_ge_atTop 2] with n hn hn2
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [div_lt_iff₀ hlogn]
  have hkb : 1 < b * k := by
    rw [div_lt_iff₀ hb] at hk
    linarith
  rcases Nat.eq_zero_or_pos (a n) with h0 | h0
  · rw [h0]; simp; positivity
  · have hc : ((a n : ℕ) : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn
    have hl := Real.log_le_log (by positivity) hc
    rw [Real.log_pow] at hl
    have hla : 0 ≤ Real.log (a n : ℝ) := Real.log_natCast_nonneg _
    nlinarith [mul_nonneg (sub_pos.mpr hkb).le hla]
