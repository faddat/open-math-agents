import OMAReductions.R_oeis_a379061_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_oeis_a379061_R1.H1 := by
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  all_goals
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
    have hk2 : 1 < ε * ((m:ℝ) + 1) := by
      rw [div_lt_iff₀ hm1] at hm
      linarith
  · filter_upwards [h1 m, eventually_ge_atTop 1] with n hn hn1
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hR : ((m:ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m:ℝ) + 2) * n := by
      exact_mod_cast hn
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hk2.le (by linarith : (0:ℝ) ≤ n)]
  · refine ((h2 m).and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ => ?_
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hR : (m:ℝ) * n ≤ ((m:ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hk2.le (by linarith : (0:ℝ) ≤ n)]
  · filter_upwards [h3 m, eventually_ge_atTop 1] with n hn hn1
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hR : -(((m:ℝ) + 2) * n) ≤ ((m:ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hk2.le (by linarith : (0:ℝ) ≤ n)]
  · refine ((h4 m).and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ => ?_
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hR : ((m:ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ -((m:ℝ) * n) := by
      exact_mod_cast hn
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hk2.le (by linarith : (0:ℝ) ≤ n)]
