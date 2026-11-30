import OMAReductions.R_oeis_a390395_R1
import Mathlib

/-!
# Proof of `oeis-a390395.R1.H1`

Bridge: `|a n / n - 1/2| = |2 a n - n| / (2 n) < 1/(k+1)` from the integer bound, for every `k`.
-/

theorem OMA.solution : OMA.R_oeis_a390395_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hi := hN n hnN
  have hr : ((k : ℝ) + 1) * |2 * (OMA.S_oeis_a390395.a n : ℝ) - n| < 2 * (n : ℝ) := by
    have h2 := (Int.cast_lt (R := ℝ)).mpr hi
    push_cast at h2
    simpa using h2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.dist_eq]
  have e : (OMA.S_oeis_a390395.a n : ℝ) / n - 1 / 2
      = (2 * (OMA.S_oeis_a390395.a n : ℝ) - n) / (2 * n) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_lt_iff₀ (by positivity)]
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  have hx := abs_nonneg (2 * (OMA.S_oeis_a390395.a n : ℝ) - n)
  nlinarith [mul_lt_mul_of_pos_left hr hε, mul_nonneg (sub_nonneg.mpr hk'.le) hx]
