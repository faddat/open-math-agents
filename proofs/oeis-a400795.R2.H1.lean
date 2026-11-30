import OMAReductions.R_oeis_a400795_R2
import Mathlib

-- Step oeis-a400795.R2.H1: integer density bounds give density zero.

theorem OMA.solution : OMA.R_oeis_a400795_R2.H1 := by
  unfold OMA.R_oeis_a400795_R2.H1
  rintro ⟨hinf, h⟩
  refine ⟨hinf, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h (⌈1 / ε⌉₊ + 1)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hb := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  set c := OMA.S_oeis_a400795.initialCount N
  have hbR : ((⌈1 / ε⌉₊ : ℝ) + 1) * (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast hb
  have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : 1 / ε * ε = 1 := by field_simp
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by linarith)]
  have h4 : 1 / ε * (ε * c) = c := by field_simp
  have h5 := mul_le_mul_of_nonneg_left hbR hε.le
  have h6 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hε.le hc0)
  have h7 : 0 < ε * (N : ℝ) := by positivity
  rcases eq_or_lt_of_le hc0 with h0 | h0
  · rw [← h0]; linarith
  · nlinarith [mul_pos hε h0]
