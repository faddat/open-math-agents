import OMAStatements.S_arxiv_2209_06667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06667.main := by
  intro V κ K s q hV hκ hK hs hq hVb heq
  by_contra hq2
  push Not at hq2
  have h1 : s / (K + s) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h2 : (s / (K + s)) / V ≤ 1 / V := div_le_div_of_nonneg_right h1 hV.le
  have h3 : 1 / V ≤ (1 + 2 * κ) / 4 := by
    rw [div_le_div_iff₀ hV (by norm_num)]
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * κ)).1 hVb
    nlinarith [this]
  have h4 : (1 : ℝ) / 3 < q / (1 + q) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have h5 : κ / 2 ≤ 2 * κ * q ^ 2 := by
    have hq4 : (1 : ℝ) / 4 ≤ q ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hq4 hκ]
  linarith
