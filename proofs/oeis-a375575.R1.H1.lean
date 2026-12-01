import OMAReductions.R_oeis_a375575_R1
import Mathlib

lemma OMA.P_oeis_a375575_R1_H1.key (X Y : ℕ → ℕ)
    (h1 : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |10 * ((X N : ℕ) : ℤ) - 1 * ((Y N : ℕ) : ℤ)| < 10 * ((Y N : ℕ) : ℤ)) :
    Filter.Tendsto (fun N : ℕ => (X N : ℝ) / (Y N : ℝ)) Filter.atTop (nhds (1 / 10 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h1 k
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hR : ((k : ℝ) + 1) * |10 * (X n : ℝ) - Y n| < 10 * Y n := by
    have := (Int.cast_lt (R := ℝ)).mpr h
    push_cast at this
    simpa using this
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk
    linarith
  have habs := abs_nonneg (10 * (X n : ℝ) - Y n)
  have hnpos : (0 : ℝ) < Y n := by
    by_contra hc
    push Not at hc
    nlinarith
  rw [Real.dist_eq]
  have e' : (X n : ℝ) / Y n - 1 / 10 = (10 * X n - Y n) / (10 * Y n) := by
    field_simp
  rw [e', abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 * Y n), div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hR hε, mul_le_mul_of_nonneg_left hk'.le habs]

theorem OMA.solution : OMA.R_oeis_a375575_R1.H1 := by
  intro h d hd
  exact OMA.P_oeis_a375575_R1_H1.key _ _ (h d hd)
