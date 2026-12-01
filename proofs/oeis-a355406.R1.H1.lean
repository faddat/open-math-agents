import OMAReductions.R_oeis_a355406_R1
import Mathlib

private lemma bridge_aux (c N k : ℕ) (ε : ℝ) (hk2 : 1 < ε * ((k:ℝ) + 1))
    (h1 : ((k : ℤ) + 1) * |16 * ((c : ℕ) : ℤ) - 1 * ((N : ℕ) : ℤ)| < 16 * ((N : ℕ) : ℤ)) :
    dist ((c : ℝ) / (N : ℝ)) (1 / 16 : ℝ) < ε := by
  have hpos : (0:ℤ) < 16 * (N : ℤ) := lt_of_le_of_lt (by positivity) h1
  have hN : (0:ℝ) < N := by
    have : (0:ℤ) < N := by omega
    exact_mod_cast this
  have hR : ((k:ℝ) + 1) * |16 * (c : ℝ) - 1 * (N : ℝ)| < 16 * (N : ℝ) := by
    have := (Int.cast_lt (R := ℝ)).mpr h1
    push_cast at this
    exact this
  rw [Real.dist_eq]
  have he : (c : ℝ) / N - 1 / 16 = (16 * (c : ℝ) - 1 * N) / (16 * N) := by
    field_simp
  rw [he, abs_div, abs_of_pos (by positivity : (0:ℝ) < 16 * N), div_lt_iff₀ (by positivity)]
  have ha := abs_nonneg (16 * (c : ℝ) - 1 * (N : ℝ))
  nlinarith [mul_le_mul_of_nonneg_left hk2.le ha]

theorem OMA.solution : OMA.R_oeis_a355406_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hk2 : 1 < ε * ((k:ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk
    linarith
  obtain ⟨N₀, hN⟩ := h k
  exact ⟨N₀, fun N hN' => bridge_aux _ N k ε hk2 (hN N hN')⟩
