import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R2
import Mathlib

/-!
# Proof of `Erdos1206.erdos_1206.parts.i.R2.H1`

Bridge: take `c = 1/k` and the same Sidon sets; `N ≤ k |S|` gives `N / k ≤ |S|`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R2.H1 := by
  rintro ⟨k, hk, h⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  filter_upwards [h] with N hN
  obtain ⟨S, hS1, hS2, hS3⟩ := hN
  refine ⟨S, hS1, hS2, ?_⟩
  have h3 : (N : ℝ) ≤ (k : ℝ) * (S.card : ℝ) := by exact_mod_cast hS3
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hkR]
  linarith
