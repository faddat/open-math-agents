import OMAReductions.R_Erdos579_erdos_579_R2
import Mathlib

open Filter SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R2.H1 := by
  intro h δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨k, hk, hev⟩ := h (m + 1) (Nat.succ_pos m)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / k, by positivity, ?_⟩
  filter_upwards [hev] with n hn G hG hE
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδ' : 1 < δ * ((m : ℝ) + 1) := by
    rw [div_lt_iff₀ hm1] at hm
    linarith
  have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hR : ((n ^ 2 : ℕ) : ℝ) ≤ (((m + 1) * G.edgeFinset.card : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hN : n ^ 2 ≤ (m + 1) * G.edgeFinset.card := by exact_mod_cast hR
  have h2 := hn G hG hN
  have h2R : (n : ℝ) ≤ (k : ℝ) * (G.indepNum : ℝ) := by exact_mod_cast h2
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hkR]
  linarith
