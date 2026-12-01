import OMAReductions.R_oeis_a369967_R1
import Mathlib

/-! Bridge: integer bounds on the partial sums give the limit `1/5`. -/

namespace OMA.RatioBridge

/-- Integer bounds `(k+1)|c f(N) - b N| < c N` for all large `N` give `f(N)/N → b/c`. -/
theorem tendsto_of_int_bounds (f : ℕ → ℕ) (b c : ℕ) (hc : 0 < c)
    (h : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |(c : ℤ) * ((f N : ℕ) : ℤ) - (b : ℤ) * ((N : ℕ) : ℤ)| < (c : ℤ) * ((N : ℕ) : ℤ)) :
    Filter.Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ)) Filter.atTop (nhds ((b : ℝ) / c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hb := hN₀ N (le_of_max_le_left hN)
  have hbR : ((k : ℝ) + 1) * |(c : ℝ) * (f N : ℝ) - (b : ℝ) * (N : ℝ)| < (c : ℝ) * (N : ℝ) := by
    exact_mod_cast hb
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hcN : (0 : ℝ) < c * N := mul_pos hcpos hNpos
  rw [Real.dist_eq]
  have heq : (f N : ℝ) / N - b / c = ((c : ℝ) * f N - b * N) / (c * N) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hcN, div_lt_iff₀ hcN]
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have : |(c : ℝ) * (f N : ℝ) - (b : ℝ) * (N : ℝ)| < (c * N) / (k + 1) := by
    rw [lt_div_iff₀ hk1]; linarith
  calc |(c : ℝ) * (f N : ℝ) - (b : ℝ) * (N : ℝ)| < (c * N) / (k + 1) := this
    _ = 1 / ((k : ℝ) + 1) * (c * N) := by ring
    _ ≤ ε * (c * N) := by
        apply mul_le_mul_of_nonneg_right (le_of_lt hk) (le_of_lt hcN)

end OMA.RatioBridge

theorem OMA.solution : OMA.R_oeis_a369967_R1.H1 := by
  intro h
  have key := OMA.RatioBridge.tendsto_of_int_bounds
    (fun N => ∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n) 1 5 (by norm_num) (by
      intro k
      obtain ⟨N₀, hN₀⟩ := h k
      exact ⟨N₀, fun N hN => by simpa using hN₀ N hN⟩)
  simpa using key
