import OMAReductions.R_mo_479710_R1
import Mathlib

/-! Bridge: `(k+1)|2 s(n) - n| < 2 n` gives `|s(n)/n - 1/2| < 1/(k+1)`, and every `ε > 0`
exceeds some `1/(k+1)`. -/

namespace MO479710H1

open Filter Topology

lemma key (A B : ℕ) (c d : ℝ) (hc : 0 < c) (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hk : 1 / ((k : ℝ) + 1) < ε)
    (hi : ((k : ℝ) + 1) * |c * (A : ℝ) - d * (B : ℝ)| < c * (B : ℝ)) :
    dist ((A : ℝ) / (B : ℝ)) (d / c) < ε := by
  have hx := abs_nonneg (c * (A : ℝ) - d * (B : ℝ))
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcB : 0 < c * (B : ℝ) := lt_of_le_of_lt (mul_nonneg hk0.le hx) hi
  have hB : (0 : ℝ) < B := by
    by_contra h
    push_neg at h
    nlinarith
  rw [Real.dist_eq]
  have e : (A : ℝ) / B - d / c = (c * (A : ℝ) - d * B) / (c * B) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e, abs_div, abs_of_pos hcB, div_lt_iff₀ hcB]
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk0] at hk
    linarith
  nlinarith [mul_lt_mul_of_pos_left hi hε, mul_nonneg (sub_nonneg.mpr hk'.le) hx]

theorem bridge (s : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * ((s n : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| < 2 * ((n : ℕ) : ℤ)) :
    Tendsto (fun n : ℕ => (s n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have hi : ((k : ℝ) + 1) * |2 * (s n : ℝ) - 1 * (n : ℝ)| < 2 * (n : ℝ) := by
    exact_mod_cast hN n hn
  exact key (s n) n 2 1 (by norm_num) k ε hε hk hi

end MO479710H1

theorem OMA.solution : OMA.R_mo_479710_R1.H1 := by
  intro h
  exact MO479710H1.bridge (fun n => ∑ i ∈ Finset.range (n + 1), OMA.S_mo_479710.f i) h
