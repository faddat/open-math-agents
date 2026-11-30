import OMAReductions.R_oeis_a342676_R1
import Mathlib

/-!
# Proof of `oeis-a342676.R1.H1`

Bridge: `(k+1) |10 a(n) - 9n| < 10n` gives `|a(n)/n - 9/10| < 1/(k+1)`, so `a(n)/n → 9/10`.
-/

namespace A342Bridge

lemma gen (c : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |10 * ((c n : ℕ) : ℤ) - 9 * ((n : ℕ) : ℤ)| < 10 * ((n : ℕ) : ℤ)) :
    Filter.Tendsto (fun n : ℕ => (c n : ℝ) / n) Filter.atTop (nhds (9 / 10)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have hz := hN n hn
  have hr : ((k:ℝ) + 1) * |10 * (c n : ℝ) - 9 * (n : ℝ)| < 10 * (n : ℝ) := by
    have := (Int.cast_lt (R := ℝ)).mpr hz
    push_cast at this
    simpa using this
  have hk1 : (0:ℝ) < k + 1 := by positivity
  have hnpos : (0:ℝ) < (n : ℝ) := by
    have : (0:ℝ) ≤ ((k:ℝ) + 1) * |10 * (c n : ℝ) - 9 * (n : ℝ)| := by positivity
    linarith
  rw [Real.dist_eq]
  have e : (c n : ℝ) / n - 9 / 10 = (10 * (c n : ℝ) - 9 * (n : ℝ)) / (10 * (n : ℝ)) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 10 * (n : ℝ)), div_lt_iff₀ (by positivity)]
  have h3 : |10 * (c n : ℝ) - 9 * (n : ℝ)| < 10 * (n : ℝ) / (k + 1) := by
    rw [lt_div_iff₀ hk1]; linarith
  have h4 : 10 * (n : ℝ) / (k + 1) = 1 / (k + 1) * (10 * (n : ℝ)) := by ring
  rw [h4] at h3
  exact h3.trans (mul_lt_mul_of_pos_right hk (by positivity))

end A342Bridge

theorem OMA.solution : OMA.R_oeis_a342676_R1.H1 := fun h =>
  A342Bridge.gen (fun n => OMA.S_oeis_a342676.a n) h
