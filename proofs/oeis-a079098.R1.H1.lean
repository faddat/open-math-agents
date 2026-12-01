import OMAReductions.R_oeis_a079098_R1
import Mathlib

/-! Bridge: `(q - p - 1)^2 < 4p` gives `√q - √p < 1`, since then `q < p + 1 + 2√p = (√p + 1)^2`. -/

namespace OMA.A079098R1H1

theorem sqrt_sub_lt_one (p q : ℕ) (h : (q - p - 1) ^ 2 < 4 * p) :
    Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1 := by
  rcases le_or_gt q p with hqp | hqp
  · have : Real.sqrt (q : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hqp)
    linarith
  · obtain ⟨d, rfl⟩ : ∃ d, q = p + 1 + d := ⟨q - p - 1, by omega⟩
    have hd : d = p + 1 + d - p - 1 := by omega
    rw [← hd] at h
    have hdR : ((d : ℝ)) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast h
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hs := Real.sq_sqrt hp0
    have hs0 := Real.sqrt_nonneg (p : ℝ)
    have hd2 : (d : ℝ) < 2 * Real.sqrt p := by
      have h2 : ((d : ℝ)) ^ 2 < (2 * Real.sqrt p) ^ 2 := by nlinarith
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
    have hq : ((p + 1 + d : ℕ) : ℝ) < (Real.sqrt p + 1) ^ 2 := by
      push_cast; nlinarith
    have : Real.sqrt ((p + 1 + d : ℕ) : ℝ) < Real.sqrt p + 1 := by
      rw [Real.sqrt_lt' (by positivity)]; exact hq
    linarith

end OMA.A079098R1H1

theorem OMA.solution : OMA.R_oeis_a079098_R1.H1 := by
  intro h i hi
  exact OMA.A079098R1H1.sqrt_sub_lt_one _ _ (h i hi)
