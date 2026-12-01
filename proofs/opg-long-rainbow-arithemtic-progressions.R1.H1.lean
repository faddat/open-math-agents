import OMAReductions.R_opg_long_rainbow_arithemtic_progressions_R1
import Mathlib

/-!
# Proof of `opg-long-rainbow-arithemtic-progressions.R1.H1`

Bridge: take `c₁ = 1/a` and `c₂ = b + 1`; the natural-number bounds `k² ≤ a T_k` and
`T_k ≤ b k²` cast to the reals give `k²/a ≤ T_k ≤ (b+1) k²`.
-/

theorem OMA.solution : OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1 := by
  rintro ⟨a, b, ha, h⟩
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨1 / (a : ℝ), (b : ℝ) + 1, by positivity, by positivity, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := h k hk
  have h1R : ((k : ℝ)) ^ 2 ≤ (a : ℝ) * (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) := by
    exact_mod_cast h1
  have h2R : (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) ≤ (b : ℝ) * (k : ℝ) ^ 2 := by
    exact_mod_cast h2
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ haR]
    linarith
  · nlinarith [sq_nonneg (k : ℝ)]
