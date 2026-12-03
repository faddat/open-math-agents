import OMAStatements.S_mo_452713
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_452713.main := by
  intro Ω hΩ M
  refine ⟨(|M| + 1) / MeasureTheory.volume.real Ω, fun x => hasFDerivAt_const _ x, ?_⟩
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul]
  rw [abs_of_pos (by positivity), mul_div_cancel₀ _ hΩ.ne']
  linarith [le_abs_self M]
