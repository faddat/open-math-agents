import OMAStatements.S_mo_152194
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  have hpos : 0 < |a| := abs_pos.mpr ha
  have hne : |a| ≠ 0 := hpos.ne'
  refine ⟨fun k hk => ?_, ⟨1, one_ne_zero, by simp⟩, by field_simp⟩
  rw [abs_mul]
  have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  nlinarith
