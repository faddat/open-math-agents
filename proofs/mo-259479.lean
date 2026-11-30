import OMAStatements.S_mo_259479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259479.main := by
  intro A hA
  have hsub : OMA.S_mo_259479.quotients A ⊆ Set.Icc (1/2 : ℝ) 2 := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    obtain ⟨hx0, hx1⟩ := hA hx
    obtain ⟨hy0, hy1⟩ := hA hy
    have hy' : (0 : ℝ) < 1 + y := by linarith
    constructor
    · rw [le_div_iff₀ hy']; linarith
    · rw [div_le_iff₀ hy']; linarith
  calc MeasureTheory.volume (OMA.S_mo_259479.quotients A)
      ≤ MeasureTheory.volume (Set.Icc (1/2 : ℝ) 2) := MeasureTheory.measure_mono hsub
    _ = ENNReal.ofReal (2 - 1/2) := Real.volume_Icc
    _ ≤ ENNReal.ofReal (3/2) := by norm_num
