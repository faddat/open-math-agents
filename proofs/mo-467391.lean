import OMAStatements.S_mo_467391
import Mathlib

open OMA.S_mo_467391


theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  intro f
  constructor
  · intro ξ
    have hae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ (0:ℝ) := by
      rw [MeasureTheory.ae_iff]; simp
    apply MeasureTheory.integral_eq_zero_of_ae
    filter_upwards [hae] with x hx
    simp [f, hx]
  · intro hc
    have ho : IsOpen {x : ℝ | (1:ℝ)/2 < f x} := isOpen_lt continuous_const hc
    have he : {x : ℝ | (1:ℝ)/2 < f x} = {0} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, f]
      split_ifs with h <;> simp [h] <;> norm_num
    rw [he] at ho
    exact not_isOpen_singleton (0:ℝ) ho
