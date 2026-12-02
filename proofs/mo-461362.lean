import OMAStatements.S_mo_461362
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461362.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ c u v w
    simp only [OMA.S_mo_461362.cubic]
    ring
  · intro K _ c u v t
    simp only [OMA.S_mo_461362.chart, OMA.S_mo_461362.cubic]
    ring
  · intro K _ c x y z w hz hw h
    have hh : OMA.S_mo_461362.cubic c (x / z) (y / z) 1 = w ^ 2 / z ^ 3 := by
      rw [h]
      unfold OMA.S_mo_461362.cubic
      field_simp
    simp only [OMA.S_mo_461362.chart, hh]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> field_simp
  · intro K _ c u v t ht hc
    simp only [OMA.S_mo_461362.chart]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp
