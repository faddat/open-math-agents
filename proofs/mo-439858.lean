import OMAStatements.S_mo_439858
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP hrel
  refine ⟨MvPolynomial.rename e P, ?_, ?_⟩
  · intro h
    apply hP
    exact MvPolynomial.rename_injective e e.injective (by rw [h, map_zero])
  · intro z
    rw [MvPolynomial.eval_rename]
    exact hrel z
