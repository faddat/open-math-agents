import OMAStatements.S_mo_417927
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x₀ B hB hnonneg hmax hg hlap hpde x
  have h1 : f x₀ ≤ B := by nlinarith [hnonneg x₀, mul_le_mul_of_nonneg_right hg (hnonneg x₀)]
  exact (hmax x).trans h1
