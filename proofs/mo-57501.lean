import OMAStatements.S_mo_57501
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, h2, h3⟩
  have e1 := congrArg (fun q : Quaternion ℚ => q.re) h1
  have e3 := congrArg (fun q : Quaternion ℚ => q.re) h3
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, one_mul] at e1 e3
  have a1 : OMA.S_mo_57501.qi.re = 0 := rfl
  have a2 : OMA.S_mo_57501.qi.imI = 1 := rfl
  have a3 : OMA.S_mo_57501.qi.imJ = 0 := rfl
  have a4 : OMA.S_mo_57501.qi.imK = 0 := rfl
  have b1 : OMA.S_mo_57501.qj.re = 0 := rfl
  have b2 : OMA.S_mo_57501.qj.imI = 0 := rfl
  have b3 : OMA.S_mo_57501.qj.imJ = 1 := rfl
  have b4 : OMA.S_mo_57501.qj.imK = 0 := rfl
  simp only [a1, a2, a3, a4, b1, b2, b3, b4] at e1 e3
  norm_num at e1 e3
  linarith
