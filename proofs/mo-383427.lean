import OMAStatements.S_mo_383427
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x u
  have hin : HasDerivAt (fun s => (1+x)*Real.exp (-s) - 1) ((1+x) * (Real.exp (-t) * -1)) t :=
    (((hasDerivAt_neg t).exp).const_mul (1+x)).sub_const 1
  have h1 := ((hasDerivAt_neg t).exp).mul ((hf _).comp t hin)
  have hin2 : HasDerivAt (fun y => (1+y)*Real.exp (-t) - 1) (1 * Real.exp (-t)) x :=
    (((hasDerivAt_id x).const_add 1).mul_const (Real.exp (-t))).sub_const 1
  have h2 := ((hasDerivAt_id x).const_add 1).mul (((hf _).comp x hin2).const_mul (Real.exp (-t)))
  exact ⟨_, _, h1, h2, by simp; ring⟩
