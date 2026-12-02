import OMAReductions.R_opg_p_vs_pspace_R1
import Mathlib

/-! The monomial-horizon game language is in PSPACE: take the polynomial `X ^ d + C d`, whose
value at the input length is the horizon `length ^ d + d`, with the same referee `V`. -/

theorem OMA.solution : OMA.R_opg_p_vs_pspace_R1.H1 := by
  rintro ⟨d, V, hV, hL⟩
  refine ⟨_, ⟨Polynomial.X ^ d + Polynomial.C d, V, hV, fun x => ?_⟩, hL⟩
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] <;> rfl
