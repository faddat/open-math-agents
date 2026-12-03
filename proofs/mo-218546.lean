import OMAStatements.S_mo_218546
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hz1 : (1 - z) ≠ 0 := by
    intro h
    have h' : z = 1 := by linear_combination -h
    rw [h'] at hz
    simp at hz
  have hn : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hz1
  rw [mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.div_re, ← add_div]
  apply div_pos _ hn
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
  rw [Complex.normSq_apply] at hz
  nlinarith
