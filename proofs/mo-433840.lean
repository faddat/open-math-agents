import OMAStatements.S_mo_433840
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, fun b hb h => ?_⟩
  have hn : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
  have hp : 0 < (Complex.normSq b)⁻¹ := inv_pos.mpr hn
  have e : b * star b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  rw [← mul_inv, e, ← Complex.ofReal_inv] at h
  have h3 := congrArg Complex.re h
  simp at h3
  linarith
