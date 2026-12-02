import OMAStatements.S_mo_212117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, hu⟩ := hu
  have hinv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R ((u⁻¹ : Rˣ) : R) ((u⁻¹ : Rˣ) : R)) (u : R) :=
    hasFDerivAt_ringInverse u
  rw [hu] at hinv
  have hYinv : HasDerivAt (fun s => Ring.inverse (Y s))
      ((-ContinuousLinearMap.mulLeftRight ℝ R ((u⁻¹ : Rˣ) : R) ((u⁻¹ : Rˣ) : R)) (B t * Y t)) t :=
    hinv.comp_hasDerivAt t hY
  have h := hX.mul hYinv
  refine h.congr_deriv ?_
  have hr : Ring.inverse (Y t) = ((u⁻¹ : Rˣ) : R) := by rw [← hu, Ring.inverse_unit]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hr]
  rw [← hu]
  simp only [mul_assoc, Units.mul_inv, mul_one, mul_neg]
  abel
