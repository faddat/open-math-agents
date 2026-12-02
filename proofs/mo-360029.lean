import OMAStatements.S_mo_360029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  intro p F _ _ hp hcard χ hχ ψ
  have hJ : (∑ a : F, χ a * χ (1 - a)) = jacobiSum χ χ := rfl
  rw [hJ]
  split_ifs with h
  · have hinv : χ = χ⁻¹ := eq_inv_of_mul_eq_one_left h
    have hJ2 : jacobiSum χ χ = jacobiSum χ χ⁻¹ := by
      conv_lhs => rw [hinv]
      rw [← hinv]
    rw [hJ2, jacobiSum_nontrivial_inv hχ]
    have hsq : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff, hcard, Nat.pow_mod]
      have : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases (p % 4) <;> norm_num
    obtain ⟨a, ha⟩ := hsq
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at ha
    have h1 := congrArg (fun φ : MulChar F ℂ => φ a) h
    simp only [MulChar.coeToFun_mul, Pi.mul_apply] at h1
    rw [MulChar.one_apply (Ne.isUnit ha0)] at h1
    rw [ha, map_mul, h1]
  · rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum (by exact_mod_cast Fintype.card_ne_zero) h
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F), pow_two]
