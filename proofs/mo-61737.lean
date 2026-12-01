import OMAStatements.S_mo_61737

open OMA.S_mo_61737

lemma OMAH61737.rhoExt_eq (Y t : ℝ) : rhoExt Y t = Y * t := by
  unfold rhoExt
  split_ifs with h
  · unfold rho boundaryCurve
    rw [dif_pos h]
    change Y / (1 / t) = Y * t
    rw [div_div_eq_mul_div, div_one]
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_61737.main := by
  intro Y hY
  refine ⟨fun z => ?_, fun t ht => ?_, fun t _ => OMAH61737.rhoExt_eq Y t, ?_, hY.ne'⟩
  · unfold rho u
    rw [mul_one_div]
  · unfold rhoExt
    rw [dif_pos ht]
  · have : rhoExt Y = fun t => Y * t := funext (OMAH61737.rhoExt_eq Y)
    rw [this]
    simpa using (hasDerivAt_id (0:ℝ)).const_mul Y
