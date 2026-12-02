import OMAStatements.S_mo_127106
import Mathlib

open OMA.S_mo_127106 in
theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  let φ : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  have hφc : φ c = 1 := by
    simp only [c, map_mul, map_inv]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_one]
    abel
  have hφw : φ w = Multiplicative.ofAdd 2014 := by
    simp only [w, x, y, map_mul, map_pow, φ, FreeGroup.lift_apply_of]
    rw [← ofAdd_nsmul, ← ofAdd_add]
    norm_num
  have key : ∀ a b : FreeGroup (Fin 2), IsConj a b → φ a = φ b := fun a b hab =>
    isConj_iff_eq.mp (MonoidHom.map_isConj φ hab)
  refine ⟨?_, ?_, ?_, ?_⟩
  · set N := Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2)))
    rw [← QuotientGroup.eq_one_iff (N := N)]
    have hw : (QuotientGroup.mk w : FreeGroup (Fin 2) ⧸ N) = 1 :=
      (QuotientGroup.eq_one_iff w).mpr (Subgroup.subset_normalClosure rfl)
    simp only [w, QuotientGroup.mk_mul, QuotientGroup.mk_pow] at hw
    have hx : (QuotientGroup.mk x : FreeGroup (Fin 2) ⧸ N) = ((QuotientGroup.mk y) ^ 2013)⁻¹ :=
      eq_inv_of_mul_eq_one_left hw
    simp only [c, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hx]
    group
  · decide
  · intro h
    have := key _ _ h
    rw [hφc, hφw] at this
    exact absurd (congrArg Multiplicative.toAdd this) (by simp)
  · intro h
    have := key _ _ h
    have hwi : φ w⁻¹ = (Multiplicative.ofAdd (2014 : ℤ))⁻¹ := by
      rw [MonoidHom.map_inv, hφw]
    rw [hφc, hwi] at this
    have h3 := congrArg Multiplicative.toAdd this
    rw [toAdd_one, toAdd_inv, toAdd_ofAdd] at h3
    norm_num at h3
