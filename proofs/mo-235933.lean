import OMAStatements.S_mo_235933
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235933.main) := by
  rintro ⟨I, hI, ⟨e⟩⟩
  obtain ⟨i⟩ : Nonempty I := inferInstance
  let R := MvPolynomial I (AlgebraicClosure ℚ)
  let F := FractionRing R
  let x : F := algebraMap R F (MvPolynomial.X i)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e.symm x) (n := 2) (by norm_num)
  have hy : (e z) ^ 2 = x := by
    rw [← map_pow, hz, RingEquiv.apply_symm_apply]
  have hint : IsIntegral R (e z) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X i), Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hy]
    exact sub_self _
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hpp : p ^ 2 = MvPolynomial.X i := by
    apply IsFractionRing.injective R F
    rw [map_pow, hp, hy]
  have hdeg := congrArg MvPolynomial.totalDegree hpp
  rw [MvPolynomial.totalDegree_X, pow_two] at hdeg
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hpp
    exact MvPolynomial.X_ne_zero i hpp.symm
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 hp0] at hdeg
  omega
