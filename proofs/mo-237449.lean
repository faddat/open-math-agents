import OMAStatements.S_mo_237449
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  rintro ⟨e⟩
  have hu : IsUnit (e.symm (LaurentPolynomial.T 1)) := (LaurentPolynomial.isUnit_T 1).map e.symm
  obtain ⟨r, hr, hC⟩ := Polynomial.isUnit_iff.mp hu
  have h1 : LaurentPolynomial.T 1 = e (Polynomial.C r) := by rw [hC]; simp
  have h2 : e (Polynomial.C r) = LaurentPolynomial.C r := by
    show e (algebraMap ℂ _ r) = _
    rw [e.commutes]; rfl
  rw [h2] at h1
  have := congrArg LaurentPolynomial.degree h1
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_C hr.ne_zero] at this
  exact absurd this (by decide)
