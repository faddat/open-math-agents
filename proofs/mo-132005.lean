import OMAStatements.S_mo_132005

-- Credit: @faddat

open MvPolynomial in
theorem OMA.finrank_hom (n : ℕ) :
    Module.finrank ℚ (homogeneousSubmodule (Fin 3) ℚ n) = (n + 2).choose n := by
  rw [homogeneousSubmodule_eq_finsupp_supported]
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := ℚ) (S := ℚ)
    {d : Fin 3 →₀ ℕ | d.degree = n}).finrank_eq]
  have hs : {d : Fin 3 →₀ ℕ | d.degree = n} =
      ↑((Finset.univ : Finset (Fin 3)).finsuppAntidiag n) := by
    ext d
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [hs, Module.finrank_finsupp_self]
  simp [Finset.card_finsuppAntidiag_nat_eq_choose, add_comm]

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132005.main) := by
  intro h
  let _ : GradedAlgebra (homogeneousSubmodule (Fin 3) ℚ) := MvPolynomial.gradedAlgebra
  have h0 : homogeneousSubmodule (Fin 3) ℚ 0 =
      LinearMap.range (Algebra.linearMap ℚ (MvPolynomial (Fin 3) ℚ)) := by
    ext p
    simp only [mem_homogeneousSubmodule, LinearMap.mem_range, Algebra.linearMap_apply]
    constructor
    · intro hp
      have ht : p.totalDegree = 0 := Nat.le_zero.mp hp.totalDegree_le
      rw [totalDegree_eq_zero_iff_eq_C] at ht
      exact ⟨p.coeff 0, by rw [ht]; simp [MvPolynomial.algebraMap_eq]⟩
    · rintro ⟨c, rfl⟩
      exact isHomogeneous_C _ c
  have h1 : Module.Finite ℚ (homogeneousSubmodule (Fin 3) ℚ 1) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 3) ℚ 1)
  have h2 : Algebra.adjoin ℚ ((homogeneousSubmodule (Fin 3) ℚ 1 : Set (MvPolynomial (Fin 3) ℚ)))
      = ⊤ := by
    apply top_le_iff.mp
    rw [← adjoin_range_X]
    apply Algebra.adjoin_mono
    rintro _ ⟨i, rfl⟩
    exact isHomogeneous_X ℚ i
  have h3 : ∃ x ∈ homogeneousSubmodule (Fin 3) ℚ 1, x ∈ nonZeroDivisors (MvPolynomial (Fin 3) ℚ) :=
    ⟨X 0, isHomogeneous_X ℚ 0, mem_nonZeroDivisors_of_ne_zero (X_ne_zero 0)⟩
  let Q : MvPolynomial (Fin 3) ℚ := X 0 ^ 2
  have hQ : Q ∈ homogeneousSubmodule (Fin 3) ℚ 2 := (isHomogeneous_X ℚ 0).pow 2
  let V : Submodule ℚ (MvPolynomial (Fin 3) ℚ) :=
    (homogeneousSubmodule (Fin 3) ℚ 1).map (LinearMap.mulLeft ℚ Q)
  have hV : V ≤ homogeneousSubmodule (Fin 3) ℚ 3 := by
    rintro _ ⟨l, hl, rfl⟩
    exact IsHomogeneous.mul hQ hl
  have hVr : Module.finrank ℚ V ≤ 3 := by
    have := Submodule.finrank_map_le (LinearMap.mulLeft ℚ Q) (homogeneousSubmodule (Fin 3) ℚ 1)
    rw [OMA.finrank_hom 1] at this
    simpa using this
  have hlt : Module.finrank ℚ V + Module.finrank ℚ (homogeneousSubmodule (Fin 3) ℚ (3 - 1)) <
      Module.finrank ℚ (homogeneousSubmodule (Fin 3) ℚ 3) := by
    rw [OMA.finrank_hom 3, show (3 - 1 : ℕ) = 2 from rfl, OMA.finrank_hom 2]
    have e1 : (3 + 2 : ℕ).choose 3 = 10 := by decide
    have e2 : (2 + 2 : ℕ).choose 2 = 6 := by decide
    omega
  obtain ⟨x, hx1, hxn, hx⟩ := h ℚ (MvPolynomial (Fin 3) ℚ) (homogeneousSubmodule (Fin 3) ℚ)
    h0 h1 h2 h3 3 (by norm_num) V hV hlt
  have hm : x * Q ∈ V := ⟨x, hx1, by simp [mul_comm]⟩
  have hz := hx Q hQ hm
  rcases mul_eq_zero.mp hz with hx0 | hQ0
  · exact nonZeroDivisors.ne_zero hxn hx0
  · exact pow_ne_zero 2 (X_ne_zero (0 : Fin 3)) hQ0
