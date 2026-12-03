import OMAStatements.S_mo_507083
import Mathlib

open Polynomial in
theorem OMA.poly_507083 (c : ℝ) (a d : Fin 4 → ℝ)
    (key : ∀ s : ℝ, 2 * s ^ 4 + 32 * s ^ 2 = c * ∏ i, (a i + d i * s)) : False := by
  let p : ℝ[X] := C c * ∏ i, (C (a i) + C (d i) * X)
  have hp : (2 * X ^ 4 + 32 * X ^ 2 : ℝ[X]) = p := by
    apply Polynomial.funext
    intro s
    simp only [p, eval_mul, eval_C, eval_prod, eval_add, eval_X, eval_pow, eval_ofNat]
    exact key s
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hp
    have := congrArg (Polynomial.eval 1) hp
    simp at this
    norm_num at this
  have hq : Irreducible (X ^ 2 + C 16 : ℝ[X]) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_add_C]; simp
    · intro x hx
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
      nlinarith [sq_nonneg x]
  have hdvd : (X ^ 2 + C 16 : ℝ[X]) ∣ p := by
    rw [← hp]
    exact ⟨2 * X ^ 2, by rw [show (C 16 : ℝ[X]) = 16 from map_ofNat C 16]; ring⟩
  have hpr := hq.prime
  rcases hpr.dvd_or_dvd hdvd with h | h
  · have hc : c ≠ 0 := by
      intro hc; apply hp0; show C c * _ = 0; rw [hc, map_zero, zero_mul]
    exact hpr.not_isUnit (isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr (Ne.isUnit hc)))
  · obtain ⟨i, _, hi⟩ := (hpr.dvd_finsetProd_iff _).mp h
    have hne : (C (a i) + C (d i) * X : ℝ[X]) ≠ 0 := by
      intro h0; apply hp0
      simp only [p]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
    have h1 := Polynomial.natDegree_le_of_dvd hi hne
    rw [natDegree_X_pow_add_C] at h1
    have h2 : (C (a i) + C (d i) * X : ℝ[X]).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans zero_le_one) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    omega

theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  intro x y t L
  refine ⟨∏ j, (L j - t) + ∏ j, (L j + t), ?_, ?_, ?_⟩
  · intro a b
    simp only [L, x, y, t, map_add, map_prod, map_sub, Fin.prod_univ_four]
    simp
    ring
  · intro z i
    constructor
    · intro h
      rw [map_add, map_prod, map_prod,
        Finset.prod_eq_zero (f := fun j => MvPolynomial.eval z (L j + t)) (Finset.mem_univ i) h, add_zero]
    · intro h
      rw [map_add, map_prod, map_prod,
        Finset.prod_eq_zero (f := fun j => MvPolynomial.eval z (L j - t)) (Finset.mem_univ i) h, zero_add]
  · rintro ⟨c, a, b, d, hF⟩
    apply OMA.poly_507083 c a d
    intro s
    have := congrArg (MvPolynomial.eval ![1, 0, s]) hF
    simp only [L, x, y, t, map_add, map_prod, map_sub, map_mul, Fin.prod_univ_four,
      MvPolynomial.eval_X, MvPolynomial.eval_C] at this
    simp at this
    rw [Fin.prod_univ_four]
    linear_combination this
