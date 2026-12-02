import OMAStatements.S_mo_291030
import Mathlib

theorem OMA.mo291030_eval {d n : ℕ} (p : ℕ) (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin d → ℝ) :
    MvPolynomial.eval x (OMA.S_mo_291030.normForm p A) = ∑ i : Fin n, (A x i) ^ p := by
  simp only [OMA.S_mo_291030.normForm, map_sum, map_pow, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  conv_rhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (x j) : Fin d → ℝ) = x j • Pi.single j 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]]
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p hp0 hp A B hA hB
  have habs : ∀ y : Fin n → ℝ, ∑ i, |y i| ^ p = ∑ i, (y i) ^ p := fun y =>
    Finset.sum_congr rfl fun i _ => hp.pow_abs _
  constructor
  · rintro ⟨e, he⟩
    let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      (LinearEquiv.ofInjective A hA).trans (e.trans (LinearEquiv.ofInjective B hB).symm)
    refine ⟨T, ?_⟩
    apply MvPolynomial.funext
    intro x
    rw [OMA.mo291030_eval, OMA.mo291030_eval]
    have hBT : B (T x) = (e ⟨A x, LinearMap.mem_range_self A x⟩ : Fin n → ℝ) := by
      have : ((LinearEquiv.ofInjective B hB (T x)) : Fin n → ℝ) = B (T x) := rfl
      have h2 : (LinearEquiv.ofInjective B hB) (T x) = e ⟨A x, LinearMap.mem_range_self A x⟩ := by
        simp only [T, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        rfl
      rw [← this, h2]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    have h3 := he ⟨A x, LinearMap.mem_range_self A x⟩
    rw [habs, habs] at h3
    rw [hBT]
    exact h3.symm
  · rintro ⟨T, hT⟩
    let e : A.range ≃ₗ[ℝ] B.range :=
      (LinearEquiv.ofInjective A hA).symm.trans (T.trans (LinearEquiv.ofInjective B hB))
    refine ⟨e, ?_⟩
    rintro ⟨y, x, rfl⟩
    have hx : (LinearEquiv.ofInjective A hA).symm ⟨A x, LinearMap.mem_range_self A x⟩ = x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    have he : (e ⟨A x, LinearMap.mem_range_self A x⟩ : Fin n → ℝ) = B (T x) := by
      simp only [e, LinearEquiv.trans_apply, hx]
      rfl
    have := congrArg (MvPolynomial.eval x) hT
    rw [OMA.mo291030_eval, OMA.mo291030_eval] at this
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at this
    rw [he, habs, habs, ← this]
