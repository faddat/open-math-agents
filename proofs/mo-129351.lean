import OMAStatements.S_mo_129351
import Mathlib

namespace OMA.P_mo_129351

open scoped InnerProductSpace

theorem mulap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f g : H →L[ℂ] H) (x : H) :
    (f * g) x = f (g x) := rfl

theorem bessel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type} [Fintype ι]
    (w : ι → H) (hw : Orthonormal ℂ w) (y : H) : ‖∑ i, ⟪w i, y⟫_ℂ • w i‖ ≤ ‖y‖ := by
  have h1 : ‖∑ i, ⟪w i, y⟫_ℂ • w i‖ ^ 2 = ∑ i, ‖⟪w i, y⟫_ℂ‖ ^ 2 := by
    have := hw.inner_sum (fun i => ⟪w i, y⟫_ℂ) (fun i => ⟪w i, y⟫_ℂ) Finset.univ
    rw [inner_self_eq_norm_sq_to_K] at this
    have e : ∀ i, (starRingEnd ℂ) ⟪w i, y⟫_ℂ * ⟪w i, y⟫_ℂ = ((‖⟪w i, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      intro i; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [e] at this
    apply Complex.ofReal_injective
    simpa using this
  have h2 := hw.sum_inner_products_le (x := y) (s := Finset.univ)
  have h3 : ‖∑ i, ⟪w i, y⟫_ℂ • w i‖ ^ 2 ≤ ‖y‖ ^ 2 := h1 ▸ h2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3

end OMA.P_mo_129351

open scoped InnerProductSpace in
open OMA.P_mo_129351 in
theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  set w : Fin (n + 1) → H := fun i => v i
  have hw : Orthonormal ℂ w := hv.comp _ Fin.val_injective
  have hv0 : ‖v 0‖ = 1 := hv.1 0
  refine ⟨fun i => (innerSL ℂ (v 0)).smulRight (w i), fun i => (innerSL ℂ (w i)).smulRight (v 0),
    ?_, ?_⟩
  · intro X Y hX hY
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    have e : (∑ i, (innerSL ℂ (v 0)).smulRight (w i) * X * (innerSL ℂ (w i)).smulRight (v 0) * Y) x
        = ⟪v 0, X (v 0)⟫_ℂ • ∑ i, ⟪w i, Y x⟫_ℂ • w i := by
      simp only [ContinuousLinearMap.sum_apply, mulap,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul, inner_smul_right,
        Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      ring_nf
    rw [e, norm_smul, one_mul]
    have hc : ‖⟪v 0, X (v 0)⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪v 0, X (v 0)⟫_ℂ‖ ≤ ‖v 0‖ * ‖X (v 0)‖ := norm_inner_le_norm _ _
        _ ≤ ‖v 0‖ * (‖X‖ * ‖v 0‖) := by gcongr; exact X.le_opNorm _
        _ ≤ 1 := by rw [hv0]; nlinarith [norm_nonneg X]
    calc ‖⟪v 0, X (v 0)⟫_ℂ‖ * ‖∑ i, ⟪w i, Y x⟫_ℂ • w i‖ ≤ 1 * ‖Y x‖ := by
          gcongr
          exact bessel w hw (Y x)
      _ ≤ ‖x‖ := by
          rw [one_mul]
          calc ‖Y x‖ ≤ ‖Y‖ * ‖x‖ := Y.le_opNorm x
            _ ≤ 1 * ‖x‖ := by gcongr
            _ = ‖x‖ := one_mul _
  · have e : (∑ i, (innerSL ℂ (w i)).smulRight (v 0) * (innerSL ℂ (v 0)).smulRight (w i)) (v 0)
        = ((n + 1 : ℕ) : ℂ) • v 0 := by
      simp only [ContinuousLinearMap.sum_apply, mulap,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right]
      have h1 : ∀ i, ⟪w i, w i⟫_ℂ = 1 := fun i => by
        rw [inner_self_eq_norm_sq_to_K, hw.1 i]; simp
      have h0 : ⟪v 0, v 0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv0]; simp
      simp [hv0, fun i => hw.1 i, Finset.sum_const]
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      simp
    have := ContinuousLinearMap.le_opNorm
      (∑ i, (innerSL ℂ (w i)).smulRight (v 0) * (innerSL ℂ (v 0)).smulRight (w i)) (v 0)
    rw [e, norm_smul, hv0, mul_one] at this
    simp only [Complex.norm_natCast] at this
    push_cast at this
    linarith
