import OMAStatements.S_mo_471711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x1 y1 z1 x2 y2 z2 hx1 hy1 hx2 hy2 ha hc u v w
  have hu : (y2⁻¹ * x2 - y1⁻¹ * x1) * u = -(y2⁻¹ * z2 - y1⁻¹ * z1) := by
    simp only [u]
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hv : (x2⁻¹ * y2 - x1⁻¹ * y1) * v = -(x2⁻¹ * z2 - x1⁻¹ * z1) := by
    simp only [v]
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  set E1 := x1 * u + y1 * v + z1 * w with hE1d
  set E2 := x2 * u + y2 * v + z2 * w with hE2d
  have hA : y2⁻¹ * E2 = y1⁻¹ * E1 := by
    rw [← sub_eq_zero]
    have : y2⁻¹ * E2 - y1⁻¹ * E1 = (y2⁻¹ * x2 - y1⁻¹ * x1) * u + (y2⁻¹ * z2 - y1⁻¹ * z1) := by
      simp only [hE1d, hE2d, w, mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hy1,
        inv_mul_cancel₀ hy2, one_mul, sub_mul]
      abel
    rw [this, hu, neg_add_cancel]
  have hB : x2⁻¹ * E2 = x1⁻¹ * E1 := by
    rw [← sub_eq_zero]
    have : x2⁻¹ * E2 - x1⁻¹ * E1 = (x2⁻¹ * y2 - x1⁻¹ * y1) * v + (x2⁻¹ * z2 - x1⁻¹ * z1) := by
      simp only [hE1d, hE2d, w, mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hx1,
        inv_mul_cancel₀ hx2, one_mul, sub_mul]
      abel
    rw [this, hv, neg_add_cancel]
  have hE2a : E2 = y2 * y1⁻¹ * E1 := by
    calc E2 = y2 * (y2⁻¹ * E2) := by rw [← mul_assoc, mul_inv_cancel₀ hy2, one_mul]
      _ = y2 * y1⁻¹ * E1 := by rw [hA, mul_assoc]
  have hE2b : E2 = x2 * x1⁻¹ * E1 := by
    calc E2 = x2 * (x2⁻¹ * E2) := by rw [← mul_assoc, mul_inv_cancel₀ hx2, one_mul]
      _ = x2 * x1⁻¹ * E1 := by rw [hB, mul_assoc]
  have hE1 : E1 = 0 := by
    by_contra hne
    have heq : y2 * y1⁻¹ = x2 * x1⁻¹ := mul_right_cancel₀ hne (hE2a.symm.trans hE2b)
    apply hc
    rw [sub_eq_zero]
    calc x2⁻¹ * y2 = x2⁻¹ * (y2 * y1⁻¹) * y1 := by simp [mul_assoc, hy1]
      _ = x2⁻¹ * (x2 * x1⁻¹) * y1 := by rw [heq]
      _ = x1⁻¹ * y1 := by simp [hx2]
  refine ⟨hE1, ?_⟩
  rw [hE2a, hE1, mul_zero]
