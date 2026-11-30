import OMAStatements.S_mo_506122
import Mathlib

open MeasureTheory ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_506122.main := by
  intro μ hμ a b ha hab
  have hb : 0 < b := lt_of_lt_of_le ha (le_trans (hab 0 (by simp)).1 (hab 0 (by simp)).2)
  refine ⟨a / b, div_pos ha hb, ?_⟩
  intro h₁ hd
  refine ⟨fun z => (a : ℂ) * h₁ z, (differentiableOn_const _).mul hd, ?_⟩
  have hmeas : AEStronglyMeasurable h₁ (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    hd.continuousOn.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hmem : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : ℂ) 1)), z ∈ Metric.ball (0 : ℂ) 1 :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hfm : AEStronglyMeasurable (fun z => ‖h₁ z‖ ^ 2)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := hmeas.norm.pow 2
  have hμm : AEStronglyMeasurable μ (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    hμ.aestronglyMeasurable
  have e2 : ∀ z, ‖(a : ℂ) * h₁ z‖ ^ 2 / μ z = a ^ 2 * ‖h₁ z‖ ^ 2 / μ z := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, mul_pow]
  have e3 : ∀ z, h₁ z * conj ((a : ℂ) * h₁ z) = ((a * ‖h₁ z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simp only [e2, e3]
  rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul]
  have nn1 : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)] fun z => ‖h₁ z‖ ^ 2 * μ z := by
    filter_upwards [hmem] with z hz
    exact mul_nonneg (by positivity) (ha.le.trans (hab z hz).1)
  have nn2 : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)]
      fun z => a ^ 2 * ‖h₁ z‖ ^ 2 / μ z := by
    filter_upwards [hmem] with z hz
    have := ha.trans_le (hab z hz).1
    positivity
  by_cases hI : Integrable (fun z => ‖h₁ z‖ ^ 2) (volume.restrict (Metric.ball (0 : ℂ) 1))
  · have h1 : ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 * μ z ≤
        b * ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 := by
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg nn1 (hI.const_mul b)
      filter_upwards [hmem] with z hz
      have := (hab z hz).2
      have h0 : 0 ≤ ‖h₁ z‖ ^ 2 := by positivity
      nlinarith
    have h2 : ∫ z in Metric.ball (0 : ℂ) 1, a ^ 2 * ‖h₁ z‖ ^ 2 / μ z ≤
        a * ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 := by
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg nn2 (hI.const_mul a)
      filter_upwards [hmem] with z hz
      have hμz := (hab z hz).1
      have hμpos : 0 < μ z := ha.trans_le hμz
      have h0 : 0 ≤ ‖h₁ z‖ ^ 2 := by positivity
      rw [div_le_iff₀ hμpos]
      nlinarith [mul_le_mul_of_nonneg_left hμz (mul_nonneg ha.le h0)]
    have hpos : 0 ≤ ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 * μ z := integral_nonneg_of_ae nn1
    have : a / b * ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 * μ z ≤
        a * ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 := by
      calc a / b * ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 * μ z
          ≤ a / b * (b * ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (div_pos ha hb).le
        _ = a * ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 := by field_simp
    linarith
  · have z1 : ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 * μ z = 0 := by
      apply integral_undef
      intro hF
      apply hI
      refine Integrable.mono' (hF.const_mul (1 / a)) hfm ?_
      filter_upwards [hmem] with z hz
      have hμz := (hab z hz).1
      have h0 : 0 ≤ ‖h₁ z‖ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ha]
      nlinarith [mul_le_mul_of_nonneg_left hμz h0]
    have z2 : ∫ z in Metric.ball (0 : ℂ) 1, a ^ 2 * ‖h₁ z‖ ^ 2 / μ z = 0 := by
      apply integral_undef
      intro hF
      apply hI
      refine Integrable.mono' (hF.const_mul (b / a ^ 2)) hfm ?_
      filter_upwards [hmem] with z hz
      have hμz := (hab z hz).2
      have hμpos : 0 < μ z := ha.trans_le (hab z hz).1
      have h0 : 0 ≤ ‖h₁ z‖ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      have ha2 : 0 < a ^ 2 := by positivity
      rw [show b / a ^ 2 * (a ^ 2 * ‖h₁ z‖ ^ 2 / μ z) = b * ‖h₁ z‖ ^ 2 / μ z by
        field_simp]
      rw [le_div_iff₀ hμpos]
      nlinarith [mul_le_mul_of_nonneg_left hμz h0]
    have z3 : ∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 = 0 := integral_undef hI
    rw [z1, z2, z3]
    simp
