import OMAStatements.S_mo_24049
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y swap neg β hsw hneg hXY hXYn hβ u hint a
  have hβ0 : 0 < β := by linarith
  let g : ℝ → ℝ := fun v => if 0 < v then v else -v / β
  have hgu : ∀ z, g (u z) = z ^ 2 := by
    intro z
    by_cases hz : 0 < z
    · have h1 : 0 < z ^ 2 := by positivity
      simp only [g, u, hz, if_true, h1]
    · have h1 : ¬ (0 < -β * z ^ 2) := by nlinarith [sq_nonneg z]
      simp only [g, u, hz, if_false, h1]
      field_simp
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id
      (measurable_id.neg.div_const β)
  have hub : ∀ z, z ^ 2 ≤ |u z| := by
    intro z
    by_cases hz : 0 < z
    · simp only [u, hz, if_true]
      exact le_abs_self _
    · simp only [u, hz, if_false]
      rw [abs_of_nonpos (by nlinarith [sq_nonneg z])]
      nlinarith [sq_nonneg z]
  have hsq : ∀ a : ℝ, Integrable (fun w => (a * X w + (1 - a) * Y w) ^ 2) μ := by
    intro a
    have h := hint a
    refine Integrable.mono' h.norm ?_ ?_
    · have he : (fun w => (a * X w + (1 - a) * Y w) ^ 2) = fun w => g (u (a * X w + (1 - a) * Y w)) :=
        funext fun w => (hgu _).symm
      rw [he]
      exact (hgm.comp_aemeasurable h.aemeasurable).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hub _
  have key1 : ∀ a : ℝ, ∫ w, u (a * X w + (1 - a) * Y w) ∂μ =
      (1 - β) / 2 * ∫ w, (a * X w + (1 - a) * Y w) ^ 2 ∂μ := by
    intro a
    have hnegZ : ∀ w, a * X (neg w) + (1 - a) * Y (neg w) = -(a * X w + (1 - a) * Y w) := by
      intro w
      rw [(hXYn w).1, (hXYn w).2]
      ring
    have h1 : ∫ w, u (-(a * X w + (1 - a) * Y w)) ∂μ = ∫ w, u (a * X w + (1 - a) * Y w) ∂μ := by
      have := hneg.integral_comp' (fun w => u (a * X w + (1 - a) * Y w))
      simp only [hnegZ] at this
      exact this
    have hint2 : Integrable (fun w => u (-(a * X w + (1 - a) * Y w))) μ := by
      have := hneg.integrable_comp_of_integrable (hint a)
      simp only [Function.comp_def, hnegZ] at this
      exact this
    have hpt : ∀ z : ℝ, u z + u (-z) = (1 - β) * z ^ 2 := by
      intro z
      rcases lt_trichotomy z 0 with hz | hz | hz
      · have h2 : ¬ (0 < z) := by linarith
        have h3 : 0 < -z := by linarith
        simp only [u, h2, h3, if_true, if_false]
        ring
      · subst hz
        simp [u]
      · have h3 : ¬ (0 < -z) := by linarith
        simp only [u, hz, h3, if_true, if_false]
        ring
    have h2 : (∫ w, u (a * X w + (1 - a) * Y w) ∂μ) + ∫ w, u (-(a * X w + (1 - a) * Y w)) ∂μ =
        ∫ w, (1 - β) * (a * X w + (1 - a) * Y w) ^ 2 ∂μ := by
      rw [← integral_add (hint a) hint2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w => hpt _)
    rw [h1, integral_const_mul] at h2
    linarith
  have hA : ∫ w, (1 * X w + (1 - 1) * Y w) ^ 2 ∂μ = ∫ w, (0 * X w + (1 - 0) * Y w) ^ 2 ∂μ := by
    have := hsw.integral_comp' (fun w => (1 * X w + (1 - 1) * Y w) ^ 2)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [(hXY w).1]
    ring
  have hpt2 : ∀ w, (a * X w + (1 - a) * Y w) ^ 2 =
      (a ^ 2 - a * (1 - a)) * (1 * X w + (1 - 1) * Y w) ^ 2 +
      ((1 - a) ^ 2 - a * (1 - a)) * (0 * X w + (1 - 0) * Y w) ^ 2 +
      (4 * a * (1 - a)) * ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ^ 2 := by
    intro w
    ring
  have hIa : ∫ w, (a * X w + (1 - a) * Y w) ^ 2 ∂μ =
      (a ^ 2 - a * (1 - a)) * ∫ w, (1 * X w + (1 - 1) * Y w) ^ 2 ∂μ +
      ((1 - a) ^ 2 - a * (1 - a)) * ∫ w, (0 * X w + (1 - 0) * Y w) ^ 2 ∂μ +
      (4 * a * (1 - a)) * ∫ w, ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ^ 2 ∂μ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt2), integral_add, integral_add,
      integral_const_mul, integral_const_mul, integral_const_mul]
    · exact ((hsq 1).const_mul _)
    · exact ((hsq 0).const_mul _)
    · exact ((hsq 1).const_mul _).add ((hsq 0).const_mul _)
    · exact ((hsq (1 / 2)).const_mul _)
  have hC : ∫ w, ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ^ 2 ∂μ ≤
      (1 / 2) * ∫ w, (1 * X w + (1 - 1) * Y w) ^ 2 ∂μ +
      (1 / 2) * ∫ w, (0 * X w + (1 - 0) * Y w) ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine integral_mono (hsq (1 / 2)) ?_ fun w => ?_
      · exact ((hsq 1).const_mul _).add ((hsq 0).const_mul _)
      · simp only
        nlinarith [sq_nonneg (X w - Y w)]
    · exact ((hsq 1).const_mul _)
    · exact ((hsq 0).const_mul _)
  have hfin : ∫ w, ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ^ 2 ∂μ ≤
      ∫ w, (a * X w + (1 - a) * Y w) ^ 2 ∂μ := by
    rw [hIa]
    rw [hA] at hC ⊢
    nlinarith [sq_nonneg (2 * a - 1)]
  show ∫ w, u (a * X w + (1 - a) * Y w) ∂μ ≤ ∫ w, u ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ∂μ
  rw [key1 a, key1 (1 / 2)]
  have hb : (1 - β) / 2 ≤ 0 := by linarith
  exact mul_le_mul_of_nonpos_left hfin hb
