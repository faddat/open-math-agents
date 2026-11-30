import OMAStatements.S_mo_180477
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_180477.main := by
  intro X _ μ _ f hf hint r hr
  have hY : MeasurableSet {x | f x < r} := measurableSet_lt hf measurable_const
  refine ⟨{x | f x < r}, rfl, hY, hr, ?_⟩
  intro Z hZ hZμ
  set Y := {x | f x < r} with hYdef
  have h1 := integral_inter_add_diff hZ (hint.integrableOn (s := Y))
  have h2 := integral_inter_add_diff hY (hint.integrableOn (s := Z))
  have hmeas : μ (Y \ Z) = μ (Z \ Y) := by
    have a1 := measure_inter_add_diff (μ := μ) Y hZ
    have a2 := measure_inter_add_diff (μ := μ) Z hY
    rw [Set.inter_comm] at a2
    rw [hr, ← hZμ, ← a2] at a1
    exact (ENNReal.add_right_inj (measure_ne_top μ _)).mp a1
  have b1 : ∫ x in Y \ Z, f x ∂μ ≤ ∫ x in Y \ Z, r ∂μ :=
    setIntegral_mono_on hint.integrableOn (integrable_const r).integrableOn (hY.diff hZ)
      (fun x hx => (show f x < r from hx.1).le)
  have b2 : ∫ x in Z \ Y, r ∂μ ≤ ∫ x in Z \ Y, f x ∂μ :=
    setIntegral_mono_on (integrable_const r).integrableOn hint.integrableOn (hZ.diff hY)
      (fun x hx => not_lt.mp (show ¬ f x < r from hx.2))
  rw [setIntegral_const] at b1 b2
  have hreal : μ.real (Y \ Z) = μ.real (Z \ Y) := by simp [Measure.real, hmeas]
  rw [hreal] at b1
  rw [Set.inter_comm] at h2
  linarith
