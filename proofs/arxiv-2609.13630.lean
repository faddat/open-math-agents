import OMAStatements.S_arxiv_2609_13630
import Mathlib

open OMA.S_arxiv_2609_13630

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13630.main := by
  intro D₁ D₂ D₃ a b u₁ u₂ u₃ r μ ν hu₁ hu₂ hu₃ hr hμ hν ha hb hN hD₁ hD₂ hD₃
    h₁ h₂ h₃ hh₁ hh₂ hh₃ hab hbc
  intro score
  have key : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ - r * gainDenominator h₁ h₂ h₃ =
      μ * (h₁ + h₂ - a) + ν * (h₂ + h₃ - b) -
        8 * ((h₁ - u₁) ^ 2 * (h₁ + 2 * u₁) + (h₂ - u₂) ^ 2 * (h₂ + 2 * u₂) +
          (h₃ - u₃) ^ 2 * (h₃ + 2 * u₃)) := by
    unfold gainNumerator gainDenominator at *
    linear_combination hN + (h₁ - u₁) * hD₁ + (h₂ - u₂) * hD₂ + (h₃ - u₃) * hD₃ - μ * ha - ν * hb
  have t1 : 0 ≤ (h₁ - u₁) ^ 2 * (h₁ + 2 * u₁) := by positivity
  have t2 : 0 ≤ (h₂ - u₂) ^ 2 * (h₂ + 2 * u₂) := by positivity
  have t3 : 0 ≤ (h₃ - u₃) ^ 2 * (h₃ + 2 * u₃) := by positivity
  have s1 : μ * (h₁ + h₂ - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
  have s2 : ν * (h₂ + h₃ - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν (by linarith)
  have hle : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ ≤ r * gainDenominator h₁ h₂ h₃ := by
    linarith only [key, s1, s2, t1, t2, t3]
  have hDen : 0 < gainDenominator h₁ h₂ h₃ := by unfold gainDenominator; positivity
  have hrD : 0 < r * gainDenominator h₁ h₂ h₃ := mul_pos hr hDen
  have hpiD : 0 < Real.pi * gainDenominator h₁ h₂ h₃ := mul_pos Real.pi_pos hDen
  have hscore : score = max (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 /
      (Real.pi * gainDenominator h₁ h₂ h₃) := rfl
  have hrpi : r / Real.pi = r * gainDenominator h₁ h₂ h₃ / (Real.pi * gainDenominator h₁ h₂ h₃) := by
    field_simp
  rw [hscore, hrpi]
  refine ⟨div_le_div_of_nonneg_right (max_le hle hrD.le) hpiD.le, ⟨fun h => ?_, ?_⟩⟩
  · have hm : max (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 = r * gainDenominator h₁ h₂ h₃ :=
      (div_left_inj' hpiD.ne').1 h
    have hN' : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ = r * gainDenominator h₁ h₂ h₃ := by
      rcases max_choice (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 with h' | h'
      · rw [← h', hm]
      · rw [h'] at hm; linarith only [hm, hrD]
    have hz : (h₁ - u₁) ^ 2 * (h₁ + 2 * u₁) + (h₂ - u₂) ^ 2 * (h₂ + 2 * u₂) +
        (h₃ - u₃) ^ 2 * (h₃ + 2 * u₃) = 0 := by linarith only [key, s1, s2, hN', t1, t2, t3]
    have z1 : (h₁ - u₁) ^ 2 * (h₁ + 2 * u₁) = 0 := by linarith only [hz, t1, t2, t3]
    have z2 : (h₂ - u₂) ^ 2 * (h₂ + 2 * u₂) = 0 := by linarith only [hz, t1, t2, t3]
    have z3 : (h₃ - u₃) ^ 2 * (h₃ + 2 * u₃) = 0 := by linarith only [hz, t1, t2, t3]
    have e : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x - y) ^ 2 * (x + 2 * y) = 0 → x = y := by
      intro x y hx hy hxy
      rcases mul_eq_zero.1 hxy with h | h
      · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)
      · linarith only [h, hx, hy]
    exact ⟨e _ _ hh₁ hu₁ z1, e _ _ hh₂ hu₂ z2, e _ _ hh₃ hu₃ z3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [max_eq_left (by linarith only [hN, hrD]), hN]
