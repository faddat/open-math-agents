import OMAStatements.S_mo_416101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hρ e1 e2
  have key : OMA.S_mo_416101.weightDenominator μ δ ℓ *
      OMA.S_mo_416101.uCoefficient S V I T ℓ β ρ₁ ρ₂ μ δ ρ α γ = 0 := by
    unfold OMA.S_mo_416101.uCoefficient
    simp only []
    set D := OMA.S_mo_416101.weightDenominator μ δ ℓ with hDdef
    have hDv : D = (1 - ℓ) * (μ + δ) + δ * ℓ := rfl
    field_simp
    rw [hDv]
    linear_combination (δ * e1 + (μ + δ) * e2)
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hD
  · exact h
