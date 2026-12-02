import OMAStatements.S_mo_434656
import Mathlib
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have m1 : (X ^ n + C s : ℂ[X]).Monic := monic_X_pow_add_C s hn.ne'
  have m2 : (X ^ n - C s : ℂ[X]).Monic := monic_X_pow_sub_C s hn.ne'
  have m3 : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]).Monic := monic_X_pow_sub_C _ (by omega)
  have key : ∀ {A : ℂ[X]}, A.Monic → (P %ₘ A = Q %ₘ A ↔ A ∣ P - Q) := by
    intro A hA
    rw [← modByMonic_eq_zero_iff_dvd hA, sub_modByMonic, sub_eq_zero]
  rw [key m3]
  rw [key m1] at h1
  rw [key m2] at h2
  have hcop : IsCoprime (X ^ n + C s : ℂ[X]) (X ^ n - C s) := by
    refine ⟨C (1 / (2 * s)), C (-(1 / (2 * s))), ?_⟩
    have : (2 * s) ≠ 0 := mul_ne_zero two_ne_zero hs
    have e : C (1 / (2 * s)) * (X ^ n + C s) + C (-(1 / (2 * s))) * (X ^ n - C s)
        = C (1 / (2 * s) * (2 * s)) := by
      simp only [map_neg, map_mul, C_ofNat]; ring
    rw [e, div_mul_cancel₀ 1 this, C_1]
  have hM : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]) = (X ^ n + C s) * (X ^ n - C s) := by
    rw [map_pow]; ring
  rw [hM]
  exact hcop.mul_dvd h1 h2
