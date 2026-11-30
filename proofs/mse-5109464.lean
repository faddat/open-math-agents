import OMAStatements.S_mse_5109464
import Mathlib

open OMA.S_mse_5109464

theorem key (t x y P Q : ℚ) (hP : P ≠ 0) (hQ : Q ≠ 0) (A B C : ℚ)
    (e1 : x ^ 2 + 2 * parameter t * x - (parameter t ^ 2 + 4) = A)
    (e2 : parameter t ^ 2 * x ^ 2 - 2 * parameter t * x + (2 - parameter t ^ 2) = B)
    (e3 : (2 - parameter t ^ 2) * x ^ 2 + 4 * parameter t * x - 8 = C)
    (h : A * B * C = y ^ 2) : onCurve t x y := by
  simp only [onCurve]
  rw [e1, e2, e3]
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mse_5109464.main := by
  intro t
  have h1 : t ^ 2 + 1 ≠ 0 := by positivity
  have hpar : parameter t = (t ^ 2 + 2 * t - 1) / (t ^ 2 + 1) := rfl
  refine ⟨fun h2 => ?_, fun h2 => ?_, fun h2 h3 => ?_⟩
  · refine key t _ _ 1 1 one_ne_zero one_ne_zero
      ((t^2 - 2*t - 1)^4/(4*(t^2 + 1)^2*(t^2 + 2*t - 1)^2))
      ((t^2 - 2*t - 1)^4/(4*(t^2 + 1)^4))
      ((t^2 - 2*t - 1)^6/(4*(t^2 + 1)^4*(t^2 + 2*t - 1)^2)) ?_ ?_ ?_ ?_
    · rw [hpar]; generalize hu : t ^ 2 + 2 * t - 1 = u at *; field_simp; subst hu; ring
    · rw [hpar]; generalize hu : t ^ 2 + 2 * t - 1 = u at *; field_simp; subst hu; ring
    · rw [hpar]; generalize hu : t ^ 2 + 2 * t - 1 = u at *; field_simp; subst hu; ring
    · generalize hu : t ^ 2 + 2 * t - 1 = u at *; field_simp; subst hu; ring
  · have h4 : t - 1 ≠ 0 := sub_ne_zero.2 h2
    refine key t _ _ 1 1 one_ne_zero one_ne_zero
      ((t^2 - 2*t - 1)^2*(t^2 + 2*t - 1)^2/(4*(t - 1)^2*(t^2 + 1)^2))
      ((t^2 - 2*t - 1)^2/(4*(t - 1)^2))
      ((t^2 - 2*t - 1)^2*(t^2 + 2*t - 1)^2/(4*(t - 1)^2*(t^2 + 1)^2)) ?_ ?_ ?_ ?_
    · rw [hpar]; field_simp; ring
    · rw [hpar]; field_simp; ring
    · rw [hpar]; field_simp; ring
    · field_simp; ring
  · have h4 : t + 1 ≠ 0 := by
      intro h; apply h3; linarith
    have h5 : 1 + t ≠ 0 := by rw [add_comm]; exact h4
    refine key t _ _ 1 1 one_ne_zero one_ne_zero
      ((t^2 - 2*t - 1)^2*(t^2 + 2*t - 1)^2/(4*t^2*(t + 1)^2*(t^2 + 1)^2))
      ((t^2 - 2*t - 1)^2/(4*t^2*(t + 1)^2))
      ((t^2 - 2*t - 1)^2*(t^2 + 2*t - 1)^2/(4*t^2*(t + 1)^2*(t^2 + 1)^2)) ?_ ?_ ?_ ?_
    · rw [hpar]; field_simp; ring
    · rw [hpar]; field_simp; ring
    · rw [hpar]; field_simp; ring
    · field_simp; ring
