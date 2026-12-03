import OMAStatements.S_mo_180380
import Mathlib

open OMA.S_mo_180380


theorem OMA.solution : type_of% @OMA.S_mo_180380.main := by
  intro a T o
  refine ⟨fun ε t => ?_, fun ε => by simp, ⟨by ring, by ring⟩, ?_⟩
  · have hg : HasDerivAt (fun s : ℝ => a*s + ε*(T*s^2/2 - s^3/3)) (a + ε*t*(T-t)) t := by
      have := ((hasDerivAt_id' t).const_mul a).add
        (((((hasDerivAt_pow 2 t).const_mul T).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)).const_mul ε)
      exact this.congr_deriv (by
        simp only [Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl, show (3:ℕ)-1 = 2 from rfl, pow_one]; ring)
    exact hg.exp.congr_deriv (by ring)
  · have := ((((hasDerivAt_id' (0:ℝ)).mul_const (T*T^2/2 - T^3/3)).const_add (a*T)).exp).const_mul o
    exact this.congr_deriv (by rw [zero_mul, add_zero]; ring)
