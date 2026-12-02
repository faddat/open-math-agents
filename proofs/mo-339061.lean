import OMAStatements.S_mo_339061
import Mathlib

open OMA.S_mo_339061 in
theorem OMA.solution : type_of% @OMA.S_mo_339061.main := by
  set ψ : MvPolynomial ℕ ℤ →ₐ[ℤ] Polynomial ℤ :=
    MvPolynomial.aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℤ)) with hψ
  have hψX : ∀ k : ℕ, ψ (MvPolynomial.X k) = Polynomial.X := fun k => by
    rw [hψ, MvPolynomial.aeval_X]
  have hDX : ∀ k : ℕ, D (MvPolynomial.X k) = MvPolynomial.X (k + 1) := fun k => by
    simp [D, MvPolynomial.mkDerivation_X]
  have hD : ∀ P : MvPolynomial ℕ ℤ, ψ (D P) = Polynomial.X * Polynomial.derivative (ψ P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero, AlgHom.commutes]
      simp
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
    | mul_X p n hp =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hDX, hψX,
        hψX, hp, map_mul, hψX, Polynomial.derivative_mul, Polynomial.derivative_X]
      ring
  have hT : ∀ n : ℕ, ψ (T^[n] (MvPolynomial.X 0)) =
      ((n.factorial : ℕ) : Polynomial ℤ) * Polynomial.X ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [hψX]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [show ∀ P, T P = MvPolynomial.X 0 * D P from fun P => rfl]
      rw [map_mul, hψX, hD, ih, Polynomial.derivative_mul, Polynomial.derivative_natCast,
        Polynomial.derivative_X_pow, Nat.factorial_succ]
      push_cast
      simp only [map_add, map_one, map_natCast]
      ring
  have hev : ∀ Q : MvPolynomial ℕ ℤ,
      MvPolynomial.eval (fun _ => (1 : ℤ)) Q = Polynomial.eval 1 (ψ Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => rw [hψ]; simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add]
    | mul_X p n hp =>
      rw [map_mul, map_mul, hp, hψX, Polynomial.eval_mul, MvPolynomial.eval_X, Polynomial.eval_X]
  intro n
  rw [hev, hT]
  simp
