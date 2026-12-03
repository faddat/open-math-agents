import OMAStatements.S_mo_396878
import Mathlib
open OMA.S_mo_396878 in
theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  have hm : ∀ x y : H, qmul x y = x * y := by
    intro x y
    ext <;> simp [qmul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> ring
  refine ⟨hm, fun a b c d => ?_⟩
  have e : examplePoly (cplx a b) (cplx c d) =
      ⟨-c - c * a + d * b - a, d - c * b - d * a - b, b, a⟩ := by
    simp only [examplePoly, hm]
    have c1 : ∀ u v : ℝ, (cplx u v).re = u := fun _ _ => rfl
    have c2 : ∀ u v : ℝ, (cplx u v).imI = v := fun _ _ => rfl
    have c3 : ∀ u v : ℝ, (cplx u v).imJ = 0 := fun _ _ => rfl
    have c4 : ∀ u v : ℝ, (cplx u v).imK = 0 := fun _ _ => rfl
    have i1 : qi.re = 0 := rfl
    have i2 : qi.imI = 1 := rfl
    have i3 : qi.imJ = 0 := rfl
    have i4 : qi.imK = 0 := rfl
    have j1 : qj.re = 0 := rfl
    have j2 : qj.imI = 0 := rfl
    have j3 : qj.imJ = 1 := rfl
    have j4 : qj.imK = 0 := rfl
    have k1 : qk.re = 0 := rfl
    have k2 : qk.imI = 0 := rfl
    have k3 : qk.imJ = 0 := rfl
    have k4 : qk.imK = 1 := rfl
    ext <;> simp only [c1, c2, c3, c4, i1, i2, i3, i4, j1, j2, j3, j4, k1, k2, k3, k4, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_add, Quaternion.re_sub, Quaternion.imI_add, Quaternion.imI_sub,
      Quaternion.imJ_add, Quaternion.imJ_sub, Quaternion.imK_add, Quaternion.imK_sub] <;> ring
  rw [e]
  constructor
  · intro h
    have h1 := congrArg QuaternionAlgebra.re h
    have h2 := congrArg QuaternionAlgebra.imI h
    have h3 := congrArg QuaternionAlgebra.imJ h
    have h4 := congrArg QuaternionAlgebra.imK h
    simp only [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] at h1 h2 h3 h4
    subst h3; subst h4
    refine ⟨rfl, rfl, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext <;> simp <;> rfl
