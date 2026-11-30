import OMAStatements.S_mo_111465
import Mathlib

open Polynomial

namespace OMA.P111465

abbrev G := Multiplicative (ZMod 3)
abbrev A := MonoidAlgebra ℚ G

def gen : G := Multiplicative.ofAdd (1 : ZMod 3)

noncomputable def P : StandardEtalePair ℚ where
  f := X ^ 3 - 1
  monic_f := by
    have : (X ^ 3 - 1 : ℚ[X]) = X ^ 3 - C 1 := by simp
    rw [this]; exact monic_X_pow_sub_C 1 (by norm_num)
  g := 1
  cond := ⟨C (1 / 3) * X, -1, 0, by
    simp only [derivative_sub, derivative_X_pow, derivative_one, pow_zero]
    apply Polynomial.funext; intro x; simp; ring⟩

lemma gen_cube : (MonoidAlgebra.of ℚ G gen) ^ 3 = 1 := by
  rw [← map_pow]
  have : gen ^ 3 = 1 := by decide
  simp only [this, map_one]

lemma hasMap : P.HasMap (MonoidAlgebra.of ℚ G gen) := by
  refine ⟨?_, ?_⟩
  · show aeval (MonoidAlgebra.of ℚ G gen) (X ^ 3 - 1 : ℚ[X]) = 0
    simp only [map_sub, map_pow, aeval_X, map_one, gen_cube, sub_self]
  · simp [P]

noncomputable def fwd : P.Ring →ₐ[ℚ] A := P.lift _ hasMap

lemma X_cube : P.X ^ 3 = 1 := by
  have h : aeval P.X (X ^ 3 - 1 : ℚ[X]) = 0 := P.hasMap_X.1
  rw [map_sub, map_pow, aeval_X, map_one] at h
  exact sub_eq_zero.mp h

noncomputable def bwdHom : G →* P.Ring where
  toFun g := P.X ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    rw [← pow_add]
    have e : ∀ n : ℕ, P.X ^ n = P.X ^ (n % 3) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, X_cube, one_pow, one_mul]
    rw [e ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val), toAdd_mul,
      ZMod.val_add]

noncomputable def bwd : A →ₐ[ℚ] P.Ring := MonoidAlgebra.lift ℚ P.Ring G bwdHom

lemma bwd_fwd : bwd.comp fwd = AlgHom.id ℚ P.Ring := by
  apply StandardEtalePair.hom_ext
  simp only [AlgHom.comp_apply, fwd, StandardEtalePair.lift_X, AlgHom.id_apply, bwd,
    MonoidAlgebra.lift_of, bwdHom, MonoidHom.coe_mk, OneHom.coe_mk, gen, toAdd_ofAdd]
  have : (1 : ZMod 3).val = 1 := rfl
  rw [this, pow_one]

lemma fwd_bwd : fwd.comp bwd = AlgHom.id ℚ A := by
  apply MonoidAlgebra.algHom_ext
  case single_one_left => exact Subsingleton.elim _ _
  intro g
  rw [← MonoidAlgebra.of_apply]
  simp only [AlgHom.comp_apply, bwd, MonoidAlgebra.lift_of, bwdHom,
    MonoidHom.coe_mk, OneHom.coe_mk, map_pow, fwd, StandardEtalePair.lift_X,
    AlgHom.id_apply]
  rw [← map_pow]
  congr 1
  revert g; decide

noncomputable def equiv : P.Ring ≃ₐ[ℚ] A := AlgEquiv.ofAlgHom fwd bwd fwd_bwd bwd_fwd

instance : Algebra.Etale ℚ A := Algebra.Etale.of_equiv equiv

lemma not_split (n : ℕ) : ¬ Nonempty (A ≃ₐ[ℚ] (Fin n → ℚ)) := by
  rintro ⟨e⟩
  set y := e (MonoidAlgebra.of ℚ G gen)
  have hy : y ^ 3 = 1 := by rw [← map_pow, gen_cube, map_one]
  have hy1 : y = 1 := by
    funext i
    have h := congrFun hy i
    simp only [Pi.pow_apply, Pi.one_apply] at h ⊢
    nlinarith [sq_nonneg (y i - 1), sq_nonneg (y i + 1 / 2)]
  have : MonoidAlgebra.of ℚ G gen = MonoidAlgebra.of ℚ G 1 := by
    apply e.injective; rw [map_one, map_one]; exact hy1
  have h2 := MonoidAlgebra.of_injective this
  exact absurd h2 (by decide)

end OMA.P111465

open OMA.P111465 in
theorem OMA.solution : type_of% @OMA.S_mo_111465.main :=
  ⟨ℚ, inferInstance, A, inferInstance, inferInstance, inferInstance, inferInstance, not_split⟩
