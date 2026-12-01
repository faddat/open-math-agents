import OMAStatements.S_mo_341756
import Mathlib

/-!
Yes, such a character exists for every weight k. Since F is Galois, every real embedding tau
factors as iota composed with a field automorphism sigma_tau, which preserves the ring of integers O.
Define chi on an O-algebra (R, i) by x |-> prod over tau of (i o sigma_tau, id)(x)^(k tau): each factor is
evaluation of O (x) R at the ring map i o sigma_tau, so the product is natural in R, and at an
R-algebra over iota it is the required product over embeddings.
-/

open scoped TensorProduct

namespace OMA.Cool8_341756

open OMA.S_mo_341756

universe u v

variable {F : Type u} [Field F] [NumberField F] [IsGalois ℚ F]

noncomputable def sig (ι τ : F →ₐ[ℚ] ℝ) : F →ₐ[ℚ] F :=
  letI : Algebra F ℝ := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ F ℝ := IsScalarTower.of_algebraMap_eq (fun r => (ι.commutes r).symm)
  τ.restrictNormal F

lemma sig_spec (ι τ : F →ₐ[ℚ] ℝ) (x : F) : ι (sig ι τ x) = τ x := by
  let _ : Algebra F ℝ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ F ℝ := IsScalarTower.of_algebraMap_eq (fun r => (ι.commutes r).symm)
  exact τ.restrictNormal_commutes F x

noncomputable def rho (ι τ : F →ₐ[ℚ] ℝ) : integralClosure ℤ F →+* integralClosure ℤ F where
  toFun x := ⟨sig ι τ x, IsIntegral.map (sig ι τ).toRingHom.toIntAlgHom x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma rho_val (ι τ : F →ₐ[ℚ] ℝ) (x : integralClosure ℤ F) : ((rho ι τ x : integralClosure ℤ F) : F) = sig ι τ x := rfl

lemma evalAlg_push {O : Type u} [CommRing O] {R S : Type v} [CommRing R] [CommRing S]
    (g : O →+* R) (f : R →+* S) (y : O ⊗[ℤ] R) :
    evalAlg (f.comp g) (pushAlg O f y) = f (evalAlg g y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [evalAlg, pushAlg, overInt]
  | add a b ha hb => simp [ha, hb]

end OMA.Cool8_341756

open OMA.Cool8_341756 OMA.S_mo_341756 in
theorem OMA.solution : type_of% @OMA.S_mo_341756.main := by
  intro F _ _ _ _ ι k _
  classical
  haveI : Fintype (F →ₐ[ℚ] ℝ) := Fintype.ofFinite _
  refine ⟨fun R _ i =>
    { toFun := fun x => ∏ τ : F →ₐ[ℚ] ℝ,
        (Units.map (evalAlg (i.comp (rho ι τ))).toRingHom.toMonoidHom x) ^ (k τ)
      map_one' := by simp
      map_mul' := by
        intro a b
        simp only [map_mul, mul_zpow, Finset.prod_mul_distrib] }, ?_, ?_⟩
  · intro R S _ _ i f x
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_zpow]
    refine Finset.prod_congr rfl (fun τ _ => ?_)
    congr 1
    ext
    simp only [Units.coe_map, MonoidHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
      RingHom.coe_coe]
    rw [RingHom.comp_assoc]
    exact evalAlg_push _ f _
  · intro R _ j x
    rw [finprod_eq_prod_of_fintype]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    refine Finset.prod_congr rfl (fun τ _ => ?_)
    have : ((j.comp ι.toRingHom).comp (integralClosure ℤ F).val.toRingHom).comp (rho ι τ) =
        (j.comp τ.toRingHom).comp (integralClosure ℤ F).val.toRingHom := by
      ext o
      simp [rho_val, sig_spec]
    rw [this]
