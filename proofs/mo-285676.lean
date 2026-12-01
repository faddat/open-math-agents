import OMAStatements.S_mo_285676
import Mathlib

open OMA.S_mo_285676

lemma OMA.mo285676_key {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup M] [Module ℝ M] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (B : E →ₗ[ℝ] E →ₗ[ℝ] M) (b : OrthonormalBasis ι ℝ E) (b' : OrthonormalBasis ι' ℝ E) :
    ∑ i, B (b i) (b i) = ∑ k, B (b' k) (b' k) := by
  calc ∑ i, B (b i) (b i) = ∑ i, B (∑ k, inner ℝ (b' k) (b i) • b' k) (b i) := by
        simp_rw [b'.sum_repr']
    _ = ∑ i, ∑ k, B (b' k) (inner ℝ (b i) (b' k) • b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, LinearMap.smul_apply, real_inner_comm]
    _ = ∑ k, B (b' k) (∑ i, inner ℝ (b i) (b' k) • b i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_sum]
    _ = _ := by simp_rw [b.sum_repr']

theorem OMA.solution : type_of% @OMA.S_mo_285676.main := by
  intro n ρ g q hq f hf x
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  let A : Spinors n →L[ℝ] Spinors n :=
    LinearMap.toContinuousLinearMap ((ρ (g : CliffordAlgebra _)).restrictScalars ℝ)
  have hD : ∀ e, fderiv ℝ (fun y => ρ (g : CliffordAlgebra _) (f (q.symm y))) x e =
      ρ (g : CliffordAlgebra _) (fderiv ℝ f (q.symm x) (q.symm e)) := by
    intro e
    have h1 : HasFDerivAt f (fderiv ℝ f (q.symm x)) (q.symm x) := (hfd _).hasFDerivAt
    have h2 := h1.comp x (q.symm.toContinuousLinearEquiv.hasFDerivAt)
    have h3 := A.hasFDerivAt.comp x h2
    have h4 : (fun y => ρ (g : CliffordAlgebra _) (f (q.symm y))) =
        A ∘ (f ∘ q.symm) := rfl
    rw [h4, h3.fderiv]
    rfl
  set L := fderiv ℝ f (q.symm x)
  have hc : ∀ (v : Base n) (w : Spinors n),
      ρ (CliffordAlgebra.ι (euclideanQuadratic n) (q v)) (ρ (g : CliffordAlgebra _) w) =
        ρ (g : CliffordAlgebra _) (ρ (CliffordAlgebra.ι (euclideanQuadratic n) v) w) := by
    intro v w
    rw [← Module.End.mul_apply, ← map_mul, hq v, map_mul, Module.End.mul_apply]
  let B : Base n →ₗ[ℝ] Base n →ₗ[ℝ] Spinors n :=
    LinearMap.mk₂ ℝ (fun u v => ρ (CliffordAlgebra.ι (euclideanQuadratic n) u) (L v))
      (by intros; simp [map_add])
      (by intros; simp [map_smul])
      (by intros; simp [map_add])
      (by intros; simp [map_smul])
  have key := OMA.mo285676_key B (EuclideanSpace.basisFun (Fin n) ℝ)
    ((EuclideanSpace.basisFun (Fin n) ℝ).map q.symm)
  simp only [dirac, hD]
  have hs : ∀ j : Fin n, ρ (CliffordAlgebra.ι (euclideanQuadratic n)
      (EuclideanSpace.basisFun (Fin n) ℝ j)) (ρ (g : CliffordAlgebra _)
        (L (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)))) =
      ρ (g : CliffordAlgebra _) (B (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))
        (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
    intro j
    have := hc (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))
      (L (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)))
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    rw [this]
    rfl
  simp only [hs, ← map_sum]
  congr 1
  simp only [OrthonormalBasis.map_apply] at key
  rw [← key]
  rfl
