import OMAStatements.S_mo_437094
import Mathlib

open MvPolynomial

namespace OMA.P437094

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev G := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

abbrev Pol := MvPolynomial (G × Fin 2 × Fin 2) ℚ_[p]

def rel : Set (Pol p) :=
  {x | (∃ (g h : G) (i j : Fin 2), x = X (g * h, i, j) - ∑ k, X (g, i, k) * X (h, k, j)) ∨
    ∃ i j : Fin 2, x = X (1, i, j) - if i = j then 1 else 0}

def I : Ideal (Pol p) := Ideal.span (rel p)

abbrev R := Pol p ⧸ I p

def M (g : G) : Matrix (Fin 2) (Fin 2) (R p) := fun i j => Ideal.Quotient.mk (I p) (X (g, i, j))

lemma M_mul (g h : G) : M p (g * h) = M p g * M p h := by
  ext i j
  simp only [M, Matrix.mul_apply, ← map_mul, ← map_sum]
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span (Or.inl ⟨g, h, i, j, rfl⟩)

lemma M_one : M p 1 = 1 := by
  ext i j
  have : Ideal.Quotient.mk (I p) (X (1, i, j)) =
      Ideal.Quotient.mk (I p) (if i = j then 1 else 0) := by
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inr ⟨i, j, rfl⟩)
  simp only [M, this, Matrix.one_apply]
  split_ifs <;> simp

def ρ : G →* Matrix.GeneralLinearGroup (Fin 2) (R p) where
  toFun g := ⟨M p g, M p g⁻¹, by rw [← M_mul, mul_inv_cancel, M_one],
    by rw [← M_mul, inv_mul_cancel, M_one]⟩
  map_one' := Units.ext (M_one p)
  map_mul' g h := Units.ext (M_mul p g h)

end

end OMA.P437094

open OMA.P437094 in
theorem OMA.solution : type_of% @OMA.S_mo_437094.main := by
  intro p _
  refine ⟨R p, inferInstance, inferInstance, ρ p, ?_⟩
  intro A _ _ σ
  let φ : Pol p →ₐ[ℚ_[p]] A := MvPolynomial.aeval (fun x => (σ x.1 : Matrix (Fin 2) (Fin 2) A) x.2.1 x.2.2)
  have hI : ∀ a ∈ I p, φ a = 0 := by
    intro a ha
    have hle : I p ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      rintro x (⟨g, h, i, j, rfl⟩ | ⟨i, j, rfl⟩)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sum, map_mul, φ, aeval_X]
        rw [Units.val_mul, Matrix.mul_apply, sub_self]
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, φ, aeval_X, map_one,
          Units.val_one, Matrix.one_apply]
        split_ifs <;> simp
    exact hle ha
  have key : ∀ x, Ideal.Quotient.liftₐ (I p) φ hI (Ideal.Quotient.mk (I p) x) = φ x := by
    intro x
    have := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (I p) φ hI) x
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this
  refine ⟨Ideal.Quotient.liftₐ (I p) φ hI, ?_, ?_⟩
  · intro g i j
    show Ideal.Quotient.liftₐ (I p) φ hI (Ideal.Quotient.mk (I p) (X (g, i, j))) = _
    rw [key]
    simp [φ]
  · intro f hf
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro ⟨g, i, j⟩
    have h1 := hf g i j
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [key]
    simp only [φ, aeval_X]
    exact h1
