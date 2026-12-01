import OMAStatements.S_mo_338161
import Mathlib

open scoped Matrix.Norms.Frobenius

namespace OMA.P338161

open OMA.S_mo_338161

variable {𝕜 r c : Type*} [RCLike 𝕜] [Fintype r] [Fintype c]

lemma norm_vec (A : Matrix c c 𝕜) : ‖A‖ = ‖matrixToEuclidean A‖ := by
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  congr 1
  rw [← Finset.sum_product']
  simp only [Finset.univ_product_univ]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Real.rpow_two]
  rfl

lemma vec_mem (M : Matrix r c 𝕜) (X : Matrix c r 𝕜) :
    matrixToEuclidean (X * M) ∈ attainableProducts M (matrixSupport X) := by
  refine ⟨X, ?_, rfl⟩
  intro ij hij
  by_contra h
  exact hij (by simp [matrixSupport, h])

lemma proj_le [DecidableEq c] (M : Matrix r c 𝕜) (S : Finset (c × r))
    (v : EuclideanSpace 𝕜 (c × c)) (hv : v ∈ attainableProducts M S) :
    patternError M S ≤ ‖matrixToEuclidean (1 : Matrix c c 𝕜) - v‖ := by
  unfold patternError
  simp only
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨v, hv⟩ : attainableProducts M S)

lemma err_of [DecidableEq c] (M : Matrix r c 𝕜) (X : Matrix c r 𝕜) :
    patternError M (matrixSupport X) ≤ ‖X * M - 1‖ := by
  rw [norm_vec, map_sub, ← norm_neg, neg_sub]
  exact proj_le M _ _ (vec_mem M X)

lemma realize [DecidableEq c] (M : Matrix r c 𝕜) (S : Finset (c × r)) :
    ∃ X : Matrix c r 𝕜, matrixSupport X ⊆ S ∧ ‖X * M - 1‖ = patternError M S := by
  have hm := Submodule.starProjection_apply_mem (attainableProducts M S)
    (matrixToEuclidean (1 : Matrix c c 𝕜))
  obtain ⟨X, hX, hXe⟩ := hm
  refine ⟨X, ?_, ?_⟩
  · intro ij hij
    by_contra h
    have := hX ij h
    simp [matrixSupport, this] at hij
  · rw [norm_vec, map_sub, ← norm_neg, neg_sub]
    unfold patternError
    simp only
    congr 2

theorem solution : type_of% @OMA.S_mo_338161.main := by
  intro 𝕜 _ r c _ _ _ M inB outB _ ε
  have hmem : ∀ X : Matrix c r 𝕜, (matrixSupport X).card ≤ outB →
      matrixSupport X ∈ allowedPatterns (r := r) (c := c) outB := by
    intro X hX
    simp [allowedPatterns, hX]
  obtain ⟨S, hS, hSe⟩ := Finset.exists_mem_eq_inf'
    (s := allowedPatterns (r := r) (c := c) outB) ⟨∅, by simp [allowedPatterns]⟩ (patternError M)
  have hb : bestError M outB = patternError M S := hSe
  have hS' : S.card ≤ outB := by simpa [allowedPatterns] using hS
  obtain ⟨X0, hX0S, hX0e⟩ := realize M S
  have hX0 : (matrixSupport X0).card ≤ outB := (Finset.card_le_card hX0S).trans hS'
  have hle : ∀ X : Matrix c r 𝕜, (matrixSupport X).card ≤ outB →
      bestError M outB ≤ ‖X * M - 1‖ := fun X hX =>
    (Finset.inf'_le _ (hmem X hX)).trans (err_of M X)
  refine ⟨⟨fun ⟨X, hX, h⟩ => (hle X hX).trans h, fun h => ⟨X0, hX0, ?_⟩⟩,
    ⟨fun ⟨X, hX, h⟩ => (hle X hX).trans_lt h, fun h => ⟨X0, hX0, ?_⟩⟩⟩
  · rw [hX0e, ← hb]; exact h
  · rw [hX0e, ← hb]; exact h

end OMA.P338161

theorem OMA.solution : type_of% @OMA.S_mo_338161.main := OMA.P338161.solution
