import OMAStatements.S_arxiv_2101_08771
import Mathlib

open OMA.S_arxiv_2101_08771 Matrix

lemma OMA.col_eq {n : ℕ} (s : Fin (n + 1) → Fin n → ℤ) (j : Fin n) :
    edgeMatrix s *ᵥ Pi.single j 1 = fun r => s j.succ r - s 0 r := by
  ext r
  simp [edgeMatrix, Matrix.mulVec, dotProduct, Pi.single_apply]

lemma OMA.key {n : ℕ} (s t : Fin (n + 1) → Fin n → ℤ) (hs : IsUnit (edgeMatrix s).det)
    (i : Fin (n + 1)) :
    (edgeMatrix t * (edgeMatrix s)⁻¹) *ᵥ (s i - s 0) = t i - t 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · have h1 : s j.succ - s 0 = edgeMatrix s *ᵥ Pi.single j 1 := by
      rw [OMA.col_eq]; rfl
    have h2 : t j.succ - t 0 = edgeMatrix t *ᵥ Pi.single j 1 := by
      rw [OMA.col_eq]; rfl
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hs,
      Matrix.mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08771.main := by
  intro n s t hs ht
  unfold IsUnimodularSimplex at hs ht
  let A : Matrix (Fin n) (Fin n) ℤ := edgeMatrix t * (edgeMatrix s)⁻¹
  let b : Fin n → ℤ := t 0 - A *ᵥ s 0
  refine ⟨A, b, ?_, ?_⟩
  · show IsUnit (edgeMatrix t * (edgeMatrix s)⁻¹).det
    rw [Matrix.det_mul]
    exact ht.mul (Matrix.isUnit_nonsing_inv_det _ hs)
  · let φ : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
      (Matrix.mulVecLin (A.map (Int.cast : ℤ → ℝ))).toAffineMap +
        AffineMap.const ℝ (Fin n → ℝ) (fun r => (b r : ℝ))
    have hφ : (fun x : Fin n → ℝ => (A.map (Int.cast : ℤ → ℝ)) *ᵥ x + fun r => (b r : ℝ)) = φ := by
      funext x
      simp [φ]
    rw [hφ]
    unfold polytope
    rw [AffineMap.image_convexHull, ← Set.range_comp]
    congr 1
    congr 1
    funext i
    rw [← hφ]
    have hk := OMA.key s t hs i
    have hi : A *ᵥ s i + b = t i := by
      have : A *ᵥ (s i - s 0) = t i - t 0 := hk
      rw [Matrix.mulVec_sub] at this
      show A *ᵥ s i + (t 0 - A *ᵥ s 0) = t i
      linear_combination this
    funext r
    have h3 := congrFun hi r
    have h4 := RingHom.map_mulVec (Int.castRingHom ℝ) A (s i) r
    simp only [Function.comp, Pi.add_apply] at h3 ⊢
    have h5 : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ fun r => (s i r : ℝ)) r = ((A *ᵥ s i) r : ℤ) := by
      rw [eq_comm]
      simpa [Function.comp_def] using h4
    rw [h5, ← h3]
    push_cast
    ring
