import OMAStatements.S_mo_465882
import Mathlib

open scoped InnerProductSpace

open Module Matrix in
theorem X465882.mainT : ∀ (k n a b : ℕ) (A : Matrix (Fin k) (Fin a) ℝ)
    (B : Matrix (Fin b) (Fin k) ℝ),
    let L := A * A.transpose + B.transpose * B
    let T := L.toEuclideanLin
    ∀ _kernelBasis : Module.Basis (Fin n) ℝ (LinearMap.ker T),
      ∃ U : OrthonormalBasis (Fin (k - n)) ℝ (LinearMap.ker T)ᗮ,
        let C : Matrix (Fin (k - n)) (Fin (k - n)) ℝ :=
          fun i j => ⟪(U i : EuclideanSpace ℝ (Fin k)), T (U j)⟫_ℝ
        C.det ≠ 0 ∧ L.charpoly = Polynomial.X ^ n * C.charpoly := by
  intro k n a b A B L T kb
  have hLh : L.IsHermitian := by
    have : L = A * Aᴴ + Bᴴ * B := by
      simp [L, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [this]
    exact (Matrix.isHermitian_mul_conjTranspose_self A).add
      (Matrix.isHermitian_conjTranspose_mul_self B)
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hLh
  set K := LinearMap.ker T with hKdef
  have hKn : finrank ℝ K = n := by
    rw [Module.finrank_eq_card_basis kb]; simp
  have hW : finrank ℝ Kᗮ = k - n := by
    have := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin, hKn] at this
    omega
  let U : OrthonormalBasis (Fin (k - n)) ℝ Kᗮ := (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hW)
  refine ⟨U, ?_⟩
  intro C
  have hinv : ∀ w ∈ Kᗮ, T w ∈ Kᗮ := by
    intro w hw
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [← hT v w]
    have : T v = 0 := hv
    rw [this, inner_zero_left]
  let TW : Kᗮ →ₗ[ℝ] Kᗮ := T.restrict hinv
  have hC : C = LinearMap.toMatrix U.toBasis U.toBasis TW := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    simp [C, TW, LinearMap.restrict_apply]
  have hinj : Function.Injective TW := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : T w = 0 := by
      have := congrArg Subtype.val hw
      simpa [TW, LinearMap.restrict_apply] using this
    have h2 : (w : EuclideanSpace ℝ (Fin k)) ∈ K := h1
    have h3 := w.2
    rw [Submodule.mem_orthogonal] at h3
    have := h3 _ h2
    rw [inner_self_eq_zero] at this
    exact Subtype.ext this
  constructor
  · rw [hC, LinearMap.det_toMatrix]
    have := (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo TW hinj)).ne_zero
    exact this
  · have hcompl : IsCompl K Kᗮ := Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
    let bE : Basis (Fin n ⊕ Fin (k - n)) ℝ (EuclideanSpace ℝ (Fin k)) :=
      (kb.prod U.toBasis).map (Submodule.prodEquivOfIsCompl K Kᗮ hcompl)
    have h1 : L.charpoly = T.charpoly :=
      (Matrix.charpoly_toLin L (EuclideanSpace.basisFun (Fin k) ℝ).toBasis).symm
    have hrepr : ∀ y : Kᗮ, ∀ i, bE.repr (y : EuclideanSpace ℝ (Fin k)) i =
        Sum.elim (fun _ => 0) (fun i => U.toBasis.repr y i) i := by
      intro y i
      simp only [bE, Basis.map_repr, LinearEquiv.trans_apply]
      rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
      rcases i with i | i
      · rw [Basis.prod_repr_inl]; simp
      · rw [Basis.prod_repr_inr]; simp
    have hbl : ∀ j, bE (Sum.inl j) = (kb j : EuclideanSpace ℝ (Fin k)) := by
      intro j; simp [bE]
    have hbr : ∀ j, bE (Sum.inr j) = (U j : EuclideanSpace ℝ (Fin k)) := by
      intro j; simp [bE]
    have h2 : LinearMap.toMatrix bE bE T = Matrix.fromBlocks 0 0 0 C := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      rcases j with j | j
      · rw [hbl, show T (kb j) = 0 from (kb j).2]
        rcases i with i | i <;> simp
      · have hTU : T (U j) = ((TW (U j) : Kᗮ) : EuclideanSpace ℝ (Fin k)) := rfl
        rw [hbr, hTU, hrepr]
        rcases i with i | i
        · simp
        · simp only [Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
          rw [hC, LinearMap.toMatrix_apply]
          simp
    rw [h1, ← LinearMap.charpoly_toMatrix T bE, h2, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_zero, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_465882.main := X465882.mainT
