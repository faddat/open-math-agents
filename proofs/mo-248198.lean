import OMAStatements.S_mo_248198

-- Credit: @faddat

open Matrix in
theorem OMA.aux1 (N k : ℕ) (h : k ≤ N) (f : Fin N → ℝ) :
    ∑ m : Fin N, (if (m : ℕ) < k then f m else 0) = ∑ j : Fin k, f (Fin.castLE h j) := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun m : Fin N => (m : ℕ) < k) = Finset.univ.map (Fin.castLEEmb h) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hm
      exact ⟨⟨m, hm⟩, by ext; simp⟩
    · rintro ⟨j, rfl⟩
      simp
  rw [this, Finset.sum_map]
  rfl

theorem OMA.aux2 (N k : ℕ) (μ h : Fin N → ℝ) (hμ : Antitone μ) (h0 : ∀ i, 0 ≤ h i)
    (h1 : ∀ i, h i ≤ 1) (hs : ∑ i, h i = k) :
    ∑ i, μ i * h i ≤ ∑ i : Fin N, if (i : ℕ) < k then μ i else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hz : ∀ i, h i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).1 (by simpa using hs) i
        (Finset.mem_univ i)
      exact this
    simp [hz]
  · have hkN : k ≤ N := by
      have : ∑ i : Fin N, h i ≤ ∑ i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => h1 i)
      rw [hs] at this
      simpa using this
    set c : ℝ := μ ⟨k - 1, by omega⟩ with hc
    have hcount : ∑ i : Fin N, (if (i : ℕ) < k then (1 : ℝ) else 0) = k := by
      rw [OMA.aux1 N k hkN (fun _ => (1 : ℝ))]
      simp
    have hterm : ∀ i : Fin N, μ i * h i - (if (i : ℕ) < k then μ i else 0)
        ≤ c * (h i - (if (i : ℕ) < k then (1 : ℝ) else 0)) := by
      intro i
      by_cases hi : (i : ℕ) < k
      · have hmc : c ≤ μ i := hμ (by
          rw [Fin.le_def]; simp; omega)
        simp only [hi, if_true]
        nlinarith [h0 i, h1 i]
      · have hmc : μ i ≤ c := hμ (by
          rw [Fin.le_def]; simp; omega)
        simp only [hi, if_false, sub_zero]
        nlinarith [h0 i, h1 i]
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, hcount] at this
    linarith

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_248198.main := by
  intro n k A hA hkn
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  set d : Fin n → ℝ := hA.eigenvalues with hd
  have hspec : A = U * diagonal d * Uᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have h2 : (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℝ) = d := by
      ext i; simp [hd]
    rw [h2] at h
    rw [h]
    simp [hU, star_eq_conjTranspose]
  have hU1 : Uᵀ * U = 1 := by
    have := (hA.eigenvectorUnitary).2
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [hU, star_eq_conjTranspose] using h
  have hU2 : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [hU, star_eq_conjTranspose] using h
  set e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  have hde : ∀ m, d (e m) = hA.eigenvalues₀ m := by
    intro m
    simp [hd, Matrix.IsHermitian.eigenvalues, he]
  have hkN : k ≤ Fintype.card (Fin n) := by simpa using hkn
  constructor
  · -- attained
    let g : Fin k → Fin n := fun j => e (Fin.castLE hkN j)
    have hg : Function.Injective g := by
      intro a b hab
      have := e.injective hab
      exact Fin.castLE_injective hkN this
    refine ⟨U.submatrix id g, ?_, ?_⟩
    · have : (U.submatrix id g)ᵀ * (U.submatrix id g) = (Uᵀ * U).submatrix g g := by
        ext a b; simp [Matrix.mul_apply]
      rw [this, hU1]
      exact Matrix.submatrix_one g hg
    · have h3 : (U.submatrix id g)ᵀ * A * (U.submatrix id g) = (Uᵀ * A * U).submatrix g g := by
        ext a b; simp [Matrix.mul_apply]
      have h4 : Uᵀ * A * U = diagonal d := by
        rw [hspec]
        calc Uᵀ * (U * diagonal d * Uᵀ) * U = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by
              simp only [Matrix.mul_assoc]
          _ = diagonal d := by rw [hU1]; simp
      rw [h3, h4, OMA.aux1 _ k hkN]
      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (hde _).symm
  · rintro t ⟨V, hV, rfl⟩
    set W : Matrix (Fin n) (Fin k) ℝ := Uᵀ * V with hW
    have hWW : Wᵀ * W = 1 := by
      rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Vᵀ * U * (Uᵀ * V) = Vᵀ * (U * Uᵀ) * V := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU2]; simp [hV]
    have htr : (Vᵀ * A * V).trace = (Wᵀ * diagonal d * W).trace := by
      rw [hspec, hW, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    set h : Fin n → ℝ := fun i => ∑ j, W i j ^ 2 with hh
    have htr2 : (Wᵀ * diagonal d * W).trace = ∑ i, d i * h i := by
      have hdiag : ∀ j, (Wᵀ * diagonal d * W) j j = ∑ i, d i * W i j ^ 2 := by
        intro j
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        ring
      simp only [Matrix.trace, Matrix.diag, hdiag, hh, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h0 : ∀ i, 0 ≤ h i := fun i => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsum : ∑ i, h i = k := by
      simp only [hh]
      rw [Finset.sum_comm]
      have : ∀ j : Fin k, ∑ i, W i j ^ 2 = 1 := by
        intro j
        have := congrFun (congrFun hWW j) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp [this]
    have h1 : ∀ i, h i ≤ 1 := by
      intro i
      set P : Matrix (Fin n) (Fin n) ℝ := W * Wᵀ with hP
      have hPP : P * P = P := by
        rw [hP]
        calc W * Wᵀ * (W * Wᵀ) = W * (Wᵀ * W) * Wᵀ := by simp only [Matrix.mul_assoc]
          _ = W * Wᵀ := by rw [hWW]; simp
      have hPs : ∀ a b, P a b = P b a := by
        intro a b
        simp only [hP, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hPi : P i i = h i := by
        simp only [hP, Matrix.mul_apply, Matrix.transpose_apply, hh]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h5 : P i i = ∑ l, P i l ^ 2 := by
        have := congrFun (congrFun hPP i) i
        rw [Matrix.mul_apply] at this
        rw [← this]
        exact Finset.sum_congr rfl fun l _ => by rw [hPs l i]; ring
      have h6 : P i i ^ 2 ≤ ∑ l, P i l ^ 2 :=
        Finset.single_le_sum (f := fun l => P i l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← hPi]
      nlinarith [h0 i]
    rw [htr, htr2]
    have h7 : ∑ i, d i * h i = ∑ m, hA.eigenvalues₀ m * h (e m) := by
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun m _ => by rw [hde]
    rw [h7]
    apply OMA.aux2 _ k _ _ hA.eigenvalues₀_antitone (fun m => h0 _) (fun m => h1 _)
    rw [Equiv.sum_comp e]
    exact hsum
