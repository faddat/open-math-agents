import OMAStatements.S_mo_505955

-- Credit: @faddat

namespace OMA.P505955

/-- The shift of sequences, as an algebra homomorphism. -/
def S : (ℕ → ℂ) →ₐ[ℂ] (ℕ → ℂ) where
  toFun := fun u k => u (k + 1)
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  commutes' := fun _ => rfl

/-- A sequence is good if it lies in a finitely generated space of sequences which the shift
maps onto itself. -/
def Good (u : ℕ → ℂ) : Prop :=
  ∃ W : Submodule ℂ (ℕ → ℂ), W.FG ∧ u ∈ W ∧ W.map S.toLinearMap = W

theorem good_const (c : ℂ) : Good (fun _ => c) := by
  refine ⟨Submodule.span ℂ {1}, Submodule.fg_span_singleton _, ?_, ?_⟩
  · have : (fun _ : ℕ => c) = c • (1 : ℕ → ℂ) := by
      funext k
      simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.map_span, Set.image_singleton]
    congr 1

theorem good_mul {u v : ℕ → ℂ} (hu : Good u) (hv : Good v) : Good (u * v) := by
  obtain ⟨W1, f1, m1, s1⟩ := hu
  obtain ⟨W2, f2, m2, s2⟩ := hv
  refine ⟨W1 * W2, f1.mul f2, Submodule.mul_mem_mul m1 m2, ?_⟩
  rw [Submodule.map_mul, s1, s2]

theorem good_add {u v : ℕ → ℂ} (hu : Good u) (hv : Good v) : Good (u + v) := by
  obtain ⟨W1, f1, m1, s1⟩ := hu
  obtain ⟨W2, f2, m2, s2⟩ := hv
  refine ⟨W1 ⊔ W2, f1.sup f2, Submodule.add_mem_sup m1 m2, ?_⟩
  rw [Submodule.map_sup, s1, s2]

theorem good_sum {ι : Type} (s : Finset ι) (u : ι → ℕ → ℂ) (h : ∀ i, Good (u i)) :
    Good (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact good_const 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact good_add (h a) ih

theorem good_prod {ι : Type} (s : Finset ι) (u : ι → ℕ → ℂ) (h : ∀ i, Good (u i)) :
    Good (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact good_const 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact good_mul (h a) ih

theorem good_nonzero {u : ℕ → ℂ} (hu : Good u) (h0 : u 0 ≠ 0) : ∃ k, 1 ≤ k ∧ u k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨W, hfg, hmem, hmap⟩ := hu
  have hfin : Module.Finite ℂ W := Module.Finite.iff_fg.mpr hfg
  have hSW : ∀ x ∈ W, S.toLinearMap x ∈ W := by
    intro x hx
    rw [← hmap]
    exact Submodule.mem_map_of_mem hx
  let g : W →ₗ[ℂ] W := S.toLinearMap.restrict hSW
  have hsurj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [← hmap] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hinj : Function.Injective g := LinearMap.injective_iff_surjective.mpr hsurj
  have hSu : S.toLinearMap u = 0 := by
    funext k
    exact hcon (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hg : g ⟨u, hmem⟩ = 0 := by
    apply Subtype.ext
    exact hSu
  have hz : (⟨u, hmem⟩ : W) = 0 := hinj (by rw [hg, map_zero])
  have : u = 0 := congrArg Subtype.val hz
  exact h0 (by rw [this]; rfl)

theorem good_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A) (a b : Fin n) :
    Good (fun k => (A ^ k) a b) := by
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun X k => (A ^ k * X) a b
      map_add' := by
        intro X Y
        funext k
        simp [Matrix.mul_add]
      map_smul' := by
        intro c X
        funext k
        simp }
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨LinearMap.range Φ, ?_, ⟨1, ?_⟩, ?_⟩
  · rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map Φ
  · funext k
    simp [Φ]
  · have hcomp : S.toLinearMap ∘ₗ Φ = Φ ∘ₗ (LinearMap.mulLeft ℂ A) := by
      apply LinearMap.ext
      intro X
      funext k
      show (A ^ (k + 1) * X) a b = (A ^ k * (A * X)) a b
      rw [pow_succ, Matrix.mul_assoc]
    have hsurj : LinearMap.range (LinearMap.mulLeft ℂ A) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro X
      refine ⟨A⁻¹ * X, ?_⟩
      show A * (A⁻¹ * X) = X
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet, Matrix.one_mul]
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _ hsurj]

theorem good_det {m : ℕ} (e : Fin m → Fin m → ℕ → ℂ) (h : ∀ a b, Good (e a b)) :
    Good (fun k => (Matrix.of (fun a b => e a b k)).det) := by
  have : (fun k => (Matrix.of (fun a b => e a b k)).det) =
      ∑ σ : Equiv.Perm (Fin m), (fun _ : ℕ => (((Equiv.Perm.sign σ : ℤ) : ℂ))) *
        ∏ i : Fin m, e (σ i) i := by
    funext k
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact good_sum _ _ (fun σ => good_mul (good_const _) (good_prod _ _ (fun i => h _ _)))

/-- Matrices all of whose leading principal minors are nonzero have an LU decomposition. -/
theorem lu_exists : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
    (∀ (i : ℕ) (h : i ≤ n), (M.submatrix (Fin.castLE h) (Fin.castLE h)).det ≠ 0) →
    ∃ L U : Matrix (Fin n) (Fin n) ℂ,
      (∀ i j, i < j → L i j = 0) ∧ (∀ i j, j < i → U i j = 0) ∧ M = L * U := by
  intro n
  induction n with
  | zero =>
    intro M _
    exact ⟨0, 0, fun _ _ _ => rfl, fun _ _ _ => rfl, by ext i; exact i.elim0⟩
  | succ n ih =>
    intro M hM
    set M' : Matrix (Fin n) (Fin n) ℂ := M.submatrix Fin.castSucc Fin.castSucc with hM'
    have hminor : ∀ (i : ℕ) (h : i ≤ n),
        (M'.submatrix (Fin.castLE h) (Fin.castLE h)).det ≠ 0 := by
      intro i h
      have := hM i (h.trans (Nat.le_succ n))
      exact this
    obtain ⟨L', U', hL', hU', hLU⟩ := ih M' hminor
    have hdetM' : M'.det ≠ 0 := by
      have := hM n (Nat.le_succ n)
      exact this
    rw [hLU, Matrix.det_mul] at hdetM'
    have hdL : IsUnit L'.det := (isUnit_iff_ne_zero).mpr (left_ne_zero_of_mul hdetM')
    have hdU : IsUnit U'.det := (isUnit_iff_ne_zero).mpr (right_ne_zero_of_mul hdetM')
    set b : Fin n → ℂ := fun i => M (Fin.castSucc i) (Fin.last n) with hb
    set c : Fin n → ℂ := fun j => M (Fin.last n) (Fin.castSucc j) with hc
    set ℓ : Fin n → ℂ := Matrix.vecMul c U'⁻¹ with hℓ
    set u : Fin n → ℂ := Matrix.mulVec L'⁻¹ b with hu
    set δ : ℂ := M (Fin.last n) (Fin.last n) - ℓ ⬝ᵥ u with hδ
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j =>
      Fin.lastCases (motive := fun _ => ℂ)
        (Fin.lastCases (motive := fun _ => ℂ) 1 (fun j' => ℓ j') j)
        (fun i' => Fin.lastCases (motive := fun _ => ℂ) 0 (fun j' => L' i' j') j) i
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j =>
      Fin.lastCases (motive := fun _ => ℂ)
        (Fin.lastCases (motive := fun _ => ℂ) δ (fun _ => 0) j)
        (fun i' => Fin.lastCases (motive := fun _ => ℂ) (u i') (fun j' => U' i' j') j) i
    have hLu : Matrix.mulVec L' u = b := by
      rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L' hdL, Matrix.one_mulVec]
    have hℓU : Matrix.vecMul ℓ U' = c := by
      rw [hℓ, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul U' hdU, Matrix.vecMul_one]
    refine ⟨L, U, ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last j))
      | cast i' =>
        induction j using Fin.lastCases with
        | last => simp [L]
        | cast j' =>
          have : i' < j' := by simpa using hij
          simpa [L] using hL' i' j' this
    · intro i j hij
      induction j using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last i))
      | cast j' =>
        induction i using Fin.lastCases with
        | last => simp [U]
        | cast i' =>
          have : j' < i' := by simpa using hij
          simpa [U] using hU' i' j' this
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          have h1 : ∑ k : Fin n, ℓ k * u k = ℓ ⬝ᵥ u := rfl
          simp only [L, U, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul]
          rw [h1, hδ]
          ring
        | cast j' =>
          have h1 : ∑ k : Fin n, ℓ k * U' k j' = c j' := by
            rw [← hℓU]
            rfl
          simp only [L, U, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
          rw [h1]
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          have h1 : ∑ k : Fin n, L' i' k * u k = b i' := by
            rw [← hLu]
            rfl
          simp only [L, U, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
          rw [h1]
        | cast j' =>
          have h1 : ∑ k : Fin n, L' i' k * U' k j' = M' i' j' := by
            rw [hLU, Matrix.mul_apply]
          simp only [L, U, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
          rw [h1]
          rfl

end OMA.P505955

open OMA.P505955 in
theorem OMA.solution : type_of% @OMA.S_mo_505955.main := by
  intro n A hA
  let f : ℕ → ℂ := ∏ i : Fin (n + 1), (fun k =>
    ((A ^ k).submatrix (Fin.castLE (Nat.le_of_lt_succ i.isLt))
      (Fin.castLE (Nat.le_of_lt_succ i.isLt))).det)
  have hgood : Good f := by
    refine good_prod _ _ (fun i => ?_)
    exact good_det (fun a b k => (A ^ k) (Fin.castLE (Nat.le_of_lt_succ i.isLt) a)
      (Fin.castLE (Nat.le_of_lt_succ i.isLt) b)) (fun a b => good_entry A hA _ _)
  have hf0 : f 0 ≠ 0 := by
    have : f 0 = 1 := by
      simp only [f, Finset.prod_apply, pow_zero]
      refine Finset.prod_eq_one (fun i _ => ?_)
      rw [Matrix.submatrix_one _ (Fin.castLE_injective _), Matrix.det_one]
    rw [this]
    exact one_ne_zero
  obtain ⟨k, hk1, hk⟩ := good_nonzero hgood hf0
  have hminor : ∀ (i : ℕ) (h : i ≤ n),
      ((A ^ k).submatrix (Fin.castLE h) (Fin.castLE h)).det ≠ 0 := by
    intro i h
    simp only [f, Finset.prod_apply] at hk
    rw [Finset.prod_ne_zero_iff] at hk
    exact hk ⟨i, Nat.lt_succ_of_le h⟩ (Finset.mem_univ _)
  obtain ⟨L, U, hL, hU, hLU⟩ := lu_exists n (A ^ k) hminor
  refine ⟨k, 1, hk1, L, U, hL, hU, ?_⟩
  rw [Matrix.permMatrix_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  exact hLU
