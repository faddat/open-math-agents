import OMAStatements.S_mo_299100
import Mathlib

open scoped ComplexOrder

namespace X299100
open scoped InnerProductSpace ComplexOrder

variable {n : ℕ}

lemma exists_vec (P Q : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    ∃ v : (EuclideanSpace ℂ (Fin n)), v ≠ 0 ∧ (∀ j, i < j → ⟪P j, v⟫_ℂ = 0) ∧ (∀ j, j < i → ⟪Q j, v⟫_ℂ = 0) := by
  classical
  let φ : (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] ({j : Fin n // j ≠ i} → ℂ) :=
    LinearMap.pi (fun j => if i < j.1 then innerₛₗ ℂ (P j) else innerₛₗ ℂ (Q j))
  have hdim : Module.finrank ℂ ({j : Fin n // j ≠ i} → ℂ) < Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace_fin]
    simpa using Fintype.card_subtype_lt (p := fun j : Fin n => j ≠ i) (x := i) (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨v, hv0, fun j hj => ?_, fun j hj => ?_⟩
  · have h0 : φ v = 0 := hv
    have := congrFun h0 ⟨j, hj.ne'⟩
    simpa [φ, hj] using this
  · have h0 : φ v = 0 := hv
    have := congrFun h0 ⟨j, hj.ne⟩
    simpa [φ, not_lt.mpr hj.le] using this

lemma rayleigh {T : (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] (EuclideanSpace ℂ (Fin n))} (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n) (v : (EuclideanSpace ℂ (Fin n))) :
    RCLike.re ⟪v, T v⟫_ℂ = ∑ j, hT.eigenvalues hn j * ‖⟪hT.eigenvectorBasis hn j, v⟫_ℂ‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner v (T v), map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← hT, hT.apply_eigenvectorBasis, inner_smul_left, ← inner_conj_symm v]
  simp only [RCLike.conj_ofReal]
  rw [mul_left_comm, RCLike.conj_mul]
  norm_cast


lemma inner_eig {T : (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] (EuclideanSpace ℂ (Fin n))} (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n) (v : (EuclideanSpace ℂ (Fin n)))
    (j : Fin n) : ⟪hT.eigenvectorBasis hn j, T v⟫_ℂ =
      (hT.eigenvalues hn j : ℂ) * ⟪hT.eigenvectorBasis hn j, v⟫_ℂ := by
  rw [← hT, hT.apply_eigenvectorBasis, inner_smul_left]
  simp

lemma normsq_map {T : (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] (EuclideanSpace ℂ (Fin n))} (hT : T.IsSymmetric) (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n) (v : (EuclideanSpace ℂ (Fin n))) :
    ‖T v‖ ^ 2 = ∑ j, hT.eigenvalues hn j ^ 2 * ‖⟪hT.eigenvectorBasis hn j, v⟫_ℂ‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right (T v)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [inner_eig hT hn, norm_mul, mul_pow]
  simp

lemma lower {TA TB : (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] (EuclideanSpace ℂ (Fin n))} (hA : TA.IsSymmetric) (hB : TB.IsSymmetric)
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n) (c : ℝ) (hc : 0 ≤ c) (hpos : ∀ j, 0 < hA.eigenvalues hn j)
    (hq : ∀ v, RCLike.re ⟪v, TA v⟫_ℂ + c * ‖TA v‖ ^ 2 ≤ RCLike.re ⟪v, TB v⟫_ℂ) (i : Fin n) :
    hA.eigenvalues hn i + c * hA.eigenvalues hn i ^ 2 ≤ hB.eigenvalues hn i := by
  set u := hA.eigenvectorBasis hn
  set w := hB.eigenvectorBasis hn
  set a := hA.eigenvalues hn
  set β := hB.eigenvalues hn
  obtain ⟨v, hv0, hP, hQ⟩ := exists_vec u w i
  have hvpos : 0 < ‖v‖ ^ 2 := by positivity
  have h1 : RCLike.re ⟪v, TB v⟫_ℂ ≤ β i * ‖v‖ ^ 2 := by
    rw [rayleigh hB hn, ← w.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rcases lt_or_ge j i with hj | hj
    · rw [hQ j hj]; simp
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues_antitone hn hj) (by positivity)
  have h2 : (a i + c * a i ^ 2) * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, TA v⟫_ℂ + c * ‖TA v‖ ^ 2 := by
    rw [rayleigh hA hn, normsq_map hA hn, ← u.sum_sq_norm_inner_right v, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rcases lt_or_ge i j with hj | hj
    · rw [hP j hj]; simp
    · have hm : a i ≤ a j := hA.eigenvalues_antitone hn hj
      have hai := hpos i
      have hx : 0 ≤ ‖⟪u j, v⟫_ℂ‖ ^ 2 := by positivity
      have hsq : a i ^ 2 ≤ a j ^ 2 := pow_le_pow_left₀ hai.le hm 2
      have := mul_le_mul_of_nonneg_left hsq hc
      have : a i + c * a i ^ 2 ≤ a j + c * a j ^ 2 := by linarith
      nlinarith
  have := (h2.trans (hq v)).trans h1
  exact le_of_mul_le_mul_right this hvpos

lemma upper {TA TB : (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] (EuclideanSpace ℂ (Fin n))} (hA : TA.IsSymmetric) (hB : TB.IsSymmetric)
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n) (c : ℝ) (hc : 0 ≤ c) (hpos : ∀ j, 0 < hA.eigenvalues hn j)
    (hq : ∀ v, RCLike.re ⟪v, TB v⟫_ℂ ≤ RCLike.re ⟪v, TA v⟫_ℂ + c * ‖TA v‖ ^ 2) (i : Fin n) :
    hB.eigenvalues hn i ≤ hA.eigenvalues hn i + c * hA.eigenvalues hn i ^ 2 := by
  set u := hA.eigenvectorBasis hn
  set w := hB.eigenvectorBasis hn
  set a := hA.eigenvalues hn
  set β := hB.eigenvalues hn
  obtain ⟨v, hv0, hP, hQ⟩ := exists_vec w u i
  have hvpos : 0 < ‖v‖ ^ 2 := by positivity
  have h1 : β i * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, TB v⟫_ℂ := by
    rw [rayleigh hB hn, ← w.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rcases lt_or_ge i j with hj | hj
    · rw [hP j hj]; simp
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues_antitone hn hj) (by positivity)
  have h2 : RCLike.re ⟪v, TA v⟫_ℂ + c * ‖TA v‖ ^ 2 ≤ (a i + c * a i ^ 2) * ‖v‖ ^ 2 := by
    rw [rayleigh hA hn, normsq_map hA hn, ← u.sum_sq_norm_inner_right v, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rcases lt_or_ge j i with hj | hj
    · rw [hQ j hj]; simp
    · have hm : a j ≤ a i := hA.eigenvalues_antitone hn hj
      have haj := hpos j
      have hx : 0 ≤ ‖⟪u j, v⟫_ℂ‖ ^ 2 := by positivity
      have hsq : a j ^ 2 ≤ a i ^ 2 := pow_le_pow_left₀ haj.le hm 2
      have := mul_le_mul_of_nonneg_left hsq hc
      have : a j + c * a j ^ 2 ≤ a i + c * a i ^ 2 := by linarith
      nlinarith
  have := (h1.trans (hq v)).trans h2
  exact le_of_mul_le_mul_right this hvpos

end X299100

open X299100 InnerProductSpace OMA.S_mo_299100 in
theorem X299100.mainT : ∀ (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef)
    (d : Fin n → ℝ) (_hd : ∀ i, 0 < d i),
    ∃ hB : (augmented A d).IsHermitian, ∀ i : Fin n,
      let a := orderedEigenvalues hA.isHermitian i
      let b := orderedEigenvalues hB i
      let dMin := Finset.univ.inf' Finset.univ_nonempty d
      let dMax := Finset.univ.sup' Finset.univ_nonempty d
      a + dMin * a ^ 2 ≤ b ∧ b ≤ a + dMax * a ^ 2 := by
  intro n _ A hA d hd
  have hAh : A.IsHermitian := hA.isHermitian
  have hBh : (augmented A d).IsHermitian := by
    unfold augmented Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh.eq,
      Matrix.diagonal_conjTranspose]
    have hs : (star fun i => ((d i : ℝ) : ℂ)) = fun i => (d i : ℂ) := by
      funext k; simp
    rw [hs]
    simp [Matrix.mul_assoc]
  refine ⟨hBh, fun i => ?_⟩
  intro a b dMin dMax
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  have hTA : (Matrix.toEuclideanLin A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAh
  have hTB : (Matrix.toEuclideanLin (augmented A d)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hBh
  set TA := Matrix.toEuclideanLin A
  set TD := Matrix.toEuclideanLin (Matrix.diagonal (fun i => (d i : ℂ)))
  have hTBv : ∀ v, Matrix.toEuclideanLin (augmented A d) v = TA v + TA (TD (TA v)) := by
    intro v
    simp [TA, TD, augmented, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
  have hdiag : ∀ x : EuclideanSpace ℂ (Fin n),
      RCLike.re ⟪x, TD x⟫_ℂ = ∑ k, d k * ‖x k‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [TD, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal,
      dotProduct, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_assoc, Pi.star_apply, RCLike.star_def, RCLike.mul_conj]
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul]
    norm_cast
  have hnx : ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := by
    intro x; rw [EuclideanSpace.norm_sq_eq]
  have hdmin : ∀ k, dMin ≤ d k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hdmax : ∀ k, d k ≤ dMax := fun k => Finset.le_sup' _ (Finset.mem_univ k)
  have hdmin0 : 0 ≤ dMin := by
    rw [Finset.le_inf'_iff]; intro k _; exact (hd k).le
  have hdmax0 : 0 ≤ dMax := le_trans (hdmin0.trans (hdmin 0)) (hdmax 0)
  have hD1 : ∀ x, dMin * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, TD x⟫_ℂ := by
    intro x; rw [hdiag, hnx, Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hdmin k) (by positivity))
  have hD2 : ∀ x, RCLike.re ⟪x, TD x⟫_ℂ ≤ dMax * ‖x‖ ^ 2 := by
    intro x; rw [hdiag, hnx, Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hdmax k) (by positivity))
  have hquad : ∀ v, RCLike.re ⟪v, Matrix.toEuclideanLin (augmented A d) v⟫_ℂ =
      RCLike.re ⟪v, TA v⟫_ℂ + RCLike.re ⟪TA v, TD (TA v)⟫_ℂ := by
    intro v
    rw [hTBv, inner_add_right, map_add, ← hTA v (TD (TA v))]
  have hposx : ∀ x : EuclideanSpace ℂ (Fin n), x ≠ 0 → 0 < RCLike.re ⟪x, TA x⟫_ℂ := by
    intro x hx
    have hx' : (WithLp.ofLp x) ≠ 0 := by
      intro h; apply hx; rw [← WithLp.toLp_ofLp (p := 2) x, h]; rfl
    have := hA.dotProduct_mulVec_pos hx'
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [TA, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
    rw [dotProduct_comm]
    exact (RCLike.pos_iff.mp this).1
  have hpos : ∀ j, 0 < hTA.eigenvalues hn j := by
    intro j
    have h1 := hposx _ ((hTA.eigenvectorBasis hn).orthonormal.ne_zero j)
    rw [hTA.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
      (hTA.eigenvectorBasis hn).orthonormal.1 j] at h1
    simpa using h1
  constructor
  · exact lower hTA hTB hn dMin hdmin0 hpos (fun v => by
      rw [hquad]; have := hD1 (TA v); linarith) i
  · exact upper hTA hTB hn dMax hdmax0 hpos (fun v => by
      rw [hquad]; have := hD2 (TA v); linarith) i

theorem OMA.solution : type_of% @OMA.S_mo_299100.main := X299100.mainT
