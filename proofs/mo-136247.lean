import OMAStatements.S_mo_136247

namespace OMA.MO136247P

theorem inv_eq_conj (ζ : ℂ) (h : ‖ζ‖ = 1) : ζ⁻¹ = (starRingEnd ℂ) ζ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  simp

theorem real_of_mem (ζ : ℂ) (h : ‖ζ‖ = 1) (y : ℂ)
    (hy : y ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ)) : y.im = 0 := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx, inv_eq_conj ζ h]
    simp
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [Complex.mul_im, hx, hy]

theorem decomp (ζ : ℂ) (h0 : ζ ≠ 0) (x : ℂ) (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) :
    ∃ a ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ), ∃ b ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ),
      x = a + b * ζ := by
  set R := Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ)
  have hθ : ζ + ζ⁻¹ ∈ R := Algebra.subset_adjoin (Set.mem_singleton _)
  have hsq : ζ * ζ = (ζ + ζ⁻¹) * ζ - 1 := by field_simp; ring
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨0, R.zero_mem, 1, R.one_mem, by ring⟩
  | algebraMap r => exact ⟨algebraMap ℤ ℂ r, R.algebraMap_mem r, 0, R.zero_mem, by ring⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, R.add_mem ha hc, b + d, R.add_mem hb hd, by ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    refine ⟨a * c - b * d, R.sub_mem (R.mul_mem ha hc) (R.mul_mem hb hd),
      a * d + b * c + b * d * (ζ + ζ⁻¹),
      R.add_mem (R.add_mem (R.mul_mem ha hd) (R.mul_mem hb hc)) (R.mul_mem (R.mul_mem hb hd) hθ), ?_⟩
    linear_combination (b * d) * hsq

end OMA.MO136247P

open OMA.MO136247P in
theorem OMA.solution : type_of% @OMA.S_mo_136247.main := by
  intro n hn ζ hζ x
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one hn.ne'
  have h0 : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  set R := Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ)
  constructor
  · rintro ⟨hx, him⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := decomp ζ h0 x hx
    have hai := real_of_mem ζ hnorm a ha
    have hbi := real_of_mem ζ hnorm b hb
    simp only [Complex.add_im, Complex.mul_im, hai, hbi, zero_mul, zero_add, add_zero] at him
    rcases mul_eq_zero.1 him with hb0 | hz
    · have : b = 0 := Complex.ext hb0 hbi
      rw [this, zero_mul, add_zero]
      exact ha
    · have hre : |ζ.re| = 1 := by
        have : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [hz])
        rw [this, Complex.norm_real, Real.norm_eq_abs] at hnorm
        exact hnorm
      have hζR : ζ ∈ R := by
        have : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [hz])
        rcases abs_eq (zero_le_one) |>.1 hre with h | h
        · rw [this, h]
          simp [R.one_mem]
        · rw [this, h]
          simp [R.neg_mem R.one_mem]
      exact R.add_mem ha (R.mul_mem hb hζR)
  · intro hx
    refine ⟨?_, real_of_mem ζ hnorm x hx⟩
    have hsub : R ≤ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
      apply Algebra.adjoin_le
      intro y hy
      rw [Set.mem_singleton_iff.1 hy]
      have hz : ζ ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := Algebra.subset_adjoin (Set.mem_singleton _)
      have hinv : ζ⁻¹ = ζ ^ (n - 1) := by
        have := hζ.pow_eq_one
        exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hn, this])
      exact Subalgebra.add_mem _ hz (by rw [hinv]; exact Subalgebra.pow_mem _ hz _)
    exact hsub hx
