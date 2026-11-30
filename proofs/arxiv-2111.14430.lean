import OMAStatements.S_arxiv_2111_14430

namespace OMA.P_arxiv_2111_14430

open OMA.S_arxiv_2111_14430 Finset

lemma reindex (m : ℕ) (F : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), F j l * g (l + j) =
      ∑ i ∈ range (2 * m + 1), g i *
        ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), if j + l = i then F j l else 0 := by
  have h : ∀ j ∈ range (m + 1), ∀ l ∈ range (m + 1),
      F j l * g (l + j) = ∑ i ∈ range (2 * m + 1), if j + l = i then F j l * g i else 0 := by
    intro j hj l hl
    rw [sum_ite_eq]
    rw [if_pos (by simp only [mem_range] at hj hl ⊢; omega), add_comm]
  rw [sum_congr rfl (fun j hj => sum_congr rfl (fun l hl => h j hj l hl))]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

lemma autoconv_total (m : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range (2 * m + 1), autoconv m x i = (∑ j ∈ range (m + 1), x j) ^ 2 := by
  unfold autoconv
  have := reindex m (fun a b => x a * x b) (fun _ => 1)
  simp only [mul_one, one_mul] at this
  rw [← this, sq, sum_mul_sum]

lemma autoconv_nonneg (m : ℕ) (x : ℕ → ℝ) (hx : ∀ j ≤ m, 0 < x j) (i : ℕ) :
    0 ≤ autoconv m x i := by
  unfold autoconv
  apply sum_nonneg; intro a ha
  apply sum_nonneg; intro b hb
  simp only [mem_range] at ha hb
  split_ifs
  · exact (mul_pos (hx a (by omega)) (hx b (by omega))).le
  · exact le_rfl

lemma autoconv_pos (m : ℕ) (x : ℕ → ℝ) (hx : ∀ j ≤ m, 0 < x j) (i : ℕ) (hi : i ≤ 2 * m) :
    0 < autoconv m x i := by
  unfold autoconv
  set a := min i m
  have ha : a ∈ range (m + 1) := by simp only [mem_range]; omega
  have hb : i - a ∈ range (m + 1) := by simp only [mem_range]; omega
  apply lt_of_lt_of_le _ (single_le_sum (f := fun a => ∑ b ∈ range (m + 1),
    if a + b = i then x a * x b else 0) (fun a ha => ?_) ha)
  · apply lt_of_lt_of_le _ (single_le_sum (f := fun b =>
      if a + b = i then x a * x b else 0) (fun b hb => ?_) hb)
    · rw [if_pos (by omega)]
      exact mul_pos (hx a (by omega)) (hx _ (by omega))
    · simp only [mem_range] at hb
      split_ifs
      · exact (mul_pos (hx a (by omega)) (hx b (by omega))).le
      · exact le_rfl
  · simp only [mem_range] at ha
    apply sum_nonneg; intro b hb
    simp only [mem_range] at hb
    split_ifs
    · exact (mul_pos (hx a (by omega)) (hx b (by omega))).le
    · exact le_rfl

end OMA.P_arxiv_2111_14430

open OMA.S_arxiv_2111_14430 OMA.P_arxiv_2111_14430 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14430.main := by
  intro m x y
  refine ⟨autoconv_total m x, ?_⟩
  intro hx hy
  have hsum : ∀ j, update m y x j = x j * (1 / Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) *
      ∑ l ∈ range (m + 1), x l * y (l + j) / autoconv m x (l + j) := fun j => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [hsum]
    apply mul_nonneg (mul_nonneg (hx j hj).le (by positivity))
    apply sum_nonneg; intro l hl
    simp only [mem_range] at hl
    exact div_nonneg (mul_nonneg (hx l (by omega)).le (hy _ (by omega)))
      (autoconv_nonneg m x hx _)
  · set Y := ∑ i ∈ range (2 * m + 1), y i
    have e1 : ∑ j ∈ range (m + 1), update m y x j =
        (1 / Real.sqrt Y) * ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
          (x j * x l) * (y (l + j) / autoconv m x (l + j)) := by
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      rw [hsum, mul_sum, mul_sum]
      apply sum_congr rfl; intro l _
      ring
    rw [e1, reindex m (fun j l => x j * x l) (fun i => y i / autoconv m x i)]
    have e2 : ∑ i ∈ range (2 * m + 1), y i / autoconv m x i *
        ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), (if j + l = i then x j * x l else 0) = Y := by
      apply sum_congr rfl; intro i hi
      simp only [mem_range] at hi
      have hA := autoconv_pos m x hx i (by omega)
      have hS : (∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
          (if j + l = i then x j * x l else 0)) = autoconv m x i := rfl
      rw [hS, div_mul_cancel₀ _ hA.ne']
    rw [e2, one_div, ← div_eq_inv_mul, Real.div_sqrt]
  · intro hyA j hj
    rw [hsum]
    have e : ∀ l ∈ range (m + 1), x l * y (l + j) / autoconv m x (l + j) = x l := by
      intro l hl
      simp only [mem_range] at hl
      rw [hyA (l + j) (by omega), mul_div_assoc, div_self (autoconv_pos m x hx _ (by omega)).ne',
        mul_one]
    rw [sum_congr rfl e]
    have hY : ∑ i ∈ range (2 * m + 1), y i = (∑ l ∈ range (m + 1), x l) ^ 2 := by
      rw [← autoconv_total m x]
      apply sum_congr rfl; intro i hi
      simp only [mem_range] at hi
      exact hyA i (by omega)
    have hpos : 0 < ∑ l ∈ range (m + 1), x l :=
      sum_pos (fun l hl => hx l (by simp only [mem_range] at hl; omega)) ⟨0, by simp⟩
    rw [hY, Real.sqrt_sq hpos.le]
    field_simp
