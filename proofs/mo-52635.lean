import OMAStatements.S_mo_52635
import Mathlib

open scoped BigOperators

theorem OMA_mo_52635_ident {m : ℕ} (w : Fin m → ℝ) (Y : Fin m → EuclideanSpace ℝ (Fin m))
    (hY : (∑ i, w i • Y i) = 0) :
    2 * (∑ i, w i) * (∑ i, w i * ‖Y i‖ ^ 2) =
      ∑ i, ∑ k, w i * w k * ‖Y i - Y k‖ ^ 2 := by
  have h0 : ∑ i, ∑ k, w i * w k * inner ℝ (Y i) (Y k) = 0 := by
    have : inner ℝ (∑ i, w i • Y i) (∑ k, w k • Y k) =
        ∑ i, ∑ k, w i * w k * inner ℝ (Y i) (Y k) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [← this, hY, inner_zero_left]
  have expand : ∀ i k, w i * w k * ‖Y i - Y k‖ ^ 2 =
      w k * (w i * ‖Y i‖ ^ 2) + w i * (w k * ‖Y k‖ ^ 2) -
        2 * (w i * w k * inner ℝ (Y i) (Y k)) := by
    intro i k
    rw [norm_sub_sq_real]
    ring
  simp_rw [expand]
  rw [Finset.sum_comm (f := fun i k => w k * (w i * ‖Y i‖ ^ 2) + w i * (w k * ‖Y k‖ ^ 2) -
        2 * (w i * w k * inner ℝ (Y i) (Y k)))] 
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm] at h0
  rw [h0]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_52635.main := by
  intro n w d hw hd s c e X feasible V
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hs : ∀ j : Fin n, s j.succ = s j.castSucc + d j := fun j => Fin.partialSum_succ d j
  have path : ∀ Y : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)),
      (∀ j : Fin n, ‖Y j.succ - Y j.castSucc‖ ≤ d j) →
      ∀ i k : Fin (n + 1), i ≤ k → ‖Y k - Y i‖ ≤ s k - s i := by
    intro Y hY i k
    induction k using Fin.induction with
    | zero =>
      intro h
      have : i = 0 := le_antisymm h (Fin.zero_le _)
      subst this
      simp
    | succ j ih =>
      intro h
      rcases eq_or_lt_of_le h with h | h
      · subst h; simp
      · have hi : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr h
        calc ‖Y j.succ - Y i‖ ≤ ‖Y j.succ - Y j.castSucc‖ + ‖Y j.castSucc - Y i‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ d j + (s j.castSucc - s i) := add_le_add (hY j) (ih hi)
          _ = s j.succ - s i := by rw [hs]; ring
  have he : ‖e‖ = 1 := by simp [e]
  have hXd : ∀ i k, X i - X k = (s i - s k) • e := by
    intro i k; simp only [X]; rw [← sub_smul]; congr 1; ring
  have hXn : ∀ i k, ‖X i - X k‖ = |s i - s k| := by
    intro i k; rw [hXd, norm_smul, he, mul_one, Real.norm_eq_abs]
  have hfeasX : feasible X := by
    refine ⟨fun j => ?_, ?_⟩
    · rw [hXn, hs]
      simp [abs_of_nonneg (hd j)]
    · simp only [X, smul_smul]
      rw [← Finset.sum_smul]
      have : ∑ i, w i * (s i - c) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c]
        field_simp
        ring
      rw [this, zero_smul]
  have hVX : V X = ∑ i, w i * (s i - c) ^ 2 := by
    simp only [V, X, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  refine ⟨hfeasX, hVX, fun Y hY => ?_⟩
  have hY2 : ∀ i k, w i * w k * ‖Y i - Y k‖ ^ 2 ≤ w i * w k * ‖X i - X k‖ ^ 2 := by
    intro i k
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i).le (hw k).le)
    rw [hXn, sq_abs]
    rcases le_total i k with h | h
    · have := path Y hY.1 i k h
      rw [norm_sub_rev]
      nlinarith [norm_nonneg (Y k - Y i)]
    · have := path Y hY.1 k i h
      nlinarith [norm_nonneg (Y i - Y k)]
  have e1 := OMA_mo_52635_ident w Y hY.2
  have e2 := OMA_mo_52635_ident w X hfeasX.2
  have hsum : ∑ i, ∑ k, w i * w k * ‖Y i - Y k‖ ^ 2 ≤ ∑ i, ∑ k, w i * w k * ‖X i - X k‖ ^ 2 :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hY2 i k))
  have : 2 * (∑ i, w i) * V Y ≤ 2 * (∑ i, w i) * V X := by
    simp only [V]; rw [e1, e2]; exact hsum
  exact le_of_mul_le_mul_left this (by positivity)
