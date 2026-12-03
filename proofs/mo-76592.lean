import OMAStatements.S_mo_76592
import Mathlib

theorem OMA.cos_ge_76592 (x : ℝ) : 1 - |x| ≤ Real.cos x := by
  rcases le_or_gt |x| 2 with h | h
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [abs_nonneg x]
  · have := Real.neg_one_le_cos x
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have h1 : (S.card : ℝ) - ∑ i ∈ S, |θ i| ≤ ∑ i ∈ S, Real.cos (θ i) := by
    rw [show (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => OMA.cos_ge_76592 (θ i)
  have h2 : ∑ i ∈ S, Real.cos (θ i) = (∑ i ∈ S, Complex.exp (Complex.I * θ i)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  rw [h2] at h1
  exact h1.trans (Complex.re_le_norm _)
