import OMAStatements.S_arxiv_2112_07619
import Mathlib

open Polynomial

namespace ARX211207619

theorem part1 : OMA.S_arxiv_2112_07619.A.charpoly = X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X + 1 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.charmatrix_apply,
    OMA.S_arxiv_2112_07619.A, Matrix.submatrix, Fin.succAbove]
  ring

theorem part23 :
    let s := Real.sqrt 5
    let φ := (1 + s) / 2
    let r := Real.sqrt φ
    let lam := φ + r
    (lam ^ 4 - 2 * lam ^ 3 - 2 * lam ^ 2 - 2 * lam + 1 = 0 ∧
    ∀ z : ℂ, z ^ 4 - 2 * z ^ 3 - 2 * z ^ 2 - 2 * z + 1 = 0 → ‖z‖ ≤ lam) := by
  intro s φ r lam
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 5
  have hs : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by nlinarith
  have hφ0 : 0 ≤ φ := by positivity
  have hr0 : 0 ≤ r := Real.sqrt_nonneg φ
  have hr : r ^ 2 = φ := Real.sq_sqrt hφ0
  have hφ1 : 1 ≤ φ := by simp only [φ]; linarith
  have hl1 : 1 ≤ lam := by simp only [lam]; linarith
  refine ⟨?_, ?_⟩
  · simp only [lam]
    simp only [φ] at hr ⊢
    linear_combination (-((( (1 + s) / 2 + r) ^ 2 - (1 - s) * ((1 + s) / 2 + r) + 1) / 4)
      + ((1 + s) / 2 + r) ^ 2) * hs + (( (1 + s) / 2 + r) ^ 2 - (1 - s) * ((1 + s) / 2 + r) + 1) * hr
  · intro z hz
    have hsC : (s : ℂ) ^ 2 = 5 := by rw [← Complex.ofReal_pow, hs]; norm_num
    have hrC : (r : ℂ) ^ 2 = (1 + s) / 2 := by
      rw [← Complex.ofReal_pow, hr]; simp only [φ]; push_cast; ring
    have key : (z - ((1 + s) / 2 + r)) * (z - ((1 + s) / 2 - r)) * (z ^ 2 - (1 - s) * z + 1) = 0 := by
      linear_combination hz + (-z ^ 2 + (z ^ 2 - (1 - s) * z + 1) / 4) * hsC
        - (z ^ 2 - (1 - s) * z + 1) * hrC
    rcases mul_eq_zero.mp key with h | h
    · rcases mul_eq_zero.mp h with h | h
      · have : z = ((lam : ℝ) : ℂ) := by
          rw [sub_eq_zero] at h; rw [h]; simp only [lam, φ]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      · have : z = ((φ - r : ℝ) : ℂ) := by
          rw [sub_eq_zero] at h; rw [h]; simp only [φ]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
        simp only [lam]
        constructor <;> linarith
    · have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp [pow_two] at hre him
      have hn : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : z.re * z.re + z.im * z.im = 1 := by
        have hy : z.im * (2 * z.re - (1 - s)) = 0 := by linarith
        rcases mul_eq_zero.mp hy with hy | hy
        · rw [hy] at hre
          nlinarith [sq_nonneg (z.re - (1 - s) / 2)]
        · nlinarith
      by_contra hc
      push_neg at hc
      nlinarith [norm_nonneg z]

end ARX211207619

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_07619.main := by
  refine ⟨ARX211207619.part1, ?_⟩
  exact ARX211207619.part23
