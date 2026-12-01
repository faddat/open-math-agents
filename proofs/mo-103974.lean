import OMAStatements.S_mo_103974

theorem OMA.solution : type_of% @OMA.S_mo_103974.main := by
  intro a b c k hk hbc x hx
  by_contra hre
  push_neg at hre
  have e1 : ‖Complex.exp (-x)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_one_iff.2 (by linarith)
  have e2 : ‖Complex.exp (-((k : ℂ) * x))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hw : x + a = -(b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))) := by
    linear_combination hx
  have hre2 := congrArg Complex.re hw
  simp only [Complex.add_re, Complex.neg_re] at hre2
  have hle := Complex.abs_re_le_norm (b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x)))
  have hn : ‖b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))‖ ≤ ‖b‖ + ‖c‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) e1
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) e2
  have := neg_abs_le (b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))).re
  simp only [Complex.add_re] at this hle
  linarith
