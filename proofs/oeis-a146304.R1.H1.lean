import OMAReductions.R_oeis_a146304_R1

open Filter Asymptotics in
theorem OMA.solution : OMA.R_oeis_a146304_R1.H1 := by
  unfold OMA.R_oeis_a146304_R1.H1
  rintro ⟨C, N, h⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact_mod_cast h n hn
