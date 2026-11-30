import OMAStatements.S_mo_292048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292048.main := by
  intro a ε ha hε x y T hT hx hy hper
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  set d : ℝ := (ε - 4 * a ^ 2) / 2 with hd
  let G : ℝ → ℝ := fun t => Real.exp (-2 / ε * y t) * (y t - x t ^ 2 + 2 * a * x t + d)
  let g : ℝ → ℝ := fun t => 4 * Real.exp (-2 / ε * y t) * (x t - a) ^ 2
  have hgc : Continuous g := by fun_prop
  have hG : ∀ t, HasDerivAt G (a * g t) t := by
    intro t
    have h1 := ((hy t).const_mul (-2 / ε)).exp
    have h2 := ((((hy t).sub ((hx t).pow 2)).add ((hx t).const_mul (2 * a))).add_const d)
    refine HasDerivAt.congr_deriv (f := G) (h1.mul h2) ?_
    simp only [g, hd]
    norm_num
    field_simp
    ring
  have hxa : ∀ t, x t = a := by
    intro t0
    by_contra hne
    have hint : ∫ s in t0..t0 + T, a * g s = G (t0 + T) - G t0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s)
        ((continuous_const.mul hgc).intervalIntegrable _ _)
    have hper' : G (t0 + T) = G t0 := by
      simp only [G, (hper t0).1, (hper t0).2]
    rw [hper', sub_self, intervalIntegral.integral_const_mul] at hint
    have hzero : ∫ s in t0..t0 + T, g s = 0 := by
      rcases mul_eq_zero.1 hint with h | h
      · exact absurd h ha
      · exact h
    have hpos : 0 < ∫ s in t0..t0 + T, g s := by
      apply intervalIntegral.integral_pos (by linarith) hgc.continuousOn
      · intro s _; simp only [g]; positivity
      · refine ⟨t0, ⟨le_refl _, by linarith⟩, ?_⟩
        simp only [g]
        have : 0 < (x t0 - a) ^ 2 := by
          have : x t0 - a ≠ 0 := sub_ne_zero.2 hne
          positivity
        positivity
    linarith
  have hxfun : x = fun _ => a := funext hxa
  intro t
  refine ⟨hxa t, ?_⟩
  have h1 := hx t
  rw [hxfun] at h1
  have h2 := h1.unique (hasDerivAt_const t a)
  simp only at h2
  linarith
