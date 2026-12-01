import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2
import Mathlib

open ZetaZeros Filter Asymptotics

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1 := by
  intro M _ χ h
  refine ⟨fun T => if N (DirichletCharacter.LFunction χ) T (2 * T) = 0 then 0 else
      max (1 - (Ns (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
        (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) 0, ?_, ?_⟩
  · show _ =o[atTop] (fun _ => (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨T0, hT0⟩ := h (k + 1) (by omega)
    refine ⟨T0, fun T hT => ?_⟩
    have hb := hT0 T hT
    simp only [Nat.add_sub_cancel] at hb
    rw [Real.dist_eq, sub_zero]
    split_ifs with h0
    · simpa using hε
    · have hNpos : (0 : ℝ) < (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      have hbR : (k : ℝ) * (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) ≤
          ((k : ℝ) + 1) * (Ns (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
        exact_mod_cast hb
      rw [abs_of_nonneg (le_max_right _ _)]
      apply max_lt _ hε
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have key : (k : ℝ) / ((k : ℝ) + 1) ≤ (Ns (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
          (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
        rw [div_le_div_iff₀ hk1 hNpos]
        linarith
      have e : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
        field_simp
        ring
      linarith
  · intro T hT
    dsimp only
    split_ifs with h0
    · simp [h0]
    · have hNpos : (0 : ℝ) < (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      rcases le_total (1 - (Ns (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
          (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) 0 with hc | hc
      · rw [max_eq_right hc, sub_zero, one_mul]
        rw [sub_nonpos, le_div_iff₀ hNpos, one_mul] at hc
        exact hc
      · rw [max_eq_left hc, sub_sub_cancel, div_mul_cancel₀ _ hNpos.ne']
