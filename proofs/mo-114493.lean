import OMAStatements.S_mo_114493
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro h
  have hf : OMA.S_mo_114493.BddHol (fun z : Fin 2 → ℂ => 1 - z 0) := by
    refine ⟨?_, 2, ?_⟩
    · exact ((differentiable_const _).sub (differentiable_apply 0)).differentiableOn
    · intro z hz
      rw [mem_ball_zero_iff] at hz
      have h0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
      calc ‖1 - z 0‖ ≤ ‖(1:ℂ)‖ + ‖z 0‖ := norm_sub_le _ _
        _ ≤ 2 := by simp; linarith
  obtain ⟨g, hg, hsum⟩ := h 2 le_rfl 1 (fun _ z => 1 - z 0) (fun _ => hf) (by
    intro z hz
    refine ⟨0, ?_⟩
    rw [mem_ball_zero_iff] at hz
    have h0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
    intro he
    have : z 0 = 1 := by beta_reduce at he; linear_combination -he
    rw [this] at h0; simp at h0; linarith)
  obtain ⟨M, hM⟩ := (hg 0).2
  set ε : ℝ := 1 / (2 * (|M| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (by positivity)]; linarith [abs_nonneg M]
  let z : Fin 2 → ℂ := fun _ => ((1 - ε : ℝ) : ℂ)
  have hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro i
    simp only [z, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_lt]; constructor <;> linarith
  have e1 := hsum z hz
  simp only [Fin.sum_univ_one, z] at e1
  have hgz : g 0 z = ((1 / ε : ℝ) : ℂ) := by
    have hne : ((ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hε0.ne'
    have e2 : ((ε : ℝ) : ℂ) * g 0 z = 1 := by
      have : (1 : ℂ) - ((1 - ε : ℝ) : ℂ) = ((ε : ℝ) : ℂ) := by push_cast; ring
      rw [this] at e1; exact e1
    push_cast
    rw [eq_div_iff hne]
    linear_combination e2
  have hb := hM z hz
  rw [hgz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hb
  have : 1 / ε = 2 * (|M| + 1) := by rw [hε]; field_simp
  rw [this] at hb
  linarith [le_abs_self M, abs_nonneg M]
