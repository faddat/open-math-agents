import OMAStatements.S_mo_406914
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f hc hd him
  have ha : AnalyticOnNhd ℂ f (Metric.ball 0 1) := hd.analyticOnNhd Metric.isOpen_ball
  rcases ha.is_constant_or_isOpen (convex_ball (0:ℂ) 1).isPreconnected with ⟨w, hw⟩ | hopen
  · refine ⟨w, fun z hz => ?_⟩
    have := Set.EqOn.of_subset_closure (f := f) (g := fun _ => w) hw hc continuousOn_const
      Metric.ball_subset_closedBall (by rw [closure_ball (0:ℂ) one_ne_zero])
    exact this hz
  · exfalso
    have ho := hopen (Metric.ball 0 1) le_rfl Metric.isOpen_ball
    have hm : f 0 ∈ f '' Metric.ball 0 1 := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho _ hm
    have hmem : f 0 + ((ε/2 : ℝ) : ℂ) * Complex.I ∈ f '' Metric.ball 0 1 := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      simp [abs_of_pos hε] <;> linarith)
    obtain ⟨z, hz, hfz⟩ := hmem
    have h1 := him z (Metric.ball_subset_closedBall hz)
    have h0 := him 0 (Metric.mem_closedBall_self zero_le_one)
    rw [hfz] at h1
    simp at h1
    linarith
