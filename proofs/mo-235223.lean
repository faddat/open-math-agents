import OMAStatements.S_mo_235223
import Mathlib

open MeasureTheory

private lemma sub_pi (n d : ℕ) :
    Set.pi Set.univ (fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ⊆
      OMA.S_mo_235223.config n d := by
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies, mem_ball_zero_iff] at hx
  refine ⟨fun i => (hx i).trans (by norm_num), fun i j => ?_⟩
  calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
    _ < 1 / 2 + 1 / 2 := add_lt_add (hx i) (hx j)
    _ = 1 := by norm_num

private lemma vol_pi (n d : ℕ) :
    volume (Set.pi Set.univ (fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n := by
  rw [volume_pi_pi]
  simp

private lemma vol_half (d : ℕ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
      (1 / 2 : ENNReal) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  cases d with
  | zero =>
    have : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) (1 / 2) = Metric.ball 0 1 := by
      ext x
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      simp
    rw [this]; simp
  | succ d =>
  rw [Measure.addHaar_ball _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow (by norm_num)]
  congr 2
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  have h1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n ≤
      volume (OMA.S_mo_235223.config n d) := by
    rw [← vol_pi]
    exact measure_mono (sub_pi n d)
  refine ⟨h1, ?_⟩
  refine le_trans (le_of_eq ?_) h1
  rw [vol_half, mul_pow, ← pow_mul, mul_comm d n]
