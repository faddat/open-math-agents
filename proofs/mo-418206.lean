import OMAStatements.S_mo_418206
import Mathlib

namespace OMA418206
open Filter Topology

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

noncomputable def e (n : ℕ) : L2 := lp.single 2 n (1 : ℝ)

lemma inner_e (y : L2) (n : ℕ) : inner ℝ (e n) y = y n := by
  rw [e, lp.inner_single_left]; simp

lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]; simp

lemma inner_ee (m n : ℕ) (h : m ≠ n) : inner ℝ (e m) (e n) = 0 := by
  rw [inner_e, e, lp.single_apply]; simp [h.symm]

lemma tend_coord (y : L2) : Tendsto (fun n => y n) atTop (𝓝 0) := by
  have hs := (lp.memℓp y).summable (p := 2) (by norm_num)
  have h1 := hs.tendsto_atTop_zero
  have h2 : Tendsto (fun n => (‖y n‖ ^ (2 : ENNReal).toReal) ^ (1/2 : ℝ)) atTop (𝓝 0) := by
    have := h1.rpow_const (p := (1/2 : ℝ)) (Or.inr (by norm_num))
    simpa using this
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h2.congr (fun n => ?_)
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_mul (norm_nonneg _)]
  norm_num

lemma weak_e (φ : L2 →L[ℝ] ℝ) : Tendsto (fun n => φ (e (n+1))) atTop (𝓝 0) := by
  set y := (InnerProductSpace.toDual ℝ L2).symm φ
  have : ∀ n, φ (e (n+1)) = y (n+1) := by
    intro n
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm, inner_e]
  simp only [this]
  exact (tend_coord y).comp (tendsto_add_atTop_nat 1)

end OMA418206

open OMA418206 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206.main) := by
  rintro ⟨b, a, hb0, hb1, ha1, H⟩
  have hcl : closure (convexHull ℝ (Metric.closedBall (0 : L2) 1)) = Metric.closedBall 0 1 := by
    rw [(convex_closedBall (0 : L2) 1).convexHull_eq, Metric.isClosed_closedBall.closure_eq]
  have HH := H L2 (Metric.closedBall 0 1) subset_rfl hcl (3/5) (1/5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have L : OMA.S_mo_418206.NetCondition (Metric.closedBall (0 : L2) 1) (3/5) (1/5) := by
    intro I _ _ _ u x hu hconv hdist
    have hc := hconv (innerSL ℝ x)
    simp only [innerSL_apply_apply] at hc
    have key : ∀ i, (3/5 : ℝ) ^ 2 ≤ 1 - 2 * inner ℝ x (u i) + ‖x‖ ^ 2 := by
      intro i
      have h1 := hdist i
      have h2 : ‖u i‖ ≤ 1 := by simpa using hu i
      have h3 := norm_sub_sq_real (u i) x
      rw [real_inner_comm] at h3
      have h4 : (3/5 : ℝ) ^ 2 ≤ ‖u i - x‖ ^ 2 := by
        exact pow_le_pow_left₀ (by norm_num) h1 2
      have h5 : ‖u i‖ ^ 2 ≤ 1 := by
        have := norm_nonneg (u i); nlinarith
      linarith
    have ht : Tendsto (fun i => 1 - 2 * inner ℝ x (u i) + ‖x‖ ^ 2) atTop
        (𝓝 (1 - 2 * inner ℝ x x + ‖x‖ ^ 2)) := by
      exact ((hc.const_mul 2).const_sub 1).add_const _
    have hle := ge_of_tendsto ht (Eventually.of_forall key)
    rw [real_inner_self_eq_norm_sq] at hle
    have hx0 := norm_nonneg x
    nlinarith
  have R := HH.mp L
  have hx := R ℕ (fun n => (4/5 : ℝ) • e 0 + (3 * b / 5) • e (n+1)) ((4/5 : ℝ) • e 0) ?_ ?_ ?_
  · rw [norm_smul, norm_e] at hx
    norm_num at hx
    linarith
  · intro n
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h0 : inner ℝ ((4/5 : ℝ) • e 0) ((3 * b / 5) • e (n+1)) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, inner_ee 0 (n+1) (by omega)]; ring
    have hsq := norm_add_sq_real ((4/5 : ℝ) • e 0) ((3 * b / 5) • e (n+1))
    rw [h0, norm_smul, norm_smul, norm_e, norm_e] at hsq
    have hb' : |3 * b / 5| = 3 * b / 5 := abs_of_pos (by positivity)
    simp only [Real.norm_eq_abs, hb'] at hsq
    norm_num at hsq
    have hn := norm_nonneg ((4/5 : ℝ) • e 0 + (3 * b / 5) • e (n+1))
    nlinarith
  · intro φ
    have := (weak_e φ).const_mul (3 * b / 5)
    simp only [map_add, map_smul, smul_eq_mul]
    simpa using this.const_add (φ ((4/5 : ℝ) • e 0))
  · intro n
    simp only [add_sub_cancel_left, norm_smul, norm_e, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith
