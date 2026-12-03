import OMAStatements.S_mo_282661
import Mathlib

namespace OMA.P_mo_282661
open MeasureTheory

noncomputable def Y (x t : ℝ) : ℝ :=
  x * Real.exp t / Real.sqrt (1 + x ^ 2 * (Real.exp t * Real.exp t - 1))

theorem D_pos (x t : ℝ) (ht : 0 ≤ t) : 0 < 1 + x ^ 2 * (Real.exp t * Real.exp t - 1) := by
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have : 0 ≤ Real.exp t * Real.exp t - 1 := by nlinarith
  have : 0 ≤ x ^ 2 * (Real.exp t * Real.exp t - 1) := mul_nonneg (sq_nonneg x) this
  linarith

theorem Y_zero (x : ℝ) : Y x 0 = x := by
  simp [Y]

theorem Y_deriv (x t : ℝ) (ht : 0 ≤ t) : HasDerivAt (Y x) (Y x t - (Y x t) ^ 3) t := by
  have hDp := D_pos x t ht
  have hD : HasDerivAt (fun t => 1 + x ^ 2 * (Real.exp t * Real.exp t - 1))
      (x ^ 2 * (Real.exp t * Real.exp t + Real.exp t * Real.exp t)) t :=
    ((((Real.hasDerivAt_exp t).mul (Real.hasDerivAt_exp t)).sub_const 1).const_mul (x ^ 2)).const_add 1
  have hS := hD.sqrt (ne_of_gt hDp)
  have hN : HasDerivAt (fun t => x * Real.exp t) (x * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul x
  have hs : 0 < Real.sqrt (1 + x ^ 2 * (Real.exp t * Real.exp t - 1)) := Real.sqrt_pos.mpr hDp
  have hy := hN.div hS (ne_of_gt hs)
  unfold Y
  refine hy.congr_deriv ?_
  generalize Real.sqrt (1 + x ^ 2 * (Real.exp t * Real.exp t - 1)) = s at hs ⊢
  field_simp
  ring

theorem Y_cont : Continuous (fun x => Y x 1) := by
  unfold Y
  refine Continuous.div (by fun_prop) (by fun_prop) (fun x => ?_)
  exact ne_of_gt (Real.sqrt_pos.mpr (D_pos x 1 (by norm_num)))

theorem Y_neg_one : Y (-1) 1 = -1 := by
  unfold Y
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have : (1 + (-1:ℝ) ^ 2 * (Real.exp 1 * Real.exp 1 - 1)) = Real.exp 1 ^ 2 := by ring
  rw [this, Real.sqrt_sq he.le]; field_simp

theorem Y_one : Y 1 1 = 1 := by
  unfold Y
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have : (1 + (1:ℝ) ^ 2 * (Real.exp 1 * Real.exp 1 - 1)) = Real.exp 1 ^ 2 := by ring
  rw [this, Real.sqrt_sq he.le]; field_simp

theorem e_gt : 1 < Real.exp 1 := by
  have := Real.add_one_lt_exp (x := 1) (by norm_num); linarith

theorem Y_half : Y (-1/2) 1 < -1/2 := by
  unfold Y
  have he := e_gt
  have hD := D_pos (-1/2) 1 (by norm_num)
  have hs : 0 < Real.sqrt (1 + (-1/2:ℝ) ^ 2 * (Real.exp 1 * Real.exp 1 - 1)) := Real.sqrt_pos.mpr hD
  have hlt : Real.sqrt (1 + (-1/2:ℝ) ^ 2 * (Real.exp 1 * Real.exp 1 - 1)) < Real.exp 1 := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  rw [div_lt_iff₀ hs]; nlinarith

theorem Y_two : Y 2 1 < 2 := by
  unfold Y
  have he := e_gt
  have hD := D_pos 2 1 (by norm_num)
  have hs : 0 < Real.sqrt (1 + (2:ℝ) ^ 2 * (Real.exp 1 * Real.exp 1 - 1)) := Real.sqrt_pos.mpr hD
  have hlt : Real.exp 1 < Real.sqrt (1 + (2:ℝ) ^ 2 * (Real.exp 1 * Real.exp 1 - 1)) := by
    rw [Real.lt_sqrt (by linarith)]; nlinarith
  rw [div_lt_iff₀ hs]; nlinarith

theorem fixed (c lo hi : ℝ) (hlh : lo ≤ hi) (h1 : 0 ≤ Y lo 1 + c - lo) (h2 : Y hi 1 + c - hi ≤ 0) :
    ∃ a ∈ Set.Icc lo hi, Y a 1 + c = a := by
  have hc : ContinuousOn (fun x => Y x 1 + c - x) (Set.Icc lo hi) :=
    ((Y_cont.add continuous_const).sub continuous_id).continuousOn
  obtain ⟨a, ha, hae⟩ := intermediate_value_Icc' hlh hc ⟨h2, h1⟩
  exact ⟨a, ha, by simp only at hae; linarith⟩

theorem inv_dirac (c a : ℝ) (h : Y a 1 + c = a) :
    (Measure.dirac a).map (fun x => Y x 1 + c) = Measure.dirac a := by
  have hm : Measurable (fun x => Y x 1 + c) := by exact (Y_cont.add continuous_const).measurable
  rw [Measure.map_dirac' hm, h]

end OMA.P_mo_282661

open MeasureTheory OMA.P_mo_282661 in
theorem OMA.solution : type_of% @OMA.S_mo_282661.main := by
  refine ⟨Y, Y_zero, fun x t ht => Y_deriv x t ht, ?_⟩
  intro ε hε
  have g1 := Y_half
  have g2 := Y_two
  obtain ⟨c, hc⟩ : ∃ c, c = min (ε / 2) (min (-1/2 - Y (-1/2) 1) (2 - Y 2 1) / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]; apply lt_min (by linarith); apply div_pos _ (by norm_num); apply lt_min <;> linarith
  have hc1 : c ≤ ε / 2 := by rw [hc]; exact min_le_left _ _
  have hc2 : c ≤ min (-1/2 - Y (-1/2) 1) (2 - Y 2 1) / 2 := by rw [hc]; exact min_le_right _ _
  have hm1 := min_le_left (-1/2 - Y (-1/2) 1) (2 - Y 2 1)
  have hm2 := min_le_right (-1/2 - Y (-1/2) 1) (2 - Y 2 1)
  obtain ⟨a, ha, hfa⟩ := fixed c (-1) (-1/2) (by norm_num) (by rw [Y_neg_one]; linarith) (by linarith)
  obtain ⟨b, hb, hfb⟩ := fixed c 1 2 (by norm_num) (by rw [Y_one]; linarith) (by linarith)
  have hab : a ≠ b := by
    intro h; rw [h] at ha; linarith [ha.2, hb.1]
  refine ⟨c, hc0, by linarith, Measure.dirac a, Measure.dirac b, inferInstance, inferInstance, ?_,
    inv_dirac c a hfa, inv_dirac c b hfb⟩
  intro h
  have := congrArg (fun m : Measure ℝ => m {a}) h
  simp [Measure.dirac_apply', hab] at this
