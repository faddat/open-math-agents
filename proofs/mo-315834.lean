import OMAStatements.S_mo_315834
import Mathlib

namespace OMA.P315834

noncomputable def f (x : ℝ) : ℝ := 1 - Real.cos x + x ^ 2 / (1 + x ^ 2)
noncomputable def f1 (x : ℝ) : ℝ := Real.sin x + 2 * x / (1 + x ^ 2) ^ 2
noncomputable def f2 (x : ℝ) : ℝ := Real.cos x + (2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3

lemma hf (x : ℝ) : HasDerivAt f (f1 x) x := by
  have hp : (1 + x ^ 2) ≠ 0 := by positivity
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).add
    ((hasDerivAt_pow 2 x).div ((hasDerivAt_pow 2 x).const_add 1) hp)
  refine h.congr_deriv ?_
  simp only [f1]
  (try norm_num)
  (try field_simp)
  ring

lemma hf1 (x : ℝ) : HasDerivAt f1 (f2 x) x := by
  have hp : (1 + x ^ 2) ≠ 0 := by positivity
  have h := (Real.hasDerivAt_sin x).add (((hasDerivAt_id x).const_mul 2).div
    (((hasDerivAt_pow 2 x).const_add 1).pow 2) (pow_ne_zero 2 hp))
  refine h.congr_deriv ?_
  simp only [f2, id]
  (try norm_num)
  (try field_simp)
  ring

lemma deriv_f : deriv f = f1 := funext fun x => (hf x).deriv

lemma f_cont : Continuous f := by
  unfold f
  have : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x => by positivity
  fun_prop (disch := exact this _)

lemma f_pos (x : ℝ) (hx : x ≠ 0) : f 0 < f x := by
  have h0 : f 0 = 0 := by simp [f]
  rw [h0]
  unfold f
  have := Real.cos_le_one x
  have : 0 < x ^ 2 / (1 + x ^ 2) := by positivity
  linarith

lemma f_ge_two (x : ℝ) (hx : Real.cos x = -1) : 2 ≤ f x := by
  unfold f
  rw [hx]
  have : 0 ≤ x ^ 2 / (1 + x ^ 2) := by positivity
  linarith

lemma f_lt_one (x : ℝ) (hx : Real.cos x = 1) : f x < 1 := by
  unfold f
  rw [hx]
  have hp : 0 < 1 + x ^ 2 := by positivity
  have : x ^ 2 / (1 + x ^ 2) < 1 := by rw [div_lt_one hp]; linarith
  linarith

lemma local_min_in (a b m : ℝ) (hab : a ≤ b) (hm : m ∈ Set.Icc a b) (ha : 2 ≤ f a) (hb : 2 ≤ f b)
    (hmv : f m < 1) : ∃ c ∈ Set.Ioo a b, IsLocalMin f c := by
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
    f_cont.continuousOn
  have hcm : f c ≤ f m := hmin hm
  have hca : c ≠ a := by rintro rfl; linarith
  have hcb : c ≠ b := by rintro rfl; linarith
  have hc' : c ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hc.1 (Ne.symm hca), lt_of_le_of_ne hc.2 hcb⟩
  exact ⟨c, hc', hmin.isLocalMin (Icc_mem_nhds hc'.1 hc'.2)⟩

end OMA.P315834

open OMA.P315834 in
theorem OMA.solution : type_of% @OMA.S_mo_315834.main := by
  have hpi := Real.pi_pos
  refine ⟨f, fun x => (hf x).differentiableAt, ?_, ?_, f_pos, ?_, ?_, ?_⟩
  · rw [deriv_f]; exact fun x => (hf1 x).differentiableAt
  · intro hconv
    have h := hconv.2 (Set.mem_univ 0) (Set.mem_univ (4 * Real.pi))
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (4 * Real.pi) = 2 * Real.pi := by
      simp only [smul_eq_mul]; ring
    rw [e] at h
    simp only [smul_eq_mul, f] at h
    have c2 : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
    have c4 : Real.cos (4 * Real.pi) = 1 := by
      have := Real.cos_nat_mul_two_pi 2
      rw [show (4 : ℝ) * Real.pi = (2 : ℕ) * (2 * Real.pi) by push_cast; ring]
      exact this
    rw [c2, c4, Real.cos_zero] at h
    have p1 : 0 < 1 + (2 * Real.pi) ^ 2 := by positivity
    have p2 : 0 < 1 + (4 * Real.pi) ^ 2 := by positivity
    have key : (4 * Real.pi) ^ 2 / (1 + (4 * Real.pi) ^ 2) / 2 <
        (2 * Real.pi) ^ 2 / (1 + (2 * Real.pi) ^ 2) := by
      rw [div_div, div_lt_div_iff₀ (by positivity) p1]
      have h8 : 0 < 8 * Real.pi ^ 2 - 1 := by nlinarith [Real.pi_gt_three]
      nlinarith [mul_pos (mul_pos hpi hpi) h8]
    norm_num at h
    linarith
  · have cpi : Real.cos Real.pi = -1 := Real.cos_pi
    have c3 : Real.cos (3 * Real.pi) = -1 := by
      rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    have cm1 : Real.cos (-Real.pi) = -1 := by rw [Real.cos_neg, Real.cos_pi]
    have cm3 : Real.cos (-(3 * Real.pi)) = -1 := by rw [Real.cos_neg, c3]
    have c2 : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
    have cm2 : Real.cos (-(2 * Real.pi)) = 1 := by rw [Real.cos_neg, c2]
    obtain ⟨x, hx, hxm⟩ := local_min_in Real.pi (3 * Real.pi) (2 * Real.pi) (by linarith)
      ⟨by linarith, by linarith⟩ (f_ge_two _ cpi) (f_ge_two _ c3) (f_lt_one _ c2)
    obtain ⟨y, hy, hym⟩ := local_min_in (-(3 * Real.pi)) (-Real.pi) (-(2 * Real.pi)) (by linarith)
      ⟨by linarith, by linarith⟩ (f_ge_two _ cm3) (f_ge_two _ cm1) (f_lt_one _ cm2)
    refine ⟨x, y, ?_, ?_, ?_, hxm, hym⟩
    · intro h; rw [h] at hx; linarith [hx.1, hy.2]
    · intro h; rw [h] at hx; linarith [hx.1]
    · intro h; rw [h] at hy; linarith [hy.2]
  · refine ⟨2, fun x => ?_⟩
    rw [deriv_f]
    unfold f1
    have hs := Real.abs_sin_le_one x
    have hp : 0 < (1 + x ^ 2) ^ 2 := by positivity
    have h2 : |2 * x / (1 + x ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos hp, div_le_one hp, abs_mul, abs_two]
      have := abs_le.mpr (⟨by nlinarith [sq_nonneg (x + 1)], by nlinarith [sq_nonneg (x - 1)]⟩ :
        -(1 + x ^ 2) ≤ 2 * x ∧ 2 * x ≤ 1 + x ^ 2)
      have h3 : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
      rw [abs_mul, abs_two] at this
      linarith
    rw [Real.norm_eq_abs]
    calc |Real.sin x + 2 * x / (1 + x ^ 2) ^ 2| ≤ |Real.sin x| + |2 * x / (1 + x ^ 2) ^ 2| :=
          abs_add_le _ _
      _ ≤ 2 := by linarith
  · refine ⟨7, ?_⟩
    rw [deriv_f]
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hf1 x).differentiableAt)
    intro x
    rw [(hf1 x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    unfold f2
    have hc := Real.abs_cos_le_one x
    have hp : 0 < (1 + x ^ 2) ^ 3 := by positivity
    have h2 : |(2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3| ≤ 6 := by
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      have h3 : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
      have : |2 - 6 * x ^ 2| ≤ 6 * (1 + x ^ 2) :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
      linarith
    calc |Real.cos x + (2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3| ≤
          |Real.cos x| + |(2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3| := abs_add_le _ _
      _ ≤ ((7 : NNReal) : ℝ) := by push_cast; linarith
