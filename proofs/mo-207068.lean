import OMAStatements.S_mo_207068

-- Credit: @faddat

open MeasureTheory in
theorem OMA.aux_L4 (φ : ℝ → ℝ) (hφ : Continuous φ) (c : ℝ) (hc : 0 < c)
    (h : eLpNorm φ (ENNReal.ofReal 4) volume = ENNReal.ofReal c) :
    Integrable (fun x => φ x ^ 4) ∧ ∫ x, φ x ^ 4 = c ^ 4 := by
  have h0 : ENNReal.ofReal 4 ≠ 0 := by simp
  have ht : ENNReal.ofReal 4 ≠ ⊤ := ENNReal.ofReal_ne_top
  have htr : (ENNReal.ofReal 4).toReal = 4 := by simp
  have hmem : MemLp φ (ENNReal.ofReal 4) volume :=
    ⟨hφ.aestronglyMeasurable, by rw [h]; exact ENNReal.ofReal_lt_top⟩
  have hint := hmem.integrable_norm_rpow h0 ht
  have e : ∀ x, ‖φ x‖ ^ (ENNReal.ofReal 4).toReal = φ x ^ 4 := by
    intro x
    rw [htr, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      ← abs_pow]
    exact abs_of_nonneg (by positivity)
  simp only [e] at hint
  refine ⟨hint, ?_⟩
  have h2 := hmem.eLpNorm_eq_integral_rpow_norm h0 ht
  simp only [e] at h2
  rw [h, htr] at h2
  have hnn : 0 ≤ ∫ x, φ x ^ 4 := integral_nonneg (fun x => by positivity)
  have h3 : c = (∫ x, φ x ^ 4) ^ (4 : ℝ)⁻¹ := by
    have := congrArg ENNReal.toReal h2
    rwa [ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (by positivity)] at this
  rw [h3, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207068.main) := by
  intro H
  obtain ⟨f, hf, hn⟩ := H 4 (fun n => if n = 1 then 2 else 1) (by norm_num) (by norm_num)
    (fun n => by split_ifs <;> norm_num)
  have hcont : ∀ n : ℕ, Continuous (iteratedDeriv n f) := fun n =>
    hf.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  have hder : ∀ (n : ℕ) (x : ℝ),
      HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
    intro n x
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)) x).hasDerivAt
  set g := iteratedDeriv 1 f with hg
  set h := iteratedDeriv 2 f with hh
  have hf0 : iteratedDeriv 0 f = f := iteratedDeriv_zero
  obtain ⟨If, Vf⟩ := OMA.aux_L4 f (hf0 ▸ hcont 0) 1 one_pos
    (by have h0 := hn 0; rw [hf0] at h0; rw [h0]; simp)
  obtain ⟨Ig, Vg⟩ := OMA.aux_L4 g (hcont 1) 2 two_pos (by rw [hg, hn 1]; simp)
  obtain ⟨Ih, Vh⟩ := OMA.aux_L4 h (hcont 2) 1 one_pos (by rw [hh, hn 2]; simp)
  have cf : Continuous f := hf0 ▸ hcont 0
  have cg : Continuous g := hcont 1
  have ch : Continuous h := hcont 2
  have dF : ∀ x, HasDerivAt f (g x) x := by
    intro x
    have := hder 0 x
    rwa [hf0] at this
  have dG : ∀ x, HasDerivAt (fun y => g y ^ 3) (3 * g x ^ 2 * h x) x := by
    intro x
    exact (hder 1 x).pow 3
  -- integrability of the three products
  have Ibound : Integrable (fun x => 3 * (g x ^ 4 / 8 + f x ^ 4 + h x ^ 4)) :=
    (((Ig.div_const 8).add If).add Ih).const_mul 3
  have I1 : Integrable ((fun y => g y ^ 3) * g) := by
    have : ((fun y => g y ^ 3) * g) = fun x => g x ^ 4 := by
      funext x
      simp only [Pi.mul_apply]
      ring
    rw [this]
    exact Ig
  have I2 : Integrable ((fun x => 3 * g x ^ 2 * h x) * f) := by
    refine Ibound.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (g x ^ 2 + 4 * (h x * f x)), sq_nonneg (h x ^ 2 - f x ^ 2)]
    · nlinarith [sq_nonneg (g x ^ 2 - 4 * (h x * f x)), sq_nonneg (h x ^ 2 - f x ^ 2)]
  have I3 : Integrable ((fun y => g y ^ 3) * f) := by
    refine (Ig.add If).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, Pi.add_apply]
    rw [abs_mul, abs_pow]
    have e1 : g x ^ 4 = |g x| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
    have e2 : f x ^ 4 = |f x| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
    rw [e1, e2]
    have a1 := abs_nonneg (g x)
    have a2 := abs_nonneg (f x)
    rcases le_total |f x| |g x| with hle | hle
    · nlinarith [mul_le_mul_of_nonneg_left hle (pow_nonneg a1 3), pow_nonneg a2 4]
    · have : |g x| ^ 3 ≤ |f x| ^ 3 := pow_le_pow_left₀ a1 hle 3
      nlinarith [mul_le_mul_of_nonneg_right this a2, pow_nonneg a1 4]
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => dG x) (fun x _ => dF x) I1 I2 I3
  have lhs : ∫ x, g x ^ 3 * g x = 16 := by
    have : (fun x => g x ^ 3 * g x) = fun x => g x ^ 4 := by
      funext x
      ring
    rw [this, Vg]
    norm_num
  have rhs : -∫ x, 3 * g x ^ 2 * h x * f x ≤ 12 := by
    rw [← integral_neg]
    have hb : ∫ x, 3 * (g x ^ 4 / 8 + f x ^ 4 + h x ^ 4) = 12 := by
      have e1 : ∫ x, (g x ^ 4 / 8 + f x ^ 4) + h x ^ 4 =
          (∫ x, g x ^ 4 / 8 + f x ^ 4) + ∫ x, h x ^ 4 :=
        integral_add ((Ig.div_const 8).add If) Ih
      have e2 : ∫ x, g x ^ 4 / 8 + f x ^ 4 = (∫ x, g x ^ 4 / 8) + ∫ x, f x ^ 4 :=
        integral_add (Ig.div_const 8) If
      have e3 : ∫ x, g x ^ 4 / 8 = (∫ x, g x ^ 4) / 8 := integral_div 8 _
      rw [integral_const_mul, e1, e2, e3, Vf, Vg, Vh]
      norm_num
    rw [← hb]
    refine integral_mono I2.neg Ibound fun x => ?_
    change -(3 * g x ^ 2 * h x * f x) ≤ 3 * (g x ^ 4 / 8 + f x ^ 4 + h x ^ 4)
    nlinarith [sq_nonneg (g x ^ 2 + 4 * (h x * f x)), sq_nonneg (h x ^ 2 - f x ^ 2)]
  rw [lhs] at ibp
  linarith
