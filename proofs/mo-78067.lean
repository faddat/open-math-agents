import OMAStatements.S_mo_78067
import Mathlib

open MeasureTheory Filter Topology Real
open scoped ContDiff FourierTransform

theorem OMA.mo78067_fbound (f : ℝ → ℂ) (hf : Integrable f) (hd : Differentiable ℝ f)
    (hf1 : Integrable (deriv f)) (hd1 : Differentiable ℝ (deriv f))
    (hf2 : Integrable (deriv (deriv f))) (ξ : ℝ) :
    ‖𝓕 f ξ‖ ≤ ((∫ x, ‖f x‖) + ∫ x, ‖deriv (deriv f) x‖) * (1 + (2 * π * ξ) ^ 2)⁻¹ := by
  have h1 : ∀ g : ℝ → ℂ, ‖𝓕 g ξ‖ ≤ ∫ x, ‖g x‖ := by
    intro g
    rw [Real.fourier_real_eq]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    ext x
    simp [Circle.norm_smul]
  have e1 := fourier_deriv hf hd hf1
  have e2 := fourier_deriv hf1 hd1 hf2
  have key : 𝓕 (deriv (deriv f)) ξ = (2 * π * Complex.I * ξ) ^ 2 * 𝓕 f ξ := by
    rw [e2]
    simp only [e1, smul_eq_mul]
    ring
  have hI : ‖(2 * π * Complex.I * ξ : ℂ)‖ ^ 2 = (2 * π * ξ) ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pi_pos]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
    have h2n : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2n]; ring
  have hn : ‖𝓕 (deriv (deriv f)) ξ‖ = (2 * π * ξ) ^ 2 * ‖𝓕 f ξ‖ := by
    rw [key, norm_mul, norm_pow, hI]
  have hpos : (0 : ℝ) < 1 + (2 * π * ξ) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have a := h1 f
  have b := h1 (deriv (deriv f))
  rw [hn] at b
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_78067.main := by
  intro φ hφ hcs hts hφb
  have hc1 : ContDiff ℝ ∞ (deriv φ) := by simpa using hφ.iterate_deriv 1
  have hc2 : ContDiff ℝ ∞ (deriv (deriv φ)) := by simpa using hφ.iterate_deriv 2
  have hd0 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv φ) := hc1.differentiable (by simp)
  have hk0 : Continuous φ := hφ.continuous
  have hk1 : Continuous (deriv φ) := hc1.continuous
  have hk2 : Continuous (deriv (deriv φ)) := hc2.continuous
  obtain ⟨M0, hM0⟩ := hk0.bounded_above_of_compact_support hcs
  obtain ⟨M1, hM1⟩ := hk1.bounded_above_of_compact_support hcs.deriv
  obtain ⟨M2, hM2⟩ := hk2.bounded_above_of_compact_support hcs.deriv.deriv
  simp only [Real.norm_eq_abs] at hM0 hM1 hM2
  have hM0p : 0 ≤ M0 := (abs_nonneg _).trans (hM0 0)
  have hM1p : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM2p : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  have hz : ∀ y : ℝ, |y| ≤ 1 / 2 → φ y = 0 ∧ deriv φ y = 0 ∧ deriv (deriv φ) y = 0 := by
    intro y hy
    have hy' : y ∉ tsupport φ := fun h => by have := (hts h).1; linarith
    exact ⟨image_eq_zero_of_notMem_tsupport hy',
      image_eq_zero_of_notMem_tsupport (fun h => hy' (tsupport_deriv_subset h)),
      image_eq_zero_of_notMem_tsupport
        (fun h => hy' (tsupport_deriv_subset (tsupport_deriv_subset h)))⟩
  -- scaling constants
  let c : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(k : ℤ))
  have hc_eq : ∀ k, c k = ((2 : ℝ) ^ k)⁻¹ := fun k => by
    simp only [c, zpow_neg, zpow_natCast]
  have hcpos : ∀ k, 0 < c k := fun k => by rw [hc_eq]; positivity
  have hcle : ∀ k, c k ≤ 1 := fun k => by
    rw [hc_eq]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  -- the Gaussian
  let e : ℝ → ℝ := fun x => rexp (-x ^ 2)
  have hepos : ∀ x, 0 < e x := fun x => exp_pos _
  have he : ∀ x, HasDerivAt e (-2 * x * e x) x := fun x => by
    have := ((hasDerivAt_pow 2 x).neg).exp
    convert this using 1
    · funext y; simp [e]
    · simp [e]; ring
  have he' : ∀ x, HasDerivAt (fun x => -2 * x * e x) (-2 * e x + (-2 * x) * (-2 * x * e x)) x :=
    fun x => by
      exact (((hasDerivAt_id' x).const_mul (-2)).mul (he x)).congr_deriv (by ring)
  have hcomp : ∀ (g : ℝ → ℝ), Differentiable ℝ g → ∀ (a x : ℝ),
      HasDerivAt (fun x => g (a * x)) (a * deriv g (a * x)) x := by
    intro g hg a x
    exact ((hg (a * x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul a)).congr_deriv
      (by ring)
  let h0 : ℕ → ℝ → ℝ := fun k x => φ (c k * x) * e x
  let h1 : ℕ → ℝ → ℝ := fun k x =>
    c k * deriv φ (c k * x) * e x + φ (c k * x) * (-2 * x * e x)
  let h2 : ℕ → ℝ → ℝ := fun k x =>
    e x * (c k * c k * deriv (deriv φ) (c k * x) - 4 * c k * x * deriv φ (c k * x)
      + (4 * x ^ 2 - 2) * φ (c k * x))
  have hD0 : ∀ k x, HasDerivAt (h0 k) (h1 k x) x := fun k x => by
    exact ((hcomp φ hd0 (c k) x).mul (he x)).congr_deriv (by simp only [h1] <;> ring)
  have hD1 : ∀ k x, HasDerivAt (h1 k) (h2 k x) x := fun k x => by
    exact ((((hcomp (deriv φ) hd1 (c k) x).const_mul (c k)).mul (he x)).add
      ((hcomp φ hd0 (c k) x).mul (he' x))).congr_deriv (by simp only [h2]; ring)
  have hTG : ∀ k, OMA.S_mo_78067.truncGauss φ k = fun x => ((h0 k x : ℝ) : ℂ) := fun k => rfl
  have hder1 : ∀ k, deriv (OMA.S_mo_78067.truncGauss φ k) = fun x => ((h1 k x : ℝ) : ℂ) := by
    intro k; rw [hTG]; funext x; exact (hD0 k x).ofReal_comp.deriv
  have hder2 : ∀ k, deriv (deriv (OMA.S_mo_78067.truncGauss φ k)) =
      fun x => ((h2 k x : ℝ) : ℂ) := by
    intro k; rw [hder1]; funext x; exact (hD1 k x).ofReal_comp.deriv
  -- dominating function
  let A : ℝ := 4 * (M0 + M1 + M2)
  have hA : 0 ≤ A := by positivity
  let g : ℝ → ℝ := fun x => A * ((1 + x ^ 2) * e x)
  have hg : Integrable g := by
    have i1 : Integrable (fun x : ℝ => rexp (-x ^ 2)) := by
      have := integrable_exp_neg_mul_sq (b := 1) one_pos
      simpa using this
    have i2 : Integrable (fun x : ℝ => x ^ 2 * rexp (-x ^ 2)) := by
      have := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 2) (by norm_num)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at this
      simpa only [Real.rpow_natCast, neg_mul, one_mul] using this
    have := (i1.add i2).const_mul A
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [g, e, Pi.add_apply]; ring
  have hb0 : ∀ k x, |h0 k x| ≤ g x := by
    intro k x
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have h' : |h0 k x| = |φ (c k * x)| * e x := by
      simp only [h0, abs_mul, abs_of_pos (hepos x)]
    rw [h']
    have := hM0 (c k * x)
    have hex := hepos x
    simp only [g, A]
    nlinarith [mul_nonneg hM1p hx2, mul_nonneg hM2p hx2, mul_nonneg hM0p hx2,
      mul_le_mul_of_nonneg_right this hex.le, mul_nonneg (mul_nonneg hM0p hx2) hex.le,
      mul_nonneg hM1p hex.le, mul_nonneg hM2p hex.le, mul_nonneg (mul_nonneg hM1p hx2) hex.le,
      mul_nonneg (mul_nonneg hM2p hx2) hex.le]
  have hb2 : ∀ k x, |h2 k x| ≤ g x := by
    intro k x
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hex := hepos x
    set y := c k * x
    have hck := hcpos k
    have hcl := hcle k
    have t1 : |c k * c k * deriv (deriv φ) y| ≤ M2 := by
      rw [abs_mul, abs_mul, abs_of_pos hck]
      have := hM2 y
      have : c k * c k ≤ 1 := by nlinarith
      nlinarith [abs_nonneg (deriv (deriv φ) y)]
    have hxa : |x| ≤ 1 + x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
    have t2 : |4 * c k * x * deriv φ y| ≤ 4 * (1 + x ^ 2) * M1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hck, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      have := hM1 y
      have h4 : c k * |x| ≤ 1 + x ^ 2 := by nlinarith [abs_nonneg x]
      have := mul_le_mul h4 this (abs_nonneg _) (by positivity)
      nlinarith
    have t3 : |(4 * x ^ 2 - 2) * φ y| ≤ 4 * (1 + x ^ 2) * M0 := by
      rw [abs_mul]
      have h4 : |4 * x ^ 2 - 2| ≤ 4 * (1 + x ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith
      exact mul_le_mul h4 (hM0 y) (abs_nonneg _) (by positivity)
    have tri : |c k * c k * deriv (deriv φ) y - 4 * c k * x * deriv φ y
        + (4 * x ^ 2 - 2) * φ y| ≤ M2 + 4 * (1 + x ^ 2) * M1 + 4 * (1 + x ^ 2) * M0 := by
      have := abs_add_le (c k * c k * deriv (deriv φ) y - 4 * c k * x * deriv φ y)
        ((4 * x ^ 2 - 2) * φ y)
      have := abs_sub (c k * c k * deriv (deriv φ) y) (4 * c k * x * deriv φ y)
      linarith
    have hh : |h2 k x| = e x * |c k * c k * deriv (deriv φ) y - 4 * c k * x * deriv φ y
        + (4 * x ^ 2 - 2) * φ y| := by
      simp only [h2, abs_mul, abs_of_pos hex, y]
    rw [hh]
    have hle : M2 + 4 * (1 + x ^ 2) * M1 + 4 * (1 + x ^ 2) * M0 ≤ A * (1 + x ^ 2) := by
      simp only [A]; nlinarith [mul_nonneg hM2p hx2]
    calc e x * _ ≤ e x * (A * (1 + x ^ 2)) :=
          mul_le_mul_of_nonneg_left (tri.trans hle) hex.le
      _ = g x := by simp only [g]; ring
  -- continuity
  have he_c : Continuous e := by fun_prop
  have hh0c : ∀ k, Continuous (h0 k) := fun k => by
    simp only [h0]; exact (hk0.comp (continuous_const.mul continuous_id)).mul he_c
  have hh1c : ∀ k, Continuous (h1 k) := fun k =>
    continuous_iff_continuousAt.2 fun x => (hD1 k x).continuousAt
  have hh2c : ∀ k, Continuous (h2 k) := fun k => by
    simp only [h2]
    have a1 : Continuous fun x => deriv (deriv φ) (c k * x) :=
      hk2.comp (continuous_const.mul continuous_id)
    have a2 : Continuous fun x => deriv φ (c k * x) := hk1.comp (continuous_const.mul continuous_id)
    have a3 : Continuous fun x => φ (c k * x) := hk0.comp (continuous_const.mul continuous_id)
    fun_prop
  have hint0 : ∀ k, Integrable (h0 k) := fun k =>
    hg.mono' (hh0c k).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb0 k x)
  have hint2 : ∀ k, Integrable (h2 k) := fun k =>
    hg.mono' (hh2c k).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb2 k x)
  have hint1 : ∀ k, Integrable (h1 k) := by
    intro k
    -- h1 bounded similarly: use a crude bound
    have hb1 : ∀ x, |h1 k x| ≤ g x := by
      intro x
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      have hex := hepos x
      have hck := hcpos k
      have hcl := hcle k
      have hxa : |x| ≤ 1 + x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
      have hh : |h1 k x| = e x * |c k * deriv φ (c k * x) - 2 * x * φ (c k * x)| := by
        rw [← abs_of_pos hex, ← abs_mul]; congr 1; simp only [h1]; ring
      rw [hh]
      have q1 : |c k * deriv φ (c k * x)| ≤ M1 := by
        rw [abs_mul, abs_of_pos hck]
        have := hM1 (c k * x)
        nlinarith [abs_nonneg (deriv φ (c k * x))]
      have q2 : |2 * x * φ (c k * x)| ≤ 2 * (1 + x ^ 2) * M0 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have := hM0 (c k * x)
        have := mul_le_mul hxa this (abs_nonneg _) (by positivity)
        nlinarith
      have tri : |c k * deriv φ (c k * x) - 2 * x * φ (c k * x)| ≤ M1 + 2 * (1 + x ^ 2) * M0 := by
        have := abs_sub (c k * deriv φ (c k * x)) (2 * x * φ (c k * x))
        linarith
      have hle : M1 + 2 * (1 + x ^ 2) * M0 ≤ A * (1 + x ^ 2) := by
        simp only [A]; nlinarith [mul_nonneg hM1p hx2, mul_nonneg hM2p hx2, mul_nonneg hM0p hx2]
      calc e x * _ ≤ e x * (A * (1 + x ^ 2)) :=
            mul_le_mul_of_nonneg_left (tri.trans hle) hex.le
        _ = g x := by simp only [g]; ring
    exact hg.mono' (hh1c k).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb1 x)
  -- pointwise vanishing
  have hev : ∀ x : ℝ, ∀ᶠ k in atTop, |c k * x| ≤ 1 / 2 := by
    intro x
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * |x|) one_lt_two
    filter_upwards [eventually_ge_atTop K] with k hk
    have hpk : (2 : ℝ) ^ K ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
    rw [abs_mul, abs_of_pos (hcpos k), hc_eq, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have lim0 : Tendsto (fun k => ∫ x, ‖OMA.S_mo_78067.truncGauss φ k x‖) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun k x => ‖OMA.S_mo_78067.truncGauss φ k x‖) (f := fun _ => (0 : ℝ)) g
      (fun k => by rw [hTG]; exact (Complex.continuous_ofReal.comp (hh0c k)).norm.aestronglyMeasurable)
      hg
      (fun k => ae_of_all _ fun x => by
        rw [hTG]; simpa only [norm_norm, Complex.norm_real, Real.norm_eq_abs, abs_abs] using hb0 k x)
      (ae_of_all _ fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hev x] with k hk
        rw [hTG]; simp [h0, (hz _ hk).1])
    simpa using this
  have lim2 : Tendsto (fun k => ∫ x, ‖deriv (deriv (OMA.S_mo_78067.truncGauss φ k)) x‖)
      atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun k x => ‖deriv (deriv (OMA.S_mo_78067.truncGauss φ k)) x‖)
      (f := fun _ => (0 : ℝ)) g
      (fun k => by
        rw [hder2]; exact (Complex.continuous_ofReal.comp (hh2c k)).norm.aestronglyMeasurable)
      hg
      (fun k => ae_of_all _ fun x => by
        rw [hder2]; simpa only [norm_norm, Complex.norm_real, Real.norm_eq_abs, abs_abs] using hb2 k x)
      (ae_of_all _ fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hev x] with k hk
        obtain ⟨z0, z1, z2⟩ := hz _ hk
        rw [hder2]; simp [h2, z0, z1, z2])
    simpa using this
  -- assemble
  let S : ℕ → ℝ := fun k => (∫ x, ‖OMA.S_mo_78067.truncGauss φ k x‖) +
    ∫ x, ‖deriv (deriv (OMA.S_mo_78067.truncGauss φ k)) x‖
  have hS : Tendsto S atTop (𝓝 0) := by simpa using lim0.add lim2
  have hSnn : ∀ k, 0 ≤ S k := fun k =>
    add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  let w : ℝ → ℝ := fun ξ => (1 + (2 * π * ξ) ^ 2)⁻¹
  have hw : Integrable w := by
    have := integrable_inv_one_add_sq.comp_mul_left' (R := 2 * π) (by positivity)
    simpa [w] using this
  have hbound : ∀ k, eLpNorm (𝓕 (OMA.S_mo_78067.truncGauss φ k)) 1 volume ≤
      ENNReal.ofReal (S k * ∫ ξ, w ξ) := by
    intro k
    have hI0 : Integrable (OMA.S_mo_78067.truncGauss φ k) := by rw [hTG]; exact (hint0 k).ofReal
    have hI1 : Integrable (deriv (OMA.S_mo_78067.truncGauss φ k)) := by
      rw [hder1]; exact (hint1 k).ofReal
    have hI2 : Integrable (deriv (deriv (OMA.S_mo_78067.truncGauss φ k))) := by
      rw [hder2]; exact (hint2 k).ofReal
    have hDf : Differentiable ℝ (OMA.S_mo_78067.truncGauss φ k) := by
      rw [hTG]; exact fun x => (hD0 k x).ofReal_comp.differentiableAt
    have hDf1 : Differentiable ℝ (deriv (OMA.S_mo_78067.truncGauss φ k)) := by
      rw [hder1]; exact fun x => (hD1 k x).ofReal_comp.differentiableAt
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc ∫⁻ ξ, ‖𝓕 (OMA.S_mo_78067.truncGauss φ k) ξ‖ₑ
        ≤ ∫⁻ ξ, ENNReal.ofReal (S k * w ξ) := by
          apply lintegral_mono
          intro ξ
          show ‖𝓕 (OMA.S_mo_78067.truncGauss φ k) ξ‖ₑ ≤ ENNReal.ofReal (S k * w ξ)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal
            (OMA.mo78067_fbound _ hI0 hDf hI1 hDf1 hI2 ξ)
      _ = ENNReal.ofReal (∫ ξ, S k * w ξ) :=
          (ofReal_integral_eq_lintegral_ofReal (hw.const_mul (S k))
            (ae_of_all _ fun ξ => mul_nonneg (hSnn k) (by positivity))).symm
      _ = ENNReal.ofReal (S k * ∫ ξ, w ξ) := by rw [integral_const_mul]
  have hlim : Tendsto (fun k => ENNReal.ofReal (S k * ∫ ξ, w ξ)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hS.mul_const (∫ ξ, w ξ))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => bot_le) hbound
