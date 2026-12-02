import OMAStatements.S_mo_212581
import Mathlib

namespace OMA.P12581

open MeasureTheory Set

noncomputable def cc : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun t => t]

noncomputable def uu : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun _ => 1)

theorem hsum (φ : ℝ → ℝ) (x : ℝ) :
    ∑ k : Fin (1 + 1), (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => cc k t * φ t) x =
      -deriv (fun t => t * φ t) x := by
  rw [Fin.sum_univ_two]
  simp [cc, iteratedDeriv_one]

theorem int_uu (h : ℝ → ℝ) : ∫ x in (-1 : ℝ)..1, uu x * h x = ∫ x in (0 : ℝ)..1, h x := by
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
  have e : (fun x => uu x * h x) = (Ioi (0 : ℝ)).indicator h := by
    funext x
    simp only [uu, indicator]
    split_ifs <;> simp
  have hs : Ioc (-1 : ℝ) 1 ∩ Ioi 0 = Ioc 0 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [e, setIntegral_indicator measurableSet_Ioi, hs]

theorem phi_one {φ : ℝ → ℝ} (hs : tsupport φ ⊆ Ioo (-1) 1) : φ 1 = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => by have := hs h; simp at this)

theorem phi_neg_one {φ : ℝ → ℝ} (hs : tsupport φ ⊆ Ioo (-1) 1) : φ (-1) = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => by have := hs h; simp at this)

end OMA.P12581

open MeasureTheory Set OMA.P12581 in
theorem OMA.solution : type_of% @OMA.S_mo_212581.main := by
  intro H
  have hc : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (cc k) := by
    intro k; fin_cases k <;> simp [cc] <;> fun_prop
  have hu : OMA.S_mo_212581.InDistKer (-1) 1 cc uu := by
    refine ⟨?_, ?_⟩
    · refine MemLp.of_bound ((measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable)
        1 (Filter.Eventually.of_forall fun x => ?_)
      simp only [uu, indicator]
      split_ifs <;> simp
    · intro φ hφ _ hs
      simp only [hsum]
      rw [int_uu, intervalIntegral.integral_neg]
      have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun t => t * φ t) := contDiff_id.mul hφ
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => (hψ.differentiable (by simp)).differentiableAt)
        ((hψ.continuous_deriv (by simp)).intervalIntegrable _ _)]
      simp [phi_one hs]
  obtain ⟨v, hv, ⟨_, hvk⟩, hlt⟩ := H (-1) 1 (by norm_num) 1 cc hc uu hu (1 / 2) (by norm_num)
  -- derivative facts
  have hdiffI : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt v (deriv v x) x := by
    intro x hx
    exact ((hv.differentiableOn (by simp)) x (Ioo_subset_Icc_self hx)).differentiableAt
      (Icc_mem_nhds hx.1 hx.2) |>.hasDerivAt
  have hcontD : ContinuousOn (deriv v) (Ioo (-1 : ℝ) 1) :=
    (hv.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  -- key orthogonality
  have horth : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → tsupport g ⊆ Ioo (-1) 1 →
      ∫ x, g x • (x * deriv v x) = 0 := by
    intro g hg hgc hgs
    have h0 := hvk g hg hgc hgs
    simp only [hsum, mul_neg, intervalIntegral.integral_neg, neg_eq_zero] at h0
    have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun t => t * g t) := contDiff_id.mul hg
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (a := -1) (b := 1) (u := v) (u' := derivWithin v (Icc (-1) 1))
      (v := fun t => t * g t) (v' := deriv (fun t => t * g t))
      (fun x hx => by
        rw [uIcc_of_le (by norm_num)] at hx ⊢
        exact ((hv.differentiableOn (by simp)) x hx).hasDerivWithinAt)
      (fun x _ => ((hψ.differentiable (by simp)) x).hasDerivAt.hasDerivWithinAt)
      ((hv.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)).intervalIntegrable_of_Icc
        (by norm_num))
      ((hψ.continuous_deriv (by simp)).intervalIntegrable _ _)
    rw [h0, phi_one hgs, phi_neg_one hgs] at hibp
    simp only [mul_zero, sub_zero, zero_sub, neg_mul, mul_neg] at hibp
    have hI : ∫ x in (-1 : ℝ)..1, derivWithin v (Icc (-1) 1) x * (x * g x) = 0 := by linarith
    rw [intervalIntegral.integral_of_le (by norm_num)] at hI
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1 : ℝ) 1)]
    · rw [← hI]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      simp only [smul_eq_mul]
      rcases eq_or_lt_of_le hx.2 with h1 | h1
      · rw [h1, phi_one hgs]; ring
      · rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 h1)]; ring
    · intro x hx
      have : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (by
        have := hgs h; exact ⟨this.1, this.2.le⟩))
      simp [this]
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := volume) (f := fun x => x * deriv v x)
    ((continuousOn_id.mul hcontD).locallyIntegrableOn measurableSet_Ioo) horth
  have heq : EqOn (fun x => x * deriv v x) (fun _ => 0) (Ioo (-1 : ℝ) 1) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      (continuousOn_id.mul hcontD) continuousOn_const
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hae
  have hd0 : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 → deriv v x = 0 := by
    intro x hx hx0
    have := heq hx
    simp only at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx0
    · exact h
  have hvc : ContinuousOn v (Icc (-1 : ℝ) 1) := hv.continuousOn
  have hconst : ∀ x ∈ Icc (-1 : ℝ) 1, v x = v 0 := by
    intro x hx
    rcases lt_trichotomy x 0 with h | h | h
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope v h
        (hvc.mono (Icc_subset_Icc hx.1 (by norm_num)))
        (fun y hy => (hdiffI y ⟨by linarith [hx.1, hy.1], by linarith [hy.2]⟩).differentiableAt.differentiableWithinAt)
      rw [hd0 c ⟨by linarith [hx.1, hc.1], by linarith [hc.2]⟩ (by linarith [hc.2])] at hcd
      have : x - 0 ≠ 0 := by linarith
      have h2 : v 0 - v x = 0 := by
        rw [eq_comm, div_eq_zero_iff] at hcd
        rcases hcd with h3 | h3
        · exact h3
        · exact absurd h3 (by linarith)
      linarith
    · rw [h]
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope v h
        (hvc.mono (Icc_subset_Icc (by norm_num) hx.2))
        (fun y hy => (hdiffI y ⟨by linarith [hy.1], by linarith [hx.2, hy.2]⟩).differentiableAt.differentiableWithinAt)
      rw [hd0 c ⟨by linarith [hc.1], by linarith [hx.2, hc.2]⟩ (by linarith [hc.1])] at hcd
      have h2 : v x - v 0 = 0 := by
        rw [eq_comm, div_eq_zero_iff] at hcd
        rcases hcd with h3 | h3
        · exact h3
        · exact absurd h3 (by linarith)
      linarith
  -- compute the distance
  set c := v 0 with hcdef
  have hrw : ∫ x in (-1 : ℝ)..1, (uu x - v x) ^ 2 = ∫ x in (-1 : ℝ)..1, (c ^ 2 + uu x * (1 - 2 * c)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    simp only
    rw [hconst x hx]
    simp only [uu, indicator]
    split_ifs <;> ring
  rw [hrw, intervalIntegral.integral_add intervalIntegrable_const, int_uu] at hlt
  · simp only [intervalIntegral.integral_const, smul_eq_mul] at hlt
    nlinarith [sq_nonneg (c - 1 / 2)]
  · have : (fun x => uu x * (1 - 2 * c)) = (Ioi (0 : ℝ)).indicator (fun _ => 1 - 2 * c) := by
      funext x; simp only [uu, indicator]; split_ifs <;> ring
    rw [this]
    exact (intervalIntegrable_const (c := 1 - 2 * c)).mono_fun
      ((measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        simp only [indicator]; split_ifs <;> simp)
