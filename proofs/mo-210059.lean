import OMAStatements.S_mo_210059
import Mathlib

open MeasureTheory Set Filter OMA.S_mo_210059
open scoped ENNReal InnerProductSpace

lemma OMA.cnt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] {ι : Type} (v : ι → E) (hv : Orthonormal ℝ v) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1/2)) ?_
    (fun i => Metric.isOpen_ball) (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  show Disjoint (Metric.ball (v i) (1/2)) (Metric.ball (v j) (1/2))
  apply Metric.ball_disjoint_ball
  have h : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

noncomputable def OMA.one (a : ℝ) : IntervalL2 a :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ)

lemma OMA.inner_one (a : ℝ) (f : IntervalL2 a) :
    ⟪OMA.one a, f⟫_ℝ = ∫ x in Ioc 0 a, f x := by
  unfold OMA.one
  rw [L2.inner_indicatorConstLp_one]
  simp

lemma OMA.inner_one_one (a : ℝ) (ha : 0 ≤ a) : ⟪OMA.one a, OMA.one a⟫_ℝ = a := by
  rw [OMA.inner_one]
  have h := indicatorConstLp_coeFn (p := 2) (μ := intervalMeasure a) (s := univ)
    (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
  unfold OMA.one
  rw [integral_congr_ae h]
  simp [ha]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210059.main) := by
  intro h
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ (IntervalL2 2)
  have hf : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hsep : TopologicalSpace.SeparableSpace (IntervalL2 2) := inferInstance
  have hw : Countable w := OMA.cnt b b.orthonormal
  obtain ⟨c, hc⟩ := h w b
  have key : ∀ i, ⟪OMA.one 1, c i⟫_ℝ = ⟪OMA.one 2, b i⟫_ℝ := by
    intro i
    rw [OMA.inner_one, OMA.inner_one]
    have hbi : IntegrableOn (b i) (Ioc 0 2) := (Lp.memLp (b i)).integrable one_le_two
    have hci : IntegrableOn (c i) (Ioc 0 1) := (Lp.memLp (c i)).integrable one_le_two
    have hb1 : IntegrableOn (b i) (Ioc 0 1) :=
      hbi.mono_set (Ioc_subset_Ioc_right (by norm_num))
    have hb2 : IntegrableOn (b i) (Ioc 1 2) :=
      hbi.mono_set (Ioc_subset_Ioc_left (by norm_num))
    have hae : (fun t => b i (t + 1)) =ᵐ[volume.restrict (Ioc 0 1)] fun t => c i t - b i t := by
      filter_upwards [hc i] with t ht
      rw [ht]; ring
    have hs : IntegrableOn (fun t => b i (t + 1)) (Ioc 0 1) := (hci.sub hb1).congr hae.symm
    calc ∫ x in Ioc 0 1, c i x = ∫ x in Ioc 0 1, (b i x + b i (x + 1)) := integral_congr_ae (hc i)
      _ = (∫ x in Ioc 0 1, b i x) + ∫ x in Ioc 0 1, b i (x + 1) := integral_add hb1 hs
      _ = (∫ x in (0:ℝ)..1, b i x) + ∫ x in (0:ℝ)..1, b i (x + 1) := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one]
      _ = (∫ x in (0:ℝ)..1, b i x) + ∫ x in (1:ℝ)..2, b i x := by
          rw [intervalIntegral.integral_comp_add_right]; norm_num
      _ = ∫ x in (0:ℝ)..2, b i x :=
          intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hb1)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hb2)
      _ = ∫ x in Ioc 0 2, b i x := intervalIntegral.integral_of_le (by norm_num)
  have h1 := c.hasSum_inner_mul_inner (OMA.one 1) (OMA.one 1)
  have h2 := b.hasSum_inner_mul_inner (OMA.one 2) (OMA.one 2)
  have e : (fun i => ⟪OMA.one 1, c i⟫_ℝ * ⟪c i, OMA.one 1⟫_ℝ) =
      fun i => ⟪OMA.one 2, b i⟫_ℝ * ⟪b i, OMA.one 2⟫_ℝ := by
    funext i
    have k2 : ⟪c i, OMA.one 1⟫_ℝ = ⟪b i, OMA.one 2⟫_ℝ := by
      rw [real_inner_comm, key, real_inner_comm]
    rw [key, k2]
  rw [e] at h1
  have := h1.unique h2
  rw [OMA.inner_one_one 1 zero_le_one, OMA.inner_one_one 2 (by norm_num)] at this
  norm_num at this
