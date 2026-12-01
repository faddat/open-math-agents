import OMAStatements.S_mo_318814
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318814.main) := by
  intro h
  letI mΩ : MeasurableSpace PUnit := ⊤
  let μ : Measure PUnit := Measure.dirac PUnit.unit
  haveI : IsProbabilityMeasure μ := by simp only [μ]; infer_instance
  let F : Filtration ℝ≥0 mΩ :=
    Filtration.rightCont (Filtration.const ℝ≥0 mΩ le_rfl)
  let X : ℝ≥0 → PUnit → ℝ := fun _ _ => 0
  let Y : ℝ≥0 → PUnit → ℝ := fun t _ => if (t : ℝ) = 1 then 1 else 0
  have hae : ∀ (a b : ℝ) (k : ℕ) (ω : PUnit),
      (fun t : ℝ => (Y (Real.toNNReal t) ω) ^ k) =ᵐ[volume.restrict (Set.Icc a b)]
        (fun t : ℝ => (X (Real.toNNReal t) ω) ^ k) := by
    intro a b k ω
    apply ae_restrict_of_ae
    have h1 : ∀ᵐ t : ℝ ∂volume, t ∉ ({1} : Set ℝ) :=
      (measure_eq_zero_iff_ae_notMem).1 (Real.volume_singleton)
    filter_upwards [h1] with t ht
    have ht' : max t 0 ≠ 1 := by
      intro hm
      rcases le_total t 0 with h0 | h0
      · rw [max_eq_right h0] at hm; norm_num at hm
      · rw [max_eq_left h0] at hm; exact ht hm
    have hne : ((Real.toNNReal t : ℝ)) ≠ 1 := by rw [Real.coe_toNNReal']; exact ht'
    show (if ((Real.toNNReal t : ℝ)) = 1 then (1 : ℝ) else 0) ^ k = (0 : ℝ) ^ k
    rw [if_neg hne]
  have hpi : ∀ s T k, OMA.S_mo_318814.powerIntegral Y s T k =
      OMA.S_mo_318814.powerIntegral X s T k := by
    intro s T k
    funext ω
    exact integral_congr_ae (hae _ _ k ω)
  have hconst : ∀ f : PUnit → ℝ, Integrable f μ := by
    intro f
    have : f = fun _ => f PUnit.unit := funext fun x => by cases x; rfl
    rw [this]; exact integrable_const _
  have hmX : OMA.S_mo_318814.momentsExist μ X := by
    intro s T _ k
    refine ⟨ae_of_all _ fun ω => ?_, hconst _⟩
    show IntegrableOn (fun _ : ℝ => (0 : ℝ) ^ k) (Set.Icc (s : ℝ) (T : ℝ)) volume
    exact continuous_const.integrableOn_Icc
  have hmY : OMA.S_mo_318814.momentsExist μ Y := by
    intro s T _ k
    refine ⟨ae_of_all _ fun ω => ?_, hconst _⟩
    have hX : IntegrableOn (fun t : ℝ => (X (Real.toNNReal t) ω) ^ k) (Set.Icc (s : ℝ) (T : ℝ))
        volume := by
      show IntegrableOn (fun _ : ℝ => (0 : ℝ) ^ k) (Set.Icc (s : ℝ) (T : ℝ)) volume
      exact continuous_const.integrableOn_Icc
    exact hX.congr_fun_ae (hae _ _ k ω).symm
  have hnull : ∀ (t : ℝ≥0) (N : Set PUnit), μ N = 0 → MeasurableSet[F t] N := by
    intro t N _
    rcases Set.eq_empty_or_nonempty N with rfl | ⟨x, hx⟩
    · exact @MeasurableSet.empty _ (F t)
    · have : N = Set.univ := Set.eq_univ_of_forall (fun y => by cases x; cases y; exact hx)
      rw [this]; exact @MeasurableSet.univ _ (F t)
  have hadX : Adapted F X := fun t => by
    show Measurable[F t] (fun _ : PUnit => (0 : ℝ))
    exact measurable_const
  have hadY : Adapted F Y := fun t => by
    show Measurable[F t] (fun _ : PUnit => if (t : ℝ) = 1 then (1 : ℝ) else 0)
    exact measurable_const
  have := h PUnit μ F F X Y le_rfl inferInstance hnull hadX hadY hmX hmY
    (fun s T _ k => by rw [hpi])
  have h1 := (this 1).exists
  obtain ⟨ω, hω⟩ := h1
  simp [X, Y] at hω
