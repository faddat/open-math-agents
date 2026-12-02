import OMAStatements.S_arxiv_2610_35760
import Mathlib

namespace OMA.P_arxiv_2610_35760

open MeasureTheory Set

theorem bound (ℓ L : ℝ) (hℓ : 0 < ℓ) (hL : ℓ < L) (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hσ : σ (Icc ℓ L)ᶜ = 0) (h : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 2) :
    ∫⁻ a, (σ (Icc (a * (1 - h)) L))⁻¹ ∂σ ≤ ENNReal.ofReal (2 * L / ℓ / h) := by
  set G : ℝ → ENNReal := fun t => σ (Icc t L) with hGdef
  have hG : Antitone G := fun t t' htt => measure_mono (Icc_subset_Icc_left htt)
  have hGm : Measurable fun t => (G t)⁻¹ := hG.measurable.inv
  have hh : 0 < 1 - h := by linarith
  set E : Set (ℝ × ℝ) := {p | p.1 * (1 - h) ≤ p.2 ∧ p.2 ≤ p.1} with hEdef
  have hE : MeasurableSet E := by
    rw [hEdef]
    show MeasurableSet ({p : ℝ × ℝ | p.1 * (1 - h) ≤ p.2} ∩ {p | p.2 ≤ p.1})
    exact (measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  set f : ℝ × ℝ → ENNReal := E.indicator (fun p => (G p.2)⁻¹) with hfdef
  have hf : Measurable f := (hGm.comp measurable_snd).indicator hE
  set c : ENNReal := ENNReal.ofReal (1 / (h * ℓ)) with hc
  -- Step A
  have stepA : ∀ᵐ a ∂σ, (G (a * (1 - h)))⁻¹ ≤ c * ∫⁻ t, f (a, t) := by
    have hae : ∀ᵐ a ∂σ, a ∈ Icc ℓ L := ae_iff.mpr hσ
    filter_upwards [hae] with a ha
    have e1 : (fun t => f (a, t)) = (Icc (a * (1 - h)) a).indicator (fun t => (G t)⁻¹) := by
      funext t
      simp only [hfdef, Set.indicator, hEdef, Set.mem_setOf_eq, Set.mem_Icc]
    rw [e1, lintegral_indicator measurableSet_Icc]
    have e2 : (G (a * (1 - h)))⁻¹ * ENNReal.ofReal (a * h)
        ≤ ∫⁻ t in Icc (a * (1 - h)) a, (G t)⁻¹ := by
      have hv : volume (Icc (a * (1 - h)) a) = ENNReal.ofReal (a * h) := by
        rw [Real.volume_Icc]; congr 1; ring
      rw [← hv, ← setLIntegral_const]
      apply setLIntegral_mono hGm
      intro t ht
      exact ENNReal.inv_le_inv.mpr (hG ht.1)
    have e3 : 1 ≤ c * ENNReal.ofReal (a * h) := by
      rw [hc, ← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith [ha.1]
    calc (G (a * (1 - h)))⁻¹ = (G (a * (1 - h)))⁻¹ * 1 := (mul_one _).symm
      _ ≤ (G (a * (1 - h)))⁻¹ * (c * ENNReal.ofReal (a * h)) := by gcongr
      _ = c * ((G (a * (1 - h)))⁻¹ * ENNReal.ofReal (a * h)) := by ring
      _ ≤ c * ∫⁻ t in Icc (a * (1 - h)) a, (G t)⁻¹ := by gcongr
  -- Step C
  have stepC : ∀ t, ∫⁻ a, f (a, t) ∂σ ≤ (Icc (ℓ * (1 - h)) L).indicator 1 t := by
    intro t
    have e1 : (fun a => f (a, t)) = (Icc t (t / (1 - h))).indicator (fun _ => (G t)⁻¹) := by
      funext a
      simp only [hfdef, Set.indicator, hEdef, Set.mem_setOf_eq, Set.mem_Icc]
      congr 1
      apply propext
      rw [le_div_iff₀ hh]
      tauto
    rw [e1, lintegral_indicator_const measurableSet_Icc]
    by_cases ht : t ∈ Icc (ℓ * (1 - h)) L
    · rw [Set.indicator_of_mem ht]
      have hsub : σ (Icc t (t / (1 - h))) ≤ G t := by
        calc σ (Icc t (t / (1 - h))) ≤ σ (Icc t L ∪ (Icc ℓ L)ᶜ) := by
              apply measure_mono
              intro a ha
              by_cases haL : a ≤ L
              · exact Or.inl ⟨ha.1, haL⟩
              · exact Or.inr (fun h' => haL h'.2)
          _ ≤ σ (Icc t L) + σ (Icc ℓ L)ᶜ := measure_union_le _ _
          _ = G t := by rw [hσ, add_zero]
      by_cases hG0 : G t = 0
      · rw [hG0] at hsub
        rw [le_antisymm hsub bot_le, mul_zero]
        exact bot_le
      · calc (G t)⁻¹ * σ (Icc t (t / (1 - h))) ≤ (G t)⁻¹ * G t := by gcongr
          _ = 1 := ENNReal.inv_mul_cancel hG0 (measure_ne_top _ _)
          _ = (1 : ℝ → ENNReal) t := rfl
    · rw [Set.indicator_of_notMem ht]
      have : σ (Icc t (t / (1 - h))) = 0 := by
        apply measure_mono_null _ hσ
        intro a ha h'
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with ht | ht
        · have : t / (1 - h) < ℓ := by rw [div_lt_iff₀ hh]; linarith
          linarith [ha.2, h'.1]
        · linarith [ha.1, h'.2]
      rw [this, mul_zero]
  calc ∫⁻ a, (σ (Icc (a * (1 - h)) L))⁻¹ ∂σ = ∫⁻ a, (G (a * (1 - h)))⁻¹ ∂σ := rfl
    _ ≤ ∫⁻ a, c * (∫⁻ t, f (a, t)) ∂σ := lintegral_mono_ae stepA
    _ = c * ∫⁻ a, (∫⁻ t, f (a, t)) ∂σ := by
        rw [lintegral_const_mul]
        exact hf.lintegral_prod_right'
    _ = c * ∫⁻ t, ∫⁻ a, f (a, t) ∂σ := by
        rw [lintegral_lintegral_swap (by exact hf.aemeasurable)]
    _ ≤ c * ∫⁻ t, (Icc (ℓ * (1 - h)) L).indicator 1 t := by
        gcongr with t
        exact stepC t
    _ = c * ENNReal.ofReal (L - ℓ * (1 - h)) := by
        rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    _ ≤ ENNReal.ofReal (2 * L / ℓ / h) := by
        rw [hc, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [show 2 * L / ℓ / h = 1 / (h * ℓ) * (2 * L) by field_simp]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith

end OMA.P_arxiv_2610_35760

open MeasureTheory Set OMA.P_arxiv_2610_35760 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35760.main := by
  intro ℓ L hℓ hL σ _ hσ h h0 h1
  have hb := bound ℓ L hℓ hL σ hσ h h0 h1
  simp only [one_div]
  refine ⟨?_, hb⟩
  have hG : Antitone fun a : ℝ => σ (Icc (a * (1 - h)) L) := by
    intro a a' haa
    apply measure_mono
    apply Icc_subset_Icc_left
    nlinarith
  have hm : Measurable fun a : ℝ => (σ (Icc (a * (1 - h)) L))⁻¹ := hG.measurable.inv
  have hfin := ae_lt_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  filter_upwards [hfin] with a ha
  rw [ENNReal.inv_lt_top] at ha
  exact pos_iff_ne_zero.mpr ha.ne'
