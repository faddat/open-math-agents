import OMAStatements.S_mo_163465
import Mathlib

open MeasureTheory OMA.S_mo_163465

lemma mo163465_sq (P : Measure ℝ) [IsProbabilityMeasure P]
    (h1 : Integrable (fun x : ℝ => x) P) (h2 : Integrable (fun x : ℝ => x ^ 2) P) (c k : ℝ) :
    Integrable (fun x : ℝ => k * (x - c) ^ 2) P := by
  have : (fun x : ℝ => k * (x - c) ^ 2) =
      fun x => k * x ^ 2 + (-(2 * k * c)) * x + k * c ^ 2 := by
    funext x; ring
  rw [this]
  exact ((h2.const_mul k).add (h1.const_mul _)).add (integrable_const _)

theorem OMA.solution : type_of% @OMA.S_mo_163465.main := by
  intro P _ hnn h1 h2 hm t ht
  have hm' : 0 < ∫ x, x ∂P := hm
  have hI0 : 0 ≤ ∫ x in Set.Ici t, x ∂P :=
    setIntegral_nonneg measurableSet_Ici (fun x hx => le_trans ht hx)
  have hIm : ∫ x in Set.Ici t, x ∂P ≤ ∫ x, x ∂P := setIntegral_le_integral h1 hnn
  refine ⟨⟨div_nonneg hI0 hm.le, (div_le_one hm).2 hIm⟩, ?_, ?_⟩
  · intro a ha hat
    have hta : 0 < (t - a) ^ 2 := by nlinarith
    have hg := mo163465_sq P h1 h2 a (t / (t - a) ^ 2)
    have key : ∫ x in Set.Ici t, x ∂P ≤ ∫ x, t / (t - a) ^ 2 * (x - a) ^ 2 ∂P := by
      refine le_trans (setIntegral_mono_on h1.integrableOn hg.integrableOn measurableSet_Ici ?_)
        (setIntegral_le_integral hg (Filter.Eventually.of_forall fun x => ?_))
      · intro x hx
        have hx : t ≤ x := hx
        rw [div_mul_eq_mul_div, le_div_iff₀ hta]
        nlinarith [mul_nonneg (sub_nonneg.2 hx) (by nlinarith : (0 : ℝ) ≤ t * x - a ^ 2)]
      · positivity
    rw [integral_const_mul] at key
    unfold tailShare secondAbout mean
    generalize ∫ x in Set.Ici t, x ∂P = I at key ⊢
    generalize ∫ x, (x - a) ^ 2 ∂P = S at key ⊢
    generalize ∫ x, x ∂P = M at hm' ⊢
    rw [div_le_div_iff₀ hm' (by positivity)]
    have k2 : I * (t - a) ^ 2 ≤ t * S := (le_div_iff₀ hta).1 (by rwa [div_mul_eq_mul_div] at key)
    nlinarith [mul_le_mul_of_nonneg_right k2 hm'.le]
  · intro b hb
    have hbt : 0 < (b - t) ^ 2 := by nlinarith
    have hg := mo163465_sq P h1 h2 b (t / (b - t) ^ 2)
    have key : ∫ x in Set.Iio t, x ∂P ≤ ∫ x, t / (b - t) ^ 2 * (x - b) ^ 2 ∂P := by
      refine le_trans (setIntegral_mono_on h1.integrableOn hg.integrableOn measurableSet_Iio ?_)
        (setIntegral_le_integral hg (Filter.Eventually.of_forall fun x => ?_))
      · intro x hx
        have hx : x < t := hx
        rw [div_mul_eq_mul_div, le_div_iff₀ hbt]
        have h3 : (b - t) ^ 2 ≤ (x - b) ^ 2 := by nlinarith
        rcases le_or_gt 0 x with h0 | h0
        · nlinarith [mul_le_mul_of_nonneg_left h3 ht]
        · nlinarith [mul_nonneg ht (sq_nonneg (x - b))]
      · positivity
    rw [integral_const_mul] at key
    have hsplit := integral_add_compl (measurableSet_Ici (a := t)) h1
    rw [Set.compl_Ici] at hsplit
    unfold tailShare secondAbout mean
    generalize ∫ x in Set.Ici t, x ∂P = I at hsplit ⊢
    generalize ∫ x in Set.Iio t, x ∂P = J at key hsplit ⊢
    generalize ∫ x, (x - b) ^ 2 ∂P = S at key ⊢
    generalize ∫ x, x ∂P = M at hsplit hm' ⊢
    have k2 : J * (b - t) ^ 2 ≤ t * S := (le_div_iff₀ hbt).1 (by rwa [div_mul_eq_mul_div] at key)
    rw [sub_le_iff_le_add, div_add_div _ _ hm'.ne' (by positivity), le_div_iff₀ (by positivity)]
    rw [← hsplit] at hm' ⊢
    nlinarith [mul_le_mul_of_nonneg_right k2 hm'.le]
