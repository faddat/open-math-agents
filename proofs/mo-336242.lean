import OMAStatements.S_mo_336242
import Mathlib

open MeasureTheory

namespace OMA.P_mo_336242

lemma eqn {X : Type*} [MeasurableSpace X] (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f : X → X) (hf : Measurable f) (P ν : Measure X) [IsProbabilityMeasure P]
    (h : ENNReal.ofReal (1 - α) • P + ENNReal.ofReal α • Measure.map f P = ν)
    (A : Set X) (hA : MeasurableSet A) :
    (1 - α) * P.real A + α * P.real (f ⁻¹' A) = (ν A).toReal := by
  rw [← h]
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.map_apply hf hA,
    smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal hα0, measureReal_def, measureReal_def]

end OMA.P_mo_336242

theorem OMA.solution : type_of% @OMA.S_mo_336242.main := by
  intro d α hα hα2 f hf P Q _ _ hP hQ
  obtain ⟨hα0, hα1⟩ := hα
  set ν := Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
  let δ : Set (Fin d → ℝ) → ℝ := fun A => P.real A - Q.real A
  have key : ∀ A, MeasurableSet A → (1 - α) * δ A + α * δ (f ⁻¹' A) = 0 := by
    intro A hA
    have e1 := OMA.P_mo_336242.eqn α hα0 hα1 f hf P ν hP A hA
    have e2 := OMA.P_mo_336242.eqn α hα0 hα1 f hf Q ν hQ A hA
    simp only [δ]
    linarith
  have hcompl : ∀ A, MeasurableSet A → δ Aᶜ = - δ A := by
    intro A hA
    simp only [δ]
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA]
    ring
  have hle1 : ∀ A, δ A ≤ 1 := by
    intro A
    simp only [δ]
    have h1 : P.real A ≤ 1 := measureReal_le_one
    have h2 : 0 ≤ Q.real A := measureReal_nonneg
    linarith
  let S : Set ℝ := {r | ∃ A, MeasurableSet A ∧ δ A = r}
  have hSne : S.Nonempty := ⟨δ ∅, ∅, MeasurableSet.empty, rfl⟩
  have hSbdd : BddAbove S := ⟨1, by rintro _ ⟨A, _, rfl⟩; exact hle1 A⟩
  set s := sSup S with hs
  have hle : ∀ A, MeasurableSet A → δ A ≤ s := fun A hA => le_csSup hSbdd ⟨A, hA, rfl⟩
  have hge : ∀ A, MeasurableSet A → -s ≤ δ A := by
    intro A hA
    have := hle Aᶜ hA.compl
    rw [hcompl A hA] at this
    linarith
  have hs0 : 0 ≤ s := by
    have := hle ∅ MeasurableSet.empty
    simpa [δ] using this
  have hfe : MeasurableEmbedding f := hf.measurableEmbedding f.injective
  have hs_zero : s = 0 := by
    rcases lt_or_gt_of_ne hα2 with hlt | hgt
    · -- (1 - α) δ A = - α δ (f⁻¹ A) ≤ α s
      have hb : s ≤ α / (1 - α) * s := by
        apply csSup_le hSne
        rintro _ ⟨A, hA, rfl⟩
        have k := key A hA
        have g := hge _ (hf hA)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith
      have : (1 - α) * s ≤ α * s := by
        have h1 : 0 < 1 - α := by linarith
        calc (1 - α) * s ≤ (1 - α) * (α / (1 - α) * s) := mul_le_mul_of_nonneg_left hb h1.le
          _ = α * s := by field_simp
      nlinarith
    · have hb : s ≤ (1 - α) / α * s := by
        apply csSup_le hSne
        rintro _ ⟨B, hB, rfl⟩
        have hfB : MeasurableSet (f '' B) := hfe.measurableSet_image.2 hB
        have k := key (f '' B) hfB
        rw [Set.preimage_image_eq B f.injective] at k
        have g := hge _ hfB
        have hαpos : 0 < α := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hαpos]
        nlinarith
      have hαpos : 0 < α := by linarith
      have : α * s ≤ (1 - α) * s := by
        calc α * s ≤ α * ((1 - α) / α * s) := mul_le_mul_of_nonneg_left hb hαpos.le
          _ = (1 - α) * s := by field_simp
      nlinarith
  have hδ : ∀ A, MeasurableSet A → δ A = 0 := by
    intro A hA
    have h1 := hle A hA
    have h2 := hge A hA
    rw [hs_zero] at h1 h2
    linarith
  ext A hA
  have := hδ A hA
  simp only [δ, sub_eq_zero] at this
  rw [measureReal_def, measureReal_def] at this
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
