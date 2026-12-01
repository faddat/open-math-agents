import OMAStatements.S_mo_431308
import Mathlib
open MeasureTheory Set Filter

noncomputable def kk (n : ℕ) : ℝ → ℂ :=
  Set.indicator (Ico (0 : ℝ) (1 / ((n : ℝ) + 1))) (fun _ => ((n : ℂ) + 1))

lemma kk_sub (n : ℕ) : Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) ∩ Ico (0 : ℝ) 1 = Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
  apply inter_eq_left.mpr
  apply Ico_subset_Ico le_rfl
  rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

lemma kk_int (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, kk n t) = 1 := by
  unfold kk
  rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico, kk_sub,
    setIntegral_const]
  rw [Real.volume_real_Ico_of_le (by positivity), sub_zero]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [Complex.real_smul]; push_cast; field_simp

lemma kk_norm_int (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, ‖kk n t‖) = 1 := by
  unfold kk
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico, kk_sub,
    setIntegral_const]
  rw [Real.volume_real_Ico_of_le (by positivity), sub_zero]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2, smul_eq_mul]; field_simp

lemma kk_tail (n : ℕ) (δ : ℝ) (h : 1 / ((n : ℝ) + 1) ≤ δ) : OMA.S_mo_431308.tail kk n δ = 0 := by
  unfold OMA.S_mo_431308.tail
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  obtain ⟨⟨h0, _⟩, hd, _⟩ := ht
  rw [abs_of_nonneg h0] at hd
  unfold kk
  rw [indicator_of_notMem (by intro hm; exact absurd hm.2 (by linarith)), norm_zero]

theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  refine ⟨kk, 1 / 2, ⟨?_, kk_int, ⟨1, fun n => (kk_norm_int n).le⟩, ?_⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro n
    unfold kk
    exact (integrableOn_const (by simp) ).indicator measurableSet_Ico
  · intro δ hδ
    obtain ⟨hδ0, _⟩ := hδ
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ0
    filter_upwards [eventually_ge_atTop N] with n hn
    symm; apply kk_tail
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    linarith
  · intro δ hδ
    apply tendsto_const_nhds.congr'
    filter_upwards [hδ, eventually_ge_atTop 1] with n hn hn1
    symm; apply kk_tail
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ n := by
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = n := Real.rpow_one _
    have h3 : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have h4 : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
      gcongr; linarith
    linarith [hn.1]
