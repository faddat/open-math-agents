import OMAStatements.S_mo_270707
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem mo270707_sum_fin (D : ℕ) : ∑ k : Fin D, ((k : ℕ) : ℝ) = (D : ℝ) * ((D : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℕ) : ℝ)) D]
  induction D with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

open MeasureTheory ProbabilityTheory in
theorem mo270707_mean (D : ℕ) (hD : 0 < D) :
    ∫ k, (((k : Fin D) : ℕ) : ℝ) ∂(uniformOn (Set.univ : Set (Fin D))) = ((D : ℝ) - 1) / 2 := by
  haveI : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  rw [integral_fintype Integrable.of_finite]
  have hu : ∀ k : Fin D, (uniformOn (Set.univ : Set (Fin D))).real {k} = 1 / D := by
    intro k
    rw [measureReal_def, uniformOn_univ]
    simp
  simp only [hu, smul_eq_mul]
  rw [← Finset.mul_sum, mo270707_sum_fin]
  have : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp

open MeasureTheory ProbabilityTheory in
theorem mo270707_part1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n D : ℕ) (hn : 0 < n) (hD : 0 < D)
      (X : Fin n → Ω → Fin D) (ε : ℝ) (hε : 0 ≤ ε)
      (hlaw : ∀ i, HasLaw (X i) (uniformOn Set.univ) P)
      (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) :
        P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤
          ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hbig : 1 ≤ 16 * (ε + (D : ℝ)^2) / n
  · calc P _ ≤ 1 := prob_le_one
      _ ≤ _ := ENNReal.one_le_ofReal.mpr hbig
  push Not at hbig
  rw [div_lt_one hnR] at hbig
  let f : Fin D → ℝ := fun k => ((k : ℕ) : ℝ)
  have hf : Measurable f := measurable_of_finite f
  let Y : Fin n → Ω → ℝ := fun i ω => f (X i ω)
  have hYm : ∀ i, AEMeasurable (Y i) P := fun i => hf.comp_aemeasurable (hlaw i).aemeasurable
  have hYb : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) D := by
    intro i ω
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have := (X i ω).isLt
    simp only [Y, f]
    exact_mod_cast this.le
  have hYL : ∀ i, MemLp (Y i) 2 P := by
    intro i
    refine MemLp.of_bound (hYm i).aestronglyMeasurable D (Filter.Eventually.of_forall fun ω => ?_)
    have := hYb i ω
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  have hYmean : ∀ i, P[Y i] = ((D : ℝ) - 1) / 2 := by
    intro i
    have := (hlaw i).integral_comp (f := f) hf.aestronglyMeasurable
    rw [← mo270707_mean D hD]
    exact this
  let S : Ω → ℝ := fun ω => ∑ i, Y i ω
  have hSeq : S = ∑ i, Y i := by ext ω; simp [S]
  have hSL : MemLp S 2 P := by rw [hSeq]; exact memLp_finsetSum' _ (fun i _ => hYL i)
  have hSmean : P[S] = n * (((D : ℝ) - 1) / 2) := by
    show ∫ ω, ∑ i, Y i ω ∂P = _
    rw [integral_finsetSum _ (fun i _ => (hYL i).integrable one_le_two)]
    simp [hYmean]
  have hvar : variance S P ≤ n * (D : ℝ) ^ 2 := by
    rw [hSeq, IndepFun.variance_sum (fun i _ => hYL i)]
    · calc ∑ i, variance (Y i) P ≤ ∑ _i : Fin n, (D : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            calc variance (Y i) P ≤ (((D : ℝ) - 0) / 2) ^ 2 :=
                  variance_le_sq_of_bounded (Filter.Eventually.of_forall (hYb i)) (hYm i)
              _ ≤ (D : ℝ) ^ 2 := by nlinarith [sq_nonneg (D : ℝ)]
        _ = n * (D : ℝ) ^ 2 := by simp
    · intro i _ j _ hij
      exact (hind i j hij).comp hf hf
  set t : ℝ := (n : ℝ) / 2 - ε
  have ht : 7 * (n : ℝ) / 16 < t := by simp only [t]; nlinarith
  have htpos : 0 < t := by linarith
  have hsub : {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ⊆
      {ω | t ≤ |S ω - P[S]|} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [hSmean]
    have e : S ω = ∑ i, ((X i ω).val : ℝ) := rfl
    rw [e]
    have := (abs_le.mp hω).1
    calc t ≤ (∑ i, ((X i ω).val : ℝ)) - n * (((D : ℝ) - 1) / 2) := by simp only [t]; linarith
      _ ≤ _ := le_abs_self _
  calc P _ ≤ P {ω | t ≤ |S ω - P[S]|} := measure_mono hsub
    _ ≤ ENNReal.ofReal (variance S P / t ^ 2) := meas_ge_le_variance_div_sq hSL htpos
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_div_iff₀ (by positivity) hnR]
      have h1 : 0 ≤ variance S P := variance_nonneg _ _
      have h2 : (49 : ℝ) * n ^ 2 / 256 ≤ t ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right hvar hnR.le
      have h4 : 0 ≤ 16 * (ε + (D : ℝ) ^ 2) * (t ^ 2 - 49 * n ^ 2 / 256) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith [sq_nonneg (D : ℝ), sq_nonneg (n : ℝ), mul_nonneg hε (sq_nonneg (n : ℝ))]

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  refine ⟨fun Ω _ P _ n D hn hD X ε hε hlaw hind => mo270707_part1 Ω P n D hn hD X ε hε hlaw hind, ?_⟩
  intro n hn
  refine ⟨fun _ => id, fun i => ⟨aemeasurable_id, by simp⟩, ?_⟩
  have hset : {ω : Fin 2 | (∑ _i : Fin n, ((id ω : Fin 2).val : ℝ)) = (n : ℝ) * 2 / 2} = {1} := by
    ext ω
    fin_cases ω
    · simp
      exact_mod_cast hn.ne
    · simp
  simp only [hset]
  rw [uniformOn_univ]
  simp
