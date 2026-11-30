import OMAStatements.S_mo_185796

-- Credit: @faddat

namespace OMA185796

open MeasureTheory ProbabilityTheory

/-- the sign `±1` attached to a bit -/
noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

/-- Walsh character of the cube `Fin n → Bool` -/
noncomputable def chi {n : ℕ} (N : Finset (Fin n)) (ω : Fin n → Bool) : ℝ := ∏ i ∈ N, sg (ω i)

/-- indicator of `all bits in T are true` -/
noncomputable def ind {n : ℕ} (T : Finset (Fin n)) (ω : Fin n → Bool) : ℝ :=
  if ∀ i ∈ T, ω i = true then 1 else 0

/-- the density -/
noncomputable def wt {n : ℕ} (NF : Finset (Finset (Fin n))) (ω : Fin n → Bool) : ℝ :=
  (1/2:ℝ)^n * (1 + (1/2:ℝ)^n * ∑ N ∈ NF, chi N ω)

/-- the measure -/
noncomputable def mu {n : ℕ} (NF : Finset (Finset (Fin n))) : Measure (Fin n → Bool) :=
  ∑ ω, ENNReal.ofReal (wt NF ω) • Measure.dirac ω

/-- the events -/
def ev {n : ℕ} (i : Fin n) : Set (Fin n → Bool) := {ω | ω i = true}

lemma key {n : ℕ} (T N : Finset (Fin n)) :
    ∑ ω : Fin n → Bool, (1/2:ℝ)^n * (ind T ω * chi N ω)
      = if N ⊆ T then (1/2:ℝ)^T.card else 0 := by
  have h1 : ∀ ω : Fin n → Bool, (1/2:ℝ)^n * (ind T ω * chi N ω)
      = ∏ i, ((1/2:ℝ) * ((if i ∈ T then (if ω i = true then (1:ℝ) else 0) else 1)
          * (if i ∈ N then sg (ω i) else 1))) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.univ_inter, Finset.prod_ite_zero]
    simp [ind, chi]
  have h2 : ∀ i : Fin n, ∑ b : Bool, ((1/2:ℝ) * ((if i ∈ T then (if b = true then (1:ℝ) else 0) else 1)
          * (if i ∈ N then sg b else 1)))
        = if i ∈ T then (1/2:ℝ) else if i ∈ N then 0 else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hT : i ∈ T <;> by_cases hN : i ∈ N <;> simp [hT, hN, sg]
    norm_num
  simp_rw [h1]
  have h3 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun (i : Fin n) (b : Bool) => ((1/2:ℝ) * ((if i ∈ T then (if b = true then (1:ℝ) else 0) else 1)
          * (if i ∈ N then sg b else 1))))
  rw [Fintype.piFinset_univ] at h3
  rw [← h3]
  simp_rw [h2]
  by_cases hNT : N ⊆ T
  · rw [if_pos hNT]
    have : ∀ i : Fin n, (if i ∈ T then (1/2:ℝ) else if i ∈ N then 0 else 1)
        = if i ∈ T then (1/2:ℝ) else 1 := by
      intro i
      by_cases hT : i ∈ T
      · simp [hT]
      · have : i ∉ N := fun h => hT (hNT h)
        simp [hT, this]
    simp_rw [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · rw [if_neg hNT]
    obtain ⟨i, hiN, hiT⟩ := Finset.not_subset.mp hNT
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiN, hiT])

lemma chi_abs {n : ℕ} (N : Finset (Fin n)) (ω : Fin n → Bool) : |chi N ω| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  unfold sg
  split_ifs <;> norm_num

lemma wt_nonneg {n : ℕ} (NF : Finset (Finset (Fin n))) (ω : Fin n → Bool) : 0 ≤ wt NF ω := by
  unfold wt
  have h1 : |∑ N ∈ NF, chi N ω| ≤ (NF.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp [chi_abs]
  have h2 : (NF.card : ℝ) ≤ (2:ℝ)^n := by
    have := Finset.card_le_univ NF
    rw [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  have h3 : -(2:ℝ)^n ≤ ∑ N ∈ NF, chi N ω := by
    have := neg_abs_le (∑ N ∈ NF, chi N ω)
    linarith
  have h4 : (1/2:ℝ)^n * (2:ℝ)^n = 1 := by
    rw [← mul_pow]; norm_num
  have h5 : (0:ℝ) ≤ (1/2:ℝ)^n := by positivity
  have h6 : (1/2:ℝ)^n * (-(2:ℝ)^n) ≤ (1/2:ℝ)^n * ∑ N ∈ NF, chi N ω :=
    mul_le_mul_of_nonneg_left h3 h5
  apply mul_nonneg h5
  linarith

lemma mu_apply {n : ℕ} (NF : Finset (Finset (Fin n))) (B : Set (Fin n → Bool)) :
    mu NF B = ENNReal.ofReal (∑ ω, wt NF ω * B.indicator (fun _ => (1:ℝ)) ω) := by
  have hB : MeasurableSet B := B.toFinite.measurableSet
  rw [ENNReal.ofReal_sum_of_nonneg
    (fun ω _ => mul_nonneg (wt_nonneg NF ω) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))]
  simp only [mu, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hB]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ B <;> simp [h]

lemma sum_T {n : ℕ} (NF : Finset (Finset (Fin n))) (T : Finset (Fin n)) :
    ∑ ω, wt NF ω * ind T ω
      = (1/2:ℝ)^T.card * (1 + (1/2:ℝ)^n * ((NF.filter (fun N => N ⊆ T)).card : ℝ)) := by
  have h1 : ∀ ω : Fin n → Bool, wt NF ω * ind T ω
      = (1/2:ℝ)^n * (ind T ω * chi ∅ ω)
        + (1/2:ℝ)^n * ∑ N ∈ NF, (1/2:ℝ)^n * (ind T ω * chi N ω) := by
    intro ω
    have hc : chi (∅ : Finset (Fin n)) ω = 1 := by simp [chi]
    rw [hc, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold wt
    ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, key, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [key]
  rw [if_pos (Finset.empty_subset T), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

end OMA185796

open MeasureTheory ProbabilityTheory OMA185796 in
theorem OMA.solution : type_of% @OMA.S_mo_185796.main := by
  classical
  intro n I hdown hsmall
  set NF : Finset (Finset (Fin n)) := Finset.univ.filter (fun N => N ∉ I) with hNF
  have hmeas : ∀ T : Finset (Fin n), mu NF (⋂ j ∈ T, ev j)
      = ENNReal.ofReal ((1/2:ℝ)^T.card
          * (1 + (1/2:ℝ)^n * ((NF.filter (fun N => N ⊆ T)).card : ℝ))) := by
    intro T
    rw [mu_apply, ← sum_T]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp [ind, ev, Set.indicator_apply]
  have hfilt : ∀ T : Finset (Fin n), T ∈ I → NF.filter (fun N => N ⊆ T) = ∅ := by
    intro T hT
    rw [Finset.filter_eq_empty_iff]
    intro N hN hNT
    rw [hNF, Finset.mem_filter] at hN
    exact hN.2 (hdown T hT N hNT)
  have hA : ∀ i, mu NF (ev i) = ENNReal.ofReal (1/2) := by
    intro i
    have := hmeas {i}
    rw [hfilt {i} (hsmall _ (by simp))] at this
    simpa using this
  have hprob : IsProbabilityMeasure (mu NF) := by
    constructor
    have := hmeas ∅
    rw [hfilt ∅ (hsmall _ (by simp))] at this
    simpa using this
  refine ⟨Fin n → Bool, inferInstance, mu NF, ev, hprob, ?_, ?_, ?_, ?_⟩
  · intro i; exact (Set.toFinite _).measurableSet
  · intro i j hij
    by_contra hne
    have h1 : (fun k => decide (k = i)) ∈ ev i := by simp [ev]
    rw [hij] at h1
    simp [ev] at h1
    exact hne h1.symm
  · intro i
    rw [hA]
    constructor
    · rw [ENNReal.ofReal_pos]; norm_num
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · intro S
    rw [iIndepSet_iff_meas_biInter (fun i => (Set.toFinite _).measurableSet)]
    have hrew : ∀ s : Finset S, mu NF (⋂ i ∈ s, ev (i : Fin n))
        = ENNReal.ofReal ((1/2:ℝ)^s.card * (1 + (1/2:ℝ)^n
            * ((NF.filter (fun N => N ⊆ s.map (Function.Embedding.subtype fun x => x ∈ S))).card : ℝ))) := by
      intro s
      rw [← Finset.card_map (Function.Embedding.subtype fun x => x ∈ S), ← hmeas]
      congr 1
      ext ω
      simp
    have hprod : ∀ s : Finset S, ∏ i ∈ s, mu NF (ev (i : Fin n))
        = ENNReal.ofReal ((1/2:ℝ)^s.card) := by
      intro s
      simp_rw [hA]
      rw [Finset.prod_const, ← ENNReal.ofReal_pow (by norm_num)]
    constructor
    · intro hS s
      have hsub : s.map (Function.Embedding.subtype fun x => x ∈ S) ⊆ S := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
        exact y.2
      rw [hrew, hprod, hfilt _ (hdown S hS _ hsub)]
      simp
    · intro h
      by_contra hS
      have h1 := h Finset.univ
      rw [hrew, hprod, Finset.univ_eq_attach, Finset.attach_map_val,
        ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h1
      have hmem : S ∈ NF.filter (fun N => N ⊆ S) := by
        rw [Finset.mem_filter, hNF, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hS⟩, subset_rfl⟩
      have hpos : (0:ℝ) < ((NF.filter (fun N => N ⊆ S)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨S, hmem⟩
      have h5 : (0:ℝ) < (1/2:ℝ)^(S.attach.card) := by positivity
      have h6 : (0:ℝ) < (1/2:ℝ)^n := by positivity
      have h7 : (1/2:ℝ)^(S.attach.card) * ((1/2:ℝ)^n
          * ((NF.filter (fun N => N ⊆ S)).card : ℝ)) = 0 := by linarith
      have h8 := mul_pos h5 (mul_pos h6 hpos)
      linarith
