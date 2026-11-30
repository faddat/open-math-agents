import OMAStatements.S_mo_427684
import Mathlib

/-!
Proof for MathOverflow 427684 (Kelly criterion on [0, 1]). Write `D f` for the sum of
`p i * b i / (1 + b i * f)` over the support, so that `numerator f` is `D f` times the positive
product of the wealth factors.

* Tangent inequality (from `log x ≤ x - 1`): for solvent `f, g`,
  `growth g - growth f ≤ (g - f) * D f`. It gives the sufficiency of the three conditions, and,
  with `f` and `g` swapped, `growth g - growth f ≥ (g - f) * D g`.
* Necessity: `D` is continuous at a solvent point and solvency is an open condition, so if
  `D f > 0` with `f < 1` (or `D f < 0` with `f > 0`) a nearby `g` beats `f`.
* Existence: maximise the continuous growth on the compact set of `g` in [0, 1] whose wealth
  factors are at least `exp (-(L + 1) / p i)`, where `L = log (1 + Σ |b j|)`. Outside it the
  growth is at most `-1 < 0 = growth 0`.
-/

namespace OMA.P427684
open OMA.S_mo_427684

variable {n : ℕ} (p b : Fin n → ℝ)

noncomputable def D (f : ℝ) : ℝ := ∑ i ∈ support p, p i * b i / (1 + b i * f)

lemma log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log y - Real.log x ≤ (y - x) / x := by
  rw [← Real.log_div hy.ne' hx.ne']
  have := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have e : y / x - 1 = (y - x) / x := by field_simp
  linarith

lemma tangent (hp : ∀ i, 0 ≤ p i) {f g : ℝ} (hf : solvent p b f) (hg : solvent p b g) :
    growth p b g - growth p b f ≤ (g - f) * D p b f := by
  unfold growth D
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h1 := log_sub_le (hf i hi) (hg i hi)
  have h2 : p i * Real.log (1 + b i * g) - p i * Real.log (1 + b i * f) =
      p i * (Real.log (1 + b i * g) - Real.log (1 + b i * f)) := by ring
  rw [h2]
  have h3 : (g - f) * (p i * b i / (1 + b i * f)) =
      p i * ((1 + b i * g - (1 + b i * f)) / (1 + b i * f)) := by
    field_simp
    ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left h1 (hp i)

lemma supp_pos {i : Fin n} (hi : i ∈ support p) : 0 < p i := by
  unfold support at hi; simpa using hi

lemma num_eq {f : ℝ} (hf : solvent p b f) :
    numerator p b f = (∏ j ∈ support p, (1 + b j * f)) * D p b f := by
  unfold numerator D
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase _ _ hi]
  have := (hf i hi).ne'
  field_simp
  simp only [mul_comm f]

lemma prod_pos {f : ℝ} (hf : solvent p b f) : 0 < ∏ j ∈ support p, (1 + b j * f) :=
  Finset.prod_pos (fun j hj => hf j hj)

lemma D_cont {f : ℝ} (hf : solvent p b f) : ContinuousAt (D p b) f := by
  show Filter.Tendsto (fun x => ∑ i ∈ support p, p i * b i / (1 + b i * x)) _ _
  apply tendsto_finsetSum
  intro i hi
  exact ContinuousAt.div continuousAt_const (by fun_prop) (hf i hi).ne'

lemma solv_ev {f : ℝ} (hf : solvent p b f) : ∀ᶠ g in nhds f, solvent p b g := by
  unfold solvent
  rw [Filter.eventually_all_finset]
  intro i hi
  have : Filter.Tendsto (fun x : ℝ => 1 + b i * x) (nhds f) (nhds (1 + b i * f)) := by
    have : Continuous (fun x : ℝ => 1 + b i * x) := by fun_prop
    exact this.tendsto f
  exact this.eventually_const_lt (hf i hi)

def Opt (f : ℝ) : Prop := ∀ g ∈ Set.Icc (0 : ℝ) 1, solvent p b g → growth p b g ≤ growth p b f

lemma claimA (hp : ∀ i, 0 ≤ p i) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (hf : solvent p b f)
    (ho : Opt p b f) : D p b f ≤ 0 := by
  by_contra hD
  rw [not_le] at hD
  have hev : ∀ᶠ g in nhds f, solvent p b g ∧ 0 < D p b g :=
    (solv_ev p b hf).and ((D_cont p b hf).eventually_const_lt hD)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set g := f + min (ε / 2) ((1 - f) / 2) with hgdef
  have hm1 : 0 < min (ε / 2) ((1 - f) / 2) := lt_min (by linarith) (by linarith)
  have hm2 : min (ε / 2) ((1 - f) / 2) ≤ ε / 2 := min_le_left _ _
  have hm3 : min (ε / 2) ((1 - f) / 2) ≤ (1 - f) / 2 := min_le_right _ _
  have hd : dist g f < ε := by
    rw [Real.dist_eq, hgdef]; rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨hgs, hgD⟩ := hball hd
  have hg01 : g ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 := tangent p b hp hgs hf
  have h2 := ho g hg01 hgs
  have h3 : 0 < (g - f) * D p b g := mul_pos (by linarith) hgD
  linarith

lemma claimB (hp : ∀ i, 0 ≤ p i) {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1) (hf : solvent p b f)
    (ho : Opt p b f) : 0 ≤ D p b f := by
  by_contra hD
  rw [not_le] at hD
  have hev : ∀ᶠ g in nhds f, solvent p b g ∧ D p b g < 0 :=
    (solv_ev p b hf).and ((D_cont p b hf).eventually_lt_const hD)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set g := f - min (ε / 2) (f / 2) with hgdef
  have hm1 : 0 < min (ε / 2) (f / 2) := lt_min (by linarith) (by linarith)
  have hm2 : min (ε / 2) (f / 2) ≤ ε / 2 := min_le_left _ _
  have hm3 : min (ε / 2) (f / 2) ≤ f / 2 := min_le_right _ _
  have hd : dist g f < ε := by
    rw [Real.dist_eq, hgdef]; rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨hgs, hgD⟩ := hball hd
  have hg01 : g ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 := tangent p b hp hgs hf
  have h2 := ho g hg01 hgs
  have h3 : 0 < (g - f) * D p b g := mul_pos_of_neg_of_neg (by linarith) hgD
  linarith

lemma part2 (hp : ∀ i, 0 ≤ p i) (f : ℝ) (hf01 : f ∈ Set.Icc (0 : ℝ) 1) (hf : solvent p b f) :
    Opt p b f ↔ (f = 0 ∧ numerator p b f ≤ 0) ∨ (0 < f ∧ f < 1 ∧ numerator p b f = 0) ∨
        (f = 1 ∧ 0 ≤ numerator p b f) := by
  have hP := prod_pos p b hf
  rw [num_eq p b hf]
  obtain ⟨h0, h1⟩ := hf01
  constructor
  · intro ho
    rcases eq_or_lt_of_le h0 with h | h
    · subst h
      left
      exact ⟨rfl, mul_nonpos_of_nonneg_of_nonpos hP.le (claimA p b hp le_rfl (by norm_num) hf ho)⟩
    rcases eq_or_lt_of_le h1 with h' | h'
    · subst h'
      right; right
      exact ⟨rfl, mul_nonneg hP.le (claimB p b hp (by norm_num) le_rfl hf ho)⟩
    · right; left
      have a := claimA p b hp h0 h' hf ho
      have c := claimB p b hp h h1 hf ho
      exact ⟨h, h', by rw [le_antisymm a c, mul_zero]⟩
  · intro hc g hg hgs
    have ht := tangent p b hp hf hgs
    have hD : (g - f) * D p b f ≤ 0 := by
      rcases hc with ⟨rfl, hn⟩ | ⟨-, -, hn⟩ | ⟨rfl, hn⟩
      · have : D p b 0 ≤ 0 := by
          by_contra hh; rw [not_le] at hh; have := mul_pos hP hh; linarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hg.1]) this
      · have : D p b f = 0 := by
          rcases mul_eq_zero.mp hn with hh | hh
          · linarith
          · exact hh
        rw [this, mul_zero]
      · have : 0 ≤ D p b 1 := by
          by_contra hh; rw [not_le] at hh; have := mul_neg_of_pos_of_neg hP hh; linarith
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hg.2]) this
    linarith

lemma growth_zero : growth p b 0 = 0 := by simp [growth]

lemma part1 (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ f ∈ Set.Icc (0 : ℝ) 1, solvent p b f ∧ Opt p b f := by
  have hsum : ∑ i ∈ support p, p i = 1 := by
    rw [← hs]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : ¬ 0 < p i := by intro h; apply hi; unfold support; simpa using h
    linarith [hp i]
  set B := ∑ j ∈ support p, |b j| with hB
  set L := Real.log (1 + B) with hL
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  let δ : Fin n → ℝ := fun i => Real.exp (-(L + 1) / p i)
  have hδ0 : ∀ i, 0 < δ i := fun i => Real.exp_pos _
  have hδ1 : ∀ i ∈ support p, δ i ≤ 1 := by
    intro i hi
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hp i)
  let T : Set ℝ := Set.Icc 0 1 ∩ ⋂ i ∈ support p, {g | δ i ≤ 1 + b i * g}
  have hTc : IsCompact T := by
    apply isCompact_Icc.inter_right
    apply isClosed_biInter
    intro i _
    exact isClosed_le continuous_const (by fun_prop)
  have h0T : (0 : ℝ) ∈ T := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, mul_zero, add_zero]
    exact hδ1
  have hcont : ContinuousOn (growth p b) T := by
    show ContinuousOn (fun g => ∑ i ∈ support p, p i * Real.log (1 + b i * g)) T
    apply continuousOn_finsetSum
    intro i hi
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    have := (Set.mem_iInter₂.mp hx.2) i hi
    exact (lt_of_lt_of_le (hδ0 i) this).ne'
  obtain ⟨f, hfT, hmax⟩ := hTc.exists_isMaxOn ⟨0, h0T⟩ hcont
  have hfs : solvent p b f := by
    intro i hi
    exact lt_of_lt_of_le (hδ0 i) ((Set.mem_iInter₂.mp hfT.2) i hi)
  refine ⟨f, hfT.1, hfs, ?_⟩
  intro g hg hgs
  by_cases hgT : g ∈ T
  · exact hmax hgT
  · have h0 : growth p b 0 ≤ growth p b f := hmax h0T
    rw [growth_zero] at h0
    have : ∃ i ∈ support p, 1 + b i * g < δ i := by
      by_contra hne
      push Not at hne
      exact hgT ⟨hg, Set.mem_iInter₂.mpr (fun i hi => hne i hi)⟩
    obtain ⟨i, hi, hlt⟩ := this
    have hpi := supp_pos p hi
    have hbound : ∀ j ∈ support p, Real.log (1 + b j * g) ≤ L := by
      intro j hj
      apply Real.log_le_log (hgs j hj)
      have h1 : b j * g ≤ |b j| := by
        calc b j * g ≤ |b j * g| := le_abs_self _
          _ = |b j| * g := by rw [abs_mul, abs_of_nonneg hg.1]
          _ ≤ |b j| * 1 := mul_le_mul_of_nonneg_left hg.2 (abs_nonneg _)
          _ = |b j| := mul_one _
      have h2 : |b j| ≤ B := Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg _) hj
      linarith
    have hi_term : p i * Real.log (1 + b i * g) ≤ -(L + 1) := by
      have := Real.log_le_log (hgs i hi) hlt.le
      have e : Real.log (δ i) = -(L + 1) / p i := Real.log_exp _
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (hp i)
      rwa [mul_div_cancel₀ _ hpi.ne'] at this
    have hrest : ∑ j ∈ (support p).erase i, p j * Real.log (1 + b j * g) ≤ L := by
      calc ∑ j ∈ (support p).erase i, p j * Real.log (1 + b j * g)
          ≤ ∑ j ∈ (support p).erase i, p j * L :=
            Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
              (hbound j (Finset.mem_of_mem_erase hj)) (hp j))
        _ = (∑ j ∈ (support p).erase i, p j) * L := by rw [Finset.sum_mul]
        _ ≤ 1 * L := by
            apply mul_le_mul_of_nonneg_right _ hL0
            rw [← hsum]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun j _ _ => hp j)
        _ = L := one_mul _
    have hg_eq : growth p b g = p i * Real.log (1 + b i * g) +
        ∑ j ∈ (support p).erase i, p j * Real.log (1 + b j * g) := by
      unfold growth
      rw [← Finset.add_sum_erase _ _ hi]
    linarith

theorem sol : ∀ (n : ℕ) (p b : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∃ f ∈ Set.Icc (0 : ℝ) 1, solvent p b f ∧
      ∀ g ∈ Set.Icc (0 : ℝ) 1, solvent p b g → growth p b g ≤ growth p b f) ∧
    (∀ f ∈ Set.Icc (0 : ℝ) 1, solvent p b f →
      ((∀ g ∈ Set.Icc (0 : ℝ) 1, solvent p b g → growth p b g ≤ growth p b f) ↔
        (f = 0 ∧ numerator p b f ≤ 0) ∨
        (0 < f ∧ f < 1 ∧ numerator p b f = 0) ∨
        (f = 1 ∧ 0 ≤ numerator p b f))) := by
  intro n p b hp hs
  exact ⟨part1 p b hp hs, fun f hf hfs => part2 p b hp f hf hfs⟩

end OMA.P427684

theorem OMA.solution : type_of% @OMA.S_mo_427684.main := OMA.P427684.sol
