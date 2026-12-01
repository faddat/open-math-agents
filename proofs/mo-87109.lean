import OMAStatements.S_mo_87109
import Mathlib

/-!
Yes. For w in W let N(w) be the number of i with T^(n i) w in A. Integrating over W,
the integral of N is the sum over i of mu(W meets T^(-n i) A) = mu(A meets T^(n i) W), which by the
partition property is mu(A) < infinity. So N is finite for a.e. w in W. If x = T^(n k) w is in A, then
T^(n i - n k) x = T^(n i) w, so the set in question is contained in the finite set counted by N(w);
the exceptional x form a countable union of images of a null set under measure-preserving maps.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.Cool8_87109

lemma finite_of_tsum (S : Set ℕ) (h : (∑' i, S.indicator (1 : ℕ → ℝ≥0∞) i) < ⊤) : S.Finite := by
  by_contra hS
  haveI : Infinite S := Set.infinite_coe_iff.mpr hS
  rw [← tsum_subtype S (1 : ℕ → ℝ≥0∞)] at h
  simp only [Pi.one_apply] at h
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at h
  exact lt_irrefl _ h

end OMA.Cool8_87109

open OMA.Cool8_87109 in
theorem OMA.solution : type_of% @OMA.S_mo_87109.main := by
  intro X _ μ _ T hT hTs _ _ n W hW hdisj hcov A hA hAfin
  let e : X ≃ᵐ X := ⟨T, hT.measurable, hTs⟩
  have hTsymm : MeasurePreserving (⇑T.symm) μ μ := hT.symm e
  have P : ∀ m : ℤ, MeasurePreserving (⇑(T ^ m)) μ μ := by
    intro m
    induction m using Int.induction_on with
    | zero => simpa using MeasurePreserving.id μ
    | succ m ih => rw [zpow_add_one, Equiv.Perm.coe_mul]; exact ih.comp hT
    | pred m ih =>
      rw [zpow_sub_one, Equiv.Perm.coe_mul, Equiv.Perm.inv_def]; exact ih.comp hTsymm
  let E : ℤ → X ≃ᵐ X := fun m =>
    { toEquiv := T ^ m
      measurable_toFun := (P m).measurable
      measurable_invFun := by
        have := (P (-m)).measurable
        rwa [zpow_neg, Equiv.Perm.inv_def] at this }
  have PE : ∀ m, MeasurePreserving (E m) μ μ := P
  let N : X → ℝ≥0∞ := fun w => ∑' i, A.indicator 1 ((T ^ n i) w)
  have hNm : Measurable N :=
    Measurable.ennreal_tsum (fun i => (measurable_const.indicator hA).comp (P (n i)).measurable)
  have hint : ∫⁻ w in W, N w ∂μ = μ A := by
    show ∫⁻ w in W, (∑' i, A.indicator 1 ((T ^ n i) w)) ∂μ = μ A
    have hmi : ∀ i, Measurable (fun w => A.indicator (1 : X → ℝ≥0∞) ((T ^ n i) w)) :=
      fun i => (measurable_one.indicator hA).comp (P (n i)).measurable
    rw [lintegral_tsum (f := fun i w => A.indicator (1 : X → ℝ≥0∞) ((T ^ n i) w))
      (fun i => (hmi i).aemeasurable)]
    have h1 : ∀ i, ∫⁻ w in W, A.indicator 1 ((T ^ n i) w) ∂μ = μ (A ∩ (E (n i)) '' W) := by
      intro i
      have hpre : MeasurableSet ((T ^ n i) ⁻¹' A) := (P (n i)).measurable hA
      have hfun : (fun w => A.indicator (1 : X → ℝ≥0∞) ((T ^ n i) w)) =
          ((T ^ n i) ⁻¹' A).indicator 1 := by
        funext w
        by_cases hh : (T ^ n i) w ∈ A
        · rw [Set.indicator_of_mem hh, Set.indicator_of_mem (show w ∈ (T ^ n i) ⁻¹' A from hh)]
          rfl
        · rw [Set.indicator_of_notMem hh,
            Set.indicator_of_notMem (show w ∉ (T ^ n i) ⁻¹' A from hh)]
      rw [hfun, lintegral_indicator_one hpre, Measure.restrict_apply hpre]
      have : (T ^ n i) ⁻¹' A ∩ W = (E (n i)) ⁻¹' (A ∩ (E (n i)) '' W) := by
        rw [Set.preimage_inter, (E (n i)).preimage_image]
        rfl
      rw [this, (PE (n i)).measure_preimage_equiv]
    simp_rw [h1]
    rw [← measure_iUnion]
    · rw [← Set.inter_iUnion]
      have : (⋃ i, (E (n i)) '' W) = Set.univ := hcov
      rw [this, Set.inter_univ]
    · intro i j hij
      exact (hdisj i j hij).mono Set.inter_subset_right Set.inter_subset_right
    · intro i
      exact hA.inter ((E (n i)).measurableSet_image.mpr hW)
  have hae : ∀ᵐ w ∂μ, w ∈ W → N w < ⊤ :=
    (ae_restrict_iff' hW).mp (ae_lt_top hNm (by rw [hint]; exact hAfin.ne))
  have hk : ∀ k : ℕ, ∀ᵐ x ∂μ, (E (n k)).symm x ∈ W → N ((E (n k)).symm x) < ⊤ :=
    fun k => ((PE (n k)).symm (E (n k))).quasiMeasurePreserving.ae hae
  filter_upwards [ae_all_iff.mpr hk] with x hx _ k hxk
  set w := (E (n k)).symm x with hwdef
  have hwW : w ∈ W := by
    obtain ⟨y, hy, rfl⟩ := hxk
    have : w = y := (E (n k)).symm_apply_apply y
    rw [this]; exact hy
  have hfin := finite_of_tsum {i | (T ^ n i) w ∈ A} (by
    have h := hx k hwW
    have hNw : N w = ∑' i, {i | (T ^ n i) w ∈ A}.indicator (1 : ℕ → ℝ≥0∞) i := by
      show (∑' i, A.indicator 1 ((T ^ n i) w)) = _
      apply tsum_congr
      intro i
      by_cases hh : (T ^ n i) w ∈ A
      · rw [Set.indicator_of_mem hh, Set.indicator_of_mem (show i ∈ {i | (T ^ n i) w ∈ A} from hh)]
        rfl
      · rw [Set.indicator_of_notMem hh,
          Set.indicator_of_notMem (show i ∉ {i | (T ^ n i) w ∈ A} from hh)]
    rw [← hNw]; exact h)
  refine hfin.subset (fun i hi => ?_)
  simp only [Set.mem_ofPred_eq] at hi ⊢
  have : (T ^ (n i - n k)) x = (T ^ n i) w := by
    rw [zpow_sub, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def]
    rfl
  rw [← this]; exact hi.2
