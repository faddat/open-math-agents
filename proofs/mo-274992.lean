import OMAStatements.S_mo_274992
import Mathlib

open Set MeasureTheory in
open scoped ZeroAtInfty in
theorem mo274992_norm (h : C₀(ℝ, ℝ)) (x : ℝ) : ‖h x‖ ≤ ‖h‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm h.toBCF x

open Set MeasureTheory in
open scoped ZeroAtInfty in
theorem mo274992_int (k : ℝ → ℝ) (hk : IntegrableOn k (Ioi (0 : ℝ))) (h : C₀(ℝ, ℝ)) :
    IntegrableOn (fun p => k p * h p) (Ioi (0 : ℝ)) :=
  Integrable.mul_bdd hk h.continuous.aestronglyMeasurable
    (ae_of_all _ (fun x => mo274992_norm h x))

open Set MeasureTheory in
open scoped ZeroAtInfty in
theorem mo274992_sub (k : ℝ → ℝ) (hk : IntegrableOn k (Ioi (0 : ℝ))) (g f : C₀(ℝ, ℝ)) (c : ℝ) :
    (∫ p in Ioi (0 : ℝ), k p * (g - c • f) p) =
      (∫ p in Ioi (0 : ℝ), k p * g p) - c * ∫ p in Ioi (0 : ℝ), k p * f p := by
  rw [← integral_const_mul, ← integral_sub (mo274992_int k hk g)
    ((mo274992_int k hk f).const_mul c)]
  congr 1
  ext p
  simp only [ZeroAtInftyContinuousMap.coe_sub, ZeroAtInftyContinuousMap.coe_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

open Set MeasureTheory in
open scoped ZeroAtInfty in
theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by
  intro K a b r hr0 hr1 hb hK hKab f g hf hg hf0
  have keyA : ∀ h : C₀(ℝ, ℝ), OMA.S_mo_274992.fixed K h →
      (∫ p in Ioi (0 : ℝ), b p * h p) = 0 → h = 0 := by
    intro h hh hβ
    have hq : ∀ q, ‖h q‖ ≤ r * ‖h‖ := by
      intro q
      have hD : IntegrableOn (fun p => K q p - a q * b p) (Ioi (0 : ℝ)) :=
        (hK q).sub (hb.const_mul (a q))
      have e : h q = ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p := by
        have : (∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p) =
            (∫ p in Ioi (0 : ℝ), K q p * h p) - a q * ∫ p in Ioi (0 : ℝ), b p * h p := by
          rw [← integral_const_mul, ← integral_sub (mo274992_int _ (hK q) h)
            ((mo274992_int _ hb h).const_mul (a q))]
          congr 1; ext p; ring
        rw [this, hβ, mul_zero, sub_zero, hh q]
      rw [e, Real.norm_eq_abs]
      calc |∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p|
          ≤ ∫ p in Ioi (0 : ℝ), |(K q p - a q * b p) * h p| := abs_integral_le_integral_abs
        _ ≤ ∫ p in Ioi (0 : ℝ), |K q p - a q * b p| * ‖h‖ := by
          apply integral_mono (mo274992_int _ hD h).abs (hD.abs.mul_const _)
          intro p
          show |(K q p - a q * b p) * h p| ≤ |K q p - a q * b p| * ‖h‖
          rw [abs_mul]
          gcongr
          rw [← Real.norm_eq_abs]; exact mo274992_norm h p
        _ = (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) * ‖h‖ := integral_mul_const _ _
        _ ≤ r * ‖h‖ := mul_le_mul_of_nonneg_right (hKab q) (norm_nonneg _)
    have hle : ‖h‖ ≤ r * ‖h‖ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro x
      rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact hq x
    have h0 : ‖h‖ = 0 := by nlinarith [norm_nonneg h]
    exact norm_eq_zero.mp h0
  set c : ℝ := (∫ p in Ioi (0 : ℝ), b p * g p) / ∫ p in Ioi (0 : ℝ), b p * f p with hc
  have hβf : (∫ p in Ioi (0 : ℝ), b p * f p) ≠ 0 := fun h0 => hf0 (keyA f hf h0)
  refine ⟨c, ?_⟩
  have hfix : OMA.S_mo_274992.fixed K (g - c • f) := by
    intro q
    rw [mo274992_sub _ (hK q), hf q, hg q]
    simp
  have hβ0 : (∫ p in Ioi (0 : ℝ), b p * (g - c • f) p) = 0 := by
    rw [mo274992_sub _ hb, hc]
    field_simp
    ring
  exact sub_eq_zero.mp (keyA _ hfix hβ0)
