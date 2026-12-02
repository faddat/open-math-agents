import OMAStatements.S_mo_270592
import Mathlib

namespace OMA.P_mo_270592

open NormedSpace

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem mulap (f g : 𝔸 →L[ℝ] 𝔸) (x : 𝔸) : (f * g) x = f (g x) := rfl

theorem Lpow (A B : 𝔸) (n : ℕ) :
    ((ContinuousLinearMap.mul ℝ 𝔸 A) ^ n) B = A ^ n * B := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mulap, ih, ContinuousLinearMap.mul_apply', pow_succ', mul_assoc]

theorem Rpow (A B : 𝔸) (n : ℕ) :
    (((ContinuousLinearMap.mul ℝ 𝔸).flip A) ^ n) B = B * A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mulap, ih, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', pow_succ, mul_assoc]

theorem expL (A B : 𝔸) : exp (ContinuousLinearMap.mul ℝ 𝔸 A) B = exp A * B := by
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℝ) (ContinuousLinearMap.mul ℝ 𝔸 A)).mapL
    (ContinuousLinearMap.apply ℝ 𝔸 B)
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_right B
  simp only [ContinuousLinearMap.apply_apply, smul_apply, Lpow] at h1
  simp only [smul_mul_assoc] at h2
  exact h1.unique h2

theorem expR (A B : 𝔸) : exp ((ContinuousLinearMap.mul ℝ 𝔸).flip A) B = B * exp A := by
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℝ) ((ContinuousLinearMap.mul ℝ 𝔸).flip A)).mapL
    (ContinuousLinearMap.apply ℝ 𝔸 B)
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_left B
  simp only [ContinuousLinearMap.apply_apply, smul_apply, Rpow] at h1
  simp only [mul_smul_comm] at h2
  exact h1.unique h2

end OMA.P_mo_270592

open NormedSpace OMA.P_mo_270592 in
theorem OMA.solution : type_of% @OMA.S_mo_270592.main := by
  intro 𝔸 _ _ _ A B
  set L := ContinuousLinearMap.mul ℝ 𝔸 A
  set R := (ContinuousLinearMap.mul ℝ 𝔸).flip A
  have hc : Commute L R := by
    ext X
    simp [L, R, mul_assoc]
  have hT : ∀ k : ℕ, ((R + L) ^ k) B = (fun X => X * A + A * X)^[k] B := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mulap, ih, Function.iterate_succ_apply']
      simp [L, R]
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℝ) (R + L)).mapL (ContinuousLinearMap.apply ℝ 𝔸 B)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hT] at h1
  have key : exp (R + L) B = exp A * B * exp A := by
    rw [exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc.symm (by rw [expSeries_radius_eq_top]; simp)
      (by rw [expSeries_radius_eq_top]; simp), mulap, expL, expR, mul_assoc]
  rw [key] at h1
  exact h1
